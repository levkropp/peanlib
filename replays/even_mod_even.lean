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
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
v n1
= 8 2
imp 9 4
all 10
imp 11 4
z
= 8 13
= 1 0
imp 14 15
s 13
+ 17 1
= 18 0
imp 19 4
all 20
imp 21 4
s 8
+ 23 1
= 24 0
imp 25 4
all 26
imp 27 4
* 0 1
+ 29 8
v n3
= 30 31
imp 32 4
all 33
imp 34 4
imp 35 4
imp 28 36
imp 37 4
imp 22 38
imp 39 4
imp 16 40
imp 41 4
imp 42 12
all 43
imp 12 44
imp 7 45
all 46
all 47"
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
= 59 0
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
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 1 1
= 5 221
imp 222 89
all 223
imp 224 89
s 51
* 226 1
= 227 5
imp 228 89
all 229
imp 230 89
imp 225 231
imp 231 225
imp 233 89
imp 232 234
imp 235 89
all 236
= 8 0
imp 238 89
all 239
imp 240 89
imp 241 196
all 242
* 117 1
= 244 17
imp 245 89
all 246
imp 247 89
= 244 18
imp 249 89
all 250
imp 251 89
= 244 5
imp 253 89
all 254
imp 255 89
imp 252 256
imp 248 257
all 258
all 259
all 260
imp 252 248
imp 256 262
all 263
all 264
all 265
+ 17 153
+ 0 244
= 267 268
imp 269 89
all 270
imp 271 89
imp 272 89
all 273
imp 274 89
= 70 5
imp 276 89
all 277
imp 278 89
imp 275 279
all 280
all 281
v n5
* 283 5
+ 132 284
* 283 1
+ 117 286
= 285 287
imp 288 89
all 289
imp 290 89
imp 291 89
all 292
imp 293 89
+ 117 284
+ 17 286
= 295 296
imp 297 89
all 298
imp 299 89
imp 300 89
all 301
imp 302 89
= 285 296
imp 304 89
all 305
imp 306 89
imp 307 89
all 308
imp 309 89
imp 303 310
imp 294 311
all 312
all 313
all 314
all 315
* 132 5
+ 117 317
* 132 1
+ 17 319
= 318 320
imp 321 89
all 322
imp 323 89
imp 324 89
all 325
imp 326 89
+ 17 317
+ 117 319
= 328 329
imp 330 89
all 331
imp 332 89
imp 333 89
all 334
imp 335 89
imp 327 336
all 337
all 338
all 339
imp 279 275
all 341
all 342
+ 51 1
= 344 5
imp 345 89
all 346
imp 347 89
imp 348 202
all 349
= 344 6
imp 351 89
all 352
imp 353 89
all 354
s 117
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
= 7 117
imp 375 89
all 376
imp 377 89
+ 69 1
= 379 117
imp 380 89
imp 378 381
imp 382 89
imp 383 89
all 384
imp 385 89
imp 386 89
all 387
imp 388 89
imp 348 389
all 390
all 391
= 17 0
= 1 117
imp 393 394
= 344 117
imp 396 89
all 397
imp 398 89
+ 244 5
= 400 132
imp 401 89
all 402
imp 403 89
imp 404 89
imp 378 405
imp 406 89
imp 399 407
imp 408 89
imp 395 409
imp 410 89
imp 383 411
all 412
all 413
all 414
all 415
= 5 0
= 1 17
imp 417 418
= 344 17
imp 420 89
all 421
imp 422 89
= 7 17
imp 424 89
all 425
imp 426 89
+ 70 5
= 428 117
imp 429 89
all 430
imp 431 89
imp 432 89
imp 427 433
imp 434 89
imp 423 435
imp 436 89
imp 419 437
imp 438 89
imp 439 89
all 440
imp 441 89
all 442
all 443
imp 178 113
all 445
all 446
= 226 0
= 1 5
imp 448 449
= 344 226
imp 451 89
all 452
imp 453 89
= 7 226
imp 455 89
all 456
imp 457 89
+ 227 5
= 459 17
imp 460 89
all 461
imp 462 89
imp 463 89
imp 458 464
imp 465 89
imp 454 466
imp 467 89
imp 450 468
imp 469 89
= 1 51
imp 197 471
imp 470 472
all 473
all 474
imp 393 417
= 7 132
imp 477 89
all 478
imp 479 89
* 117 17
+ 481 1
= 482 132
imp 483 89
imp 480 484
imp 485 89
imp 486 89
all 487
imp 488 89
imp 399 489
imp 490 89
imp 476 491
imp 492 89
imp 383 493
all 494
all 495
all 496
all 497
imp 417 196
imp 423 386
imp 500 89
imp 499 501
imp 502 89
imp 503 89
all 504
imp 505 89
all 506
all 507
imp 205 427
all 509
all 510
s 132
+ 512 1
s 283
= 513 514
imp 515 89
all 516
imp 517 89
* 512 5
+ 519 117
= 520 283
* 512 1
+ 522 17
= 523 283
imp 524 209
imp 521 525
imp 518 526
all 527
all 528
all 529
all 530
all 531
all 532
+ 356 1
= 534 283
imp 535 89
all 536
imp 537 89
* 132 117
+ 539 17
= 540 283
imp 541 89
imp 538 542
imp 543 89
= 7 283
imp 545 89
all 546
imp 547 89
+ 317 1
= 549 283
imp 550 89
imp 548 551
imp 552 89
= 117 5
= 17 1
imp 555 89
imp 554 556
imp 557 89
imp 553 558
imp 544 559
all 560
all 561
all 562
all 563
all 564
all 565
imp 411 383
imp 493 567
imp 399 568
all 569
all 570
all 571
all 572
imp 411 380
imp 493 574
all 575
all 576
all 577
all 578
+ 132 244
= 267 580
imp 581 89
all 582
imp 583 89
imp 584 89
all 585
imp 586 89
imp 439 587
all 588
all 589
all 590
= 25 69
imp 592 89
all 593
imp 594 89
imp 348 595
all 596
all 597
imp 197 113
imp 279 599
all 600
all 601
+ 17 132
+ 603 284
+ 17 117
+ 605 286
= 604 606
imp 607 89
all 608
imp 609 89
imp 610 89
all 611
imp 612 89
imp 613 294
all 614
all 615
all 616
all 617
imp 294 613
all 619
all 620
all 621
all 622
+ 117 17
+ 624 319
= 318 625
imp 626 89
all 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 632 256
imp 256 632
imp 634 89
imp 633 635
imp 636 89
all 637
all 638
all 639
+ 605 1
= 641 5
imp 642 89
all 643
imp 644 89
imp 191 645
imp 327 646
all 647
all 648
all 649
+ 5 117
= 174 651
imp 652 89
all 653
imp 654 89
imp 655 113
imp 327 656
all 657
all 658
all 659
= 174 117
imp 661 89
all 662
imp 663 89
imp 378 109
imp 664 665
imp 327 666
all 667
all 668
all 669
+ 17 244
= 267 671
imp 672 89
all 673
imp 674 89
imp 675 89
all 676
imp 677 89
all 678
all 679
* 0 5
+ 117 681
+ 17 48
= 682 683
imp 684 89
all 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 109
imp 109 690
imp 692 89
imp 691 693
imp 694 89
all 695
all 696
= 132 0
= 5 117
imp 698 699
= 344 283
imp 701 89
all 702
imp 703 89
= 174 283
imp 705 89
all 706
imp 707 89
+ 286 17
= 709 132
imp 710 89
all 711
imp 712 89
imp 713 89
imp 708 714
imp 715 89
imp 704 716
imp 717 89
imp 700 718
imp 719 89
imp 698 418
+ 286 5
= 722 117
imp 723 89
all 724
imp 725 89
imp 726 89
imp 548 727
imp 728 89
imp 704 729
imp 730 89
imp 721 731
imp 732 89
v n6
* 734 5
+ 283 735
* 734 1
+ 132 737
= 736 738
imp 739 89
all 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 109
imp 109 745
imp 747 89
imp 746 748
imp 749 89
imp 733 750
imp 720 751
all 752
all 753
all 754
all 755
all 756
imp 393 699
+ 244 17
= 759 132
imp 760 89
all 761
imp 762 89
imp 763 89
imp 664 764
imp 765 89
imp 399 766
imp 767 89
imp 758 768
imp 769 89
imp 411 109
imp 770 771
all 772
all 773
all 774
all 775
= 428 0
imp 777 89
all 778
imp 779 89
imp 780 89
imp 427 781
imp 782 89
imp 423 783
imp 784 89
imp 499 785
imp 786 89
imp 787 196
all 788
all 789
= 70 117
imp 791 89
all 792
imp 793 89
imp 196 794
imp 794 196
imp 796 89
imp 795 797
imp 798 89
imp 439 799
all 800
all 801
all 802
+ 132 69
+ 117 70
= 804 805
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 417 394
= 428 132
imp 814 89
all 815
imp 816 89
imp 817 89
imp 427 818
imp 819 89
imp 423 820
imp 821 89
imp 813 822
imp 823 89
imp 824 418
all 825
imp 191 826
imp 812 827
all 828
all 829
all 830
imp 470 196
all 832
imp 225 833
imp 833 225
imp 835 89
imp 834 836
imp 837 89
all 838
imp 225 89
imp 470 471
all 841
imp 840 842
imp 842 840
imp 844 89
imp 843 845
imp 846 89
all 847
* 226 5
+ 117 849
+ 17 227
= 850 851
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
= 17 221
imp 859 89
all 860
imp 861 89
imp 862 225
imp 225 862
imp 864 89
imp 863 865
imp 866 89
imp 858 867
imp 867 858
imp 869 89
imp 868 870
imp 871 89
all 872
all 873
= 319 117
imp 875 89
all 876
imp 877 89
imp 327 303
imp 878 879
all 880
all 881
all 882
all 883
= 117 221
imp 885 89
all 886
imp 887 89
imp 225 888
imp 888 225
imp 890 89
imp 889 891
+ 17 849
+ 132 227
= 893 894
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 892 89
imp 901 902
imp 902 901
imp 904 89
imp 903 905
hyp
spec 873 1 907
spec 872 17 908
mp 903 907 907
intro 910
intro 911
mp 906 909 912
intro 913
dne 914
= 227 17
imp 916 89
all 917
imp 918 89
= 227 117
imp 920 89
all 921
imp 922 89
imp 327 858
imp 923 924
= 227 132
imp 926 89
all 927
imp 928 89
imp 303 858
imp 929 930
all 931
all 925
all 933
spec 883 226 907
spec 934 5 935
spec 932 1 936
spec 925 17 937
imp 862 919
imp 919 862
imp 940 89
imp 939 941
spec 236 5 907
mp 939 907 907
intro 944
intro 945
mp 942 943 946
intro 947
dne 948
mp 862 949 907
mp 919 938 950
+ 283 319
= 328 952
imp 953 89
all 954
imp 955 89
imp 956 89
all 957
imp 958 89
imp 411 959
= 1 132
imp 417 961
= 428 283
imp 963 89
all 964
imp 965 89
imp 966 89
imp 427 967
imp 968 89
imp 423 969
imp 970 89
imp 962 971
imp 972 89
+ 734 244
= 267 974
imp 975 89
all 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 973 981
all 982
spec 590 17 907
spec 983 5 984
spec 960 1 985
mp 439 986 907
mp 587 951 987
mp 901 915 988
mp 890 907 907
intro 990
intro 991
mp 892 989 992
intro 993
dne 994
mp 888 995 907
intro 996
gen 997
intro 998
intro 999
gen 1000
gen 1001
intro 1002
+ 132 735
+ 117 737
= 1004 1005
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
v n7
* 1013 5
+ 283 1014
* 1013 1
+ 132 1016
= 1015 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
v n8
* 1025 5
+ 734 1026
* 1025 1
+ 283 1028
= 1027 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
* 1013 481
+ 283 1037
= 1038 1017
imp 1039 89
all 1040
imp 1041 89
spec 1034 69 907
* 734 69
+ 132 1044
* 734 70
+ 117 1046
= 1045 1047
spec 1040 70 907
= 1038 1
* 734 17
* 1051 5
+ 132 1052
* 1013 117
* 1054 17
+ 283 1055
= 1056 1
+ 283 1051
= 1058 1
= 1004 1
* 1051 1
+ 117 1061
* 1054 5
+ 132 1063
= 1064 1
* 17 734
* 1 1066
+ 1067 117
* 1013 153
+ 132 1069
= 1 1070
= 1070 1
+ 117 1067
+ 1 132
= 133 1074
spec 15 117 907
spec 1075 1067 1076
= 1070 133
= 1069 1
* 1 17
* 734 1080
* 5 117
* 1013 1082
= 1083 1
* 1 1051
* 5 1054
= 1086 59
* 1 1013
= 1016 1088
spec 66 734 907
spec 1089 17 1090
refl 1085
law 1092
subst 1087 1051 1066 1091 1093
* 1 734
* 1095 17
* 5 1013
* 1097 1
* 5 1016
= 1098 1099
spec 86 1 907
spec 85 734 1101
spec 1100 17 1102
* 737 17
* 1014 117
* 1 117
= 1105 1106
spec 1089 1 1090
refl 1104
law 1109
subst 1107 737 1095 1108 1110
= 1 1105
* 1014 1
* 1013 59
= 1113 1114
* 1026 1
* 1025 59
= 1116 1117
all 1118
spec 86 734 907
spec 1119 1 1120
spec 1115 17 1121
subst 1112 1104 1081 1122 1110
subst 1084 1104 1096 1111 1123
subst 1084 1096 1085 1103 1124
subst 1084 1085 1067 1094 1125
= 1069 1016
= 244 1106
spec 66 17 907
spec 1128 1 1129
refl 1046
law 1131
subst 1127 70 1080 1130 1132
subst 1079 1081 1067 1126 1133
refl 1047
law 1135
subst 1078 1046 1067 1134 1136
subst 1072 1073 1068 1077 1137
subst 1071 1047 1068 1138 1136
= 1064 133
= 1063 1
* 1066 1
* 117 1013
* 1143 5
= 1144 1
* 17 1095
* 117 1097
= 1147 1
* 1080 734
* 1082 1
* 5 244
= 1150 1151
spec 85 17 1101
spec 1152 734 1153
* 70 734
* 153 1013
= 1156 1088
refl 1155
law 1158
subst 1157 70 1080 1130 1159
= 1 1156
* 153 1
* 117 59
= 1162 1163
* 317 1
* 132 59
= 1165 1166
all 1167
spec 86 17 907
spec 1168 1 1169
spec 1164 734 1170
subst 1161 1155 1146 1171 1159
subst 1148 1155 1149 1160 1172
subst 1148 1149 1067 1154 1173
* 17 737
* 117 1014
= 1176 244
refl 1175
law 1178
subst 1177 737 1095 1108 1179
* 1143 1
* 117 1016
= 1181 1182
spec 1168 734 1169
spec 1183 1 1184
subst 1145 1175 1146 1180 1185
subst 1145 1146 1067 1174 1186
= 1063 64
refl 1061
law 1189
subst 1188 1051 1066 1091 1190
subst 1141 1142 1067 1187 1191
refl 1062
law 1193
subst 1140 1061 1067 1192 1194
subst 1065 1073 1068 1077 1195
subst 1065 1068 1047 1139 1196
+ 132 64
= 1004 1198
= 1 1054
refl 1051
law 1201
subst 1200 1051 283 907 1202
refl 287
law 1204
subst 1199 283 1051 1203 1205
subst 1060 1062 1047 1197 1206
subst 1059 287 1047 1207 907
+ 283 1080
= 1056 1209
refl 1053
law 1211
subst 1210 1051 283 907 1212
subst 1057 285 1047 1208 1213
* 5 1066
+ 1215 132
= 1 1056
+ 132 1215
+ 283 1
+ 1 283
= 1219 1220
spec 15 132 907
spec 1221 1215 1222
= 1056 1219
= 1055 1
* 1066 5
* 1143 17
= 1227 1
* 5 734
* 17 1229
* 17 1013
* 117 1231
= 1232 1
* 5 17
* 1234 734
* 17 117
* 1236 1
* 17 244
= 1237 1238
all 1164
spec 86 5 907
spec 1240 17 1241
spec 1239 734 1242
* 69 734
* 481 1013
= 1245 1088
spec 1128 5 1129
refl 1244
law 1248
subst 1246 69 1234 1247 1249
= 1 1245
* 481 1
* 117 70
= 1252 1253
spec 1168 5 1169
spec 1254 734 1255
subst 1251 1244 1230 1256 1249
subst 1233 1244 1235 1250 1257
subst 1233 1235 1215 1243 1258
* 17 735
* 1013 17
* 117 1261
= 1262 244
spec 1089 5 1090
refl 1260
law 1265
subst 1263 735 1229 1264 1266
spec 1183 5 1184
subst 1228 1260 1230 1267 1268
subst 1228 1230 1215 1259 1269
= 1055 1080
refl 1052
law 1272
subst 1271 1051 1066 1091 1273
subst 1225 1226 1215 1270 1274
subst 1224 1052 1215 1275 1212
subst 1057 1218 1216 1223 1276
subst 1217 1053 1216 1277 1212
= 1038 1219
= 1037 1
* 734 1234
* 1013 1236
= 1282 1
* 5 1051
* 17 1054
= 1285 70
refl 1284
law 1287
subst 1286 1051 1066 1091 1288
* 1229 17
* 1231 1
* 17 1016
= 1291 1292
spec 1240 734 1241
spec 1293 17 1294
* 735 17
* 1261 117
= 1297 1106
refl 1296
law 1299
subst 1298 735 1229 1264 1300
= 1 1297
* 1261 1
* 1013 70
= 1303 1304
spec 1119 5 1120
spec 1305 17 1306
subst 1302 1296 1281 1307 1300
subst 1283 1296 1290 1301 1308
subst 1283 1290 1284 1295 1309
subst 1283 1284 1215 1289 1310
= 1037 1016
refl 1044
law 1313
subst 1312 69 1234 1247 1314
subst 1280 1281 1215 1311 1315
refl 1045
law 1317
subst 1279 1044 1215 1316 1318
subst 1050 1218 1216 1223 1319
subst 1050 1216 1053 1278 1320
subst 1050 1053 1047 1214 1321
mp 1048 1049 1322
intro 1323
mp 1042 1043 1324
intro 1325
mp 1036 907 1326
intro 1327
gen 1328
mp 290 907 1329
intro 1330
dne 1331
mp 1024 907 1332
intro 1333
gen 1334
mp 293 907 1335
intro 1336
dne 1337
mp 1012 907 1338
intro 1339
gen 1340
mp 877 907 1341
intro 1342
dne 1343
intro 1344
intro 1345
gen 1346
gen 1347
gen 1348
gen 1349
mp 884 1003 1350
intro 1351
spec 236 1 907
mp 233 907 907
intro 1354
intro 1355
mp 235 1353 1356
intro 1357
dne 1358
+ 0 227
= 893 1360
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 231
spec 281 226 907
spec 1368 1 1369
= 850 1360
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
+ 117 227
= 893 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
= 850 894
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
+ 132 849
= 1393 851
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 858
imp 1392 1401
= 1393 1378
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 858 1400
imp 1409 1410
all 1411
all 1412
spec 315 226 907
spec 1413 1 1414
spec 1412 5 1415
spec 1402 0 1416
imp 1400 901
imp 858 1385
all 1419
spec 339 226 907
spec 1420 5 1421
spec 1418 1 1422
mp 858 1423 907
mp 1385 1417 1424
imp 231 1367
spec 342 226 907
spec 1426 5 1427
mp 919 1428 950
mp 1377 1425 1429
mp 1367 1370 1430
mp 231 1359 1431
intro 1432
mp 863 907 1433
mp 940 907 907
intro 1435
intro 1436
mp 942 943 1437
intro 1438
dne 1439
spec 1368 5 1369
+ 283 849
= 1442 1378
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
= 1442 851
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 858 1456
imp 1449 1457
all 1458
spec 1413 5 1414
spec 1459 1 1460
spec 1411 0 1461
spec 1420 1 1421
spec 1419 5 1463
mp 1385 1464 1424
mp 858 1462 1465
spec 1426 1 1427
mp 232 907 907
intro 1468
intro 1469
mp 235 1353 1470
intro 1471
dne 1472
mp 225 1473 907
mp 231 1467 1474
mp 1367 1466 1475
mp 1377 1441 1476
mp 919 1440 1477
intro 1478
mp 864 1434 1479
intro 1480
intro 1481
mp 868 907 1482
imp 862 89
+ 51 849
= 1485 851
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
+ 51 227
= 850 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
= 1393 1493
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1492 1400
imp 1507 1508
spec 1459 51 1460
spec 1509 1 1510
imp 448 418
= 459 117
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 458 1517
imp 1518 89
imp 454 1519
imp 1520 89
imp 1512 1521
imp 1522 89
imp 1523 89
all 1524
imp 824 89
all 1526
imp 1527 89
spec 443 5 907
spec 1528 226 1529
imp 448 394
= 459 132
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 458 1536
imp 1537 89
imp 454 1538
imp 1539 89
imp 1531 1540
imp 1541 89
imp 1542 471
imp 888 89
all 1543
imp 1544 1545
imp 1545 1544
imp 1547 89
imp 1546 1548
spec 847 17 907
mp 1546 907 907
intro 1551
intro 1552
mp 1549 1550 1553
intro 1554
dne 1555
mp 1544 1556 907
spec 1543 1 1557
mp 1523 1558 907
spec 1419 17 1463
+ 283 227
= 893 1561
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1542 1568
spec 983 226 984
spec 1569 1 1570
mp 1523 1571 907
mp 901 1560 1572
subst 1456 1 51 1559 1573
mp 1507 907 1574
intro 1575
gen 1576
mp 1525 1530 1577
intro 1578
dne 1579
mp 1500 1511 1580
= 893 1493
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
spec 1419 51 1463
imp 470 89
all 1590
spec 443 1 907
spec 442 226 1592
imp 1523 471
all 1594
imp 1484 1595
imp 1595 1484
imp 1597 89
imp 1596 1598
spec 847 5 907
mp 1596 907 907
intro 1601
intro 1602
mp 1599 1600 1603
intro 1604
dne 1605
imp 888 862
imp 862 888
imp 1608 89
imp 1607 1609
mp 1608 907 907
intro 1611
intro 1612
mp 1610 907 1613
intro 1614
dne 1615
mp 862 1616 907
mp 888 907 1617
intro 1618
mp 1484 1606 1619
spec 1594 1 1620
mp 470 1621 907
imp 1523 901
+ 283 244
= 267 1624
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 824 1631
all 1632
spec 590 5 907
spec 1633 226 1634
spec 1623 1 1635
mp 470 1636 907
mp 1385 1464 1637
subst 1400 1 51 1622 1638
mp 1500 907 1639
intro 1640
gen 1641
mp 1591 1593 1642
intro 1643
dne 1644
mp 1588 1589 1645
mp 1492 1581 1646
mp 858 907 1647
intro 1648
+ 0 849
= 1650 851
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
= 1393 1360
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1657 1400
imp 1664 1665
spec 1459 0 1460
spec 1666 1 1667
mp 1377 1668 1429
spec 1419 0 1463
mp 863 907 907
intro 1671
intro 1672
mp 866 907 1673
intro 1674
dne 1675
mp 862 1676 907
mp 225 1473 1677
mp 231 1467 1678
mp 1367 1670 1679
mp 1657 1669 1680
mp 858 907 1681
intro 1682
mp 1484 1649 1683
intro 1684
dne 1685
intro 1686
mp 869 1483 1687
intro 1688
gen 1689
gen 1690
mp 874 1352 1691
intro 1692
imp 1523 472
spec 474 5 907
spec 1694 1 1695
mp 470 1696 907
imp 196 919
imp 919 196
imp 1699 89
imp 1698 1700
imp 196 923
imp 923 196
imp 1703 89
imp 1702 1704
imp 1705 89
imp 1523 1706
= 70 132
imp 1708 89
all 1709
imp 1710 89
imp 196 1711
imp 1711 196
imp 1713 89
imp 1712 1714
imp 1715 89
imp 824 1716
all 1717
spec 802 5 907
spec 1718 226 1719
spec 1707 1 1720
mp 470 1721 907
mp 1698 907 907
intro 1723
intro 1724
mp 1701 1722 1725
intro 1726
dne 1727
mp 196 1728 907
mp 919 1440 1729
mp 862 907 1730
intro 1731
mp 197 1697 1732
intro 1733
gen 1734
intro 1735
mp 843 907 1736
= 0 51
= 344 51
imp 1739 89
all 1740
imp 1741 89
= 0 1
imp 1743 89
imp 348 1744
spec 194 0 907
spec 1745 51 1746
spec 354 0 907
mp 1742 1747 1748
spec 1594 1 907
mp 470 1750 907
imp 1523 196
all 1752
imp 862 1753
imp 1753 862
imp 1755 89
imp 1754 1756
spec 838 5 907
mp 1754 907 907
intro 1759
intro 1760
mp 1757 1758 1761
intro 1762
dne 1763
mp 862 1764 907
spec 1752 1 1765
mp 470 1766 907
refl 1
law 1768
subst 449 1 0 1767 1769
subst 1743 1 51 1751 1770
mp 1738 1749 1771
mp 89 907 1772
intro 1773
gen 1774
mp 1591 1593 1775
intro 1776
dne 1777
intro 1778
intro 1779
mp 844 1737 1780
intro 1781
gen 1782
mp 848 1693 1783
intro 1784
+ 117 69
+ 0 70
= 1786 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 439 196
all 1795
imp 348 1796
imp 1794 1797
spec 830 1 907
spec 829 0 1799
spec 1798 226 1800
mp 1367 1801 1475
+ 51 51
= 1803 226
spec 452 51 907
= 1 226
= 1 1803
= 1803 1
+ 51 0
s 1809
= 1810 198
add0 51
law 1812
refl 1810
law 1814
subst 1811 1809 51 1813 1815
addS 51 0
law 1817
subst 1808 1810 226 1816 1818
refl 1803
law 1820
subst 1807 1803 226 1819 1821
refl 226
law 1823
subst 1806 226 1803 1822 1824
mp 1804 1805 1825
intro 1826
mp 454 1802 1827
intro 1828
mp 834 907 1829
spec 1752 1 907
mp 470 1831 907
subst 1400 1 0 1832 1638
mp 1377 907 1833
intro 1834
gen 1835
mp 1591 1593 1836
intro 1837
dne 1838
mp 1367 1370 1839
mp 231 1359 1840
intro 1841
mp 835 1830 1842
intro 1843
gen 1844
mp 839 1785 1845
intro 1846
= 534 17
imp 1848 89
all 1849
imp 1850 89
= 174 132
imp 1852 89
all 1853
imp 1854 89
imp 480 109
imp 1855 1856
imp 303 1857
all 1858
spec 669 5 907
spec 1859 1 1860
spec 667 17 1861
+ 283 153
= 1863 580
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
+ 734 319
= 318 1871
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
+ 734 317
= 1879 320
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1886 327
imp 1878 1887
+ 117 735
+ 17 737
= 1889 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
= 1004 1890
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1897 1904
imp 1012 1905
all 1906
all 1907
spec 315 5 907
spec 1908 1 1909
spec 313 117 1910
spec 1888 17 1911
imp 393 961
= 400 283
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 378 1918
imp 1919 89
imp 399 1920
imp 1921 89
imp 1913 1922
imp 1923 89
= 328 1871
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1924 1931
= 1 283
imp 417 1933
= 428 734
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 427 1939
imp 1940 89
imp 423 1941
imp 1942 89
imp 1934 1943
imp 1944 89
+ 1013 244
= 267 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1945 1953
all 1954
spec 590 117 907
spec 1955 5 1956
spec 1932 1 1957
mp 824 1958 907
mp 1631 1912 1959
mp 1870 1960 907
mp 587 1862 1961
mp 821 907 907
intro 1963
intro 1964
mp 823 907 1965
intro 1966
dne 1967
= 344 356
imp 1969 89
all 1970
imp 1971 89
= 344 512
imp 1973 89
all 1974
imp 1975 89
= 513 5
imp 1977 89
all 1978
imp 1979 89
imp 1980 348
imp 1976 1981
imp 113 348
imp 423 1983
all 1984
spec 130 51 907
spec 1985 173 1986
spec 1982 5 1987
= 2 117
imp 1989 89
all 1990
imp 1991 89
imp 102 354
spec 180 0 907
spec 1993 17 1994
spec 102 17 907
mp 1992 1995 1996
mp 1972 1988 1997
mp 1851 1998 907
mp 423 1968 1999
mp 427 907 907
intro 2001
intro 2002
mp 819 2000 2003
intro 2004
dne 2005
mp 427 1962 2006
mp 1851 2007 907
intro 2008
gen 2009
intro 2010
intro 2011
gen 2012
gen 2013
gen 2014
mp 831 1847 2015
intro 2016
+ 132 153
= 2018 268
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
+ 0 319
= 328 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 256
spec 281 5 907
spec 2034 17 2035
+ 283 317
= 2037 320
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
+ 17 284
= 2045 287
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 303 2052
all 2053
spec 339 5 907
spec 2054 1 2055
spec 337 17 2056
mp 587 2057 987
subst 2044 1 0 907 2058
mp 2025 2036 2059
intro 2060
mp 795 907 2061
imp 393 196
= 400 0
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 378 2068
imp 2069 89
imp 399 2070
imp 2071 89
imp 2063 2072
imp 2073 89
imp 2074 89
all 2075
imp 787 89
all 2077
imp 2078 89
spec 443 0 907
spec 2079 5 2080
= 117 0
imp 2082 196
= 344 132
imp 2084 89
all 2085
imp 2086 89
+ 319 5
= 2088 0
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 480 2093
imp 2094 89
imp 2087 2095
imp 2096 89
imp 2083 2097
imp 2098 89
imp 2099 196
spec 789 17 907
spec 2100 1 2101
mp 2074 2102 907
= 2037 2026
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 109
imp 109 2110
imp 2112 89
imp 2111 2113
= 17 132
imp 2082 2115
= 534 132
imp 2117 89
all 2118
imp 2119 89
+ 319 117
= 2121 283
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
imp 2120 2126
imp 2127 89
imp 2087 2128
imp 2129 89
imp 2116 2130
imp 2131 89
+ 734 284
+ 0 286
= 2133 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 555
imp 555 2141
imp 2143 89
imp 2142 2144
imp 2145 89
imp 2099 2146
imp 2132 2147
= 5 283
imp 698 2149
= 709 734
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
imp 708 2155
imp 2156 89
imp 704 2157
imp 2158 89
imp 2150 2159
imp 2160 89
imp 698 196
= 722 0
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
imp 548 2167
imp 2168 89
imp 704 2169
imp 2170 89
imp 2162 2171
imp 2172 89
+ 1013 735
+ 0 737
= 2174 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2182 109
imp 109 2182
imp 2184 89
imp 2183 2185
imp 2186 89
imp 2173 2187
imp 2161 2188
all 2189
= 283 0
= 5 734
imp 2191 2192
= 344 734
imp 2194 89
all 2195
imp 2196 89
= 174 734
imp 2198 89
all 2199
imp 2200 89
+ 737 17
= 2202 1013
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2201 2207
imp 2208 89
imp 2197 2209
imp 2210 89
imp 2193 2211
imp 2212 89
imp 2191 418
= 7 734
imp 2215 89
all 2216
imp 2217 89
+ 737 5
= 2219 117
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2218 2224
imp 2225 89
imp 2197 2226
imp 2227 89
imp 2214 2228
imp 2229 89
+ 1025 1014
= 2231 1017
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 109
imp 109 2238
imp 2240 89
imp 2239 2241
imp 2242 89
imp 2230 2243
imp 2213 2244
all 2245
all 2246
= 734 0
imp 2248 699
= 344 1013
imp 2250 89
all 2251
imp 2252 89
= 174 1013
imp 2254 89
all 2255
imp 2256 89
+ 1016 17
= 2258 132
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2257 2263
imp 2264 89
imp 2253 2265
imp 2266 89
imp 2249 2267
imp 2268 89
imp 2248 418
= 7 1013
imp 2271 89
all 2272
imp 2273 89
+ 1016 5
= 2275 117
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2274 2280
imp 2281 89
imp 2253 2282
imp 2283 89
imp 2270 2284
imp 2285 89
+ 283 1026
+ 132 1028
= 2287 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 109
imp 109 2295
imp 2297 89
imp 2296 2298
imp 2299 89
imp 2286 2300
imp 2269 2301
all 2302
all 2303
all 2304
spec 756 17 907
spec 2305 117 2306
spec 2247 0 2307
spec 2190 5 2308
spec 2148 1 2309
mp 770 2310 907
mp 2074 2311 907
mp 2111 907 907
intro 2313
intro 2314
mp 2114 2312 2315
intro 2316
dne 2317
= 244 132
imp 2319 89
all 2320
imp 2321 89
= 319 5
imp 2323 89
all 2324
imp 2325 89
= 2045 2134
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2326 2333
spec 342 17 907
spec 2334 117 2335
mp 2322 2336 907
mp 2110 2318 2337
subst 555 1 0 2103 2338
mp 417 907 2339
intro 2340
gen 2341
mp 2076 2081 2342
intro 2343
dne 2344
intro 2345
mp 796 2062 2346
intro 2347
intro 2348
gen 2349
gen 2350
gen 2351
mp 803 2017 2352
intro 2353
= 0 0
imp 417 2355
+ 70 0
= 2357 0
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 423 2362
imp 2363 89
imp 423 2364
imp 2365 89
imp 2356 2366
imp 2367 89
= 759 0
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 664 2373
imp 2374 89
imp 399 2375
imp 2376 89
imp 476 2377
imp 2378 89
imp 2074 109
imp 2379 2380
imp 2082 417
+ 319 17
= 2383 0
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
imp 1855 2388
imp 2389 89
imp 2087 2390
imp 2391 89
imp 2382 2392
imp 2393 89
imp 2099 109
imp 2394 2395
all 2396
all 2381
all 2398
spec 775 0 907
spec 2399 5 2400
spec 2397 1 2401
spec 2381 0 2402
mp 787 2403 907
refl 0
law 2405
intro 2406
mp 2356 907 2407
mp 423 907 907
* 5 0
+ 2410 0
= 2411 0
spec 2359 0 907
* 17 0
+ 2414 0
= 2415 1
+ 0 0
add0 0
law 2418
+ 1 0
= 2415 2420
mul0 5
law 2422
refl 2411
law 2424
subst 2421 2410 0 2423 2425
subst 2416 2417 0 2419 2426
mp 2412 2413 2427
intro 2428
mp 2361 2409 2429
intro 2430
intro 2431
mp 2365 2408 2432
intro 2433
mp 2368 2404 2434
intro 2435
gen 2436
gen 2437
mp 790 2354 2438
intro 2439
imp 393 89
imp 2120 761
imp 2442 89
= 2383 283
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 1855 2448
imp 2449 89
= 117 17
imp 538 2445
imp 2452 89
imp 2451 89
imp 109 2454
= 513 283
imp 2456 89
all 2457
imp 2458 89
+ 317 117
= 2460 283
imp 2461 89
imp 2459 2462
imp 2463 89
+ 514 1
= 2465 734
imp 2466 89
all 2467
imp 2468 89
* 283 17
+ 2470 132
= 2471 734
imp 2472 89
imp 2469 2473
imp 2474 89
+ 284 1
= 2476 734
imp 2477 89
imp 2218 2478
imp 2479 89
= 132 1
imp 2481 89
imp 37 2482
imp 2483 89
imp 2480 2484
imp 2475 2485
s 734
+ 2487 1
= 2488 1013
imp 2489 89
all 2490
imp 2491 89
* 734 117
+ 2493 283
= 2494 1013
imp 2495 89
imp 2492 2496
imp 2497 89
+ 735 1
= 2499 1013
imp 2500 89
imp 2274 2501
imp 2502 89
= 283 1
imp 2504 89
imp 554 2505
imp 2506 89
imp 2503 2507
imp 2498 2508
all 2509
= 534 1025
imp 2511 89
all 2512
imp 2513 89
* 1013 132
+ 2515 17
= 2516 1025
imp 2517 89
imp 2514 2518
imp 2519 89
= 7 1025
imp 2521 89
all 2522
imp 2523 89
+ 1014 1
= 2525 1025
imp 2526 89
imp 2524 2527
imp 2528 89
= 132 5
imp 2530 556
imp 2531 89
imp 2529 2532
imp 2520 2533
all 2534
all 2535
v n9
= 534 2537
imp 2538 89
all 2539
imp 2540 89
* 1025 117
+ 2542 17
= 2543 2537
imp 2544 89
imp 2541 2545
imp 2546 89
= 7 2537
imp 2548 89
all 2549
imp 2550 89
+ 1026 1
= 2552 2537
imp 2553 89
imp 2551 2554
imp 2555 89
imp 2556 558
imp 2547 2557
all 2558
all 2559
all 2560
v n10
= 540 2562
imp 2563 89
imp 538 2564
imp 2565 89
= 549 2562
imp 2567 89
imp 548 2568
imp 2569 89
imp 2570 558
imp 2566 2571
all 2572
all 2573
all 2574
all 2575
spec 565 283 907
spec 2576 132 2577
spec 2561 5 2578
spec 2536 117 2579
spec 2510 1 2580
spec 2486 17 2581
mp 2464 2582 907
mp 2453 2583 907
mp 2451 907 907
intro 2585
intro 2586
mp 2455 2584 2587
intro 2588
dne 2589
intro 2590
mp 538 907 907
mp 2444 2592 907
intro 2593
mp 2453 2591 2594
mp 2451 907 2595
intro 2596
gen 2597
mp 2446 907 2598
intro 2599
dne 2600
intro 2601
mp 2447 907 907
intro 2603
intro 2604
mp 2449 907 2605
intro 2606
dne 2607
mp 2447 2602 2608
intro 2609
mp 1855 907 907
intro 2611
intro 2612
mp 2449 907 2613
intro 2614
dne 2615
mp 1855 2610 2616
intro 2617
= 5 132
imp 2082 2619
imp 2087 2450
imp 2621 89
imp 2620 2622
mp 2621 907 907
intro 2624
intro 2625
mp 2623 907 2626
intro 2627
dne 2628
= 0 117
imp 2630 89
= 2 132
imp 2632 89
all 2633
imp 2634 89
imp 1744 348
imp 102 2636
spec 215 0 907
spec 2637 117 2638
spec 102 117 907
mp 2635 2639 2640
subst 196 0 117 907 2406
mp 2082 907 2642
intro 2643
mp 2631 2641 2644
mp 2087 2629 2645
mp 2450 2618 2646
intro 2647
mp 2120 907 907
mp 760 2649 907
intro 2650
mp 2443 2648 2651
mp 37 907 2652
intro 2653
gen 2654
mp 762 907 2655
intro 2656
dne 2657
intro 2658
mp 763 907 907
intro 2660
intro 2661
mp 765 907 2662
intro 2663
dne 2664
mp 763 2659 2665
intro 2666
mp 664 907 907
intro 2668
intro 2669
mp 765 907 2670
intro 2671
dne 2672
mp 664 2667 2673
intro 2674
mp 767 907 907
intro 2676
intro 2677
mp 769 907 2678
intro 2679
dne 2680
= 0 17
imp 2682 89
spec 2637 17 2638
mp 1992 2684 1996
subst 196 0 17 907 2406
mp 393 907 2686
intro 2687
mp 2683 2685 2688
mp 399 2681 2689
mp 766 2675 2690
mp 109 907 2691
intro 2692
mp 395 907 907
intro 2694
intro 2695
mp 410 907 2696
intro 2697
dne 2698
mp 393 2699 907
subst 449 1 117 2700 1769
mp 758 907 907
intro 2702
intro 2703
mp 769 907 2704
intro 2705
dne 2706
mp 393 2707 907
subst 555 117 1 2701 2708
mp 109 907 2709
intro 2710
mp 2441 2693 2711
intro 2712
dne 2713
intro 2714
intro 2715
gen 2716
gen 2717
gen 2718
gen 2719
mp 776 2440 2720
intro 2721
imp 698 89
+ 132 1014
+ 17 1016
= 2724 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
= 534 734
imp 2733 89
all 2734
imp 2735 89
imp 2218 555
imp 2736 2737
imp 2732 2738
+ 117 1026
+ 17 1028
= 2740 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2274 109
imp 2257 2749
imp 2748 2750
all 2751
spec 669 132 907
spec 2752 5 2753
spec 2739 1 2754
= 736 1890
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
+ 283 737
= 1889 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
+ 734 1016
= 2724 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
+ 734 1014
= 2779 2725
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 2732
imp 2778 2787
+ 117 1028
= 2287 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
= 2287 2741
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2748 2803
imp 2796 2804
all 2805
* 2537 5
+ 132 2807
* 2537 1
+ 117 2809
= 2808 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
+ 117 2807
+ 17 2809
= 2818 2819
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
= 2808 2819
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2826 2833
imp 2817 2834
all 2835
all 2836
spec 315 132 907
spec 2837 5 2838
spec 2806 117 2839
spec 2788 1 2840
imp 2191 961
= 2219 283
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 2218 2847
imp 2848 89
imp 2197 2849
imp 2850 89
imp 2842 2851
imp 2852 89
+ 17 1014
= 2854 2771
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2853 2861
spec 1955 132 1956
spec 2862 5 2863
mp 720 2864 907
mp 2770 2841 2865
+ 283 1016
= 2779 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
= 1015 2725
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 2786
imp 2874 2882
+ 1013 1026
= 2884 2789
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
= 2884 2741
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2748 2898
imp 2891 2899
all 2900
spec 2837 117 2838
spec 2901 17 2902
spec 2883 1 2903
mp 745 2904 907
+ 17 735
= 2906 738
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
+ 117 1014
= 2914 2725
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
+ 117 1016
= 2854 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2921 2929
+ 17 1026
= 2931 2789
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2748 2938
all 2939
spec 339 132 907
spec 2940 1 2941
spec 2930 17 2942
imp 2191 394
= 2219 132
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 2218 2949
imp 2950 89
imp 2197 2951
imp 2952 89
imp 2944 2953
imp 2954 89
= 2854 2867
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2955 2962
spec 983 132 984
spec 2963 1 2964
mp 733 2965 907
mp 2913 2943 2966
mp 1904 2905 2967
mp 2762 2866 2968
mp 1897 2755 2969
mp 717 907 907
intro 2971
intro 2972
mp 719 907 2973
intro 2974
dne 2975
= 0 132
imp 2977 89
= 2 283
imp 2979 89
all 2980
imp 2981 89
spec 2637 132 2638
spec 102 132 907
mp 2982 2983 2984
subst 196 0 132 907 2406
mp 698 907 2986
intro 2987
mp 2978 2985 2988
mp 704 2976 2989
mp 708 907 907
intro 2991
intro 2992
mp 715 2990 2993
intro 2994
dne 2995
mp 708 2970 2996
mp 730 907 907
intro 2998
intro 2999
mp 732 907 3000
intro 3001
dne 3002
mp 704 3003 2989
mp 548 907 907
intro 3005
intro 3006
mp 728 3004 3007
intro 3008
dne 3009
mp 548 2997 3010
mp 109 907 3011
intro 3012
mp 721 907 907
intro 3014
intro 3015
mp 732 907 3016
intro 3017
dne 3018
mp 698 3019 907
subst 449 1 17 3020 1769
+ 283 681
+ 132 48
= 3022 3023
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 2451
imp 2451 3030
imp 3032 89
imp 3031 3033
+ 734 681
= 3035 683
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 2481
imp 2481 3042
imp 3044 89
imp 3043 3045
imp 3046 89
spec 696 117 907
spec 3047 17 3048
mp 3031 907 907
intro 3050
intro 3051
mp 3034 3049 3052
intro 3053
dne 3054
+ 734 69
+ 283 70
= 3056 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
subst 3064 132 0 907 907
mp 3030 3055 3065
subst 2481 17 1 3021 3066
mp 700 907 907
intro 3068
intro 3069
mp 719 907 3070
intro 3071
dne 3072
mp 698 3073 907
subst 555 117 1 3067 3074
mp 109 907 3075
intro 3076
mp 2723 3013 3077
intro 3078
dne 3079
intro 3080
mp 746 907 3081
= 1889 738
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
= 736 1005
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
= 2779 1017
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 2732 2786
imp 3103 3104
spec 2901 5 2902
spec 3105 17 3106
= 2854 1017
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 2732 3114
spec 2940 5 2941
spec 3115 117 3116
mp 2770 3117 2865
mp 3096 3107 3118
refl 5
law 3120
subst 418 5 1 907 3121
subst 2962 1 5 3122 2966
mp 3089 3119 3123
intro 3124
mp 747 3082 3125
intro 3126
intro 3127
intro 3128
gen 3129
gen 3130
gen 3131
gen 3132
gen 3133
mp 757 2722 3134
intro 3135
* 0 17
+ 132 3137
= 3138 1
= 682 1
+ 17 0
add0 17
law 3142
= 682 118
spec 49 1 907
refl 683
law 3146
subst 3144 48 0 3145 3147
subst 3140 3141 17 3143 3148
subst 3139 683 17 3149 907
= 1 3138
+ 117 0
add0 117
law 3153
= 3138 133
spec 49 5 907
refl 682
law 3157
subst 3155 681 0 3156 3158
subst 3139 3152 117 3154 3159
subst 3151 682 117 3160 3158
subst 2481 682 17 3150 3161
mp 2451 907 3162
intro 3163
gen 3164
mp 686 907 3165
intro 3166
dne 3167
mp 37 907 3168
intro 3169
gen 3170
mp 689 907 3171
intro 3172
dne 3173
intro 3174
mp 691 907 3175
+ 132 681
= 3177 683
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
+ 17 681
= 3185 683
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
spec 679 0 907
spec 3192 5 3193
subst 3184 5 1 907 3194
intro 3195
mp 692 3176 3196
intro 3197
gen 3198
gen 3199
mp 697 3136 3200
intro 3201
+ 5 2414
+ 5 70
= 3203 3204
imp 3205 89
all 3206
imp 3207 89
spec 676 0 907
+ 1 2410
= 3210 3210
spec 3206 0 907
refl 3210
law 3213
mp 3211 3212 3214
intro 3215
mp 3208 3209 3216
intro 3217
gen 3218
gen 3219
mp 680 3202 3220
intro 3221
= 8 117
imp 3223 89
all 3224
imp 3225 89
imp 3226 555
imp 126 3227
spec 219 5 907
spec 3228 1 3229
+ 5 132
= 534 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 126
imp 310 3236
+ 5 283
= 174 3238
imp 3239 89
all 3240
imp 3241 89
imp 3242 113
imp 1897 3243
all 3244
spec 659 17 907
spec 3245 5 3246
spec 3237 1 3247
mp 327 3248 907
= 118 651
imp 3250 89
all 3251
imp 3252 89
= 133 5
imp 3254 89
all 3255
imp 3256 89
= 534 5
imp 3258 89
all 3259
imp 3260 89
imp 3257 3261
imp 2120 3262
= 513 17
imp 3264 89
all 3265
imp 3266 89
imp 113 1980
imp 3267 3268
all 3269
spec 130 6 907
spec 3270 17 3271
spec 3263 42 3272
mp 664 3273 907
= 25 42
spec 3251 1 907
+ 1 117
= 118 3277
spec 15 17 907
spec 3278 1 3279
mp 3275 3276 3280
intro 3281
mp 3253 3274 3282
mp 655 3249 3283
mp 113 3230 3284
= 7 605
imp 3286 89
all 3287
imp 3288 89
= 174 3231
imp 3290 89
all 3291
imp 3292 89
imp 3293 113
imp 303 3294
spec 3245 1 3246
spec 3295 5 3296
+ 132 286
= 2045 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 310 3305
= 2906 1005
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 1897 3313
all 3314
spec 339 17 907
spec 3315 5 3316
spec 3306 1 3317
mp 327 3318 907
mp 336 3297 3319
= 118 605
imp 3321 89
all 3322
imp 3323 89
imp 3257 191
imp 1855 3325
+ 5 17
imp 113 3261
imp 1851 3328
all 3329
spec 130 198 907
spec 3330 17 3331
spec 3326 3327 3332
mp 378 3333 907
= 18 3327
spec 3322 5 907
spec 3278 5 3279
mp 3335 3336 3337
intro 3338
mp 3324 3334 3339
mp 3289 3320 3340
mp 209 3285 3341
intro 3342
intro 3343
intro 3344
gen 3345
gen 3346
gen 3347
mp 670 3222 3348
intro 3349
= 174 17
imp 3351 89
all 3352
imp 3353 89
spec 186 5 907
+ 651 1
= 3356 17
imp 3357 89
all 3358
imp 3359 89
= 534 603
imp 3361 89
all 3362
imp 3363 89
+ 603 1
= 3365 5
imp 3366 89
all 3367
imp 3368 89
imp 3369 3261
imp 3364 3370
spec 3270 42 3271
spec 3371 5 3372
mp 655 3373 907
imp 191 3369
imp 303 3375
+ 17 283
+ 3377 1
= 3378 5
imp 3379 89
all 3380
imp 3381 89
imp 191 3382
imp 1897 3383
all 3384
spec 649 17 907
spec 3385 1 3386
spec 3376 5 3387
mp 336 3388 3319
imp 126 89
imp 3390 378
spec 510 5 907
spec 3391 1 3392
mp 205 3393 907
mp 427 3389 3394
mp 3360 3374 3395
mp 3354 3355 3396
intro 3397
dne 3398
intro 3399
intro 3400
gen 3401
gen 3402
gen 3403
mp 660 3350 3404
intro 3405
= 25 173
imp 3407 89
all 3408
imp 3409 89
= 118 356
imp 3411 89
all 3412
imp 3413 89
imp 3261 126
imp 3414 3415
= 133 17
imp 3417 89
all 3418
imp 3419 89
imp 113 3257
imp 3420 3421
all 3422
spec 130 5 907
spec 3423 6 3424
spec 3416 1 3425
spec 107 5 907
mp 3410 3426 3427
mp 191 3428 907
+ 117 132
+ 3430 1
= 3431 17
imp 3432 89
all 3433
imp 3434 89
= 164 17
imp 3436 89
all 3437
imp 3438 89
= 3431 140
imp 3440 89
all 3441
imp 3442 89
+ 132 283
+ 3444 1
= 3445 138
imp 3446 89
all 3447
imp 3448 89
= 139 5
imp 3450 89
all 3451
imp 3452 89
= 3445 5
imp 3454 89
all 3455
imp 3456 89
imp 3453 3457
imp 3449 3458
+ 283 734
+ 3460 1
= 3461 17
imp 3462 89
all 3463
imp 3464 89
= 3461 5
imp 3466 89
all 3467
imp 3468 89
imp 113 3469
imp 3465 3470
all 3471
spec 130 605 907
spec 3472 25 3473
spec 3459 5 3474
= 118 117
imp 3476 89
all 3477
imp 3478 89
= 133 132
imp 3480 89
all 3481
imp 3482 89
= 1219 5
imp 3484 89
all 3485
imp 3486 89
+ 132 5
= 3445 3488
imp 3489 89
all 3490
imp 3491 89
imp 3487 3492
imp 3483 3493
= 1219 283
imp 3495 89
all 3496
imp 3497 89
+ 283 17
+ 3499 1
+ 283 5
= 3500 3501
imp 3502 89
all 3503
imp 3504 89
imp 113 3505
imp 3498 3506
all 3507
+ 734 1
= 3509 117
imp 3510 89
all 3511
imp 3512 89
+ 734 17
+ 3514 1
= 3515 140
imp 3516 89
all 3517
imp 3518 89
imp 113 3519
imp 3513 3520
all 3521
all 3522
spec 149 17 907
spec 3523 17 3524
spec 3508 117 3525
spec 3494 1 3526
spec 97 17 907
mp 3479 3527 3528
= 286 5
imp 3530 89
all 3531
imp 3532 89
imp 197 3487
imp 3533 3534
spec 601 117 907
spec 3535 1 3536
+ 138 286
= 285 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 2326
imp 2326 3545
imp 3547 89
imp 3546 3548
+ 3499 737
= 736 3550
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 3533
imp 3533 3557
imp 3559 89
imp 3558 3560
imp 3561 89
+ 624 1016
= 2914 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
= 737 5
imp 3571 89
all 3572
imp 3573 89
imp 3570 3574
imp 3574 3570
imp 3576 89
imp 3575 3577
imp 3578 89
all 3579
spec 639 117 907
spec 3580 17 3581
spec 3562 1 3582
mp 3546 907 907
intro 3584
intro 3585
mp 3549 3583 3586
intro 3587
dne 3588
= 1 140
refl 25
law 3591
subst 3590 25 5 907 3592
subst 2762 5 25 3593 907
mp 3545 3589 3594
mp 2326 3537 3595
mp 197 3596 907
mp 3257 3529 3597
mp 3443 3475 3598
= 140 1
imp 3600 3453
spec 115 25 907
spec 3601 5 3602
mp 110 3603 907
mp 3439 3599 3604
intro 3605
= 117 1
imp 3607 89
imp 1980 3608
spec 194 17 907
spec 3609 5 3610
mp 1851 3611 907
= 3152 1
= 3152 118
subst 449 1 0 907 1769
refl 3141
law 3616
subst 3614 0 1 3615 3617
subst 3613 25 5 907 3618
= 1 3152
subst 3620 3141 17 3143 3617
subst 3607 3141 5 3619 3621
mp 37 3612 3622
intro 3623
mp 197 3606 3624
mp 3435 907 3625
intro 3626
gen 3627
mp 112 3429 3628
intro 3629
dne 3630
intro 3631
intro 3632
gen 3633
gen 3634
gen 3635
mp 650 3406 3636
intro 3637
imp 2333 2326
spec 281 17 907
spec 3639 1 3640
+ 624 317
+ 3152 319
= 3642 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
+ 605 284
+ 3141 286
= 3651 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
= 295 2134
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3659 3666
+ 603 735
+ 605 737
= 3668 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 1012
all 3677
+ 603 1014
+ 605 1016
= 3679 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
= 2724 2922
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3687 3694
all 3695
all 3696
spec 617 17 907
spec 3697 1 3698
spec 3678 0 3699
spec 3667 5 3700
+ 132 117
+ 3702 284
= 3703 296
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
+ 5 0
= 1 3141
add0 5
law 3713
refl 3711
law 3715
subst 3712 3711 5 3714 3716
refl 8
law 3718
spec 3306 8 3317
mp 632 3720 907
subst 3305 8 8 3719 3721
subst 3710 5 3711 3717 3722
mp 3650 3701 3723
mp 2033 3641 3724
intro 3725
mp 633 907 3726
= 3642 329
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
+ 3702 286
= 2045 3735
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3710 3742
spec 3315 8 3316
spec 3743 5 3744
+ 132 0
+ 3746 286
= 2045 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3666 3659
imp 1012 3676
all 3756
imp 3694 3687
all 3758
all 3759
spec 622 17 907
spec 3760 1 3761
spec 3757 0 3762
spec 3755 5 3763
spec 2334 1 2335
mp 256 3765 907
mp 2033 3764 3766
subst 3754 8 8 3719 3767
subst 3710 3711 5 3714 3768
mp 3734 3745 3769
intro 3770
mp 634 3727 3771
intro 3772
gen 3773
gen 3774
gen 3775
mp 640 3638 3776
intro 3777
+ 117 283
+ 3779 735
+ 3430 737
= 3780 3781
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
+ 132 734
+ 3789 1014
+ 3444 1016
= 3790 3791
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
+ 3779 1051
= 3799 3781
imp 3800 89
all 3801
imp 3802 89
spec 3796 5 907
spec 3801 1 907
= 3799 1
+ 17 285
+ 117 1058
= 3808 1
+ 17 287
+ 117 1004
= 3811 1
* 1 283
+ 3813 605
+ 3430 735
= 1 3815
= 3815 1
+ 605 3813
+ 3430 1229
= 3819 1
+ 3813 117
+ 17 3821
+ 1229 1
+ 117 3823
+ 1229 118
= 3824 3825
+ 132 8
+ 5 133
= 3827 3828
all 3829
spec 34 17 907
spec 3830 3813 3831
spec 3826 117 3832
+ 117 3813
+ 17 3834
+ 132 1229
+ 117 3836
= 3837 118
spec 1075 3813 1076
refl 3835
law 3840
subst 3838 3834 3821 3839 3841
+ 117 133
= 3431 3843
+ 3488 1
= 3845 3827
all 3846
spec 23 17 907
spec 3847 117 3848
spec 3844 3813 3849
subst 3820 3835 3822 3842 3850
subst 3820 3822 3814 3833 3851
= 3815 3431
= 737 1095
spec 66 283 907
spec 3854 1 3855
refl 606
law 3857
subst 3853 286 3813 3856 3858
subst 3817 3818 3814 3852 3859
subst 3816 606 3814 3860 3858
= 3811 118
= 1004 133
subst 3863 286 3813 3856 1205
subst 1060 3834 3821 3839 3864
refl 3810
law 3866
subst 3862 287 3821 3865 3867
subst 3812 3822 3814 3833 3868
subst 3812 3814 606 3861 3869
= 3808 118
refl 3807
law 3872
subst 3871 285 287 907 3873
subst 3809 3810 606 3870 3874
* 5 283
+ 3876 603
= 1 3808
+ 3876 132
+ 17 3879
+ 1066 1
+ 117 3881
+ 1066 118
= 3882 3883
spec 3830 3876 3831
spec 3884 132 3885
+ 132 3876
spec 1221 3876 1222
= 1058 1219
spec 3854 5 3855
refl 285
law 3891
subst 3889 284 3876 3890 3892
subst 1059 3887 3879 3888 3893
subst 3871 285 3879 3894 3873
subst 3809 3880 3877 3886 3895
subst 3878 3807 3877 3896 3873
+ 603 3876
+ 3779 1066
= 3899 1
+ 17 3887
+ 283 1066
+ 117 3902
= 3903 118
refl 3901
law 3905
subst 3904 3887 3879 3888 3906
+ 3779 1
+ 117 1219
= 3908 3909
spec 3847 132 3848
spec 3910 3876 3911
subst 3900 3901 3880 3907 3912
subst 3900 3880 3877 3886 3913
= 3799 3908
refl 604
law 3916
subst 3915 284 3876 3890 3917
subst 3806 3898 3877 3914 3918
subst 3806 3877 3807 3897 3919
subst 3806 3807 606 3875 3920
mp 607 3805 3921
intro 3922
mp 3803 3804 3923
intro 3924
mp 3798 907 3925
intro 3926
gen 3927
mp 290 907 3928
intro 3929
dne 3930
mp 3788 907 3931
intro 3932
gen 3933
mp 293 907 3934
intro 3935
dne 3936
intro 3937
gen 3938
gen 3939
gen 3940
gen 3941
mp 623 3778 3942
intro 3943
= 1058 738
imp 3945 89
all 3946
imp 3947 89
spec 2872 5 907
spec 3946 1 907
= 3807 3810
+ 1 1058
+ 1 1004
= 3952 3953
= 1058 1004
imp 3954 3955
+ 734 1054
+ 1 3957
= 3958 13
= 3957 5
imp 3959 3960
all 3961
spec 46 285 907
spec 3962 287 3963
spec 3956 17 3964
= 1 3811
subst 3966 3810 3814 3869 3867
subst 3817 3814 3810 3967 3860
subst 3806 606 3810 3968 907
= 1 3799
subst 3970 604 3877 3919 3917
subst 3809 3877 604 3971 3896
subst 3809 604 3810 3969 3972
mp 3951 3965 3973
mp 288 3950 3974
intro 3975
mp 3948 3949 3976
intro 3977
mp 2874 907 3978
intro 3979
gen 3980
mp 609 907 3981
intro 3982
dne 3983
mp 745 907 3984
intro 3985
gen 3986
mp 612 907 3987
intro 3988
dne 3989
intro 3990
gen 3991
gen 3992
gen 3993
gen 3994
mp 618 3944 3995
intro 3996
+ 153 1
= 3998 17
imp 3999 89
all 4000
imp 4001 89
= 118 153
imp 4003 89
all 4004
imp 4005 89
= 133 151
imp 4007 89
all 4008
imp 4009 89
= 152 5
imp 4011 89
all 4012
imp 4013 89
imp 4014 3257
imp 4010 4015
= 1219 17
imp 4017 89
all 4018
imp 4019 89
imp 113 3487
imp 4020 4021
all 4022
spec 130 17 907
spec 4023 70 4024
spec 4016 5 4025
= 133 317
imp 4027 89
all 4028
imp 4029 89
imp 348 4030
spec 597 17 907
spec 4031 1 4032
spec 2637 1 2638
spec 102 1 907
mp 102 4034 4035
subst 196 0 1 907 2406
mp 196 907 4037
intro 4038
mp 1744 4036 4039
mp 348 4033 4040
mp 4006 4026 4041
= 153 1
imp 4043 4014
spec 115 70 907
spec 4044 5 4045
mp 276 4046 907
mp 4002 4042 4047
intro 4048
mul0 17
law 4050
= 153 244
refl 70
law 4053
subst 4052 1 0 907 4054
subst 4043 2414 0 4051 4055
= 1 153
subst 4057 70 5 907 4054
subst 555 70 0 4056 4058
mp 417 907 4059
intro 4060
mp 197 4049 4061
mp 122 907 4062
intro 4063
gen 4064
mp 278 907 4065
intro 4066
dne 4067
intro 4068
intro 4069
gen 4070
gen 4071
mp 602 3997 4072
intro 4073
* 17 51
+ 4075 1
= 4076 69
imp 4077 89
all 4078
imp 4079 89
= 25 4075
imp 4081 89
all 4082
imp 4083 89
* 117 51
= 118 4085
imp 4086 89
all 4087
imp 4088 89
+ 4085 1
= 4090 5
imp 4091 89
all 4092
imp 4093 89
imp 4094 126
imp 4089 4095
* 5 51
spec 3423 4097 3424
spec 4096 59 4098
= 5 4097
imp 555 126
spec 115 5 907
spec 4101 4097 4102
= 1 4075
spec 53 5 907
refl 4097
law 4106
subst 4104 4097 5 4105 4107
mp 4100 4103 4108
mp 4084 4099 4109
= 25 17
imp 4111 89
all 4112
imp 4113 89
= 4090 153
imp 4115 89
all 4116
imp 4117 89
imp 348 4118
imp 3479 4119
= 152 317
imp 4121 89
all 4122
imp 4123 89
imp 113 4124
imp 3483 4125
all 4126
= 1219 117
imp 4128 89
all 4129
imp 4130 89
+ 2470 1
= 4132 153
imp 4133 89
all 4134
imp 4135 89
imp 113 4136
imp 4131 4137
all 4138
all 4139
spec 162 5 907
spec 4140 5 4141
spec 4127 51 4142
spec 4120 1 4143
spec 97 5 907
mp 4114 4144 4145
mp 348 4146 907
mp 4080 4110 4147
intro 4148
gen 4149
gen 4150
mp 598 4074 4151
intro 4152
= 3998 132
imp 4154 89
imp 480 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 399 4160
imp 4161 89
imp 2063 4162
imp 4163 89
imp 4164 89
all 4165
= 379 283
imp 4167 89
imp 378 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 423 4173
imp 4174 89
imp 499 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
spec 507 17 907
spec 4180 5 4181
= 318 952
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
spec 4187 1 907
+ 117 2414
= 3204 4191
spec 582 0 907
= 267 1
+ 153 17
= 4195 1
* 117 0
+ 132 4197
= 1 4198
= 4198 1
= 4198 133
refl 4191
law 4202
subst 4201 2414 0 4051 4203
subst 4200 3152 117 3154 4204
subst 4199 4191 117 4205 4203
= 152 283
imp 4207 89
imp 548 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 2087 4213
imp 4214 89
imp 2382 4215
imp 4216 89
imp 2082 961
= 2088 283
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 480 4223
imp 4224 89
imp 2087 4225
imp 4226 89
imp 4218 4227
imp 4228 89
imp 4229 4154
imp 4217 4230
imp 698 417
= 4132 734
imp 4233 89
imp 2218 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 704 4239
imp 4240 89
imp 4232 4241
imp 4242 89
imp 698 1933
= 722 734
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 548 4249
imp 4250 89
imp 704 4251
imp 4252 89
imp 4244 4253
imp 4254 89
imp 4255 550
imp 4243 4256
all 4257
= 482 1013
imp 4259 89
imp 480 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 399 4265
imp 4266 89
imp 476 4267
imp 4268 89
= 1 734
imp 393 4270
= 400 1013
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 378 4276
imp 4277 89
imp 399 4278
imp 4279 89
imp 4271 4280
imp 4281 89
= 379 734
imp 4282 4283
imp 4269 4284
all 4285
all 4286
spec 578 117 907
spec 4287 17 4288
spec 4258 1 4289
spec 4231 5 4290
mp 4164 4291 907
mp 770 4292 907
subst 4196 117 4191 4206 4293
+ 1080 5
= 1 4195
= 4195 42
refl 428
law 4298
subst 4297 70 1080 1130 4299
subst 4296 428 4295 4300 4299
+ 5 1080
spec 15 5 907
spec 3275 1080 4303
= 267 25
refl 3204
law 4306
subst 4305 70 1080 1130 4307
subst 4194 4302 4295 4304 4308
subst 4194 4295 428 4301 4309
subst 4194 428 4191 4294 4310
mp 4192 4193 4311
intro 4312
mp 584 4190 4313
intro 4314
mp 4189 907 4315
intro 4316
gen 4317
mp 4166 4182 4318
intro 4319
dne 4320
intro 4321
gen 4322
gen 4323
gen 4324
mp 591 4153 4325
intro 4326
imp 2082 393
+ 539 1
= 4329 283
imp 4330 89
imp 548 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 2087 4336
imp 4337 89
imp 4328 4338
imp 4339 89
imp 4229 486
imp 4340 4341
imp 2087 4342
imp 4255 553
imp 4243 4344
imp 704 4345
all 4346
imp 4283 89
imp 378 4348
imp 4349 89
imp 4282 4350
imp 4269 4351
imp 399 4352
all 4353
all 4354
spec 572 117 907
spec 4355 17 4356
spec 4347 5 4357
spec 4343 1 4358
mp 399 4359 2689
mp 493 4360 907
mp 411 4361 907
mp 380 907 907
intro 4363
intro 4364
mp 382 4362 4365
intro 4366
dne 4367
mp 380 907 4368
intro 4369
+ 481 5
= 4371 1
spec 3 1 907
= 4371 13
= 481 1
= 481 1080
refl 69
law 4377
subst 4376 17 0 907 4378
subst 4375 681 0 3156 4379
refl 379
law 4381
subst 4374 69 0 4380 4382
subst 4372 2 1 4373 4383
subst 4372 1 117 2700 4384
mp 380 907 4385
intro 4386
mp 2441 4370 4387
intro 4388
dne 4389
intro 4390
intro 4391
gen 4392
gen 4393
gen 4394
gen 4395
mp 579 4327 4396
intro 4397
mp 490 907 907
intro 4399
intro 4400
mp 492 907 4401
intro 4402
dne 4403
mp 399 4404 907
= 4371 132
imp 4406 89
imp 1855 4407
imp 4408 89
* 283 132
+ 4410 1
= 4411 734
imp 4412 89
imp 2218 4413
imp 4414 89
= 5 17
imp 4416 89
imp 3607 4417
+ 539 5
= 4419 283
imp 4420 89
imp 708 4421
imp 4422 89
+ 4410 17
= 4424 734
imp 4425 89
imp 2736 4426
imp 4427 89
imp 2480 2532
imp 4428 4429
= 513 1013
imp 4431 89
all 4432
imp 4433 89
* 734 283
+ 4435 117
= 4436 1013
imp 4437 89
imp 4434 4438
imp 4439 89
= 283 5
imp 4441 3608
imp 4442 89
imp 2503 4443
imp 4440 4444
all 4445
* 1013 734
+ 4447 17
= 4448 1025
imp 4449 89
imp 2514 4450
imp 4451 89
= 734 5
imp 4453 556
imp 4454 89
imp 2529 4455
imp 4452 4456
all 4457
all 4458
spec 2561 117 2578
spec 4459 5 4460
spec 4446 1 4461
spec 4430 17 4462
mp 4423 4463 907
mp 2453 4464 907
mp 4416 907 907
intro 4466
intro 4467
mp 4418 4465 4468
intro 4469
dne 4470
subst 4415 5 17 4471 907
intro 4472
mp 2453 4473 2594
mp 544 907 4474
intro 4475
gen 4476
mp 2446 907 4477
intro 4478
dne 4479
intro 4480
mp 2447 4481 2608
intro 4482
mp 1855 4483 2616
intro 4484
mp 2087 2629 907
mp 2450 4485 4486
intro 4487
mp 483 907 907
intro 4489
intro 4490
mp 485 907 4491
intro 4492
dne 4493
mp 483 4488 4494
intro 4495
mp 480 907 907
intro 4497
intro 4498
mp 485 907 4499
intro 4500
dne 4501
mp 480 4496 4502
intro 4503
mp 486 4504 907
mp 4409 907 4505
intro 4506
gen 4507
mp 488 4405 4508
intro 4509
dne 4510
intro 4511
intro 4512
intro 4513
gen 4514
gen 4515
gen 4516
gen 4517
mp 573 4398 4518
intro 4519
= 283 198
imp 4521 89
all 4522
spec 349 132 907
spec 1982 132 1987
mp 1972 4525 1997
intro 2592
intro 4527
mp 543 907 4528
intro 4529
dne 4530
mp 538 4526 4531
mp 704 4524 4532
= 132 17
imp 554 89
imp 4534 4535
imp 4536 89
= 513 6
imp 4538 89
all 4539
imp 4540 89
* 198 132
+ 4542 117
= 4543 734
imp 4544 89
imp 4541 4545
imp 4546 89
* 198 17
+ 4548 5
= 4549 734
imp 4550 89
imp 178 4551
imp 4552 89
= 118 283
imp 4554 89
all 4555
imp 4556 89
= 3509 5
imp 4558 89
all 4559
imp 4560 89
= 8 734
imp 4562 89
all 4563
imp 4564 89
imp 4565 2504
imp 4561 4566
spec 219 132 907
spec 4567 17 4568
= 534 173
imp 4570 89
all 4571
imp 4572 89
* 6 117
+ 4574 17
= 4575 1013
+ 58 132
= 4577 1013
= 8 132
imp 4579 89
all 4580
imp 4581 89
imp 4578 4582
imp 4576 4583
imp 4573 4584
= 513 356
imp 4586 89
all 4587
imp 4588 89
* 173 5
+ 4590 117
= 4591 1025
* 173 1
+ 4593 283
= 4594 1025
imp 4595 209
imp 4592 4596
imp 4589 4597
all 4598
= 2465 512
imp 4600 89
all 4601
imp 4602 89
* 356 5
+ 4604 132
= 4605 2537
+ 361 17
= 4607 2537
imp 4608 209
imp 4606 4609
imp 4603 4610
all 4611
all 4612
= 520 2562
= 523 2562
imp 4615 209
imp 4614 4616
imp 518 4617
all 4618
all 4619
all 4620
v n11
= 520 4622
= 523 4622
imp 4624 209
imp 4623 4625
imp 518 4626
all 4627
all 4628
all 4629
all 4630
spec 532 734 907
spec 4631 1 4632
spec 4621 5 4633
spec 4613 117 4634
spec 4599 17 4635
spec 4585 132 4636
mp 178 4637 907
mp 4550 4638 907
mp 4544 4639 907
mp 4131 4569 4640
= 2465 173
imp 4642 89
all 4643
imp 4644 89
* 6 283
+ 4646 132
= 4647 1013
+ 58 17
= 4649 1013
imp 4650 4565
imp 4648 4651
imp 4645 4652
= 2488 356
imp 4654 89
all 4655
imp 4656 89
+ 4590 283
= 4658 1025
+ 4593 117
= 4660 1025
imp 4661 209
imp 4659 4662
imp 4657 4663
all 4664
s 1013
+ 4666 1
= 4667 512
imp 4668 89
all 4669
imp 4670 89
+ 4604 734
= 4672 2537
imp 4673 4609
imp 4671 4674
all 4675
all 4676
spec 4621 117 4633
spec 4677 5 4678
spec 4665 132 4679
spec 4653 17 4680
mp 4541 4681 907
mp 4544 4682 907
mp 4550 4683 907
mp 4557 4641 4684
mp 4534 907 4685
+ 4542 5
= 4543 4687
= 1074 42
imp 4689 4534
= 1220 13
imp 4691 4441
all 4692
spec 46 117 907
spec 4693 5 4694
spec 4690 4542 4695
= 4647 1
= 1013 1
= 4575 4649
refl 132
law 4700
subst 1933 132 17 4685 4701
refl 4549
law 4703
subst 4699 17 132 4702 4704
= 1 4575
subst 4706 4549 734 907 4704
subst 4698 4549 4687 4705 4707
subst 4697 734 4687 4708 907
mp 4688 4696 4709
mp 554 4686 4710
intro 4711
intro 4712
mp 4550 907 907
intro 4714
intro 4715
mp 4552 907 4716
intro 4717
dne 4718
mp 4550 4713 4719
intro 4720
mp 178 907 907
intro 4722
intro 4723
mp 4552 907 4724
intro 4725
dne 4726
mp 178 4721 4727
intro 4728
+ 1106 17
= 4730 1013
imp 4731 89
imp 3261 4732
imp 4733 89
subst 4734 283 198 907 907
mp 4553 4729 4735
intro 4736
mp 4544 907 907
intro 4738
intro 4739
mp 4546 907 4740
intro 4741
dne 4742
mp 4544 4737 4743
intro 4744
mp 4541 907 907
intro 4746
intro 4747
mp 4546 907 4748
intro 4749
dne 4750
mp 4541 4745 4751
intro 4752
= 2465 5
imp 4754 89
all 4755
imp 4756 89
+ 3813 132
= 4758 1013
imp 4759 89
imp 4757 4760
imp 4761 89
subst 4762 283 198 907 907
mp 4547 4753 4763
mp 4537 907 4764
intro 4765
gen 4766
mp 4523 4533 4767
intro 4768
dne 4769
intro 4770
intro 4771
gen 4772
gen 4773
gen 4774
gen 4775
gen 4776
gen 4777
mp 566 4520 4778
intro 4779
* 514 17
+ 4781 132
s 4782
+ 4783 1
= 4784 4782
imp 4785 89
all 4786
imp 4787 89
spec 186 520 907
* 514 5
+ 4790 117
+ 4791 1
= 4792 4782
imp 4793 89
all 4794
imp 4795 89
= 4784 4791
imp 4797 89
all 4798
imp 4799 89
* 2487 117
+ 4801 283
s 4802
+ 4803 1
* 2487 17
+ 4805 132
= 4804 4806
imp 4807 89
all 4808
imp 4809 89
+ 4806 1
= 4811 5
imp 4812 89
all 4813
imp 4814 89
= 4804 5
imp 4816 89
all 4817
imp 4818 89
imp 4815 4819
imp 4810 4820
* 4666 132
+ 4822 734
s 4823
+ 4824 1
= 4825 17
imp 4826 89
all 4827
imp 4828 89
= 4825 5
imp 4830 89
all 4831
imp 4832 89
imp 113 4833
imp 4829 4834
all 4835
s 520
spec 130 4837 907
spec 4836 523 4838
spec 4821 520 4839
+ 4781 514
+ 4841 1
= 4842 4791
imp 4843 89
all 4844
imp 4845 89
= 4784 4841
imp 4847 89
all 4848
imp 4849 89
+ 4801 2487
= 4804 4851
imp 4852 89
all 4853
imp 4854 89
+ 4851 1
= 4856 5
imp 4857 89
all 4858
imp 4859 89
imp 4860 4819
imp 4855 4861
+ 519 512
spec 4836 4863 4838
spec 4862 523 4864
+ 4781 512
+ 4866 1
= 4867 4841
imp 4868 89
all 4869
imp 4870 89
= 4784 4866
imp 4872 89
all 4873
imp 4874 89
+ 4801 514
= 4804 4876
imp 4877 89
all 4878
imp 4879 89
+ 4876 1
= 4881 5
imp 4882 89
all 4883
imp 4884 89
imp 4885 4819
imp 4880 4886
+ 519 356
spec 4836 4888 4838
spec 4887 4863 4889
= 4837 4888
= 4783 1
imp 4892 4819
spec 115 4837 907
spec 4893 4888 4894
= 1 4866
addS 519 117
law 4897
refl 4888
law 4899
subst 4896 4888 4837 4898 4900
mp 4891 4895 4901
mp 4875 4890 4902
+ 4781 1
= 4904 4781
imp 4905 89
all 4906
imp 4907 89
+ 4801 1
= 4909 4801
imp 4910 89
all 4911
imp 4912 89
+ 4801 5
= 4881 4914
imp 4915 89
all 4916
imp 4917 89
imp 4757 4918
imp 4913 4919
+ 4822 1
= 4921 4822
imp 4922 89
all 4923
imp 4924 89
+ 4822 17
+ 4926 1
+ 4822 5
= 4927 4928
imp 4929 89
all 4930
imp 4931 89
imp 113 4932
imp 4925 4933
all 4934
s 1025
* 4936 283
+ 4937 1
= 4938 117
imp 4939 89
all 4940
imp 4941 89
+ 4937 17
+ 4943 1
= 4944 140
imp 4945 89
all 4946
imp 4947 89
imp 113 4948
imp 4942 4949
all 4950
all 4951
spec 149 519 907
spec 4952 519 4953
spec 4935 356 4954
spec 4920 512 4955
spec 97 519 907
mp 4908 4956 4957
mp 518 4958 907
mp 4871 4903 4959
mp 4850 4865 4960
+ 4790 1
= 4962 4791
imp 4963 89
all 4964
imp 4965 89
= 4842 4790
imp 4967 89
all 4968
imp 4969 89
= 4856 4805
imp 4971 89
all 4972
imp 4973 89
+ 4805 1
= 4975 5
imp 4976 89
all 4977
imp 4978 89
imp 4979 4860
imp 4974 4980
+ 4822 4666
+ 4982 1
= 4983 17
imp 4984 89
all 4985
imp 4986 89
= 4983 5
imp 4988 89
all 4989
imp 4990 89
imp 113 4991
imp 4987 4992
all 4993
spec 130 4863 907
spec 4994 522 4995
spec 4981 523 4996
* 514 173
+ 4998 1
= 4999 4790
imp 5000 89
all 5001
imp 5002 89
= 4842 4998
imp 5004 89
all 5005
imp 5006 89
* 2487 356
= 4856 5008
imp 5009 89
all 5010
imp 5011 89
+ 5008 1
= 5013 5
imp 5014 89
all 5015
imp 5016 89
imp 5017 4860
imp 5012 5018
* 512 6
spec 4994 5020 4995
spec 5019 522 5021
= 4863 5020
= 4841 1
imp 5024 4860
spec 115 4863 907
spec 5025 5020 5026
= 1 4998
mulS 512 5
law 5029
refl 5020
law 5031
subst 5028 5020 4863 5030 5032
mp 5023 5027 5033
mp 5007 5022 5034
= 2465 514
imp 5036 89
all 5037
imp 5038 89
= 2488 2487
imp 5040 89
all 5041
imp 5042 89
* 2487 5
= 5013 5044
imp 5045 89
all 5046
imp 5047 89
imp 3261 5048
imp 5043 5049
= 4667 4666
imp 5051 89
all 5052
imp 5053 89
* 4666 17
+ 5055 1
* 4666 5
= 5056 5057
imp 5058 89
all 5059
imp 5060 89
imp 113 5061
imp 5054 5062
all 5063
+ 4936 1
= 5065 117
imp 5066 89
all 5067
imp 5068 89
* 4936 17
+ 5070 1
= 5071 153
imp 5072 89
all 5073
imp 5074 89
imp 113 5075
imp 5069 5076
all 5077
all 5078
spec 162 512 907
spec 5079 512 5080
spec 5064 6 5081
spec 5050 1 5082
spec 97 512 907
mp 5039 5083 5084
mp 191 5085 907
mp 5003 5035 5086
mp 4970 4997 5087
= 523 523
spec 4964 17 907
refl 523
law 5091
mp 5089 5090 5092
intro 5093
mp 4966 5088 5094
mp 4846 4961 5095
mp 4800 4840 5096
= 523 520
= 4791 1
imp 5099 4815
spec 115 523 907
spec 5100 520 5101
= 1 4782
refl 520
law 5104
subst 5103 520 283 907 5105
subst 5099 283 520 5106 907
mp 5098 5102 5107
mp 4796 5097 5108
mp 4788 4789 5109
intro 5110
imp 209 89
spec 510 1 907
spec 509 5 5113
mp 5112 5114 907
mp 191 5111 5115
intro 5116
dne 5117
intro 5118
intro 5119
intro 5120
gen 5121
gen 5122
gen 5123
gen 5124
gen 5125
gen 5126
mp 533 4780 5127
intro 5128
imp 449 89
spec 215 1 907
spec 214 5 5131
imp 3390 3226
spec 211 5 907
spec 5133 1 5134
mp 205 5135 907
mp 209 5132 5136
spec 4101 1 4102
subst 449 1 5 907 1769
mp 109 5138 5139
mp 113 907 5140
intro 5141
mp 5130 5137 5142
intro 5143
gen 5144
gen 5145
mp 511 5129 5146
intro 5147
= 379 132
imp 5149 89
imp 378 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 348 5158
spec 391 5 907
spec 5159 1 5160
mp 348 5161 4040
imp 4166 89
imp 553 89
all 5164
imp 5165 89
imp 2087 5166
imp 5167 89
imp 2083 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
spec 5171 5 907
imp 486 4340
imp 553 4243
all 5176
imp 4350 4269
all 5178
all 5179
spec 497 117 907
spec 5180 17 5181
spec 5177 5 5182
spec 5175 1 5183
mp 383 5184 907
mp 493 5174 5185
intro 5186
mp 5173 907 5187
intro 5188
gen 5189
mp 385 907 5190
intro 5191
dne 5192
mp 5163 907 5193
intro 5194
gen 5195
mp 388 5162 5196
intro 5197
dne 5198
mp 506 907 5199
intro 5200
imp 196 2355
+ 2410 1
= 5203 17
imp 5204 89
imp 427 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 348 5210
imp 5211 89
imp 5202 5212
imp 5213 89
spec 504 0 907
mp 5202 907 2407
spec 1745 1 1746
mp 348 5217 907
mp 1743 5218 3615
intro 5219
dne 5220
intro 5221
mp 5211 5216 5222
intro 5223
mp 5214 5215 5224
intro 5225
mp 506 907 5226
intro 5227
mp 197 5201 5228
intro 5229
dne 5230
gen 5231
gen 5232
mp 508 5148 5233
intro 5234
spec 1745 17 1746
= 344 173
imp 5237 89
all 5238
imp 5239 89
imp 191 348
imp 5240 5241
spec 1985 198 1986
spec 5242 17 5243
spec 1993 1 1994
mp 102 5245 4035
mp 354 5244 5246
mp 378 907 907
intro 5248
intro 5249
mp 382 907 5250
intro 5251
dne 5252
mp 378 5247 5253
mp 399 5236 5254
refl 17
law 5256
subst 394 17 0 907 5257
mp 2682 5255 5258
intro 5259
dne 5260
intro 5261
mp 476 907 5262
spec 487 1 907
mp 383 5264 907
intro 5265
intro 5266
mp 490 5263 5267
intro 5268
intro 5269
gen 5270
gen 5271
gen 5272
gen 5273
mp 498 5235 5274
intro 5275
= 8 51
imp 5277 89
all 5278
imp 5279 89
spec 219 1 907
spec 218 51 5281
spec 446 1 907
spec 445 51 5283
mp 467 907 907
intro 5285
intro 5286
mp 469 907 5287
intro 5288
dne 5289
spec 354 51 907
mp 454 5290 5291
mp 458 907 907
intro 5293
intro 5294
mp 465 5292 5295
intro 5296
dne 5297
mp 458 5284 5298
mp 5280 5282 5299
mp 348 5300 4040
intro 5301
intro 5302
gen 5303
gen 5304
mp 475 5276 5305
intro 5306
+ 17 51
+ 5308 1
+ 5 51
= 5309 5310
imp 5311 89
all 5312
imp 5313 89
= 3845 18
imp 5315 89
all 5316
imp 5317 89
imp 5318 3420
all 5319
spec 171 5 907
spec 5320 1 5321
spec 169 51 5322
= 174 5310
imp 5324 89
all 5325
imp 5326 89
= 5309 173
imp 5328 89
all 5329
imp 5330 89
+ 117 51
+ 5332 1
= 5333 356
imp 5334 89
all 5335
imp 5336 89
= 5333 5
imp 5338 89
all 5339
imp 5340 89
imp 3261 5341
imp 5337 5342
+ 1 51
+ 132 51
+ 5345 1
= 5346 17
imp 5347 89
all 5348
imp 5349 89
= 5346 5
imp 5351 89
all 5352
imp 5353 89
imp 113 5354
imp 5350 5355
all 5356
spec 130 5310 907
spec 5357 6 5358
spec 5343 5344 5359
= 5310 6
= 5308 1
imp 5362 5341
spec 115 5310 907
spec 5363 6 5364
+ 51 5
= 1 173
= 173 1
spec 3275 51 4303
= 1 5308
s 3711
s 3141
= 5372 198
refl 5371
law 5374
subst 5373 3711 5 3714 5375
addS 5 0
law 5377
subst 5362 5371 6 5376 5378
refl 5310
law 5380
subst 5370 5310 6 5379 5381
subst 5368 5310 5366 5369 5382
refl 6
law 5384
subst 5367 6 5366 5383 5385
subst 5362 5366 6 5386 5369
mp 5361 5365 5387
mp 5331 5360 5388
= 7 5310
imp 5390 89
all 5391
imp 5392 89
imp 191 3261
imp 4573 5394
spec 3270 198 3271
spec 5395 5344 5396
mp 178 5397 907
= 198 5344
= 6 1
imp 5400 191
spec 115 198 907
spec 5401 5344 5402
= 1 5310
spec 15 1 907
spec 14 51 5405
refl 5344
law 5407
subst 5404 5344 344 5406 5408
= 5310 1
s 2420
= 5371 198
add0 1
law 5413
refl 5411
law 5415
subst 5412 2420 1 5414 5416
addS 1 0
law 5418
subst 5410 5411 198 5417 5419
subst 5404 5344 198 5420 5408
subst 5400 5344 344 5406 5421
subst 5400 344 5344 5409 5422
mp 5399 5403 5423
mp 5393 5398 5424
mp 5327 5389 5425
mp 5314 5323 5426
intro 5427
gen 5428
gen 5429
mp 447 5307 5430
intro 5431
imp 411 89
all 5433
imp 5434 89
imp 4229 89
all 5436
imp 5437 89
spec 5436 1 907
imp 486 4229
imp 553 4255
all 5441
imp 4350 4282
all 5443
all 5444
spec 415 117 907
spec 5445 17 5446
spec 5442 5 5447
spec 5440 1 5448
mp 383 5449 907
mp 411 5439 5450
intro 5451
mp 5438 907 5452
intro 5453
gen 5454
mp 385 907 5455
intro 5456
dne 5457
mp 5435 907 5458
intro 5459
gen 5460
mp 388 5162 5461
intro 5462
dne 5463
mp 442 907 5464
intro 5465
= 5 5
imp 196 5467
+ 59 17
= 5469 17
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 191 5474
imp 5475 89
imp 348 5476
imp 5477 89
imp 5468 5478
imp 5479 89
spec 440 5 907
intro 3121
mp 5468 907 5482
mp 5477 5483 5222
intro 5484
mp 5480 5481 5485
intro 5486
mp 442 907 5487
intro 5488
mp 197 5466 5489
intro 5490
dne 5491
gen 5492
gen 5493
mp 444 5432 5494
intro 5495
mp 395 907 5262
mp 378 907 5253
spec 402 5 907
mp 382 907 4365
intro 5500
dne 5501
mp 380 5499 5502
intro 5503
mp 404 5498 5504
intro 5505
intro 5506
mp 408 5497 5507
intro 5508
intro 5509
gen 5510
gen 5511
gen 5512
gen 5513
mp 416 5496 5514
intro 5515
spec 349 1 907
mp 348 5517 907
imp 4160 89
all 5519
imp 5520 89
imp 4173 89
all 5522
imp 5523 89
subst 418 5 198 907 3121
= 7 173
imp 5526 89
all 5527
imp 5528 89
+ 4593 5
= 5530 132
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 5529 5535
imp 5536 89
imp 5537 89
all 5538
spec 373 1 907
spec 372 17 5540
= 7 512
imp 5542 89
all 5543
imp 5544 89
+ 4604 1
= 5546 283
imp 5547 89
imp 5545 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
= 7 514
imp 5557 89
all 5558
imp 5559 89
+ 519 1
= 5561 734
imp 5562 89
imp 5560 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
spec 5569 1 907
= 174 356
imp 5573 89
all 5574
imp 5575 89
imp 5576 5532
imp 5577 89
spec 5551 5 907
mp 5576 907 907
mp 5531 5580 907
intro 5581
mp 5578 5579 5582
intro 5583
mp 5553 5572 5584
intro 5585
mp 5571 907 5586
intro 5587
gen 5588
mp 5533 907 5589
intro 5590
dne 5591
intro 5592
mp 5534 907 907
intro 5594
intro 5595
mp 5536 907 5596
intro 5597
dne 5598
mp 5534 5593 5599
intro 5600
mp 5529 907 907
intro 5602
intro 5603
mp 5536 907 5604
intro 5605
dne 5606
mp 5529 5601 5607
intro 5608
mp 5537 5609 907
mp 5556 907 5610
intro 5611
gen 5612
mp 5539 5541 5613
intro 5614
dne 5615
subst 5524 198 5 5525 5616
mp 5521 907 5617
intro 5618
gen 5619
mp 201 5518 5620
intro 5621
dne 5622
intro 5623
gen 5624
gen 5625
mp 392 5516 5626
intro 5627
= 362 173
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
imp 360 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 372 5638
all 5639
= 5530 0
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 5529 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
ind 372
+ 58 0
= 5652 0
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
imp 354 5657
imp 5658 89
spec 5648 0 907
spec 354 1 907
mp 354 907 5661
* 198 0
+ 5663 0
= 5664 0
spec 5654 0 907
* 6 0
+ 5667 0
= 5668 1
mul0 198
law 5670
add0 5663
law 5672
subst 5669 5663 0 5671 5673
mp 5665 5666 5674
intro 5675
mp 5656 5662 5676
intro 5677
mp 5659 5660 5678
intro 5679
mp 5650 5651 5680
+ 522 5
= 5682 356
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 5545 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
mp 366 907 907
intro 5693
intro 5694
mp 368 907 5695
intro 5696
dne 5697
* 514 1
+ 5699 5
= 5700 512
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 5560 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
= 6 356
imp 5711 89
s 173
+ 5713 1
= 5714 512
imp 5715 89
all 5716
imp 5717 89
+ 522 173
= 5719 356
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
imp 5718 5724
imp 5725 89
spec 5708 6 907
= 174 512
imp 5728 89
all 5729
imp 5730 89
imp 5368 89
s 356
+ 5733 1
= 5734 5
imp 5735 89
all 5736
imp 5737 89
imp 5732 5738
imp 3261 5739
spec 215 6 907
spec 5740 356 5741
mp 5731 5742 907
mp 5712 5743 907
mp 5718 907 5744
+ 361 6
= 5746 173
spec 5721 1 907
+ 519 173
= 5749 1
s 362
+ 519 17
s 5752
= 5753 198
refl 5751
law 5755
subst 5754 362 17 907 5756
addS 361 5
law 5758
subst 5750 5751 173 5757 5759
mp 5747 5748 5760
intro 5761
mp 5723 5745 5762
intro 5763
mp 5726 5727 5764
intro 5765
mp 5710 907 5766
intro 5767
+ 522 0
= 5769 356
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 1976 5774
imp 5775 89
spec 5708 0 907
spec 354 117 907
mp 1976 907 5778
* 356 198
+ 5780 0
= 5781 173
spec 5771 198 907
+ 5020 0
= 5784 1
+ 361 356
= 4863 1
+ 64 1
+ 64 173
= 5788 5789
= 1 512
subst 5367 6 356 907 5385
refl 356
law 5793
subst 5791 356 6 5792 5794
+ 58 6
refl 5796
law 5797
subst 5790 6 356 5795 5798
subst 5787 5746 173 5760 5799
mulS 356 1
law 5801
add0 5780
law 5803
subst 5785 5780 5786 5802 5804
subst 5785 5786 173 5800 5805
mp 5782 5783 5806
intro 5807
mp 5773 5779 5808
intro 5809
mp 5776 5777 5810
intro 5811
mp 5710 907 5812
intro 5813
mp 5712 5768 5814
intro 5815
dne 5816
mp 5710 907 5817
intro 5818
gen 5819
mp 365 5698 5820
intro 5821
dne 5822
intro 5823
mp 360 907 907
intro 5825
intro 5826
mp 368 907 5827
intro 5828
dne 5829
mp 360 5824 5830
mp 5692 907 5831
intro 5832
gen 5833
mp 371 907 5834
intro 5835
dne 5836
intro 5837
gen 5838
mp 5640 5681 5839
gen 5840
mp 374 5628 5841
intro 5842
gen 5246
mp 355 5843 5844
intro 5845
spec 203 1 907
mp 197 5847 5220
intro 5848
gen 5849
mp 350 5846 5850
intro 5851
= 318 2026
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
+ 17 4197
= 5860 268
imp 5861 89
all 5862
imp 5863 89
spec 5857 0 907
= 3203 1787
spec 5862 1 907
= 5860 1
+ 0 153
= 1 5869
= 5869 1
+ 0 1080
spec 3 1080 907
= 5869 2
refl 1787
law 5875
subst 5874 70 1080 1130 5876
subst 5871 5872 1080 5873 5877
subst 5870 1787 1080 5878 5876
subst 4043 1080 1787 5879 1130
subst 555 70 1787 5880 4058
= 5860 25
refl 3203
law 5883
subst 5882 2414 0 4051 5884
subst 5868 3711 5 3714 5885
subst 5868 5 1787 5881 5886
mp 5866 5867 5887
intro 5888
mp 5864 5865 5889
intro 5890
mp 5859 907 5891
intro 5892
gen 5893
mp 278 907 5894
intro 5895
dne 5896
intro 5897
gen 5898
gen 5899
mp 343 5852 5900
intro 5901
= 295 3298
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
= 1004 2763
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
spec 5914 1 907
= 320 318
spec 5904 5 907
+ 132 2470
= 1 5920
refl 318
law 5922
subst 5921 318 320 907 5923
mp 5918 5919 5924
intro 5925
mp 5906 5917 5926
intro 5927
mp 5916 907 5928
intro 5929
gen 5930
mp 323 907 5931
intro 5932
dne 5933
mp 5909 907 5934
intro 5935
gen 5936
mp 326 907 5937
intro 5938
dne 5939
intro 5940
gen 5941
gen 5942
gen 5943
mp 340 5902 5944
intro 5945
= 2884 1029
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
+ 1025 2807
+ 734 2809
= 5954 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
* 1025 138
+ 1013 5963
= 5964 1029
imp 5965 89
all 5966
imp 5967 89
spec 5960 140 907
* 1013 140
+ 734 5970
* 1013 25
+ 132 5972
= 5971 5973
spec 5966 25 907
= 5964 1
+ 3957 1014
* 1025 132
+ 1013 5978
* 1025 17
+ 5979 5980
= 5981 1
+ 283 1261
+ 5983 1014
+ 734 2542
+ 5985 5980
= 5986 1
+ 1015 1261
+ 734 5980
+ 5989 2542
= 5990 1
+ 1017 1261
+ 2287 2542
= 5993 1
+ 1231 132
+ 1088 5995
* 1025 140
+ 283 5997
= 1 5998
= 5998 1
+ 1088 1231
+ 132 6001
* 5 1025
* 117 1025
+ 6003 6004
+ 283 6005
= 6006 1
+ 132 1231
+ 1088 6008
+ 283 6004
+ 6003 6010
+ 6003 1
= 6011 6012
spec 1221 1231 1222
refl 6009
law 6015
subst 6013 6008 5995 6014 6016
+ 283 6012
+ 6003 1219
= 6018 6019
+ 734 8
+ 5 3509
= 6021 6022
all 6023
spec 34 132 907
spec 6024 1088 6025
spec 6020 1231 6026
subst 6007 6009 5996 6017 6027
= 5998 1219
= 5997 1
* 1013 42
* 1025 651
= 6032 1
+ 1016 1261
+ 1026 2542
= 6035 1
+ 1088 1261
+ 6003 2542
= 6038 6012
* 1 1025
= 1028 6040
spec 66 1013 907
spec 6041 17 6042
refl 6037
law 6044
subst 6039 1261 1231 6043 6045
+ 1 2542
= 6035 6047
spec 6041 1 6042
refl 6034
law 6050
subst 6048 1016 1088 6049 6051
subst 6036 6037 6001 6046 6052
* 1025 8
+ 1026 1028
= 6054 6055
* 2537 8
+ 2807 2809
= 6057 6058
all 6059
spec 74 1013 907
spec 6060 1 6061
spec 6056 17 6062
subst 6033 6034 6001 6053 6063
= 5997 1028
refl 5972
law 6066
subst 6065 25 42 3280 6067
subst 6030 6031 6001 6064 6068
refl 5973
law 6070
subst 6029 5972 6001 6069 6071
subst 6000 6002 5996 6028 6072
subst 5999 5973 5996 6073 6071
+ 1088 132
+ 6075 1231
+ 6003 283
+ 6077 6004
= 6078 1
+ 6077 1
= 6080 6019
* 17 2537
+ 6082 5
+ 6083 1
+ 6082 8
= 6084 6085
all 6086
spec 23 1088 907
spec 6087 132 6088
spec 6081 1231 6089
subst 6079 6009 5996 6017 6090
+ 6075 1261
+ 6077 2542
= 6093 6080
refl 6092
law 6095
subst 6094 1261 1231 6043 6096
= 5993 6047
= 2287 1
+ 132 1088
spec 1221 1088 1222
= 2287 1219
refl 1017
law 6103
subst 6102 1016 1088 6049 6104
subst 6099 6100 6075 6101 6105
refl 5992
law 6107
subst 6098 1017 6075 6106 6108
subst 5994 6092 6076 6097 6109
subst 5994 6076 5996 6091 6110
subst 5994 5996 5973 6074 6111
= 5990 6047
refl 5988
law 6114
subst 6113 1015 1017 907 6115
subst 5991 5992 5973 6112 6116
+ 1231 283
+ 1097 6118
= 1 5990
+ 1097 283
+ 6121 1231
* 17 1025
+ 6123 734
+ 6124 6004
= 6125 1
+ 283 1231
+ 1097 6127
+ 734 6004
+ 6123 6129
+ 6123 1
= 6130 6131
+ 1 734
= 3509 6133
spec 15 283 907
spec 6134 1231 6135
refl 6128
law 6137
subst 6132 6127 6118 6136 6138
+ 6124 1
+ 6123 3509
= 6140 6141
* 117 2537
+ 6143 5
+ 6144 1
+ 6143 8
= 6145 6146
all 6147
spec 23 1097 907
spec 6148 283 6149
spec 6142 1231 6150
subst 6126 6128 6119 6139 6151
+ 6121 1261
+ 6124 2542
= 6154 6140
refl 6153
law 6156
subst 6155 1261 1231 6043 6157
= 5989 1
+ 283 1097
spec 6134 1097 6135
= 5989 3509
spec 6041 5 6042
refl 1015
law 6164
subst 6162 1014 1097 6163 6165
subst 6159 6160 6121 6161 6166
subst 6113 1015 6121 6167 6115
subst 5991 6153 6122 6158 6168
subst 5991 6122 6119 6152 6169
subst 6120 5988 6119 6170 6115
+ 6118 1097
+ 6004 734
+ 6173 6123
= 6174 1
+ 1231 6121
+ 6004 6131
+ 6004 1
+ 6123 6178
= 6177 6179
* 132 2537
+ 6181 8
+ 6181 1
+ 5 6183
= 6182 6184
all 6185
spec 34 1231 907
spec 6186 1097 6187
spec 6180 283 6188
+ 1231 6160
+ 734 6123
+ 6004 6191
= 6192 6178
refl 6190
law 6194
subst 6193 6160 6121 6161 6195
+ 6173 1
+ 6004 3509
= 6197 6198
+ 6181 5
+ 6200 1
= 6201 6182
all 6202
spec 23 1231 907
spec 6203 283 6204
spec 6199 1097 6205
subst 6175 6190 6176 6196 6206
subst 6175 6176 6119 6189 6207
+ 6118 1014
+ 6173 5980
= 6210 6197
refl 6209
law 6212
subst 6211 1014 1097 6163 6213
+ 1 5980
= 5986 6215
= 5985 1
= 5985 3509
refl 5983
law 6219
subst 6218 1261 1231 6043 6220
subst 6217 6127 6118 6136 6221
refl 5984
law 6223
subst 6216 5983 6118 6222 6224
subst 5987 6209 6172 6214 6225
subst 5987 6172 6119 6208 6226
subst 5987 6119 5988 6171 6227
subst 5987 5988 5973 6117 6228
= 5981 6215
refl 5977
law 6231
subst 6230 3957 5983 907 6232
subst 5982 5984 5973 6229 6233
+ 1143 734
+ 1097 6235
= 1 5981
+ 6235 1097
* 132 1025
+ 6239 1013
+ 6240 6123
= 6241 1
+ 1097 734
+ 1143 6243
+ 6239 6131
+ 6239 1
+ 6123 6246
= 6245 6247
* 283 2537
+ 6249 8
+ 6249 1
+ 5 6251
= 6250 6252
all 6253
spec 34 1143 907
spec 6254 1097 6255
spec 6248 734 6256
+ 734 1097
+ 1143 6258
+ 1013 6123
+ 6239 6260
= 6261 6246
+ 1013 1
+ 1 1013
= 6263 6264
spec 15 734 907
spec 6265 1097 6266
refl 6259
law 6268
subst 6262 6258 6243 6267 6269
+ 6240 1
+ 6239 6263
= 6271 6272
+ 6249 5
+ 6274 1
= 6275 6250
all 6276
spec 23 1143 907
spec 6277 734 6278
spec 6273 1097 6279
subst 6242 6259 6244 6270 6280
subst 6242 6244 6236 6257 6281
+ 6235 1014
+ 6240 5980
= 6284 6271
refl 6283
law 6286
subst 6285 1014 1097 6163 6287
= 5979 1
+ 734 1143
spec 6265 1143 6266
= 5979 6263
spec 6041 117 6042
refl 3957
law 6294
subst 6292 1054 1143 6293 6295
subst 6289 6290 6235 6291 6296
subst 6230 3957 6235 6297 6232
subst 5982 6283 6238 6288 6298
subst 5982 6238 6236 6282 6299
subst 6237 5977 6236 6300 6232
+ 1097 1143
+ 734 6302
+ 6123 6239
+ 1013 6304
= 6305 1
+ 1097 6290
+ 1013 6239
+ 6123 6308
= 6309 6131
refl 6307
law 6311
subst 6310 6290 6235 6291 6312
+ 1013 6131
+ 6123 6263
= 6314 6315
+ 1025 8
+ 1025 1
+ 5 6318
= 6317 6319
all 6320
spec 34 734 907
spec 6321 1097 6322
spec 6316 1143 6323
subst 6306 6307 6236 6313 6324
= 5964 6263
= 5963 1
* 1013 651
* 1025 603
= 6329 1
+ 1014 1054
+ 5980 5978
= 6332 1
+ 1097 1054
+ 6123 5978
= 6335 6131
refl 6334
law 6337
subst 6336 1054 1143 6293 6338
+ 1 5978
= 6332 6340
refl 6331
law 6342
subst 6341 1014 1097 6163 6343
subst 6333 6334 6302 6339 6344
* 1025 25
+ 5980 1028
= 6346 6347
spec 6060 5 6061
spec 6348 117 6349
subst 6330 6331 6302 6345 6350
= 5963 1028
spec 1075 5 1076
refl 5970
law 6354
subst 6352 140 651 6353 6355
subst 6327 6328 6302 6351 6356
refl 5971
law 6358
subst 6326 5970 6302 6357 6359
subst 5976 6303 6236 6325 6360
subst 5976 6236 5977 6301 6361
subst 5976 5977 5973 6234 6362
mp 5974 5975 6363
intro 6364
mp 5968 5969 6365
intro 6366
mp 5962 907 6367
intro 6368
gen 6369
mp 1020 907 6370
intro 6371
dne 6372
mp 5953 907 6373
intro 6374
gen 6375
mp 1023 907 6376
intro 6377
dne 6378
mp 3103 907 6379
intro 6380
gen 6381
mp 290 907 6382
intro 6383
dne 6384
mp 3096 907 6385
intro 6386
gen 6387
mp 293 907 6388
intro 6389
dne 6390
intro 6391
intro 6392
gen 6393
gen 6394
gen 6395
gen 6396
mp 316 5946 6397
intro 6398
+ 117 151
= 319 6400
imp 6401 89
all 6402
imp 6403 89
= 319 151
imp 6405 89
all 6406
imp 6407 89
= 286 3488
imp 6409 89
all 6410
imp 6411 89
= 286 132
imp 6413 89
all 6414
imp 6415 89
imp 6412 6416
imp 3533 6417
= 737 18
imp 6419 89
all 6420
imp 6421 89
= 737 17
imp 6423 89
all 6424
imp 6425 89
imp 6422 6426
imp 3574 6427
all 6428
spec 265 117 907
spec 6429 17 6430
spec 6418 153 6431
= 153 153
spec 6406 5 907
refl 153
law 6435
mp 6433 6434 6436
intro 6437
mp 6408 6432 6438
= 244 267
spec 6402 1 907
= 317 1
= 1 6400
refl 267
law 6444
subst 6443 267 268 907 6445
+ 0 317
= 1 6447
= 6447 1
+ 0 1106
spec 3 1106 907
= 6447 2
* 1 132
= 319 6453
spec 66 117 907
spec 6454 1 6455
refl 268
law 6457
subst 6452 244 1106 6456 6458
subst 6449 6450 1106 6451 6459
subst 6448 268 1106 6460 6458
subst 6442 1106 268 6461 6456
subst 6442 268 267 6446 6462
mp 6440 6441 6463
intro 6464
mp 6404 6439 6465
mp 878 907 6466
intro 6467
gen 6468
mp 271 907 6469
intro 6470
dne 6471
mp 248 907 6472
intro 6473
gen 6474
mp 274 907 6475
intro 6476
dne 6477
intro 6478
gen 6479
gen 6480
mp 282 6399 6481
intro 6482
= 244 3327
imp 6484 89
all 6485
imp 6486 89
= 319 17
imp 6488 89
all 6489
imp 6490 89
= 319 18
imp 6492 89
all 6493
imp 6494 89
imp 6495 2326
imp 6491 6496
= 286 17
imp 6498 89
all 6499
imp 6500 89
= 286 18
imp 6502 89
all 6503
imp 6504 89
imp 6505 3533
imp 6501 6506
all 6507
spec 260 17 907
spec 6508 1 6509
spec 6497 5 6510
mp 256 6511 907
spec 3275 1 4303
subst 2326 8 13 6513 907
mp 6487 6512 6514
intro 6515
intro 6516
gen 6517
gen 6518
gen 6519
mp 266 6483 6520
intro 6521
= 319 624
imp 6523 89
all 6524
= 286 117
imp 6526 89
all 6527
imp 6528 89
+ 3702 1
= 6530 132
imp 6531 89
all 6532
imp 6533 89
spec 92 132 907
subst 3574 0 17 5258 6535
intro 6536
= 118 0
imp 6538 89
all 6539
imp 6540 89
spec 242 17 907
+ 0 132
= 3431 6543
imp 6544 89
all 6545
imp 6546 89
+ 0 5
= 3845 6548
imp 6549 89
all 6550
imp 6551 89
= 133 0
imp 6553 89
all 6554
imp 6555 89
imp 6552 6556
+ 3501 1
= 6558 18
imp 6559 89
all 6560
imp 6561 89
imp 6562 4020
all 6563
spec 171 17 907
spec 6564 0 6565
spec 6557 117 6566
= 6530 6543
imp 6568 89
all 6569
imp 6570 89
= 3431 3702
imp 6572 89
all 6573
imp 6574 89
+ 283 132
= 3445 6576
imp 6577 89
all 6578
imp 6579 89
+ 6576 1
= 6581 5
imp 6582 89
all 6583
imp 6584 89
imp 6585 3457
imp 6580 6586
+ 0 117
spec 3472 624 3473
spec 6587 6588 6589
= 605 624
= 3430 1
imp 6592 3457
spec 115 605 907
spec 6593 624 6594
= 1 3702
spec 1075 17 1076
refl 624
law 6598
subst 6596 624 605 6597 6599
mp 6591 6595 6600
mp 6575 6590 6601
= 133 6543
imp 6603 89
all 6604
imp 6605 89
= 6581 283
imp 6607 89
all 6608
imp 6609 89
imp 3487 6585
imp 6610 6611
+ 734 283
+ 6613 1
= 6614 17
imp 6615 89
all 6616
imp 6617 89
= 6614 5
imp 6619 89
all 6620
imp 6621 89
imp 113 6622
imp 6618 6623
all 6624
spec 130 624 907
spec 6625 117 6626
spec 6612 6588 6627
mp 6534 6628 907
= 117 6588
imp 2481 3487
spec 115 117 907
spec 6631 6588 6632
= 1 6543
spec 3 117 907
refl 6588
law 6636
subst 6634 6588 117 6635 6637
mp 6630 6633 6638
mp 6606 6629 6639
mp 6571 6602 6640
mp 6547 6567 6641
mp 6541 6542 6642
mp 393 6537 6643
intro 6644
= 2476 132
imp 6646 89
all 6647
imp 6648 89
= 6530 284
imp 6650 89
all 6651
imp 6652 89
= 6581 1051
imp 6654 89
all 6655
imp 6656 89
+ 1051 1
= 6658 5
imp 6659 89
all 6660
imp 6661 89
imp 6662 6585
imp 6657 6663
spec 6625 319 6626
spec 6664 117 6665
= 624 319
= 3702 1
imp 6668 6585
spec 115 624 907
spec 6669 319 6670
= 1 284
refl 319
law 6673
subst 6672 319 624 907 6674
mp 6667 6671 6675
mp 6653 6666 6676
= 4132 132
imp 6678 89
all 6679
imp 6680 89
= 2476 2470
imp 6682 89
all 6683
imp 6684 89
= 6658 2493
imp 6686 89
all 6687
imp 6688 89
+ 2493 1
= 6690 5
imp 6691 89
all 6692
imp 6693 89
imp 6694 6662
imp 6689 6695
+ 1054 1
= 6697 17
imp 6698 89
all 6699
imp 6700 89
= 6697 5
imp 6702 89
all 6703
imp 6704 89
imp 113 6705
imp 6701 6706
all 6707
spec 130 319 907
spec 6708 317 6709
spec 6696 117 6710
= 3509 734
imp 6712 89
all 6713
imp 6714 89
= 6658 735
imp 6716 89
all 6717
imp 6718 89
imp 113 6719
imp 6715 6720
= 6263 1013
imp 6722 89
all 6723
imp 6724 89
+ 1261 1
= 6726 1014
imp 6727 89
all 6728
imp 6729 89
imp 113 6730
imp 6725 6731
all 6732
= 6318 117
imp 6734 89
all 6735
imp 6736 89
+ 5980 1
= 6738 153
imp 6739 89
all 6740
imp 6741 89
imp 113 6742
imp 6737 6743
all 6744
all 6745
spec 162 132 907
spec 6746 132 6747
spec 6733 1 6748
spec 6721 5 6749
spec 97 132 907
mp 3498 6750 6751
mp 209 6752 5136
mp 6685 6711 6753
= 317 117
= 2470 1
imp 6756 6694
spec 115 317 907
spec 6757 117 6758
mp 6755 6759 907
mp 6681 6754 6760
mp 6649 6677 6761
mp 6534 6645 6762
mp 6529 907 6763
intro 6764
= 737 132
imp 6766 89
all 6767
imp 6768 89
spec 6767 1 907
= 3298 3702
+ 1 735
= 6772 1074
= 735 132
imp 6773 6774
+ 1 1261
= 6776 13
= 1261 5
imp 6777 6778
all 6779
spec 46 286 907
spec 6780 117 6781
spec 6775 132 6782
= 736 1
+ 2470 286
+ 2493 735
= 6786 1
* 283 25
* 734 140
= 6789 1
= 6789 737
refl 6788
law 6792
subst 6791 25 5 907 6793
subst 6790 284 3702 907 6794
= 1 6789
* 734 118
+ 2493 737
= 6797 6798
* 1013 8
+ 1014 1016
= 6800 6801
all 6802
spec 74 283 907
spec 6803 17 6804
spec 6799 1 6805
subst 6796 6788 6785 6806 6793
subst 6787 6788 3702 6795 6807
= 736 6772
= 1 2493
refl 2470
law 6811
subst 6810 2470 132 907 6812
refl 3298
law 6814
subst 6809 132 2470 6813 6815
subst 6784 6785 3702 6808 6816
mp 6771 6783 6817
mp 6526 6770 6818
intro 6819
mp 6769 907 6820
intro 6821
gen 6822
mp 112 907 6823
intro 6824
dne 6825
mp 6529 907 6826
intro 6827
mp 205 6765 6828
intro 6829
dne 6830
mp 6529 907 6831
intro 6832
gen 6833
mp 6525 907 6834
intro 6835
dne 6836
mp 6491 907 6837
intro 6838
gen 6839
mp 247 907 6840
intro 6841
dne 6842
intro 6843
intro 6844
gen 6845
gen 6846
gen 6847
mp 261 6522 6848
intro 6849
spec 218 0 5281
mp 241 6851 907
mp 102 6852 4035
intro 6853
gen 6854
mp 243 6850 6855
intro 6856
spec 917 1 907
= 849 1
subst 418 5 221 907 3121
* 1803 1
* 1803 5
= 6862 1
+ 55 55
* 51 5
+ 6865 6865
= 6866 1
+ 1 55
+ 5 6865
= 6869 8
spec 56 1 907
refl 6868
law 6872
subst 6870 55 1 6871 6873
+ 1 6865
= 6866 6875
refl 6864
law 6877
subst 6876 55 1 6871 6878
subst 6867 6868 221 6874 6879
= 6861 6864
* 5366 1
+ 55 59
= 6882 6883
all 6884
spec 80 51 907
spec 6885 51 6886
spec 6881 1 6887
subst 6863 6864 221 6880 6888
= 849 64
refl 227
law 6891
subst 6890 226 1803 1822 6892
subst 6859 6861 221 6889 6893
subst 6859 221 5 6860 6894
mp 228 6858 6895
intro 6896
mp 919 907 6897
intro 6898
gen 6899
mp 224 907 6900
intro 6901
dne 6902
intro 6903
mp 232 907 6904
spec 860 1 907
= 1 849
subst 6907 227 5 907 6892
subst 555 227 221 6894 6908
mp 222 6906 6909
intro 6910
mp 862 907 6911
intro 6912
gen 6913
mp 230 907 6914
intro 6915
dne 6916
intro 6917
mp 233 6905 6918
intro 6919
gen 6920
mp 237 6857 6921
intro 6922
spec 3270 1 3271
spec 3329 5 6924
imp 556 3261
imp 126 6926
spec 215 5 907
spec 6927 1 6928
mp 113 6929 907
mp 192 6930 907
mp 191 6925 6931
mp 209 6932 907
mp 3354 3355 6933
intro 6934
dne 6935
intro 6936
intro 6937
gen 6938
gen 6939
mp 220 6923 6940
intro 6941
mp 197 5847 907
= 513 117
imp 6944 89
all 6945
imp 6946 89
spec 6945 1 907
+ 512 5
= 6949 1
= 1 138
refl 140
law 6952
subst 6951 140 17 907 6953
subst 394 17 140 6954 5257
= 6949 133
+ 51 3277
+ 117 198
+ 132 6
= 1 6959
= 6959 1
+ 117 344
+ 132 5366
= 6963 1
+ 51 118
+ 51 3488
= 6966 344
spec 1075 1 1076
refl 6965
law 6969
subst 6967 118 3277 6968 6970
+ 132 344
+ 51 133
= 6972 6973
+ 283 8
+ 5 1219
= 6975 6976
all 6977
spec 34 117 907
spec 6978 51 6979
spec 6974 1 6980
subst 6964 6965 6957 6971 6981
= 6959 133
refl 6958
law 6984
subst 6983 198 344 5422 6985
subst 6961 6962 6957 6982 6986
subst 6960 6958 6957 6987 6985
+ 51 117
+ 6989 1
+ 51 132
+ 6991 5
= 6992 1
+ 6991 1
= 6994 6973
+ 5366 1
+ 51 8
= 6996 6997
all 6998
spec 23 51 907
spec 6999 117 7000
spec 6995 1 7001
subst 6993 6965 6957 6971 7002
= 6949 13
= 512 1
spec 1075 51 1076
= 1 5345
= 5345 1
s 3152
s 3746
= 7010 198
refl 7009
law 7012
subst 7011 3152 117 3154 7013
addS 117 0
law 7015
subst 7008 7009 356 7014 7016
refl 5332
law 7018
subst 7007 5332 356 7017 7019
subst 7005 5332 6989 7006 7020
refl 534
law 7022
subst 7004 356 6989 7021 7023
subst 6950 6990 6957 7003 7024
subst 6950 6957 6958 6988 7025
subst 6956 198 5 5525 7026
subst 6950 140 17 6955 7027
mp 1848 6948 7028
intro 7029
mp 6947 907 7030
intro 7031
gen 7032
mp 201 6943 7033
intro 7034
dne 7035
mp 1851 907 7036
intro 7037
= 117 118
subst 7039 0 1 3615 3621
subst 3607 25 5 907 7040
mp 37 907 7041
intro 7042
dne 7043
mp 1851 907 7044
intro 7045
mp 197 7038 7046
intro 7047
dne 7048
mp 1851 907 7049
intro 7050
gen 7051
mp 112 907 7052
intro 7053
dne 7054
intro 7055
intro 7056
gen 7057
gen 7058
mp 216 6942 7059
intro 7060
imp 191 89
= 8 173
imp 7063 89
all 7064
imp 7065 89
imp 7062 7066
all 7067
imp 211 7068
all 7069
imp 102 89
imp 7071 241
all 7072
ind 211
mp 102 907 4035
intro 7075
dne 7076
intro 7077
gen 7078
mp 7073 7074 7079
= 25 356
imp 7081 89
all 7082
imp 7083 89
= 8 512
imp 7085 89
all 7086
imp 7087 89
spec 180 1 907
spec 179 17 7089
imp 3257 89
imp 7091 4582
spec 7092 1 907
imp 3257 4541
spec 180 17 907
spec 7094 1 7095
mp 126 7096 907
subst 1980 198 5 5525 7097
mp 1851 907 7098
intro 7099
mp 3390 7093 7100
mp 3226 7090 7101
subst 7088 198 5 5525 7102
mp 7084 907 7103
intro 7104
gen 7105
mp 201 6943 7106
intro 7107
dne 7108
mp 7066 907 7109
intro 7110
= 8 356
imp 7112 89
all 7113
imp 7114 89
spec 102 6 907
subst 7115 0 1 3615 7116
mp 7066 907 7117
intro 7118
mp 197 7111 7119
intro 7120
dne 7121
intro 7122
gen 7123
intro 7124
gen 7125
mp 7070 7080 7126
mp 212 7061 7127
intro 7128
= 198 0
imp 7130 89
= 6 198
imp 7132 89
all 7133
imp 7134 89
imp 7131 7135
imp 203 7136
all 7137
imp 2355 89
= 0 198
imp 7140 89
all 7141
imp 7142 89
imp 7139 7143
ind 203
mp 2355 907 2406
intro 7146
dne 7147
intro 7148
mp 7144 7145 7149
= 198 198
spec 7133 1 907
refl 198
law 7153
mp 7151 7152 7154
intro 7155
intro 7156
intro 7157
gen 7158
mp 7138 7150 7159
mp 204 7129 7160
intro 7161
mp 191 6925 907
spec 115 1 907
spec 114 5 7164
mp 449 7165 3122
mp 209 7163 7166
mp 3354 3355 7167
intro 7168
intro 7169
gen 7170
gen 7171
mp 195 7162 7172
intro 7173
nz 1
law 7175
+ 5 198
= 7177 3711
+ 1 6
= 7179 2420
= 6 0
imp 7180 7181
+ 1 173
= 7183 13
= 173 5
imp 7184 7185
all 7186
spec 46 198 907
spec 7187 0 7188
spec 7182 5 7189
+ 17 6
= 7191 1
+ 173 5
= 7193 1
subst 7194 5 3711 3717 907
+ 51 13
= 1 7193
+ 51 17
+ 7198 5
= 7199 1
+ 51 18
= 7201 344
refl 6997
law 7203
subst 7202 8 13 6513 7204
+ 7198 1
+ 51 25
= 7206 7207
spec 6999 5 7000
spec 7208 1 7209
subst 7200 6997 7196 7205 7210
= 7193 13
refl 7
law 7213
subst 7212 6 5366 5383 7214
subst 7194 6996 7196 7211 7215
subst 7197 7 7196 7216 7214
+ 5 344
+ 17 5366
= 7219 1
+ 17 344
= 7221 7207
+ 117 8
+ 5 118
= 7223 7224
all 7225
spec 34 5 907
spec 7226 51 7227
spec 7222 1 7228
subst 7220 6997 7196 7205 7229
= 7191 25
refl 7177
law 7232
subst 7231 198 344 5422 7233
subst 7192 7218 7196 7230 7234
subst 7192 7196 7 7217 7235
subst 7192 7 3711 7195 7236
mp 7178 7190 7237
mp 7130 7176 7238
mp 89 907 7239
intro 7240
gen 7241
mp 184 907 7242
intro 7243
dne 7244
intro 7245
gen 7246
mp 187 7174 7247
intro 7248
spec 4571 1 907
+ 356 5
= 7251 198
subst 418 5 25 3593 3121
= 7251 1
+ 51 42
s 25
s 140
= 1 7257
= 7257 1
+ 42 51
+ 651 51
= 7261 1
+ 1 7198
= 7218 6997
spec 34 1 907
spec 33 51 7265
spec 7264 17 7266
+ 1 5308
+ 5 5332
= 7269 8
spec 3278 51 3279
refl 7268
law 7272
subst 7270 5308 7198 7271 7273
= 3356 7224
spec 23 1 907
spec 22 17 7276
spec 7275 51 7277
subst 7262 7268 7263 7274 7278
subst 7262 7263 7255 7267 7279
s 42
= 1 7261
+ 42 0
s 7283
+ 651 0
s 7285
= 7286 198
add0 42
law 7288
refl 7284
law 7290
subst 7287 7283 42 7289 7291
addS 42 0
law 7293
subst 7262 7284 7281 7292 7294
refl 7260
law 7296
subst 7282 7260 7281 7295 7297
= 7257 198
refl 7256
law 7300
subst 7299 25 42 3280 7301
subst 7259 7281 7260 7298 7302
subst 7259 7260 7255 7280 7303
subst 7258 7256 7255 7304 7301
+ 6989 5
= 7306 1
+ 51 140
= 7308 344
refl 7207
law 7310
subst 7309 25 42 3280 7311
= 6990 6965
spec 6999 17 7000
spec 7313 1 7314
subst 7307 7207 7255 7312 7315
= 7251 13
= 356 1
= 1 5332
= 5332 1
= 7009 198
refl 5372
law 7322
subst 7321 3141 17 3143 7323
addS 17 0
law 7325
subst 7320 5372 173 7324 7326
refl 5308
law 7328
subst 7319 5308 173 7327 7329
subst 7318 5308 7198 7271 7330
refl 174
law 7332
subst 7317 173 7198 7331 7333
subst 7254 7206 7255 7316 7334
subst 7254 7255 7256 7305 7335
subst 7252 25 5 7253 7336
mp 175 7250 7337
intro 7338
mp 4573 907 7339
intro 7340
gen 7341
mp 112 907 7342
intro 7343
dne 7344
intro 7345
gen 7346
gen 7347
mp 181 7249 7348
intro 7349
spec 135 1 907
+ 118 5
= 7352 18
= 3845 118
= 3488 117
imp 7354 7355
= 3500 8
= 3499 5
imp 7357 7358
all 7359
spec 40 118 907
spec 7360 17 7361
spec 7356 5 7362
+ 3488 17
= 7364 1
+ 1 651
+ 138 5
= 1 7367
= 7367 1
+ 603 5
= 7370 1
+ 5 3277
spec 7226 1 7227
spec 32 117 7373
+ 17 3488
= 7375 25
refl 7224
law 7377
subst 7376 118 3277 6968 7378
+ 17 133
= 3365 7380
= 164 7223
all 7382
spec 23 5 907
spec 7383 117 7384
spec 7381 1 7385
subst 7371 7224 7372 7379 7386
subst 7371 7372 7366 7374 7387
= 7367 13
refl 164
law 7390
subst 7389 140 651 6353 7391
subst 7369 3356 7366 7388 7392
subst 7368 164 7366 7393 7391
+ 3277 5
+ 3231 17
= 7396 1
+ 1 140
+ 5 138
= 7399 8
refl 7398
law 7401
subst 7400 140 651 6353 7402
+ 3231 1
= 7404 3828
spec 22 117 7276
spec 7405 5 7406
subst 7397 7398 7366 7403 7407
= 7364 42
refl 7352
law 7410
subst 7409 118 3277 6968 7411
subst 7365 7395 7366 7408 7412
subst 7365 7366 164 7394 7413
subst 7365 164 18 907 7414
mp 7353 7363 7415
mp 119 7351 7416
intro 7417
mp 137 907 7418
intro 7419
gen 7420
mp 167 907 7421
intro 7422
dne 7423
intro 7424
gen 7425
gen 7426
gen 7427
mp 172 7350 7428
intro 7429
* 283 117
+ 7431 1
= 7432 151
imp 7433 89
all 7434
imp 7435 89
* 734 132
+ 7437 1
= 7438 7431
imp 7439 89
all 7440
imp 7441 89
+ 1082 319
+ 7431 7443
= 7444 151
spec 7440 7443 907
* 17 132
+ 7447 64
+ 7437 7448
= 7449 1106
= 1 3514
refl 3501
law 7452
subst 7451 3501 132 907 7453
subst 1933 132 3501 7454 4701
* 3514 5
+ 7447 7456
+ 7437 7457
* 3514 1
= 7458 7459
= 1 3488
refl 118
law 7462
subst 7461 118 17 907 7463
subst 394 17 118 7464 5257
= 7458 1
* 117 283
+ 1082 7467
+ 3813 7468
+ 64 7469
* 3501 118
* 3514 3488
= 1 7472
= 7472 1
* 3238 3277
+ 17 734
* 7476 3231
= 7477 1
+ 64 1082
+ 3813 7467
+ 7479 7480
+ 1234 7447
* 132 734
+ 1229 7483
+ 7482 7484
= 7485 1
+ 1082 7480
+ 64 7487
+ 7447 7484
+ 1234 7489
+ 1234 1
= 7490 7491
+ 7447 3823
+ 7447 1
+ 1229 7494
= 7493 7495
+ 7467 8
+ 7467 1
+ 5 7498
= 7497 7499
all 7500
spec 34 1082 907
spec 7501 3813 7502
spec 7496 7467 7503
refl 7488
law 7505
subst 7492 7487 7469 7504 7506
+ 7482 1
+ 1234 7494
= 7508 7509
+ 1236 5
+ 7511 1
+ 1236 8
= 7512 7513
all 7514
spec 23 64 907
spec 7515 1082 7516
spec 7510 7480 7517
subst 7486 7488 7470 7507 7518
* 5 3277
* 283 3277
+ 7520 7521
* 17 3231
* 734 3231
+ 7523 7524
= 7525 1
+ 7479 7521
+ 7482 7524
= 7528 7508
= 7524 1
+ 286 7431
+ 735 7437
= 7532 1
+ 3813 7431
+ 1229 7437
= 7535 3823
spec 3854 117 3855
refl 7534
law 7538
subst 7536 7431 7467 7537 7539
+ 1 7437
= 7532 7541
refl 7531
law 7543
subst 7542 286 3813 3856 7544
subst 7533 7534 7480 7540 7545
* 734 8
+ 735 737
= 7547 7548
spec 6803 1 6804
spec 7549 117 7550
subst 7530 7531 7480 7546 7551
refl 7527
law 7553
subst 7529 7521 7480 7552 7554
+ 1 7524
= 7525 7556
= 7523 1
+ 59 1082
+ 69 7447
+ 1 7447
= 7560 7561
= 70 1080
spec 66 5 907
spec 7563 1 7564
refl 7559
law 7566
subst 7562 59 64 7565 7567
* 117 8
+ 153 244
= 7569 7570
all 7571
spec 74 5 907
spec 7572 1 7573
spec 72 117 7574
subst 7558 7559 7479 7568 7575
refl 7522
law 7577
subst 7557 7520 7479 7576 7578
subst 7526 7527 7481 7555 7579
* 7476 1
+ 70 737
= 7581 7582
* 140 1
+ 244 59
= 7584 7585
all 7586
spec 80 5 907
spec 7587 283 7588
spec 7583 3277 7589
subst 7478 7522 7481 7580 7590
subst 7478 7481 7470 7519 7591
* 3238 118
* 7476 3488
= 7594 7581
refl 7593
law 7596
subst 7595 118 3277 6968 7597
* 1 3488
= 7472 7599
spec 6134 5 6135
refl 7471
law 7602
subst 7600 3501 3238 7601 7603
subst 7474 7593 7475 7598 7604
subst 7474 7475 7470 7592 7605
subst 7473 7471 7470 7606 7603
+ 3813 1082
+ 64 7608
+ 7467 7609
+ 1229 7447
+ 1234 7611
+ 7483 7612
= 7613 1
+ 7467 7608
+ 64 7615
+ 7483 7611
+ 1234 7617
= 7618 7491
= 7617 1
+ 7467 1082
+ 3813 7621
+ 7483 7447
+ 1229 7623
= 7624 3823
+ 7483 1
+ 1 7483
= 7626 7627
spec 15 7467 907
spec 7628 1082 7629
refl 7622
law 7631
subst 7625 7621 7468 7630 7632
+ 7483 3823
+ 1229 7626
= 7634 7635
* 283 1013
+ 7637 8
+ 7637 1
+ 5 7639
= 7638 7640
all 7641
spec 34 7467 907
spec 7642 3813 7643
spec 7636 1082 7644
subst 7620 7622 7469 7633 7645
refl 7616
law 7647
subst 7619 7615 7469 7646 7648
+ 7483 7491
+ 1234 7626
= 7650 7651
spec 7642 64 7643
spec 7652 7608 7653
subst 7614 7616 7470 7649 7654
* 3501 1
+ 1082 7656
+ 7467 7657
+ 7483 7457
= 7659 7626
= 7457 1
+ 64 3813
+ 1082 7662
+ 1234 1229
+ 7447 7664
= 7665 1
+ 1082 3813
+ 64 7667
+ 7447 1229
+ 1234 7669
= 7670 7491
= 7494 7561
spec 15 1082 907
spec 7672 3813 7673
refl 7668
law 7675
subst 7671 7667 7608 7674 7676
+ 7447 7491
= 7678 7509
spec 7501 64 7502
spec 7679 3813 7680
subst 7666 7668 7609 7677 7681
= 7457 7494
= 7456 1
* 3238 1
* 7476 5
= 7686 1
+ 59 286
+ 69 735
= 7689 1
+ 64 286
+ 1234 735
= 7692 7491
refl 7691
law 7694
subst 7693 286 3813 3856 7695
= 7689 6772
refl 7688
law 7698
subst 7697 59 64 7565 7699
subst 7690 7691 7662 7696 7700
spec 7583 1 7589
subst 7687 7688 7662 7701 7702
= 7456 64
refl 7656
law 7705
subst 7704 3501 3238 7601 7706
subst 7684 7685 7662 7703 7707
refl 7657
law 7709
subst 7683 7656 7662 7708 7710
subst 7661 7663 7609 7682 7711
refl 7658
law 7713
subst 7660 7657 7609 7712 7714
+ 1 7457
= 7458 7716
+ 7431 7657
refl 7718
law 7719
subst 7717 7431 7467 7537 7720
subst 7466 7658 7610 7715 7721
subst 7466 7610 7470 7655 7722
subst 7466 7470 7471 7607 7723
subst 7460 118 17 7465 7724
subst 7450 3501 132 7455 7725
mp 7445 7446 7726
intro 7727
mp 7442 907 7728
intro 7729
gen 7730
mp 121 907 7731
intro 7732
dne 7733
mp 7436 907 7734
intro 7735
gen 7736
mp 136 907 7737
intro 7738
dne 7739
intro 7740
intro 7741
gen 7742
gen 7743
gen 7744
gen 7745
mp 163 7430 7746
intro 7747
+ 283 117
+ 7749 1
= 7750 138
imp 7751 89
all 7752
imp 7753 89
+ 734 132
+ 7755 1
= 7756 7749
imp 7757 89
all 7758
imp 7759 89
+ 7749 8
= 7761 138
spec 7758 8 907
+ 7755 18
= 7764 3277
= 7764 3515
= 7764 1
+ 5 3779
+ 1 7768
+ 3501 118
+ 3514 3488
= 1 7771
= 7771 1
+ 3238 3277
+ 7476 3231
= 7775 1
+ 1 3779
+ 5 7777
spec 32 3779 7373
+ 283 3277
+ 5 7780
+ 734 3231
+ 17 7782
= 7783 25
= 7782 1
+ 1 7749
+ 5 7755
= 7787 8
spec 6134 117 6135
refl 7786
law 7790
subst 7788 7749 3779 7789 7791
+ 1013 8
+ 5 6263
= 7793 7794
all 7795
spec 34 283 907
spec 7796 1 7797
spec 6023 117 7798
subst 7785 7786 7777 7792 7799
refl 7781
law 7801
subst 7784 7780 7777 7800 7802
+ 7476 1
+ 17 3509
= 7804 7805
spec 7383 283 7384
spec 7806 3277 7807
subst 7776 7781 7778 7803 7808
subst 7776 7778 7769 7779 7809
+ 3238 118
+ 7476 3488
= 7812 7804
refl 7811
law 7814
subst 7813 118 3277 6968 7815
+ 1 3488
= 7771 7817
refl 7770
law 7819
subst 7818 3501 3238 7601 7820
subst 7773 7811 7774 7816 7821
subst 7773 7774 7769 7810 7822
subst 7772 7770 7769 7823 7820
+ 3779 13
+ 3789 3327
= 7826 1
+ 1 3238
+ 117 7828
+ 5 7476
+ 132 7830
= 7831 1
+ 117 3238
+ 1 7833
+ 132 7476
+ 5 7835
= 7836 8
+ 132 25
= 7838 7380
spec 6978 5 6979
spec 7839 283 7840
refl 7834
law 7842
subst 7837 7833 7768 7841 7843
spec 6978 1 6979
spec 3829 3238 7845
subst 7832 7834 7769 7844 7846
+ 283 13
+ 117 7848
+ 734 3327
+ 132 7850
= 7851 133
= 7850 1
+ 1 3501
+ 5 3514
= 7855 8
refl 7854
law 7857
subst 7856 3501 3238 7601 7858
spec 6023 5 7798
subst 7853 7854 7828 7859 7860
refl 7849
law 7862
subst 7852 7848 7828 7861 7863
+ 3789 1
+ 132 3509
= 7865 7866
= 6558 6975
all 7868
spec 23 117 907
spec 7869 283 7870
spec 7867 13 7871
subst 7827 7849 7829 7864 7872
subst 7827 7829 7769 7847 7873
+ 3779 8
+ 3789 18
= 7876 7865
refl 7875
law 7878
subst 7877 8 13 6513 7879
+ 1 18
= 7764 7881
refl 7761
law 7883
subst 7882 7749 3779 7789 7884
subst 7767 7875 7825 7880 7885
subst 7767 7825 7769 7874 7886
subst 7767 7769 7770 7824 7887
subst 7766 118 17 7465 7888
subst 7765 3501 132 7455 7889
mp 7762 7763 7890
intro 7891
mp 7760 907 7892
intro 7893
gen 7894
mp 121 907 7895
intro 7896
dne 7897
mp 7754 907 7898
intro 7899
gen 7900
mp 136 907 7901
intro 7902
dne 7903
intro 7904
intro 7905
gen 7906
gen 7907
gen 7908
gen 7909
mp 150 7748 7910
intro 7911
= 3827 17
spec 4129 8 907
+ 283 18
= 7915 1
= 7915 13
= 1 3499
refl 3488
law 7919
subst 7918 3488 117 907 7920
refl 117
law 7922
subst 961 117 3488 7921 7923
+ 1 3231
+ 3499 5
= 1 7926
= 7926 1
+ 3377 5
= 7929 1
+ 5 1074
spec 32 132 7373
+ 17 3501
= 7933 25
spec 1221 1 1222
refl 3828
law 7936
subst 7934 133 1074 7935 7937
+ 17 1219
= 3378 7939
spec 7383 132 7384
spec 7940 1 7941
subst 7930 3828 7931 7938 7942
subst 7930 7931 7925 7932 7943
= 7926 13
spec 1221 5 1222
refl 3845
law 7947
subst 7945 3488 3231 7946 7948
subst 7928 7404 7925 7944 7949
subst 7927 3845 7925 7950 7948
+ 132 13
+ 283 3327
= 7953 1
+ 5 3499
= 7955 8
refl 7817
law 7957
subst 7956 3488 3231 7946 7958
spec 6024 1 6025
spec 6977 5 7960
subst 7954 7817 7925 7959 7961
= 7915 1219
refl 3827
law 7964
subst 7963 8 13 6513 7965
subst 7916 7952 7925 7962 7966
subst 7916 7925 3845 7951 7967
subst 7917 3488 117 7924 7968
subst 7916 118 17 7465 7969
mp 7913 7914 7970
intro 7971
mp 4131 907 7972
intro 7973
gen 7974
mp 121 907 7975
intro 7976
dne 7977
mp 3420 907 7978
intro 7979
gen 7980
mp 121 907 7981
intro 7982
dne 7983
intro 7984
intro 7985
gen 7986
gen 7987
gen 7988
mp 131 7912 7989
intro 7990
= 3711 1
spec 111 0 907
= 3141 1
subst 7994 5 1 907 3714
mp 7992 7993 7995
intro 7996
intro 7997
gen 7998
gen 7999
mp 116 7991 8000
intro 8001
= 5344 198
spec 105 51 907
= 1 6
subst 8005 198 344 5422 7154
subst 5410 344 198 8006 5406
mp 8003 8004 8007
intro 8008
gen 8009
mp 108 8002 8010
intro 8011
spec 100 1 907
mp 3 8013 4373
intro 8014
gen 8015
mp 103 8012 8016
intro 8017
= 2420 1
spec 95 0 907
mp 8019 8020 5414
intro 8021
gen 8022
mp 98 8018 8023
intro 8024
* 1 0
= 8026 0
spec 90 0 907
mul0 1
law 8029
mp 8027 8028 8030
intro 8031
gen 8032
mp 93 8025 8033
intro 8034
* 69 198
* 5 198
* 17 8037
= 8036 8038
imp 84 8039
all 8040
* 59 0
* 5 8026
= 8042 8043
ind 84
* 69 0
= 8046 1
= 2414 70
= 1 2410
refl 8026
law 8050
subst 8049 8026 0 8030 8051
refl 2410
law 8053
subst 8048 0 8026 8052 8054
= 1 2414
subst 8056 2410 0 2423 8054
subst 1743 2410 8043 8055 8057
mul0 59
law 8059
subst 8047 0 8043 8058 8060
mp 8044 8045 8061
* 481 6
= 8063 1
+ 82 69
* 481 5
+ 8066 481
= 8067 1
+ 83 69
* 117 69
+ 8070 481
= 8071 1
+ 59 5
* 17 8073
+ 69 17
* 117 8075
= 8076 244
* 17 6
= 1 8078
mulS 5 1
law 8080
refl 8037
law 8082
subst 8079 8037 8073 8081 8083
refl 8074
law 8085
subst 8077 8073 8037 8084 8086
= 1 8076
* 117 379
+ 8070 244
= 8089 8090
* 132 8
+ 317 319
= 8092 8093
all 8094
spec 74 17 907
spec 8095 59 8096
spec 8091 5 8097
subst 8088 8074 8069 8098 8086
subst 8072 8074 8038 8087 8099
+ 1 481
= 8067 8101
refl 8065
law 8103
subst 8102 82 83 907 8104
subst 8068 8069 8038 8100 8105
mulS 69 1
law 8107
subst 8064 8065 8038 8106 8108
intro 8109
gen 8110
mp 8041 8062 8111
gen 8112
gen 8113
mp 87 8035 8114
intro 8115
* 624 5
= 8117 1
* 1 18
* 5 624
= 8120 1
+ 1080 64
+ 1082 1234
= 8123 1
+ 70 64
+ 153 1234
= 8126 3998
spec 66 1 907
spec 65 5 8128
refl 8125
law 8130
subst 8127 64 59 8129 8131
+ 1 1234
= 8123 8133
spec 65 17 8128
refl 8122
law 8136
subst 8134 1080 70 8135 8137
subst 8124 8125 77 8132 8138
* 5 118
+ 1082 59
= 8140 8141
spec 74 1 907
spec 73 17 8143
spec 8142 5 8144
subst 8121 8122 77 8139 8145
* 624 1
* 1 624
= 8147 8148
spec 66 18 907
spec 8149 1 8150
subst 8118 8119 77 8146 8151
gen 8152
gen 8153
gen 8154
mp 81 8116 8155
intro 8156
* 17 7177
* 17 198
+ 69 8159
= 8158 8160
imp 72 8161
all 8162
* 5 2420
+ 59 2410
= 8164 8165
ind 72
* 17 3711
= 8168 1
= 69 1
+ 59 0
+ 69 0
= 8172 379
refl 8171
law 8174
subst 8173 0 2410 8057 8175
= 1 8172
add0 59
law 8178
subst 8177 8171 59 8179 8175
subst 8170 8171 8165 8176 8180
= 8168 70
refl 8164
law 8183
subst 8182 2420 1 5414 8184
subst 8169 59 8165 8181 8185
mp 8166 8167 8186
* 117 7191
= 8188 1
* 17 9
s 18
* 117 8191
= 8192 1
+ 68 17
* 117 18
+ 8195 117
= 8196 1
+ 71 17
+ 481 153
+ 8199 117
= 8200 1
+ 70 17
+ 69 8202
+ 153 117
+ 481 8204
= 8205 482
* 117 6
= 1 8207
mulS 17 1
law 8209
refl 8159
law 8211
subst 8208 8159 8202 8210 8212
refl 8203
law 8214
subst 8206 8202 8159 8213 8215
+ 8199 1
+ 481 3998
= 8217 8218
+ 4419 1
+ 539 8
= 8220 8221
all 8222
spec 23 69 907
spec 8223 70 8224
spec 8219 17 8225
subst 8201 8203 8160 8216 8226
= 8196 3277
refl 8194
law 8229
subst 8228 68 71 907 8230
subst 8197 8198 8160 8227 8231
mulS 17 8
law 8233
subst 8193 8194 8160 8232 8234
= 8188 244
addS 5 1
law 8237
refl 8158
law 8239
subst 8236 7177 9 8238 8240
subst 8189 8190 8160 8235 8241
intro 8242
gen 8243
mp 8163 8187 8244
gen 8245
gen 8246
mp 75 8157 8247
intro 8248
* 198 5
= 8037 8250
imp 65 8251
all 8252
= 8026 48
ind 65
= 2410 1
= 1 681
refl 48
law 8258
subst 8257 48 0 3145 8259
subst 8256 0 48 8260 8030
mp 8254 8255 8261
= 8078 1
= 8075 1
+ 64 5
* 6 17
= 1 8266
spec 62 1 907
spec 61 5 8268
refl 8250
law 8270
subst 8267 8250 8265 8269 8271
= 8075 42
refl 8073
law 8274
subst 8273 59 64 907 8275
subst 8264 8265 8250 8272 8276
subst 8263 8073 8250 8277 8081
intro 8278
gen 8279
mp 8253 8262 8280
gen 8281
mp 67 8249 8282
intro 8283
* 6 198
+ 8037 198
= 8285 8286
imp 61 8287
all 8288
+ 8026 0
= 5663 8290
ind 61
= 5667 1
= 1 2411
add0 8026
law 8295
refl 8290
law 8297
subst 8294 8290 8026 8296 8298
subst 1743 8026 8290 8299 8052
subst 8293 0 8290 8300 5671
mp 8291 8292 8301
* 173 6
= 8303 1
+ 4590 173
= 8305 1
+ 60 6
+ 69 5
+ 8308 173
= 8309 1
+ 60 5
s 8311
+ 8308 17
s 8313
= 8314 1
+ 8073 1
s 8316
+ 8075 5
s 8318
= 8319 1
+ 8073 198
+ 8075 6
= 8322 7179
refl 8321
law 8324
subst 8323 8073 8037 8084 8325
= 1 8322
addS 8073 1
law 8328
subst 8327 8321 8317 8329 8325
subst 8320 8321 8286 8326 8330
= 8314 198
+ 8308 1
+ 379 5
= 8333 8334
+ 4371 1
+ 482 5
= 8336 8337
all 8338
spec 29 59 907
spec 8339 1 8340
spec 8335 5 8341
refl 8312
law 8343
subst 8332 8311 8316 8342 8344
subst 8315 8317 8286 8331 8345
addS 60 5
law 8347
subst 8310 8312 8286 8346 8348
= 8305 7183
subst 8350 58 60 907 5798
subst 8306 8307 8286 8349 8351
mulS 6 1
law 8353
subst 8304 5796 8286 8352 8354
intro 8355
gen 8356
mp 8289 8302 8357
gen 8358
mp 63 8284 8359
intro 8360
* 51 198
= 8362 198
imp 56 8363
all 8364
* 51 0
= 8366 0
ind 56
mul0 51
law 8369
mp 8367 8368 8370
* 51 6
= 8372 1
+ 55 51
+ 6865 51
= 8375 1
+ 55 0
s 8377
+ 6865 0
s 8379
= 8380 1
s 55
s 6865
= 8383 198
refl 8382
law 8385
subst 8384 55 1 907 8386
= 8380 198
add0 55
law 8389
refl 8378
law 8391
subst 8388 8377 55 8390 8392
subst 8381 8382 198 8387 8393
addS 55 0
law 8395
subst 8376 8378 198 8394 8396
mulS 51 1
law 8398
subst 8373 8374 198 8397 8399
intro 8400
gen 8401
mp 8365 8371 8402
mp 57 8361 8403
intro 8404
= 4097 1
+ 8026 1
+ 2410 5
= 8408 1
= 8408 13
refl 8407
law 8411
subst 8410 8026 0 8030 8412
subst 8409 2 1 4373 8413
mulS 1 0
law 8415
subst 8406 8407 1 8414 8416
gen 8417
mp 54 8405 8418
intro 8419
* 0 198
= 8421 0
imp 49 8422
all 8423
* 0 0
= 8425 0
ind 49
mul0 0
law 8428
mp 8426 8427 8429
* 0 6
= 8431 1
+ 48 0
+ 681 0
= 8434 1
add0 48
law 8436
subst 8435 48 0 907 8437
mulS 0 1
law 8439
subst 8432 8433 0 8438 8440
intro 8441
gen 8442
mp 8424 8430 8443
mp 50 8420 8444
intro 8445
= 118 25
imp 8447 2451
= 133 8
imp 8449 2530
all 8450
spec 40 17 907
spec 8451 5 8452
spec 8448 1 8453
= 651 1
spec 14 5 5405
subst 8455 13 8 8456 907
subst 3600 42 8 8457 3280
mp 36 8454 8458
intro 8459
gen 8460
gen 8461
gen 8462
mp 47 8446 8463
intro 8464
+ 17 198
= 8466 7177
imp 8467 37
imp 38 8468
all 8469
= 3711 2420
imp 8471 109
ind 38
subst 7994 2420 1 5414 907
subst 555 3711 1 8474 3717
intro 8475
mp 8472 8473 8476
= 7256 9
inj 25 8
law 8479
+ 117 6
= 8481 1
subst 8482 7177 9 8238 907
= 1 8481
addS 17 1
law 8485
refl 8466
law 8487
subst 8484 8466 7256 8486 8488
subst 7259 8466 9 8483 8489
mp 8478 8480 8490
mp 36 907 8491
intro 8492
intro 8493
gen 8494
mp 8470 8477 8495
gen 8496
gen 8497
mp 41 8465 8498
intro 8499
+ 117 18
= 8501 1
+ 624 5
= 8503 1
+ 3327 1
+ 17 118
= 641 8506
spec 7383 17 7384
spec 8507 1 8508
= 8503 13
refl 19
law 8511
subst 8510 18 3327 3337 8512
subst 8504 8505 31 8509 8513
= 1 8503
+ 624 1
+ 117 25
= 8516 8517
spec 3847 5 3848
spec 8518 1 8519
subst 8515 19 20 8520 8512
subst 8502 19 31 8514 8521
gen 8522
gen 8523
gen 8524
mp 35 8500 8525
intro 8526
+ 17 13
+ 140 17
= 1 8529
spec 3847 1 3848
spec 7382 5 8531
refl 26
law 8533
subst 8530 26 8528 8532 8534
= 8501 118
refl 20
law 8537
subst 8536 8 13 6513 8538
subst 8502 8528 26 8535 8539
subst 8504 20 26 8540 8520
gen 8541
gen 8542
gen 8543
mp 30 8527 8544
intro 8545
+ 18 198
+ 17 7177
= 8547 8548
imp 21 8549
all 8550
+ 8 0
+ 5 2420
= 8552 8553
ind 21
+ 18 0
= 8556 1
= 18 25
= 1 3711
refl 2420
law 8560
subst 8559 2420 1 5414 8561
subst 8558 1 2420 8562 3719
add0 8
law 8564
subst 8557 8 8553 8563 8565
mp 8554 8555 8566
+ 624 6
= 8568 1
s 19
s 8503
= 8571 1
s 20
s 8501
= 8574 1
+ 17 9
+ 117 8191
= 8577 118
= 1 7191
subst 8579 7177 9 8238 7233
refl 8576
law 8581
subst 8578 9 7177 8580 8582
= 1 8577
addS 17 8
law 8585
subst 8584 8576 8573 8586 8582
subst 8575 8576 8548 8583 8587
= 8571 198
refl 8570
law 8590
subst 8589 19 20 907 8591
subst 8572 8573 8548 8588 8592
addS 18 1
law 8594
subst 8569 8570 8548 8593 8595
intro 8596
gen 8597
mp 8551 8567 8598
gen 8599
gen 8600
mp 24 8546 8601
intro 8602
+ 198 5
= 7177 8604
imp 14 8605
all 8606
= 2420 2
ind 14
= 1 6548
refl 2
law 8611
subst 8610 2 1 4373 8612
subst 7992 1 2 8613 5414
mp 8608 8609 8614
= 8191 1
s 13
+ 6 17
= 1 8618
spec 11 1 907
spec 10 5 8620
refl 8604
law 8622
subst 8619 8604 8617 8621 8623
= 8191 198
refl 9
law 8626
subst 8625 8 13 907 8627
subst 8616 8617 8604 8624 8628
subst 7192 9 8604 8629 8238
intro 8630
gen 8631
mp 8607 8615 8632
gen 8633
mp 16 8603 8634
intro 8635
+ 6 198
s 7177
= 8637 8638
imp 10 8639
all 8640
+ 198 0
= 8642 5411
ind 10
+ 6 0
= 8645 1
subst 7132 1 2420 8562 7154
add0 198
law 8648
subst 8646 198 5411 8647 8649
mp 8643 8644 8650
+ 173 6
= 8652 1
s 7
s 7193
= 8655 1
s 9
s 8191
= 8658 198
refl 8657
law 8660
subst 8659 9 7177 8580 8661
= 8655 198
refl 8654
law 8664
subst 8663 7 9 907 8665
subst 8656 8657 8638 8662 8666
addS 6 1
law 8668
subst 8653 8654 8638 8667 8669
intro 8670
gen 8671
mp 8641 8651 8672
gen 8673
mp 12 8636 8674
intro 8675
+ 0 198
= 8677 198
imp 3 8678
all 8679
= 2417 0
ind 3
mp 8681 8682 2419
+ 0 6
= 8684 1
s 2
s 6548
= 8687 198
refl 8686
law 8689
subst 8688 2 1 907 8690
addS 0 1
law 8692
subst 8685 8686 198 8691 8693
intro 8694
gen 8695
mp 8680 8683 8696
mp 4 8676 8697"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 1 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → (((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (n0 = (n2 + n2))) → ((∃ n2 : Nat, (n1 = (n2 + n2))) → (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → (∃ n3 : Nat, (n2 = (n3 + n3))))))))) :=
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
