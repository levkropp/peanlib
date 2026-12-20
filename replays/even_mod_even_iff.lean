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
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
z
= 0 8
v n2
= 1 10
imp 9 11
s 8
+ 13 1
= 14 10
imp 15 4
all 16
imp 17 4
s 0
+ 19 1
= 20 10
imp 21 4
all 22
imp 23 4
* 10 1
+ 25 0
v n3
= 26 27
imp 28 4
all 29
imp 30 4
imp 31 4
imp 24 32
imp 33 4
imp 18 34
imp 35 4
imp 12 36
imp 37 4
imp 38 7
all 39
= 10 2
imp 41 4
all 42
imp 43 4
imp 40 44
imp 44 40
imp 46 4
imp 45 47
imp 48 4
imp 7 49
all 50
all 51"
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
+ 51 1
= 221 5
imp 222 89
all 223
imp 224 89
imp 225 202
all 226
= 221 6
imp 228 89
all 229
imp 230 89
all 231
s 117
= 7 233
imp 234 89
all 235
imp 236 89
* 233 1
+ 238 5
= 239 17
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
imp 246 89
all 247
imp 248 89
all 249
all 250
= 7 117
imp 252 89
all 253
imp 254 89
+ 69 1
= 256 117
imp 257 89
imp 255 258
imp 259 89
imp 260 89
all 261
imp 262 89
imp 263 89
all 264
imp 265 89
imp 225 266
all 267
all 268
= 17 0
= 1 117
imp 270 271
= 221 117
imp 273 89
all 274
imp 275 89
* 117 1
+ 277 5
= 278 132
imp 279 89
all 280
imp 281 89
imp 282 89
imp 255 283
imp 284 89
imp 276 285
imp 286 89
imp 272 287
imp 288 89
imp 260 289
all 290
all 291
all 292
all 293
= 5 0
= 1 17
imp 295 296
= 221 17
imp 298 89
all 299
imp 300 89
= 7 17
imp 302 89
all 303
imp 304 89
+ 70 5
= 306 117
imp 307 89
all 308
imp 309 89
imp 310 89
imp 305 311
imp 312 89
imp 301 313
imp 314 89
imp 297 315
imp 316 89
imp 317 89
all 318
imp 319 89
all 320
all 321
+ 1 1
= 5 323
imp 324 89
all 325
imp 326 89
s 51
* 328 1
= 329 5
imp 330 89
all 331
imp 332 89
imp 327 333
imp 333 327
imp 335 89
imp 334 336
imp 337 89
all 338
= 8 0
imp 340 89
all 341
imp 342 89
imp 343 196
all 344
= 277 17
imp 346 89
all 347
imp 348 89
= 277 18
imp 350 89
all 351
imp 352 89
= 277 5
imp 354 89
all 355
imp 356 89
imp 353 357
imp 349 358
all 359
all 360
all 361
imp 353 349
imp 357 363
all 364
all 365
all 366
+ 17 153
+ 0 277
= 368 369
imp 370 89
all 371
imp 372 89
imp 373 89
all 374
imp 375 89
= 70 5
imp 377 89
all 378
imp 379 89
imp 376 380
all 381
all 382
v n5
* 384 5
+ 132 385
* 384 1
+ 117 387
= 386 388
imp 389 89
all 390
imp 391 89
imp 392 89
all 393
imp 394 89
+ 117 385
+ 17 387
= 396 397
imp 398 89
all 399
imp 400 89
imp 401 89
all 402
imp 403 89
= 386 397
imp 405 89
all 406
imp 407 89
imp 408 89
all 409
imp 410 89
imp 404 411
imp 395 412
all 413
all 414
all 415
all 416
* 132 5
+ 117 418
* 132 1
+ 17 420
= 419 421
imp 422 89
all 423
imp 424 89
imp 425 89
all 426
imp 427 89
+ 17 418
+ 117 420
= 429 430
imp 431 89
all 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 428 437
all 438
all 439
all 440
imp 380 376
all 442
all 443
imp 178 113
all 445
all 446
= 328 0
= 1 5
imp 448 449
= 221 328
imp 451 89
all 452
imp 453 89
= 7 328
imp 455 89
all 456
imp 457 89
+ 329 5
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
imp 270 295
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
imp 276 489
imp 490 89
imp 476 491
imp 492 89
imp 260 493
all 494
all 495
all 496
all 497
imp 295 196
imp 301 263
imp 500 89
imp 499 501
imp 502 89
imp 503 89
all 504
imp 505 89
all 506
all 507
imp 205 305
all 509
all 510
s 132
+ 512 1
s 384
= 513 514
imp 515 89
all 516
imp 517 89
* 512 5
+ 519 117
= 520 384
* 512 1
+ 522 17
= 523 384
imp 524 209
imp 521 525
imp 518 526
all 527
all 528
all 529
all 530
all 531
all 532
+ 233 1
= 534 384
imp 535 89
all 536
imp 537 89
* 132 117
+ 539 17
= 540 384
imp 541 89
imp 538 542
imp 543 89
= 7 384
imp 545 89
all 546
imp 547 89
+ 418 1
= 549 384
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
imp 289 260
imp 493 567
imp 276 568
all 569
all 570
all 571
all 572
imp 289 257
imp 493 574
all 575
all 576
all 577
all 578
+ 132 277
= 368 580
imp 581 89
all 582
imp 583 89
imp 584 89
all 585
imp 586 89
imp 317 587
all 588
all 589
all 590
= 25 69
imp 592 89
all 593
imp 594 89
imp 225 595
all 596
all 597
imp 197 113
imp 380 599
all 600
all 601
+ 17 132
+ 603 385
+ 17 117
+ 605 387
= 604 606
imp 607 89
all 608
imp 609 89
imp 610 89
all 611
imp 612 89
imp 613 395
all 614
all 615
all 616
all 617
imp 395 613
all 619
all 620
all 621
all 622
+ 117 17
+ 624 420
= 419 625
imp 626 89
all 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 632 357
imp 357 632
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
imp 428 646
all 647
all 648
all 649
+ 5 117
= 174 651
imp 652 89
all 653
imp 654 89
imp 655 113
imp 428 656
all 657
all 658
all 659
= 174 117
imp 661 89
all 662
imp 663 89
imp 255 109
imp 664 665
imp 428 666
all 667
all 668
all 669
+ 17 277
= 368 671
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
= 221 384
imp 701 89
all 702
imp 703 89
= 174 384
imp 705 89
all 706
imp 707 89
+ 387 17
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
imp 698 296
+ 387 5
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
+ 384 735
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
imp 270 699
+ 277 17
= 759 132
imp 760 89
all 761
imp 762 89
imp 763 89
imp 664 764
imp 765 89
imp 276 766
imp 767 89
imp 758 768
imp 769 89
imp 289 109
imp 770 771
all 772
all 773
all 774
all 775
= 306 0
imp 777 89
all 778
imp 779 89
imp 780 89
imp 305 781
imp 782 89
imp 301 783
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
imp 317 799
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
imp 295 271
= 306 132
imp 814 89
all 815
imp 816 89
imp 817 89
imp 305 818
imp 819 89
imp 301 820
imp 821 89
imp 813 822
imp 823 89
imp 824 296
all 825
imp 191 826
imp 812 827
all 828
all 829
all 830
imp 470 196
all 832
imp 327 833
imp 833 327
imp 835 89
imp 834 836
imp 837 89
all 838
imp 327 89
imp 470 471
all 841
imp 840 842
imp 842 840
imp 844 89
imp 843 845
imp 846 89
all 847
* 328 5
+ 117 849
+ 17 329
= 850 851
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
= 17 323
imp 859 89
all 860
imp 861 89
imp 862 327
imp 327 862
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
= 420 117
imp 875 89
all 876
imp 877 89
imp 428 404
imp 878 879
all 880
all 881
all 882
all 883
imp 317 327
all 885
imp 862 886
imp 886 862
hyp
imp 824 89
all 890
imp 891 89
spec 321 5 889
spec 892 1 893
= 117 323
imp 895 89
all 896
imp 897 89
imp 327 898
imp 898 327
imp 900 89
imp 899 901
+ 17 849
+ 132 329
= 903 904
imp 905 89
all 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 902 89
imp 911 912
imp 912 911
imp 914 89
imp 913 915
spec 873 1 889
spec 872 17 917
mp 913 889 889
intro 919
intro 920
mp 916 918 921
intro 922
dne 923
= 329 17
imp 925 89
all 926
imp 927 89
= 329 117
imp 929 89
all 930
imp 931 89
imp 428 858
imp 932 933
= 329 132
imp 935 89
all 936
imp 937 89
imp 404 858
imp 938 939
all 940
all 934
all 942
spec 883 328 889
spec 943 5 944
spec 941 1 945
spec 934 17 946
imp 862 928
imp 928 862
imp 949 89
imp 948 950
spec 338 5 889
mp 948 889 889
intro 953
intro 954
mp 951 952 955
intro 956
dne 957
mp 862 958 889
mp 928 947 959
+ 384 420
= 429 961
imp 962 89
all 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 289 968
= 1 132
imp 295 970
= 306 384
imp 972 89
all 973
imp 974 89
imp 975 89
imp 305 976
imp 977 89
imp 301 978
imp 979 89
imp 971 980
imp 981 89
+ 734 277
= 368 983
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 982 990
all 991
spec 590 17 889
spec 992 5 993
spec 969 1 994
mp 317 995 889
mp 587 960 996
mp 911 924 997
mp 899 889 889
intro 999
intro 1000
mp 902 998 1001
intro 1002
dne 1003
imp 289 327
spec 1005 1 889
mp 317 1006 889
mp 327 1004 1007
mp 898 889 1008
intro 1009
gen 1010
mp 319 894 1011
intro 1012
dne 1013
intro 1014
mp 888 889 1015
mp 900 889 889
intro 1017
intro 1018
mp 902 998 1019
intro 1020
dne 1021
mp 898 1022 889
intro 1023
gen 1024
intro 1025
mp 887 1016 1026
intro 1027
intro 1028
gen 1029
gen 1030
intro 1031
+ 132 735
+ 117 737
= 1033 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
v n7
* 1042 5
+ 384 1043
* 1042 1
+ 132 1045
= 1044 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
v n8
* 1054 5
+ 734 1055
* 1054 1
+ 384 1057
= 1056 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
* 1042 481
+ 384 1066
= 1067 1046
imp 1068 89
all 1069
imp 1070 89
spec 1063 69 889
* 734 69
+ 132 1073
* 734 70
+ 117 1075
= 1074 1076
spec 1069 70 889
= 1067 1
* 734 17
* 1080 5
+ 132 1081
* 1042 117
* 1083 17
+ 384 1084
= 1085 1
+ 384 1080
= 1087 1
= 1033 1
* 1080 1
+ 117 1090
* 1083 5
+ 132 1092
= 1093 1
* 17 734
* 1 1095
+ 1096 117
* 1042 153
+ 132 1098
= 1 1099
= 1099 1
+ 117 1096
+ 1 132
= 133 1103
spec 15 117 889
spec 1104 1096 1105
= 1099 133
= 1098 1
* 1 17
* 734 1109
* 5 117
* 1042 1111
= 1112 1
* 1 1080
* 5 1083
= 1115 59
* 1 1042
= 1045 1117
spec 66 734 889
spec 1118 17 1119
refl 1114
law 1121
subst 1116 1080 1095 1120 1122
* 1 734
* 1124 17
* 5 1042
* 1126 1
* 5 1045
= 1127 1128
spec 86 1 889
spec 85 734 1130
spec 1129 17 1131
* 737 17
* 1043 117
* 1 117
= 1134 1135
spec 1118 1 1119
refl 1133
law 1138
subst 1136 737 1124 1137 1139
= 1 1134
* 1043 1
* 1042 59
= 1142 1143
* 1055 1
* 1054 59
= 1145 1146
all 1147
spec 86 734 889
spec 1148 1 1149
spec 1144 17 1150
subst 1141 1133 1110 1151 1139
subst 1113 1133 1125 1140 1152
subst 1113 1125 1114 1132 1153
subst 1113 1114 1096 1123 1154
= 1098 1045
= 277 1135
spec 66 17 889
spec 1157 1 1158
refl 1075
law 1160
subst 1156 70 1109 1159 1161
subst 1108 1110 1096 1155 1162
refl 1076
law 1164
subst 1107 1075 1096 1163 1165
subst 1101 1102 1097 1106 1166
subst 1100 1076 1097 1167 1165
= 1093 133
= 1092 1
* 1095 1
* 117 1042
* 1172 5
= 1173 1
* 17 1124
* 117 1126
= 1176 1
* 1109 734
* 1111 1
* 5 277
= 1179 1180
spec 85 17 1130
spec 1181 734 1182
* 70 734
* 153 1042
= 1185 1117
refl 1184
law 1187
subst 1186 70 1109 1159 1188
= 1 1185
* 153 1
* 117 59
= 1191 1192
* 418 1
* 132 59
= 1194 1195
all 1196
spec 86 17 889
spec 1197 1 1198
spec 1193 734 1199
subst 1190 1184 1175 1200 1188
subst 1177 1184 1178 1189 1201
subst 1177 1178 1096 1183 1202
* 17 737
* 117 1043
= 1205 277
refl 1204
law 1207
subst 1206 737 1124 1137 1208
* 1172 1
* 117 1045
= 1210 1211
spec 1197 734 1198
spec 1212 1 1213
subst 1174 1204 1175 1209 1214
subst 1174 1175 1096 1203 1215
= 1092 64
refl 1090
law 1218
subst 1217 1080 1095 1120 1219
subst 1170 1171 1096 1216 1220
refl 1091
law 1222
subst 1169 1090 1096 1221 1223
subst 1094 1102 1097 1106 1224
subst 1094 1097 1076 1168 1225
+ 132 64
= 1033 1227
= 1 1083
refl 1080
law 1230
subst 1229 1080 384 889 1231
refl 388
law 1233
subst 1228 384 1080 1232 1234
subst 1089 1091 1076 1226 1235
subst 1088 388 1076 1236 889
+ 384 1109
= 1085 1238
refl 1082
law 1240
subst 1239 1080 384 889 1241
subst 1086 386 1076 1237 1242
* 5 1095
+ 1244 132
= 1 1085
+ 132 1244
+ 384 1
+ 1 384
= 1248 1249
spec 15 132 889
spec 1250 1244 1251
= 1085 1248
= 1084 1
* 1095 5
* 1172 17
= 1256 1
* 5 734
* 17 1258
* 17 1042
* 117 1260
= 1261 1
* 5 17
* 1263 734
* 17 117
* 1265 1
* 17 277
= 1266 1267
all 1193
spec 86 5 889
spec 1269 17 1270
spec 1268 734 1271
* 69 734
* 481 1042
= 1274 1117
spec 1157 5 1158
refl 1273
law 1277
subst 1275 69 1263 1276 1278
= 1 1274
* 481 1
* 117 70
= 1281 1282
spec 1197 5 1198
spec 1283 734 1284
subst 1280 1273 1259 1285 1278
subst 1262 1273 1264 1279 1286
subst 1262 1264 1244 1272 1287
* 17 735
* 1042 17
* 117 1290
= 1291 277
spec 1118 5 1119
refl 1289
law 1294
subst 1292 735 1258 1293 1295
spec 1212 5 1213
subst 1257 1289 1259 1296 1297
subst 1257 1259 1244 1288 1298
= 1084 1109
refl 1081
law 1301
subst 1300 1080 1095 1120 1302
subst 1254 1255 1244 1299 1303
subst 1253 1081 1244 1304 1241
subst 1086 1247 1245 1252 1305
subst 1246 1082 1245 1306 1241
= 1067 1248
= 1066 1
* 734 1263
* 1042 1265
= 1311 1
* 5 1080
* 17 1083
= 1314 70
refl 1313
law 1316
subst 1315 1080 1095 1120 1317
* 1258 17
* 1260 1
* 17 1045
= 1320 1321
spec 1269 734 1270
spec 1322 17 1323
* 735 17
* 1290 117
= 1326 1135
refl 1325
law 1328
subst 1327 735 1258 1293 1329
= 1 1326
* 1290 1
* 1042 70
= 1332 1333
spec 1148 5 1149
spec 1334 17 1335
subst 1331 1325 1310 1336 1329
subst 1312 1325 1319 1330 1337
subst 1312 1319 1313 1324 1338
subst 1312 1313 1244 1318 1339
= 1066 1045
refl 1073
law 1342
subst 1341 69 1263 1276 1343
subst 1309 1310 1244 1340 1344
refl 1074
law 1346
subst 1308 1073 1244 1345 1347
subst 1079 1247 1245 1252 1348
subst 1079 1245 1082 1307 1349
subst 1079 1082 1076 1243 1350
mp 1077 1078 1351
intro 1352
mp 1071 1072 1353
intro 1354
mp 1065 889 1355
intro 1356
gen 1357
mp 391 889 1358
intro 1359
dne 1360
mp 1053 889 1361
intro 1362
gen 1363
mp 394 889 1364
intro 1365
dne 1366
mp 1041 889 1367
intro 1368
gen 1369
mp 877 889 1370
intro 1371
dne 1372
intro 1373
intro 1374
gen 1375
gen 1376
gen 1377
gen 1378
mp 884 1032 1379
intro 1380
spec 338 1 889
mp 335 889 889
intro 1383
intro 1384
mp 337 1382 1385
intro 1386
dne 1387
+ 0 329
= 903 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1396 333
spec 382 328 889
spec 1397 1 1398
= 850 1389
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
+ 117 329
= 903 1407
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
= 850 904
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
+ 132 849
= 1422 851
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 858
imp 1421 1430
= 1422 1407
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 858 1429
imp 1438 1439
all 1440
all 1441
spec 416 328 889
spec 1442 1 1443
spec 1441 5 1444
spec 1431 0 1445
imp 1429 911
imp 858 1414
all 1448
spec 440 328 889
spec 1449 5 1450
spec 1447 1 1451
mp 858 1452 889
mp 1414 1446 1453
imp 333 1396
spec 443 328 889
spec 1455 5 1456
mp 928 1457 959
mp 1406 1454 1458
mp 1396 1399 1459
mp 333 1388 1460
intro 1461
mp 863 889 1462
mp 949 889 889
intro 1464
intro 1465
mp 951 952 1466
intro 1467
dne 1468
spec 1397 5 1398
+ 384 849
= 1471 1407
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
= 1471 851
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 858 1485
imp 1478 1486
all 1487
spec 1442 5 1443
spec 1488 1 1489
spec 1440 0 1490
spec 1449 1 1450
spec 1448 5 1492
mp 1414 1493 1453
mp 858 1491 1494
spec 1455 1 1456
mp 334 889 889
intro 1497
intro 1498
mp 337 1382 1499
intro 1500
dne 1501
mp 327 1502 889
mp 333 1496 1503
mp 1396 1495 1504
mp 1406 1470 1505
mp 928 1469 1506
intro 1507
mp 864 1463 1508
intro 1509
intro 1510
mp 868 889 1511
imp 862 89
+ 51 849
= 1514 851
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
+ 51 329
= 850 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
= 1422 1522
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1521 1429
imp 1536 1537
spec 1488 51 1489
spec 1538 1 1539
imp 448 296
= 459 117
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 458 1546
imp 1547 89
imp 454 1548
imp 1549 89
imp 1541 1550
imp 1551 89
imp 1552 89
all 1553
spec 892 328 893
imp 448 271
= 459 132
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 458 1561
imp 1562 89
imp 454 1563
imp 1564 89
imp 1556 1565
imp 1566 89
imp 1567 471
imp 898 89
all 1568
imp 1569 1570
imp 1570 1569
imp 1572 89
imp 1571 1573
spec 847 17 889
mp 1571 889 889
intro 1576
intro 1577
mp 1574 1575 1578
intro 1579
dne 1580
mp 1569 1581 889
spec 1568 1 1582
mp 1552 1583 889
spec 1448 17 1492
+ 384 329
= 903 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1567 1593
spec 992 328 993
spec 1594 1 1595
mp 1552 1596 889
mp 911 1585 1597
subst 1485 1 51 1584 1598
mp 1536 889 1599
intro 1600
gen 1601
mp 1554 1555 1602
intro 1603
dne 1604
mp 1529 1540 1605
= 903 1522
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
spec 1448 51 1492
imp 470 89
all 1615
spec 321 1 889
spec 320 328 1617
imp 1552 471
all 1619
imp 1513 1620
imp 1620 1513
imp 1622 89
imp 1621 1623
spec 847 5 889
mp 1621 889 889
intro 1626
intro 1627
mp 1624 1625 1628
intro 1629
dne 1630
imp 898 862
imp 862 898
imp 1633 89
imp 1632 1634
mp 1633 889 889
intro 1636
intro 1637
mp 1635 889 1638
intro 1639
dne 1640
mp 862 1641 889
mp 898 889 1642
intro 1643
mp 1513 1631 1644
spec 1619 1 1645
mp 470 1646 889
imp 1552 911
+ 384 277
= 368 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 824 1656
all 1657
spec 590 5 889
spec 1658 328 1659
spec 1648 1 1660
mp 470 1661 889
mp 1414 1493 1662
subst 1429 1 51 1647 1663
mp 1529 889 1664
intro 1665
gen 1666
mp 1616 1618 1667
intro 1668
dne 1669
mp 1613 1614 1670
mp 1521 1606 1671
mp 858 889 1672
intro 1673
+ 0 849
= 1675 851
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
= 1422 1389
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1682 1429
imp 1689 1690
spec 1488 0 1489
spec 1691 1 1692
mp 1406 1693 1458
spec 1448 0 1492
mp 863 889 889
intro 1696
intro 1697
mp 866 889 1698
intro 1699
dne 1700
mp 862 1701 889
mp 327 1502 1702
mp 333 1496 1703
mp 1396 1695 1704
mp 1682 1694 1705
mp 858 889 1706
intro 1707
mp 1513 1674 1708
intro 1709
dne 1710
intro 1711
mp 869 1512 1712
intro 1713
gen 1714
gen 1715
mp 874 1381 1716
intro 1717
imp 1552 472
spec 474 5 889
spec 1719 1 1720
mp 470 1721 889
imp 196 928
imp 928 196
imp 1724 89
imp 1723 1725
imp 196 932
imp 932 196
imp 1728 89
imp 1727 1729
imp 1730 89
imp 1552 1731
= 70 132
imp 1733 89
all 1734
imp 1735 89
imp 196 1736
imp 1736 196
imp 1738 89
imp 1737 1739
imp 1740 89
imp 824 1741
all 1742
spec 802 5 889
spec 1743 328 1744
spec 1732 1 1745
mp 470 1746 889
mp 1723 889 889
intro 1748
intro 1749
mp 1726 1747 1750
intro 1751
dne 1752
mp 196 1753 889
mp 928 1469 1754
mp 862 889 1755
intro 1756
mp 197 1722 1757
intro 1758
gen 1759
intro 1760
mp 843 889 1761
= 0 51
= 221 51
imp 1764 89
all 1765
imp 1766 89
= 0 1
imp 1768 89
imp 225 1769
spec 194 0 889
spec 1770 51 1771
spec 231 0 889
mp 1767 1772 1773
spec 1619 1 889
mp 470 1775 889
imp 1552 196
all 1777
imp 862 1778
imp 1778 862
imp 1780 89
imp 1779 1781
spec 838 5 889
mp 1779 889 889
intro 1784
intro 1785
mp 1782 1783 1786
intro 1787
dne 1788
mp 862 1789 889
spec 1777 1 1790
mp 470 1791 889
refl 1
law 1793
subst 449 1 0 1792 1794
subst 1768 1 51 1776 1795
mp 1763 1774 1796
mp 89 889 1797
intro 1798
gen 1799
mp 1616 1618 1800
intro 1801
dne 1802
intro 1803
intro 1804
mp 844 1762 1805
intro 1806
gen 1807
mp 848 1718 1808
intro 1809
+ 117 69
+ 0 70
= 1811 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 317 196
all 1820
imp 225 1821
imp 1819 1822
spec 830 1 889
spec 829 0 1824
spec 1823 328 1825
mp 1396 1826 1504
+ 51 51
= 1828 328
spec 452 51 889
= 1 328
= 1 1828
= 1828 1
+ 51 0
s 1834
= 1835 198
add0 51
law 1837
refl 1835
law 1839
subst 1836 1834 51 1838 1840
addS 51 0
law 1842
subst 1833 1835 328 1841 1843
refl 1828
law 1845
subst 1832 1828 328 1844 1846
refl 328
law 1848
subst 1831 328 1828 1847 1849
mp 1829 1830 1850
intro 1851
mp 454 1827 1852
intro 1853
mp 834 889 1854
spec 1777 1 889
mp 470 1856 889
subst 1429 1 0 1857 1663
mp 1406 889 1858
intro 1859
gen 1860
mp 1616 1618 1861
intro 1862
dne 1863
mp 1396 1399 1864
mp 333 1388 1865
intro 1866
mp 835 1855 1867
intro 1868
gen 1869
mp 839 1810 1870
intro 1871
= 534 17
imp 1873 89
all 1874
imp 1875 89
= 174 132
imp 1877 89
all 1878
imp 1879 89
imp 480 109
imp 1880 1881
imp 404 1882
all 1883
spec 669 5 889
spec 1884 1 1885
spec 667 17 1886
+ 384 153
= 1888 580
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
+ 734 420
= 419 1896
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
+ 734 418
= 1904 421
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 428
imp 1903 1912
+ 117 735
+ 17 737
= 1914 1915
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
= 1033 1915
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1922 1929
imp 1041 1930
all 1931
all 1932
spec 416 5 889
spec 1933 1 1934
spec 414 117 1935
spec 1913 17 1936
imp 270 970
= 278 384
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
imp 255 1943
imp 1944 89
imp 276 1945
imp 1946 89
imp 1938 1947
imp 1948 89
= 429 1896
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1949 1956
= 1 384
imp 295 1958
= 306 734
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 305 1964
imp 1965 89
imp 301 1966
imp 1967 89
imp 1959 1968
imp 1969 89
+ 1042 277
= 368 1971
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1970 1978
all 1979
spec 590 117 889
spec 1980 5 1981
spec 1957 1 1982
mp 824 1983 889
mp 1656 1937 1984
mp 1895 1985 889
mp 587 1887 1986
mp 821 889 889
intro 1988
intro 1989
mp 823 889 1990
intro 1991
dne 1992
= 221 233
imp 1994 89
all 1995
imp 1996 89
= 221 512
imp 1998 89
all 1999
imp 2000 89
= 513 5
imp 2002 89
all 2003
imp 2004 89
imp 2005 225
imp 2001 2006
imp 113 225
imp 301 2008
all 2009
spec 130 51 889
spec 2010 173 2011
spec 2007 5 2012
= 2 117
imp 2014 89
all 2015
imp 2016 89
imp 102 231
spec 180 0 889
spec 2018 17 2019
spec 102 17 889
mp 2017 2020 2021
mp 1997 2013 2022
mp 1876 2023 889
mp 301 1993 2024
mp 305 889 889
intro 2026
intro 2027
mp 819 2025 2028
intro 2029
dne 2030
mp 305 1987 2031
mp 1876 2032 889
intro 2033
gen 2034
intro 2035
intro 2036
gen 2037
gen 2038
gen 2039
mp 831 1872 2040
intro 2041
+ 132 153
= 2043 369
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
+ 0 420
= 429 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 357
spec 382 5 889
spec 2059 17 2060
+ 384 418
= 2062 421
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
+ 17 385
= 2070 388
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 404 2077
all 2078
spec 440 5 889
spec 2079 1 2080
spec 438 17 2081
mp 587 2082 996
subst 2069 1 0 889 2083
mp 2050 2061 2084
intro 2085
mp 795 889 2086
imp 270 196
= 278 0
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 255 2093
imp 2094 89
imp 276 2095
imp 2096 89
imp 2088 2097
imp 2098 89
imp 2099 89
all 2100
imp 787 89
all 2102
imp 2103 89
spec 321 0 889
spec 2104 5 2105
= 117 0
imp 2107 196
= 221 132
imp 2109 89
all 2110
imp 2111 89
+ 420 5
= 2113 0
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
imp 480 2118
imp 2119 89
imp 2112 2120
imp 2121 89
imp 2108 2122
imp 2123 89
imp 2124 196
spec 789 17 889
spec 2125 1 2126
mp 2099 2127 889
= 2062 2051
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 109
imp 109 2135
imp 2137 89
imp 2136 2138
= 17 132
imp 2107 2140
= 534 132
imp 2142 89
all 2143
imp 2144 89
+ 420 117
= 2146 384
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2145 2151
imp 2152 89
imp 2112 2153
imp 2154 89
imp 2141 2155
imp 2156 89
+ 734 385
+ 0 387
= 2158 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 555
imp 555 2166
imp 2168 89
imp 2167 2169
imp 2170 89
imp 2124 2171
imp 2157 2172
= 5 384
imp 698 2174
= 709 734
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 708 2180
imp 2181 89
imp 704 2182
imp 2183 89
imp 2175 2184
imp 2185 89
imp 698 196
= 722 0
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 548 2192
imp 2193 89
imp 704 2194
imp 2195 89
imp 2187 2196
imp 2197 89
+ 1042 735
+ 0 737
= 2199 2200
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 109
imp 109 2207
imp 2209 89
imp 2208 2210
imp 2211 89
imp 2198 2212
imp 2186 2213
all 2214
= 384 0
= 5 734
imp 2216 2217
= 221 734
imp 2219 89
all 2220
imp 2221 89
= 174 734
imp 2223 89
all 2224
imp 2225 89
+ 737 17
= 2227 1042
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
imp 2226 2232
imp 2233 89
imp 2222 2234
imp 2235 89
imp 2218 2236
imp 2237 89
imp 2216 296
= 7 734
imp 2240 89
all 2241
imp 2242 89
+ 737 5
= 2244 117
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2243 2249
imp 2250 89
imp 2222 2251
imp 2252 89
imp 2239 2253
imp 2254 89
+ 1054 1043
= 2256 1046
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 109
imp 109 2263
imp 2265 89
imp 2264 2266
imp 2267 89
imp 2255 2268
imp 2238 2269
all 2270
all 2271
= 734 0
imp 2273 699
= 221 1042
imp 2275 89
all 2276
imp 2277 89
= 174 1042
imp 2279 89
all 2280
imp 2281 89
+ 1045 17
= 2283 132
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 2282 2288
imp 2289 89
imp 2278 2290
imp 2291 89
imp 2274 2292
imp 2293 89
imp 2273 296
= 7 1042
imp 2296 89
all 2297
imp 2298 89
+ 1045 5
= 2300 117
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2299 2305
imp 2306 89
imp 2278 2307
imp 2308 89
imp 2295 2309
imp 2310 89
+ 384 1055
+ 132 1057
= 2312 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 109
imp 109 2320
imp 2322 89
imp 2321 2323
imp 2324 89
imp 2311 2325
imp 2294 2326
all 2327
all 2328
all 2329
spec 756 17 889
spec 2330 117 2331
spec 2272 0 2332
spec 2215 5 2333
spec 2173 1 2334
mp 770 2335 889
mp 2099 2336 889
mp 2136 889 889
intro 2338
intro 2339
mp 2139 2337 2340
intro 2341
dne 2342
= 277 132
imp 2344 89
all 2345
imp 2346 89
= 420 5
imp 2348 89
all 2349
imp 2350 89
= 2070 2159
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2351 2358
spec 443 17 889
spec 2359 117 2360
mp 2347 2361 889
mp 2135 2343 2362
subst 555 1 0 2128 2363
mp 295 889 2364
intro 2365
gen 2366
mp 2101 2106 2367
intro 2368
dne 2369
intro 2370
mp 796 2087 2371
intro 2372
intro 2373
gen 2374
gen 2375
gen 2376
mp 803 2042 2377
intro 2378
= 0 0
imp 295 2380
+ 70 0
= 2382 0
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 301 2387
imp 2388 89
imp 301 2389
imp 2390 89
imp 2381 2391
imp 2392 89
= 759 0
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 664 2398
imp 2399 89
imp 276 2400
imp 2401 89
imp 476 2402
imp 2403 89
imp 2099 109
imp 2404 2405
imp 2107 295
+ 420 17
= 2408 0
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
imp 1880 2413
imp 2414 89
imp 2112 2415
imp 2416 89
imp 2407 2417
imp 2418 89
imp 2124 109
imp 2419 2420
all 2421
all 2406
all 2423
spec 775 0 889
spec 2424 5 2425
spec 2422 1 2426
spec 2406 0 2427
mp 787 2428 889
refl 0
law 2430
intro 2431
mp 2381 889 2432
mp 301 889 889
* 5 0
+ 2435 0
= 2436 0
spec 2384 0 889
* 17 0
+ 2439 0
= 2440 1
+ 0 0
add0 0
law 2443
+ 1 0
= 2440 2445
mul0 5
law 2447
refl 2436
law 2449
subst 2446 2435 0 2448 2450
subst 2441 2442 0 2444 2451
mp 2437 2438 2452
intro 2453
mp 2386 2434 2454
intro 2455
intro 2456
mp 2390 2433 2457
intro 2458
mp 2393 2429 2459
intro 2460
gen 2461
gen 2462
mp 790 2379 2463
intro 2464
imp 270 89
imp 2145 761
imp 2467 89
= 2408 384
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 1880 2473
imp 2474 89
= 117 17
imp 538 2470
imp 2477 89
imp 2476 89
imp 109 2479
= 513 384
imp 2481 89
all 2482
imp 2483 89
+ 418 117
= 2485 384
imp 2486 89
imp 2484 2487
imp 2488 89
+ 514 1
= 2490 734
imp 2491 89
all 2492
imp 2493 89
* 384 17
+ 2495 132
= 2496 734
imp 2497 89
imp 2494 2498
imp 2499 89
+ 385 1
= 2501 734
imp 2502 89
imp 2243 2503
imp 2504 89
= 132 1
imp 2506 89
imp 37 2507
imp 2508 89
imp 2505 2509
imp 2500 2510
s 734
+ 2512 1
= 2513 1042
imp 2514 89
all 2515
imp 2516 89
* 734 117
+ 2518 384
= 2519 1042
imp 2520 89
imp 2517 2521
imp 2522 89
+ 735 1
= 2524 1042
imp 2525 89
imp 2299 2526
imp 2527 89
= 384 1
imp 2529 89
imp 554 2530
imp 2531 89
imp 2528 2532
imp 2523 2533
all 2534
= 534 1054
imp 2536 89
all 2537
imp 2538 89
* 1042 132
+ 2540 17
= 2541 1054
imp 2542 89
imp 2539 2543
imp 2544 89
= 7 1054
imp 2546 89
all 2547
imp 2548 89
+ 1043 1
= 2550 1054
imp 2551 89
imp 2549 2552
imp 2553 89
= 132 5
imp 2555 556
imp 2556 89
imp 2554 2557
imp 2545 2558
all 2559
all 2560
v n9
= 534 2562
imp 2563 89
all 2564
imp 2565 89
* 1054 117
+ 2567 17
= 2568 2562
imp 2569 89
imp 2566 2570
imp 2571 89
= 7 2562
imp 2573 89
all 2574
imp 2575 89
+ 1055 1
= 2577 2562
imp 2578 89
imp 2576 2579
imp 2580 89
imp 2581 558
imp 2572 2582
all 2583
all 2584
all 2585
v n10
= 540 2587
imp 2588 89
imp 538 2589
imp 2590 89
= 549 2587
imp 2592 89
imp 548 2593
imp 2594 89
imp 2595 558
imp 2591 2596
all 2597
all 2598
all 2599
all 2600
spec 565 384 889
spec 2601 132 2602
spec 2586 5 2603
spec 2561 117 2604
spec 2535 1 2605
spec 2511 17 2606
mp 2489 2607 889
mp 2478 2608 889
mp 2476 889 889
intro 2610
intro 2611
mp 2480 2609 2612
intro 2613
dne 2614
intro 2615
mp 538 889 889
mp 2469 2617 889
intro 2618
mp 2478 2616 2619
mp 2476 889 2620
intro 2621
gen 2622
mp 2471 889 2623
intro 2624
dne 2625
intro 2626
mp 2472 889 889
intro 2628
intro 2629
mp 2474 889 2630
intro 2631
dne 2632
mp 2472 2627 2633
intro 2634
mp 1880 889 889
intro 2636
intro 2637
mp 2474 889 2638
intro 2639
dne 2640
mp 1880 2635 2641
intro 2642
= 5 132
imp 2107 2644
imp 2112 2475
imp 2646 89
imp 2645 2647
mp 2646 889 889
intro 2649
intro 2650
mp 2648 889 2651
intro 2652
dne 2653
= 0 117
imp 2655 89
= 2 132
imp 2657 89
all 2658
imp 2659 89
imp 1769 225
imp 102 2661
spec 215 0 889
spec 2662 117 2663
spec 102 117 889
mp 2660 2664 2665
subst 196 0 117 889 2431
mp 2107 889 2667
intro 2668
mp 2656 2666 2669
mp 2112 2654 2670
mp 2475 2643 2671
intro 2672
mp 2145 889 889
mp 760 2674 889
intro 2675
mp 2468 2673 2676
mp 37 889 2677
intro 2678
gen 2679
mp 762 889 2680
intro 2681
dne 2682
intro 2683
mp 763 889 889
intro 2685
intro 2686
mp 765 889 2687
intro 2688
dne 2689
mp 763 2684 2690
intro 2691
mp 664 889 889
intro 2693
intro 2694
mp 765 889 2695
intro 2696
dne 2697
mp 664 2692 2698
intro 2699
mp 767 889 889
intro 2701
intro 2702
mp 769 889 2703
intro 2704
dne 2705
= 0 17
imp 2707 89
spec 2662 17 2663
mp 2017 2709 2021
subst 196 0 17 889 2431
mp 270 889 2711
intro 2712
mp 2708 2710 2713
mp 276 2706 2714
mp 766 2700 2715
mp 109 889 2716
intro 2717
mp 272 889 889
intro 2719
intro 2720
mp 288 889 2721
intro 2722
dne 2723
mp 270 2724 889
subst 449 1 117 2725 1794
mp 758 889 889
intro 2727
intro 2728
mp 769 889 2729
intro 2730
dne 2731
mp 270 2732 889
subst 555 117 1 2726 2733
mp 109 889 2734
intro 2735
mp 2466 2718 2736
intro 2737
dne 2738
intro 2739
intro 2740
gen 2741
gen 2742
gen 2743
gen 2744
mp 776 2465 2745
intro 2746
imp 698 89
+ 132 1043
+ 17 1045
= 2749 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
= 534 734
imp 2758 89
all 2759
imp 2760 89
imp 2243 555
imp 2761 2762
imp 2757 2763
+ 117 1055
+ 17 1057
= 2765 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2299 109
imp 2282 2774
imp 2773 2775
all 2776
spec 669 132 889
spec 2777 5 2778
spec 2764 1 2779
= 736 1915
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
+ 384 737
= 1914 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
+ 734 1045
= 2749 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
+ 734 1043
= 2804 2750
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2811 2757
imp 2803 2812
+ 117 1057
= 2312 2814
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
= 2312 2766
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2773 2828
imp 2821 2829
all 2830
* 2562 5
+ 132 2832
* 2562 1
+ 117 2834
= 2833 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
+ 117 2832
+ 17 2834
= 2843 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
= 2833 2844
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2851 2858
imp 2842 2859
all 2860
all 2861
spec 416 132 889
spec 2862 5 2863
spec 2831 117 2864
spec 2813 1 2865
imp 2216 970
= 2244 384
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2243 2872
imp 2873 89
imp 2222 2874
imp 2875 89
imp 2867 2876
imp 2877 89
+ 17 1043
= 2879 2796
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2878 2886
spec 1980 132 1981
spec 2887 5 2888
mp 720 2889 889
mp 2795 2866 2890
+ 384 1045
= 2804 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
= 1044 2750
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 2811
imp 2899 2907
+ 1042 1055
= 2909 2814
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
= 2909 2766
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2773 2923
imp 2916 2924
all 2925
spec 2862 117 2863
spec 2926 17 2927
spec 2908 1 2928
mp 745 2929 889
+ 17 735
= 2931 738
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
+ 117 1043
= 2939 2750
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
+ 117 1045
= 2879 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2946 2954
+ 17 1055
= 2956 2814
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2773 2963
all 2964
spec 440 132 889
spec 2965 1 2966
spec 2955 17 2967
imp 2216 271
= 2244 132
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2243 2974
imp 2975 89
imp 2222 2976
imp 2977 89
imp 2969 2978
imp 2979 89
= 2879 2892
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2980 2987
spec 992 132 993
spec 2988 1 2989
mp 733 2990 889
mp 2938 2968 2991
mp 1929 2930 2992
mp 2787 2891 2993
mp 1922 2780 2994
mp 717 889 889
intro 2996
intro 2997
mp 719 889 2998
intro 2999
dne 3000
= 0 132
imp 3002 89
= 2 384
imp 3004 89
all 3005
imp 3006 89
spec 2662 132 2663
spec 102 132 889
mp 3007 3008 3009
subst 196 0 132 889 2431
mp 698 889 3011
intro 3012
mp 3003 3010 3013
mp 704 3001 3014
mp 708 889 889
intro 3016
intro 3017
mp 715 3015 3018
intro 3019
dne 3020
mp 708 2995 3021
mp 730 889 889
intro 3023
intro 3024
mp 732 889 3025
intro 3026
dne 3027
mp 704 3028 3014
mp 548 889 889
intro 3030
intro 3031
mp 728 3029 3032
intro 3033
dne 3034
mp 548 3022 3035
mp 109 889 3036
intro 3037
mp 721 889 889
intro 3039
intro 3040
mp 732 889 3041
intro 3042
dne 3043
mp 698 3044 889
subst 449 1 17 3045 1794
+ 384 681
+ 132 48
= 3047 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 2476
imp 2476 3055
imp 3057 89
imp 3056 3058
+ 734 681
= 3060 683
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 2506
imp 2506 3067
imp 3069 89
imp 3068 3070
imp 3071 89
spec 696 117 889
spec 3072 17 3073
mp 3056 889 889
intro 3075
intro 3076
mp 3059 3074 3077
intro 3078
dne 3079
+ 734 69
+ 384 70
= 3081 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
subst 3089 132 0 889 889
mp 3055 3080 3090
subst 2506 17 1 3046 3091
mp 700 889 889
intro 3093
intro 3094
mp 719 889 3095
intro 3096
dne 3097
mp 698 3098 889
subst 555 117 1 3092 3099
mp 109 889 3100
intro 3101
mp 2748 3038 3102
intro 3103
dne 3104
intro 3105
mp 746 889 3106
= 1914 738
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
= 736 1034
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
= 2804 1046
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 2757 2811
imp 3128 3129
spec 2926 5 2927
spec 3130 17 3131
= 2879 1046
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 2757 3139
spec 2965 5 2966
spec 3140 117 3141
mp 2795 3142 2890
mp 3121 3132 3143
refl 5
law 3145
subst 296 5 1 889 3146
subst 2987 1 5 3147 2991
mp 3114 3144 3148
intro 3149
mp 747 3107 3150
intro 3151
intro 3152
intro 3153
gen 3154
gen 3155
gen 3156
gen 3157
gen 3158
mp 757 2747 3159
intro 3160
* 0 17
+ 132 3162
= 3163 1
= 682 1
+ 17 0
add0 17
law 3167
= 682 118
spec 49 1 889
refl 683
law 3171
subst 3169 48 0 3170 3172
subst 3165 3166 17 3168 3173
subst 3164 683 17 3174 889
= 1 3163
+ 117 0
add0 117
law 3178
= 3163 133
spec 49 5 889
refl 682
law 3182
subst 3180 681 0 3181 3183
subst 3164 3177 117 3179 3184
subst 3176 682 117 3185 3183
subst 2506 682 17 3175 3186
mp 2476 889 3187
intro 3188
gen 3189
mp 686 889 3190
intro 3191
dne 3192
mp 37 889 3193
intro 3194
gen 3195
mp 689 889 3196
intro 3197
dne 3198
intro 3199
mp 691 889 3200
+ 132 681
= 3202 683
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
+ 17 681
= 3210 683
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
spec 679 0 889
spec 3217 5 3218
subst 3209 5 1 889 3219
intro 3220
mp 692 3201 3221
intro 3222
gen 3223
gen 3224
mp 697 3161 3225
intro 3226
+ 5 2439
+ 5 70
= 3228 3229
imp 3230 89
all 3231
imp 3232 89
spec 676 0 889
+ 1 2435
= 3235 3235
spec 3231 0 889
refl 3235
law 3238
mp 3236 3237 3239
intro 3240
mp 3233 3234 3241
intro 3242
gen 3243
gen 3244
mp 680 3227 3245
intro 3246
= 8 117
imp 3248 89
all 3249
imp 3250 89
imp 3251 555
imp 126 3252
spec 219 5 889
spec 3253 1 3254
+ 5 132
= 534 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 126
imp 411 3261
+ 5 384
= 174 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 113
imp 1922 3268
all 3269
spec 659 17 889
spec 3270 5 3271
spec 3262 1 3272
mp 428 3273 889
= 118 651
imp 3275 89
all 3276
imp 3277 89
= 133 5
imp 3279 89
all 3280
imp 3281 89
= 534 5
imp 3283 89
all 3284
imp 3285 89
imp 3282 3286
imp 2145 3287
= 513 17
imp 3289 89
all 3290
imp 3291 89
imp 113 2005
imp 3292 3293
all 3294
spec 130 6 889
spec 3295 17 3296
spec 3288 42 3297
mp 664 3298 889
= 25 42
spec 3276 1 889
+ 1 117
= 118 3302
spec 15 17 889
spec 3303 1 3304
mp 3300 3301 3305
intro 3306
mp 3278 3299 3307
mp 655 3274 3308
mp 113 3255 3309
= 7 605
imp 3311 89
all 3312
imp 3313 89
= 174 3256
imp 3315 89
all 3316
imp 3317 89
imp 3318 113
imp 404 3319
spec 3270 1 3271
spec 3320 5 3321
+ 132 387
= 2070 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 411 3330
= 2931 1034
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 1922 3338
all 3339
spec 440 17 889
spec 3340 5 3341
spec 3331 1 3342
mp 428 3343 889
mp 437 3322 3344
= 118 605
imp 3346 89
all 3347
imp 3348 89
imp 3282 191
imp 1880 3350
+ 5 17
imp 113 3286
imp 1876 3353
all 3354
spec 130 198 889
spec 3355 17 3356
spec 3351 3352 3357
mp 255 3358 889
= 18 3352
spec 3347 5 889
spec 3303 5 3304
mp 3360 3361 3362
intro 3363
mp 3349 3359 3364
mp 3314 3345 3365
mp 209 3310 3366
intro 3367
intro 3368
intro 3369
gen 3370
gen 3371
gen 3372
mp 670 3247 3373
intro 3374
= 174 17
imp 3376 89
all 3377
imp 3378 89
spec 186 5 889
+ 651 1
= 3381 17
imp 3382 89
all 3383
imp 3384 89
= 534 603
imp 3386 89
all 3387
imp 3388 89
+ 603 1
= 3390 5
imp 3391 89
all 3392
imp 3393 89
imp 3394 3286
imp 3389 3395
spec 3295 42 3296
spec 3396 5 3397
mp 655 3398 889
imp 191 3394
imp 404 3400
+ 17 384
+ 3402 1
= 3403 5
imp 3404 89
all 3405
imp 3406 89
imp 191 3407
imp 1922 3408
all 3409
spec 649 17 889
spec 3410 1 3411
spec 3401 5 3412
mp 437 3413 3344
imp 126 89
imp 3415 255
spec 510 5 889
spec 3416 1 3417
mp 205 3418 889
mp 305 3414 3419
mp 3385 3399 3420
mp 3379 3380 3421
intro 3422
dne 3423
intro 3424
intro 3425
gen 3426
gen 3427
gen 3428
mp 660 3375 3429
intro 3430
= 25 173
imp 3432 89
all 3433
imp 3434 89
= 118 233
imp 3436 89
all 3437
imp 3438 89
imp 3286 126
imp 3439 3440
= 133 17
imp 3442 89
all 3443
imp 3444 89
imp 113 3282
imp 3445 3446
all 3447
spec 130 5 889
spec 3448 6 3449
spec 3441 1 3450
spec 107 5 889
mp 3435 3451 3452
mp 191 3453 889
+ 117 132
+ 3455 1
= 3456 17
imp 3457 89
all 3458
imp 3459 89
= 164 17
imp 3461 89
all 3462
imp 3463 89
= 3456 140
imp 3465 89
all 3466
imp 3467 89
+ 132 384
+ 3469 1
= 3470 138
imp 3471 89
all 3472
imp 3473 89
= 139 5
imp 3475 89
all 3476
imp 3477 89
= 3470 5
imp 3479 89
all 3480
imp 3481 89
imp 3478 3482
imp 3474 3483
+ 384 734
+ 3485 1
= 3486 17
imp 3487 89
all 3488
imp 3489 89
= 3486 5
imp 3491 89
all 3492
imp 3493 89
imp 113 3494
imp 3490 3495
all 3496
spec 130 605 889
spec 3497 25 3498
spec 3484 5 3499
= 118 117
imp 3501 89
all 3502
imp 3503 89
= 133 132
imp 3505 89
all 3506
imp 3507 89
= 1248 5
imp 3509 89
all 3510
imp 3511 89
+ 132 5
= 3470 3513
imp 3514 89
all 3515
imp 3516 89
imp 3512 3517
imp 3508 3518
= 1248 384
imp 3520 89
all 3521
imp 3522 89
+ 384 17
+ 3524 1
+ 384 5
= 3525 3526
imp 3527 89
all 3528
imp 3529 89
imp 113 3530
imp 3523 3531
all 3532
+ 734 1
= 3534 117
imp 3535 89
all 3536
imp 3537 89
+ 734 17
+ 3539 1
= 3540 140
imp 3541 89
all 3542
imp 3543 89
imp 113 3544
imp 3538 3545
all 3546
all 3547
spec 149 17 889
spec 3548 17 3549
spec 3533 117 3550
spec 3519 1 3551
spec 97 17 889
mp 3504 3552 3553
= 387 5
imp 3555 89
all 3556
imp 3557 89
imp 197 3512
imp 3558 3559
spec 601 117 889
spec 3560 1 3561
+ 138 387
= 386 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 2351
imp 2351 3570
imp 3572 89
imp 3571 3573
+ 3524 737
= 736 3575
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 3558
imp 3558 3582
imp 3584 89
imp 3583 3585
imp 3586 89
+ 624 1045
= 2939 3588
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
= 737 5
imp 3596 89
all 3597
imp 3598 89
imp 3595 3599
imp 3599 3595
imp 3601 89
imp 3600 3602
imp 3603 89
all 3604
spec 639 117 889
spec 3605 17 3606
spec 3587 1 3607
mp 3571 889 889
intro 3609
intro 3610
mp 3574 3608 3611
intro 3612
dne 3613
= 1 140
refl 25
law 3616
subst 3615 25 5 889 3617
subst 2787 5 25 3618 889
mp 3570 3614 3619
mp 2351 3562 3620
mp 197 3621 889
mp 3282 3554 3622
mp 3468 3500 3623
= 140 1
imp 3625 3478
spec 115 25 889
spec 3626 5 3627
mp 110 3628 889
mp 3464 3624 3629
intro 3630
= 117 1
imp 3632 89
imp 2005 3633
spec 194 17 889
spec 3634 5 3635
mp 1876 3636 889
= 3177 1
= 3177 118
subst 449 1 0 889 1794
refl 3166
law 3641
subst 3639 0 1 3640 3642
subst 3638 25 5 889 3643
= 1 3177
subst 3645 3166 17 3168 3642
subst 3632 3166 5 3644 3646
mp 37 3637 3647
intro 3648
mp 197 3631 3649
mp 3460 889 3650
intro 3651
gen 3652
mp 112 3454 3653
intro 3654
dne 3655
intro 3656
intro 3657
gen 3658
gen 3659
gen 3660
mp 650 3431 3661
intro 3662
imp 2358 2351
spec 382 17 889
spec 3664 1 3665
+ 624 418
+ 3177 420
= 3667 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
+ 605 385
+ 3166 387
= 3676 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
= 396 2159
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3684 3691
+ 603 735
+ 605 737
= 3693 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 1041
all 3702
+ 603 1043
+ 605 1045
= 3704 3705
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
= 2749 2947
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3712 3719
all 3720
all 3721
spec 617 17 889
spec 3722 1 3723
spec 3703 0 3724
spec 3692 5 3725
+ 132 117
+ 3727 385
= 3728 397
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
+ 5 0
= 1 3166
add0 5
law 3738
refl 3736
law 3740
subst 3737 3736 5 3739 3741
refl 8
law 3743
spec 3331 8 3342
mp 632 3745 889
subst 3330 8 8 3744 3746
subst 3735 5 3736 3742 3747
mp 3675 3726 3748
mp 2058 3666 3749
intro 3750
mp 633 889 3751
= 3667 430
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
+ 3727 387
= 2070 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3735 3767
spec 3340 8 3341
spec 3768 5 3769
+ 132 0
+ 3771 387
= 2070 3772
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3691 3684
imp 1041 3701
all 3781
imp 3719 3712
all 3783
all 3784
spec 622 17 889
spec 3785 1 3786
spec 3782 0 3787
spec 3780 5 3788
spec 2359 1 2360
mp 357 3790 889
mp 2058 3789 3791
subst 3779 8 8 3744 3792
subst 3735 3736 5 3739 3793
mp 3759 3770 3794
intro 3795
mp 634 3752 3796
intro 3797
gen 3798
gen 3799
gen 3800
mp 640 3663 3801
intro 3802
+ 117 384
+ 3804 735
+ 3455 737
= 3805 3806
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
+ 132 734
+ 3814 1043
+ 3469 1045
= 3815 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
+ 3804 1080
= 3824 3806
imp 3825 89
all 3826
imp 3827 89
spec 3821 5 889
spec 3826 1 889
= 3824 1
+ 17 386
+ 117 1087
= 3833 1
+ 17 388
+ 117 1033
= 3836 1
* 1 384
+ 3838 605
+ 3455 735
= 1 3840
= 3840 1
+ 605 3838
+ 3455 1258
= 3844 1
+ 3838 117
+ 17 3846
+ 1258 1
+ 117 3848
+ 1258 118
= 3849 3850
+ 132 8
+ 5 133
= 3852 3853
all 3854
spec 34 17 889
spec 3855 3838 3856
spec 3851 117 3857
+ 117 3838
+ 17 3859
+ 132 1258
+ 117 3861
= 3862 118
spec 1104 3838 1105
refl 3860
law 3865
subst 3863 3859 3846 3864 3866
+ 117 133
= 3456 3868
+ 3513 1
= 3870 3852
all 3871
spec 23 17 889
spec 3872 117 3873
spec 3869 3838 3874
subst 3845 3860 3847 3867 3875
subst 3845 3847 3839 3858 3876
= 3840 3456
= 737 1124
spec 66 384 889
spec 3879 1 3880
refl 606
law 3882
subst 3878 387 3838 3881 3883
subst 3842 3843 3839 3877 3884
subst 3841 606 3839 3885 3883
= 3836 118
= 1033 133
subst 3888 387 3838 3881 1234
subst 1089 3859 3846 3864 3889
refl 3835
law 3891
subst 3887 388 3846 3890 3892
subst 3837 3847 3839 3858 3893
subst 3837 3839 606 3886 3894
= 3833 118
refl 3832
law 3897
subst 3896 386 388 889 3898
subst 3834 3835 606 3895 3899
* 5 384
+ 3901 603
= 1 3833
+ 3901 132
+ 17 3904
+ 1095 1
+ 117 3906
+ 1095 118
= 3907 3908
spec 3855 3901 3856
spec 3909 132 3910
+ 132 3901
spec 1250 3901 1251
= 1087 1248
spec 3879 5 3880
refl 386
law 3916
subst 3914 385 3901 3915 3917
subst 1088 3912 3904 3913 3918
subst 3896 386 3904 3919 3898
subst 3834 3905 3902 3911 3920
subst 3903 3832 3902 3921 3898
+ 603 3901
+ 3804 1095
= 3924 1
+ 17 3912
+ 384 1095
+ 117 3927
= 3928 118
refl 3926
law 3930
subst 3929 3912 3904 3913 3931
+ 3804 1
+ 117 1248
= 3933 3934
spec 3872 132 3873
spec 3935 3901 3936
subst 3925 3926 3905 3932 3937
subst 3925 3905 3902 3911 3938
= 3824 3933
refl 604
law 3941
subst 3940 385 3901 3915 3942
subst 3831 3923 3902 3939 3943
subst 3831 3902 3832 3922 3944
subst 3831 3832 606 3900 3945
mp 607 3830 3946
intro 3947
mp 3828 3829 3948
intro 3949
mp 3823 889 3950
intro 3951
gen 3952
mp 391 889 3953
intro 3954
dne 3955
mp 3813 889 3956
intro 3957
gen 3958
mp 394 889 3959
intro 3960
dne 3961
intro 3962
gen 3963
gen 3964
gen 3965
gen 3966
mp 623 3803 3967
intro 3968
= 1087 738
imp 3970 89
all 3971
imp 3972 89
spec 2897 5 889
spec 3971 1 889
= 3832 3835
+ 1 1087
+ 1 1033
= 3977 3978
= 1087 1033
imp 3979 3980
+ 734 1083
+ 1 3982
= 3983 13
= 3982 5
imp 3984 3985
all 3986
spec 46 386 889
spec 3987 388 3988
spec 3981 17 3989
= 1 3836
subst 3991 3835 3839 3894 3892
subst 3842 3839 3835 3992 3885
subst 3831 606 3835 3993 889
= 1 3824
subst 3995 604 3902 3944 3942
subst 3834 3902 604 3996 3921
subst 3834 604 3835 3994 3997
mp 3976 3990 3998
mp 389 3975 3999
intro 4000
mp 3973 3974 4001
intro 4002
mp 2899 889 4003
intro 4004
gen 4005
mp 609 889 4006
intro 4007
dne 4008
mp 745 889 4009
intro 4010
gen 4011
mp 612 889 4012
intro 4013
dne 4014
intro 4015
gen 4016
gen 4017
gen 4018
gen 4019
mp 618 3969 4020
intro 4021
+ 153 1
= 4023 17
imp 4024 89
all 4025
imp 4026 89
= 118 153
imp 4028 89
all 4029
imp 4030 89
= 133 151
imp 4032 89
all 4033
imp 4034 89
= 152 5
imp 4036 89
all 4037
imp 4038 89
imp 4039 3282
imp 4035 4040
= 1248 17
imp 4042 89
all 4043
imp 4044 89
imp 113 3512
imp 4045 4046
all 4047
spec 130 17 889
spec 4048 70 4049
spec 4041 5 4050
= 133 418
imp 4052 89
all 4053
imp 4054 89
imp 225 4055
spec 597 17 889
spec 4056 1 4057
spec 2662 1 2663
spec 102 1 889
mp 102 4059 4060
subst 196 0 1 889 2431
mp 196 889 4062
intro 4063
mp 1769 4061 4064
mp 225 4058 4065
mp 4031 4051 4066
= 153 1
imp 4068 4039
spec 115 70 889
spec 4069 5 4070
mp 377 4071 889
mp 4027 4067 4072
intro 4073
mul0 17
law 4075
= 153 277
refl 70
law 4078
subst 4077 1 0 889 4079
subst 4068 2439 0 4076 4080
= 1 153
subst 4082 70 5 889 4079
subst 555 70 0 4081 4083
mp 295 889 4084
intro 4085
mp 197 4074 4086
mp 122 889 4087
intro 4088
gen 4089
mp 379 889 4090
intro 4091
dne 4092
intro 4093
intro 4094
gen 4095
gen 4096
mp 602 4022 4097
intro 4098
* 17 51
+ 4100 1
= 4101 69
imp 4102 89
all 4103
imp 4104 89
= 25 4100
imp 4106 89
all 4107
imp 4108 89
* 117 51
= 118 4110
imp 4111 89
all 4112
imp 4113 89
+ 4110 1
= 4115 5
imp 4116 89
all 4117
imp 4118 89
imp 4119 126
imp 4114 4120
* 5 51
spec 3448 4122 3449
spec 4121 59 4123
= 5 4122
imp 555 126
spec 115 5 889
spec 4126 4122 4127
= 1 4100
spec 53 5 889
refl 4122
law 4131
subst 4129 4122 5 4130 4132
mp 4125 4128 4133
mp 4109 4124 4134
= 25 17
imp 4136 89
all 4137
imp 4138 89
= 4115 153
imp 4140 89
all 4141
imp 4142 89
imp 225 4143
imp 3504 4144
= 152 418
imp 4146 89
all 4147
imp 4148 89
imp 113 4149
imp 3508 4150
all 4151
= 1248 117
imp 4153 89
all 4154
imp 4155 89
+ 2495 1
= 4157 153
imp 4158 89
all 4159
imp 4160 89
imp 113 4161
imp 4156 4162
all 4163
all 4164
spec 162 5 889
spec 4165 5 4166
spec 4152 51 4167
spec 4145 1 4168
spec 97 5 889
mp 4139 4169 4170
mp 225 4171 889
mp 4105 4135 4172
intro 4173
gen 4174
gen 4175
mp 598 4099 4176
intro 4177
= 4023 132
imp 4179 89
imp 480 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 276 4185
imp 4186 89
imp 2088 4187
imp 4188 89
imp 4189 89
all 4190
= 256 384
imp 4192 89
imp 255 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 301 4198
imp 4199 89
imp 499 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
spec 507 17 889
spec 4205 5 4206
= 419 961
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
spec 4212 1 889
+ 117 2439
= 3229 4216
spec 582 0 889
= 368 1
+ 153 17
= 4220 1
* 117 0
+ 132 4222
= 1 4223
= 4223 1
= 4223 133
refl 4216
law 4227
subst 4226 2439 0 4076 4228
subst 4225 3177 117 3179 4229
subst 4224 4216 117 4230 4228
= 152 384
imp 4232 89
imp 548 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 2112 4238
imp 4239 89
imp 2407 4240
imp 4241 89
imp 2107 970
= 2113 384
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 480 4248
imp 4249 89
imp 2112 4250
imp 4251 89
imp 4243 4252
imp 4253 89
imp 4254 4179
imp 4242 4255
imp 698 295
= 4157 734
imp 4258 89
imp 2243 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 704 4264
imp 4265 89
imp 4257 4266
imp 4267 89
imp 698 1958
= 722 734
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 548 4274
imp 4275 89
imp 704 4276
imp 4277 89
imp 4269 4278
imp 4279 89
imp 4280 550
imp 4268 4281
all 4282
= 482 1042
imp 4284 89
imp 480 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 276 4290
imp 4291 89
imp 476 4292
imp 4293 89
= 1 734
imp 270 4295
= 278 1042
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
imp 255 4301
imp 4302 89
imp 276 4303
imp 4304 89
imp 4296 4305
imp 4306 89
= 256 734
imp 4307 4308
imp 4294 4309
all 4310
all 4311
spec 578 117 889
spec 4312 17 4313
spec 4283 1 4314
spec 4256 5 4315
mp 4189 4316 889
mp 770 4317 889
subst 4221 117 4216 4231 4318
+ 1109 5
= 1 4220
= 4220 42
refl 306
law 4323
subst 4322 70 1109 1159 4324
subst 4321 306 4320 4325 4324
+ 5 1109
spec 15 5 889
spec 3300 1109 4328
= 368 25
refl 3229
law 4331
subst 4330 70 1109 1159 4332
subst 4219 4327 4320 4329 4333
subst 4219 4320 306 4326 4334
subst 4219 306 4216 4319 4335
mp 4217 4218 4336
intro 4337
mp 584 4215 4338
intro 4339
mp 4214 889 4340
intro 4341
gen 4342
mp 4191 4207 4343
intro 4344
dne 4345
intro 4346
gen 4347
gen 4348
gen 4349
mp 591 4178 4350
intro 4351
imp 2107 270
+ 539 1
= 4354 384
imp 4355 89
imp 548 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 2112 4361
imp 4362 89
imp 4353 4363
imp 4364 89
imp 4254 486
imp 4365 4366
imp 2112 4367
imp 4280 553
imp 4268 4369
imp 704 4370
all 4371
imp 4308 89
imp 255 4373
imp 4374 89
imp 4307 4375
imp 4294 4376
imp 276 4377
all 4378
all 4379
spec 572 117 889
spec 4380 17 4381
spec 4372 5 4382
spec 4368 1 4383
mp 276 4384 2714
mp 493 4385 889
mp 289 4386 889
mp 257 889 889
intro 4388
intro 4389
mp 259 4387 4390
intro 4391
dne 4392
mp 257 889 4393
intro 4394
+ 481 5
= 4396 1
spec 3 1 889
= 4396 13
= 481 1
= 481 1109
refl 69
law 4402
subst 4401 17 0 889 4403
subst 4400 681 0 3181 4404
refl 256
law 4406
subst 4399 69 0 4405 4407
subst 4397 2 1 4398 4408
subst 4397 1 117 2725 4409
mp 257 889 4410
intro 4411
mp 2466 4395 4412
intro 4413
dne 4414
intro 4415
intro 4416
gen 4417
gen 4418
gen 4419
gen 4420
mp 579 4352 4421
intro 4422
mp 490 889 889
intro 4424
intro 4425
mp 492 889 4426
intro 4427
dne 4428
mp 276 4429 889
= 4396 132
imp 4431 89
imp 1880 4432
imp 4433 89
* 384 132
+ 4435 1
= 4436 734
imp 4437 89
imp 2243 4438
imp 4439 89
= 5 17
imp 4441 89
imp 3632 4442
+ 539 5
= 4444 384
imp 4445 89
imp 708 4446
imp 4447 89
+ 4435 17
= 4449 734
imp 4450 89
imp 2761 4451
imp 4452 89
imp 2505 2557
imp 4453 4454
= 513 1042
imp 4456 89
all 4457
imp 4458 89
* 734 384
+ 4460 117
= 4461 1042
imp 4462 89
imp 4459 4463
imp 4464 89
= 384 5
imp 4466 3633
imp 4467 89
imp 2528 4468
imp 4465 4469
all 4470
* 1042 734
+ 4472 17
= 4473 1054
imp 4474 89
imp 2539 4475
imp 4476 89
= 734 5
imp 4478 556
imp 4479 89
imp 2554 4480
imp 4477 4481
all 4482
all 4483
spec 2586 117 2603
spec 4484 5 4485
spec 4471 1 4486
spec 4455 17 4487
mp 4448 4488 889
mp 2478 4489 889
mp 4441 889 889
intro 4491
intro 4492
mp 4443 4490 4493
intro 4494
dne 4495
subst 4440 5 17 4496 889
intro 4497
mp 2478 4498 2619
mp 544 889 4499
intro 4500
gen 4501
mp 2471 889 4502
intro 4503
dne 4504
intro 4505
mp 2472 4506 2633
intro 4507
mp 1880 4508 2641
intro 4509
mp 2112 2654 889
mp 2475 4510 4511
intro 4512
mp 483 889 889
intro 4514
intro 4515
mp 485 889 4516
intro 4517
dne 4518
mp 483 4513 4519
intro 4520
mp 480 889 889
intro 4522
intro 4523
mp 485 889 4524
intro 4525
dne 4526
mp 480 4521 4527
intro 4528
mp 486 4529 889
mp 4434 889 4530
intro 4531
gen 4532
mp 488 4430 4533
intro 4534
dne 4535
intro 4536
intro 4537
intro 4538
gen 4539
gen 4540
gen 4541
gen 4542
mp 573 4423 4543
intro 4544
= 384 198
imp 4546 89
all 4547
spec 226 132 889
spec 2007 132 2012
mp 1997 4550 2022
intro 2617
intro 4552
mp 543 889 4553
intro 4554
dne 4555
mp 538 4551 4556
mp 704 4549 4557
= 132 17
imp 554 89
imp 4559 4560
imp 4561 89
= 513 6
imp 4563 89
all 4564
imp 4565 89
* 198 132
+ 4567 117
= 4568 734
imp 4569 89
imp 4566 4570
imp 4571 89
* 198 17
+ 4573 5
= 4574 734
imp 4575 89
imp 178 4576
imp 4577 89
= 118 384
imp 4579 89
all 4580
imp 4581 89
= 3534 5
imp 4583 89
all 4584
imp 4585 89
= 8 734
imp 4587 89
all 4588
imp 4589 89
imp 4590 2529
imp 4586 4591
spec 219 132 889
spec 4592 17 4593
= 534 173
imp 4595 89
all 4596
imp 4597 89
* 6 117
+ 4599 17
= 4600 1042
+ 58 132
= 4602 1042
= 8 132
imp 4604 89
all 4605
imp 4606 89
imp 4603 4607
imp 4601 4608
imp 4598 4609
= 513 233
imp 4611 89
all 4612
imp 4613 89
* 173 5
+ 4615 117
= 4616 1054
* 173 1
+ 4618 384
= 4619 1054
imp 4620 209
imp 4617 4621
imp 4614 4622
all 4623
= 2490 512
imp 4625 89
all 4626
imp 4627 89
* 233 5
+ 4629 132
= 4630 2562
+ 238 17
= 4632 2562
imp 4633 209
imp 4631 4634
imp 4628 4635
all 4636
all 4637
= 520 2587
= 523 2587
imp 4640 209
imp 4639 4641
imp 518 4642
all 4643
all 4644
all 4645
v n11
= 520 4647
= 523 4647
imp 4649 209
imp 4648 4650
imp 518 4651
all 4652
all 4653
all 4654
all 4655
spec 532 734 889
spec 4656 1 4657
spec 4646 5 4658
spec 4638 117 4659
spec 4624 17 4660
spec 4610 132 4661
mp 178 4662 889
mp 4575 4663 889
mp 4569 4664 889
mp 4156 4594 4665
= 2490 173
imp 4667 89
all 4668
imp 4669 89
* 6 384
+ 4671 132
= 4672 1042
+ 58 17
= 4674 1042
imp 4675 4590
imp 4673 4676
imp 4670 4677
= 2513 233
imp 4679 89
all 4680
imp 4681 89
+ 4615 384
= 4683 1054
+ 4618 117
= 4685 1054
imp 4686 209
imp 4684 4687
imp 4682 4688
all 4689
s 1042
+ 4691 1
= 4692 512
imp 4693 89
all 4694
imp 4695 89
+ 4629 734
= 4697 2562
imp 4698 4634
imp 4696 4699
all 4700
all 4701
spec 4646 117 4658
spec 4702 5 4703
spec 4690 132 4704
spec 4678 17 4705
mp 4566 4706 889
mp 4569 4707 889
mp 4575 4708 889
mp 4582 4666 4709
mp 4559 889 4710
+ 4567 5
= 4568 4712
= 1103 42
imp 4714 4559
= 1249 13
imp 4716 4466
all 4717
spec 46 117 889
spec 4718 5 4719
spec 4715 4567 4720
= 4672 1
= 1042 1
= 4600 4674
refl 132
law 4725
subst 1958 132 17 4710 4726
refl 4574
law 4728
subst 4724 17 132 4727 4729
= 1 4600
subst 4731 4574 734 889 4729
subst 4723 4574 4712 4730 4732
subst 4722 734 4712 4733 889
mp 4713 4721 4734
mp 554 4711 4735
intro 4736
intro 4737
mp 4575 889 889
intro 4739
intro 4740
mp 4577 889 4741
intro 4742
dne 4743
mp 4575 4738 4744
intro 4745
mp 178 889 889
intro 4747
intro 4748
mp 4577 889 4749
intro 4750
dne 4751
mp 178 4746 4752
intro 4753
+ 1135 17
= 4755 1042
imp 4756 89
imp 3286 4757
imp 4758 89
subst 4759 384 198 889 889
mp 4578 4754 4760
intro 4761
mp 4569 889 889
intro 4763
intro 4764
mp 4571 889 4765
intro 4766
dne 4767
mp 4569 4762 4768
intro 4769
mp 4566 889 889
intro 4771
intro 4772
mp 4571 889 4773
intro 4774
dne 4775
mp 4566 4770 4776
intro 4777
= 2490 5
imp 4779 89
all 4780
imp 4781 89
+ 3838 132
= 4783 1042
imp 4784 89
imp 4782 4785
imp 4786 89
subst 4787 384 198 889 889
mp 4572 4778 4788
mp 4562 889 4789
intro 4790
gen 4791
mp 4548 4558 4792
intro 4793
dne 4794
intro 4795
intro 4796
gen 4797
gen 4798
gen 4799
gen 4800
gen 4801
gen 4802
mp 566 4545 4803
intro 4804
* 514 17
+ 4806 132
s 4807
+ 4808 1
= 4809 4807
imp 4810 89
all 4811
imp 4812 89
spec 186 520 889
* 514 5
+ 4815 117
+ 4816 1
= 4817 4807
imp 4818 89
all 4819
imp 4820 89
= 4809 4816
imp 4822 89
all 4823
imp 4824 89
* 2512 117
+ 4826 384
s 4827
+ 4828 1
* 2512 17
+ 4830 132
= 4829 4831
imp 4832 89
all 4833
imp 4834 89
+ 4831 1
= 4836 5
imp 4837 89
all 4838
imp 4839 89
= 4829 5
imp 4841 89
all 4842
imp 4843 89
imp 4840 4844
imp 4835 4845
* 4691 132
+ 4847 734
s 4848
+ 4849 1
= 4850 17
imp 4851 89
all 4852
imp 4853 89
= 4850 5
imp 4855 89
all 4856
imp 4857 89
imp 113 4858
imp 4854 4859
all 4860
s 520
spec 130 4862 889
spec 4861 523 4863
spec 4846 520 4864
+ 4806 514
+ 4866 1
= 4867 4816
imp 4868 89
all 4869
imp 4870 89
= 4809 4866
imp 4872 89
all 4873
imp 4874 89
+ 4826 2512
= 4829 4876
imp 4877 89
all 4878
imp 4879 89
+ 4876 1
= 4881 5
imp 4882 89
all 4883
imp 4884 89
imp 4885 4844
imp 4880 4886
+ 519 512
spec 4861 4888 4863
spec 4887 523 4889
+ 4806 512
+ 4891 1
= 4892 4866
imp 4893 89
all 4894
imp 4895 89
= 4809 4891
imp 4897 89
all 4898
imp 4899 89
+ 4826 514
= 4829 4901
imp 4902 89
all 4903
imp 4904 89
+ 4901 1
= 4906 5
imp 4907 89
all 4908
imp 4909 89
imp 4910 4844
imp 4905 4911
+ 519 233
spec 4861 4913 4863
spec 4912 4888 4914
= 4862 4913
= 4808 1
imp 4917 4844
spec 115 4862 889
spec 4918 4913 4919
= 1 4891
addS 519 117
law 4922
refl 4913
law 4924
subst 4921 4913 4862 4923 4925
mp 4916 4920 4926
mp 4900 4915 4927
+ 4806 1
= 4929 4806
imp 4930 89
all 4931
imp 4932 89
+ 4826 1
= 4934 4826
imp 4935 89
all 4936
imp 4937 89
+ 4826 5
= 4906 4939
imp 4940 89
all 4941
imp 4942 89
imp 4782 4943
imp 4938 4944
+ 4847 1
= 4946 4847
imp 4947 89
all 4948
imp 4949 89
+ 4847 17
+ 4951 1
+ 4847 5
= 4952 4953
imp 4954 89
all 4955
imp 4956 89
imp 113 4957
imp 4950 4958
all 4959
s 1054
* 4961 384
+ 4962 1
= 4963 117
imp 4964 89
all 4965
imp 4966 89
+ 4962 17
+ 4968 1
= 4969 140
imp 4970 89
all 4971
imp 4972 89
imp 113 4973
imp 4967 4974
all 4975
all 4976
spec 149 519 889
spec 4977 519 4978
spec 4960 233 4979
spec 4945 512 4980
spec 97 519 889
mp 4933 4981 4982
mp 518 4983 889
mp 4896 4928 4984
mp 4875 4890 4985
+ 4815 1
= 4987 4816
imp 4988 89
all 4989
imp 4990 89
= 4867 4815
imp 4992 89
all 4993
imp 4994 89
= 4881 4830
imp 4996 89
all 4997
imp 4998 89
+ 4830 1
= 5000 5
imp 5001 89
all 5002
imp 5003 89
imp 5004 4885
imp 4999 5005
+ 4847 4691
+ 5007 1
= 5008 17
imp 5009 89
all 5010
imp 5011 89
= 5008 5
imp 5013 89
all 5014
imp 5015 89
imp 113 5016
imp 5012 5017
all 5018
spec 130 4888 889
spec 5019 522 5020
spec 5006 523 5021
* 514 173
+ 5023 1
= 5024 4815
imp 5025 89
all 5026
imp 5027 89
= 4867 5023
imp 5029 89
all 5030
imp 5031 89
* 2512 233
= 4881 5033
imp 5034 89
all 5035
imp 5036 89
+ 5033 1
= 5038 5
imp 5039 89
all 5040
imp 5041 89
imp 5042 4885
imp 5037 5043
* 512 6
spec 5019 5045 5020
spec 5044 522 5046
= 4888 5045
= 4866 1
imp 5049 4885
spec 115 4888 889
spec 5050 5045 5051
= 1 5023
mulS 512 5
law 5054
refl 5045
law 5056
subst 5053 5045 4888 5055 5057
mp 5048 5052 5058
mp 5032 5047 5059
= 2490 514
imp 5061 89
all 5062
imp 5063 89
= 2513 2512
imp 5065 89
all 5066
imp 5067 89
* 2512 5
= 5038 5069
imp 5070 89
all 5071
imp 5072 89
imp 3286 5073
imp 5068 5074
= 4692 4691
imp 5076 89
all 5077
imp 5078 89
* 4691 17
+ 5080 1
* 4691 5
= 5081 5082
imp 5083 89
all 5084
imp 5085 89
imp 113 5086
imp 5079 5087
all 5088
+ 4961 1
= 5090 117
imp 5091 89
all 5092
imp 5093 89
* 4961 17
+ 5095 1
= 5096 153
imp 5097 89
all 5098
imp 5099 89
imp 113 5100
imp 5094 5101
all 5102
all 5103
spec 162 512 889
spec 5104 512 5105
spec 5089 6 5106
spec 5075 1 5107
spec 97 512 889
mp 5064 5108 5109
mp 191 5110 889
mp 5028 5060 5111
mp 4995 5022 5112
= 523 523
spec 4989 17 889
refl 523
law 5116
mp 5114 5115 5117
intro 5118
mp 4991 5113 5119
mp 4871 4986 5120
mp 4825 4865 5121
= 523 520
= 4816 1
imp 5124 4840
spec 115 523 889
spec 5125 520 5126
= 1 4807
refl 520
law 5129
subst 5128 520 384 889 5130
subst 5124 384 520 5131 889
mp 5123 5127 5132
mp 4821 5122 5133
mp 4813 4814 5134
intro 5135
imp 209 89
spec 510 1 889
spec 509 5 5138
mp 5137 5139 889
mp 191 5136 5140
intro 5141
dne 5142
intro 5143
intro 5144
intro 5145
gen 5146
gen 5147
gen 5148
gen 5149
gen 5150
gen 5151
mp 533 4805 5152
intro 5153
imp 449 89
spec 215 1 889
spec 214 5 5156
imp 3415 3251
spec 211 5 889
spec 5158 1 5159
mp 205 5160 889
mp 209 5157 5161
spec 4126 1 4127
subst 449 1 5 889 1794
mp 109 5163 5164
mp 113 889 5165
intro 5166
mp 5155 5162 5167
intro 5168
gen 5169
gen 5170
mp 511 5154 5171
intro 5172
= 256 132
imp 5174 89
imp 255 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 225 5183
spec 268 5 889
spec 5184 1 5185
mp 225 5186 4065
imp 4191 89
imp 553 89
all 5189
imp 5190 89
imp 2112 5191
imp 5192 89
imp 2108 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
spec 5196 5 889
imp 486 4365
imp 553 4268
all 5201
imp 4375 4294
all 5203
all 5204
spec 497 117 889
spec 5205 17 5206
spec 5202 5 5207
spec 5200 1 5208
mp 260 5209 889
mp 493 5199 5210
intro 5211
mp 5198 889 5212
intro 5213
gen 5214
mp 262 889 5215
intro 5216
dne 5217
mp 5188 889 5218
intro 5219
gen 5220
mp 265 5187 5221
intro 5222
dne 5223
mp 506 889 5224
intro 5225
imp 196 2380
+ 2435 1
= 5228 17
imp 5229 89
imp 305 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 225 5235
imp 5236 89
imp 5227 5237
imp 5238 89
spec 504 0 889
mp 5227 889 2432
spec 1770 1 1771
mp 225 5242 889
mp 1768 5243 3640
intro 5244
dne 5245
intro 5246
mp 5236 5241 5247
intro 5248
mp 5239 5240 5249
intro 5250
mp 506 889 5251
intro 5252
mp 197 5226 5253
intro 5254
dne 5255
gen 5256
gen 5257
mp 508 5173 5258
intro 5259
spec 1770 17 1771
= 221 173
imp 5262 89
all 5263
imp 5264 89
imp 191 225
imp 5265 5266
spec 2010 198 2011
spec 5267 17 5268
spec 2018 1 2019
mp 102 5270 4060
mp 231 5269 5271
mp 255 889 889
intro 5273
intro 5274
mp 259 889 5275
intro 5276
dne 5277
mp 255 5272 5278
mp 276 5261 5279
refl 17
law 5281
subst 271 17 0 889 5282
mp 2707 5280 5283
intro 5284
dne 5285
intro 5286
mp 476 889 5287
spec 487 1 889
mp 260 5289 889
intro 5290
intro 5291
mp 490 5288 5292
intro 5293
intro 5294
gen 5295
gen 5296
gen 5297
gen 5298
mp 498 5260 5299
intro 5300
= 8 51
imp 5302 89
all 5303
imp 5304 89
spec 219 1 889
spec 218 51 5306
spec 446 1 889
spec 445 51 5308
mp 467 889 889
intro 5310
intro 5311
mp 469 889 5312
intro 5313
dne 5314
spec 231 51 889
mp 454 5315 5316
mp 458 889 889
intro 5318
intro 5319
mp 465 5317 5320
intro 5321
dne 5322
mp 458 5309 5323
mp 5305 5307 5324
mp 225 5325 4065
intro 5326
intro 5327
gen 5328
gen 5329
mp 475 5301 5330
intro 5331
+ 17 51
+ 5333 1
+ 5 51
= 5334 5335
imp 5336 89
all 5337
imp 5338 89
= 3870 18
imp 5340 89
all 5341
imp 5342 89
imp 5343 3445
all 5344
spec 171 5 889
spec 5345 1 5346
spec 169 51 5347
= 174 5335
imp 5349 89
all 5350
imp 5351 89
= 5334 173
imp 5353 89
all 5354
imp 5355 89
+ 117 51
+ 5357 1
= 5358 233
imp 5359 89
all 5360
imp 5361 89
= 5358 5
imp 5363 89
all 5364
imp 5365 89
imp 3286 5366
imp 5362 5367
+ 1 51
+ 132 51
+ 5370 1
= 5371 17
imp 5372 89
all 5373
imp 5374 89
= 5371 5
imp 5376 89
all 5377
imp 5378 89
imp 113 5379
imp 5375 5380
all 5381
spec 130 5335 889
spec 5382 6 5383
spec 5368 5369 5384
= 5335 6
= 5333 1
imp 5387 5366
spec 115 5335 889
spec 5388 6 5389
+ 51 5
= 1 173
= 173 1
spec 3300 51 4328
= 1 5333
s 3736
s 3166
= 5397 198
refl 5396
law 5399
subst 5398 3736 5 3739 5400
addS 5 0
law 5402
subst 5387 5396 6 5401 5403
refl 5335
law 5405
subst 5395 5335 6 5404 5406
subst 5393 5335 5391 5394 5407
refl 6
law 5409
subst 5392 6 5391 5408 5410
subst 5387 5391 6 5411 5394
mp 5386 5390 5412
mp 5356 5385 5413
= 7 5335
imp 5415 89
all 5416
imp 5417 89
imp 191 3286
imp 4598 5419
spec 3295 198 3296
spec 5420 5369 5421
mp 178 5422 889
= 198 5369
= 6 1
imp 5425 191
spec 115 198 889
spec 5426 5369 5427
= 1 5335
spec 15 1 889
spec 14 51 5430
refl 5369
law 5432
subst 5429 5369 221 5431 5433
= 5335 1
s 2445
= 5396 198
add0 1
law 5438
refl 5436
law 5440
subst 5437 2445 1 5439 5441
addS 1 0
law 5443
subst 5435 5436 198 5442 5444
subst 5429 5369 198 5445 5433
subst 5425 5369 221 5431 5446
subst 5425 221 5369 5434 5447
mp 5424 5428 5448
mp 5418 5423 5449
mp 5352 5414 5450
mp 5339 5348 5451
intro 5452
gen 5453
gen 5454
mp 447 5332 5455
intro 5456
= 419 2051
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
+ 17 4222
= 5465 369
imp 5466 89
all 5467
imp 5468 89
spec 5462 0 889
= 3228 1812
spec 5467 1 889
= 5465 1
+ 0 153
= 1 5474
= 5474 1
+ 0 1109
spec 3 1109 889
= 5474 2
refl 1812
law 5480
subst 5479 70 1109 1159 5481
subst 5476 5477 1109 5478 5482
subst 5475 1812 1109 5483 5481
subst 4068 1109 1812 5484 1159
subst 555 70 1812 5485 4083
= 5465 25
refl 3228
law 5488
subst 5487 2439 0 4076 5489
subst 5473 3736 5 3739 5490
subst 5473 5 1812 5486 5491
mp 5471 5472 5492
intro 5493
mp 5469 5470 5494
intro 5495
mp 5464 889 5496
intro 5497
gen 5498
mp 379 889 5499
intro 5500
dne 5501
intro 5502
gen 5503
gen 5504
mp 444 5457 5505
intro 5506
= 396 3323
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
= 1033 2788
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
spec 5519 1 889
= 421 419
spec 5509 5 889
+ 132 2495
= 1 5525
refl 419
law 5527
subst 5526 419 421 889 5528
mp 5523 5524 5529
intro 5530
mp 5511 5522 5531
intro 5532
mp 5521 889 5533
intro 5534
gen 5535
mp 424 889 5536
intro 5537
dne 5538
mp 5514 889 5539
intro 5540
gen 5541
mp 427 889 5542
intro 5543
dne 5544
intro 5545
gen 5546
gen 5547
gen 5548
mp 441 5507 5549
intro 5550
= 2909 1058
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
+ 1054 2832
+ 734 2834
= 5559 5560
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
* 1054 138
+ 1042 5568
= 5569 1058
imp 5570 89
all 5571
imp 5572 89
spec 5565 140 889
* 1042 140
+ 734 5575
* 1042 25
+ 132 5577
= 5576 5578
spec 5571 25 889
= 5569 1
+ 3982 1043
* 1054 132
+ 1042 5583
* 1054 17
+ 5584 5585
= 5586 1
+ 384 1290
+ 5588 1043
+ 734 2567
+ 5590 5585
= 5591 1
+ 1044 1290
+ 734 5585
+ 5594 2567
= 5595 1
+ 1046 1290
+ 2312 2567
= 5598 1
+ 1260 132
+ 1117 5600
* 1054 140
+ 384 5602
= 1 5603
= 5603 1
+ 1117 1260
+ 132 5606
* 5 1054
* 117 1054
+ 5608 5609
+ 384 5610
= 5611 1
+ 132 1260
+ 1117 5613
+ 384 5609
+ 5608 5615
+ 5608 1
= 5616 5617
spec 1250 1260 1251
refl 5614
law 5620
subst 5618 5613 5600 5619 5621
+ 384 5617
+ 5608 1248
= 5623 5624
+ 734 8
+ 5 3534
= 5626 5627
all 5628
spec 34 132 889
spec 5629 1117 5630
spec 5625 1260 5631
subst 5612 5614 5601 5622 5632
= 5603 1248
= 5602 1
* 1042 42
* 1054 651
= 5637 1
+ 1045 1290
+ 1055 2567
= 5640 1
+ 1117 1290
+ 5608 2567
= 5643 5617
* 1 1054
= 1057 5645
spec 66 1042 889
spec 5646 17 5647
refl 5642
law 5649
subst 5644 1290 1260 5648 5650
+ 1 2567
= 5640 5652
spec 5646 1 5647
refl 5639
law 5655
subst 5653 1045 1117 5654 5656
subst 5641 5642 5606 5651 5657
* 1054 8
+ 1055 1057
= 5659 5660
* 2562 8
+ 2832 2834
= 5662 5663
all 5664
spec 74 1042 889
spec 5665 1 5666
spec 5661 17 5667
subst 5638 5639 5606 5658 5668
= 5602 1057
refl 5577
law 5671
subst 5670 25 42 3305 5672
subst 5635 5636 5606 5669 5673
refl 5578
law 5675
subst 5634 5577 5606 5674 5676
subst 5605 5607 5601 5633 5677
subst 5604 5578 5601 5678 5676
+ 1117 132
+ 5680 1260
+ 5608 384
+ 5682 5609
= 5683 1
+ 5682 1
= 5685 5624
* 17 2562
+ 5687 5
+ 5688 1
+ 5687 8
= 5689 5690
all 5691
spec 23 1117 889
spec 5692 132 5693
spec 5686 1260 5694
subst 5684 5614 5601 5622 5695
+ 5680 1290
+ 5682 2567
= 5698 5685
refl 5697
law 5700
subst 5699 1290 1260 5648 5701
= 5598 5652
= 2312 1
+ 132 1117
spec 1250 1117 1251
= 2312 1248
refl 1046
law 5708
subst 5707 1045 1117 5654 5709
subst 5704 5705 5680 5706 5710
refl 5597
law 5712
subst 5703 1046 5680 5711 5713
subst 5599 5697 5681 5702 5714
subst 5599 5681 5601 5696 5715
subst 5599 5601 5578 5679 5716
= 5595 5652
refl 5593
law 5719
subst 5718 1044 1046 889 5720
subst 5596 5597 5578 5717 5721
+ 1260 384
+ 1126 5723
= 1 5595
+ 1126 384
+ 5726 1260
* 17 1054
+ 5728 734
+ 5729 5609
= 5730 1
+ 384 1260
+ 1126 5732
+ 734 5609
+ 5728 5734
+ 5728 1
= 5735 5736
+ 1 734
= 3534 5738
spec 15 384 889
spec 5739 1260 5740
refl 5733
law 5742
subst 5737 5732 5723 5741 5743
+ 5729 1
+ 5728 3534
= 5745 5746
* 117 2562
+ 5748 5
+ 5749 1
+ 5748 8
= 5750 5751
all 5752
spec 23 1126 889
spec 5753 384 5754
spec 5747 1260 5755
subst 5731 5733 5724 5744 5756
+ 5726 1290
+ 5729 2567
= 5759 5745
refl 5758
law 5761
subst 5760 1290 1260 5648 5762
= 5594 1
+ 384 1126
spec 5739 1126 5740
= 5594 3534
spec 5646 5 5647
refl 1044
law 5769
subst 5767 1043 1126 5768 5770
subst 5764 5765 5726 5766 5771
subst 5718 1044 5726 5772 5720
subst 5596 5758 5727 5763 5773
subst 5596 5727 5724 5757 5774
subst 5725 5593 5724 5775 5720
+ 5723 1126
+ 5609 734
+ 5778 5728
= 5779 1
+ 1260 5726
+ 5609 5736
+ 5609 1
+ 5728 5783
= 5782 5784
* 132 2562
+ 5786 8
+ 5786 1
+ 5 5788
= 5787 5789
all 5790
spec 34 1260 889
spec 5791 1126 5792
spec 5785 384 5793
+ 1260 5765
+ 734 5728
+ 5609 5796
= 5797 5783
refl 5795
law 5799
subst 5798 5765 5726 5766 5800
+ 5778 1
+ 5609 3534
= 5802 5803
+ 5786 5
+ 5805 1
= 5806 5787
all 5807
spec 23 1260 889
spec 5808 384 5809
spec 5804 1126 5810
subst 5780 5795 5781 5801 5811
subst 5780 5781 5724 5794 5812
+ 5723 1043
+ 5778 5585
= 5815 5802
refl 5814
law 5817
subst 5816 1043 1126 5768 5818
+ 1 5585
= 5591 5820
= 5590 1
= 5590 3534
refl 5588
law 5824
subst 5823 1290 1260 5648 5825
subst 5822 5732 5723 5741 5826
refl 5589
law 5828
subst 5821 5588 5723 5827 5829
subst 5592 5814 5777 5819 5830
subst 5592 5777 5724 5813 5831
subst 5592 5724 5593 5776 5832
subst 5592 5593 5578 5722 5833
= 5586 5820
refl 5582
law 5836
subst 5835 3982 5588 889 5837
subst 5587 5589 5578 5834 5838
+ 1172 734
+ 1126 5840
= 1 5586
+ 5840 1126
* 132 1054
+ 5844 1042
+ 5845 5728
= 5846 1
+ 1126 734
+ 1172 5848
+ 5844 5736
+ 5844 1
+ 5728 5851
= 5850 5852
* 384 2562
+ 5854 8
+ 5854 1
+ 5 5856
= 5855 5857
all 5858
spec 34 1172 889
spec 5859 1126 5860
spec 5853 734 5861
+ 734 1126
+ 1172 5863
+ 1042 5728
+ 5844 5865
= 5866 5851
+ 1042 1
+ 1 1042
= 5868 5869
spec 15 734 889
spec 5870 1126 5871
refl 5864
law 5873
subst 5867 5863 5848 5872 5874
+ 5845 1
+ 5844 5868
= 5876 5877
+ 5854 5
+ 5879 1
= 5880 5855
all 5881
spec 23 1172 889
spec 5882 734 5883
spec 5878 1126 5884
subst 5847 5864 5849 5875 5885
subst 5847 5849 5841 5862 5886
+ 5840 1043
+ 5845 5585
= 5889 5876
refl 5888
law 5891
subst 5890 1043 1126 5768 5892
= 5584 1
+ 734 1172
spec 5870 1172 5871
= 5584 5868
spec 5646 117 5647
refl 3982
law 5899
subst 5897 1083 1172 5898 5900
subst 5894 5895 5840 5896 5901
subst 5835 3982 5840 5902 5837
subst 5587 5888 5843 5893 5903
subst 5587 5843 5841 5887 5904
subst 5842 5582 5841 5905 5837
+ 1126 1172
+ 734 5907
+ 5728 5844
+ 1042 5909
= 5910 1
+ 1126 5895
+ 1042 5844
+ 5728 5913
= 5914 5736
refl 5912
law 5916
subst 5915 5895 5840 5896 5917
+ 1042 5736
+ 5728 5868
= 5919 5920
+ 1054 8
+ 1054 1
+ 5 5923
= 5922 5924
all 5925
spec 34 734 889
spec 5926 1126 5927
spec 5921 1172 5928
subst 5911 5912 5841 5918 5929
= 5569 5868
= 5568 1
* 1042 651
* 1054 603
= 5934 1
+ 1043 1083
+ 5585 5583
= 5937 1
+ 1126 1083
+ 5728 5583
= 5940 5736
refl 5939
law 5942
subst 5941 1083 1172 5898 5943
+ 1 5583
= 5937 5945
refl 5936
law 5947
subst 5946 1043 1126 5768 5948
subst 5938 5939 5907 5944 5949
* 1054 25
+ 5585 1057
= 5951 5952
spec 5665 5 5666
spec 5953 117 5954
subst 5935 5936 5907 5950 5955
= 5568 1057
spec 1104 5 1105
refl 5575
law 5959
subst 5957 140 651 5958 5960
subst 5932 5933 5907 5956 5961
refl 5576
law 5963
subst 5931 5575 5907 5962 5964
subst 5581 5908 5841 5930 5965
subst 5581 5841 5582 5906 5966
subst 5581 5582 5578 5839 5967
mp 5579 5580 5968
intro 5969
mp 5573 5574 5970
intro 5971
mp 5567 889 5972
intro 5973
gen 5974
mp 1049 889 5975
intro 5976
dne 5977
mp 5558 889 5978
intro 5979
gen 5980
mp 1052 889 5981
intro 5982
dne 5983
mp 3128 889 5984
intro 5985
gen 5986
mp 391 889 5987
intro 5988
dne 5989
mp 3121 889 5990
intro 5991
gen 5992
mp 394 889 5993
intro 5994
dne 5995
intro 5996
intro 5997
gen 5998
gen 5999
gen 6000
gen 6001
mp 417 5551 6002
intro 6003
+ 117 151
= 420 6005
imp 6006 89
all 6007
imp 6008 89
= 420 151
imp 6010 89
all 6011
imp 6012 89
= 387 3513
imp 6014 89
all 6015
imp 6016 89
= 387 132
imp 6018 89
all 6019
imp 6020 89
imp 6017 6021
imp 3558 6022
= 737 18
imp 6024 89
all 6025
imp 6026 89
= 737 17
imp 6028 89
all 6029
imp 6030 89
imp 6027 6031
imp 3599 6032
all 6033
spec 366 117 889
spec 6034 17 6035
spec 6023 153 6036
= 153 153
spec 6011 5 889
refl 153
law 6040
mp 6038 6039 6041
intro 6042
mp 6013 6037 6043
= 277 368
spec 6007 1 889
= 418 1
= 1 6005
refl 368
law 6049
subst 6048 368 369 889 6050
+ 0 418
= 1 6052
= 6052 1
+ 0 1135
spec 3 1135 889
= 6052 2
* 1 132
= 420 6058
spec 66 117 889
spec 6059 1 6060
refl 369
law 6062
subst 6057 277 1135 6061 6063
subst 6054 6055 1135 6056 6064
subst 6053 369 1135 6065 6063
subst 6047 1135 369 6066 6061
subst 6047 369 368 6051 6067
mp 6045 6046 6068
intro 6069
mp 6009 6044 6070
mp 878 889 6071
intro 6072
gen 6073
mp 372 889 6074
intro 6075
dne 6076
mp 349 889 6077
intro 6078
gen 6079
mp 375 889 6080
intro 6081
dne 6082
intro 6083
gen 6084
gen 6085
mp 383 6004 6086
intro 6087
= 277 3352
imp 6089 89
all 6090
imp 6091 89
= 420 17
imp 6093 89
all 6094
imp 6095 89
= 420 18
imp 6097 89
all 6098
imp 6099 89
imp 6100 2351
imp 6096 6101
= 387 17
imp 6103 89
all 6104
imp 6105 89
= 387 18
imp 6107 89
all 6108
imp 6109 89
imp 6110 3558
imp 6106 6111
all 6112
spec 361 17 889
spec 6113 1 6114
spec 6102 5 6115
mp 357 6116 889
spec 3300 1 4328
subst 2351 8 13 6118 889
mp 6092 6117 6119
intro 6120
intro 6121
gen 6122
gen 6123
gen 6124
mp 367 6088 6125
intro 6126
= 420 624
imp 6128 89
all 6129
= 387 117
imp 6131 89
all 6132
imp 6133 89
+ 3727 1
= 6135 132
imp 6136 89
all 6137
imp 6138 89
spec 92 132 889
subst 3599 0 17 5283 6140
intro 6141
= 118 0
imp 6143 89
all 6144
imp 6145 89
spec 344 17 889
+ 0 132
= 3456 6148
imp 6149 89
all 6150
imp 6151 89
+ 0 5
= 3870 6153
imp 6154 89
all 6155
imp 6156 89
= 133 0
imp 6158 89
all 6159
imp 6160 89
imp 6157 6161
+ 3526 1
= 6163 18
imp 6164 89
all 6165
imp 6166 89
imp 6167 4045
all 6168
spec 171 17 889
spec 6169 0 6170
spec 6162 117 6171
= 6135 6148
imp 6173 89
all 6174
imp 6175 89
= 3456 3727
imp 6177 89
all 6178
imp 6179 89
+ 384 132
= 3470 6181
imp 6182 89
all 6183
imp 6184 89
+ 6181 1
= 6186 5
imp 6187 89
all 6188
imp 6189 89
imp 6190 3482
imp 6185 6191
+ 0 117
spec 3497 624 3498
spec 6192 6193 6194
= 605 624
= 3455 1
imp 6197 3482
spec 115 605 889
spec 6198 624 6199
= 1 3727
spec 1104 17 1105
refl 624
law 6203
subst 6201 624 605 6202 6204
mp 6196 6200 6205
mp 6180 6195 6206
= 133 6148
imp 6208 89
all 6209
imp 6210 89
= 6186 384
imp 6212 89
all 6213
imp 6214 89
imp 3512 6190
imp 6215 6216
+ 734 384
+ 6218 1
= 6219 17
imp 6220 89
all 6221
imp 6222 89
= 6219 5
imp 6224 89
all 6225
imp 6226 89
imp 113 6227
imp 6223 6228
all 6229
spec 130 624 889
spec 6230 117 6231
spec 6217 6193 6232
mp 6139 6233 889
= 117 6193
imp 2506 3512
spec 115 117 889
spec 6236 6193 6237
= 1 6148
spec 3 117 889
refl 6193
law 6241
subst 6239 6193 117 6240 6242
mp 6235 6238 6243
mp 6211 6234 6244
mp 6176 6207 6245
mp 6152 6172 6246
mp 6146 6147 6247
mp 270 6142 6248
intro 6249
= 2501 132
imp 6251 89
all 6252
imp 6253 89
= 6135 385
imp 6255 89
all 6256
imp 6257 89
= 6186 1080
imp 6259 89
all 6260
imp 6261 89
+ 1080 1
= 6263 5
imp 6264 89
all 6265
imp 6266 89
imp 6267 6190
imp 6262 6268
spec 6230 420 6231
spec 6269 117 6270
= 624 420
= 3727 1
imp 6273 6190
spec 115 624 889
spec 6274 420 6275
= 1 385
refl 420
law 6278
subst 6277 420 624 889 6279
mp 6272 6276 6280
mp 6258 6271 6281
= 4157 132
imp 6283 89
all 6284
imp 6285 89
= 2501 2495
imp 6287 89
all 6288
imp 6289 89
= 6263 2518
imp 6291 89
all 6292
imp 6293 89
+ 2518 1
= 6295 5
imp 6296 89
all 6297
imp 6298 89
imp 6299 6267
imp 6294 6300
+ 1083 1
= 6302 17
imp 6303 89
all 6304
imp 6305 89
= 6302 5
imp 6307 89
all 6308
imp 6309 89
imp 113 6310
imp 6306 6311
all 6312
spec 130 420 889
spec 6313 418 6314
spec 6301 117 6315
= 3534 734
imp 6317 89
all 6318
imp 6319 89
= 6263 735
imp 6321 89
all 6322
imp 6323 89
imp 113 6324
imp 6320 6325
= 5868 1042
imp 6327 89
all 6328
imp 6329 89
+ 1290 1
= 6331 1043
imp 6332 89
all 6333
imp 6334 89
imp 113 6335
imp 6330 6336
all 6337
= 5923 117
imp 6339 89
all 6340
imp 6341 89
+ 5585 1
= 6343 153
imp 6344 89
all 6345
imp 6346 89
imp 113 6347
imp 6342 6348
all 6349
all 6350
spec 162 132 889
spec 6351 132 6352
spec 6338 1 6353
spec 6326 5 6354
spec 97 132 889
mp 3523 6355 6356
mp 209 6357 5161
mp 6290 6316 6358
= 418 117
= 2495 1
imp 6361 6299
spec 115 418 889
spec 6362 117 6363
mp 6360 6364 889
mp 6286 6359 6365
mp 6254 6282 6366
mp 6139 6250 6367
mp 6134 889 6368
intro 6369
= 737 132
imp 6371 89
all 6372
imp 6373 89
spec 6372 1 889
= 3323 3727
+ 1 735
= 6377 1103
= 735 132
imp 6378 6379
+ 1 1290
= 6381 13
= 1290 5
imp 6382 6383
all 6384
spec 46 387 889
spec 6385 117 6386
spec 6380 132 6387
= 736 1
+ 2495 387
+ 2518 735
= 6391 1
* 384 25
* 734 140
= 6394 1
= 6394 737
refl 6393
law 6397
subst 6396 25 5 889 6398
subst 6395 385 3727 889 6399
= 1 6394
* 734 118
+ 2518 737
= 6402 6403
* 1042 8
+ 1043 1045
= 6405 6406
all 6407
spec 74 384 889
spec 6408 17 6409
spec 6404 1 6410
subst 6401 6393 6390 6411 6398
subst 6392 6393 3727 6400 6412
= 736 6377
= 1 2518
refl 2495
law 6416
subst 6415 2495 132 889 6417
refl 3323
law 6419
subst 6414 132 2495 6418 6420
subst 6389 6390 3727 6413 6421
mp 6376 6388 6422
mp 6131 6375 6423
intro 6424
mp 6374 889 6425
intro 6426
gen 6427
mp 112 889 6428
intro 6429
dne 6430
mp 6134 889 6431
intro 6432
mp 205 6370 6433
intro 6434
dne 6435
mp 6134 889 6436
intro 6437
gen 6438
mp 6130 889 6439
intro 6440
dne 6441
mp 6096 889 6442
intro 6443
gen 6444
mp 348 889 6445
intro 6446
dne 6447
intro 6448
intro 6449
gen 6450
gen 6451
gen 6452
mp 362 6127 6453
intro 6454
spec 218 0 5306
mp 343 6456 889
mp 102 6457 4060
intro 6458
gen 6459
mp 345 6455 6460
intro 6461
spec 926 1 889
= 849 1
subst 296 5 323 889 3146
* 1828 1
* 1828 5
= 6467 1
+ 55 55
* 51 5
+ 6470 6470
= 6471 1
+ 1 55
+ 5 6470
= 6474 8
spec 56 1 889
refl 6473
law 6477
subst 6475 55 1 6476 6478
+ 1 6470
= 6471 6480
refl 6469
law 6482
subst 6481 55 1 6476 6483
subst 6472 6473 323 6479 6484
= 6466 6469
* 5391 1
+ 55 59
= 6487 6488
all 6489
spec 80 51 889
spec 6490 51 6491
spec 6486 1 6492
subst 6468 6469 323 6485 6493
= 849 64
refl 329
law 6496
subst 6495 328 1828 1847 6497
subst 6464 6466 323 6494 6498
subst 6464 323 5 6465 6499
mp 330 6463 6500
intro 6501
mp 928 889 6502
intro 6503
gen 6504
mp 326 889 6505
intro 6506
dne 6507
intro 6508
mp 334 889 6509
spec 860 1 889
= 1 849
subst 6512 329 5 889 6497
subst 555 329 323 6499 6513
mp 324 6511 6514
intro 6515
mp 862 889 6516
intro 6517
gen 6518
mp 332 889 6519
intro 6520
dne 6521
intro 6522
mp 335 6510 6523
intro 6524
gen 6525
mp 339 6462 6526
intro 6527
imp 289 89
all 6529
imp 6530 89
imp 4254 89
all 6532
imp 6533 89
spec 6532 1 889
imp 486 4254
imp 553 4280
all 6537
imp 4375 4307
all 6539
all 6540
spec 293 117 889
spec 6541 17 6542
spec 6538 5 6543
spec 6536 1 6544
mp 260 6545 889
mp 289 6535 6546
intro 6547
mp 6534 889 6548
intro 6549
gen 6550
mp 262 889 6551
intro 6552
dne 6553
mp 6531 889 6554
intro 6555
gen 6556
mp 265 5187 6557
intro 6558
dne 6559
mp 320 889 6560
intro 6561
= 5 5
imp 196 6563
+ 59 17
= 6565 17
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 191 6570
imp 6571 89
imp 225 6572
imp 6573 89
imp 6564 6574
imp 6575 89
spec 318 5 889
intro 3146
mp 6564 889 6578
mp 6573 6579 5247
intro 6580
mp 6576 6577 6581
intro 6582
mp 320 889 6583
intro 6584
mp 197 6562 6585
intro 6586
dne 6587
gen 6588
gen 6589
mp 322 6528 6590
intro 6591
mp 272 889 5287
mp 255 889 5278
spec 280 5 889
mp 259 889 4390
intro 6596
dne 6597
mp 257 6595 6598
intro 6599
mp 282 6594 6600
intro 6601
intro 6602
mp 286 6593 6603
intro 6604
intro 6605
gen 6606
gen 6607
gen 6608
gen 6609
mp 294 6592 6610
intro 6611
spec 226 1 889
mp 225 6613 889
imp 4185 89
all 6615
imp 6616 89
imp 4198 89
all 6618
imp 6619 89
subst 296 5 198 889 3146
= 7 173
imp 6622 89
all 6623
imp 6624 89
+ 4618 5
= 6626 132
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 6625 6631
imp 6632 89
imp 6633 89
all 6634
spec 250 1 889
spec 249 17 6636
= 7 512
imp 6638 89
all 6639
imp 6640 89
+ 4629 1
= 6642 384
imp 6643 89
imp 6641 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
= 7 514
imp 6653 89
all 6654
imp 6655 89
+ 519 1
= 6657 734
imp 6658 89
imp 6656 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
spec 6665 1 889
= 174 233
imp 6669 89
all 6670
imp 6671 89
imp 6672 6628
imp 6673 89
spec 6647 5 889
mp 6672 889 889
mp 6627 6676 889
intro 6677
mp 6674 6675 6678
intro 6679
mp 6649 6668 6680
intro 6681
mp 6667 889 6682
intro 6683
gen 6684
mp 6629 889 6685
intro 6686
dne 6687
intro 6688
mp 6630 889 889
intro 6690
intro 6691
mp 6632 889 6692
intro 6693
dne 6694
mp 6630 6689 6695
intro 6696
mp 6625 889 889
intro 6698
intro 6699
mp 6632 889 6700
intro 6701
dne 6702
mp 6625 6697 6703
intro 6704
mp 6633 6705 889
mp 6652 889 6706
intro 6707
gen 6708
mp 6635 6637 6709
intro 6710
dne 6711
subst 6620 198 5 6621 6712
mp 6617 889 6713
intro 6714
gen 6715
mp 201 6614 6716
intro 6717
dne 6718
intro 6719
gen 6720
gen 6721
mp 269 6612 6722
intro 6723
= 239 173
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
imp 237 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 249 6734
all 6735
= 6626 0
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
imp 6625 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
ind 249
+ 58 0
= 6748 0
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 231 6753
imp 6754 89
spec 6744 0 889
spec 231 1 889
mp 231 889 6757
* 198 0
+ 6759 0
= 6760 0
spec 6750 0 889
* 6 0
+ 6763 0
= 6764 1
mul0 198
law 6766
add0 6759
law 6768
subst 6765 6759 0 6767 6769
mp 6761 6762 6770
intro 6771
mp 6752 6758 6772
intro 6773
mp 6755 6756 6774
intro 6775
mp 6746 6747 6776
+ 522 5
= 6778 233
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 6641 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
mp 243 889 889
intro 6789
intro 6790
mp 245 889 6791
intro 6792
dne 6793
* 514 1
+ 6795 5
= 6796 512
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
imp 6656 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
= 6 233
imp 6807 89
s 173
+ 6809 1
= 6810 512
imp 6811 89
all 6812
imp 6813 89
+ 522 173
= 6815 233
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
imp 6814 6820
imp 6821 89
spec 6804 6 889
= 174 512
imp 6824 89
all 6825
imp 6826 89
imp 5393 89
s 233
+ 6829 1
= 6830 5
imp 6831 89
all 6832
imp 6833 89
imp 6828 6834
imp 3286 6835
spec 215 6 889
spec 6836 233 6837
mp 6827 6838 889
mp 6808 6839 889
mp 6814 889 6840
+ 238 6
= 6842 173
spec 6817 1 889
+ 519 173
= 6845 1
s 239
+ 519 17
s 6848
= 6849 198
refl 6847
law 6851
subst 6850 239 17 889 6852
addS 238 5
law 6854
subst 6846 6847 173 6853 6855
mp 6843 6844 6856
intro 6857
mp 6819 6841 6858
intro 6859
mp 6822 6823 6860
intro 6861
mp 6806 889 6862
intro 6863
+ 522 0
= 6865 233
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 2001 6870
imp 6871 89
spec 6804 0 889
spec 231 117 889
mp 2001 889 6874
* 233 198
+ 6876 0
= 6877 173
spec 6867 198 889
+ 5045 0
= 6880 1
+ 238 233
= 4888 1
+ 64 1
+ 64 173
= 6884 6885
= 1 512
subst 5392 6 233 889 5410
refl 233
law 6889
subst 6887 233 6 6888 6890
+ 58 6
refl 6892
law 6893
subst 6886 6 233 6891 6894
subst 6883 6842 173 6856 6895
mulS 233 1
law 6897
add0 6876
law 6899
subst 6881 6876 6882 6898 6900
subst 6881 6882 173 6896 6901
mp 6878 6879 6902
intro 6903
mp 6869 6875 6904
intro 6905
mp 6872 6873 6906
intro 6907
mp 6806 889 6908
intro 6909
mp 6808 6864 6910
intro 6911
dne 6912
mp 6806 889 6913
intro 6914
gen 6915
mp 242 6794 6916
intro 6917
dne 6918
intro 6919
mp 237 889 889
intro 6921
intro 6922
mp 245 889 6923
intro 6924
dne 6925
mp 237 6920 6926
mp 6788 889 6927
intro 6928
gen 6929
mp 248 889 6930
intro 6931
dne 6932
intro 6933
gen 6934
mp 6736 6777 6935
gen 6936
mp 251 6724 6937
intro 6938
gen 5271
mp 232 6939 6940
intro 6941
spec 203 1 889
mp 197 6943 5245
intro 6944
gen 6945
mp 227 6942 6946
intro 6947
spec 3295 1 3296
spec 3354 5 6949
imp 556 3286
imp 126 6951
spec 215 5 889
spec 6952 1 6953
mp 113 6954 889
mp 192 6955 889
mp 191 6950 6956
mp 209 6957 889
mp 3379 3380 6958
intro 6959
dne 6960
intro 6961
intro 6962
gen 6963
gen 6964
mp 220 6948 6965
intro 6966
mp 197 6943 889
= 513 117
imp 6969 89
all 6970
imp 6971 89
spec 6970 1 889
+ 512 5
= 6974 1
= 1 138
refl 140
law 6977
subst 6976 140 17 889 6978
subst 271 17 140 6979 5282
= 6974 133
+ 51 3302
+ 117 198
+ 132 6
= 1 6984
= 6984 1
+ 117 221
+ 132 5391
= 6988 1
+ 51 118
+ 51 3513
= 6991 221
spec 1104 1 1105
refl 6990
law 6994
subst 6992 118 3302 6993 6995
+ 132 221
+ 51 133
= 6997 6998
+ 384 8
+ 5 1248
= 7000 7001
all 7002
spec 34 117 889
spec 7003 51 7004
spec 6999 1 7005
subst 6989 6990 6982 6996 7006
= 6984 133
refl 6983
law 7009
subst 7008 198 221 5447 7010
subst 6986 6987 6982 7007 7011
subst 6985 6983 6982 7012 7010
+ 51 117
+ 7014 1
+ 51 132
+ 7016 5
= 7017 1
+ 7016 1
= 7019 6998
+ 5391 1
+ 51 8
= 7021 7022
all 7023
spec 23 51 889
spec 7024 117 7025
spec 7020 1 7026
subst 7018 6990 6982 6996 7027
= 6974 13
= 512 1
spec 1104 51 1105
= 1 5370
= 5370 1
s 3177
s 3771
= 7035 198
refl 7034
law 7037
subst 7036 3177 117 3179 7038
addS 117 0
law 7040
subst 7033 7034 233 7039 7041
refl 5357
law 7043
subst 7032 5357 233 7042 7044
subst 7030 5357 7014 7031 7045
refl 534
law 7047
subst 7029 233 7014 7046 7048
subst 6975 7015 6982 7028 7049
subst 6975 6982 6983 7013 7050
subst 6981 198 5 6621 7051
subst 6975 140 17 6980 7052
mp 1873 6973 7053
intro 7054
mp 6972 889 7055
intro 7056
gen 7057
mp 201 6968 7058
intro 7059
dne 7060
mp 1876 889 7061
intro 7062
= 117 118
subst 7064 0 1 3640 3646
subst 3632 25 5 889 7065
mp 37 889 7066
intro 7067
dne 7068
mp 1876 889 7069
intro 7070
mp 197 7063 7071
intro 7072
dne 7073
mp 1876 889 7074
intro 7075
gen 7076
mp 112 889 7077
intro 7078
dne 7079
intro 7080
intro 7081
gen 7082
gen 7083
mp 216 6967 7084
intro 7085
imp 191 89
= 8 173
imp 7088 89
all 7089
imp 7090 89
imp 7087 7091
all 7092
imp 211 7093
all 7094
imp 102 89
imp 7096 343
all 7097
ind 211
mp 102 889 4060
intro 7100
dne 7101
intro 7102
gen 7103
mp 7098 7099 7104
= 25 233
imp 7106 89
all 7107
imp 7108 89
= 8 512
imp 7110 89
all 7111
imp 7112 89
spec 180 1 889
spec 179 17 7114
imp 3282 89
imp 7116 4607
spec 7117 1 889
imp 3282 4566
spec 180 17 889
spec 7119 1 7120
mp 126 7121 889
subst 2005 198 5 6621 7122
mp 1876 889 7123
intro 7124
mp 3415 7118 7125
mp 3251 7115 7126
subst 7113 198 5 6621 7127
mp 7109 889 7128
intro 7129
gen 7130
mp 201 6968 7131
intro 7132
dne 7133
mp 7091 889 7134
intro 7135
= 8 233
imp 7137 89
all 7138
imp 7139 89
spec 102 6 889
subst 7140 0 1 3640 7141
mp 7091 889 7142
intro 7143
mp 197 7136 7144
intro 7145
dne 7146
intro 7147
gen 7148
intro 7149
gen 7150
mp 7095 7105 7151
mp 212 7086 7152
intro 7153
= 198 0
imp 7155 89
= 6 198
imp 7157 89
all 7158
imp 7159 89
imp 7156 7160
imp 203 7161
all 7162
imp 2380 89
= 0 198
imp 7165 89
all 7166
imp 7167 89
imp 7164 7168
ind 203
mp 2380 889 2431
intro 7171
dne 7172
intro 7173
mp 7169 7170 7174
= 198 198
spec 7158 1 889
refl 198
law 7178
mp 7176 7177 7179
intro 7180
intro 7181
intro 7182
gen 7183
mp 7163 7175 7184
mp 204 7154 7185
intro 7186
mp 191 6950 889
spec 115 1 889
spec 114 5 7189
mp 449 7190 3147
mp 209 7188 7191
mp 3379 3380 7192
intro 7193
intro 7194
gen 7195
gen 7196
mp 195 7187 7197
intro 7198
nz 1
law 7200
+ 5 198
= 7202 3736
+ 1 6
= 7204 2445
= 6 0
imp 7205 7206
+ 1 173
= 7208 13
= 173 5
imp 7209 7210
all 7211
spec 46 198 889
spec 7212 0 7213
spec 7207 5 7214
+ 17 6
= 7216 1
+ 173 5
= 7218 1
subst 7219 5 3736 3742 889
+ 51 13
= 1 7218
+ 51 17
+ 7223 5
= 7224 1
+ 51 18
= 7226 221
refl 7022
law 7228
subst 7227 8 13 6118 7229
+ 7223 1
+ 51 25
= 7231 7232
spec 7024 5 7025
spec 7233 1 7234
subst 7225 7022 7221 7230 7235
= 7218 13
refl 7
law 7238
subst 7237 6 5391 5408 7239
subst 7219 7021 7221 7236 7240
subst 7222 7 7221 7241 7239
+ 5 221
+ 17 5391
= 7244 1
+ 17 221
= 7246 7232
+ 117 8
+ 5 118
= 7248 7249
all 7250
spec 34 5 889
spec 7251 51 7252
spec 7247 1 7253
subst 7245 7022 7221 7230 7254
= 7216 25
refl 7202
law 7257
subst 7256 198 221 5447 7258
subst 7217 7243 7221 7255 7259
subst 7217 7221 7 7242 7260
subst 7217 7 3736 7220 7261
mp 7203 7215 7262
mp 7155 7201 7263
mp 89 889 7264
intro 7265
gen 7266
mp 184 889 7267
intro 7268
dne 7269
intro 7270
gen 7271
mp 187 7199 7272
intro 7273
spec 4596 1 889
+ 233 5
= 7276 198
subst 296 5 25 3618 3146
= 7276 1
+ 51 42
s 25
s 140
= 1 7282
= 7282 1
+ 42 51
+ 651 51
= 7286 1
+ 1 7223
= 7243 7022
spec 34 1 889
spec 33 51 7290
spec 7289 17 7291
+ 1 5333
+ 5 5357
= 7294 8
spec 3303 51 3304
refl 7293
law 7297
subst 7295 5333 7223 7296 7298
= 3381 7249
spec 23 1 889
spec 22 17 7301
spec 7300 51 7302
subst 7287 7293 7288 7299 7303
subst 7287 7288 7280 7292 7304
s 42
= 1 7286
+ 42 0
s 7308
+ 651 0
s 7310
= 7311 198
add0 42
law 7313
refl 7309
law 7315
subst 7312 7308 42 7314 7316
addS 42 0
law 7318
subst 7287 7309 7306 7317 7319
refl 7285
law 7321
subst 7307 7285 7306 7320 7322
= 7282 198
refl 7281
law 7325
subst 7324 25 42 3305 7326
subst 7284 7306 7285 7323 7327
subst 7284 7285 7280 7305 7328
subst 7283 7281 7280 7329 7326
+ 7014 5
= 7331 1
+ 51 140
= 7333 221
refl 7232
law 7335
subst 7334 25 42 3305 7336
= 7015 6990
spec 7024 17 7025
spec 7338 1 7339
subst 7332 7232 7280 7337 7340
= 7276 13
= 233 1
= 1 5357
= 5357 1
= 7034 198
refl 5397
law 7347
subst 7346 3166 17 3168 7348
addS 17 0
law 7350
subst 7345 5397 173 7349 7351
refl 5333
law 7353
subst 7344 5333 173 7352 7354
subst 7343 5333 7223 7296 7355
refl 174
law 7357
subst 7342 173 7223 7356 7358
subst 7279 7231 7280 7341 7359
subst 7279 7280 7281 7330 7360
subst 7277 25 5 7278 7361
mp 175 7275 7362
intro 7363
mp 4598 889 7364
intro 7365
gen 7366
mp 112 889 7367
intro 7368
dne 7369
intro 7370
gen 7371
gen 7372
mp 181 7274 7373
intro 7374
spec 135 1 889
+ 118 5
= 7377 18
= 3870 118
= 3513 117
imp 7379 7380
= 3525 8
= 3524 5
imp 7382 7383
all 7384
spec 40 118 889
spec 7385 17 7386
spec 7381 5 7387
+ 3513 17
= 7389 1
+ 1 651
+ 138 5
= 1 7392
= 7392 1
+ 603 5
= 7395 1
+ 5 3302
spec 7251 1 7252
spec 32 117 7398
+ 17 3513
= 7400 25
refl 7249
law 7402
subst 7401 118 3302 6993 7403
+ 17 133
= 3390 7405
= 164 7248
all 7407
spec 23 5 889
spec 7408 117 7409
spec 7406 1 7410
subst 7396 7249 7397 7404 7411
subst 7396 7397 7391 7399 7412
= 7392 13
refl 164
law 7415
subst 7414 140 651 5958 7416
subst 7394 3381 7391 7413 7417
subst 7393 164 7391 7418 7416
+ 3302 5
+ 3256 17
= 7421 1
+ 1 140
+ 5 138
= 7424 8
refl 7423
law 7426
subst 7425 140 651 5958 7427
+ 3256 1
= 7429 3853
spec 22 117 7301
spec 7430 5 7431
subst 7422 7423 7391 7428 7432
= 7389 42
refl 7377
law 7435
subst 7434 118 3302 6993 7436
subst 7390 7420 7391 7433 7437
subst 7390 7391 164 7419 7438
subst 7390 164 18 889 7439
mp 7378 7388 7440
mp 119 7376 7441
intro 7442
mp 137 889 7443
intro 7444
gen 7445
mp 167 889 7446
intro 7447
dne 7448
intro 7449
gen 7450
gen 7451
gen 7452
mp 172 7375 7453
intro 7454
* 384 117
+ 7456 1
= 7457 151
imp 7458 89
all 7459
imp 7460 89
* 734 132
+ 7462 1
= 7463 7456
imp 7464 89
all 7465
imp 7466 89
+ 1111 420
+ 7456 7468
= 7469 151
spec 7465 7468 889
* 17 132
+ 7472 64
+ 7462 7473
= 7474 1135
= 1 3539
refl 3526
law 7477
subst 7476 3526 132 889 7478
subst 1958 132 3526 7479 4726
* 3539 5
+ 7472 7481
+ 7462 7482
* 3539 1
= 7483 7484
= 1 3513
refl 118
law 7487
subst 7486 118 17 889 7488
subst 271 17 118 7489 5282
= 7483 1
* 117 384
+ 1111 7492
+ 3838 7493
+ 64 7494
* 3526 118
* 3539 3513
= 1 7497
= 7497 1
* 3263 3302
+ 17 734
* 7501 3256
= 7502 1
+ 64 1111
+ 3838 7492
+ 7504 7505
+ 1263 7472
* 132 734
+ 1258 7508
+ 7507 7509
= 7510 1
+ 1111 7505
+ 64 7512
+ 7472 7509
+ 1263 7514
+ 1263 1
= 7515 7516
+ 7472 3848
+ 7472 1
+ 1258 7519
= 7518 7520
+ 7492 8
+ 7492 1
+ 5 7523
= 7522 7524
all 7525
spec 34 1111 889
spec 7526 3838 7527
spec 7521 7492 7528
refl 7513
law 7530
subst 7517 7512 7494 7529 7531
+ 7507 1
+ 1263 7519
= 7533 7534
+ 1265 5
+ 7536 1
+ 1265 8
= 7537 7538
all 7539
spec 23 64 889
spec 7540 1111 7541
spec 7535 7505 7542
subst 7511 7513 7495 7532 7543
* 5 3302
* 384 3302
+ 7545 7546
* 17 3256
* 734 3256
+ 7548 7549
= 7550 1
+ 7504 7546
+ 7507 7549
= 7553 7533
= 7549 1
+ 387 7456
+ 735 7462
= 7557 1
+ 3838 7456
+ 1258 7462
= 7560 3848
spec 3879 117 3880
refl 7559
law 7563
subst 7561 7456 7492 7562 7564
+ 1 7462
= 7557 7566
refl 7556
law 7568
subst 7567 387 3838 3881 7569
subst 7558 7559 7505 7565 7570
* 734 8
+ 735 737
= 7572 7573
spec 6408 1 6409
spec 7574 117 7575
subst 7555 7556 7505 7571 7576
refl 7552
law 7578
subst 7554 7546 7505 7577 7579
+ 1 7549
= 7550 7581
= 7548 1
+ 59 1111
+ 69 7472
+ 1 7472
= 7585 7586
= 70 1109
spec 66 5 889
spec 7588 1 7589
refl 7584
law 7591
subst 7587 59 64 7590 7592
* 117 8
+ 153 277
= 7594 7595
all 7596
spec 74 5 889
spec 7597 1 7598
spec 72 117 7599
subst 7583 7584 7504 7593 7600
refl 7547
law 7602
subst 7582 7545 7504 7601 7603
subst 7551 7552 7506 7580 7604
* 7501 1
+ 70 737
= 7606 7607
* 140 1
+ 277 59
= 7609 7610
all 7611
spec 80 5 889
spec 7612 384 7613
spec 7608 3302 7614
subst 7503 7547 7506 7605 7615
subst 7503 7506 7495 7544 7616
* 3263 118
* 7501 3513
= 7619 7606
refl 7618
law 7621
subst 7620 118 3302 6993 7622
* 1 3513
= 7497 7624
spec 5739 5 5740
refl 7496
law 7627
subst 7625 3526 3263 7626 7628
subst 7499 7618 7500 7623 7629
subst 7499 7500 7495 7617 7630
subst 7498 7496 7495 7631 7628
+ 3838 1111
+ 64 7633
+ 7492 7634
+ 1258 7472
+ 1263 7636
+ 7508 7637
= 7638 1
+ 7492 7633
+ 64 7640
+ 7508 7636
+ 1263 7642
= 7643 7516
= 7642 1
+ 7492 1111
+ 3838 7646
+ 7508 7472
+ 1258 7648
= 7649 3848
+ 7508 1
+ 1 7508
= 7651 7652
spec 15 7492 889
spec 7653 1111 7654
refl 7647
law 7656
subst 7650 7646 7493 7655 7657
+ 7508 3848
+ 1258 7651
= 7659 7660
* 384 1042
+ 7662 8
+ 7662 1
+ 5 7664
= 7663 7665
all 7666
spec 34 7492 889
spec 7667 3838 7668
spec 7661 1111 7669
subst 7645 7647 7494 7658 7670
refl 7641
law 7672
subst 7644 7640 7494 7671 7673
+ 7508 7516
+ 1263 7651
= 7675 7676
spec 7667 64 7668
spec 7677 7633 7678
subst 7639 7641 7495 7674 7679
* 3526 1
+ 1111 7681
+ 7492 7682
+ 7508 7482
= 7684 7651
= 7482 1
+ 64 3838
+ 1111 7687
+ 1263 1258
+ 7472 7689
= 7690 1
+ 1111 3838
+ 64 7692
+ 7472 1258
+ 1263 7694
= 7695 7516
= 7519 7586
spec 15 1111 889
spec 7697 3838 7698
refl 7693
law 7700
subst 7696 7692 7633 7699 7701
+ 7472 7516
= 7703 7534
spec 7526 64 7527
spec 7704 3838 7705
subst 7691 7693 7634 7702 7706
= 7482 7519
= 7481 1
* 3263 1
* 7501 5
= 7711 1
+ 59 387
+ 69 735
= 7714 1
+ 64 387
+ 1263 735
= 7717 7516
refl 7716
law 7719
subst 7718 387 3838 3881 7720
= 7714 6377
refl 7713
law 7723
subst 7722 59 64 7590 7724
subst 7715 7716 7687 7721 7725
spec 7608 1 7614
subst 7712 7713 7687 7726 7727
= 7481 64
refl 7681
law 7730
subst 7729 3526 3263 7626 7731
subst 7709 7710 7687 7728 7732
refl 7682
law 7734
subst 7708 7681 7687 7733 7735
subst 7686 7688 7634 7707 7736
refl 7683
law 7738
subst 7685 7682 7634 7737 7739
+ 1 7482
= 7483 7741
+ 7456 7682
refl 7743
law 7744
subst 7742 7456 7492 7562 7745
subst 7491 7683 7635 7740 7746
subst 7491 7635 7495 7680 7747
subst 7491 7495 7496 7632 7748
subst 7485 118 17 7490 7749
subst 7475 3526 132 7480 7750
mp 7470 7471 7751
intro 7752
mp 7467 889 7753
intro 7754
gen 7755
mp 121 889 7756
intro 7757
dne 7758
mp 7461 889 7759
intro 7760
gen 7761
mp 136 889 7762
intro 7763
dne 7764
intro 7765
intro 7766
gen 7767
gen 7768
gen 7769
gen 7770
mp 163 7455 7771
intro 7772
+ 384 117
+ 7774 1
= 7775 138
imp 7776 89
all 7777
imp 7778 89
+ 734 132
+ 7780 1
= 7781 7774
imp 7782 89
all 7783
imp 7784 89
+ 7774 8
= 7786 138
spec 7783 8 889
+ 7780 18
= 7789 3302
= 7789 3540
= 7789 1
+ 5 3804
+ 1 7793
+ 3526 118
+ 3539 3513
= 1 7796
= 7796 1
+ 3263 3302
+ 7501 3256
= 7800 1
+ 1 3804
+ 5 7802
spec 32 3804 7398
+ 384 3302
+ 5 7805
+ 734 3256
+ 17 7807
= 7808 25
= 7807 1
+ 1 7774
+ 5 7780
= 7812 8
spec 5739 117 5740
refl 7811
law 7815
subst 7813 7774 3804 7814 7816
+ 1042 8
+ 5 5868
= 7818 7819
all 7820
spec 34 384 889
spec 7821 1 7822
spec 5628 117 7823
subst 7810 7811 7802 7817 7824
refl 7806
law 7826
subst 7809 7805 7802 7825 7827
+ 7501 1
+ 17 3534
= 7829 7830
spec 7408 384 7409
spec 7831 3302 7832
subst 7801 7806 7803 7828 7833
subst 7801 7803 7794 7804 7834
+ 3263 118
+ 7501 3513
= 7837 7829
refl 7836
law 7839
subst 7838 118 3302 6993 7840
+ 1 3513
= 7796 7842
refl 7795
law 7844
subst 7843 3526 3263 7626 7845
subst 7798 7836 7799 7841 7846
subst 7798 7799 7794 7835 7847
subst 7797 7795 7794 7848 7845
+ 3804 13
+ 3814 3352
= 7851 1
+ 1 3263
+ 117 7853
+ 5 7501
+ 132 7855
= 7856 1
+ 117 3263
+ 1 7858
+ 132 7501
+ 5 7860
= 7861 8
+ 132 25
= 7863 7405
spec 7003 5 7004
spec 7864 384 7865
refl 7859
law 7867
subst 7862 7858 7793 7866 7868
spec 7003 1 7004
spec 3854 3263 7870
subst 7857 7859 7794 7869 7871
+ 384 13
+ 117 7873
+ 734 3352
+ 132 7875
= 7876 133
= 7875 1
+ 1 3526
+ 5 3539
= 7880 8
refl 7879
law 7882
subst 7881 3526 3263 7626 7883
spec 5628 5 7823
subst 7878 7879 7853 7884 7885
refl 7874
law 7887
subst 7877 7873 7853 7886 7888
+ 3814 1
+ 132 3534
= 7890 7891
= 6163 7000
all 7893
spec 23 117 889
spec 7894 384 7895
spec 7892 13 7896
subst 7852 7874 7854 7889 7897
subst 7852 7854 7794 7872 7898
+ 3804 8
+ 3814 18
= 7901 7890
refl 7900
law 7903
subst 7902 8 13 6118 7904
+ 1 18
= 7789 7906
refl 7786
law 7908
subst 7907 7774 3804 7814 7909
subst 7792 7900 7850 7905 7910
subst 7792 7850 7794 7899 7911
subst 7792 7794 7795 7849 7912
subst 7791 118 17 7490 7913
subst 7790 3526 132 7480 7914
mp 7787 7788 7915
intro 7916
mp 7785 889 7917
intro 7918
gen 7919
mp 121 889 7920
intro 7921
dne 7922
mp 7779 889 7923
intro 7924
gen 7925
mp 136 889 7926
intro 7927
dne 7928
intro 7929
intro 7930
gen 7931
gen 7932
gen 7933
gen 7934
mp 150 7773 7935
intro 7936
= 3852 17
spec 4154 8 889
+ 384 18
= 7940 1
= 7940 13
= 1 3524
refl 3513
law 7944
subst 7943 3513 117 889 7945
refl 117
law 7947
subst 970 117 3513 7946 7948
+ 1 3256
+ 3524 5
= 1 7951
= 7951 1
+ 3402 5
= 7954 1
+ 5 1103
spec 32 132 7398
+ 17 3526
= 7958 25
spec 1250 1 1251
refl 3853
law 7961
subst 7959 133 1103 7960 7962
+ 17 1248
= 3403 7964
spec 7408 132 7409
spec 7965 1 7966
subst 7955 3853 7956 7963 7967
subst 7955 7956 7950 7957 7968
= 7951 13
spec 1250 5 1251
refl 3870
law 7972
subst 7970 3513 3256 7971 7973
subst 7953 7429 7950 7969 7974
subst 7952 3870 7950 7975 7973
+ 132 13
+ 384 3352
= 7978 1
+ 5 3524
= 7980 8
refl 7842
law 7982
subst 7981 3513 3256 7971 7983
spec 5629 1 5630
spec 7002 5 7985
subst 7979 7842 7950 7984 7986
= 7940 1248
refl 3852
law 7989
subst 7988 8 13 6118 7990
subst 7941 7977 7950 7987 7991
subst 7941 7950 3870 7976 7992
subst 7942 3513 117 7949 7993
subst 7941 118 17 7490 7994
mp 7938 7939 7995
intro 7996
mp 4156 889 7997
intro 7998
gen 7999
mp 121 889 8000
intro 8001
dne 8002
mp 3445 889 8003
intro 8004
gen 8005
mp 121 889 8006
intro 8007
dne 8008
intro 8009
intro 8010
gen 8011
gen 8012
gen 8013
mp 131 7937 8014
intro 8015
= 3736 1
spec 111 0 889
= 3166 1
subst 8019 5 1 889 3739
mp 8017 8018 8020
intro 8021
intro 8022
gen 8023
gen 8024
mp 116 8016 8025
intro 8026
= 5369 198
spec 105 51 889
= 1 6
subst 8030 198 221 5447 7179
subst 5435 221 198 8031 5431
mp 8028 8029 8032
intro 8033
gen 8034
mp 108 8027 8035
intro 8036
spec 100 1 889
mp 3 8038 4398
intro 8039
gen 8040
mp 103 8037 8041
intro 8042
= 2445 1
spec 95 0 889
mp 8044 8045 5439
intro 8046
gen 8047
mp 98 8043 8048
intro 8049
* 1 0
= 8051 0
spec 90 0 889
mul0 1
law 8054
mp 8052 8053 8055
intro 8056
gen 8057
mp 93 8050 8058
intro 8059
* 69 198
* 5 198
* 17 8062
= 8061 8063
imp 84 8064
all 8065
* 59 0
* 5 8051
= 8067 8068
ind 84
* 69 0
= 8071 1
= 2439 70
= 1 2435
refl 8051
law 8075
subst 8074 8051 0 8055 8076
refl 2435
law 8078
subst 8073 0 8051 8077 8079
= 1 2439
subst 8081 2435 0 2448 8079
subst 1768 2435 8068 8080 8082
mul0 59
law 8084
subst 8072 0 8068 8083 8085
mp 8069 8070 8086
* 481 6
= 8088 1
+ 82 69
* 481 5
+ 8091 481
= 8092 1
+ 83 69
* 117 69
+ 8095 481
= 8096 1
+ 59 5
* 17 8098
+ 69 17
* 117 8100
= 8101 277
* 17 6
= 1 8103
mulS 5 1
law 8105
refl 8062
law 8107
subst 8104 8062 8098 8106 8108
refl 8099
law 8110
subst 8102 8098 8062 8109 8111
= 1 8101
* 117 256
+ 8095 277
= 8114 8115
* 132 8
+ 418 420
= 8117 8118
all 8119
spec 74 17 889
spec 8120 59 8121
spec 8116 5 8122
subst 8113 8099 8094 8123 8111
subst 8097 8099 8063 8112 8124
+ 1 481
= 8092 8126
refl 8090
law 8128
subst 8127 82 83 889 8129
subst 8093 8094 8063 8125 8130
mulS 69 1
law 8132
subst 8089 8090 8063 8131 8133
intro 8134
gen 8135
mp 8066 8087 8136
gen 8137
gen 8138
mp 87 8060 8139
intro 8140
* 624 5
= 8142 1
* 1 18
* 5 624
= 8145 1
+ 1109 64
+ 1111 1263
= 8148 1
+ 70 64
+ 153 1263
= 8151 4023
spec 66 1 889
spec 65 5 8153
refl 8150
law 8155
subst 8152 64 59 8154 8156
+ 1 1263
= 8148 8158
spec 65 17 8153
refl 8147
law 8161
subst 8159 1109 70 8160 8162
subst 8149 8150 77 8157 8163
* 5 118
+ 1111 59
= 8165 8166
spec 74 1 889
spec 73 17 8168
spec 8167 5 8169
subst 8146 8147 77 8164 8170
* 624 1
* 1 624
= 8172 8173
spec 66 18 889
spec 8174 1 8175
subst 8143 8144 77 8171 8176
gen 8177
gen 8178
gen 8179
mp 81 8141 8180
intro 8181
* 17 7202
* 17 198
+ 69 8184
= 8183 8185
imp 72 8186
all 8187
* 5 2445
+ 59 2435
= 8189 8190
ind 72
* 17 3736
= 8193 1
= 69 1
+ 59 0
+ 69 0
= 8197 256
refl 8196
law 8199
subst 8198 0 2435 8082 8200
= 1 8197
add0 59
law 8203
subst 8202 8196 59 8204 8200
subst 8195 8196 8190 8201 8205
= 8193 70
refl 8189
law 8208
subst 8207 2445 1 5439 8209
subst 8194 59 8190 8206 8210
mp 8191 8192 8211
* 117 7216
= 8213 1
* 17 9
s 18
* 117 8216
= 8217 1
+ 68 17
* 117 18
+ 8220 117
= 8221 1
+ 71 17
+ 481 153
+ 8224 117
= 8225 1
+ 70 17
+ 69 8227
+ 153 117
+ 481 8229
= 8230 482
* 117 6
= 1 8232
mulS 17 1
law 8234
refl 8184
law 8236
subst 8233 8184 8227 8235 8237
refl 8228
law 8239
subst 8231 8227 8184 8238 8240
+ 8224 1
+ 481 4023
= 8242 8243
+ 4444 1
+ 539 8
= 8245 8246
all 8247
spec 23 69 889
spec 8248 70 8249
spec 8244 17 8250
subst 8226 8228 8185 8241 8251
= 8221 3302
refl 8219
law 8254
subst 8253 68 71 889 8255
subst 8222 8223 8185 8252 8256
mulS 17 8
law 8258
subst 8218 8219 8185 8257 8259
= 8213 277
addS 5 1
law 8262
refl 8183
law 8264
subst 8261 7202 9 8263 8265
subst 8214 8215 8185 8260 8266
intro 8267
gen 8268
mp 8188 8212 8269
gen 8270
gen 8271
mp 75 8182 8272
intro 8273
* 198 5
= 8062 8275
imp 65 8276
all 8277
= 8051 48
ind 65
= 2435 1
= 1 681
refl 48
law 8283
subst 8282 48 0 3170 8284
subst 8281 0 48 8285 8055
mp 8279 8280 8286
= 8103 1
= 8100 1
+ 64 5
* 6 17
= 1 8291
spec 62 1 889
spec 61 5 8293
refl 8275
law 8295
subst 8292 8275 8290 8294 8296
= 8100 42
refl 8098
law 8299
subst 8298 59 64 889 8300
subst 8289 8290 8275 8297 8301
subst 8288 8098 8275 8302 8106
intro 8303
gen 8304
mp 8278 8287 8305
gen 8306
mp 67 8274 8307
intro 8308
* 6 198
+ 8062 198
= 8310 8311
imp 61 8312
all 8313
+ 8051 0
= 6759 8315
ind 61
= 6763 1
= 1 2436
add0 8051
law 8320
refl 8315
law 8322
subst 8319 8315 8051 8321 8323
subst 1768 8051 8315 8324 8077
subst 8318 0 8315 8325 6767
mp 8316 8317 8326
* 173 6
= 8328 1
+ 4615 173
= 8330 1
+ 60 6
+ 69 5
+ 8333 173
= 8334 1
+ 60 5
s 8336
+ 8333 17
s 8338
= 8339 1
+ 8098 1
s 8341
+ 8100 5
s 8343
= 8344 1
+ 8098 198
+ 8100 6
= 8347 7204
refl 8346
law 8349
subst 8348 8098 8062 8109 8350
= 1 8347
addS 8098 1
law 8353
subst 8352 8346 8342 8354 8350
subst 8345 8346 8311 8351 8355
= 8339 198
+ 8333 1
+ 256 5
= 8358 8359
+ 4396 1
+ 482 5
= 8361 8362
all 8363
spec 29 59 889
spec 8364 1 8365
spec 8360 5 8366
refl 8337
law 8368
subst 8357 8336 8341 8367 8369
subst 8340 8342 8311 8356 8370
addS 60 5
law 8372
subst 8335 8337 8311 8371 8373
= 8330 7208
subst 8375 58 60 889 6894
subst 8331 8332 8311 8374 8376
mulS 6 1
law 8378
subst 8329 6892 8311 8377 8379
intro 8380
gen 8381
mp 8314 8327 8382
gen 8383
mp 63 8309 8384
intro 8385
* 51 198
= 8387 198
imp 56 8388
all 8389
* 51 0
= 8391 0
ind 56
mul0 51
law 8394
mp 8392 8393 8395
* 51 6
= 8397 1
+ 55 51
+ 6470 51
= 8400 1
+ 55 0
s 8402
+ 6470 0
s 8404
= 8405 1
s 55
s 6470
= 8408 198
refl 8407
law 8410
subst 8409 55 1 889 8411
= 8405 198
add0 55
law 8414
refl 8403
law 8416
subst 8413 8402 55 8415 8417
subst 8406 8407 198 8412 8418
addS 55 0
law 8420
subst 8401 8403 198 8419 8421
mulS 51 1
law 8423
subst 8398 8399 198 8422 8424
intro 8425
gen 8426
mp 8390 8396 8427
mp 57 8386 8428
intro 8429
= 4122 1
+ 8051 1
+ 2435 5
= 8433 1
= 8433 13
refl 8432
law 8436
subst 8435 8051 0 8055 8437
subst 8434 2 1 4398 8438
mulS 1 0
law 8440
subst 8431 8432 1 8439 8441
gen 8442
mp 54 8430 8443
intro 8444
* 0 198
= 8446 0
imp 49 8447
all 8448
* 0 0
= 8450 0
ind 49
mul0 0
law 8453
mp 8451 8452 8454
* 0 6
= 8456 1
+ 48 0
+ 681 0
= 8459 1
add0 48
law 8461
subst 8460 48 0 889 8462
mulS 0 1
law 8464
subst 8457 8458 0 8463 8465
intro 8466
gen 8467
mp 8449 8455 8468
mp 50 8445 8469
intro 8470
= 118 25
imp 8472 2476
= 133 8
imp 8474 2555
all 8475
spec 40 17 889
spec 8476 5 8477
spec 8473 1 8478
= 651 1
spec 14 5 5430
subst 8480 13 8 8481 889
subst 3625 42 8 8482 3305
mp 36 8479 8483
intro 8484
gen 8485
gen 8486
gen 8487
mp 47 8471 8488
intro 8489
+ 17 198
= 8491 7202
imp 8492 37
imp 38 8493
all 8494
= 3736 2445
imp 8496 109
ind 38
subst 8019 2445 1 5439 889
subst 555 3736 1 8499 3742
intro 8500
mp 8497 8498 8501
= 7281 9
inj 25 8
law 8504
+ 117 6
= 8506 1
subst 8507 7202 9 8263 889
= 1 8506
addS 17 1
law 8510
refl 8491
law 8512
subst 8509 8491 7281 8511 8513
subst 7284 8491 9 8508 8514
mp 8503 8505 8515
mp 36 889 8516
intro 8517
intro 8518
gen 8519
mp 8495 8502 8520
gen 8521
gen 8522
mp 41 8490 8523
intro 8524
+ 117 18
= 8526 1
+ 624 5
= 8528 1
+ 3352 1
+ 17 118
= 641 8531
spec 7408 17 7409
spec 8532 1 8533
= 8528 13
refl 19
law 8536
subst 8535 18 3352 3362 8537
subst 8529 8530 31 8534 8538
= 1 8528
+ 624 1
+ 117 25
= 8541 8542
spec 3872 5 3873
spec 8543 1 8544
subst 8540 19 20 8545 8537
subst 8527 19 31 8539 8546
gen 8547
gen 8548
gen 8549
mp 35 8525 8550
intro 8551
+ 17 13
+ 140 17
= 1 8554
spec 3872 1 3873
spec 7407 5 8556
refl 26
law 8558
subst 8555 26 8553 8557 8559
= 8526 118
refl 20
law 8562
subst 8561 8 13 6118 8563
subst 8527 8553 26 8560 8564
subst 8529 20 26 8565 8545
gen 8566
gen 8567
gen 8568
mp 30 8552 8569
intro 8570
+ 18 198
+ 17 7202
= 8572 8573
imp 21 8574
all 8575
+ 8 0
+ 5 2445
= 8577 8578
ind 21
+ 18 0
= 8581 1
= 18 25
= 1 3736
refl 2445
law 8585
subst 8584 2445 1 5439 8586
subst 8583 1 2445 8587 3744
add0 8
law 8589
subst 8582 8 8578 8588 8590
mp 8579 8580 8591
+ 624 6
= 8593 1
s 19
s 8528
= 8596 1
s 20
s 8526
= 8599 1
+ 17 9
+ 117 8216
= 8602 118
= 1 7216
subst 8604 7202 9 8263 7258
refl 8601
law 8606
subst 8603 9 7202 8605 8607
= 1 8602
addS 17 8
law 8610
subst 8609 8601 8598 8611 8607
subst 8600 8601 8573 8608 8612
= 8596 198
refl 8595
law 8615
subst 8614 19 20 889 8616
subst 8597 8598 8573 8613 8617
addS 18 1
law 8619
subst 8594 8595 8573 8618 8620
intro 8621
gen 8622
mp 8576 8592 8623
gen 8624
gen 8625
mp 24 8571 8626
intro 8627
+ 198 5
= 7202 8629
imp 14 8630
all 8631
= 2445 2
ind 14
= 1 6153
refl 2
law 8636
subst 8635 2 1 4398 8637
subst 8017 1 2 8638 5439
mp 8633 8634 8639
= 8216 1
s 13
+ 6 17
= 1 8643
spec 11 1 889
spec 10 5 8645
refl 8629
law 8647
subst 8644 8629 8642 8646 8648
= 8216 198
refl 9
law 8651
subst 8650 8 13 889 8652
subst 8641 8642 8629 8649 8653
subst 7217 9 8629 8654 8263
intro 8655
gen 8656
mp 8632 8640 8657
gen 8658
mp 16 8628 8659
intro 8660
+ 6 198
s 7202
= 8662 8663
imp 10 8664
all 8665
+ 198 0
= 8667 5436
ind 10
+ 6 0
= 8670 1
subst 7157 1 2445 8587 7179
add0 198
law 8673
subst 8671 198 5436 8672 8674
mp 8668 8669 8675
+ 173 6
= 8677 1
s 7
s 7218
= 8680 1
s 9
s 8216
= 8683 198
refl 8682
law 8685
subst 8684 9 7202 8605 8686
= 8680 198
refl 8679
law 8689
subst 8688 7 9 889 8690
subst 8681 8682 8663 8687 8691
addS 6 1
law 8693
subst 8678 8679 8663 8692 8694
intro 8695
gen 8696
mp 8666 8676 8697
gen 8698
mp 12 8661 8699
intro 8700
+ 0 198
= 8702 198
imp 3 8703
all 8704
= 2442 0
ind 3
mp 8706 8707 2444
+ 0 6
= 8709 1
s 2
s 6153
= 8712 198
refl 8711
law 8714
subst 8713 2 1 889 8715
addS 0 1
law 8717
subst 8710 8711 198 8716 8718
intro 8719
gen 8720
mp 8705 8708 8721
mp 4 8701 8722"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → ((((∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False))) → ((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False)) → ((((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (n3 + n3)) → False)) → False)))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (n1 = (n2 + n2))) → (((∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → (∃ n3 : Nat, (n2 = (n3 + n3))))) → (∃ n2 : Nat, (n0 = (n2 + n2)))) ∧ ((∃ n2 : Nat, (n0 = (n2 + n2))) → (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → (∃ n3 : Nat, (n2 = (n3 + n3)))))))))) :=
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
