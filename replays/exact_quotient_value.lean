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
  peanis_table% "z
s 0
v n0
+ 1 2
v n4
v n3
* 4 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 5 12
v n1
* 13 14
= 15 4
= 13 0
= 2 0
imp 17 18
s 14
+ 20 2
v n5
* 22 4
= 21 23
imp 24 8
all 25
imp 26 8
* 6 14
+ 28 2
= 29 22
imp 30 8
imp 27 31
imp 32 8
imp 33 8
all 34
imp 35 8
imp 11 36
imp 37 8
imp 19 38
imp 39 8
= 14 2
imp 40 41
imp 16 42
imp 11 43
all 44
all 45
all 46
all 47
all 48"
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
* 62 1
* 17 52
= 75 76
all 77
all 78
all 79
= 8 5
bot
imp 81 82
all 83
imp 84 82
all 85
= 2 5
imp 87 82
all 88
imp 89 82
all 90
= 5 1
= 25 5
imp 93 82
all 94
imp 95 82
imp 92 96
all 97
all 98
v n3
+ 100 1
= 101 17
imp 102 82
all 103
imp 104 82
= 101 5
imp 106 82
all 107
imp 108 82
imp 96 109
imp 105 110
all 111
all 112
all 113
v n4
+ 115 1
= 116 100
imp 117 82
all 118
imp 119 82
+ 115 17
+ 121 1
+ 100 5
= 122 123
imp 124 82
all 125
imp 126 82
imp 96 127
imp 120 128
all 129
all 130
all 131
all 132
* 115 17
+ 134 1
* 100 5
= 135 136
imp 137 82
all 138
imp 139 82
imp 96 140
imp 120 141
all 142
all 143
all 144
all 145
s 17
+ 147 1
= 148 6
imp 149 82
all 150
imp 151 82
imp 96 152
all 153
all 154
= 7 5
imp 156 82
all 157
imp 158 82
imp 159 82
all 160
= 148 5
imp 162 82
all 163
imp 164 82
imp 92 82
imp 165 166
all 167
all 168
= 1 0
imp 170 82
s 1
= 5 172
imp 173 82
all 174
imp 175 82
imp 171 176
all 177
imp 96 82
= 8 17
imp 180 82
all 181
imp 182 82
imp 179 183
all 184
all 185
imp 166 165
imp 96 187
all 188
all 189
imp 183 92
imp 96 191
all 192
all 193
s 0
+ 195 1
= 196 5
imp 197 82
all 198
imp 199 82
imp 200 176
all 201
= 7 17
imp 203 82
all 204
imp 205 82
imp 179 206
all 207
all 208
s 115
+ 210 1
v n5
s 212
= 211 213
imp 214 82
all 215
imp 216 82
* 210 5
+ 218 100
= 219 212
* 210 1
+ 221 17
= 222 212
imp 223 183
imp 220 224
imp 217 225
all 226
all 227
all 228
all 229
all 230
all 231
s 100
+ 233 1
= 234 212
imp 235 82
all 236
imp 237 82
* 115 100
+ 239 17
= 240 212
imp 241 82
imp 238 242
imp 243 82
= 7 212
imp 245 82
all 246
imp 247 82
* 115 5
+ 249 1
= 250 212
imp 251 82
imp 248 252
imp 253 82
= 100 5
= 17 1
imp 256 82
imp 255 257
imp 258 82
imp 254 259
imp 244 260
all 261
all 262
all 263
all 264
all 265
all 266
= 17 0
= 5 0
imp 268 269
= 196 100
imp 271 82
all 272
imp 273 82
= 7 115
imp 275 82
all 276
imp 277 82
* 100 17
+ 279 1
= 280 115
imp 281 82
imp 278 282
imp 283 82
imp 284 82
all 285
imp 286 82
imp 274 287
imp 288 82
imp 270 289
imp 290 82
imp 268 170
+ 136 1
= 293 115
imp 294 82
imp 278 295
imp 296 82
imp 297 82
all 298
imp 299 82
imp 274 300
imp 301 82
imp 292 302
imp 303 82
imp 304 92
imp 291 305
all 306
all 307
all 308
all 309
= 7 100
imp 311 82
all 312
imp 313 82
+ 62 1
= 315 100
imp 316 82
imp 314 317
imp 318 82
imp 319 291
all 320
all 321
all 322
all 323
= 279 0
imp 325 170
= 196 239
imp 327 82
all 328
imp 329 82
* 212 115
= 7 331
imp 332 82
all 333
imp 334 82
* 239 5
+ 336 1
= 337 212
imp 338 82
imp 335 339
imp 340 82
imp 341 82
all 342
imp 343 82
imp 330 344
imp 345 82
imp 326 346
imp 347 82
imp 325 269
* 239 17
+ 350 1
= 351 212
imp 352 82
imp 335 353
imp 354 82
imp 355 82
all 356
imp 357 82
imp 330 358
imp 359 82
imp 349 360
imp 361 82
= 239 0
imp 363 268
= 196 331
imp 365 82
all 366
imp 367 82
v n6
* 369 212
= 7 370
imp 371 82
all 372
imp 373 82
* 331 100
+ 375 1
= 376 369
imp 377 82
imp 374 378
imp 379 82
imp 380 82
all 381
imp 382 82
imp 368 383
imp 384 82
imp 364 385
imp 386 82
imp 363 170
* 331 5
+ 389 1
= 390 369
imp 391 82
imp 374 392
imp 393 82
imp 394 82
all 395
imp 396 82
imp 368 397
imp 398 82
imp 388 399
imp 400 82
imp 401 256
imp 387 402
= 331 0
imp 404 269
= 196 370
imp 406 82
all 407
imp 408 82
v n7
* 410 369
= 7 411
imp 412 82
all 413
imp 414 82
* 370 17
+ 416 1
= 417 410
imp 418 82
imp 415 419
imp 420 82
imp 421 82
all 422
imp 423 82
imp 409 424
imp 425 82
imp 405 426
imp 427 82
imp 404 170
* 370 5
+ 430 1
= 431 410
imp 432 82
imp 415 433
imp 434 82
imp 435 82
all 436
imp 437 82
imp 409 438
imp 439 82
imp 429 440
imp 441 82
imp 442 92
imp 428 443
all 444
v n8
= 280 446
imp 447 82
imp 278 448
imp 449 82
imp 450 82
all 451
imp 452 82
imp 274 453
imp 454 82
imp 270 455
imp 456 82
= 293 446
imp 458 82
imp 278 459
imp 460 82
imp 461 82
all 462
imp 463 82
imp 274 464
imp 465 82
imp 292 466
imp 467 82
imp 468 92
imp 457 469
all 470
all 471
hyp
spec 309 115 473
spec 472 279 474
spec 445 5 475
spec 403 1 476
* 279 5
+ 478 0
= 479 115
imp 480 82
imp 330 481
imp 482 82
imp 355 387
imp 394 428
all 485
= 315 410
imp 487 82
imp 314 488
imp 489 82
imp 490 457
all 491
all 492
spec 323 115 473
spec 493 279 494
spec 486 5 495
spec 484 0 496
mp 330 473 473
+ 350 0
= 499 1
* 17 100
* 5 501
= 1 350
= 350 1
* 501 5
* 100 115
* 506 17
= 507 1
* 5 100
* 17 509
* 17 115
* 100 511
= 512 1
* 5 17
* 514 100
* 501 1
* 100 1
* 17 517
= 516 518
* 136 1
* 100 52
= 520 521
all 522
spec 79 5 473
spec 523 17 524
spec 519 100 525
* 62 100
* 279 115
* 1 115
= 528 529
* 1 100
= 517 531
spec 59 17 473
spec 532 5 533
refl 527
law 535
subst 530 62 514 534 536
= 1 528
* 279 1
* 100 63
= 539 540
* 249 1
* 115 52
= 542 543
all 544
spec 79 17 473
spec 545 5 546
spec 541 100 547
subst 538 527 510 548 536
subst 513 527 515 537 549
subst 513 515 502 526 550
* 17 136
* 100 134
= 553 517
* 115 1
= 555 529
spec 59 100 473
spec 556 5 557
refl 552
law 559
subst 554 136 509 558 560
* 506 1
* 100 555
= 562 563
spec 545 100 546
spec 564 5 565
subst 508 552 510 561 566
subst 508 510 502 551 567
* 1 17
= 350 569
spec 556 17 557
refl 478
law 572
subst 570 279 501 571 573
subst 504 505 502 568 574
subst 503 478 502 575 573
+ 502 0
add0 502
law 578
+ 1 0
= 499 580
refl 479
law 582
subst 581 478 502 575 583
subst 500 577 502 579 584
subst 500 502 478 576 585
subst 500 478 115 473 586
mp 480 498 587
intro 588
mp 483 497 589
mp 362 477 590
mp 348 591 473
intro 592
intro 593
intro 594
gen 595
gen 596
gen 597
gen 598
gen 599
intro 600
= 0 17
= 0 1
imp 603 82
imp 200 604
spec 168 0 473
spec 605 17 606
= 196 6
imp 608 82
all 609
imp 610 82
= 196 147
imp 612 82
all 613
imp 614 82
imp 165 200
imp 615 616
= 196 17
imp 618 82
all 619
imp 620 82
imp 96 200
imp 621 622
all 623
spec 113 195 473
spec 624 172 625
spec 617 17 626
imp 90 611
spec 154 0 473
spec 628 1 629
spec 90 1 473
mp 90 630 631
mp 611 627 632
mp 314 473 473
intro 634
intro 635
mp 318 473 636
intro 637
dne 638
mp 314 633 639
mp 274 607 640
= 1 100
refl 17
law 643
subst 642 17 0 473 644
mp 602 641 645
intro 646
dne 647
intro 648
mp 270 473 649
spec 285 1 473
mp 319 651 473
intro 652
intro 653
mp 288 650 654
intro 655
intro 656
gen 657
gen 658
gen 659
gen 660
mp 324 601 661
intro 662
imp 268 82
mp 288 473 473
intro 665
intro 666
mp 290 473 667
intro 668
dne 669
imp 602 82
= 2 100
imp 672 82
all 673
imp 674 82
imp 604 200
imp 90 676
spec 189 0 473
spec 677 17 678
spec 90 17 473
mp 675 679 680
refl 0
law 682
subst 170 0 17 473 683
mp 268 473 684
intro 685
mp 671 681 686
mp 274 670 687
= 135 212
imp 689 82
imp 248 690
imp 691 82
imp 692 82
all 693
= 196 115
imp 695 82
all 696
imp 697 82
= 100 0
imp 699 269
imp 694 82
imp 698 701
imp 702 82
imp 700 703
mp 702 473 473
intro 705
intro 706
mp 704 473 707
intro 708
dne 709
= 0 100
imp 711 82
= 2 115
imp 713 82
all 714
imp 715 82
spec 677 100 678
spec 90 100 473
mp 716 717 718
subst 170 0 100 473 683
mp 699 473 720
intro 721
mp 712 719 722
mp 698 710 723
= 100 17
imp 725 166
= 148 212
imp 727 82
all 728
imp 729 82
+ 239 5
= 731 212
imp 732 82
imp 730 733
imp 734 82
= 234 369
imp 736 82
all 737
imp 738 82
+ 331 17
= 740 369
imp 741 82
imp 739 742
imp 743 82
= 7 369
imp 745 82
all 746
imp 747 82
* 212 100
+ 749 1
= 750 369
imp 751 82
imp 748 752
imp 753 82
= 115 100
imp 755 257
imp 756 82
imp 754 757
imp 744 758
= 211 410
imp 760 82
all 761
imp 762 82
+ 370 100
= 764 410
imp 765 82
imp 763 766
imp 767 82
= 7 410
imp 769 82
all 770
imp 771 82
* 369 5
+ 773 1
= 774 410
imp 775 82
imp 772 776
imp 777 82
= 212 5
= 100 1
imp 780 82
imp 779 781
imp 782 82
imp 778 783
imp 768 784
all 785
= 234 446
imp 787 82
all 788
imp 789 82
+ 411 17
= 791 446
imp 792 82
imp 790 793
imp 794 82
= 7 446
imp 796 82
all 797
imp 798 82
* 410 5
+ 800 1
= 801 446
imp 802 82
imp 799 803
imp 804 82
= 369 5
imp 806 257
imp 807 82
imp 805 808
imp 795 809
all 810
all 811
v n9
= 234 813
imp 814 82
all 815
imp 816 82
* 446 100
+ 818 17
= 819 813
imp 820 82
imp 817 821
imp 822 82
= 7 813
imp 824 82
all 825
imp 826 82
* 446 5
+ 828 1
= 829 813
imp 830 82
imp 827 831
imp 832 82
imp 833 259
imp 823 834
all 835
all 836
all 837
v n10
= 240 839
imp 840 82
imp 238 841
imp 842 82
= 250 839
imp 844 82
imp 248 845
imp 846 82
imp 847 259
imp 843 848
all 849
all 850
all 851
all 852
spec 266 212 473
spec 853 115 854
spec 838 100 855
spec 812 5 856
spec 786 17 857
spec 759 1 858
mp 735 859 473
mp 692 860 473
mp 725 473 473
intro 862
intro 863
mp 726 861 864
intro 865
dne 866
intro 867
mp 689 473 473
intro 869
intro 870
mp 691 473 871
intro 872
dne 873
mp 689 868 874
intro 875
mp 248 473 473
intro 877
intro 878
mp 691 473 879
intro 880
dne 881
mp 248 876 882
intro 883
mp 692 884 473
mp 725 473 885
intro 886
gen 887
mp 694 724 888
intro 889
dne 890
intro 891
mp 281 473 473
intro 893
intro 894
mp 283 473 895
intro 896
dne 897
mp 281 892 898
intro 899
mp 278 473 473
intro 901
intro 902
mp 283 473 903
intro 904
dne 905
mp 278 900 906
intro 907
mp 284 908 473
mp 37 473 909
intro 910
gen 911
mp 286 688 912
intro 913
dne 914
mp 92 473 915
intro 916
= 1 5
mp 292 473 473
intro 919
intro 920
mp 303 473 921
intro 922
dne 923
mp 268 924 473
refl 1
law 926
subst 918 1 0 925 927
mp 270 473 473
intro 929
intro 930
mp 290 473 931
intro 932
dne 933
mp 268 934 473
subst 256 0 1 928 935
mp 92 473 936
intro 937
mp 664 917 938
intro 939
dne 940
intro 941
intro 942
gen 943
gen 944
gen 945
gen 946
mp 310 663 947
intro 948
= 212 172
imp 950 82
all 951
= 196 212
imp 953 82
all 954
imp 955 82
spec 201 115 473
= 196 233
imp 958 82
all 959
imp 960 82
= 196 210
imp 962 82
all 963
imp 964 82
= 211 5
imp 966 82
all 967
imp 968 82
imp 969 200
imp 965 970
spec 624 147 625
spec 971 115 972
spec 628 17 629
mp 675 974 680
mp 961 973 975
mp 238 473 473
intro 977
intro 978
mp 243 473 979
intro 980
dne 981
mp 238 976 982
mp 956 957 983
= 115 17
imp 255 82
imp 985 986
imp 987 82
= 211 6
imp 989 82
all 990
imp 991 82
* 172 115
+ 993 100
= 994 369
imp 995 82
imp 992 996
imp 997 82
* 172 17
+ 999 5
= 1000 369
imp 1001 82
imp 152 1002
imp 1003 82
= 101 212
imp 1005 82
all 1006
imp 1007 82
+ 212 1
= 1009 100
imp 1010 82
all 1011
imp 1012 82
+ 369 1
= 1014 5
imp 1015 82
all 1016
imp 1017 82
= 8 369
imp 1019 82
all 1020
imp 1021 82
= 212 1
imp 1022 1023
imp 1018 1024
spec 193 115 473
spec 1025 17 1026
= 234 147
imp 1028 82
all 1029
imp 1030 82
* 6 100
+ 1032 17
= 1033 410
+ 51 115
= 1035 410
= 8 115
imp 1037 82
all 1038
imp 1039 82
imp 1036 1040
imp 1034 1041
imp 1031 1042
= 211 233
imp 1044 82
all 1045
imp 1046 82
* 147 5
+ 1048 100
= 1049 446
* 147 1
+ 1051 212
= 1052 446
imp 1053 183
imp 1050 1054
imp 1047 1055
all 1056
+ 213 1
= 1058 210
imp 1059 82
all 1060
imp 1061 82
* 233 5
+ 1063 115
= 1064 813
* 233 1
+ 1066 17
= 1067 813
imp 1068 183
imp 1065 1069
imp 1062 1070
all 1071
all 1072
= 219 839
= 222 839
imp 1075 183
imp 1074 1076
imp 217 1077
all 1078
all 1079
all 1080
v n11
= 219 1082
= 222 1082
imp 1084 183
imp 1083 1085
imp 217 1086
all 1087
all 1088
all 1089
all 1090
spec 231 369 473
spec 1091 1 1092
spec 1081 5 1093
spec 1073 100 1094
spec 1057 17 1095
spec 1043 115 1096
mp 152 1097 473
mp 1001 1098 473
mp 995 1099 473
mp 1013 1027 1100
= 1058 147
imp 1102 82
all 1103
imp 1104 82
* 6 212
+ 1106 115
= 1107 410
+ 51 17
= 1109 410
imp 1110 1022
imp 1108 1111
imp 1105 1112
s 369
+ 1114 1
= 1115 233
imp 1116 82
all 1117
imp 1118 82
+ 1048 212
= 1120 446
+ 1051 100
= 1122 446
imp 1123 183
imp 1121 1124
imp 1119 1125
all 1126
s 410
+ 1128 1
= 1129 210
imp 1130 82
all 1131
imp 1132 82
+ 1063 369
= 1134 813
imp 1135 1069
imp 1133 1136
all 1137
all 1138
spec 1081 100 1093
spec 1139 5 1140
spec 1127 115 1141
spec 1113 17 1142
mp 992 1143 473
mp 995 1144 473
mp 1001 1145 473
mp 1008 1101 1146
mp 985 473 1147
+ 993 5
= 994 1149
+ 1 115
= 1151 42
imp 1152 985
+ 1 212
= 1154 13
imp 1155 779
all 1156
spec 46 100 473
spec 1157 5 1158
spec 1153 993 1159
= 1107 1
= 410 1
= 1033 1109
= 1 212
refl 115
law 1165
subst 1164 115 17 1147 1166
refl 1000
law 1168
subst 1163 17 115 1167 1169
= 1 1033
subst 1171 1000 369 473 1169
subst 1162 1000 1149 1170 1172
subst 1161 369 1149 1173 473
mp 1150 1160 1174
mp 255 1148 1175
intro 1176
intro 1177
mp 1001 473 473
intro 1179
intro 1180
mp 1003 473 1181
intro 1182
dne 1183
mp 1001 1178 1184
intro 1185
mp 152 473 473
intro 1187
intro 1188
mp 1003 473 1189
intro 1190
dne 1191
mp 152 1186 1192
intro 1193
= 234 5
imp 1195 82
all 1196
imp 1197 82
+ 531 17
= 1199 410
imp 1200 82
imp 1198 1201
imp 1202 82
subst 1203 212 172 473 473
mp 1004 1194 1204
intro 1205
mp 995 473 473
intro 1207
intro 1208
mp 997 473 1209
intro 1210
dne 1211
mp 995 1206 1212
intro 1213
mp 992 473 473
intro 1215
intro 1216
mp 997 473 1217
intro 1218
dne 1219
mp 992 1214 1220
intro 1221
= 1058 5
imp 1223 82
all 1224
imp 1225 82
* 1 212
+ 1227 115
= 1228 410
imp 1229 82
imp 1226 1230
imp 1231 82
subst 1232 212 172 473 473
mp 998 1222 1233
mp 988 473 1234
intro 1235
gen 1236
mp 952 984 1237
intro 1238
dne 1239
intro 1240
intro 1241
gen 1242
gen 1243
gen 1244
gen 1245
gen 1246
gen 1247
mp 267 949 1248
intro 1249
* 213 17
+ 1251 115
s 1252
+ 1253 1
= 1254 1252
imp 1255 82
all 1256
imp 1257 82
spec 160 219 473
* 213 5
+ 1260 100
+ 1261 1
= 1262 1252
imp 1263 82
all 1264
imp 1265 82
= 1254 1261
imp 1267 82
all 1268
imp 1269 82
* 1114 100
+ 1271 212
s 1272
+ 1273 1
* 1114 17
+ 1275 115
= 1274 1276
imp 1277 82
all 1278
imp 1279 82
+ 1276 1
= 1281 5
imp 1282 82
all 1283
imp 1284 82
= 1274 5
imp 1286 82
all 1287
imp 1288 82
imp 1285 1289
imp 1280 1290
* 1128 115
+ 1292 369
s 1293
+ 1294 1
= 1295 17
imp 1296 82
all 1297
imp 1298 82
= 1295 5
imp 1300 82
all 1301
imp 1302 82
imp 96 1303
imp 1299 1304
all 1305
s 219
spec 113 1307 473
spec 1306 222 1308
spec 1291 219 1309
+ 1251 213
+ 1311 1
= 1312 1261
imp 1313 82
all 1314
imp 1315 82
= 1254 1311
imp 1317 82
all 1318
imp 1319 82
+ 1271 1114
= 1274 1321
imp 1322 82
all 1323
imp 1324 82
+ 1321 1
= 1326 5
imp 1327 82
all 1328
imp 1329 82
imp 1330 1289
imp 1325 1331
+ 218 210
spec 1306 1333 1308
spec 1332 222 1334
+ 1251 210
+ 1336 1
= 1337 1311
imp 1338 82
all 1339
imp 1340 82
= 1254 1336
imp 1342 82
all 1343
imp 1344 82
+ 1271 213
= 1274 1346
imp 1347 82
all 1348
imp 1349 82
+ 1346 1
= 1351 5
imp 1352 82
all 1353
imp 1354 82
imp 1355 1289
imp 1350 1356
+ 218 233
spec 1306 1358 1308
spec 1357 1333 1359
= 1307 1358
= 1253 1
imp 1362 1289
spec 98 1307 473
spec 1363 1358 1364
= 1 1336
addS 218 100
law 1367
refl 1358
law 1369
subst 1366 1358 1307 1368 1370
mp 1361 1365 1371
mp 1345 1360 1372
+ 1251 1
= 1374 1251
imp 1375 82
all 1376
imp 1377 82
+ 1271 1
= 1379 1271
imp 1380 82
all 1381
imp 1382 82
+ 1271 5
= 1351 1384
imp 1385 82
all 1386
imp 1387 82
imp 1226 1388
imp 1383 1389
+ 1292 1
= 1391 1292
imp 1392 82
all 1393
imp 1394 82
+ 1292 17
+ 1396 1
+ 1292 5
= 1397 1398
imp 1399 82
all 1400
imp 1401 82
imp 96 1402
imp 1395 1403
all 1404
s 446
* 1406 212
+ 1407 1
= 1408 100
imp 1409 82
all 1410
imp 1411 82
+ 1407 17
+ 1413 1
= 1414 123
imp 1415 82
all 1416
imp 1417 82
imp 96 1418
imp 1412 1419
all 1420
all 1421
spec 132 218 473
spec 1422 218 1423
spec 1405 233 1424
spec 1390 210 1425
spec 85 218 473
mp 1378 1426 1427
mp 217 1428 473
mp 1341 1373 1429
mp 1320 1335 1430
+ 1260 1
= 1432 1261
imp 1433 82
all 1434
imp 1435 82
= 1312 1260
imp 1437 82
all 1438
imp 1439 82
= 1326 1275
imp 1441 82
all 1442
imp 1443 82
+ 1275 1
= 1445 5
imp 1446 82
all 1447
imp 1448 82
imp 1449 1330
imp 1444 1450
+ 1292 1128
+ 1452 1
= 1453 17
imp 1454 82
all 1455
imp 1456 82
= 1453 5
imp 1458 82
all 1459
imp 1460 82
imp 96 1461
imp 1457 1462
all 1463
spec 113 1333 473
spec 1464 221 1465
spec 1451 222 1466
* 213 147
+ 1468 1
= 1469 1260
imp 1470 82
all 1471
imp 1472 82
= 1312 1468
imp 1474 82
all 1475
imp 1476 82
* 1114 233
= 1326 1478
imp 1479 82
all 1480
imp 1481 82
+ 1478 1
= 1483 5
imp 1484 82
all 1485
imp 1486 82
imp 1487 1330
imp 1482 1488
* 210 6
spec 1464 1490 1465
spec 1489 221 1491
= 1333 1490
= 1311 1
imp 1494 1330
spec 98 1333 473
spec 1495 1490 1496
= 1 1468
mulS 210 5
law 1499
refl 1490
law 1501
subst 1498 1490 1333 1500 1502
mp 1493 1497 1503
mp 1477 1492 1504
= 1058 213
imp 1506 82
all 1507
imp 1508 82
= 1115 1114
imp 1510 82
all 1511
imp 1512 82
* 1114 5
= 1483 1514
imp 1515 82
all 1516
imp 1517 82
imp 1198 1518
imp 1513 1519
= 1129 1128
imp 1521 82
all 1522
imp 1523 82
* 1128 17
+ 1525 1
* 1128 5
= 1526 1527
imp 1528 82
all 1529
imp 1530 82
imp 96 1531
imp 1524 1532
all 1533
+ 1406 1
= 1535 100
imp 1536 82
all 1537
imp 1538 82
* 1406 17
+ 1540 1
= 1541 136
imp 1542 82
all 1543
imp 1544 82
imp 96 1545
imp 1539 1546
all 1547
all 1548
spec 145 210 473
spec 1549 210 1550
spec 1534 6 1551
spec 1520 1 1552
spec 85 210 473
mp 1509 1553 1554
mp 165 1555 473
mp 1473 1505 1556
mp 1440 1467 1557
= 222 222
spec 1434 17 473
refl 222
law 1561
mp 1559 1560 1562
intro 1563
mp 1436 1558 1564
mp 1316 1431 1565
mp 1270 1310 1566
= 222 219
= 1261 1
imp 1569 1285
spec 98 222 473
spec 1570 219 1571
= 1 1252
refl 219
law 1574
subst 1573 219 212 473 1575
subst 1569 212 219 1576 473
mp 1568 1572 1577
mp 1266 1567 1578
mp 1258 1259 1579
intro 1580
imp 183 82
spec 208 1 473
spec 207 5 1583
mp 1582 1584 473
mp 165 1581 1585
intro 1586
dne 1587
intro 1588
intro 1589
intro 1590
gen 1591
gen 1592
gen 1593
gen 1594
gen 1595
gen 1596
mp 232 1250 1597
intro 1598
imp 918 82
spec 189 1 473
spec 188 5 1601
imp 109 82
= 8 100
imp 1604 82
all 1605
imp 1606 82
imp 1603 1607
spec 185 5 473
spec 1608 1 1609
mp 179 1610 473
mp 183 1602 1611
imp 256 109
spec 98 5 473
spec 1613 1 1614
subst 918 1 5 473 927
mp 92 1615 1616
mp 96 473 1617
intro 1618
mp 1600 1612 1619
intro 1620
gen 1621
gen 1622
mp 209 1599 1623
intro 1624
spec 177 1 473
spec 605 1 606
mp 200 1627 473
subst 918 1 0 473 927
mp 603 1628 1629
intro 1630
mp 171 1626 1631
intro 1632
gen 1633
mp 202 1625 1634
intro 1635
= 148 17
imp 1637 82
all 1638
imp 1639 82
spec 160 5 473
= 234 17
imp 1642 82
all 1643
imp 1644 82
imp 96 1198
imp 1645 1646
= 211 17
imp 1648 82
all 1649
imp 1650 82
imp 96 969
imp 1651 1652
all 1653
spec 113 6 473
spec 1654 1 1655
spec 1647 5 1656
imp 257 1198
imp 109 1658
spec 189 5 473
spec 1659 1 1660
mp 96 1661 473
mp 166 1662 473
mp 165 1657 1663
mp 183 1664 473
mp 1640 1641 1665
intro 1666
dne 1667
intro 1668
intro 1669
gen 1670
gen 1671
mp 194 1636 1672
intro 1673
mp 171 1626 473
= 211 100
imp 1676 82
all 1677
imp 1678 82
spec 1677 1 473
+ 210 5
= 1681 1
= 1 121
refl 123
law 1684
subst 1683 123 17 473 1685
subst 642 17 123 1686 644
= 1681 116
= 1 17
refl 5
law 1690
subst 1689 5 172 473 1691
+ 1 100
+ 195 1693
+ 100 172
+ 115 6
= 1 1696
= 1696 1
+ 100 196
+ 195 5
+ 115 1700
= 1701 1
+ 195 101
+ 115 5
+ 195 1704
= 1705 196
= 116 1151
spec 15 100 473
spec 1707 1 1708
refl 1703
law 1710
subst 1706 101 1693 1709 1711
+ 115 196
+ 195 116
= 1713 1714
+ 212 8
+ 5 1009
= 1716 1717
all 1718
spec 34 100 473
spec 1719 195 1720
spec 1715 1 1721
subst 1702 1703 1694 1712 1722
= 1696 116
= 6 1
+ 1 195
spec 15 1 473
spec 14 195 1727
+ 5 195
= 1 1729
= 1729 1
s 580
+ 5 0
s 1733
= 1734 172
add0 1
law 1736
refl 1732
law 1738
subst 1735 580 1 1737 1739
addS 1 0
law 1741
subst 1731 1732 172 1740 1742
refl 1726
law 1744
subst 1730 1726 172 1743 1745
subst 1725 1726 196 1728 1746
refl 1695
law 1748
subst 1724 172 196 1747 1749
subst 1698 1699 1694 1723 1750
subst 1697 1695 1694 1751 1749
+ 195 100
+ 1753 1
+ 195 115
+ 1755 5
= 1756 1
+ 1755 1
= 1758 1714
+ 1700 1
+ 195 8
= 1760 1761
all 1762
spec 23 195 473
spec 1763 100 1764
spec 1759 1 1765
subst 1757 1703 1694 1712 1766
= 1681 13
= 210 1
+ 100 195
spec 1707 195 1708
+ 115 195
= 1 1772
= 1772 1
+ 100 0
s 1775
+ 115 0
s 1777
= 1778 172
add0 100
law 1780
refl 1776
law 1782
subst 1779 1775 100 1781 1783
addS 100 0
law 1785
subst 1774 1776 233 1784 1786
refl 1770
law 1788
subst 1773 1770 233 1787 1789
subst 1769 1770 1753 1771 1790
refl 234
law 1792
subst 1768 233 1753 1791 1793
subst 1682 1754 1694 1767 1794
subst 1682 1694 1695 1752 1795
subst 1688 172 5 1692 1796
subst 1682 123 17 1687 1797
mp 1642 1680 1798
intro 1799
mp 1679 473 1800
intro 1801
gen 1802
mp 175 1675 1803
intro 1804
dne 1805
mp 1645 473 1806
intro 1807
= 100 101
= 1 1775
+ 17 0
add0 17
law 1812
refl 1811
law 1814
subst 1810 1811 17 1813 1815
subst 1809 0 1 1629 1816
subst 780 25 5 473 1817
mp 37 473 1818
intro 1819
dne 1820
mp 1645 473 1821
intro 1822
mp 171 1808 1823
intro 1824
dne 1825
mp 1645 473 1826
intro 1827
gen 1828
mp 95 473 1829
intro 1830
dne 1831
intro 1832
intro 1833
gen 1834
gen 1835
mp 190 1674 1836
intro 1837
imp 165 82
= 8 147
imp 1840 82
all 1841
imp 1842 82
imp 1839 1843
all 1844
imp 185 1845
all 1846
imp 90 82
= 8 0
imp 1849 82
all 1850
imp 1851 82
imp 1848 1852
all 1853
ind 185
mp 90 473 631
intro 1856
dne 1857
intro 1858
gen 1859
mp 1854 1855 1860
= 25 233
imp 1862 82
all 1863
imp 1864 82
= 8 210
imp 1866 82
all 1867
imp 1868 82
spec 154 1 473
spec 153 17 1870
= 116 5
imp 1872 82
all 1873
imp 1874 82
imp 1875 82
imp 1876 1040
spec 1877 1 473
imp 1875 992
spec 154 17 473
spec 1879 1 1880
mp 109 1881 473
subst 969 172 5 1692 1882
mp 1645 473 1883
intro 1884
mp 1603 1878 1885
mp 1607 1871 1886
subst 1869 172 5 1692 1887
mp 1865 473 1888
intro 1889
gen 1890
mp 175 1675 1891
intro 1892
dne 1893
mp 1843 473 1894
intro 1895
= 8 233
imp 1897 82
all 1898
imp 1899 82
spec 90 6 473
subst 1900 0 1 1629 1901
mp 1843 473 1902
intro 1903
mp 171 1896 1904
intro 1905
dne 1906
intro 1907
gen 1908
intro 1909
gen 1910
mp 1847 1861 1911
mp 186 1838 1912
intro 1913
= 172 0
imp 1915 82
= 6 172
imp 1917 82
all 1918
imp 1919 82
imp 1916 1920
imp 177 1921
all 1922
= 0 0
imp 1924 82
= 0 172
imp 1926 82
all 1927
imp 1928 82
imp 1925 1929
ind 177
mp 1924 473 683
intro 1932
dne 1933
intro 1934
mp 1930 1931 1935
= 172 172
spec 1918 1 473
refl 172
law 1939
mp 1937 1938 1940
intro 1941
intro 1942
intro 1943
gen 1944
mp 1923 1936 1945
mp 178 1914 1946
intro 1947
mp 165 1657 473
spec 98 1 473
spec 97 5 1950
subst 1689 5 1 473 1691
mp 918 1951 1952
mp 183 1949 1953
mp 1640 1641 1954
intro 1955
intro 1956
gen 1957
gen 1958
mp 169 1948 1959
intro 1960
nz 1
law 1962
+ 5 172
= 1964 1733
+ 1 6
= 1966 580
= 6 0
imp 1967 1968
+ 1 147
= 1970 13
= 147 5
imp 1971 1972
all 1973
spec 46 172 473
spec 1974 0 1975
spec 1969 5 1976
+ 17 6
= 1978 1
+ 147 5
= 1980 1
= 1 1811
add0 5
law 1983
refl 1733
law 1985
subst 1982 1733 5 1984 1986
subst 1981 5 1733 1987 473
+ 195 13
= 1 1980
+ 195 17
+ 1991 5
= 1992 1
+ 195 18
= 1994 196
= 25 42
spec 15 5 473
spec 1996 1 1997
refl 1761
law 1999
subst 1995 8 13 1998 2000
+ 1991 1
+ 195 25
= 2002 2003
spec 1763 5 1764
spec 2004 1 2005
subst 1993 1761 1989 2001 2006
= 1980 13
= 147 1
spec 1996 195 1997
+ 17 195
= 1 2011
= 2011 1
s 1811
= 2014 172
refl 1734
law 2016
subst 2015 1733 5 1984 2017
addS 5 0
law 2019
subst 2013 1734 6 2018 2020
refl 1729
law 2022
subst 2012 1729 6 2021 2023
subst 2009 1729 1700 2010 2024
refl 7
law 2026
subst 2008 6 1700 2025 2027
subst 1981 1760 1989 2007 2028
subst 1990 7 1989 2029 2027
+ 5 196
+ 17 1700
= 2032 1
+ 17 196
= 2034 2003
+ 100 8
+ 5 101
= 2036 2037
all 2038
spec 34 5 473
spec 2039 195 2040
spec 2035 1 2041
subst 2033 1761 1989 2001 2042
= 1978 25
refl 1964
law 2045
subst 2044 172 196 1747 2046
subst 1979 2031 1989 2043 2047
subst 1979 1989 7 2030 2048
subst 1979 7 1733 1988 2049
mp 1965 1977 2050
mp 1915 1963 2051
mp 82 473 2052
intro 2053
gen 2054
mp 158 473 2055
intro 2056
dne 2057
intro 2058
gen 2059
mp 161 1961 2060
intro 2061
spec 1029 1 473
+ 233 5
= 2064 172
= 1 123
refl 25
law 2067
subst 2066 25 5 473 2068
subst 1689 5 25 2069 1691
= 2064 1
+ 195 42
s 25
s 123
= 1 2074
= 2074 1
+ 42 195
+ 5 100
+ 2078 195
= 2079 1
+ 1 1991
= 2031 1761
spec 34 1 473
spec 33 195 2083
spec 2082 17 2084
+ 1 2011
+ 5 1770
= 2087 8
= 101 1693
spec 15 17 473
spec 2089 195 2090
refl 2086
law 2092
subst 2088 2011 1991 2091 2093
+ 2078 1
= 2095 2037
spec 23 1 473
spec 22 17 2097
spec 2096 195 2098
subst 2080 2086 2081 2094 2099
subst 2080 2081 2072 2085 2100
s 42
= 1 2079
+ 42 0
s 2104
+ 2078 0
s 2106
= 2107 172
add0 42
law 2109
refl 2105
law 2111
subst 2108 2104 42 2110 2112
addS 42 0
law 2114
subst 2080 2105 2102 2113 2115
refl 2077
law 2117
subst 2103 2077 2102 2116 2118
= 2074 172
spec 2089 1 2090
refl 2073
law 2122
subst 2120 25 42 2121 2123
subst 2076 2102 2077 2119 2124
subst 2076 2077 2072 2101 2125
subst 2075 2073 2072 2126 2123
+ 1753 5
= 2128 1
+ 195 123
= 2130 196
refl 2003
law 2132
subst 2131 25 42 2121 2133
= 1754 1703
spec 1763 17 1764
spec 2135 1 2136
subst 2129 2003 2072 2134 2137
= 2064 13
= 233 1
= 1 1770
= 1770 1
= 1776 172
refl 2014
law 2144
subst 2143 1811 17 1813 2145
addS 17 0
law 2147
subst 2142 2014 147 2146 2148
refl 2011
law 2150
subst 2141 2011 147 2149 2151
subst 2140 2011 1991 2091 2152
refl 148
law 2154
subst 2139 147 1991 2153 2155
subst 2071 2002 2072 2138 2156
subst 2071 2072 2073 2127 2157
subst 2065 25 5 2070 2158
mp 149 2063 2159
intro 2160
mp 1031 473 2161
intro 2162
gen 2163
mp 95 473 2164
intro 2165
dne 2166
intro 2167
gen 2168
gen 2169
mp 155 2062 2170
intro 2171
= 750 134
imp 2173 82
all 2174
imp 2175 82
* 369 115
+ 2177 1
= 2178 749
imp 2179 82
all 2180
imp 2181 82
+ 509 555
+ 749 2183
= 2184 134
spec 2180 2183 473
+ 511 57
+ 2177 2187
= 2188 531
+ 212 5
+ 369 17
= 1 2191
refl 2190
law 2193
subst 2192 2190 115 473 2194
subst 1164 115 2190 2195 1166
* 2191 5
+ 511 2197
+ 2177 2198
* 2191 1
= 2199 2200
= 1 1704
refl 101
law 2203
subst 2202 101 17 473 2204
subst 642 17 101 2205 644
= 2199 1
* 100 212
+ 509 2208
+ 1227 2209
+ 57 2210
* 2190 101
* 2191 1704
= 1 2213
= 2213 1
+ 5 212
* 2216 1693
+ 17 369
+ 5 115
* 2218 2219
= 2220 1
+ 57 509
+ 1227 2208
+ 2222 2223
+ 514 511
* 5 369
* 115 369
+ 2226 2227
+ 2225 2228
= 2229 1
+ 509 2223
+ 57 2231
+ 511 2228
+ 514 2233
+ 514 1
= 2234 2235
+ 2226 1
+ 511 2237
+ 511 1
+ 2226 2239
= 2238 2240
+ 2208 8
+ 2208 1
+ 5 2243
= 2242 2244
all 2245
spec 34 509 473
spec 2246 1227 2247
spec 2241 2208 2248
refl 2232
law 2250
subst 2236 2231 2210 2249 2251
+ 2225 1
+ 514 2239
= 2253 2254
+ 501 5
+ 2256 1
+ 501 8
= 2257 2258
all 2259
spec 23 57 473
spec 2260 509 2261
spec 2255 2223 2262
subst 2230 2232 2211 2252 2263
* 5 1693
* 212 1693
+ 2265 2266
* 17 2219
* 369 2219
+ 2268 2269
= 2270 1
+ 2222 2266
+ 2225 2269
= 2273 2253
= 2269 1
* 212 1
+ 2276 749
+ 773 2177
= 2278 1
+ 1227 749
+ 2226 2177
= 2281 2237
* 369 1
* 1 369
= 2283 2284
spec 59 212 473
spec 2285 100 2286
refl 2280
law 2288
subst 2282 749 2208 2287 2289
+ 1 2177
= 2278 2291
spec 2285 1 2286
refl 2277
law 2294
subst 2292 2276 1227 2293 2295
subst 2279 2280 2223 2290 2296
* 369 8
+ 773 2283
= 2298 2299
* 410 8
* 410 1
+ 800 2302
= 2301 2303
all 2304
spec 67 212 473
spec 2305 1 2306
spec 2300 100 2307
subst 2275 2277 2223 2297 2308
refl 2272
law 2310
subst 2274 2266 2223 2309 2311
+ 1 2269
= 2270 2313
= 2268 1
+ 52 509
+ 62 511
+ 1 511
= 2317 2318
= 63 569
spec 59 5 473
spec 2320 1 2321
refl 2316
law 2323
subst 2319 52 57 2322 2324
* 100 8
+ 136 517
= 2326 2327
all 2328
spec 67 5 473
spec 2329 1 2330
spec 65 100 2331
subst 2315 2316 2222 2325 2332
refl 2267
law 2334
subst 2314 2265 2222 2333 2335
subst 2271 2272 2224 2312 2336
* 2218 1
+ 63 2283
= 2338 2339
* 123 1
+ 517 52
= 2341 2342
all 2343
spec 73 5 473
spec 2344 212 2345
spec 2340 1693 2346
subst 2221 2267 2224 2337 2347
subst 2221 2224 2211 2264 2348
* 2216 101
* 2218 1704
= 2351 2338
refl 2350
law 2353
subst 2352 101 1693 1709 2354
* 1 1704
= 2213 2356
+ 1 369
= 1014 2358
spec 15 212 473
spec 2359 5 2360
refl 2212
law 2362
subst 2357 2190 2216 2361 2363
subst 2215 2350 2217 2355 2364
subst 2215 2217 2211 2349 2365
subst 2214 2212 2211 2366 2363
+ 1227 509
+ 57 2368
+ 2208 2369
+ 2226 511
+ 514 2371
+ 2227 2372
= 2373 1
+ 2208 2368
+ 57 2375
+ 2227 2371
+ 514 2377
= 2378 2235
= 2377 1
+ 2208 509
+ 1227 2381
+ 2227 511
+ 2226 2383
= 2384 2237
+ 2227 1
+ 1 2227
= 2386 2387
spec 15 2208 473
spec 2388 509 2389
refl 2382
law 2391
subst 2385 2381 2209 2390 2392
+ 2227 2237
+ 2226 2386
= 2394 2395
* 212 410
+ 2397 8
+ 2397 1
+ 5 2399
= 2398 2400
all 2401
spec 34 2208 473
spec 2402 1227 2403
spec 2396 509 2404
subst 2380 2382 2210 2393 2405
refl 2376
law 2407
subst 2379 2375 2210 2406 2408
+ 2227 2235
+ 514 2386
= 2410 2411
spec 2402 57 2403
spec 2412 2368 2413
subst 2374 2376 2211 2409 2414
* 2190 1
+ 509 2416
+ 2208 2417
+ 2227 2198
= 2419 2386
= 2198 1
+ 57 1227
+ 509 2422
+ 514 2226
+ 511 2424
= 2425 1
+ 509 1227
+ 57 2427
+ 511 2226
+ 514 2429
= 2430 2235
= 2239 2318
spec 15 509 473
spec 2432 1227 2433
refl 2428
law 2435
subst 2431 2427 2368 2434 2436
+ 511 2235
= 2438 2254
spec 2246 57 2247
spec 2439 1227 2440
subst 2426 2428 2369 2437 2441
= 2198 2239
= 2197 1
* 2216 1
* 2218 5
= 2446 1
+ 52 2276
+ 62 773
= 2449 1
+ 57 2276
+ 514 773
= 2452 2235
refl 2451
law 2454
subst 2453 2276 1227 2293 2455
+ 1 773
= 2449 2457
refl 2448
law 2459
subst 2458 52 57 2322 2460
subst 2450 2451 2422 2456 2461
spec 2340 1 2346
subst 2447 2448 2422 2462 2463
= 2197 57
refl 2416
law 2466
subst 2465 2190 2216 2361 2467
subst 2444 2445 2422 2464 2468
refl 2417
law 2470
subst 2443 2416 2422 2469 2471
subst 2421 2423 2369 2442 2472
refl 2418
law 2474
subst 2420 2417 2369 2473 2475
+ 1 2198
= 2199 2477
+ 749 2417
refl 2479
law 2480
subst 2478 749 2208 2287 2481
subst 2207 2418 2370 2476 2482
subst 2207 2370 2211 2415 2483
subst 2207 2211 2212 2367 2484
subst 2201 101 17 2206 2485
subst 2189 2190 115 2196 2486
mp 2185 2186 2487
intro 2488
mp 2182 473 2489
intro 2490
gen 2491
mp 104 473 2492
intro 2493
dne 2494
mp 2176 473 2495
intro 2496
gen 2497
mp 119 473 2498
intro 2499
dne 2500
intro 2501
intro 2502
gen 2503
gen 2504
gen 2505
gen 2506
mp 146 2172 2507
intro 2508
+ 212 100
+ 2510 1
= 2511 121
imp 2512 82
all 2513
imp 2514 82
+ 369 115
+ 2516 1
= 2517 2510
imp 2518 82
all 2519
imp 2520 82
+ 2510 8
= 2522 121
spec 2519 8 473
+ 2516 18
= 2525 1693
+ 2191 1
= 2525 2527
= 2525 1
+ 100 212
+ 5 2530
+ 1 2531
+ 2190 101
+ 2191 1704
= 1 2534
= 2534 1
+ 2216 1693
+ 2218 2219
= 2538 1
+ 1 2530
+ 5 2540
spec 2039 1 2040
spec 32 2530 2542
+ 212 1693
+ 5 2544
+ 369 2219
+ 17 2546
= 2547 25
= 2546 1
+ 1 2510
+ 5 2516
= 2551 8
spec 2359 100 2360
refl 2550
law 2554
subst 2552 2510 2530 2553 2555
+ 369 8
+ 5 1014
= 2557 2558
+ 410 8
+ 410 1
+ 5 2561
= 2560 2562
all 2563
spec 34 212 473
spec 2564 1 2565
spec 2559 100 2566
subst 2549 2550 2540 2556 2567
refl 2545
law 2569
subst 2548 2544 2540 2568 2570
+ 2218 1
+ 17 1014
= 2572 2573
+ 123 1
= 2575 2036
all 2576
spec 23 5 473
spec 2577 212 2578
spec 2574 1693 2579
subst 2539 2545 2541 2571 2580
subst 2539 2541 2532 2543 2581
+ 2216 101
+ 2218 1704
= 2584 2572
refl 2583
law 2586
subst 2585 101 1693 1709 2587
+ 1 1704
= 2534 2589
refl 2533
law 2591
subst 2590 2190 2216 2361 2592
subst 2536 2583 2537 2588 2593
subst 2536 2537 2532 2582 2594
subst 2535 2533 2532 2595 2592
+ 2530 13
+ 115 369
+ 5 17
+ 2598 2599
= 2600 1
+ 1 2216
+ 100 2602
+ 5 2218
+ 115 2604
= 2605 1
+ 100 2216
+ 1 2607
+ 115 2218
+ 5 2609
= 2610 8
+ 115 25
+ 17 116
= 2612 2613
spec 1719 5 1720
spec 2614 212 2615
refl 2608
law 2617
subst 2611 2607 2531 2616 2618
+ 115 8
+ 5 116
= 2620 2621
spec 1719 1 1720
spec 2622 2216 2623
subst 2606 2608 2532 2619 2624
+ 212 13
+ 100 2626
+ 369 2599
+ 115 2628
= 2629 116
= 2628 1
+ 1 2190
+ 5 2191
= 2633 8
refl 2632
law 2635
subst 2634 2190 2216 2361 2636
spec 2559 5 2566
subst 2631 2632 2602 2637 2638
refl 2627
law 2640
subst 2630 2626 2602 2639 2641
+ 2598 1
+ 115 1014
= 2643 2644
+ 2190 1
= 2646 1716
all 2647
spec 23 100 473
spec 2648 212 2649
spec 2645 13 2650
subst 2601 2627 2603 2642 2651
subst 2601 2603 2532 2625 2652
+ 2530 8
+ 2598 18
= 2655 2643
refl 2654
law 2657
subst 2656 8 13 1998 2658
+ 1 18
= 2525 2660
refl 2522
law 2662
subst 2661 2510 2530 2553 2663
subst 2529 2654 2597 2659 2664
subst 2529 2597 2532 2653 2665
subst 2529 2532 2533 2596 2666
subst 2528 101 17 2206 2667
subst 2526 2190 115 2196 2668
mp 2523 2524 2669
intro 2670
mp 2521 473 2671
intro 2672
gen 2673
mp 104 473 2674
intro 2675
dne 2676
mp 2515 473 2677
intro 2678
gen 2679
mp 119 473 2680
intro 2681
dne 2682
intro 2683
intro 2684
gen 2685
gen 2686
gen 2687
gen 2688
mp 133 2509 2689
intro 2690
= 116 17
imp 2692 82
all 2693
imp 2694 82
= 2620 17
spec 1011 8 473
+ 212 18
= 2698 1
= 2698 13
= 1 115
+ 212 17
= 1 2702
refl 1704
law 2704
subst 2703 1704 100 473 2705
refl 100
law 2707
subst 2701 100 1704 2706 2708
+ 1 2219
+ 1704 1
+ 2702 5
= 1 2712
= 2712 1
+ 2219 1
+ 17 212
+ 2716 5
= 2717 1
+ 5 1151
spec 32 115 2542
+ 17 2190
= 2721 25
= 1009 1154
spec 15 115 473
spec 2723 1 2724
refl 2621
law 2726
subst 2722 116 1151 2725 2727
+ 2716 1
+ 17 1009
= 2729 2730
spec 2577 115 2578
spec 2731 1 2732
subst 2718 2621 2719 2728 2733
subst 2718 2719 2710 2720 2734
= 2712 13
spec 2723 5 2724
refl 2711
law 2738
subst 2736 1704 2219 2737 2739
subst 2714 2715 2710 2735 2740
subst 2713 2711 2710 2741 2739
+ 115 13
+ 212 2599
= 2744 1
+ 5 2702
= 2746 8
refl 2589
law 2748
subst 2747 1704 2219 2737 2749
all 2559
spec 34 115 473
spec 2751 1 2752
spec 1718 5 2753
subst 2745 2589 2710 2750 2754
= 2698 1009
refl 2620
law 2757
subst 2756 8 13 1998 2758
subst 2699 2743 2710 2755 2759
subst 2699 2710 2711 2742 2760
subst 2700 1704 100 2709 2761
subst 2699 101 17 2206 2762
mp 2696 2697 2763
intro 2764
mp 1013 473 2765
intro 2766
gen 2767
mp 104 473 2768
intro 2769
dne 2770
mp 2695 473 2771
intro 2772
gen 2773
mp 104 473 2774
intro 2775
dne 2776
intro 2777
intro 2778
gen 2779
gen 2780
gen 2781
mp 114 2691 2782
intro 2783
= 1733 1
spec 94 0 473
= 1811 1
subst 2787 5 1 473 1984
mp 2785 2786 2788
intro 2789
intro 2790
gen 2791
gen 2792
mp 99 2784 2793
intro 2794
spec 88 1 473
spec 3 1 473
mp 3 2796 2797
intro 2798
gen 2799
mp 91 2795 2800
intro 2801
= 580 1
spec 83 0 473
mp 2803 2804 1737
intro 2805
gen 2806
mp 86 2802 2807
intro 2808
* 62 172
* 5 172
* 17 2811
= 2810 2812
imp 77 2813
all 2814
* 52 0
* 1 0
* 5 2817
= 2816 2818
ind 77
* 62 0
= 2821 1
* 5 0
* 17 0
= 2824 63
= 1 2823
mul0 1
law 2827
refl 2817
law 2829
subst 2826 2817 0 2828 2830
refl 2823
law 2832
subst 2825 0 2817 2831 2833
= 1 2824
mul0 5
law 2836
subst 2835 2823 0 2837 2833
subst 603 2823 2818 2834 2838
mul0 52
law 2840
subst 2822 0 2818 2839 2841
mp 2819 2820 2842
* 279 6
= 2844 1
+ 75 62
+ 478 279
= 2847 1
+ 76 62
* 100 62
+ 2850 279
= 2851 1
+ 52 5
* 17 2853
+ 62 17
* 100 2855
= 2856 517
* 17 6
= 1 2858
mulS 5 1
law 2860
refl 2811
law 2862
subst 2859 2811 2853 2861 2863
refl 2854
law 2865
subst 2857 2853 2811 2864 2866
= 1 2856
* 100 315
+ 2850 517
= 2869 2870
* 115 8
+ 249 555
= 2872 2873
all 2874
spec 67 17 473
spec 2875 52 2876
spec 2871 5 2877
subst 2868 2854 2849 2878 2866
subst 2852 2854 2812 2867 2879
+ 1 279
= 2847 2881
refl 2846
law 2883
subst 2882 75 76 473 2884
subst 2848 2849 2812 2880 2885
mulS 62 1
law 2887
subst 2845 2846 2812 2886 2888
intro 2889
gen 2890
mp 2815 2843 2891
gen 2892
gen 2893
mp 80 2809 2894
intro 2895
+ 100 17
* 2897 5
= 2898 1
* 1 18
* 5 2897
= 2901 1
+ 569 57
+ 509 514
= 2904 1
+ 63 57
+ 136 514
= 2907 293
spec 59 1 473
spec 58 5 2909
refl 2906
law 2911
subst 2908 57 52 2910 2912
+ 1 514
= 2904 2914
spec 58 17 2909
refl 2903
law 2917
subst 2915 569 63 2916 2918
subst 2905 2906 70 2913 2919
* 5 101
+ 509 52
= 2921 2922
spec 67 1 473
spec 66 17 2924
spec 2923 5 2925
subst 2902 2903 70 2920 2926
* 2897 1
* 1 2897
= 2928 2929
spec 59 18 473
spec 2930 1 2931
subst 2899 2900 70 2927 2932
gen 2933
gen 2934
gen 2935
mp 74 2896 2936
intro 2937
* 17 1964
* 17 172
+ 62 2940
= 2939 2941
imp 65 2942
all 2943
* 5 580
+ 52 2823
= 2945 2946
ind 65
* 17 1733
= 2949 1
= 62 1
+ 52 0
+ 62 0
= 2953 315
refl 2952
law 2955
subst 2954 0 2823 2838 2956
= 1 2953
add0 52
law 2959
subst 2958 2952 52 2960 2956
subst 2951 2952 2946 2957 2961
= 2949 63
refl 2945
law 2964
subst 2963 580 1 1737 2965
subst 2950 52 2946 2962 2966
mp 2947 2948 2967
* 100 1978
= 2969 1
* 17 9
s 18
* 100 2972
= 2973 1
+ 61 17
* 100 18
+ 2976 100
= 2977 1
+ 64 17
+ 279 136
+ 2980 100
= 2981 1
+ 63 17
+ 62 2983
+ 136 100
+ 279 2985
= 2986 280
* 100 6
= 1 2988
mulS 17 1
law 2990
refl 2940
law 2992
subst 2989 2940 2983 2991 2993
refl 2984
law 2995
subst 2987 2983 2940 2994 2996
+ 2980 1
+ 279 293
= 2998 2999
+ 731 1
+ 239 8
= 3001 3002
all 3003
spec 23 62 473
spec 3004 63 3005
spec 3000 17 3006
subst 2982 2984 2941 2997 3007
= 2977 1693
refl 2975
law 3010
subst 3009 61 64 473 3011
subst 2978 2979 2941 3008 3012
mulS 17 8
law 3014
subst 2974 2975 2941 3013 3015
= 2969 517
addS 5 1
law 3018
refl 2939
law 3020
subst 3017 1964 9 3019 3021
subst 2970 2971 2941 3016 3022
intro 3023
gen 3024
mp 2944 2968 3025
gen 3026
gen 3027
mp 68 2938 3028
intro 3029
* 172 5
= 2811 3031
imp 58 3032
all 3033
= 2817 48
ind 58
= 2823 1
* 0 5
= 1 3038
spec 49 1 473
refl 48
law 3041
subst 3039 48 0 3040 3042
subst 3037 0 48 3043 2828
mp 3035 3036 3044
= 2858 1
= 2855 1
+ 57 5
* 6 17
= 1 3049
spec 55 1 473
spec 54 5 3051
refl 3031
law 3053
subst 3050 3031 3048 3052 3054
= 2855 42
refl 2853
law 3057
subst 3056 52 57 473 3058
subst 3047 3048 3031 3055 3059
subst 3046 2853 3031 3060 2861
intro 3061
gen 3062
mp 3034 3045 3063
gen 3064
mp 60 3030 3065
intro 3066
* 6 172
+ 2811 172
= 3068 3069
imp 54 3070
all 3071
* 172 0
+ 2817 0
= 3073 3074
ind 54
* 6 0
= 3077 1
+ 2823 0
= 1 3079
add0 2817
law 3081
refl 3074
law 3083
subst 3080 3074 2817 3082 3084
subst 603 2817 3074 3085 2831
mul0 172
law 3087
subst 3078 0 3074 3086 3088
mp 3075 3076 3089
* 147 6
= 3091 1
+ 51 6
+ 1048 147
= 3094 1
+ 53 6
+ 62 5
+ 3097 147
= 3098 1
+ 53 5
s 3100
+ 3097 17
s 3102
= 3103 1
+ 2853 1
s 3105
+ 2855 5
s 3107
= 3108 1
+ 2853 172
+ 2855 6
= 3111 1966
refl 3110
law 3113
subst 3112 2853 2811 2864 3114
= 1 3111
addS 2853 1
law 3117
subst 3116 3110 3106 3118 3114
subst 3109 3110 3069 3115 3119
= 3103 172
+ 3097 1
+ 315 5
= 3122 3123
+ 279 5
+ 3125 1
+ 280 5
= 3126 3127
all 3128
spec 29 52 473
spec 3129 1 3130
spec 3124 5 3131
refl 3101
law 3133
subst 3121 3100 3105 3132 3134
subst 3104 3106 3069 3120 3135
addS 53 5
law 3137
subst 3099 3101 3069 3136 3138
= 3094 1970
refl 3093
law 3141
subst 3140 51 53 473 3142
subst 3095 3096 3069 3139 3143
mulS 6 1
law 3145
subst 3092 3093 3069 3144 3146
intro 3147
gen 3148
mp 3072 3090 3149
gen 3150
mp 56 3067 3151
intro 3152
* 0 172
= 3154 0
imp 49 3155
all 3156
* 0 0
= 3158 0
ind 49
mul0 0
law 3161
mp 3159 3160 3162
* 0 6
= 3164 1
+ 48 0
+ 3038 0
= 3167 1
add0 48
law 3169
subst 3168 48 0 473 3170
mulS 0 1
law 3172
subst 3165 3166 0 3171 3173
intro 3174
gen 3175
mp 3157 3163 3176
mp 50 3153 3177
intro 3178
= 101 25
imp 3180 725
= 116 8
= 115 5
imp 3182 3183
all 3184
spec 40 17 473
spec 3185 5 3186
spec 3181 1 3187
= 123 1
= 2078 1
spec 14 5 1727
subst 3190 13 8 3191 473
subst 3189 42 8 3192 2121
mp 36 3188 3193
intro 3194
gen 3195
gen 3196
gen 3197
mp 47 3179 3198
intro 3199
+ 17 172
= 3201 1964
imp 3202 37
imp 38 3203
all 3204
= 1733 580
imp 3206 92
ind 38
subst 2787 580 1 1737 473
subst 256 1733 1 3209 1987
intro 3210
mp 3207 3208 3211
= 2073 9
inj 25 8
law 3214
+ 100 6
= 3216 1
subst 3217 1964 9 3019 473
= 1 3216
addS 17 1
law 3220
refl 3201
law 3222
subst 3219 3201 2073 3221 3223
subst 2076 3201 9 3218 3224
mp 3213 3215 3225
mp 36 473 3226
intro 3227
intro 3228
gen 3229
mp 3205 3212 3230
gen 3231
gen 3232
mp 41 3200 3233
intro 3234
+ 100 18
= 3236 1
+ 2897 5
= 3238 1
+ 2599 1
+ 17 100
+ 3241 1
+ 17 101
= 3242 3243
spec 2577 17 2578
spec 3244 1 3245
= 3238 13
spec 2089 5 2090
refl 19
law 3249
subst 3247 18 2599 3248 3250
subst 3239 3240 31 3246 3251
= 1 3238
+ 2897 1
+ 100 25
= 3254 3255
= 2711 2620
all 3257
spec 23 17 473
spec 3258 5 3259
spec 3256 1 3260
subst 3253 19 20 3261 3250
subst 3237 19 31 3252 3262
gen 3263
gen 3264
gen 3265
mp 35 3235 3266
intro 3267
+ 17 13
+ 123 17
= 1 3270
spec 3258 1 3259
spec 2576 5 3272
refl 26
law 3274
subst 3271 26 3269 3273 3275
= 3236 101
refl 20
law 3278
subst 3277 8 13 1998 3279
subst 3237 3269 26 3276 3280
subst 3239 20 26 3281 3261
gen 3282
gen 3283
gen 3284
mp 30 3268 3285
intro 3286
+ 18 172
+ 17 1964
= 3288 3289
imp 21 3290
all 3291
+ 8 0
+ 5 580
= 3293 3294
ind 21
+ 18 0
= 3297 1
= 18 25
= 1 1733
refl 580
law 3301
subst 3300 580 1 1737 3302
refl 8
law 3304
subst 3299 1 580 3303 3305
add0 8
law 3307
subst 3298 8 3294 3306 3308
mp 3295 3296 3309
+ 2897 6
= 3311 1
s 19
s 3238
= 3314 1
s 20
s 3236
= 3317 1
+ 17 9
+ 100 2972
= 3320 101
= 1 1978
subst 3322 1964 9 3019 2046
refl 3319
law 3324
subst 3321 9 1964 3323 3325
= 1 3320
addS 17 8
law 3328
subst 3327 3319 3316 3329 3325
subst 3318 3319 3289 3326 3330
= 3314 172
refl 3313
law 3333
subst 3332 19 20 473 3334
subst 3315 3316 3289 3331 3335
addS 18 1
law 3337
subst 3312 3313 3289 3336 3338
intro 3339
gen 3340
mp 3292 3310 3341
gen 3342
gen 3343
mp 24 3287 3344
intro 3345
+ 172 5
= 1964 3347
imp 14 3348
all 3349
= 580 2
ind 14
+ 0 5
= 1 3353
refl 2
law 3355
subst 3354 2 1 2797 3356
subst 2785 1 2 3357 1737
mp 3351 3352 3358
= 2972 1
s 13
+ 6 17
= 1 3362
spec 11 1 473
spec 10 5 3364
refl 3347
law 3366
subst 3363 3347 3361 3365 3367
= 2972 172
refl 9
law 3370
subst 3369 8 13 473 3371
subst 3360 3361 3347 3368 3372
subst 1979 9 3347 3373 3019
intro 3374
gen 3375
mp 3350 3359 3376
gen 3377
mp 16 3346 3378
intro 3379
+ 6 172
s 1964
= 3381 3382
imp 10 3383
all 3384
+ 172 0
= 3386 1732
ind 10
+ 6 0
= 3389 1
subst 1917 1 580 3303 1940
add0 172
law 3392
subst 3390 172 1732 3391 3393
mp 3387 3388 3394
+ 147 6
= 3396 1
s 7
s 1980
= 3399 1
s 9
s 2972
= 3402 172
refl 3401
law 3404
subst 3403 9 1964 3323 3405
= 3399 172
refl 3398
law 3408
subst 3407 7 9 473 3409
subst 3400 3401 3382 3406 3410
addS 6 1
law 3412
subst 3397 3398 3382 3411 3413
intro 3414
gen 3415
mp 3385 3395 3416
gen 3417
mp 12 3380 3418
intro 3419
+ 0 172
= 3421 172
imp 3 3422
all 3423
+ 0 0
= 3425 0
ind 3
add0 0
law 3428
mp 3426 3427 3429
+ 0 6
= 3431 1
s 2
s 3353
= 3434 172
refl 3433
law 3436
subst 3435 2 1 473 3437
addS 0 1
law 3439
subst 3432 3433 172 3438 3440
intro 3441
gen 3442
mp 3424 3430 3443
mp 4 3420 3444"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n1 * n2)) → False)) → False) → ((((n1 * n2) * n3) = n0) → ((((((n1 * n2) = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n1 * n2)) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (n1 * n2)) → False)) → False) → (((((n1 * n2) * n4) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n4))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n1 * n2))) → ((((n1 * n2) * n3) = n0) → (((((n1 * n2) = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n1 * n2))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (n1 * n2))) ∧ ((((n1 * n2) * n4) + n5) = n0))))) → (n3 = n4))))))))) :=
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
