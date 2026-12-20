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
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
v n1
* 1 12
s 13
= 11 14
imp 15 6
all 16
imp 17 6
* 2 14
+ 19 1
= 4 20
imp 21 6
all 22
imp 23 6
imp 24 6
imp 18 25
imp 26 6
s 4
+ 28 2
v n6
= 29 30
imp 31 6
all 32
imp 33 6
s 12
+ 35 2
v n3
* 28 37
s 38
= 36 39
imp 40 6
all 41
imp 42 6
v n4
* 2 39
+ 45 12
= 44 46
imp 47 6
all 48
imp 49 6
imp 50 6
imp 43 51
imp 52 6
* 28 12
s 54
+ 55 2
s 28
* 57 37
s 58
= 56 59
imp 60 6
all 61
imp 62 6
* 2 59
+ 64 54
= 44 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 63 70
imp 71 6
imp 53 72
imp 34 73
all 74
all 75
s 37
+ 77 2
s 44
* 79 12
s 80
= 78 81
imp 82 6
all 83
imp 84 6
* 2 81
+ 86 37
= 4 87
imp 88 6
all 89
imp 90 6
imp 91 6
imp 85 92
imp 93 6
imp 94 6
imp 76 95
imp 96 6
imp 97 6
imp 27 98
imp 99 6
imp 100 6
all 101
imp 102 6
imp 103 6
all 104
imp 105 6
v n8
+ 30 107
= 29 108
imp 109 6
all 110
imp 111 6
imp 112 73
all 113
all 114
+ 44 30
s 116
* 117 12
s 118
= 78 119
imp 120 6
all 121
imp 122 6
* 2 119
+ 124 37
= 4 125
imp 126 6
all 127
imp 128 6
imp 129 6
imp 123 130
imp 131 6
imp 132 6
imp 115 133
imp 134 6
imp 135 6
imp 27 136
imp 137 6
imp 138 6
all 139
imp 140 6
imp 141 6
all 142
imp 143 6
+ 4 37
+ 145 2
= 146 12
imp 147 6
all 148
imp 149 6
imp 144 150
all 151
all 152
imp 106 153
imp 9 154
all 155
all 156"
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
* 51 1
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
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 80
all 153
imp 154 80
imp 99 155
all 156
all 157
= 7 5
imp 159 80
all 160
imp 161 80
imp 162 80
all 163
= 1 0
imp 165 80
s 1
= 5 167
imp 168 80
all 169
imp 170 80
imp 166 171
all 172
imp 99 80
= 8 17
imp 175 80
all 176
imp 177 80
imp 174 178
all 179
all 180
imp 95 80
= 151 5
imp 183 80
all 184
imp 185 80
imp 182 186
imp 99 187
all 188
all 189
imp 178 95
imp 99 191
all 192
all 193
= 7 17
imp 195 80
all 196
imp 197 80
imp 174 198
all 199
all 200
s 118
+ 202 1
v n5
s 204
= 203 205
imp 206 80
all 207
imp 208 80
* 202 5
+ 210 103
= 211 204
* 202 1
+ 213 17
= 214 204
imp 215 178
imp 212 216
imp 209 217
all 218
all 219
all 220
all 221
all 222
all 223
s 103
= 151 225
imp 226 80
all 227
imp 228 80
* 225 1
+ 230 17
= 231 118
imp 232 80
all 233
imp 234 80
imp 235 80
imp 229 236
imp 237 80
= 7 225
imp 239 80
all 240
imp 241 80
+ 230 5
= 243 118
imp 244 80
all 245
imp 246 80
imp 247 80
imp 242 248
imp 249 80
imp 250 95
imp 238 251
all 252
all 253
all 254
all 255
* 150 103
s 257
= 7 258
imp 259 80
all 260
imp 261 80
* 1 258
+ 263 5
= 118 264
imp 265 80
all 266
imp 267 80
imp 268 80
imp 262 269
imp 270 80
* 258 1
+ 272 5
= 273 118
imp 274 80
all 275
imp 276 80
imp 277 80
imp 262 278
imp 279 80
imp 271 280
all 281
all 282
all 283
all 284
* 225 118
s 286
= 151 287
imp 288 80
all 289
imp 290 80
* 1 287
+ 292 17
= 204 293
imp 294 80
all 295
imp 296 80
imp 297 80
imp 291 298
imp 299 80
= 7 287
imp 301 80
all 302
imp 303 80
+ 292 5
= 204 305
imp 306 80
all 307
imp 308 80
imp 309 80
imp 304 310
imp 311 80
imp 312 95
imp 300 313
all 314
all 315
all 316
all 317
all 318
s 51
+ 320 1
* 51 5
s 322
= 321 323
imp 324 80
all 325
imp 326 80
* 1 323
+ 328 51
= 17 329
imp 330 80
all 331
imp 332 80
imp 333 80
imp 327 334
imp 335 80
= 151 0
imp 337 80
all 338
imp 339 80
* 150 5
s 341
+ 342 1
s 150
* 344 103
s 345
= 343 346
imp 347 80
all 348
imp 349 80
* 1 346
+ 351 341
= 118 352
imp 353 80
all 354
imp 355 80
imp 356 80
imp 350 357
imp 358 80
imp 271 359
imp 340 360
all 361
all 362
+ 225 1
= 364 323
imp 365 80
all 366
imp 367 80
+ 328 103
= 17 369
imp 370 80
all 371
imp 372 80
imp 373 80
imp 368 374
imp 375 80
imp 376 80
imp 363 377
imp 378 80
imp 379 80
imp 336 380
imp 381 80
imp 382 80
all 383
imp 384 80
imp 385 80
all 386
imp 387 80
= 1 51
imp 388 389
all 390
+ 51 1
= 392 6
imp 393 80
all 394
imp 395 80
all 396
= 243 17
imp 398 80
all 399
imp 400 80
imp 401 80
imp 242 402
imp 403 80
imp 404 80
all 405
imp 406 80
all 407
all 408
imp 280 271
all 410
all 411
all 412
all 413
imp 271 80
all 415
imp 416 80
all 417
all 418
all 419
v n6
s 421
= 151 422
imp 423 80
all 424
imp 425 80
imp 426 360
all 427
all 428
s 202
* 430 5
s 431
= 364 432
imp 433 80
all 434
imp 435 80
* 1 432
+ 437 103
= 17 438
imp 439 80
all 440
imp 441 80
imp 442 80
imp 436 443
imp 444 80
imp 445 80
imp 429 446
imp 447 80
imp 448 80
imp 336 449
imp 450 80
imp 451 80
all 452
imp 453 80
imp 454 80
all 455
imp 456 80
v n7
= 151 458
imp 459 80
all 460
imp 461 80
imp 462 360
all 463
all 464
* 205 5
s 466
= 364 467
imp 468 80
all 469
imp 470 80
* 1 467
+ 472 103
= 17 473
imp 474 80
all 475
imp 476 80
imp 477 80
imp 471 478
imp 479 80
imp 480 80
imp 465 481
imp 482 80
imp 483 80
imp 336 484
imp 485 80
imp 486 80
all 487
imp 488 80
imp 489 80
all 490
imp 491 80
* 150 1
= 5 493
imp 494 80
imp 492 495
imp 496 80
imp 497 80
all 498
imp 499 80
imp 457 500
all 501
all 502
= 203 467
imp 504 80
all 505
imp 506 80
+ 472 118
= 17 508
imp 509 80
all 510
imp 511 80
imp 512 80
imp 507 513
imp 514 80
imp 515 80
imp 465 516
imp 517 80
imp 518 80
imp 336 519
imp 520 80
imp 521 80
all 522
imp 523 80
imp 524 80
all 525
imp 526 80
imp 492 95
imp 527 528
all 529
all 530
all 531
= 203 103
imp 533 80
all 534
imp 535 80
= 392 17
imp 537 80
all 538
imp 539 80
s 137
+ 541 1
= 542 139
imp 543 80
all 544
imp 545 80
imp 99 546
imp 540 547
imp 536 548
all 549
all 550
all 551
all 552
= 392 5
imp 554 80
all 555
imp 556 80
= 392 66
imp 558 80
all 559
imp 560 80
imp 557 561
imp 540 562
all 563
all 564
= 151 421
imp 566 80
all 567
imp 568 80
imp 569 360
all 570
all 571
s 210
= 364 573
imp 574 80
all 575
imp 576 80
* 1 573
+ 578 103
= 17 579
imp 580 80
all 581
imp 582 80
imp 583 80
imp 577 584
imp 585 80
imp 586 80
imp 572 587
imp 588 80
imp 589 80
imp 336 590
imp 591 80
imp 592 80
all 593
imp 594 80
imp 595 80
all 596
imp 597 80
imp 598 557
all 599
all 600
= 7 341
imp 602 80
all 603
imp 604 80
imp 598 605
imp 540 606
all 607
all 608
v n8
+ 421 610
= 151 611
imp 612 80
all 613
imp 614 80
imp 615 360
all 616
all 617
+ 118 421
s 619
* 620 5
s 621
= 364 622
imp 623 80
all 624
imp 625 80
* 1 622
+ 627 103
= 17 628
imp 629 80
all 630
imp 631 80
imp 632 80
imp 626 633
imp 634 80
imp 635 80
imp 618 636
imp 637 80
imp 638 80
imp 336 639
imp 640 80
imp 641 80
all 642
imp 643 80
imp 644 80
all 645
imp 646 80
+ 17 103
+ 648 1
= 649 5
imp 650 80
all 651
imp 652 80
imp 647 653
all 654
+ 422 610
= 151 656
imp 657 80
all 658
imp 659 80
imp 660 360
all 661
all 662
+ 202 421
s 664
* 665 5
s 666
= 364 667
imp 668 80
all 669
imp 670 80
* 1 667
+ 672 103
= 17 673
imp 674 80
all 675
imp 676 80
imp 677 80
imp 671 678
imp 679 80
imp 680 80
imp 663 681
imp 682 80
imp 683 80
imp 336 684
imp 685 80
imp 686 80
all 687
imp 688 80
imp 689 80
all 690
imp 691 80
+ 150 103
+ 693 1
= 694 5
imp 695 80
all 696
imp 697 80
imp 692 698
all 699
imp 655 700
all 701
+ 0 458
= 151 703
imp 704 80
all 705
imp 706 80
imp 707 360
all 708
all 709
+ 0 204
s 711
* 712 5
s 713
= 364 714
imp 715 80
all 716
imp 717 80
* 1 714
+ 719 103
= 17 720
imp 721 80
all 722
imp 723 80
imp 724 80
imp 718 725
imp 726 80
imp 727 80
imp 710 728
imp 729 80
imp 730 80
imp 336 731
imp 732 80
imp 733 80
all 734
imp 735 80
imp 736 80
all 737
imp 738 80
+ 0 17
+ 740 1
= 741 5
imp 742 80
all 743
imp 744 80
imp 739 745
all 746
ind 655
+ 0 5
= 749 1
= 740 1
+ 0 103
+ 752 1
= 753 5
imp 754 80
all 755
imp 756 80
imp 751 757
hyp
spec 101 749 759
spec 758 1 760
= 151 610
imp 762 80
all 763
imp 764 80
imp 765 360
all 766
all 767
+ 205 1
* 422 5
s 770
= 769 771
imp 772 80
all 773
imp 774 80
* 1 771
+ 776 204
= 17 777
imp 778 80
all 779
imp 780 80
imp 781 80
imp 775 782
imp 783 80
imp 784 80
imp 768 785
imp 786 80
imp 787 80
imp 336 788
imp 789 80
imp 790 80
all 791
imp 792 80
imp 793 80
all 794
imp 795 80
= 364 771
imp 797 80
all 798
imp 799 80
+ 776 103
= 17 801
imp 802 80
all 803
imp 804 80
imp 805 80
imp 800 806
imp 807 80
imp 808 80
imp 768 809
imp 810 80
imp 811 80
imp 336 812
imp 813 80
imp 814 80
all 815
imp 816 80
imp 817 80
all 818
imp 819 80
= 17 1
imp 820 821
imp 796 822
v n9
= 151 824
imp 825 80
all 826
imp 827 80
imp 828 360
all 829
all 830
s 458
* 832 5
s 833
= 203 834
imp 835 80
all 836
imp 837 80
* 1 834
+ 839 118
= 17 840
imp 841 80
all 842
imp 843 80
imp 844 80
imp 838 845
imp 846 80
imp 847 80
imp 831 848
imp 849 80
imp 850 80
imp 336 851
imp 852 80
imp 853 80
all 854
imp 855 80
imp 856 80
all 857
imp 858 80
= 364 834
imp 860 80
all 861
imp 862 80
+ 839 103
= 17 864
imp 865 80
all 866
imp 867 80
imp 868 80
imp 863 869
imp 870 80
imp 871 80
imp 831 872
imp 873 80
imp 874 80
imp 336 875
imp 876 80
imp 877 80
all 878
imp 879 80
imp 880 80
all 881
imp 882 80
imp 883 95
imp 859 884
all 885
spec 531 17 759
spec 886 5 887
spec 823 1 888
mp 527 889 759
= 151 204
imp 891 80
all 892
imp 893 80
imp 894 360
all 895
all 896
* 225 5
s 898
= 203 899
imp 900 80
all 901
imp 902 80
* 1 899
+ 904 118
= 17 905
imp 906 80
all 907
imp 908 80
imp 909 80
imp 903 910
imp 911 80
imp 912 80
imp 897 913
imp 914 80
imp 915 80
imp 336 916
imp 917 80
imp 918 80
all 919
imp 920 80
imp 921 80
all 922
imp 923 80
spec 3 17 759
subst 924 740 17 925 759
mp 492 890 926
spec 3 5 759
subst 751 5 1 927 928
mp 750 761 929
intro 930
gen 931
mp 747 748 932
+ 458 824
= 151 934
imp 935 80
all 936
imp 937 80
imp 938 360
all 939
all 940
+ 204 458
s 942
* 943 5
s 944
= 364 945
imp 946 80
all 947
imp 948 80
* 1 945
+ 950 103
= 17 951
imp 952 80
all 953
imp 954 80
imp 955 80
imp 949 956
imp 957 80
imp 958 80
imp 941 959
imp 960 80
imp 961 80
imp 336 962
imp 963 80
imp 964 80
all 965
imp 966 80
imp 967 80
all 968
imp 969 80
+ 17 118
s 971
* 972 1
= 5 973
imp 974 80
imp 970 975
imp 976 80
imp 977 80
all 978
s 611
= 151 980
imp 981 80
all 982
imp 983 80
imp 984 360
all 985
all 986
s 620
* 988 5
s 989
= 364 990
imp 991 80
all 992
imp 993 80
* 1 990
+ 995 103
= 17 996
imp 997 80
all 998
imp 999 80
imp 1000 80
imp 994 1001
imp 1002 80
imp 1003 80
imp 987 1004
imp 1005 80
imp 1006 80
imp 336 1007
imp 1008 80
imp 1009 80
all 1010
imp 1011 80
imp 1012 80
all 1013
imp 1014 80
s 934
= 151 1016
imp 1017 80
all 1018
imp 1019 80
imp 1020 360
all 1021
all 1022
s 943
* 1024 5
s 1025
= 364 1026
imp 1027 80
all 1028
imp 1029 80
* 1 1026
+ 1031 103
= 17 1032
imp 1033 80
all 1034
imp 1035 80
imp 1036 80
imp 1030 1037
imp 1038 80
imp 1039 80
imp 1023 1040
imp 1041 80
imp 1042 80
imp 336 1043
imp 1044 80
imp 1045 80
all 1046
imp 1047 80
imp 1048 80
all 1049
imp 1050 80
v n10
+ 610 1052
= 151 1053
imp 1054 80
all 1055
imp 1056 80
imp 1057 360
all 1058
all 1059
* 980 5
s 1061
= 364 1062
imp 1063 80
all 1064
imp 1065 80
* 1 1062
+ 1067 103
= 17 1068
imp 1069 80
all 1070
imp 1071 80
imp 1072 80
imp 1066 1073
imp 1074 80
imp 1075 80
imp 1060 1076
imp 1077 80
imp 1078 80
imp 336 1079
imp 1080 80
imp 1081 80
all 1082
imp 1083 80
imp 1084 80
all 1085
imp 1086 80
+ 103 204
s 1088
* 1089 1
= 5 1090
imp 1091 80
imp 1087 1092
imp 1093 80
imp 1094 80
all 1095
imp 1096 80
imp 1051 1097
+ 5 103
spec 502 1099 759
spec 1098 1 1100
+ 6 103
s 1099
+ 150 118
= 1104 1
+ 51 1099
= 1 972
= 972 1
+ 1099 51
+ 971 51
= 1110 1
+ 51 103
+ 5 1112
+ 17 392
+ 51 25
= 1114 1115
+ 103 8
+ 5 104
= 1117 1118
all 1119
spec 34 5 759
spec 1120 51 1121
spec 1116 103 1122
+ 103 51
+ 5 1124
+ 118 51
+ 17 1126
= 1127 25
+ 1 118
= 119 1129
spec 15 103 759
spec 1130 51 1131
refl 1125
law 1133
subst 1128 1124 1112 1132 1134
+ 971 1
+ 17 119
= 1136 1137
+ 126 1
= 1139 1117
all 1140
spec 23 5 759
spec 1141 103 1142
spec 1138 51 1143
subst 1111 1125 1113 1135 1144
subst 1111 1113 1106 1123 1145
= 1 1110
+ 1099 0
s 1148
+ 971 0
s 1150
= 1151 167
add0 1099
law 1153
refl 1149
law 1155
subst 1152 1148 1099 1154 1156
addS 1099 0
law 1158
subst 1111 1149 1103 1157 1159
refl 1109
law 1161
subst 1147 1109 1103 1160 1162
subst 1108 1109 1106 1146 1163
refl 1103
law 1165
subst 1107 1103 1106 1164 1166
+ 51 5
+ 1168 103
+ 51 17
+ 1170 1
= 1171 1115
+ 1168 1
+ 51 8
= 1173 1174
all 1175
spec 23 51 759
spec 1176 5 1177
spec 1172 103 1178
= 1104 1129
= 150 1
+ 5 51
= 25 42
spec 15 5 759
spec 1183 51 1184
+ 17 51
= 1 1186
= 1186 1
+ 5 0
s 1189
+ 17 0
s 1191
= 1192 167
add0 5
law 1194
refl 1190
law 1196
subst 1193 1189 5 1195 1197
addS 5 0
law 1199
subst 1188 1190 6 1198 1200
refl 1182
law 1202
subst 1187 1182 6 1201 1203
subst 1181 1182 1168 1185 1204
refl 1102
law 1206
subst 1180 6 1168 1205 1207
subst 1105 1169 1106 1179 1208
subst 1105 1106 1103 1167 1209
subst 924 1102 1103 1210 759
mp 1015 1101 1211
+ 225 118
+ 1213 1
= 1214 17
imp 1215 80
all 1216
imp 1217 80
+ 103 118
s 1219
+ 1220 1
= 1221 17
imp 1222 80
all 1223
imp 1224 80
= 1214 1220
imp 1226 80
all 1227
imp 1228 80
+ 202 204
+ 1230 1
+ 118 204
s 1232
= 1231 1233
imp 1234 80
all 1235
imp 1236 80
+ 1233 1
= 1238 5
imp 1239 80
all 1240
imp 1241 80
= 1231 5
imp 1243 80
all 1244
imp 1245 80
imp 1242 1246
imp 1237 1247
+ 205 421
+ 1249 1
= 1250 17
imp 1251 80
all 1252
imp 1253 80
= 1250 5
imp 1255 80
all 1256
imp 1257 80
imp 99 1258
imp 1254 1259
all 1260
s 648
spec 116 693 759
spec 1261 1262 1263
spec 1248 5 1264
= 693 1262
= 1213 1
imp 1267 1246
spec 101 693 759
spec 1268 1262 1269
+ 51 648
= 1 1220
= 1220 1
+ 648 51
+ 1219 51
= 1275 1
+ 17 1112
+ 103 392
+ 51 104
= 1278 1279
+ 118 8
+ 5 119
= 1281 1282
all 1283
spec 34 17 759
spec 1284 51 1285
spec 1280 103 1286
+ 17 1124
+ 103 1126
= 1289 104
refl 1288
law 1291
subst 1290 1124 1112 1132 1292
+ 1219 1
+ 103 119
= 1294 1295
+ 118 5
+ 1297 1
= 1298 1281
all 1299
spec 23 17 759
spec 1300 103 1301
spec 1296 51 1302
subst 1276 1288 1277 1293 1303
subst 1276 1277 1271 1287 1304
= 1 1275
+ 648 0
s 1307
+ 1219 0
s 1309
= 1310 167
add0 648
law 1312
refl 1308
law 1314
subst 1311 1307 648 1313 1315
addS 648 0
law 1317
subst 1276 1308 1262 1316 1318
refl 1274
law 1320
subst 1306 1274 1262 1319 1321
subst 1273 1274 1271 1305 1322
refl 1262
law 1324
subst 1272 1262 1271 1323 1325
+ 1170 103
+ 1112 1
= 1328 1279
spec 1176 17 1177
spec 1329 103 1330
= 1213 1129
= 225 1
+ 1 103
= 104 1334
spec 15 17 759
spec 1335 51 1336
= 1 1124
= 1124 1
+ 103 0
s 1340
= 1341 167
add0 17
law 1343
refl 1192
law 1345
subst 1342 1191 17 1344 1346
addS 17 0
law 1348
subst 1339 1192 150 1347 1349
refl 1186
law 1351
subst 1338 1186 150 1350 1352
subst 1333 1186 1170 1337 1353
refl 693
law 1355
subst 1332 150 1170 1354 1356
subst 1267 1327 1271 1331 1357
subst 1267 1271 1262 1326 1358
mp 1266 1270 1359
mp 1229 1265 1360
* 1089 5
+ 1362 1
= 1363 17
imp 1364 80
all 1365
imp 1366 80
= 1221 1362
imp 1368 80
all 1369
imp 1370 80
* 620 17
= 1238 1372
imp 1373 80
all 1374
imp 1375 80
+ 1372 1
= 1377 5
imp 1378 80
all 1379
imp 1380 80
imp 1381 1242
imp 1376 1382
+ 204 421
s 1384
+ 1385 1
= 1386 17
imp 1387 80
all 1388
imp 1389 80
= 1386 5
imp 1391 80
all 1392
imp 1393 80
imp 99 1394
imp 1390 1395
all 1396
spec 116 1262 759
spec 1397 973 1398
spec 1383 5 1399
= 7 1362
imp 1401 80
all 1402
imp 1403 80
= 1221 6
imp 1405 80
all 1406
imp 1407 80
= 1238 150
imp 1409 80
all 1410
imp 1411 80
imp 186 1242
imp 1412 1413
spec 1397 167 1398
spec 1414 973 1415
= 1294 5
imp 1417 80
all 1418
imp 1419 80
+ 1232 1
= 1421 5
imp 1422 80
all 1423
imp 1424 80
= 1238 6
imp 1426 80
all 1427
imp 1428 80
imp 1425 1429
spec 157 648 759
spec 1430 1 1431
imp 1087 1425
spec 1433 1 759
mp 970 1434 759
mp 1420 1432 1435
mp 1408 1416 1436
= 392 1088
imp 1438 80
all 1439
imp 1440 80
= 392 619
imp 1442 80
all 1443
imp 1444 80
= 7 621
imp 1446 80
all 1447
imp 1448 80
imp 1087 1449
imp 1445 1450
spec 608 971 759
spec 1451 1 1452
+ 204 1
= 1454 1088
imp 1455 80
all 1456
imp 1457 80
= 392 204
imp 1459 80
all 1460
imp 1461 80
= 392 421
imp 1463 80
all 1464
imp 1465 80
+ 421 1
= 1467 5
imp 1468 80
all 1469
imp 1470 80
imp 1471 557
imp 1466 1472
imp 99 557
imp 540 1474
all 1475
spec 116 51 759
spec 1476 118 1477
spec 1473 971 1478
mp 1462 1479 759
= 124 971
spec 1456 17 759
+ 1 204
= 1454 1483
spec 15 118 759
spec 1484 17 1485
mp 1481 1482 1486
intro 1487
mp 1458 1480 1488
mp 1441 1453 1489
mp 970 1490 759
mp 1404 1437 1491
mp 1371 1400 1492
= 973 5
= 1362 1
imp 1495 1381
spec 101 973 759
spec 1496 5 1497
= 1 17
refl 5
law 1500
subst 1499 5 973 759 1501
mp 1494 1498 1502
mp 1367 1493 1503
mp 1225 1361 1504
intro 1505
mp 974 759 759
intro 1507
intro 1508
mp 976 759 1509
intro 1510
dne 1511
mp 974 1506 1512
intro 1513
mp 970 759 759
intro 1515
intro 1516
mp 976 759 1517
intro 1518
dne 1519
mp 970 1514 1520
intro 1521
mp 977 1522 759
mp 1218 759 1523
intro 1524
gen 1525
mp 979 1212 1526
intro 1527
dne 1528
intro 1529
gen 1530
intro 1531
gen 1532
mp 702 933 1533
intro 1534
intro 1535
gen 1536
gen 1537
intro 1538
* 225 17
= 7 1540
imp 1541 80
all 1542
imp 1543 80
spec 53 1 759
= 321 150
imp 1546 80
all 1547
imp 1548 80
= 321 225
imp 1550 80
all 1551
imp 1552 80
* 51 17
s 1554
+ 1555 1
= 1556 898
imp 1557 80
all 1558
imp 1559 80
imp 99 1560
imp 540 1561
imp 1553 1562
= 321 202
imp 1564 80
all 1565
imp 1566 80
= 1556 210
imp 1568 80
all 1569
imp 1570 80
imp 99 1571
imp 540 1572
imp 1567 1573
all 1574
= 321 103
imp 1576 80
all 1577
imp 1578 80
= 1556 139
imp 1580 80
all 1581
imp 1582 80
imp 99 1583
imp 540 1584
imp 1579 1585
all 1586
all 1587
spec 552 51 759
spec 1588 6 1589
spec 1575 1 1590
spec 1563 1 1591
= 321 6
imp 1593 80
all 1594
imp 1595 80
imp 557 1596
spec 157 51 759
spec 1597 5 1598
mp 540 1599 759
mp 1549 1592 1600
imp 492 557
spec 600 5 759
spec 1602 1 1603
mp 598 1604 759
mp 557 1601 1605
spec 83 1 759
mp 83 1606 1607
subst 1544 52 1 1545 1608
intro 1609
intro 1610
gen 1611
gen 1612
mp 609 1539 1613
intro 1614
imp 457 557
all 1616
imp 600 1617
all 1618
imp 388 557
all 1620
ind 600
= 1 5
spec 390 1 759
mp 388 1624 759
refl 1
law 1626
subst 1623 1 51 1625 1627
spec 396 0 759
subst 557 51 1 1628 1629
intro 1630
gen 1631
mp 1621 1622 1632
= 151 832
imp 1634 80
all 1635
imp 1636 80
imp 1637 360
all 1638
all 1639
s 205
* 1641 5
s 1642
= 364 1643
imp 1644 80
all 1645
imp 1646 80
* 1 1643
+ 1648 103
= 17 1649
imp 1650 80
all 1651
imp 1652 80
imp 1653 80
imp 1647 1654
imp 1655 80
imp 1656 80
imp 1640 1657
imp 1658 80
imp 1659 80
imp 336 1660
imp 1661 80
imp 1662 80
all 1663
imp 1664 80
imp 1665 80
all 1666
imp 1667 80
= 5 230
imp 1669 80
imp 820 1670
imp 1671 80
imp 1672 80
all 1673
imp 1674 80
imp 1668 1675
spec 502 5 759
spec 1676 1 1677
mp 457 1678 759
subst 1499 5 493 759 1501
= 392 225
imp 1681 80
all 1682
imp 1683 80
= 392 202
imp 1685 80
all 1686
imp 1687 80
= 392 210
imp 1689 80
all 1690
imp 1691 80
imp 557 1692
imp 1688 1693
spec 564 150 759
spec 1694 1 1695
spec 396 17 759
mp 1684 1696 1697
imp 820 557
spec 1699 1 759
mp 492 1700 759
mp 557 1698 1701
subst 557 493 5 1680 1702
intro 1703
mp 494 759 759
intro 1705
intro 1706
mp 496 759 1707
intro 1708
dne 1709
mp 494 1704 1710
intro 1711
mp 492 759 759
intro 1713
intro 1714
mp 496 759 1715
intro 1716
dne 1717
mp 492 1712 1718
intro 1719
mp 497 1720 759
mp 540 759 1721
intro 1722
gen 1723
mp 499 1679 1724
intro 1725
dne 1726
intro 1727
gen 1728
intro 1729
gen 1730
mp 1619 1633 1731
mp 601 1615 1732
intro 1733
* 51 51
+ 1735 1
= 1736 66
imp 1737 80
all 1738
imp 1739 80
= 392 1735
imp 1741 80
all 1742
imp 1743 80
= 1736 5
imp 1745 80
all 1746
imp 1747 80
imp 1748 557
imp 1744 1749
spec 1476 1735 1477
spec 1750 56 1751
= 51 1735
= 51 1
imp 1754 557
spec 101 51 759
spec 1755 1735 1756
= 1 1735
spec 53 51 759
refl 1735
law 1760
subst 1758 1735 51 1759 1761
mp 1753 1757 1762
mp 1744 1752 1763
= 392 103
imp 1765 80
all 1766
imp 1767 80
= 1736 139
imp 1769 80
all 1770
imp 1771 80
imp 557 1772
imp 1768 1773
= 392 118
imp 1775 80
all 1776
imp 1777 80
+ 1554 1
* 118 5
= 1779 1780
imp 1781 80
all 1782
imp 1783 80
imp 99 1784
imp 1778 1785
all 1786
= 1779 139
imp 1788 80
all 1789
imp 1790 80
imp 99 1791
imp 1768 1792
all 1793
all 1794
spec 148 51 759
spec 1795 5 1796
spec 1787 51 1797
spec 1774 1 1798
mp 540 1799 759
mp 557 1800 759
mp 1740 1764 1801
intro 1802
intro 1803
gen 1804
gen 1805
mp 565 1734 1806
intro 1807
* 202 17
+ 1809 1
= 1810 139
imp 1811 80
all 1812
imp 1813 80
= 542 1809
imp 1815 80
all 1816
imp 1817 80
* 204 103
s 1819
+ 1820 1
* 205 103
= 1821 1822
imp 1823 80
all 1824
imp 1825 80
+ 1822 1
= 1827 5
imp 1828 80
all 1829
imp 1830 80
= 1821 5
imp 1832 80
all 1833
imp 1834 80
imp 1831 1835
imp 1826 1836
* 421 118
s 1838
+ 1839 1
= 1840 17
imp 1841 80
all 1842
imp 1843 80
= 1840 5
imp 1845 80
all 1846
imp 1847 80
imp 99 1848
imp 1844 1849
all 1850
s 139
spec 116 1852 759
spec 1851 898 1853
spec 1837 67 1854
+ 137 51
+ 1856 1
= 1857 1809
imp 1858 80
all 1859
imp 1860 80
= 542 1856
imp 1862 80
all 1863
imp 1864 80
+ 1819 51
= 1821 1866
imp 1867 80
all 1868
imp 1869 80
+ 1866 1
= 1871 5
imp 1872 80
all 1873
imp 1874 80
imp 1875 1835
imp 1870 1876
+ 139 51
spec 1851 1878 1853
spec 1877 898 1879
= 1852 1878
= 541 1
imp 1882 1835
spec 101 1852 759
spec 1883 1878 1884
* 5 103
+ 51 1886
= 1 1856
= 1856 1
+ 1886 51
* 17 118
+ 1891 1
+ 1 1891
= 1892 1893
spec 15 1886 759
spec 1894 51 1895
+ 1 51
= 1856 1897
* 118 1
* 1 118
= 1899 1900
spec 63 103 759
spec 1901 5 1902
refl 1878
law 1904
subst 1898 139 1886 1903 1905
subst 1889 1890 1887 1896 1906
subst 1888 1878 1887 1907 1905
s 1886
+ 1891 51
= 1 1910
= 1910 1
+ 1886 0
s 1913
+ 1891 0
s 1915
= 1916 167
add0 1886
law 1918
refl 1914
law 1920
subst 1917 1913 1886 1919 1921
addS 1886 0
law 1923
subst 1912 1914 1909 1922 1924
refl 1890
law 1926
subst 1911 1890 1909 1925 1927
= 541 167
refl 1852
law 1930
subst 1929 139 1886 1903 1931
subst 1882 1909 1890 1928 1932
subst 1882 1890 1887 1896 1933
subst 1882 1887 1878 1908 1934
mp 1881 1885 1935
mp 1865 1880 1936
+ 137 17
+ 1938 1
= 1939 1809
imp 1940 80
all 1941
imp 1942 80
= 1857 1938
imp 1944 80
all 1945
imp 1946 80
+ 1819 103
= 1871 1948
imp 1949 80
all 1950
imp 1951 80
+ 1948 1
= 1953 5
imp 1954 80
all 1955
imp 1956 80
imp 1957 1875
imp 1952 1958
+ 1838 51
+ 1960 1
= 1961 17
imp 1962 80
all 1963
imp 1964 80
= 1961 5
imp 1966 80
all 1967
imp 1968 80
imp 99 1969
imp 1965 1970
all 1971
+ 139 5
spec 116 1878 759
spec 1972 1973 1974
spec 1959 898 1975
= 138 137
imp 1977 80
all 1978
imp 1979 80
+ 1819 1
= 1981 1819
imp 1982 80
all 1983
imp 1984 80
+ 1819 5
= 1871 1986
imp 1987 80
all 1988
imp 1989 80
imp 557 1990
imp 1985 1991
+ 1838 1
= 1993 1838
imp 1994 80
all 1995
imp 1996 80
+ 1838 17
+ 1998 1
+ 1838 5
= 1999 2000
imp 2001 80
all 2002
imp 2003 80
imp 99 2004
imp 1997 2005
all 2006
* 458 204
+ 2008 1
= 2009 103
imp 2010 80
all 2011
imp 2012 80
+ 2008 17
+ 2014 1
= 2015 126
imp 2016 80
all 2017
imp 2018 80
imp 99 2019
imp 2013 2020
all 2021
all 2022
spec 135 139 759
spec 2023 139 2024
spec 2007 51 2025
spec 1992 5 2026
spec 83 139 759
mp 1980 2027 2028
mp 540 2029 759
mp 1947 1976 2030
= 1973 898
= 1938 1
imp 2033 1957
spec 101 1973 759
spec 2034 898 2035
+ 5 1886
= 1 1809
= 1809 1
* 1112 5
+ 51 118
* 2041 17
= 2042 1
+ 322 139
+ 1554 137
= 2045 1
+ 5 139
+ 17 137
= 2048 25
refl 2047
law 2050
subst 2049 139 1886 1903 2051
+ 1 137
= 2045 2053
spec 53 5 759
refl 2044
law 2056
subst 2054 322 5 2055 2057
subst 2046 2047 2037 2052 2058
* 2041 1
+ 52 1899
= 2060 2061
* 1168 1
+ 52 56
= 2063 2064
all 2065
spec 77 51 759
spec 2066 103 2067
spec 2062 5 2068
subst 2043 2044 2037 2059 2069
* 1 17
= 1809 2071
= 202 1
= 1 1126
= 1126 1
+ 118 0
s 2076
= 2077 167
add0 103
law 2079
refl 1341
law 2081
subst 2078 1340 103 2080 2082
addS 103 0
law 2084
subst 2075 1341 225 2083 2085
refl 1124
law 2087
subst 2074 1124 225 2086 2088
subst 2073 1124 1112 1132 2089
refl 898
law 2091
subst 2072 225 1112 2090 2092
subst 2039 2040 2037 2070 2093
subst 2038 898 2037 2094 2092
+ 1886 5
spec 1894 5 1895
= 1938 42
refl 1973
law 2099
subst 2098 139 1886 1903 2100
subst 2033 2096 2037 2097 2101
subst 2033 2037 898 2095 2102
mp 2032 2036 2103
mp 1943 2031 2104
mp 1861 1937 2105
mp 1818 1855 2106
= 769 118
imp 2108 80
all 2109
imp 2110 80
= 1827 1780
imp 2112 80
all 2113
imp 2114 80
imp 112 2115
imp 2111 2116
+ 422 1
= 2118 204
imp 2119 80
all 2120
imp 2121 80
* 422 17
+ 2123 1
* 204 5
= 2124 2125
imp 2126 80
all 2127
imp 2128 80
imp 99 2129
imp 2122 2130
all 2131
+ 832 1
= 2133 103
imp 2134 80
all 2135
imp 2136 80
* 832 17
+ 2138 1
= 2139 139
imp 2140 80
all 2141
imp 2142 80
imp 99 2143
imp 2137 2144
all 2145
all 2146
spec 148 225 759
spec 2147 17 2148
spec 2132 5 2149
spec 2117 1 2150
mp 536 2151 759
mp 99 2152 759
mp 1814 2107 2153
intro 2154
intro 2155
intro 2156
gen 2157
gen 2158
gen 2159
gen 2160
mp 553 1808 2161
intro 2162
= 203 1643
imp 2164 80
all 2165
imp 2166 80
+ 1648 118
= 17 2168
imp 2169 80
all 2170
imp 2171 80
imp 2172 80
imp 2167 2173
imp 2174 80
imp 2175 80
imp 1640 2176
imp 2177 80
imp 2178 80
imp 336 2179
imp 2180 80
imp 2181 80
all 2182
imp 2183 80
imp 2184 80
all 2185
imp 2186 80
imp 1668 95
imp 2187 2188
all 2189
all 2190
imp 531 2191
all 2192
= 203 323
imp 2194 80
all 2195
imp 2196 80
+ 328 118
= 17 2198
imp 2199 80
all 2200
imp 2201 80
imp 2202 80
imp 2197 2203
imp 2204 80
imp 2205 80
imp 363 2206
imp 2207 80
imp 2208 80
imp 336 2209
imp 2210 80
imp 2211 80
all 2212
imp 2213 80
imp 2214 80
all 2215
imp 2216 80
imp 388 95
imp 2217 2218
all 2219
all 2220
ind 531
spec 390 5 759
mp 2217 2223 759
subst 821 51 1 1628 2224
intro 2225
intro 2226
gen 2227
gen 2228
mp 2221 2222 2229
= 17 230
imp 2231 80
imp 820 2232
imp 2233 80
imp 2234 80
all 2235
s 610
= 151 2237
imp 2238 80
all 2239
imp 2240 80
imp 2241 360
all 2242
all 2243
s 422
* 2245 5
s 2246
= 364 2247
imp 2248 80
all 2249
imp 2250 80
* 1 2247
+ 2252 103
= 17 2253
imp 2254 80
all 2255
imp 2256 80
imp 2257 80
imp 2251 2258
imp 2259 80
imp 2260 80
imp 2244 2261
imp 2262 80
imp 2263 80
imp 336 2264
imp 2265 80
imp 2266 80
all 2267
imp 2268 80
imp 2269 80
all 2270
imp 2271 80
= 5 213
imp 2273 80
imp 883 2274
imp 2275 80
imp 2276 80
all 2277
imp 2278 80
imp 2272 2279
spec 502 17 759
spec 2280 5 2281
mp 2187 2282 759
= 17 213
imp 2284 80
imp 883 2285
imp 2286 80
imp 2287 80
all 2288
= 203 2247
imp 2290 80
all 2291
imp 2292 80
+ 2252 118
= 17 2294
imp 2295 80
all 2296
imp 2297 80
imp 2298 80
imp 2293 2299
imp 2300 80
imp 2301 80
imp 2244 2302
imp 2303 80
imp 2304 80
imp 336 2305
imp 2306 80
imp 2307 80
all 2308
imp 2309 80
imp 2310 80
all 2311
imp 2312 80
s 824
= 151 2314
imp 2315 80
all 2316
imp 2317 80
imp 2318 360
all 2319
all 2320
s 832
* 2322 5
s 2323
= 364 2324
imp 2325 80
all 2326
imp 2327 80
* 1 2324
+ 2329 103
= 17 2330
imp 2331 80
all 2332
imp 2333 80
imp 2334 80
imp 2328 2335
imp 2336 80
imp 2337 80
imp 2321 2338
imp 2339 80
imp 2340 80
imp 336 2341
imp 2342 80
imp 2343 80
all 2344
imp 2345 80
imp 2346 80
all 2347
imp 2348 80
= 151 1052
imp 2350 80
all 2351
imp 2352 80
imp 2353 360
all 2354
all 2355
* 2237 5
s 2357
= 364 2358
imp 2359 80
all 2360
imp 2361 80
* 1 2358
+ 2363 103
= 17 2364
imp 2365 80
all 2366
imp 2367 80
imp 2368 80
imp 2362 2369
imp 2370 80
imp 2371 80
imp 2356 2372
imp 2373 80
imp 2374 80
imp 336 2375
imp 2376 80
imp 2377 80
all 2378
imp 2379 80
imp 2380 80
all 2381
imp 2382 80
* 205 1
= 5 2384
imp 2385 80
imp 2383 2386
imp 2387 80
imp 2388 80
all 2389
imp 2390 80
imp 2349 2391
spec 502 103 759
spec 2392 5 2393
mp 2313 2394 759
= 103 17
= 118 1
* 205 17
= 2398 1
= 1 103
mp 2284 759 759
intro 2401
intro 2402
mp 2286 759 2403
intro 2404
dne 2405
refl 17
law 2407
subst 2400 17 213 2406 2408
= 2398 2384
= 769 2358
imp 2411 80
all 2412
imp 2413 80
+ 2363 204
= 17 2415
imp 2416 80
all 2417
imp 2418 80
imp 2419 80
imp 2414 2420
imp 2421 80
imp 2422 80
imp 2356 2423
imp 2424 80
imp 2425 80
imp 336 2426
imp 2427 80
imp 2428 80
all 2429
imp 2430 80
imp 2431 80
all 2432
imp 2433 80
imp 2383 821
imp 2434 2435
v n11
= 151 2437
imp 2438 80
all 2439
imp 2440 80
imp 2441 360
all 2442
all 2443
* 2314 5
s 2445
= 203 2446
imp 2447 80
all 2448
imp 2449 80
* 1 2446
+ 2451 118
= 17 2452
imp 2453 80
all 2454
imp 2455 80
imp 2456 80
imp 2450 2457
imp 2458 80
imp 2459 80
imp 2444 2460
imp 2461 80
imp 2462 80
imp 336 2463
imp 2464 80
imp 2465 80
all 2466
imp 2467 80
imp 2468 80
all 2469
imp 2470 80
= 364 2446
imp 2472 80
all 2473
imp 2474 80
+ 2451 103
= 17 2476
imp 2477 80
all 2478
imp 2479 80
imp 2480 80
imp 2475 2481
imp 2482 80
imp 2483 80
imp 2444 2484
imp 2485 80
imp 2486 80
imp 336 2487
imp 2488 80
imp 2489 80
all 2490
imp 2491 80
imp 2492 80
all 2493
imp 2494 80
imp 2495 95
imp 2471 2496
all 2497
spec 2498 5 759
spec 2436 1 2499
= 103 210
imp 2501 80
imp 859 2502
mp 859 759 759
intro 2504
intro 2505
mp 2503 759 2506
intro 2507
dne 2508
mp 859 2500 2509
mp 883 759 759
intro 2511
intro 2512
mp 2286 759 2513
intro 2514
dne 2515
mp 883 2510 2516
refl 210
law 2518
subst 2410 5 1 2517 2519
subst 2399 213 17 2409 2520
mp 2501 759 759
intro 2522
intro 2523
mp 2503 759 2524
intro 2525
dne 2526
subst 2397 210 17 2521 2527
mp 2396 759 2528
intro 2529
gen 2530
mp 2289 2395 2531
intro 2532
dne 2533
mp 37 759 2534
intro 2535
gen 2536
mp 2236 2283 2537
intro 2538
dne 2539
intro 2540
intro 2541
gen 2542
gen 2543
intro 2544
gen 2545
mp 2193 2230 2546
mp 532 2163 2547
intro 2548
imp 2236 80
= 103 213
imp 2551 80
imp 883 2552
imp 2553 80
imp 2554 80
all 2555
imp 2556 80
s 2398
= 7 2558
imp 2559 80
all 2560
imp 2561 80
* 1 2558
+ 2563 5
= 103 2564
imp 2565 80
all 2566
imp 2567 80
imp 2568 80
imp 2562 2569
imp 2570 80
imp 2571 80
all 2572
= 204 264
imp 2574 80
all 2575
imp 2576 80
imp 2577 80
imp 262 2578
imp 2579 80
imp 2580 80
all 2581
imp 2582 80
all 2583
spec 419 5 759
spec 2584 1 2585
spec 417 103 2586
= 118 2384
imp 2588 80
imp 2383 2589
imp 2590 80
imp 2591 80
all 2592
imp 2593 80
spec 2592 1 759
= 118 329
imp 2596 80
all 2597
imp 2598 80
imp 2599 80
imp 327 2600
imp 2601 80
= 421 264
imp 2603 80
all 2604
imp 2605 80
imp 2606 80
imp 262 2607
imp 2608 80
= 421 352
imp 2610 80
all 2611
imp 2612 80
imp 2613 80
imp 350 2614
imp 2615 80
imp 2609 2616
imp 765 2617
all 2618
all 2619
= 151 771
imp 2621 80
all 2622
imp 2623 80
+ 776 17
= 118 2625
imp 2626 80
all 2627
imp 2628 80
imp 2629 80
imp 2624 2630
imp 2631 80
imp 2632 80
imp 2620 2633
imp 2634 80
imp 2635 80
imp 2602 2636
imp 2637 80
imp 2638 80
all 2639
imp 2640 80
spec 881 17 759
= 321 1555
imp 2643 80
all 2644
imp 2645 80
* 1 1555
+ 2647 51
= 103 2648
imp 2649 80
all 2650
imp 2651 80
imp 2652 80
imp 2646 2653
imp 2654 80
* 150 118
s 2656
= 7 2657
imp 2658 80
all 2659
imp 2660 80
* 1 2657
+ 2662 5
= 204 2663
imp 2664 80
all 2665
imp 2666 80
imp 2667 80
imp 2661 2668
imp 2669 80
* 344 118
s 2671
= 343 2672
imp 2673 80
all 2674
imp 2675 80
* 1 2672
+ 2677 341
= 204 2678
imp 2679 80
all 2680
imp 2681 80
imp 2682 80
imp 2676 2683
imp 2684 80
imp 2670 2685
imp 462 2686
all 2687
all 2688
imp 2689 2572
imp 2690 80
imp 2691 80
imp 2655 2692
imp 2693 80
spec 2639 5 759
mp 2655 759 759
= 364 2237
imp 2697 80
all 2698
imp 2699 80
* 225 204
s 2701
= 7 2702
imp 2703 80
all 2704
imp 2705 80
* 1 2702
+ 2707 5
= 421 2708
imp 2709 80
all 2710
imp 2711 80
imp 2712 80
imp 2706 2713
imp 2714 80
+ 899 1
s 225
* 2717 204
s 2718
= 2716 2719
imp 2720 80
all 2721
imp 2722 80
* 1 2719
+ 2724 898
= 421 2725
imp 2726 80
all 2727
imp 2728 80
imp 2729 80
imp 2723 2730
imp 2731 80
imp 2715 2732
imp 2700 2733
* 150 421
s 2735
= 7 2736
imp 2737 80
all 2738
imp 2739 80
* 1 2736
+ 2741 5
= 458 2742
imp 2743 80
all 2744
imp 2745 80
imp 2746 80
imp 2740 2747
imp 2748 80
* 344 421
s 2750
= 343 2751
imp 2752 80
all 2753
imp 2754 80
* 1 2751
+ 2756 341
= 458 2757
imp 2758 80
all 2759
imp 2760 80
imp 2761 80
imp 2755 2762
imp 2763 80
imp 2749 2764
imp 2318 2765
all 2766
spec 2767 5 759
spec 2734 1 2768
+ 458 1
= 2770 832
imp 2771 80
all 2772
imp 2773 80
= 364 610
imp 2775 80
all 2776
imp 2777 80
+ 610 1
= 2779 5
imp 2780 80
all 2781
imp 2782 80
= 364 5
imp 2784 80
all 2785
imp 2786 80
imp 2783 2787
imp 2778 2788
= 203 17
imp 2790 80
all 2791
imp 2792 80
= 203 5
imp 2794 80
all 2795
imp 2796 80
imp 99 2797
imp 2793 2798
all 2799
spec 116 6 759
spec 2800 421 2801
spec 2789 422 2802
mp 462 2803 759
spec 93 421 759
mp 2774 2804 2805
mp 1637 2769 2806
mp 2670 2807 759
intro 2808
intro 2809
gen 2810
gen 2811
mp 2689 759 2812
mp 2571 2813 759
intro 2814
mp 2691 2696 2815
intro 2816
mp 2694 2695 2817
intro 2818
mp 2641 2642 2819
intro 2820
mp 883 759 2821
+ 467 1
* 1641 17
s 2824
= 2823 2825
imp 2826 80
all 2827
imp 2828 80
* 1 2825
+ 2830 466
= 103 2831
imp 2832 80
all 2833
imp 2834 80
imp 2835 80
imp 2829 2836
imp 2837 80
= 203 2825
imp 2839 80
all 2840
imp 2841 80
+ 2830 118
= 103 2843
imp 2844 80
all 2845
imp 2846 80
imp 2847 80
imp 2842 2848
imp 2849 80
* 2245 103
s 2851
= 769 2852
imp 2853 80
all 2854
imp 2855 80
* 1 2852
+ 2857 204
= 118 2858
imp 2859 80
all 2860
imp 2861 80
imp 2862 80
imp 2856 2863
imp 2864 80
= 7 2852
imp 2866 80
all 2867
imp 2868 80
+ 2857 5
= 118 2870
imp 2871 80
all 2872
imp 2873 80
imp 2874 80
imp 2869 2875
imp 2876 80
imp 2877 2397
imp 2865 2878
* 2322 118
s 2880
= 151 2881
imp 2882 80
all 2883
imp 2884 80
* 1 2881
+ 2886 17
= 204 2887
imp 2888 80
all 2889
imp 2890 80
imp 2891 80
imp 2885 2892
imp 2893 80
= 7 2881
imp 2895 80
all 2896
imp 2897 80
+ 2886 5
= 204 2899
imp 2900 80
all 2901
imp 2902 80
imp 2903 80
imp 2898 2904
imp 2905 80
imp 2906 95
imp 2894 2907
all 2908
= 151 2702
imp 2910 80
all 2911
imp 2912 80
+ 2707 17
= 421 2914
imp 2915 80
all 2916
imp 2917 80
imp 2918 80
imp 2913 2919
imp 2920 80
imp 2715 95
imp 2921 2922
all 2923
all 2924
= 458 293
imp 2926 80
all 2927
imp 2928 80
imp 2929 80
imp 291 2930
imp 2931 80
= 458 305
imp 2933 80
all 2934
imp 2935 80
imp 2936 80
imp 304 2937
imp 2938 80
imp 2939 95
imp 2932 2940
all 2941
all 2942
all 2943
spec 318 17 759
spec 2944 5 2945
spec 2925 202 2946
spec 2909 103 2947
spec 2879 213 2948
mp 2850 2949 759
= 769 205
imp 2951 80
all 2952
imp 2953 80
= 2118 422
imp 2955 80
all 2956
imp 2957 80
* 422 103
s 2959
= 7 2960
imp 2961 80
all 2962
imp 2963 80
* 1 2960
+ 2965 5
= 118 2966
imp 2967 80
all 2968
imp 2969 80
imp 2970 80
imp 2964 2971
imp 2972 80
+ 771 1
= 2974 2852
imp 2975 80
all 2976
imp 2977 80
+ 2857 770
= 118 2979
imp 2980 80
all 2981
imp 2982 80
imp 2983 80
imp 2978 2984
imp 2985 80
imp 2973 2986
imp 2958 2987
imp 1637 2686
all 2989
spec 2990 118 759
spec 2988 1 2991
spec 83 202 759
mp 2954 2992 2993
mp 2571 2994 759
mp 2838 2950 2995
mp 2551 2822 2996
intro 2997
mp 2554 2595 2998
intro 2999
mp 2594 759 3000
intro 3001
gen 3002
mp 2573 2587 3003
intro 3004
dne 3005
intro 3006
mp 445 759 759
intro 3008
intro 3009
mp 447 759 3010
intro 3011
dne 3012
mp 445 3007 3013
intro 3014
mp 429 759 759
intro 3016
intro 3017
mp 447 759 3018
intro 3019
dne 3020
mp 429 3015 3021
intro 3022
mp 448 759 759
intro 3024
intro 3025
mp 450 759 3026
intro 3027
dne 3028
mp 448 3023 3029
intro 3030
mp 336 759 759
intro 3032
intro 3033
mp 450 759 3034
intro 3035
dne 3036
mp 336 3031 3037
intro 3038
mp 451 3039 759
mp 2557 759 3040
intro 3041
gen 3042
mp 453 759 3043
intro 3044
dne 3045
mp 2550 759 3046
intro 3047
gen 3048
mp 456 759 3049
intro 3050
dne 3051
intro 3052
gen 3053
gen 3054
mp 503 2549 3055
intro 3056
imp 280 80
all 3058
* 287 1
+ 3060 5
= 3061 17
imp 3062 80
all 3063
imp 3064 80
imp 3065 80
imp 304 3066
imp 3067 80
imp 3068 80
all 3069
imp 3070 80
* 167 5
spec 408 3072 759
spec 3071 17 3073
imp 312 80
all 3075
imp 3076 80
spec 3075 1 759
= 3061 204
imp 3079 80
all 3080
imp 3081 80
imp 3082 80
imp 304 3083
imp 3084 80
imp 3085 312
* 150 204
s 3087
= 7 3088
imp 3089 80
all 3090
imp 3091 80
* 3088 1
+ 3093 5
= 3094 421
imp 3095 80
all 3096
imp 3097 80
imp 3098 80
imp 3092 3099
imp 3100 80
* 1 3088
+ 3102 5
= 421 3103
imp 3104 80
all 3105
imp 3106 80
imp 3107 80
imp 3092 3108
imp 3109 80
imp 3101 3110
all 3111
= 273 458
imp 3113 80
all 3114
imp 3115 80
imp 3116 80
imp 262 3117
imp 3118 80
= 458 264
imp 3120 80
all 3121
imp 3122 80
imp 3123 80
imp 262 3124
imp 3125 80
imp 3119 3126
all 3127
all 3128
spec 413 103 759
spec 3129 17 3130
spec 3112 5 3131
spec 3086 1 3132
mp 280 3133 759
mp 271 3078 3134
intro 3135
mp 3077 759 3136
intro 3137
gen 3138
mp 3059 3074 3139
intro 3140
dne 3141
gen 3142
gen 3143
gen 3144
mp 420 3057 3145
intro 3146
mp 262 759 759
intro 3148
intro 3149
mp 279 759 3150
intro 3151
dne 3152
mp 262 759 3153
mp 277 759 759
intro 3155
intro 3156
mp 279 759 3157
intro 3158
dne 3159
spec 295 1 759
= 204 1
* 287 5
+ 3163 17
= 3164 42
= 3060 292
spec 63 258 759
spec 3166 1 3167
refl 273
law 3169
subst 3165 272 263 3168 3170
= 1 3164
subst 3172 273 118 759 3170
subst 3162 273 264 3171 3173
mp 265 3161 3174
intro 3175
mp 297 759 3176
intro 3177
gen 3178
mp 276 3160 3179
intro 3180
dne 3181
mp 268 3154 3182
intro 3183
intro 3184
gen 3185
gen 3186
gen 3187
gen 3188
mp 414 3147 3189
intro 3190
= 243 150
imp 3192 80
all 3193
imp 3194 80
imp 3195 80
imp 242 3196
imp 3197 80
imp 3198 80
all 3199
imp 3200 80
imp 407 3201
all 3202
= 7 150
imp 3204 80
all 3205
imp 3206 80
+ 493 5
= 3208 0
imp 3209 80
all 3210
imp 3211 80
imp 3212 80
imp 3207 3213
imp 3214 80
imp 3215 80
all 3216
imp 3217 80
ind 407
+ 55 0
= 3220 0
imp 3221 80
all 3222
imp 3223 80
imp 3224 80
imp 396 3225
imp 3226 80
spec 3216 0 759
spec 396 1 759
mp 396 759 3229
* 167 0
+ 3231 0
= 3232 0
spec 3222 0 759
* 6 0
+ 3235 0
= 3236 1
mul0 167
law 3238
add0 3231
law 3240
subst 3237 3231 0 3239 3241
mp 3233 3234 3242
intro 3243
mp 3224 3230 3244
intro 3245
mp 3227 3228 3246
intro 3247
mp 3218 3219 3248
= 7 202
imp 3250 80
all 3251
imp 3252 80
+ 213 5
= 3254 225
imp 3255 80
all 3256
imp 3257 80
imp 3258 80
imp 3253 3259
imp 3260 80
imp 3261 80
all 3262
imp 3263 80
mp 401 759 759
intro 3265
intro 3266
mp 403 759 3267
intro 3268
dne 3269
= 7 205
imp 3271 80
all 3272
imp 3273 80
+ 2384 5
= 3275 202
imp 3276 80
all 3277
imp 3278 80
imp 3279 80
imp 3274 3280
imp 3281 80
imp 3282 80
all 3283
imp 3284 80
= 6 225
imp 3286 80
+ 344 1
= 3288 202
imp 3289 80
all 3290
imp 3291 80
+ 213 150
= 3293 225
imp 3294 80
all 3295
imp 3296 80
imp 3297 80
imp 3292 3298
imp 3299 80
spec 3283 6 759
= 151 202
imp 3302 80
all 3303
imp 3304 80
imp 1181 80
+ 2717 1
= 3307 5
imp 3308 80
all 3309
imp 3310 80
imp 3306 3311
imp 2787 3312
spec 189 6 759
spec 3313 225 3314
mp 3305 3315 759
mp 3287 3316 759
mp 3292 759 3317
+ 230 6
= 3319 150
spec 3295 1 759
+ 210 150
= 3322 1
s 243
+ 210 17
s 3325
= 3326 167
refl 3324
law 3328
subst 3327 243 17 759 3329
addS 230 5
law 3331
subst 3323 3324 150 3330 3332
mp 3320 3321 3333
intro 3334
mp 3297 3318 3335
intro 3336
mp 3300 3301 3337
intro 3338
mp 3285 759 3339
intro 3340
+ 213 0
= 3342 225
imp 3343 80
all 3344
imp 3345 80
imp 3346 80
imp 1688 3347
imp 3348 80
spec 3283 0 759
spec 396 103 759
mp 1688 759 3351
* 225 167
+ 3353 0
= 3354 150
spec 3344 167 759
* 202 6
+ 3357 0
= 3358 1
+ 230 225
+ 210 202
= 3361 1
+ 61 1
+ 61 150
= 3363 3364
= 1 202
= 1 150
refl 6
law 3368
subst 3367 6 225 759 3369
refl 225
law 3371
subst 3366 225 6 3370 3372
+ 55 6
refl 3374
law 3375
subst 3365 6 225 3373 3376
subst 3362 3319 150 3333 3377
mulS 225 1
law 3379
add0 3353
law 3381
subst 3359 3353 3360 3380 3382
subst 3359 3360 150 3378 3383
mp 3355 3356 3384
intro 3385
mp 3346 3352 3386
intro 3387
mp 3349 3350 3388
intro 3389
mp 3285 759 3390
intro 3391
mp 3287 3341 3392
intro 3393
dne 3394
mp 3285 759 3395
intro 3396
gen 3397
mp 400 3270 3398
intro 3399
dne 3400
intro 3401
mp 242 759 759
intro 3403
intro 3404
mp 403 759 3405
intro 3406
dne 3407
mp 242 3402 3408
mp 3264 759 3409
intro 3410
gen 3411
mp 406 759 3412
intro 3413
dne 3414
intro 3415
gen 3416
mp 3203 3249 3417
gen 3418
mp 409 3191 3419
intro 3420
imp 88 396
spec 157 0 759
spec 3422 1 3423
spec 88 1 759
mp 88 3424 3425
gen 3426
mp 397 3421 3427
intro 3428
= 5 51
= 17 51
= 203 1555
imp 3432 80
all 3433
imp 3434 80
+ 2647 118
= 103 3436
imp 3437 80
all 3438
imp 3439 80
imp 3440 80
imp 3435 3441
imp 3442 80
= 7 1555
imp 3444 80
all 3445
imp 3446 80
+ 2647 5
= 103 3448
imp 3449 80
all 3450
imp 3451 80
imp 3452 80
imp 3447 3453
imp 3454 80
= 103 1
imp 3455 3456
imp 3443 3457
* 51 103
s 3459
= 151 3460
imp 3461 80
all 3462
imp 3463 80
* 1 3460
+ 3465 17
= 118 3466
imp 3467 80
all 3468
imp 3469 80
imp 3470 80
imp 3464 3471
imp 3472 80
= 7 3460
imp 3474 80
all 3475
imp 3476 80
+ 3465 5
= 118 3478
imp 3479 80
all 3480
imp 3481 80
imp 3482 80
imp 3477 3483
imp 3484 80
imp 3485 95
imp 3473 3486
all 3487
= 421 293
imp 3489 80
all 3490
imp 3491 80
imp 3492 80
imp 291 3493
imp 3494 80
= 421 305
imp 3496 80
all 3497
imp 3498 80
imp 3499 80
imp 304 3500
imp 3501 80
imp 3502 95
imp 3495 3503
all 3504
all 3505
all 3506
spec 318 5 759
spec 3507 1 3508
spec 316 0 3509
spec 3488 17 3510
spec 3458 51 3511
mp 376 3512 759
mp 336 3513 759
intro 3514
mp 376 759 759
intro 3516
intro 3517
mp 378 759 3518
intro 3519
dne 3520
mp 376 3515 3521
intro 3522
mp 363 759 759
intro 3524
intro 3525
mp 378 759 3526
intro 3527
dne 3528
mp 363 3523 3529
intro 3530
mp 379 759 759
intro 3532
intro 3533
mp 381 759 3534
intro 3535
dne 3536
mp 379 3531 3537
intro 3538
mp 381 759 3034
intro 3540
dne 3541
mp 336 3539 3542
intro 3543
mp 382 3544 759
mp 3431 759 3545
intro 3546
gen 3547
mp 384 759 3548
intro 3549
dne 3550
mp 3430 759 3551
intro 3552
gen 3553
mp 387 759 3554
intro 3555
dne 3556
intro 3557
gen 3558
mp 391 3429 3559
intro 3560
+ 3060 17
= 3562 204
imp 3563 80
all 3564
imp 3565 80
imp 3566 80
imp 291 3567
imp 3568 80
* 202 204
s 3570
= 364 3571
imp 3572 80
all 3573
imp 3574 80
* 3571 1
+ 3576 103
= 3577 421
imp 3578 80
all 3579
imp 3580 80
imp 3581 80
imp 3575 3582
imp 3583 80
= 7 3571
imp 3585 80
all 3586
imp 3587 80
+ 3576 5
= 3589 421
imp 3590 80
all 3591
imp 3592 80
imp 3593 80
imp 3588 3594
imp 3595 80
imp 3596 821
imp 3584 3597
* 205 421
s 3599
= 151 3600
imp 3601 80
all 3602
imp 3603 80
* 3600 1
+ 3605 17
= 3606 458
imp 3607 80
all 3608
imp 3609 80
imp 3610 80
imp 3604 3611
imp 3612 80
= 7 3600
imp 3614 80
all 3615
imp 3616 80
+ 3605 5
= 3618 458
imp 3619 80
all 3620
imp 3621 80
imp 3622 80
imp 3617 3623
imp 3624 80
imp 3625 95
imp 3613 3626
all 3627
= 231 610
imp 3629 80
all 3630
imp 3631 80
imp 3632 80
imp 229 3633
imp 3634 80
= 243 610
imp 3636 80
all 3637
imp 3638 80
imp 3639 80
imp 242 3640
imp 3641 80
imp 3642 95
imp 3635 3643
all 3644
all 3645
spec 255 118 759
spec 3646 257 3647
spec 3628 5 3648
spec 3598 1 3649
* 1 3571
+ 3651 5
= 421 3652
imp 3653 80
all 3654
imp 3655 80
imp 3656 80
imp 3588 3657
imp 3658 80
imp 3659 3596
* 2736 1
+ 3661 5
= 3662 458
imp 3663 80
all 3664
imp 3665 80
imp 3666 80
imp 2740 3667
imp 3668 80
imp 2749 3669
all 3670
= 610 264
imp 3672 80
all 3673
imp 3674 80
imp 3675 80
imp 262 3676
imp 3677 80
= 273 610
imp 3679 80
all 3680
imp 3681 80
imp 3682 80
imp 262 3683
imp 3684 80
imp 3678 3685
all 3686
all 3687
spec 284 118 759
spec 3688 103 3689
spec 3671 17 3690
spec 3660 5 3691
mp 300 3692 759
mp 3569 3650 3693
spec 3660 1 3691
mp 312 3695 759
mp 3085 3694 3696
intro 3697
intro 3698
gen 3699
gen 3700
gen 3701
gen 3702
gen 3703
mp 319 3561 3704
intro 3705
mp 270 759 3150
intro 3707
dne 3708
mp 262 759 3709
mp 268 759 759
intro 3711
intro 3712
mp 270 759 3713
intro 3714
dne 3715
spec 3564 1 759
= 3164 1
= 1 204
refl 118
law 3720
subst 3719 118 264 759 3721
subst 3718 264 118 3722 3171
mp 274 3717 3723
intro 3724
mp 3566 759 3725
intro 3726
gen 3727
mp 267 3716 3728
intro 3729
dne 3730
mp 277 3710 3731
intro 3732
intro 3733
gen 3734
gen 3735
gen 3736
gen 3737
mp 285 3706 3738
intro 3739
imp 215 80
all 3741
= 211 3325
= 1129 1334
= 118 103
imp 3744 3745
= 1483 13
= 204 5
imp 3747 3748
all 3749
spec 46 103 759
spec 3750 17 3751
spec 3746 210 3752
+ 2398 118
= 3754 1
= 421 1
+ 2384 103
+ 2398 103
= 3757 3758
= 8 103
imp 3760 80
all 3761
imp 3762 80
imp 3763 821
imp 112 3764
spec 193 5 759
spec 3765 1 3766
= 364 205
imp 3768 80
all 3769
imp 3770 80
= 203 422
imp 3772 80
all 3773
imp 3774 80
+ 466 103
= 3776 421
+ 2384 118
= 3778 421
imp 3779 178
imp 3777 3780
imp 3775 3781
= 769 832
imp 3783 80
all 3784
imp 3785 80
+ 770 118
= 3787 458
* 422 1
+ 3789 204
= 3790 458
imp 3791 178
imp 3788 3792
imp 3786 3793
all 3794
= 2118 2237
imp 3796 80
all 3797
imp 3798 80
+ 833 204
= 3800 610
* 832 1
+ 3802 17
= 3803 610
imp 3804 178
imp 3801 3805
imp 3799 3806
all 3807
all 3808
= 203 2314
imp 3810 80
all 3811
imp 3812 80
+ 2357 103
= 3814 824
* 2237 1
+ 3816 17
= 3817 824
imp 3818 178
imp 3815 3819
imp 3813 3820
all 3821
all 3822
all 3823
= 211 1052
= 214 1052
imp 3826 178
imp 3825 3827
imp 209 3828
all 3829
all 3830
all 3831
all 3832
spec 223 204 759
spec 3833 118 3834
spec 3824 17 3835
spec 3809 103 3836
spec 3795 1 3837
spec 3782 5 3838
mp 3771 3839 759
mp 215 3840 759
mp 212 3841 759
mp 99 3767 3842
= 769 422
imp 3844 80
all 3845
imp 3846 80
= 3754 421
= 3757 421
imp 3849 3763
imp 3848 3850
imp 3847 3851
= 2118 832
imp 3853 80
all 3854
imp 3855 80
+ 770 204
= 3857 458
+ 3789 118
= 3859 458
imp 3860 178
imp 3858 3861
imp 3856 3862
all 3863
= 2133 2237
imp 3865 80
all 3866
imp 3867 80
+ 833 421
= 3869 610
imp 3870 3805
imp 3868 3871
all 3872
all 3873
spec 3824 103 3835
spec 3874 17 3875
spec 3864 5 3876
spec 3852 1 3877
mp 209 3878 759
mp 212 3879 759
mp 215 3880 759
mp 178 3843 3881
subst 1499 5 1 3882 1501
subst 1623 1 5 3883 1627
refl 3325
law 3885
subst 3759 5 1 3884 3886
= 1 3776
refl 214
law 3889
subst 3888 214 204 759 3890
subst 3756 214 3325 3887 3891
subst 3755 204 3325 3892 759
mp 3743 3753 3893
mp 2396 759 3894
intro 3895
gen 3896
mp 3742 759 3897
intro 3898
dne 3899
mp 37 759 3900
intro 3901
gen 3902
mp 234 759 3903
intro 3904
dne 3905
intro 3906
mp 247 759 759
intro 3908
intro 3909
mp 249 759 3910
intro 3911
dne 3912
mp 247 3907 3913
intro 3914
mp 249 759 3405
intro 3916
dne 3917
mp 242 3915 3918
intro 3919
mp 250 3920 759
intro 3921
mp 235 759 759
intro 3923
intro 3924
mp 237 759 3925
intro 3926
dne 3927
mp 235 3922 3928
intro 3929
mp 229 759 759
intro 3931
intro 3932
mp 237 759 3933
intro 3934
dne 3935
mp 229 3930 3936
intro 3937
mp 238 3938 759
intro 3939
intro 3940
gen 3941
gen 3942
gen 3943
gen 3944
mp 256 3740 3945
intro 3946
s 3754
+ 3948 1
= 3949 3754
imp 3950 80
all 3951
imp 3952 80
spec 163 211 759
+ 3776 1
= 3955 3754
imp 3956 80
all 3957
imp 3958 80
= 3949 3776
imp 3960 80
all 3961
imp 3962 80
+ 2959 204
s 3964
+ 3965 1
+ 2123 118
= 3966 3967
imp 3968 80
all 3969
imp 3970 80
+ 3967 1
= 3972 5
imp 3973 80
all 3974
imp 3975 80
= 3966 5
imp 3977 80
all 3978
imp 3979 80
imp 3976 3980
imp 3971 3981
* 832 118
+ 3983 421
s 3984
+ 3985 1
= 3986 17
imp 3987 80
all 3988
imp 3989 80
= 3986 5
imp 3991 80
all 3992
imp 3993 80
imp 99 3994
imp 3990 3995
all 3996
s 211
spec 116 3998 759
spec 3997 214 3999
spec 3982 211 4000
+ 2398 205
+ 4002 1
= 4003 3776
imp 4004 80
all 4005
imp 4006 80
= 3949 4002
imp 4008 80
all 4009
imp 4010 80
+ 2959 422
= 3966 4012
imp 4013 80
all 4014
imp 4015 80
+ 4012 1
= 4017 5
imp 4018 80
all 4019
imp 4020 80
imp 4021 3980
imp 4016 4022
spec 3997 3361 3999
spec 4023 214 4024
+ 2398 202
+ 4026 1
= 4027 4002
imp 4028 80
all 4029
imp 4030 80
= 3949 4026
imp 4032 80
all 4033
imp 4034 80
+ 2959 205
= 3966 4036
imp 4037 80
all 4038
imp 4039 80
+ 4036 1
= 4041 5
imp 4042 80
all 4043
imp 4044 80
imp 4045 3980
imp 4040 4046
+ 210 225
spec 3997 4048 3999
spec 4047 3361 4049
= 3998 4048
= 3948 1
imp 4052 3980
spec 101 3998 759
spec 4053 4048 4054
= 1 4026
addS 210 103
law 4057
refl 4048
law 4059
subst 4056 4048 3998 4058 4060
mp 4051 4055 4061
mp 4035 4050 4062
+ 2398 1
= 4064 2398
imp 4065 80
all 4066
imp 4067 80
+ 2959 1
= 4069 2959
imp 4070 80
all 4071
imp 4072 80
= 769 5
imp 4074 80
all 4075
imp 4076 80
+ 2959 5
= 4041 4078
imp 4079 80
all 4080
imp 4081 80
imp 4077 4082
imp 4073 4083
+ 3983 1
= 4085 3983
imp 4086 80
all 4087
imp 4088 80
+ 3983 17
+ 4090 1
+ 3983 5
= 4091 4092
imp 4093 80
all 4094
imp 4095 80
imp 99 4096
imp 4089 4097
all 4098
* 2237 204
+ 4100 1
= 4101 103
imp 4102 80
all 4103
imp 4104 80
+ 4100 17
+ 4106 1
= 4107 126
imp 4108 80
all 4109
imp 4110 80
imp 99 4111
imp 4105 4112
all 4113
all 4114
spec 135 210 759
spec 4115 210 4116
spec 4099 225 4117
spec 4084 202 4118
spec 83 210 759
mp 4068 4119 4120
mp 209 4121 759
mp 4031 4063 4122
mp 4011 4025 4123
+ 466 1
= 4125 3776
imp 4126 80
all 4127
imp 4128 80
= 4003 466
imp 4130 80
all 4131
imp 4132 80
= 4017 2123
imp 4134 80
all 4135
imp 4136 80
= 2124 5
imp 4138 80
all 4139
imp 4140 80
imp 4141 4021
imp 4137 4142
+ 3983 832
+ 4144 1
= 4145 17
imp 4146 80
all 4147
imp 4148 80
= 4145 5
imp 4150 80
all 4151
imp 4152 80
imp 99 4153
imp 4149 4154
all 4155
spec 116 3361 759
spec 4156 213 4157
spec 4143 214 4158
* 205 150
+ 4160 1
= 4161 466
imp 4162 80
all 4163
imp 4164 80
= 4003 4160
imp 4166 80
all 4167
imp 4168 80
* 422 225
= 4017 4170
imp 4171 80
all 4172
imp 4173 80
+ 4170 1
= 4175 5
imp 4176 80
all 4177
imp 4178 80
imp 4179 4021
imp 4174 4180
spec 4156 3357 4157
spec 4181 213 4182
= 3361 3357
= 4002 1
imp 4185 4021
spec 101 3361 759
spec 4186 3357 4187
= 1 4160
mulS 202 5
law 4190
refl 3357
law 4192
subst 4189 3357 3361 4191 4193
mp 4184 4188 4194
mp 4169 4183 4195
= 4175 770
imp 4197 80
all 4198
imp 4199 80
imp 2787 4200
imp 2958 4201
= 2133 832
imp 4203 80
all 4204
imp 4205 80
= 2139 833
imp 4207 80
all 4208
imp 4209 80
imp 99 4210
imp 4206 4211
all 4212
+ 2237 1
= 4214 103
imp 4215 80
all 4216
imp 4217 80
* 2237 17
+ 4219 1
= 4220 139
imp 4221 80
all 4222
imp 4223 80
imp 99 4224
imp 4218 4225
all 4226
all 4227
spec 148 202 759
spec 4228 202 4229
spec 4213 6 4230
spec 4202 1 4231
mp 2954 4232 2993
mp 186 4233 759
mp 4165 4196 4234
mp 4133 4159 4235
= 214 214
spec 4127 17 759
mp 4237 4238 3890
intro 4239
mp 4129 4236 4240
mp 4007 4124 4241
mp 3963 4001 4242
= 214 211
= 3776 1
imp 4245 3976
spec 101 214 759
spec 4246 211 4247
= 1 3754
refl 211
law 4250
subst 4249 211 204 759 4251
subst 4245 204 211 4252 759
mp 4244 4248 4253
mp 3959 4243 4254
mp 3953 3954 4255
intro 4256
imp 178 80
spec 200 1 759
spec 199 5 4259
mp 4258 4260 759
mp 186 4257 4261
intro 4262
dne 4263
intro 4264
intro 4265
intro 4266
gen 4267
gen 4268
gen 4269
gen 4270
gen 4271
gen 4272
mp 224 3947 4273
intro 4274
imp 1623 80
spec 189 1 759
spec 188 5 4277
imp 112 80
imp 4279 3763
spec 180 5 759
spec 4280 1 4281
mp 174 4282 759
mp 178 4278 4283
imp 821 112
spec 101 5 759
spec 4285 1 4286
subst 1623 1 5 759 1627
mp 95 4287 4288
mp 99 759 4289
intro 4290
mp 4276 4284 4291
intro 4292
gen 4293
gen 4294
mp 201 4275 4295
intro 4296
= 151 17
imp 4298 80
all 4299
imp 4300 80
spec 163 5 759
= 364 17
imp 4303 80
all 4304
imp 4305 80
imp 99 2787
imp 4306 4307
spec 2800 1 2801
spec 4308 5 4309
imp 821 80
imp 4311 2787
imp 112 4312
spec 189 5 759
spec 4313 1 4314
mp 99 4315 759
mp 182 4316 759
mp 186 4310 4317
mp 178 4318 759
mp 4301 4302 4319
intro 4320
dne 4321
intro 4322
intro 4323
gen 4324
gen 4325
mp 194 4297 4326
intro 4327
spec 172 1 759
mp 166 4329 759
spec 534 1 759
+ 202 5
= 4332 1
= 1 124
refl 126
law 4335
subst 4334 126 17 759 4336
subst 2400 17 126 4337 2408
= 4332 119
subst 1499 5 167 759 1501
+ 51 1334
+ 103 167
+ 118 6
= 1 4343
= 4343 1
+ 118 1168
= 4346 1
+ 51 1297
= 4348 392
spec 1130 1 1131
refl 1279
law 4351
subst 4349 104 1334 4350 4352
+ 118 392
+ 51 119
= 4354 4355
+ 204 8
+ 5 1454
= 4357 4358
all 4359
spec 34 103 759
spec 4360 51 4361
spec 4356 1 4362
subst 4347 1279 4341 4353 4363
= 4343 119
= 6 1
spec 15 1 759
spec 14 51 4367
= 1 1182
= 1182 1
+ 1 0
s 4371
= 1190 167
add0 1
law 4374
refl 4372
law 4376
subst 4373 4371 1 4375 4377
addS 1 0
law 4379
subst 4370 4372 167 4378 4380
refl 1897
law 4382
subst 4369 1897 167 4381 4383
subst 4366 1897 392 4368 4384
refl 4342
law 4386
subst 4365 167 392 4385 4387
subst 4345 1278 4341 4364 4388
subst 4344 4342 4341 4389 4387
+ 2041 5
= 4391 1
+ 2041 1
= 4393 4355
spec 1176 103 1177
spec 4394 1 4395
subst 4392 1279 4341 4353 4396
= 4332 13
refl 364
law 4399
subst 4398 225 1112 2090 4400
subst 4333 1328 4341 4397 4401
subst 4333 4341 4342 4390 4402
subst 4339 167 5 4340 4403
subst 4333 126 17 4338 4404
mp 4303 4331 4405
intro 4406
mp 536 759 4407
intro 4408
gen 4409
mp 170 4330 4410
intro 4411
dne 4412
mp 4306 759 4413
intro 4414
= 103 104
subst 1623 1 0 759 1627
= 1 1340
refl 1191
law 4419
subst 4418 1191 17 1344 4420
subst 4416 0 1 4417 4421
subst 3456 25 5 759 4422
mp 37 759 4423
intro 4424
dne 4425
mp 4306 759 4426
intro 4427
mp 166 4415 4428
intro 4429
dne 4430
mp 4306 759 4431
intro 4432
gen 4433
mp 98 759 4434
intro 4435
dne 4436
intro 4437
intro 4438
gen 4439
gen 4440
mp 190 4328 4441
intro 4442
imp 186 80
= 8 150
imp 4445 80
all 4446
imp 4447 80
imp 4444 4448
all 4449
imp 180 4450
all 4451
imp 88 80
= 8 0
imp 4454 80
all 4455
imp 4456 80
imp 4453 4457
all 4458
ind 180
mp 88 759 3425
intro 4461
dne 4462
intro 4463
gen 4464
mp 4459 4460 4465
= 25 225
imp 4467 80
all 4468
imp 4469 80
= 8 202
imp 4471 80
all 4472
imp 4473 80
spec 157 1 759
spec 156 17 4475
= 119 5
imp 4477 80
all 4478
imp 4479 80
imp 4480 80
= 8 118
imp 4482 80
all 4483
imp 4484 80
imp 4481 4485
spec 4486 1 759
= 203 6
imp 4488 80
all 4489
imp 4490 80
imp 4480 4491
spec 157 17 759
spec 4492 1 4493
mp 112 4494 759
subst 2797 167 5 4340 4495
mp 4306 759 4496
intro 4497
mp 4279 4487 4498
mp 3763 4476 4499
subst 4474 167 5 4340 4500
mp 4470 759 4501
intro 4502
gen 4503
mp 170 4330 4504
intro 4505
dne 4506
mp 4448 759 4507
intro 4508
= 8 225
imp 4510 80
all 4511
imp 4512 80
spec 88 6 759
subst 4513 0 1 4417 4514
mp 4448 759 4515
intro 4516
mp 166 4509 4517
intro 4518
dne 4519
intro 4520
gen 4521
intro 4522
gen 4523
mp 4452 4466 4524
mp 181 4443 4525
intro 4526
= 167 0
imp 4528 80
= 6 167
imp 4530 80
all 4531
imp 4532 80
imp 4529 4533
imp 172 4534
all 4535
= 0 0
imp 4537 80
= 0 167
imp 4539 80
all 4540
imp 4541 80
imp 4538 4542
ind 172
refl 0
law 4545
mp 4537 759 4546
intro 4547
dne 4548
intro 4549
mp 4543 4544 4550
= 167 167
spec 4531 1 759
refl 167
law 4554
mp 4552 4553 4555
intro 4556
intro 4557
intro 4558
gen 4559
mp 4536 4551 4560
mp 173 4527 4561
intro 4562
nz 1
law 4564
+ 5 167
= 4566 1189
+ 1 6
= 4568 4371
= 6 0
imp 4569 4570
+ 1 150
= 4572 13
= 150 5
imp 4573 4574
all 4575
spec 46 167 759
spec 4576 0 4577
spec 4571 5 4578
+ 17 6
= 4580 1
+ 150 5
= 4582 1
= 1 1191
refl 1189
law 4585
subst 4584 1189 5 1195 4586
subst 4583 5 1189 4587 759
+ 51 13
= 1 4582
+ 1170 5
= 4591 1
+ 51 18
= 4593 392
spec 1183 1 1184
refl 1174
law 4596
subst 4594 8 13 4595 4597
spec 1172 1 1178
subst 4592 1174 4589 4598 4599
= 4582 13
refl 7
law 4602
subst 4601 6 1168 1205 4603
subst 4583 1173 4589 4600 4604
subst 4590 7 4589 4605 4603
+ 5 392
+ 17 1168
= 4608 1
spec 1116 1 1122
subst 4609 1174 4589 4598 4610
= 4580 25
refl 4566
law 4613
subst 4612 167 392 4385 4614
subst 4581 4607 4589 4611 4615
subst 4581 4589 7 4606 4616
subst 4581 7 1189 4588 4617
mp 4567 4579 4618
mp 4528 4565 4619
mp 80 759 4620
intro 4621
gen 4622
mp 161 759 4623
intro 4624
dne 4625
intro 4626
gen 4627
mp 164 4563 4628
intro 4629
= 364 150
imp 4631 80
all 4632
imp 4633 80
spec 4632 1 759
+ 225 5
= 4636 167
= 1 126
refl 25
law 4639
subst 4638 25 5 759 4640
subst 1499 5 25 4641 1501
= 4636 1
+ 51 42
s 25
s 126
= 1 4646
= 4646 1
+ 42 51
= 1109 1
+ 1 1170
= 4607 1174
spec 34 1 759
spec 33 51 4653
spec 4652 17 4654
+ 1 1186
= 1125 8
refl 4656
law 4658
subst 4657 1186 1170 1337 4659
+ 1099 1
= 4661 1118
spec 23 1 759
spec 22 17 4663
spec 4662 51 4664
subst 4650 4656 4651 4660 4665
subst 4650 4651 4644 4655 4666
s 42
= 1 1109
+ 42 0
s 4670
= 1149 167
add0 42
law 4673
refl 4671
law 4675
subst 4672 4670 42 4674 4676
addS 42 0
law 4678
subst 4650 4671 4668 4677 4679
refl 4649
law 4681
subst 4669 4649 4668 4680 4682
= 4646 167
spec 1335 1 1336
refl 4645
law 4686
subst 4684 25 42 4685 4687
subst 4648 4668 4649 4683 4688
subst 4648 4649 4644 4667 4689
subst 4647 4645 4644 4690 4687
+ 1112 5
= 4692 1
+ 51 126
= 4694 392
refl 1115
law 4696
subst 4695 25 42 4685 4697
spec 1329 1 1330
subst 4693 1115 4644 4698 4699
= 4636 13
refl 151
law 4702
subst 4701 150 1170 1354 4703
subst 4643 1171 4644 4700 4704
subst 4643 4644 4645 4691 4705
subst 4637 25 5 4642 4706
mp 152 4635 4707
intro 4708
mp 4634 759 4709
intro 4710
gen 4711
mp 98 759 4712
intro 4713
dne 4714
intro 4715
gen 4716
gen 4717
mp 158 4630 4718
intro 4719
= 1981 137
imp 4721 80
all 4722
imp 4723 80
= 1993 1819
imp 4725 80
all 4726
imp 4727 80
+ 1886 1899
+ 1819 4729
= 4730 137
spec 4726 4729 759
+ 1891 61
+ 1838 4733
* 1 103
= 4734 4735
+ 204 5
+ 421 17
= 1 4738
refl 4737
law 4740
subst 4739 4737 118 759 4741
subst 3719 118 4737 4742 3721
* 4738 5
+ 1891 4744
+ 1838 4745
* 4738 1
= 4746 4747
= 1 1297
refl 104
law 4750
subst 4749 104 17 759 4751
subst 2400 17 104 4752 2408
= 4746 1
* 1 204
* 103 204
+ 1886 4756
+ 4755 4757
+ 61 4758
* 4737 104
* 4738 1297
= 1 4761
= 4761 1
+ 5 204
* 4764 1334
+ 17 421
+ 5 118
* 4766 4767
= 4768 1
+ 61 1886
+ 4755 4756
+ 4770 4771
* 5 17
+ 4773 1891
* 5 421
* 118 421
+ 4775 4776
+ 4774 4777
= 4778 1
+ 1886 4771
+ 61 4780
+ 1891 4777
+ 4773 4782
+ 4773 1
= 4783 4784
+ 4775 1
+ 1891 4786
+ 4775 1892
= 4787 4788
+ 4756 8
+ 4756 1
+ 5 4791
= 4790 4792
all 4793
spec 34 1886 759
spec 4794 4755 4795
spec 4789 4756 4796
refl 4781
law 4798
subst 4785 4780 4758 4797 4799
+ 4774 1
+ 4773 1892
= 4801 4802
* 17 103
+ 4804 5
+ 4805 1
+ 4804 8
= 4806 4807
all 4808
spec 23 61 759
spec 4809 1886 4810
spec 4803 4771 4811
subst 4779 4781 4759 4800 4812
* 5 1334
* 204 1334
+ 4814 4815
* 17 4767
* 421 4767
+ 4817 4818
= 4819 1
+ 4770 4815
+ 4774 4818
= 4822 4801
= 4818 1
* 204 1
+ 4825 1819
* 421 5
+ 4827 1838
= 4828 1
+ 4755 1819
+ 4775 1838
= 4831 4786
* 421 1
* 1 421
= 4833 4834
spec 63 204 759
spec 4835 103 4836
refl 4830
law 4838
subst 4832 1819 4756 4837 4839
+ 1 1838
= 4828 4841
spec 4835 1 4836
refl 4826
law 4844
subst 4842 4825 4755 4843 4845
subst 4829 4830 4771 4840 4846
* 421 8
+ 4827 4833
= 4848 4849
* 458 8
* 458 5
* 458 1
+ 4852 4853
= 4851 4854
all 4855
spec 71 204 759
spec 4856 1 4857
spec 4850 103 4858
subst 4824 4826 4771 4847 4859
refl 4821
law 4861
subst 4823 4815 4771 4860 4862
+ 1 4818
= 4819 4864
= 4817 1
+ 56 1886
+ 66 1891
= 4868 1893
= 67 2071
spec 63 5 759
spec 4870 1 4871
refl 4867
law 4873
subst 4869 56 61 4872 4874
* 103 8
* 103 1
+ 139 4877
= 4876 4878
all 4879
spec 71 5 759
spec 4880 1 4881
spec 69 103 4882
subst 4866 4867 4770 4875 4883
refl 4816
law 4885
subst 4865 4814 4770 4884 4886
subst 4820 4821 4772 4863 4887
* 4766 1
+ 67 4833
= 4889 4890
* 126 1
+ 4877 56
= 4892 4893
all 4894
spec 77 5 759
spec 4895 204 4896
spec 4891 1334 4897
subst 4769 4816 4772 4888 4898
subst 4769 4772 4759 4813 4899
* 4764 104
* 4766 1297
= 4902 4889
refl 4901
law 4904
subst 4903 104 1334 4350 4905
* 1 1297
= 4761 4907
+ 1 421
= 1467 4909
spec 15 204 759
spec 4910 5 4911
refl 4760
law 4913
subst 4908 4737 4764 4912 4914
subst 4763 4901 4765 4906 4915
subst 4763 4765 4759 4900 4916
subst 4762 4760 4759 4917 4914
+ 4755 1886
+ 61 4919
+ 4756 4920
+ 4775 1891
+ 4773 4922
+ 4776 4923
= 4924 1
+ 4756 4919
+ 61 4926
+ 4776 4922
+ 4773 4928
= 4929 4784
= 4928 1
+ 4756 1886
+ 4755 4932
+ 4776 1891
+ 4775 4934
= 4935 4786
+ 4776 1
+ 1 4776
= 4937 4938
spec 15 4756 759
spec 4939 1886 4940
refl 4933
law 4942
subst 4936 4932 4757 4941 4943
+ 4776 4786
+ 4775 4937
= 4945 4946
* 204 458
+ 4948 8
+ 4948 1
+ 5 4950
= 4949 4951
all 4952
spec 34 4756 759
spec 4953 4755 4954
spec 4947 1886 4955
subst 4931 4933 4758 4944 4956
refl 4927
law 4958
subst 4930 4926 4758 4957 4959
+ 4776 4784
+ 4773 4937
= 4961 4962
spec 4953 61 4954
spec 4963 4919 4964
subst 4925 4927 4759 4960 4965
* 4737 1
+ 1886 4967
+ 4756 4968
+ 4776 4745
= 4970 4937
= 4745 1
+ 61 4755
+ 1886 4973
+ 4773 4775
+ 1891 4975
= 4976 1
+ 1886 4755
+ 61 4978
+ 1891 4775
+ 4773 4980
= 4981 4784
spec 1894 4755 1895
refl 4979
law 4984
subst 4982 4978 4919 4983 4985
+ 1891 4784
= 4987 4802
spec 4794 61 4795
spec 4988 4755 4989
subst 4977 4979 4920 4986 4990
= 4745 1892
= 4744 1
* 4764 1
* 4766 5
= 4995 1
+ 56 4825
+ 66 4827
= 4998 1
+ 61 4825
+ 4773 4827
= 5001 4784
refl 5000
law 5003
subst 5002 4825 4755 4843 5004
+ 1 4827
= 4998 5006
refl 4997
law 5008
subst 5007 56 61 4872 5009
subst 4999 5000 4973 5005 5010
spec 4891 1 4897
subst 4996 4997 4973 5011 5012
= 4744 61
refl 4967
law 5015
subst 5014 4737 4764 4912 5016
subst 4993 4994 4973 5013 5017
refl 4968
law 5019
subst 4992 4967 4973 5018 5020
subst 4972 4974 4920 4991 5021
refl 4969
law 5023
subst 4971 4968 4920 5022 5024
+ 1 4745
= 4746 5026
+ 1819 4968
refl 5028
law 5029
subst 5027 1819 4756 4837 5030
subst 4754 4969 4921 5025 5031
subst 4754 4921 4759 4966 5032
subst 4754 4759 4760 4918 5033
subst 4748 104 17 4753 5034
subst 4736 4737 118 4743 5035
mp 4731 4732 5036
intro 5037
mp 4728 759 5038
intro 5039
gen 5040
mp 107 759 5041
intro 5042
dne 5043
mp 4724 759 5044
intro 5045
gen 5046
mp 122 759 5047
intro 5048
dne 5049
intro 5050
intro 5051
gen 5052
gen 5053
gen 5054
gen 5055
mp 149 4720 5056
intro 5057
+ 204 103
+ 5059 1
= 5060 124
imp 5061 80
all 5062
imp 5063 80
+ 421 118
+ 5065 1
= 5066 5059
imp 5067 80
all 5068
imp 5069 80
+ 5059 8
= 5071 124
spec 5068 8 759
+ 5065 18
= 5074 1334
+ 4738 1
= 5074 5076
= 5074 1
+ 5 1088
+ 1 5079
+ 4737 104
+ 4738 1297
= 1 5082
= 5082 1
+ 4764 1334
+ 4766 4767
= 5086 1
+ 1 1088
+ 5 5088
spec 1120 1 1121
spec 32 1088 5090
+ 204 1334
+ 5 5092
+ 421 4767
+ 17 5094
= 5095 25
= 5094 1
+ 1 5059
+ 5 5065
= 5099 8
spec 4910 103 4911
refl 5098
law 5102
subst 5100 5059 1088 5101 5103
+ 421 8
+ 5 1467
= 5105 5106
+ 458 8
+ 5 2770
= 5108 5109
all 5110
spec 34 204 759
spec 5111 1 5112
spec 5107 103 5113
subst 5097 5098 5088 5104 5114
refl 5093
law 5116
subst 5096 5092 5088 5115 5117
+ 4766 1
+ 17 1467
= 5119 5120
spec 1141 204 1142
spec 5121 1334 5122
subst 5087 5093 5089 5118 5123
subst 5087 5089 5080 5091 5124
+ 4764 104
+ 4766 1297
= 5127 5119
refl 5126
law 5129
subst 5128 104 1334 4350 5130
+ 1 1297
= 5082 5132
refl 5081
law 5134
subst 5133 4737 4764 4912 5135
subst 5084 5126 5085 5131 5136
subst 5084 5085 5080 5125 5137
subst 5083 5081 5080 5138 5135
+ 1088 13
+ 5 17
+ 619 5141
= 5142 1
+ 1 4764
+ 103 5144
+ 5 4766
+ 118 5146
= 5147 1
+ 103 4764
+ 1 5149
+ 118 4766
+ 5 5151
= 5152 8
+ 118 25
= 5154 1137
spec 4360 5 4361
spec 5155 204 5156
refl 5150
law 5158
subst 5153 5149 5079 5157 5159
spec 4360 1 4361
spec 1283 4764 5161
subst 5148 5150 5080 5160 5162
+ 204 13
+ 103 5164
+ 421 5141
+ 118 5166
= 5167 119
= 5166 1
+ 1 4737
+ 5 4738
= 5171 8
refl 5170
law 5173
subst 5172 4737 4764 4912 5174
spec 5107 5 5113
subst 5169 5170 5144 5175 5176
refl 5165
law 5178
subst 5168 5164 5144 5177 5179
+ 619 1
+ 118 1467
= 5181 5182
+ 4737 1
= 5184 4357
all 5185
spec 23 103 759
spec 5186 204 5187
spec 5183 13 5188
subst 5143 5165 5145 5180 5189
subst 5143 5145 5080 5163 5190
+ 1088 8
+ 619 18
= 5193 5181
refl 5192
law 5195
subst 5194 8 13 4595 5196
+ 1 18
= 5074 5198
refl 5071
law 5200
subst 5199 5059 1088 5101 5201
subst 5078 5192 5140 5197 5202
subst 5078 5140 5080 5191 5203
subst 5078 5080 5081 5139 5204
subst 5077 104 17 4753 5205
subst 5075 4737 118 4743 5206
mp 5072 5073 5207
intro 5208
mp 5070 759 5209
intro 5210
gen 5211
mp 107 759 5212
intro 5213
dne 5214
mp 5064 759 5215
intro 5216
gen 5217
mp 122 759 5218
intro 5219
dne 5220
intro 5221
intro 5222
gen 5223
gen 5224
gen 5225
gen 5226
mp 136 5058 5227
intro 5228
= 119 17
imp 5230 80
all 5231
imp 5232 80
= 1454 103
imp 5234 80
all 5235
imp 5236 80
= 1281 17
spec 5235 8 759
+ 204 18
= 5240 1
= 5240 13
= 1 118
+ 204 17
= 1 5244
refl 1297
law 5246
subst 5245 1297 103 759 5247
refl 103
law 5249
subst 5243 103 1297 5248 5250
+ 1 4767
+ 5244 5
= 1 5253
= 5253 1
+ 4767 1
+ 17 204
+ 5257 5
= 5258 1
+ 5 1129
spec 32 118 5090
+ 17 4737
= 5262 25
spec 1484 1 1485
refl 1282
law 5265
subst 5263 119 1129 5264 5266
+ 5257 1
+ 17 1454
= 5268 5269
spec 1141 118 1142
spec 5270 1 5271
subst 5259 1282 5260 5267 5272
subst 5259 5260 5252 5261 5273
= 5253 13
spec 1484 5 1485
refl 1298
law 5277
subst 5275 1297 4767 5276 5278
subst 5255 5256 5252 5274 5279
subst 5254 1298 5252 5280 5278
+ 118 13
+ 204 5141
= 5283 1
+ 5 5244
= 5285 8
refl 5132
law 5287
subst 5286 1297 4767 5276 5288
all 5107
spec 34 118 759
spec 5290 1 5291
spec 4359 5 5292
subst 5284 5132 5252 5289 5293
= 5240 1454
refl 1281
law 5296
subst 5295 8 13 4595 5297
subst 5241 5282 5252 5294 5298
subst 5241 5252 1298 5281 5299
subst 5242 1297 103 5251 5300
subst 5241 104 17 4753 5301
mp 5238 5239 5302
intro 5303
mp 5237 759 5304
intro 5305
gen 5306
mp 107 759 5307
intro 5308
dne 5309
mp 5233 759 5310
intro 5311
gen 5312
mp 107 759 5313
intro 5314
dne 5315
intro 5316
intro 5317
gen 5318
gen 5319
gen 5320
mp 117 5229 5321
intro 5322
= 1189 1
spec 97 0 759
= 1191 1
subst 5326 5 1 759 1195
mp 5324 5325 5327
intro 5328
intro 5329
gen 5330
gen 5331
mp 102 5323 5332
intro 5333
= 1897 167
spec 91 51 759
= 1 6
subst 5337 167 392 4385 4555
subst 4370 392 167 5338 4368
mp 5335 5336 5339
intro 5340
gen 5341
mp 94 5334 5342
intro 5343
spec 86 1 759
spec 3 1 759
mp 3 5345 5346
intro 5347
gen 5348
mp 89 5344 5349
intro 5350
= 4371 1
spec 81 0 759
mp 5352 5353 4375
intro 5354
gen 5355
mp 84 5351 5356
intro 5357
+ 103 17
* 5359 5
= 5360 1
* 1 18
* 5 5359
= 5363 1
+ 2071 61
+ 1886 4773
= 5366 1
+ 67 61
+ 139 4773
+ 139 1
= 5369 5370
spec 63 1 759
spec 62 5 5372
refl 5368
law 5374
subst 5371 61 56 5373 5375
+ 1 4773
= 5366 5377
spec 62 17 5372
refl 5365
law 5380
subst 5378 2071 67 5379 5381
subst 5367 5368 74 5376 5382
* 5 104
+ 1886 56
= 5384 5385
spec 71 1 759
spec 70 17 5387
spec 5386 5 5388
subst 5364 5365 74 5383 5389
* 5359 1
* 1 5359
= 5391 5392
spec 63 18 759
spec 5393 1 5394
subst 5361 5362 74 5390 5395
gen 5396
gen 5397
gen 5398
mp 78 5358 5399
intro 5400
* 17 4566
* 17 167
+ 66 5403
= 5402 5404
imp 69 5405
all 5406
* 5 4371
* 5 0
+ 56 5409
= 5408 5410
ind 69
* 17 1189
= 5413 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 5417 5418
* 17 0
= 1 5420
mul0 5
law 5422
refl 5409
law 5424
subst 5421 5409 0 5423 5425
refl 5416
law 5427
subst 5419 0 5409 5426 5428
= 1 5417
add0 56
law 5431
subst 5430 5416 56 5432 5428
subst 5415 5416 5410 5429 5433
= 5413 67
refl 5408
law 5436
subst 5435 4371 1 4375 5437
subst 5414 56 5410 5434 5438
mp 5411 5412 5439
* 103 4580
= 5441 1
* 17 9
s 18
* 103 5444
= 5445 1
+ 65 17
* 103 18
+ 5448 103
= 5449 1
+ 68 17
* 103 17
+ 5452 139
+ 5453 103
= 5454 1
+ 67 17
+ 66 5456
+ 139 103
+ 5452 5458
+ 5452 1
= 5459 5460
* 103 6
= 1 5462
mulS 17 1
law 5464
refl 5403
law 5466
subst 5463 5403 5456 5465 5467
refl 5457
law 5469
subst 5461 5456 5403 5468 5470
+ 5453 1
+ 5452 5370
= 5472 5473
* 118 103
+ 5475 5
+ 5476 1
+ 5475 8
= 5477 5478
all 5479
spec 23 66 759
spec 5480 67 5481
spec 5474 17 5482
subst 5455 5457 5404 5471 5483
= 5449 1334
refl 5447
law 5486
subst 5485 65 68 759 5487
subst 5450 5451 5404 5484 5488
mulS 17 8
law 5490
subst 5446 5447 5404 5489 5491
= 5441 4877
addS 5 1
law 5494
refl 5402
law 5496
subst 5493 4566 9 5495 5497
subst 5442 5443 5404 5492 5498
intro 5499
gen 5500
mp 5407 5440 5501
gen 5502
gen 5503
mp 72 5401 5504
intro 5505
* 5 167
= 5507 3072
imp 62 5508
all 5509
* 1 0
= 5511 48
ind 62
= 5409 1
* 0 5
= 1 5515
spec 49 1 759
refl 48
law 5518
subst 5516 48 0 5517 5519
mul0 1
law 5521
subst 5514 0 48 5520 5522
mp 5512 5513 5523
* 17 6
= 5525 1
+ 56 5
+ 66 17
= 5528 1
+ 61 5
* 6 17
= 1 5531
spec 59 1 759
spec 58 5 5533
refl 3072
law 5535
subst 5532 3072 5530 5534 5536
= 5528 42
refl 5527
law 5539
subst 5538 56 61 759 5540
subst 5529 5530 3072 5537 5541
mulS 5 1
law 5543
subst 5526 5527 3072 5542 5544
intro 5545
gen 5546
mp 5510 5524 5547
gen 5548
mp 64 5506 5549
intro 5550
* 6 167
+ 5507 167
= 5552 5553
imp 58 5554
all 5555
+ 5511 0
= 3231 5557
ind 58
= 3235 1
= 0 1
+ 5409 0
= 1 5562
add0 5511
law 5564
refl 5557
law 5566
subst 5563 5557 5511 5565 5567
= 1 5409
refl 5511
law 5570
subst 5569 5511 0 5522 5571
subst 5561 5511 5557 5568 5572
subst 5560 0 5557 5573 3239
mp 5558 5559 5574
* 150 6
= 5576 1
+ 341 150
= 5578 1
+ 57 6
+ 66 5
+ 5581 150
= 5582 1
+ 57 5
s 5584
+ 5581 17
s 5586
= 5587 1
+ 5527 1
s 5589
+ 5528 5
s 5591
= 5592 1
+ 5527 167
+ 5528 6
= 5595 4568
= 1 5525
refl 5507
law 5598
subst 5597 5507 5527 5544 5599
refl 5594
law 5601
subst 5596 5527 5507 5600 5602
= 1 5595
addS 5527 1
law 5605
subst 5604 5594 5590 5606 5602
subst 5593 5594 5553 5603 5607
= 5587 167
+ 5581 1
+ 5418 5
= 5610 5611
+ 5452 5
+ 5613 1
+ 5460 5
= 5614 5615
all 5616
spec 29 56 759
spec 5617 1 5618
spec 5612 5 5619
refl 5585
law 5621
subst 5609 5584 5589 5620 5622
subst 5588 5590 5553 5608 5623
addS 57 5
law 5625
subst 5583 5585 5553 5624 5626
= 5578 4572
subst 5628 55 57 759 3376
subst 5579 5580 5553 5627 5629
mulS 6 1
law 5631
subst 5577 3374 5553 5630 5632
intro 5633
gen 5634
mp 5556 5575 5635
gen 5636
mp 60 5551 5637
intro 5638
* 51 167
= 5640 167
imp 53 5641
all 5642
* 51 0
= 5644 0
ind 53
mul0 51
law 5647
mp 5645 5646 5648
* 51 6
= 5650 1
+ 52 51
+ 322 51
= 5653 1
+ 52 0
s 5655
+ 322 0
s 5657
= 5658 1
s 52
= 323 167
refl 5660
law 5662
subst 5661 52 1 759 5663
= 5658 167
add0 52
law 5666
refl 5656
law 5668
subst 5665 5655 52 5667 5669
subst 5659 5660 167 5664 5670
addS 52 0
law 5672
subst 5654 5656 167 5671 5673
mulS 51 1
law 5675
subst 5651 5652 167 5674 5676
intro 5677
gen 5678
mp 5643 5649 5679
mp 54 5639 5680
intro 5681
* 0 167
= 5683 0
imp 49 5684
all 5685
* 0 0
= 5687 0
ind 49
mul0 0
law 5690
mp 5688 5689 5691
* 0 6
= 5693 1
+ 48 0
+ 5515 0
= 5696 1
add0 48
law 5698
subst 5697 48 0 759 5699
mulS 0 1
law 5701
subst 5694 5695 0 5700 5702
intro 5703
gen 5704
mp 5686 5692 5705
mp 50 5682 5706
intro 5707
= 104 25
imp 5709 2396
= 119 8
= 118 5
imp 5711 5712
all 5713
spec 40 17 759
spec 5714 5 5715
spec 5710 1 5716
= 126 1
= 1099 1
spec 14 5 4367
subst 5719 13 8 5720 759
subst 5718 42 8 5721 4685
mp 36 5717 5722
intro 5723
gen 5724
gen 5725
gen 5726
mp 47 5708 5727
intro 5728
+ 17 167
= 5730 4566
imp 5731 37
imp 38 5732
all 5733
= 1189 4371
imp 5735 95
ind 38
subst 5326 4371 1 4375 759
subst 821 1189 1 5738 4587
intro 5739
mp 5736 5737 5740
= 4645 9
inj 25 8
law 5743
+ 103 6
= 5745 1
subst 5746 4566 9 5495 759
= 1 5745
addS 17 1
law 5749
refl 5730
law 5751
subst 5748 5730 4645 5750 5752
subst 4648 5730 9 5747 5753
mp 5742 5744 5754
mp 36 759 5755
intro 5756
intro 5757
gen 5758
mp 5734 5741 5759
gen 5760
gen 5761
mp 41 5729 5762
intro 5763
+ 103 18
= 5765 1
+ 5359 5
= 5767 1
+ 5141 1
+ 17 104
= 649 5770
spec 1141 17 1142
spec 5771 1 5772
= 5767 13
spec 1335 5 1336
refl 19
law 5776
subst 5774 18 5141 5775 5777
subst 5768 5769 31 5773 5778
= 1 5767
+ 5359 1
+ 103 25
= 5781 5782
spec 1300 5 1301
spec 5783 1 5784
subst 5780 19 20 5785 5777
subst 5766 19 31 5779 5786
gen 5787
gen 5788
gen 5789
mp 35 5764 5790
intro 5791
+ 17 13
+ 126 17
= 1 5794
spec 1300 1 1301
spec 1140 5 5796
refl 26
law 5798
subst 5795 26 5793 5797 5799
= 5765 104
refl 20
law 5802
subst 5801 8 13 4595 5803
subst 5766 5793 26 5800 5804
subst 5768 20 26 5805 5785
gen 5806
gen 5807
gen 5808
mp 30 5792 5809
intro 5810
+ 18 167
+ 17 4566
= 5812 5813
imp 21 5814
all 5815
+ 8 0
+ 5 4371
= 5817 5818
ind 21
+ 18 0
= 5821 1
= 18 25
= 1 1189
refl 4371
law 5825
subst 5824 4371 1 4375 5826
refl 8
law 5828
subst 5823 1 4371 5827 5829
add0 8
law 5831
subst 5822 8 5818 5830 5832
mp 5819 5820 5833
+ 5359 6
= 5835 1
s 19
s 5767
= 5838 1
s 20
s 5765
= 5841 1
+ 17 9
+ 103 5444
= 5844 104
= 1 4580
subst 5846 4566 9 5495 4614
refl 5843
law 5848
subst 5845 9 4566 5847 5849
= 1 5844
addS 17 8
law 5852
subst 5851 5843 5840 5853 5849
subst 5842 5843 5813 5850 5854
= 5838 167
refl 5837
law 5857
subst 5856 19 20 759 5858
subst 5839 5840 5813 5855 5859
addS 18 1
law 5861
subst 5836 5837 5813 5860 5862
intro 5863
gen 5864
mp 5816 5834 5865
gen 5866
gen 5867
mp 24 5811 5868
intro 5869
+ 167 5
= 4566 5871
imp 14 5872
all 5873
= 4371 2
ind 14
= 1 749
refl 2
law 5878
subst 5877 2 1 5346 5879
subst 5324 1 2 5880 4375
mp 5875 5876 5881
= 5444 1
s 13
+ 6 17
= 1 5885
spec 11 1 759
spec 10 5 5887
refl 5871
law 5889
subst 5886 5871 5884 5888 5890
= 5444 167
refl 9
law 5893
subst 5892 8 13 759 5894
subst 5883 5884 5871 5891 5895
subst 4581 9 5871 5896 5495
intro 5897
gen 5898
mp 5874 5882 5899
gen 5900
mp 16 5870 5901
intro 5902
+ 6 167
s 4566
= 5904 5905
imp 10 5906
all 5907
+ 167 0
= 5909 4372
ind 10
+ 6 0
= 5912 1
subst 4530 1 4371 5827 4555
add0 167
law 5915
subst 5913 167 4372 5914 5916
mp 5910 5911 5917
+ 150 6
= 5919 1
s 7
s 4582
= 5922 1
s 9
s 5444
= 5925 167
refl 5924
law 5927
subst 5926 9 4566 5847 5928
= 5922 167
refl 5921
law 5931
subst 5930 7 9 759 5932
subst 5923 5924 5905 5929 5933
addS 6 1
law 5935
subst 5920 5921 5905 5934 5936
intro 5937
gen 5938
mp 5908 5918 5939
gen 5940
mp 12 5903 5941
intro 5942
+ 0 167
= 5944 167
imp 3 5945
all 5946
+ 0 0
= 5948 0
ind 3
add0 0
law 5951
mp 5949 5950 5952
+ 0 6
= 5954 1
s 2
s 749
= 5957 167
refl 5956
law 5959
subst 5958 2 1 759 5960
addS 0 1
law 5962
subst 5955 5956 167 5961 5963
intro 5964
gen 5965
mp 5947 5953 5966
mp 4 5943 5967"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n2 + n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n2 + n0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n2 + n0)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((n2 + n1) + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n2 + n0))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n2 + n0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n2 + n0)) * n5))) + n3)))))))) → (∃ n4 : Nat, (((n2 + n1) + n4) = n3))))))))) :=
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
