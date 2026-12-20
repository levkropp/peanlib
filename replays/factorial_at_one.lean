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
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
= 24 1
imp 25 9
all 26
imp 27 9
s 5
+ 29 3
v n3
* 23 31
s 32
= 30 33
imp 34 9
all 35
imp 36 9
v n4
* 3 33
+ 39 5
= 38 40
imp 41 9
all 42
imp 43 9
imp 44 9
imp 37 45
imp 46 9
* 23 5
s 48
+ 49 3
s 23
* 51 31
s 52
= 50 53
imp 54 9
all 55
imp 56 9
* 3 53
+ 58 48
= 38 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 57 64
imp 65 9
imp 47 66
imp 28 67
all 68
all 69
* 2 5
s 71
= 4 72
imp 73 9
all 74
imp 75 9
* 3 72
+ 77 1
= 13 78
imp 79 9
all 80
imp 81 9
imp 82 9
imp 76 83
imp 84 9
imp 85 9
imp 70 86
imp 87 9
imp 88 9
imp 22 89
imp 90 9
imp 91 9
all 92
imp 93 9
imp 94 9
all 95
imp 96 9"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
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
+ 127 17
+ 133 1
+ 112 5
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
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
* 168 690
s 717
= 7 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 5
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
imp 732 528
imp 511 733
all 734
all 735
= 169 112
imp 737 89
all 738
imp 739 89
= 364 643
imp 741 89
all 742
imp 743 89
imp 744 89
imp 641 745
imp 746 89
imp 747 528
imp 740 748
imp 736 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
s 51
+ 758 1
* 51 5
s 760
= 759 761
imp 762 89
all 763
imp 764 89
* 1 761
+ 766 51
= 17 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 765 772
imp 773 89
* 168 5
s 775
+ 776 1
s 168
* 778 112
s 779
= 777 780
imp 781 89
all 782
imp 783 89
* 1 780
+ 785 775
= 127 786
imp 787 89
all 788
imp 789 89
imp 790 89
imp 784 791
imp 792 89
imp 325 793
imp 683 794
all 795
all 796
imp 679 89
imp 797 798
imp 799 89
imp 800 89
imp 774 801
imp 802 89
imp 803 89
all 804
imp 805 89
imp 806 89
all 807
imp 808 89
s 512
= 169 810
imp 811 89
all 812
imp 813 89
imp 814 794
all 815
all 816
* 561 112
s 818
+ 819 1
s 561
* 821 5
s 822
= 820 823
imp 824 89
all 825
imp 826 89
* 1 823
+ 828 818
= 17 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 827 834
imp 835 89
imp 836 89
imp 817 837
imp 838 89
imp 839 89
imp 774 840
imp 841 89
imp 842 89
all 843
imp 844 89
imp 845 89
all 846
imp 847 89
imp 809 848
all 849
all 850
= 169 0
imp 852 89
all 853
imp 854 89
imp 855 794
all 856
all 857
imp 774 89
imp 858 859
imp 860 89
imp 861 89
imp 774 862
imp 863 89
imp 864 89
all 865
imp 866 89
imp 867 89
all 868
imp 869 89
= 169 51
imp 871 89
all 872
imp 873 89
imp 874 794
all 875
all 876
* 758 5
s 878
= 665 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 112
= 17 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
imp 892 89
imp 877 893
imp 894 89
imp 895 89
imp 774 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
* 51 51
hyp
spec 56 51 906
= 665 761
imp 908 89
all 909
imp 910 89
+ 766 112
= 17 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 911 917
imp 918 89
imp 919 89
imp 858 920
imp 921 89
imp 922 89
imp 774 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 928 89
all 929
imp 930 89
* 51 112
s 932
+ 933 1
= 934 879
imp 935 89
all 936
imp 937 89
+ 884 932
= 17 939
imp 940 89
all 941
imp 942 89
imp 943 89
imp 938 944
imp 945 89
imp 946 89
imp 877 947
imp 948 89
imp 949 89
imp 774 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 931 958
spec 850 0 906
spec 959 51 960
mp 870 961 906
subst 904 905 51 907 962
intro 963
= 51 767
imp 965 89
all 966
imp 967 89
imp 968 89
imp 765 969
imp 970 89
= 51 318
imp 972 89
all 973
imp 974 89
imp 975 89
imp 307 976
imp 977 89
= 51 786
imp 979 89
all 980
imp 981 89
imp 982 89
imp 784 983
imp 984 89
imp 978 985
imp 855 986
all 987
all 988
imp 971 89
imp 989 990
imp 991 89
imp 992 89
imp 971 993
imp 994 89
imp 995 89
all 996
imp 997 89
spec 868 51 906
s 905
= 759 1000
imp 1001 89
all 1002
imp 1003 89
* 1 1000
+ 1005 51
= 51 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1004 1011
imp 1012 89
* 168 51
s 1014
= 7 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 5
= 51 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
* 778 51
s 1029
= 777 1030
imp 1031 89
all 1032
imp 1033 89
* 1 1030
+ 1035 775
= 51 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1034 1041
imp 1042 89
imp 1028 1043
imp 855 1044
all 1045
all 1046
imp 1013 89
imp 1047 1048
imp 1049 89
imp 1050 89
imp 1013 1051
imp 1052 89
spec 996 51 906
+ 758 0
= 1055 1000
spec 1002 0 906
= 1055 1
+ 51 51
= 1 1000
= 1000 1
= 1 1059
= 1059 1
+ 51 0
s 1064
= 1065 193
add0 51
law 1067
refl 1065
law 1069
subst 1066 1064 51 1068 1070
addS 51 0
law 1072
subst 1063 1065 758 1071 1073
refl 1059
law 1075
subst 1062 1059 758 1074 1076
= 1000 193
refl 1000
law 1079
subst 1078 905 51 907 1080
subst 1061 758 1059 1077 1081
subst 1060 1000 1059 1082 1080
+ 1059 0
add0 1059
law 1085
+ 1 0
= 1055 1087
refl 1055
law 1089
subst 1088 758 1059 1077 1090
subst 1058 1084 1059 1086 1091
subst 1058 1059 1000 1083 1092
mp 1056 1057 1093
intro 1094
mp 1004 906 1095
* 0 1000
+ 1097 51
= 51 1098
spec 1008 0 906
= 1 1098
= 1098 1
+ 0 51
spec 3 51 906
+ 1 51
= 1098 1105
= 1097 1
* 0 1059
spec 49 1059 906
= 1097 48
refl 1097
law 1111
subst 1110 1000 1059 1082 1112
subst 1107 1108 0 1109 1113
refl 1098
law 1115
subst 1106 1097 0 1114 1116
subst 1102 1103 51 1104 1117
subst 1101 1098 51 1118 1116
mp 1099 1100 1119
intro 1120
mp 1010 1096 1121
intro 1122
mp 1013 906 1123
= 169 17
imp 1125 89
all 1126
imp 1127 89
spec 181 5 906
= 2 17
imp 1130 89
all 1131
imp 1132 89
= 665 0
imp 1134 89
all 1135
imp 1136 89
= 665 5
imp 1138 89
all 1139
imp 1140 89
imp 97 1141
imp 1137 1142
= 562 17
imp 1144 89
all 1145
imp 1146 89
= 562 5
imp 1148 89
all 1149
imp 1150 89
imp 108 1151
imp 1147 1152
all 1153
spec 125 6 906
spec 1154 0 1155
spec 1143 5 1156
mp 855 1157 906
spec 97 5 906
mp 1133 1158 1159
mp 1128 1129 1160
intro 1161
dne 1162
intro 1163
intro 1164
gen 1165
gen 1166
mp 1047 906 1167
mp 1013 1168 1123
intro 1169
mp 1050 1124 1170
intro 1171
mp 1053 1054 1172
intro 1173
mp 998 999 1174
intro 1175
mp 870 964 1176
intro 1177
s 519
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 794
all 1184
all 1185
* 563 127
s 1187
+ 1188 1
s 563
* 1190 5
s 1191
= 1189 1192
imp 1193 89
all 1194
imp 1195 89
* 1 1192
+ 1197 1187
= 17 1198
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
imp 1196 1203
imp 1204 89
imp 1205 89
imp 1186 1206
imp 1207 89
imp 1208 89
imp 774 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
s 690
= 169 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 794
all 1223
all 1224
* 810 364
s 1226
+ 1227 1
s 810
* 1229 5
s 1230
= 1228 1231
imp 1232 89
all 1233
imp 1234 89
* 1 1231
+ 1236 1226
= 17 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1235 1242
imp 1243 89
imp 1244 89
imp 1225 1245
imp 1246 89
imp 1247 89
imp 774 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
= 7 381
imp 1257 89
all 1258
imp 1259 89
* 1 381
+ 1261 5
= 512 1262
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
imp 1260 1267
imp 1268 89
imp 1269 325
imp 1222 1270
all 1271
all 1272
imp 1273 89
imp 1244 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
s 1179
* 1282 5
s 1283
= 665 1284
imp 1285 89
all 1286
imp 1287 89
* 1 1284
+ 1289 112
= 17 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1288 1295
imp 1296 89
s 723
= 169 1298
imp 1299 89
all 1300
imp 1301 89
imp 528 325
imp 1302 1303
all 1304
all 1305
imp 1306 89
imp 1297 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
* 283 17
= 723 692
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 689 1321
imp 1322 89
imp 1323 325
imp 683 1324
all 1325
all 1326
imp 1327 89
imp 679 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
all 1336
all 1337
spec 715 5 906
spec 1338 1 1339
spec 713 283 1340
spec 1315 1316 1341
imp 1302 794
all 1343
all 1344
* 1179 512
s 1346
+ 1347 1
= 1348 1284
imp 1349 89
all 1350
imp 1351 89
+ 1289 1346
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1345 1361
imp 1362 89
imp 1363 89
imp 774 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
v n10
s 1373
= 169 1374
imp 1375 89
all 1376
imp 1377 89
imp 1378 794
all 1379
all 1380
* 1218 519
s 1382
+ 1383 1
s 1218
* 1385 5
s 1386
= 1384 1387
imp 1388 89
all 1389
imp 1390 89
* 1 1387
+ 1392 1382
= 17 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1391 1398
imp 1399 89
imp 1400 89
imp 1381 1401
imp 1402 89
imp 1403 89
imp 774 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
= 112 767
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 765 1417
imp 1418 89
= 364 318
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 307 1424
imp 1425 89
= 364 786
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
imp 784 1431
imp 1432 89
imp 1426 1433
imp 1302 1434
all 1435
all 1436
= 112 1353
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 1352 1442
imp 1443 89
imp 1444 89
imp 1437 1445
imp 1446 89
imp 1447 89
imp 1419 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
spec 1410 5 906
spec 1451 1 906
= 759 933
imp 1456 89
all 1457
imp 1458 89
* 1 933
+ 1460 51
= 127 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1459 1466
imp 1467 89
= 216 810
imp 1469 89
all 1470
imp 1471 89
= 216 1179
imp 1473 89
all 1474
imp 1475 89
* 51 127
s 1477
= 7 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 5
= 364 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
* 51 17
s 1492
= 7 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 5
= 112 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
imp 1491 1506
imp 1476 1507
spec 1272 0 906
spec 1508 51 1509
spec 220 364 906
mp 1472 1510 1511
mp 1468 1512 906
mp 774 906 1513
= 5 519
imp 1515 89
= 169 690
imp 1517 89
all 1518
imp 1519 89
* 778 364
s 1521
= 777 1522
imp 1523 89
all 1524
imp 1525 89
* 1 1522
+ 1527 775
= 512 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 1526 1533
imp 1534 89
+ 778 1
= 1536 1218
imp 1537 89
all 1538
imp 1539 89
s 283
+ 1541 1
= 1542 1298
imp 1543 89
all 1544
imp 1545 89
* 1541 512
s 1547
= 7 1548
imp 1549 89
all 1550
imp 1551 89
* 1 1548
+ 1553 5
= 519 1554
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1552 1559
imp 1560 89
* 1541 127
s 1562
= 7 1563
imp 1564 89
all 1565
imp 1566 89
* 1 1563
+ 1568 5
= 364 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1567 1574
imp 1575 89
imp 1561 1576
imp 1546 1577
imp 699 1269
imp 1378 1579
all 1580
spec 1581 6 906
spec 1578 58 1582
= 1542 6
imp 1584 89
all 1585
imp 1586 89
imp 1141 1587
spec 175 6 906
spec 1588 519 1589
mp 1520 1590 906
mp 1540 1583 1591
= 665 723
imp 1593 89
all 1594
imp 1595 89
* 283 512
s 1597
= 7 1598
imp 1599 89
all 1600
imp 1601 89
* 1 1598
+ 1603 5
= 519 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1602 1609
imp 1610 89
* 283 5
s 1612
+ 1613 1
= 1614 1548
imp 1615 89
all 1616
imp 1617 89
+ 1553 1612
= 519 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1618 1624
imp 1625 89
imp 1611 1626
imp 1596 1627
= 169 1373
imp 1629 89
all 1630
imp 1631 89
* 778 519
s 1633
= 777 1634
imp 1635 89
all 1636
imp 1637 89
* 1 1634
+ 1639 775
= 690 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 1638 1645
imp 1646 89
imp 699 1647
imp 1632 1648
all 1649
spec 1650 5 906
spec 1628 1 1651
mp 1520 1652 906
all 1581
v n11
s 1655
= 169 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 733
all 1661
all 1662
= 665 1298
imp 1664 89
all 1665
imp 1666 89
imp 624 1611
imp 1667 1668
imp 1663 1669
v n12
s 1671
= 169 1672
imp 1673 89
all 1674
imp 1675 89
* 168 723
s 1677
= 7 1678
imp 1679 89
all 1680
imp 1681 89
* 1 1678
+ 1683 5
= 1373 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1682 1689
imp 1690 89
imp 1691 699
imp 1676 1692
all 1693
all 1694
imp 1269 699
imp 1378 1696
imp 1695 1697
all 1698
* 168 1373
s 1700
= 7 1701
imp 1702 89
all 1703
imp 1704 89
* 1 1701
+ 1706 5
= 1655 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 1705 1712
imp 1713 89
imp 1714 732
imp 511 1715
all 1716
all 1717
imp 528 732
imp 740 1719
imp 1718 1720
all 1721
all 1722
* 168 1655
s 1724
= 7 1725
imp 1726 89
all 1727
imp 1728 89
* 1 1725
+ 1730 5
= 1671 1731
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 1729 1736
imp 1737 89
= 1373 521
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
imp 518 1743
imp 1744 89
imp 1738 1745
imp 511 1746
all 1747
all 1748
= 690 643
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 641 1754
imp 1755 89
imp 1756 1691
imp 740 1757
imp 1749 1758
all 1759
all 1760
all 1761
* 168 1671
s 1763
= 7 1764
imp 1765 89
all 1766
imp 1767 89
v n13
* 1 1764
+ 1770 5
= 1769 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 1768 1776
imp 1777 89
imp 1778 528
imp 511 1779
all 1780
all 1781
imp 747 1714
imp 740 1783
imp 1782 1784
all 1785
all 1786
all 1787
all 1788
v n14
= 1790 725
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
imp 722 1795
imp 1796 89
imp 1797 528
imp 511 1798
all 1799
all 1800
= 1671 521
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 518 1806
imp 1807 89
imp 747 1808
imp 740 1809
imp 1801 1810
all 1811
all 1812
all 1813
all 1814
all 1815
spec 756 364 906
spec 1816 127 1817
spec 1789 112 1818
spec 1762 17 1819
spec 1723 1179 1820
spec 1699 5 1821
spec 1670 1 1822
mp 1654 1823 906
mp 1222 1824 906
mp 325 1825 906
mp 1269 1653 1826
mp 1535 1592 1827
intro 1828
= 25 690
imp 1830 89
all 1831
imp 1832 89
= 17 1
imp 1834 89
imp 1835 1141
imp 121 1836
spec 210 5 906
spec 1837 519 1838
= 665 6
imp 1840 89
all 1841
imp 1842 89
imp 1843 121
spec 252 5 906
spec 1844 519 1845
mp 1222 1846 906
mp 1833 1839 1847
mp 1516 1848 906
mp 1520 1829 1849
mp 793 906 1850
intro 1851
* 6 17
s 1853
+ 1854 1
s 6
* 1856 127
s 1857
= 1855 1858
imp 1859 89
all 1860
imp 1861 89
* 1 1858
+ 1863 1853
= 364 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
imp 1862 1869
imp 1870 89
= 1 17
refl 5
law 1873
subst 1872 5 519 906 1874
* 1298 5
s 1876
+ 1877 1
s 1298
* 1879 127
s 1880
= 1878 1881
imp 1882 89
all 1883
imp 1884 89
* 1 1881
+ 1886 1876
= 364 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1885 1892
imp 1893 89
* 1218 112
s 1895
= 7 1896
imp 1897 89
all 1898
imp 1899 89
* 1 1896
+ 1901 5
= 127 1902
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
imp 1900 1907
imp 1908 89
+ 1179 1
= 1910 1896
imp 1911 89
all 1912
imp 1913 89
+ 1901 519
= 127 1915
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
imp 1914 1920
imp 1921 89
+ 1218 1
* 1298 127
s 1924
= 1923 1925
imp 1926 89
all 1927
imp 1928 89
* 1 1925
+ 1930 690
= 364 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1929 1936
imp 1937 89
= 7 1925
imp 1939 89
all 1940
imp 1941 89
+ 1930 5
= 364 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1942 1948
imp 1949 89
= 519 1
imp 1950 1951
imp 1938 1952
* 1374 364
s 1954
= 169 1955
imp 1956 89
all 1957
imp 1958 89
* 1 1955
+ 1960 17
= 512 1961
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 1959 1966
imp 1967 89
= 7 1955
imp 1969 89
all 1970
imp 1971 89
+ 1960 5
= 512 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 1972 1978
imp 1979 89
imp 1980 104
imp 1968 1981
all 1982
= 169 1598
imp 1984 89
all 1985
imp 1986 89
+ 1603 17
= 519 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1611 104
imp 1995 1996
all 1997
all 1998
= 690 462
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
imp 460 2004
imp 2005 89
= 690 617
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 616 2011
imp 2012 89
imp 2013 104
imp 2006 2014
all 2015
all 2016
all 2017
spec 630 112 906
spec 2018 17 2019
spec 1999 519 2020
spec 1983 512 2021
spec 1953 1 2022
* 1218 364
s 2024
= 1910 2025
imp 2026 89
all 2027
imp 2028 89
* 1 2025
+ 2030 519
= 512 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2029 2036
imp 2037 89
= 1923 1218
imp 2039 89
all 2040
imp 2041 89
+ 1298 1
= 2043 1298
imp 2044 89
all 2045
imp 2046 89
* 1298 512
s 2048
= 7 2049
imp 2050 89
all 2051
imp 2052 89
* 1 2049
+ 2054 5
= 519 2055
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
imp 2053 2060
imp 2061 89
imp 2062 1950
imp 2047 2063
spec 1581 519 906
spec 2064 512 2065
spec 92 1179 906
mp 2042 2066 2067
mp 2038 2068 906
mp 1922 2023 2069
= 169 425
imp 2071 89
all 2072
imp 2073 89
* 1 425
+ 2075 17
= 364 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2074 2081
imp 2082 89
subst 2083 5 519 906 906
mp 1909 2070 2084
subst 1894 512 1 2085 906
subst 1871 519 5 1875 2086
mp 793 906 2087
intro 2088
mp 1516 1852 2089
intro 2090
dne 2091
intro 2092
intro 2093
gen 2094
gen 2095
mp 1225 906 2096
mp 1244 2097 906
intro 2098
mp 1247 1514 2099
intro 2100
mp 1250 1455 2101
intro 2102
mp 1453 1454 2103
intro 2104
intro 2105
mp 1273 906 906
intro 2107
intro 2108
mp 1275 906 2109
intro 2110
dne 2111
mp 1273 2106 2112
intro 2113
mp 1244 906 906
intro 2115
intro 2116
mp 1275 906 2117
intro 2118
dne 2119
mp 1244 2114 2120
intro 2121
mp 1276 2122 906
mp 1412 906 2123
intro 2124
gen 2125
mp 1278 906 2126
intro 2127
dne 2128
mp 1372 906 2129
intro 2130
gen 2131
mp 1281 1342 2132
intro 2133
dne 2134
intro 2135
mp 679 906 906
intro 2137
intro 2138
mp 799 906 2139
intro 2140
dne 2141
mp 679 2136 2142
intro 2143
mp 797 906 906
intro 2145
intro 2146
mp 799 906 2147
intro 2148
dne 2149
mp 797 2144 2150
intro 2151
mp 800 906 906
intro 2153
intro 2154
mp 802 906 2155
intro 2156
dne 2157
mp 800 2152 2158
intro 2159
mp 774 906 906
intro 2161
intro 2162
mp 802 906 2163
intro 2164
dne 2165
mp 774 2160 2166
intro 2167
mp 803 2168 906
mp 1256 906 2169
intro 2170
gen 2171
mp 805 906 2172
intro 2173
dne 2174
mp 1217 906 2175
intro 2176
gen 2177
mp 808 906 2178
intro 2179
dne 2180
intro 2181
gen 2182
gen 2183
mp 851 1178 2184
intro 2185
* 283 519
s 2187
= 7 2188
imp 2189 89
all 2190
imp 2191 89
* 1 2188
+ 2193 5
= 690 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
imp 2192 2199
imp 2200 89
imp 2201 89
all 2202
imp 732 89
all 2204
imp 2205 89
= 1373 318
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 307 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
all 2216
spec 335 512 906
spec 2217 364 2218
spec 2206 5 2219
= 169 2188
imp 2221 89
all 2222
imp 2223 89
+ 2193 17
= 690 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2224 2230
imp 2231 89
* 561 690
s 2233
= 7 2234
imp 2235 89
all 2236
imp 2237 89
* 1 2234
+ 2239 5
= 723 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2238 2245
imp 2246 89
= 169 384
imp 2248 89
all 2249
imp 2250 89
* 1 384
+ 2252 17
= 512 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 2251 2258
imp 2259 89
= 7 384
imp 2261 89
all 2262
imp 2263 89
+ 2252 5
= 512 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 2264 2270
imp 2271 89
* 561 512
s 2273
= 169 2274
imp 2275 89
all 2276
imp 2277 89
* 1 2274
+ 2279 17
= 519 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2278 2285
imp 2286 89
= 7 2274
imp 2288 89
all 2289
imp 2290 89
+ 2279 5
= 519 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2291 2297
imp 2298 89
imp 2299 104
imp 2287 2300
* 563 519
s 2302
= 169 2303
imp 2304 89
all 2305
imp 2306 89
* 1 2303
+ 2308 17
= 690 2309
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 2307 2314
imp 2315 89
= 7 2303
imp 2317 89
all 2318
imp 2319 89
+ 2308 5
= 690 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 2320 2326
imp 2327 89
imp 2328 104
imp 2316 2329
all 2330
* 283 690
s 2332
= 169 2333
imp 2334 89
all 2335
imp 2336 89
* 1 2333
+ 2338 17
= 723 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2337 2344
imp 2345 89
= 7 2333
imp 2347 89
all 2348
imp 2349 89
+ 2338 5
= 723 2351
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 2350 2356
imp 2357 89
imp 2358 104
imp 2346 2359
all 2360
all 2361
= 1373 462
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
imp 460 2367
imp 2368 89
= 1373 617
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 616 2374
imp 2375 89
imp 2376 104
imp 2369 2377
all 2378
all 2379
all 2380
spec 630 364 906
spec 2381 127 2382
spec 2362 17 2383
spec 2331 1 2384
spec 2301 5 2385
= 665 127
imp 2387 89
all 2388
imp 2389 89
= 562 364
imp 2391 89
all 2392
imp 2393 89
imp 2247 2299
imp 2394 2395
imp 683 1692
all 2397
spec 2398 17 906
spec 2396 1 2399
mp 2390 2400 906
mp 2201 2401 906
mp 2272 2386 2402
mp 2260 2403 906
subst 2247 1 5 2404 906
mp 2232 906 2405
intro 2406
gen 2407
mp 2203 2220 2408
intro 2409
dne 2410
intro 2411
intro 2412
intro 2413
gen 2414
gen 2415
gen 2416
gen 2417
gen 2418
gen 2419
gen 2420
mp 757 2186 2421
intro 2422
imp 363 268
imp 229 2424
all 2425
+ 364 17
+ 2427 1
= 2428 5
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2426 2433
imp 2434 89
imp 2435 89
imp 229 2436
imp 2437 89
imp 2438 89
all 2439
+ 512 112
+ 2441 1
= 2442 5
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 271 2447
imp 2448 89
imp 2449 89
imp 229 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
spec 281 113 906
spec 2455 5 2456
* 563 5
s 2458
= 562 2459
imp 2460 89
all 2461
imp 2462 89
* 1 2459
+ 2464 127
= 17 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2463 2470
imp 2471 89
= 169 519
imp 2473 89
all 2474
imp 2475 89
imp 732 325
imp 2476 2477
all 2478
all 2479
imp 2480 89
imp 2472 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 699 650
imp 683 2490
all 2491
all 2492
imp 2493 89
all 2494
+ 364 1
= 2496 5
imp 2497 89
all 2498
imp 2499 89
= 8 364
imp 2501 89
all 2502
imp 2503 89
imp 2504 268
imp 229 2505
all 2506
+ 512 1
= 2508 5
imp 2509 89
all 2510
imp 2511 89
imp 732 650
imp 2476 2513
all 2514
all 2515
imp 2516 89
all 2517
imp 2518 89
imp 2512 2519
imp 2507 2520
imp 229 2521
+ 519 1
= 2523 5
imp 2524 89
all 2525
imp 2526 89
imp 1691 650
imp 511 2528
all 2529
all 2530
imp 2531 89
all 2532
imp 2533 89
imp 2527 2534
imp 271 2535
imp 229 2536
all 2537
+ 690 1
= 2539 5
imp 2540 89
all 2541
imp 2542 89
= 1655 521
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 518 2548
imp 2549 89
imp 2550 650
imp 511 2551
all 2552
all 2553
imp 2554 89
all 2555
imp 2556 89
imp 2543 2557
imp 271 2558
imp 229 2559
all 2560
all 2561
spec 663 127 906
spec 2562 112 2563
spec 2538 17 2564
spec 2522 1 2565
mp 229 2566 906
mp 2426 2567 906
= 2496 2427
imp 2569 89
all 2570
imp 2571 89
= 2508 2441
imp 2573 89
all 2574
imp 2575 89
imp 2446 2512
imp 2576 2577
= 2523 17
imp 2579 89
all 2580
imp 2581 89
imp 108 2527
imp 2582 2583
all 2584
+ 127 5
spec 125 127 906
spec 2585 2586 2587
spec 2578 1 2588
= 2586 2586
spec 2570 5 906
refl 2586
law 2592
mp 2590 2591 2593
intro 2594
mp 2572 2589 2595
mp 2432 2596 906
mp 2500 2568 2597
+ 563 1
* 810 5
s 2600
= 2599 2601
imp 2602 89
all 2603
imp 2604 89
* 1 2601
+ 2606 364
= 17 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 2605 2612
imp 2613 89
imp 1691 325
imp 1520 2615
all 2616
all 2617
imp 2618 89
imp 2614 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
* 563 112
s 2628
= 562 2629
imp 2630 89
all 2631
imp 2632 89
* 1 2629
+ 2634 127
= 5 2635
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
imp 2633 2640
imp 2641 89
= 127 1262
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 1260 2647
imp 2648 89
= 112 1262
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
imp 1260 2654
imp 2655 89
imp 2649 2656
imp 2476 2657
all 2658
all 2659
imp 2660 89
imp 2642 2661
imp 2662 89
imp 2663 89
all 2664
imp 2504 416
imp 229 2666
all 2667
= 8 512
imp 2669 89
all 2670
imp 2671 89
imp 2672 497
imp 229 2673
all 2674
* 810 127
s 2676
= 169 2677
imp 2678 89
all 2679
imp 2680 89
* 1 2677
+ 2682 17
= 5 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2681 2688
imp 2689 89
= 364 521
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 518 2695
imp 2696 89
imp 2697 535
imp 1520 2698
all 2699
all 2700
imp 2701 89
imp 2690 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 264 2707
imp 2675 2708
imp 493 2709
imp 264 368
imp 229 2711
all 2712
= 5 2253
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2251 2718
imp 2719 89
= 512 692
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
imp 689 2725
imp 2726 89
= 112 692
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 689 2732
imp 2733 89
imp 2727 2734
imp 511 2735
all 2736
all 2737
imp 2738 89
imp 2720 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 363 2744
imp 2713 2745
imp 359 2746
all 2747
spec 551 1 906
spec 550 5 2749
spec 2748 112 2750
spec 2710 17 2751
mp 225 2752 906
mp 2668 2753 906
= 2442 17
imp 2755 89
all 2756
imp 2757 89
= 113 2441
imp 2759 89
all 2760
imp 2761 89
+ 519 127
= 128 2763
imp 2764 89
all 2765
imp 2766 89
+ 2763 1
= 2768 5
imp 2769 89
all 2770
imp 2771 89
imp 2772 635
imp 2767 2773
= 2496 17
imp 2775 89
all 2776
imp 2777 89
imp 108 2500
imp 2778 2779
all 2780
spec 125 17 906
spec 2781 2427 2782
spec 2774 5 2783
+ 17 364
= 2785 2427
spec 2760 364 906
+ 1 112
= 113 2788
spec 15 17 906
spec 2789 364 2790
mp 2786 2787 2791
intro 2792
mp 2762 2784 2793
mp 2758 2794 906
mp 117 2754 2795
+ 810 1
* 1179 5
s 2798
= 2797 2799
imp 2800 89
all 2801
imp 2802 89
* 1 2799
+ 2804 512
= 17 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2803 2810
imp 2811 89
= 169 723
imp 2813 89
all 2814
imp 2815 89
imp 1714 325
imp 2816 2817
all 2818
all 2819
imp 2820 89
imp 2812 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
spec 2827 1 906
imp 732 2656
imp 2476 2831
all 2832
all 2833
imp 2834 89
imp 2642 2835
imp 2836 89
spec 2622 17 906
mp 2642 906 906
= 665 690
imp 2840 89
all 2841
imp 2842 89
= 364 1604
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 1602 2848
imp 2849 89
= 127 1604
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 1602 2855
imp 2856 89
imp 2850 2857
imp 2843 2858
= 364 692
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 689 2864
imp 2865 89
imp 2727 2866
imp 2816 2867
all 2868
spec 2869 5 906
spec 2859 1 2870
mp 2476 2871 906
* 283 723
s 2873
= 7 2874
imp 2875 89
all 2876
imp 2877 89
* 1 2874
+ 2879 5
= 1373 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2878 2885
imp 2886 89
imp 2887 2850
imp 2843 2888
imp 1714 2727
imp 2816 2890
all 2891
spec 2892 5 906
spec 2889 1 2893
mp 2476 2894 906
mp 732 2895 906
mp 2649 2872 2896
intro 2897
intro 2898
gen 2899
gen 2900
mp 2834 2839 2901
intro 2902
mp 2837 2838 2903
intro 2904
mp 2624 2830 2905
intro 2906
intro 2907
mp 2660 906 906
intro 2909
intro 2910
mp 2662 906 2911
intro 2912
dne 2913
mp 2660 2908 2914
intro 2915
intro 2839
intro 2917
mp 2662 906 2918
intro 2919
dne 2920
mp 2642 2916 2921
intro 2922
mp 2663 2923 906
mp 2829 906 2924
intro 2925
gen 2926
mp 2665 2796 2927
intro 2928
dne 2929
mp 2627 906 2930
intro 2931
gen 2932
mp 2495 2598 2933
intro 2934
dne 2935
intro 2936
mp 2432 906 906
intro 2938
intro 2939
mp 2434 906 2940
intro 2941
dne 2942
mp 2432 2937 2943
intro 2944
mp 2426 906 906
intro 2946
intro 2947
mp 2434 906 2948
intro 2949
dne 2950
mp 2426 2945 2951
intro 2952
mp 2435 906 906
intro 2954
intro 2955
mp 2437 906 2956
intro 2957
dne 2958
mp 2435 2953 2959
intro 2960
mp 229 906 906
intro 2962
intro 2963
mp 2437 906 2964
intro 2965
dne 2966
mp 229 2961 2967
intro 2968
mp 2438 2969 906
mp 2489 906 2970
intro 2971
gen 2972
mp 2440 2457 2973
intro 2974
dne 2975
gen 2976
gen 2977
gen 2978
gen 2979
mp 716 2423 2980
intro 2981
= 169 127
imp 2983 89
all 2984
imp 2985 89
imp 699 2656
imp 2986 2987
all 2988
all 2989
imp 2990 89
all 2991
imp 2992 89
imp 264 2993
all 2994
= 25 17
imp 2996 89
all 2997
imp 2998 89
spec 2994 5 906
spec 92 5 906
mp 2999 3000 3001
intro 3002
= 169 561
imp 3004 89
all 3005
imp 3006 89
imp 3007 2987
all 3008
all 3009
imp 3010 89
all 3011
imp 3012 89
imp 423 3013
imp 2994 3014
all 3015
imp 855 651
all 3017
all 3018
imp 3019 89
all 3020
imp 3021 89
imp 1133 3022
ind 2994
= 0 318
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 307 3029
imp 3030 89
imp 1269 3031
imp 855 3032
all 3033
all 3034
spec 3020 0 906
mp 3035 3036 1167
intro 3037
intro 3038
mp 3023 3024 3039
mp 264 906 906
= 169 563
imp 3042 89
all 3043
imp 3044 89
imp 732 535
imp 3045 3046
all 3047
all 3048
imp 3049 89
all 3050
imp 3051 89
imp 1611 89
all 3053
imp 699 89
all 3055
imp 3056 89
= 723 318
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 307 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
all 3067
spec 335 364 906
spec 3068 127 3069
spec 3057 5 3070
imp 1691 2734
imp 814 3072
all 3073
all 3074
imp 3075 89
all 3076
imp 3077 89
* 561 364
s 3079
= 169 3080
imp 3081 89
all 3082
imp 3083 89
* 1 3080
+ 3085 17
= 5 3086
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 3084 3091
imp 3092 89
imp 2866 2734
imp 683 3094
all 3095
all 3096
imp 3097 89
imp 3093 3098
imp 3099 89
imp 3100 89
all 3101
= 216 364
imp 3103 89
all 3104
imp 3105 89
= 59 512
imp 3107 89
all 3108
imp 3109 89
imp 2504 3110
imp 229 3111
all 3112
* 563 512
s 3114
= 169 3115
imp 3116 89
all 3117
imp 3118 89
* 1 3115
+ 3120 17
= 5 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 3119 3126
imp 3127 89
= 512 725
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 722 3133
imp 3134 89
= 112 725
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 722 3140
imp 3141 89
imp 3135 3142
imp 2476 3143
all 3144
all 3145
imp 3146 89
imp 3128 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 2504 3152
imp 3113 3153
imp 3106 3154
= 216 512
imp 3156 89
all 3157
imp 3158 89
= 59 519
imp 3160 89
all 3161
imp 3162 89
imp 264 3163
imp 229 3164
all 3165
= 5 2225
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 2224 3171
imp 3172 89
= 519 1684
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
imp 1682 3178
imp 3179 89
= 112 1684
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 1682 3185
imp 3186 89
imp 3180 3187
imp 511 3188
all 3189
all 3190
imp 3191 89
imp 3173 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 2672 3197
imp 3166 3198
imp 3159 3199
all 3200
= 690 521
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
imp 518 3206
imp 3207 89
imp 3208 535
imp 511 3209
all 3210
all 3211
imp 3212 89
imp 507 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 264 3218
imp 500 3219
imp 493 3220
all 3221
all 3222
spec 551 5 906
spec 3223 112 3224
spec 3201 17 3225
spec 3155 1 3226
mp 359 3227 906
= 8 519
imp 3229 89
all 3230
imp 3231 89
imp 3232 3110
imp 229 3233
spec 3234 1 906
mp 229 3235 906
= 128 512
imp 3237 89
all 3238
imp 3239 89
= 25 364
imp 3241 89
all 3242
imp 3243 89
imp 2500 108
imp 3244 3245
spec 125 1 906
spec 124 112 3247
spec 3246 364 3248
mp 363 3249 906
mp 3240 3250 906
mp 2672 3236 3251
intro 3252
intro 3253
gen 3254
mp 371 3228 3255
= 2523 127
imp 3257 89
all 3258
imp 3259 89
imp 2543 108
imp 1833 3261
spec 124 512 3247
spec 3262 112 3263
* 561 519
s 3265
= 7 3266
imp 3267 89
all 3268
imp 3269 89
* 1 3266
+ 3271 5
= 690 3272
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
imp 3270 3277
imp 3278 89
= 8 690
imp 3280 89
all 3281
imp 3282 89
imp 3279 3283
= 8 723
imp 3285 89
all 3286
imp 3287 89
imp 732 3288
all 3289
= 8 1373
imp 3291 89
all 3292
imp 3293 89
imp 2213 3294
all 3295
all 3296
spec 556 512 906
spec 3297 364 3298
spec 3290 17 3299
spec 3284 1 3300
mp 1611 3301 906
mp 3232 3264 3302
mp 3260 3303 906
mp 363 3256 3304
imp 1714 3142
imp 1183 3306
all 3307
all 3308
imp 3309 89
all 3310
imp 3311 89
spec 3310 1 906
= 5 364
imp 3314 89
= 665 519
imp 3316 89
all 3317
imp 3318 89
= 512 2351
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 2350 3324
imp 3325 89
= 127 2351
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 2350 3331
imp 3332 89
imp 3326 3333
imp 3319 3334
= 364 1684
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 1682 3340
imp 3341 89
imp 3180 3342
imp 1520 3343
all 3344
spec 3345 5 906
spec 3335 1 3346
mp 683 3347 906
* 283 1373
s 3349
= 7 3350
imp 3351 89
all 3352
imp 3353 89
* 1 3350
+ 3355 5
= 1655 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3354 3361
imp 3362 89
imp 3363 3326
imp 3319 3364
imp 1738 3180
imp 1520 3366
all 3367
spec 3368 5 906
spec 3365 1 3369
mp 683 3370 906
mp 1691 3371 906
mp 2866 3348 3372
intro 3373
= 25 512
imp 3375 89
all 3376
imp 3377 89
spec 1837 364 1838
spec 1844 364 1845
mp 814 3380 906
mp 3378 3379 3381
mp 3315 3382 906
mp 683 3374 3383
mp 2734 906 3384
intro 3385
* 6 690
s 3387
= 169 3388
imp 3389 89
all 3390
imp 3391 89
* 1 3388
+ 3393 17
= 127 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3392 3399
imp 3400 89
subst 1872 5 364 906 1874
* 810 723
s 3403
= 7 3404
imp 3405 89
all 3406
imp 3407 89
* 1 3404
+ 3409 5
= 1373 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 3408 3415
imp 3416 89
* 1179 690
s 3418
= 7 3419
imp 3420 89
all 3421
imp 3422 89
* 1 3419
+ 3424 5
= 127 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 3423 3430
imp 3431 89
= 562 3404
imp 3433 89
all 3434
imp 3435 89
+ 3409 127
= 1373 3437
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
imp 3436 3442
imp 3443 89
* 1179 1373
s 3445
= 2599 3446
imp 3447 89
all 3448
imp 3449 89
* 1 3446
+ 3451 364
= 1655 3452
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 3450 3457
imp 3458 89
= 7 3446
imp 3460 89
all 3461
imp 3462 89
+ 3451 5
= 1655 3464
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 3463 3469
imp 3470 89
= 127 1
imp 3471 3472
imp 3459 3473
* 1218 1655
s 3475
= 169 3476
imp 3477 89
all 3478
imp 3479 89
* 1 3476
+ 3481 17
= 1671 3482
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
imp 3480 3487
imp 3488 89
= 7 3476
imp 3490 89
all 3491
imp 3492 89
+ 3481 5
= 1671 3494
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3493 3499
imp 3500 89
imp 3501 104
imp 3489 3502
all 3503
* 283 1671
s 3505
= 169 3506
imp 3507 89
all 3508
imp 3509 89
* 1 3506
+ 3511 17
= 1769 3512
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 3510 3517
imp 3518 89
= 7 3506
imp 3520 89
all 3521
imp 3522 89
+ 3511 5
= 1769 3524
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
imp 3523 3529
imp 3530 89
imp 3531 104
imp 3519 3532
all 3533
all 3534
= 1790 462
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 460 3540
imp 3541 89
= 1790 617
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 616 3547
imp 3548 89
imp 3549 104
imp 3542 3550
all 3551
all 3552
all 3553
spec 630 723 906
spec 3554 690 3555
spec 3535 364 3556
spec 3504 112 3557
spec 3474 1 3558
mp 3444 3559 906
mp 3417 3560 906
subst 3432 112 1 3561 906
intro 3562
* 6 1373
s 3564
= 169 3565
imp 3566 89
all 3567
imp 3568 89
* 1 3565
+ 3570 17
= 1655 3571
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 3569 3576
imp 3577 89
= 1 512
refl 364
law 3580
subst 3579 364 5 3402 3581
subst 3578 5 364 3582 906
mp 3417 3563 3583
subst 3401 364 5 3402 3584
mp 2734 906 3585
intro 3586
mp 3315 3386 3587
intro 3588
dne 3589
intro 3590
intro 3591
gen 3592
gen 3593
mp 3075 3313 3594
intro 3595
intro 3596
mp 3097 906 906
intro 3598
intro 3599
mp 3099 906 3600
intro 3601
dne 3602
mp 3097 3597 3603
intro 3604
mp 3093 906 906
intro 3606
intro 3607
mp 3099 906 3608
intro 3609
dne 3610
mp 3093 3605 3611
intro 3612
mp 3100 3613 906
mp 3312 906 3614
intro 3615
gen 3616
mp 3102 3305 3617
intro 3618
dne 3619
mp 3078 906 3620
intro 3621
gen 3622
mp 3054 3071 3623
intro 3624
dne 3625
mp 3052 906 3626
intro 3627
gen 3628
mp 2992 3041 3629
intro 3630
dne 3631
intro 3632
= 25 168
imp 3634 89
all 3635
imp 3636 89
imp 186 108
imp 3637 3638
spec 124 193 3247
spec 3639 17 3640
spec 102 1 906
mp 102 3641 3642
mp 423 3643 906
mp 264 3633 3644
intro 3645
intro 3646
gen 3647
mp 3016 3040 3648
mp 2995 3003 3649
intro 3650
intro 3651
intro 3652
gen 3653
gen 3654
gen 3655
gen 3656
mp 664 2982 3657
intro 3658
+ 470 5
= 3660 364
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 616 3665
imp 3666 89
+ 470 17
= 3668 364
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 460 3673
imp 3674 89
= 665 3080
imp 3676 89
all 3677
imp 3678 89
* 3080 1
+ 3680 112
= 3681 512
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3679 3686
imp 3687 89
= 7 3080
imp 3689 89
all 3690
imp 3691 89
+ 3680 5
= 3693 512
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
imp 3692 3698
imp 3699 89
imp 3700 1834
imp 3688 3701
* 3115 1
+ 3703 17
= 3704 519
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
imp 3119 3709
imp 3710 89
= 7 3115
imp 3712 89
all 3713
imp 3714 89
+ 3703 5
= 3716 519
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
imp 3715 3721
imp 3722 89
imp 3723 104
imp 3711 3724
all 3725
= 587 690
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 586 3731
imp 3732 89
= 289 690
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 287 3738
imp 3739 89
imp 3740 104
imp 3733 3741
all 3742
all 3743
spec 606 127 906
spec 3744 302 3745
spec 3726 5 3746
spec 3702 1 3747
+ 3085 5
= 512 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 3692 3754
imp 3755 89
imp 3756 3700
* 514 1
+ 3758 5
= 3759 519
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 518 3764
imp 3765 89
imp 528 3766
all 3767
= 690 318
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 307 3773
imp 3774 89
= 309 690
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 307 3780
imp 3781 89
imp 3775 3782
all 3783
all 3784
spec 611 127 906
spec 3785 112 3786
spec 3768 17 3787
spec 3757 5 3788
mp 469 3789 906
mp 3675 3748 3790
spec 3757 1 3788
mp 624 3792 906
mp 3667 3791 3793
intro 3794
intro 3795
gen 3796
gen 3797
gen 3798
gen 3799
gen 3800
mp 631 3659 3801
intro 3802
mp 307 906 906
intro 3804
intro 3805
mp 324 906 3806
intro 3807
dne 3808
mp 307 906 3809
mp 322 906 906
intro 3811
intro 3812
mp 324 906 3813
intro 3814
dne 3815
spec 3670 1 906
* 428 5
+ 3818 17
= 3819 1
= 1 364
refl 127
law 3822
subst 3821 127 318 906 3823
= 3819 42
= 470 461
spec 66 303 906
spec 3826 1 3827
refl 309
law 3829
subst 3825 308 317 3828 3830
subst 3820 318 127 3824 3831
mp 310 3817 3832
intro 3833
mp 3672 906 3834
intro 3835
gen 3836
mp 321 3816 3837
intro 3838
dne 3839
mp 313 3810 3840
intro 3841
intro 3842
gen 3843
gen 3844
gen 3845
gen 3846
mp 612 3803 3847
intro 3848
imp 573 89
all 3850
= 112 17
+ 568 17
= 569 3853
+ 1 127
= 3855 2788
= 127 112
imp 3856 3857
+ 1 364
= 3859 13
= 364 5
imp 3860 3861
all 3862
spec 46 112 906
spec 3863 17 3864
spec 3858 568 3865
* 563 17
+ 3867 127
= 3868 1
= 512 1
* 563 1
+ 3871 112
+ 3867 112
= 3872 3873
= 1 5
imp 264 1834
imp 121 3876
spec 214 5 906
spec 3877 1 3878
= 665 563
imp 3880 89
all 3881
imp 3882 89
= 562 810
imp 3884 89
all 3885
imp 3886 89
+ 2458 112
= 3888 512
+ 3871 127
= 3890 512
imp 3891 204
imp 3889 3892
imp 3887 3893
= 2599 1179
imp 3895 89
all 3896
imp 3897 89
+ 2600 127
= 3899 519
* 810 1
+ 3901 364
= 3902 519
imp 3903 204
imp 3900 3904
imp 3898 3905
all 3906
= 2797 1218
imp 3908 89
all 3909
imp 3910 89
+ 2798 364
= 3912 690
* 1179 1
+ 3914 17
= 3915 690
imp 3916 204
imp 3913 3917
imp 3911 3918
all 3919
all 3920
= 562 1298
imp 3922 89
all 3923
imp 3924 89
* 1218 5
+ 3926 112
= 3927 723
* 1218 1
+ 3929 17
= 3930 723
imp 3931 204
imp 3928 3932
imp 3925 3933
all 3934
all 3935
all 3936
= 569 1373
= 572 1373
imp 3939 204
imp 3938 3940
imp 567 3941
all 3942
all 3943
all 3944
all 3945
spec 581 364 906
spec 3946 127 3947
spec 3937 17 3948
spec 3921 112 3949
spec 3907 1 3950
spec 3894 5 3951
mp 3883 3952 906
mp 573 3953 906
mp 570 3954 906
mp 108 3879 3955
= 2599 810
imp 3957 89
all 3958
imp 3959 89
= 3868 512
= 3872 512
imp 3962 264
imp 3961 3963
imp 3960 3964
= 2797 1179
imp 3966 89
all 3967
imp 3968 89
+ 2600 364
= 3970 519
+ 3901 127
= 3972 519
imp 3973 204
imp 3971 3974
imp 3969 3975
all 3976
= 1910 1218
imp 3978 89
all 3979
imp 3980 89
+ 2798 512
= 3982 690
imp 3983 3917
imp 3981 3984
all 3985
all 3986
spec 3937 112 3948
spec 3987 17 3988
spec 3977 5 3989
spec 3965 1 3990
mp 567 3991 906
mp 570 3992 906
mp 573 3993 906
mp 204 3956 3994
subst 1872 5 1 3995 1874
refl 1
law 3997
subst 3875 1 5 3996 3998
refl 3853
law 4000
subst 3874 5 1 3999 4001
= 1 3888
refl 572
law 4004
subst 4003 572 364 906 4005
subst 3870 572 3853 4002 4006
subst 3869 364 3853 4007 906
mp 3854 3866 4008
mp 3852 906 4009
intro 4010
gen 4011
mp 3851 906 4012
intro 4013
dne 4014
mp 37 906 4015
intro 4016
gen 4017
mp 590 906 4018
intro 4019
dne 4020
intro 4021
mp 598 906 906
intro 4023
intro 4024
mp 600 906 4025
intro 4026
dne 4027
mp 598 4022 4028
intro 4029
mp 287 906 906
intro 4031
intro 4032
mp 600 906 4033
intro 4034
dne 4035
mp 287 4030 4036
intro 4037
mp 601 4038 906
intro 4039
mp 591 906 906
intro 4041
intro 4042
mp 593 906 4043
intro 4044
dne 4045
mp 591 4040 4046
intro 4047
mp 586 906 906
intro 4049
intro 4050
mp 593 906 4051
intro 4052
dne 4053
mp 586 4048 4054
intro 4055
mp 594 4056 906
intro 4057
intro 4058
gen 4059
gen 4060
gen 4061
gen 4062
mp 607 3849 4063
intro 4064
s 3868
+ 4066 1
= 4067 3868
imp 4068 89
all 4069
imp 4070 89
spec 181 569 906
+ 3888 1
= 4073 3868
imp 4074 89
all 4075
imp 4076 89
= 4067 3888
imp 4078 89
all 4079
imp 4080 89
* 810 112
+ 4082 364
s 4083
+ 4084 1
* 810 17
+ 4086 127
= 4085 4087
imp 4088 89
all 4089
imp 4090 89
+ 4087 1
= 4092 5
imp 4093 89
all 4094
imp 4095 89
= 4085 5
imp 4097 89
all 4098
imp 4099 89
imp 4096 4100
imp 4091 4101
* 1179 127
+ 4103 512
s 4104
+ 4105 1
= 4106 17
imp 4107 89
all 4108
imp 4109 89
= 4106 5
imp 4111 89
all 4112
imp 4113 89
imp 108 4114
imp 4110 4115
all 4116
s 569
spec 125 4118 906
spec 4117 572 4119
spec 4102 569 4120
+ 3867 563
+ 4122 1
= 4123 3888
imp 4124 89
all 4125
imp 4126 89
= 4067 4122
imp 4128 89
all 4129
imp 4130 89
+ 4082 810
= 4085 4132
imp 4133 89
all 4134
imp 4135 89
+ 4132 1
= 4137 5
imp 4138 89
all 4139
imp 4140 89
imp 4141 4100
imp 4136 4142
+ 568 561
spec 4117 4144 4119
spec 4143 572 4145
+ 3867 561
+ 4147 1
= 4148 4122
imp 4149 89
all 4150
imp 4151 89
= 4067 4147
imp 4153 89
all 4154
imp 4155 89
+ 4082 563
= 4085 4157
imp 4158 89
all 4159
imp 4160 89
+ 4157 1
= 4162 5
imp 4163 89
all 4164
imp 4165 89
imp 4166 4100
imp 4161 4167
+ 568 283
spec 4117 4169 4119
spec 4168 4144 4170
= 4118 4169
= 4066 1
imp 4173 4100
spec 110 4118 906
spec 4174 4169 4175
= 1 4147
addS 568 112
law 4178
refl 4169
law 4180
subst 4177 4169 4118 4179 4181
mp 4172 4176 4182
mp 4156 4171 4183
+ 3867 1
= 4185 3867
imp 4186 89
all 4187
imp 4188 89
+ 4082 1
= 4190 4082
imp 4191 89
all 4192
imp 4193 89
= 2599 5
imp 4195 89
all 4196
imp 4197 89
+ 4082 5
= 4162 4199
imp 4200 89
all 4201
imp 4202 89
imp 4198 4203
imp 4194 4204
+ 4103 1
= 4206 4103
imp 4207 89
all 4208
imp 4209 89
+ 4103 17
+ 4211 1
+ 4103 5
= 4212 4213
imp 4214 89
all 4215
imp 4216 89
imp 108 4217
imp 4210 4218
all 4219
+ 2024 1
= 4221 112
imp 4222 89
all 4223
imp 4224 89
+ 2024 17
+ 4226 1
= 4227 135
imp 4228 89
all 4229
imp 4230 89
imp 108 4231
imp 4225 4232
all 4233
all 4234
spec 144 568 906
spec 4235 568 4236
spec 4220 283 4237
spec 4205 561 4238
spec 92 568 906
mp 4189 4239 4240
mp 567 4241 906
mp 4152 4184 4242
mp 4131 4146 4243
+ 2458 1
= 4245 3888
imp 4246 89
all 4247
imp 4248 89
= 4123 2458
imp 4250 89
all 4251
imp 4252 89
= 4137 4086
imp 4254 89
all 4255
imp 4256 89
+ 4086 1
= 4258 5
imp 4259 89
all 4260
imp 4261 89
imp 4262 4141
imp 4257 4263
+ 4103 1179
+ 4265 1
= 4266 17
imp 4267 89
all 4268
imp 4269 89
= 4266 5
imp 4271 89
all 4272
imp 4273 89
imp 108 4274
imp 4270 4275
all 4276
spec 125 4144 906
spec 4277 571 4278
spec 4264 572 4279
* 563 168
+ 4281 1
= 4282 2458
imp 4283 89
all 4284
imp 4285 89
= 4123 4281
imp 4287 89
all 4288
imp 4289 89
* 810 283
= 4137 4291
imp 4292 89
all 4293
imp 4294 89
+ 4291 1
= 4296 5
imp 4297 89
all 4298
imp 4299 89
imp 4300 4141
imp 4295 4301
* 561 6
spec 4277 4303 4278
spec 4302 571 4304
= 4144 4303
= 4122 1
imp 4307 4141
spec 110 4144 906
spec 4308 4303 4309
= 1 4281
mulS 561 5
law 4312
refl 4303
law 4314
subst 4311 4303 4144 4313 4315
mp 4306 4310 4316
mp 4290 4305 4317
= 2599 563
imp 4319 89
all 4320
imp 4321 89
= 2797 810
imp 4323 89
all 4324
imp 4325 89
= 4296 2600
imp 4327 89
all 4328
imp 4329 89
imp 1141 4330
imp 4326 4331
= 1910 1179
imp 4333 89
all 4334
imp 4335 89
* 1179 17
+ 4337 1
= 4338 2798
imp 4339 89
all 4340
imp 4341 89
imp 108 4342
imp 4336 4343
all 4344
= 1923 112
imp 4346 89
all 4347
imp 4348 89
* 1218 17
+ 4350 1
= 4351 148
imp 4352 89
all 4353
imp 4354 89
imp 108 4355
imp 4349 4356
all 4357
all 4358
spec 157 561 906
spec 4359 561 4360
spec 4345 6 4361
spec 4332 1 4362
spec 92 561 906
mp 4322 4363 4364
mp 186 4365 906
mp 4286 4318 4366
mp 4253 4280 4367
= 572 572
spec 4247 17 906
mp 4369 4370 4005
intro 4371
mp 4249 4368 4372
mp 4127 4244 4373
mp 4081 4121 4374
= 572 569
= 3888 1
imp 4377 4096
spec 110 572 906
spec 4378 569 4379
= 1 3868
refl 569
law 4382
subst 4381 569 364 906 4383
subst 4377 364 569 4384 906
mp 4376 4380 4385
mp 4077 4375 4386
mp 4071 4072 4387
intro 4388
imp 204 89
spec 559 1 906
spec 558 5 4391
mp 4390 4392 906
mp 186 4389 4393
intro 4394
dne 4395
intro 4396
intro 4397
intro 4398
gen 4399
gen 4400
gen 4401
gen 4402
gen 4403
gen 4404
mp 582 4065 4405
intro 4406
imp 3875 89
spec 210 1 906
spec 209 5 4409
imp 272 264
spec 206 5 906
spec 4411 1 4412
mp 200 4413 906
mp 204 4410 4414
imp 1834 121
spec 110 5 906
spec 4416 1 4417
subst 3875 1 5 906 3998
mp 104 4418 4419
mp 108 906 4420
intro 4421
mp 4408 4415 4422
intro 4423
gen 4424
gen 4425
mp 560 4407 4426
intro 4427
+ 5 317
= 4429 127
spec 3242 317 906
* 5 428
+ 17 4432
= 4433 1
= 25 42
spec 15 5 906
spec 4435 317 4436
subst 4434 318 127 3824 4437
mp 4430 4431 4438
intro 4439
mp 3244 906 4440
intro 4441
gen 4442
mp 321 3816 4443
intro 4444
dne 4445
intro 4446
gen 4447
gen 4448
gen 4449
gen 4450
mp 557 4428 4451
intro 4452
= 7 127
imp 4454 89
all 4455
imp 4456 89
* 6 364
s 4458
* 4459 1
* 3080 17
s 4461
= 4460 4462
imp 4463 89
all 4464
imp 4465 89
imp 4457 4466
all 4467
imp 4468 89
all 4469
imp 204 368
imp 229 4471
all 4472
* 6 512
s 4474
* 4475 1
* 1598 17
s 4477
= 4476 4478
imp 4479 89
all 4480
imp 4481 89
imp 423 4482
all 4483
imp 4484 89
all 4485
imp 4486 89
imp 4473 4487
imp 359 4488
spec 442 17 906
spec 4489 5 4490
mp 493 4491 906
mp 500 4492 906
+ 3085 112
= 5 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 3679 4499
imp 4500 89
imp 699 2734
imp 683 4502
all 4503
all 4504
imp 4505 89
imp 4501 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
s 3818
* 427 364
+ 4513 17
* 4512 4514
+ 364 4515
= 4516 462
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 460 4521
imp 4522 89
* 3115 112
s 4524
* 3114 519
+ 4526 127
* 4525 4527
+ 519 4528
= 4529 521
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 518 4534
imp 4535 89
imp 528 4536
imp 511 4537
all 4538
all 4539
imp 4540 89
imp 4523 4541
imp 4542 89
s 308
* 302 127
+ 4545 5
* 4544 4546
+ 127 4547
spec 4509 4548 906
= 25 427
imp 4550 89
all 4551
imp 4552 89
imp 121 1843
spec 175 5 906
spec 4554 302 4555
= 128 427
imp 4557 89
all 4558
imp 4559 89
= 25 127
imp 4561 89
all 4562
imp 4563 89
= 113 364
imp 4565 89
all 4566
imp 4567 89
imp 2500 121
imp 4568 4569
= 128 17
imp 4571 89
all 4572
imp 4573 89
imp 108 635
imp 4574 4575
all 4576
spec 125 5 906
spec 4577 112 4578
spec 4570 302 4579
mp 4564 4580 906
+ 1477 1
= 4582 427
imp 4583 89
all 4584
imp 4585 89
= 128 1477
imp 4587 89
all 4588
imp 4589 89
* 51 364
= 2496 4591
imp 4592 89
all 4593
imp 4594 89
+ 4591 1
= 4596 5
imp 4597 89
all 4598
imp 4599 89
imp 4600 2500
imp 4595 4601
= 2508 17
imp 4603 89
all 4604
imp 4605 89
imp 108 2512
imp 4606 4607
all 4608
spec 125 112 906
spec 4609 932 4610
spec 4602 302 4611
= 112 932
imp 3472 2500
spec 110 112 906
spec 4614 932 4615
= 1 1477
spec 56 112 906
refl 932
law 4619
subst 4617 932 112 4618 4620
mp 4613 4616 4621
mp 4590 4612 4622
= 128 127
imp 4624 89
all 4625
imp 4626 89
= 216 283
imp 4628 89
all 4629
imp 4630 89
= 216 561
imp 4632 89
all 4633
imp 4634 89
= 4596 568
imp 4636 89
all 4637
imp 4638 89
imp 2500 4639
imp 4635 4640
= 216 563
imp 4642 89
all 4643
imp 4644 89
+ 1492 1
= 4646 2458
imp 4647 89
all 4648
imp 4649 89
imp 108 4650
imp 4645 4651
all 4652
= 4646 148
imp 4654 89
all 4655
imp 4656 89
imp 108 4657
imp 493 4658
all 4659
all 4660
spec 157 51 906
spec 4661 168 4662
spec 4653 112 4663
spec 4641 112 4664
spec 220 17 906
mp 4631 4665 4666
spec 92 112 906
mp 4627 4667 4668
mp 4586 4623 4669
mp 4560 4581 4670
mp 4553 4556 4671
mp 460 906 4672
* 1 4546
+ 4674 127
* 4675 303
+ 4676 5
= 4548 4677
spec 4518 4675 906
s 470
* 4680 4514
+ 364 4681
* 1 4514
+ 4683 364
* 4684 428
+ 4685 17
= 4682 4686
s 3680
* 3079 512
+ 4689 5
* 4688 4690
+ 512 4691
* 1 4690
+ 4693 512
* 4694 3080
+ 4695 5
= 4692 4696
all 4697
s 3703
* 3114 17
+ 4700 5
* 4699 4701
+ 17 4702
* 1 4701
+ 4704 17
* 4705 3115
+ 4706 5
= 4703 4707
all 4708
all 4709
spec 455 302 906
spec 4710 127 4711
spec 4698 5 4712
spec 4687 1 4713
mp 4678 4679 4714
intro 4715
mp 4520 4673 4716
intro 4717
mp 4523 906 4718
= 3758 4528
imp 4720 89
all 4721
imp 4722 89
* 2188 1
= 4724 5
imp 4725 89
all 4726
imp 4727 89
+ 690 5
= 4729 2225
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 2224 4734
imp 4735 89
imp 4728 4736
imp 2232 4737
+ 4689 112
* 4462 4739
= 169 2234
imp 4741 89
all 4742
imp 4743 89
+ 2239 17
= 723 4745
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
imp 4744 4750
imp 4751 89
* 2234 1
= 4753 5
imp 4754 89
all 4755
imp 4756 89
+ 723 5
= 4758 4745
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
imp 4744 4763
imp 4764 89
imp 4757 4765
imp 4752 4766
all 4767
= 169 2874
imp 4769 89
all 4770
imp 4771 89
+ 2879 17
= 1373 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 4772 4778
imp 4779 89
* 2874 1
= 4781 5
imp 4782 89
all 4783
imp 4784 89
+ 1373 5
= 4786 4773
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
imp 4772 4791
imp 4792 89
imp 4785 4793
imp 4780 4794
all 4795
all 4796
= 1655 462
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
imp 460 4802
imp 4803 89
+ 1655 5
= 4805 462
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 460 4810
imp 4811 89
imp 474 4812
imp 4804 4813
all 4814
all 4815
all 4816
spec 488 512 906
spec 4817 364 4818
spec 4797 5 4819
spec 4768 1 4820
spec 4738 4740 4821
mp 528 4822 906
= 3758 4525
imp 4824 89
all 4825
imp 4826 89
* 810 519
s 4828
* 4829 127
s 4830
= 4724 4831
imp 4832 89
all 4833
imp 4834 89
* 4831 5
= 4724 4836
imp 4837 89
all 4838
imp 4839 89
imp 4835 4840
= 4753 17
imp 4842 89
all 4843
imp 4844 89
= 4753 69
imp 4846 89
all 4847
imp 4848 89
imp 4845 4849
all 4850
spec 249 4459 906
spec 4851 4462 4852
spec 4841 4739 4853
= 7 512
imp 4855 89
all 4856
imp 4857 89
* 6 519
s 4859
* 4860 1
= 4861 4831
imp 4862 89
all 4863
imp 4864 89
imp 4858 4865
spec 4866 5 906
mp 511 4867 906
mp 4827 4854 4868
mp 4723 4823 4869
intro 4870
intro 4871
gen 4872
gen 4873
mp 4540 4719 4874
intro 4875
mp 4543 4549 4876
intro 4877
mp 4511 906 4878
intro 4879
gen 4880
mp 4470 4493 4881
intro 4882
dne 4883
intro 4884
intro 4885
intro 4886
gen 4887
gen 4888
gen 4889
gen 4890
mp 552 4453 4891
intro 4892
mp 460 906 906
intro 4894
intro 4895
mp 468 906 4896
intro 4897
dne 4898
mp 460 906 4899
mp 466 906 906
intro 4901
intro 4902
mp 468 906 4903
intro 4904
dne 4905
+ 512 17
= 4907 4494
imp 4908 89
all 4909
imp 4910 89
= 3680 17
imp 4912 89
all 4913
+ 519 112
+ 3120 127
= 4915 4916
imp 4917 89
all 4918
imp 4919 89
* 8 3080
+ 4921 112
= 4907 4922
spec 4918 8 906
* 18 3115
+ 4925 127
= 2788 4926
* 5 3080
+ 4928 112
= 1 519
refl 512
law 4931
subst 4930 512 4929 906 4932
* 17 3115
+ 4934 127
+ 4935 1
= 4936 4926
= 1 112
* 3115 5
= 1 4939
refl 3680
law 4941
subst 4940 3680 17 906 4942
refl 17
law 4944
subst 4938 17 3680 4943 4945
+ 4935 4939
= 4947 1
* 127 364
* 1 4949
* 1 364
* 5 4949
* 5 364
+ 4953 112
+ 4952 4954
+ 5 4955
+ 4951 4956
+ 4950 4957
+ 1 4958
= 1 4926
= 4926 1
+ 4952 4953
+ 5 4962
+ 4951 4963
+ 4950 4964
+ 1 4965
+ 4966 112
* 364 512
* 5 4968
* 5 512
* 17 4968
* 17 512
+ 4971 4972
+ 17 4973
+ 4970 4974
+ 4969 4975
+ 5 4976
+ 4977 127
= 4978 1
+ 4965 112
+ 1 4980
+ 4976 127
+ 5 4982
= 4983 8
= 4982 1
+ 4964 112
+ 4950 4986
+ 4975 127
+ 4969 4988
+ 4969 1
= 4989 4990
= 4988 1
+ 4963 112
+ 4951 4993
+ 4974 127
+ 4970 4995
+ 4970 1
= 4996 4997
= 4995 1
+ 4962 112
+ 5 5000
+ 4973 127
+ 17 5002
= 5003 25
+ 4973 1
+ 4972 1
+ 4971 5006
= 5005 5007
* 512 519
* 112 5009
+ 5010 5
+ 5011 1
+ 5010 8
= 5012 5013
all 5014
spec 23 4952 906
spec 5015 4953 5016
spec 5008 112 5017
refl 5001
law 5019
subst 5004 5000 4955 5018 5020
+ 4974 1
+ 17 5005
= 5022 5023
+ 112 8
= 159 5025
all 5026
spec 23 5 906
spec 5027 4962 5028
spec 5024 112 5029
subst 4999 5001 4956 5021 5030
refl 4994
law 5032
subst 4998 4993 4956 5031 5033
+ 4975 1
+ 4970 5022
= 5035 5036
* 17 519
+ 5038 5
+ 5039 1
+ 5038 8
= 5040 5041
all 5042
spec 23 4951 906
spec 5043 4963 5044
spec 5037 112 5045
subst 4992 4994 4957 5034 5046
refl 4987
law 5048
subst 4991 4986 4957 5047 5049
+ 4976 1
+ 4969 5035
= 5051 5052
* 17 5009
+ 5054 5
+ 5055 1
+ 5054 8
= 5056 5057
all 5058
spec 23 4950 906
spec 5059 4964 5060
spec 5053 112 5061
subst 4985 4987 4958 5050 5062
refl 4981
law 5064
subst 4984 4980 4958 5063 5065
+ 4977 1
+ 5 5051
= 5067 5068
spec 23 1 906
spec 22 4965 5070
spec 5069 112 5071
subst 4979 4981 4959 5066 5072
= 4926 3855
= 4925 1
+ 4949 364
+ 51 5076
* 13 5077
+ 5 17
+ 4968 512
+ 51 5080
* 5079 5081
= 5082 1
+ 4950 4951
+ 1 5084
+ 5085 4963
+ 4969 4970
+ 5 5087
+ 5088 4974
= 5089 1
+ 5084 4963
+ 1 5091
+ 5087 4974
+ 5 5093
= 5094 8
+ 5087 1
+ 4969 4997
= 5096 5097
spec 5059 4951 5060
spec 5098 4963 5099
refl 5092
law 5101
subst 5095 5091 4965 5100 5102
+ 5088 1
+ 5 5096
= 5104 5105
spec 22 5084 5070
spec 5106 4963 5107
subst 5090 5092 4966 5103 5108
* 1 5077
* 5 5077
+ 5110 5111
* 5 5081
* 17 5081
+ 5113 5114
= 5115 1
+ 5085 5111
+ 5088 5114
= 5118 5104
= 5114 1
* 5 51
* 5 5076
+ 5121 5122
* 17 51
* 17 5080
+ 5124 5125
= 5126 1
+ 5 5122
+ 17 5125
= 5129 25
+ 4968 1
* 17 5131
+ 4971 70
= 5132 5133
* 112 8
+ 148 238
= 5135 5136
all 5137
spec 74 5 906
spec 5138 4949 5139
spec 5134 364 5140
refl 5128
law 5142
subst 5130 5122 4962 5141 5143
+ 1 5125
= 5126 5145
spec 53 5 906
refl 5123
law 5148
subst 5146 5121 5 5147 5149
subst 5127 5128 4963 5144 5150
* 17 216
+ 5124 70
= 5152 5153
spec 5138 51 5139
spec 5154 5076 5155
subst 5120 5123 4963 5151 5156
refl 5117
law 5158
subst 5119 5111 4963 5157 5159
+ 1 5114
= 5115 5161
= 5113 1
* 1 5076
+ 52 5164
* 5 5080
+ 5121 5166
= 5167 1
+ 1 5164
+ 5 5166
= 5170 8
* 5 5131
+ 4969 59
= 5172 5173
spec 74 1 906
spec 73 4949 5175
spec 5174 364 5176
refl 5169
law 5178
subst 5171 5164 5084 5177 5179
+ 1 5166
= 5167 5181
spec 53 1 906
refl 5165
law 5184
subst 5182 52 1 5183 5185
subst 5168 5169 5085 5180 5186
* 5 216
+ 5121 59
= 5188 5189
spec 73 51 5175
spec 5190 5076 5191
subst 5163 5165 5085 5187 5192
refl 5112
law 5194
subst 5162 5110 5085 5193 5195
subst 5116 5117 5086 5160 5196
* 5079 1
+ 59 70
= 5198 5199
spec 80 1 906
spec 79 5 5201
spec 5200 5077 5202
subst 5083 5112 5086 5197 5203
subst 5083 5086 4966 5109 5204
* 13 3080
* 5079 3115
= 5207 5198
= 3115 1
+ 5076 51
+ 5080 51
= 5211 1
+ 51 364
+ 4949 5213
+ 4968 216
+ 51 5131
= 5215 5216
+ 5009 8
+ 5009 1
+ 5 5219
= 5218 5220
all 5221
spec 34 4949 906
spec 5222 51 5223
spec 5217 364 5224
+ 364 51
+ 4949 5226
+ 512 51
+ 4968 5228
= 5229 5131
+ 1 512
= 2508 5231
spec 15 364 906
spec 5232 51 5233
refl 5227
law 5235
subst 5230 5226 5213 5234 5236
+ 5080 1
+ 4968 2508
= 5238 5239
+ 5009 5
+ 5241 1
= 5242 5218
all 5243
spec 23 4949 906
spec 5244 364 5245
spec 5240 51 5246
subst 5212 5227 5214 5237 5247
subst 5212 5214 5077 5225 5248
s 5076
= 1 5211
+ 5076 0
s 5252
+ 5080 0
s 5254
= 5255 193
add0 5076
law 5257
refl 5253
law 5259
subst 5256 5252 5076 5258 5260
addS 5076 0
law 5262
subst 5212 5253 5250 5261 5263
refl 5210
law 5265
subst 5251 5210 5250 5264 5266
= 3115 193
= 3114 1
+ 51 127
* 5270 364
* 5213 512
= 5272 1
+ 364 4949
spec 5232 4949 5233
+ 4591 4949
* 51 512
+ 5277 4968
+ 1 4968
= 5278 5279
spec 56 364 906
refl 5276
law 5282
subst 5280 4591 364 5281 5283
* 5213 1
* 364 1
+ 55 5286
= 5285 5287
+ 51 5
* 5289 1
+ 55 59
= 5290 5291
all 5292
spec 80 51 906
spec 5293 127 5294
spec 5288 364 5295
subst 5273 5276 5274 5284 5296
subst 5273 5274 5076 5275 5297
* 1 512
= 3114 5299
= 563 1
+ 127 51
= 2496 3859
spec 15 127 906
spec 5303 51 5304
= 1 5226
= 5226 1
+ 127 0
s 5308
+ 364 0
s 5310
= 5311 193
add0 127
law 5313
refl 5309
law 5315
subst 5312 5308 127 5314 5316
addS 127 0
law 5318
subst 5307 5309 561 5317 5319
refl 5302
law 5321
subst 5306 5302 561 5320 5322
subst 5301 5302 5270 5305 5323
refl 3079
law 5325
subst 5300 561 5270 5324 5326
subst 5269 5271 5076 5298 5327
refl 3080
law 5329
subst 5268 3079 5076 5328 5330
subst 5209 5250 5210 5267 5331
subst 5209 5210 5077 5249 5332
refl 5206
law 5334
subst 5208 3080 5077 5333 5335
= 4925 3120
spec 4435 1 4436
refl 4921
law 5339
subst 5337 8 13 5338 5340
subst 5075 5206 5078 5336 5341
subst 5075 5078 4966 5205 5342
refl 4922
law 5344
subst 5074 4921 4966 5343 5345
subst 4961 4967 4959 5073 5346
subst 4960 4922 4959 5347 5345
+ 4956 5085
+ 4972 127
+ 4971 5350
+ 17 5351
+ 5352 5088
= 5353 1
+ 4951 4955
+ 4950 5355
+ 1 5356
+ 5 5357
+ 4970 5351
+ 4969 5359
+ 5 5360
+ 17 5361
= 5362 1
+ 5 5356
+ 1 5364
+ 17 5360
+ 5 5366
= 5367 8
= 5366 1
+ 5 5355
+ 4950 5370
+ 17 5359
+ 4969 5372
= 5373 4990
+ 17 4997
+ 4970 25
= 5375 5376
+ 5 113
= 5025 5378
all 5379
spec 34 5 906
spec 5380 4951 5381
spec 5377 4955 5382
refl 5371
law 5384
subst 5374 5370 4957 5383 5385
+ 17 4990
+ 4969 25
= 5387 5388
spec 5380 4950 5381
spec 5389 5355 5390
subst 5369 5371 4958 5386 5391
refl 5365
law 5393
subst 5368 5364 4958 5392 5394
spec 5380 1 5381
spec 32 5356 5396
subst 5363 5365 4959 5395 5397
+ 4955 5085
+ 5 5399
+ 5351 5088
+ 17 5401
= 5402 25
= 5401 1
+ 4951 4954
+ 4950 5405
+ 1 5406
+ 4952 5407
+ 4970 5350
+ 4969 5409
+ 5 5410
+ 4971 5411
= 5412 1
+ 4952 5406
+ 1 5414
+ 4971 5410
+ 5 5416
= 5417 8
= 5416 1
+ 4952 5405
+ 4950 5420
+ 4971 5409
+ 4969 5422
= 5423 4990
+ 4971 4997
+ 4971 1
+ 4970 5426
= 5425 5427
+ 5010 1
+ 5 5429
= 5013 5430
all 5431
spec 34 4952 906
spec 5432 4951 5433
spec 5428 4954 5434
refl 5421
law 5436
subst 5424 5420 5355 5435 5437
+ 4971 4990
+ 4969 5426
= 5439 5440
spec 5432 4950 5433
spec 5441 5405 5442
subst 5419 5421 5356 5438 5443
refl 5415
law 5445
subst 5418 5414 5356 5444 5446
+ 4971 8
+ 5 5426
= 5448 5449
spec 5432 1 5433
spec 5450 5406 5451
subst 5413 5415 5357 5447 5452
+ 4954 5085
+ 4952 5454
+ 5350 5088
+ 4971 5456
= 5457 5426
= 5456 1
+ 4951 112
+ 4950 5460
+ 1 5461
+ 4953 5462
+ 4970 127
+ 4969 5464
+ 5 5465
+ 4972 5466
= 5467 1
+ 4953 5461
+ 1 5469
+ 4972 5465
+ 5 5471
= 5472 8
= 5471 1
+ 4953 5460
+ 4950 5475
+ 4972 5464
+ 4969 5477
= 5478 4990
+ 4972 4997
+ 4970 5006
= 5480 5481
* 112 519
+ 5483 8
+ 5483 1
+ 5 5485
= 5484 5486
all 5487
spec 34 4953 906
spec 5488 4951 5489
spec 5482 112 5490
refl 5476
law 5492
subst 5479 5475 5405 5491 5493
+ 4972 4990
+ 4969 5006
= 5495 5496
spec 5488 4950 5489
spec 5497 5460 5498
subst 5474 5476 5406 5494 5499
refl 5470
law 5501
subst 5473 5469 5406 5500 5502
+ 4972 8
+ 5 5006
= 5504 5505
spec 5488 1 5489
spec 5506 5461 5507
subst 5468 5470 5407 5503 5508
+ 112 5085
+ 4953 5510
+ 127 5088
+ 4972 5512
= 5513 5006
= 5512 1
+ 112 5084
+ 1 5516
+ 127 5087
+ 5 5518
= 5519 8
= 5518 1
+ 112 4951
+ 4950 5522
+ 127 4970
+ 4969 5524
= 5525 4990
= 128 3855
spec 15 112 906
spec 5527 4951 5528
refl 5523
law 5530
subst 5526 5522 5460 5529 5531
+ 127 4990
+ 4969 128
= 5533 5534
+ 364 8
+ 5 2496
= 5536 5537
all 5538
spec 34 112 906
spec 5539 4950 5540
spec 5535 4951 5541
subst 5521 5523 5461 5532 5542
refl 5517
law 5544
subst 5520 5516 5461 5543 5545
+ 127 8
+ 5 128
= 5547 5548
spec 5539 1 5540
spec 5549 5084 5550
subst 5515 5517 5462 5546 5551
refl 5511
law 5553
subst 5514 5510 5462 5552 5554
+ 5350 1
+ 4972 128
= 5556 5557
+ 5483 5
+ 5559 1
= 5560 5484
all 5561
spec 23 4953 906
spec 5562 112 5563
spec 5558 5085 5564
subst 5459 5511 5463 5555 5565
subst 5459 5463 5407 5509 5566
refl 5455
law 5568
subst 5458 5454 5407 5567 5569
+ 5351 1
+ 4971 5556
= 5571 5572
spec 5015 4954 5016
spec 5573 5085 5574
subst 5404 5455 5408 5570 5575
subst 5404 5408 5357 5453 5576
refl 5400
law 5578
subst 5403 5399 5357 5577 5579
+ 5352 1
+ 17 5571
= 5581 5582
spec 5027 4955 5028
spec 5583 5085 5584
subst 5354 5400 5358 5580 5585
subst 5354 5358 4959 5398 5586
+ 4956 3680
+ 5352 4939
= 5589 5581
= 4939 1
* 5077 1
* 5081 5
= 5593 1
* 5076 1
+ 55 5595
* 5080 5
+ 760 5597
= 5598 1
+ 1 5595
+ 5 5597
= 5601 8
= 5597 1
* 4949 1
+ 5604 5286
* 4968 5
* 512 5
+ 5606 5607
= 5608 1
+ 4950 5286
+ 4969 5607
= 5611 4990
* 512 1
= 5613 5299
spec 66 364 906
spec 5614 1 5615
refl 5610
law 5617
subst 5612 5286 4951 5616 5618
+ 1 5607
= 5608 5620
= 5606 1
* 127 4951
* 364 4970
= 5624 1
* 1 127
* 5626 364
* 4953 1
* 5 5286
= 5628 5629
spec 86 1 906
spec 85 127 5631
spec 5630 364 5632
* 127 1
* 5634 364
* 364 5
* 5636 512
= 5637 5299
= 5286 4951
spec 66 127 906
spec 5639 1 5640
refl 5635
law 5642
subst 5638 5634 5626 5641 5643
= 1 5637
* 5636 1
* 364 59
= 5646 5647
* 5607 1
* 512 59
= 5649 5650
all 5651
spec 86 127 906
spec 5652 1 5653
spec 5648 364 5654
subst 5645 5635 5623 5655 5643
subst 5625 5635 5627 5644 5656
subst 5625 5627 4950 5633 5657
* 127 5286
* 364 5607
= 5660 5286
refl 5659
law 5662
subst 5661 5286 4951 5616 5663
* 4968 1
* 364 5613
= 5665 5666
spec 5652 364 5653
spec 5667 1 5668
subst 5622 5659 5623 5664 5669
subst 5622 5623 4950 5658 5670
refl 5605
law 5672
subst 5621 5604 4950 5671 5673
subst 5609 5610 5084 5619 5674
* 5080 1
+ 5665 5613
= 5676 5677
* 5241 1
* 5009 1
+ 5680 59
= 5679 5681
all 5682
spec 80 4949 906
spec 5683 364 5684
spec 5678 1 5685
subst 5603 5605 5084 5675 5686
refl 5600
law 5688
subst 5602 5595 5084 5687 5689
+ 1 5597
= 5598 5691
spec 56 1 906
refl 5596
law 5694
subst 5692 55 1 5693 5695
subst 5599 5600 5085 5690 5696
* 5081 1
+ 55 5676
= 5698 5699
spec 5293 5076 5294
spec 5700 1 5701
subst 5594 5596 5085 5697 5702
= 4939 64
subst 5704 3080 5077 5333 4942
subst 5591 5592 5085 5703 5705
refl 5588
law 5707
subst 5590 3680 5085 5706 5708
+ 1 4939
= 4947 5710
= 4935 1
= 4935 3855
= 4934 1
= 4934 70
refl 4928
law 5716
subst 5715 3080 5077 5333 5717
subst 5714 5111 4963 5157 5718
refl 4929
law 5720
subst 5713 4928 4963 5719 5721
subst 5712 4993 4956 5031 5722
+ 4929 3680
refl 5724
law 5725
subst 5711 4929 4956 5723 5726
subst 4948 5588 5349 5709 5727
subst 4948 5349 4959 5587 5728
subst 4948 4959 4922 5348 5729
subst 4937 3680 17 4946 5730
subst 4927 4929 512 4933 5731
mp 4923 4924 5732
intro 5733
mp 4920 906 5734
intro 5735
gen 5736
mp 4914 906 5737
intro 5738
dne 5739
mp 4911 906 5740
intro 5741
gen 5742
mp 465 4906 5743
intro 5744
dne 5745
mp 479 4900 5746
intro 5747
intro 5748
intro 5749
gen 5750
gen 5751
gen 5752
gen 5753
gen 5754
mp 489 4893 5755
intro 5756
* 127 112
+ 5758 17
* 666 5759
+ 112 5760
= 5761 1
* 5 112
* 1 5763
* 17 112
* 1 5765
* 112 112
* 17 5767
* 1 5768
+ 17 5765
+ 5 5770
+ 5769 5771
+ 5766 5772
+ 5764 5773
+ 64 5774
* 5 5759
+ 5776 112
* 5777 561
+ 5778 17
= 1 5779
= 5779 1
+ 5769 5770
+ 5766 5782
+ 5764 5783
+ 64 5784
+ 5785 5
* 5 17
* 17 127
* 5 5788
* 112 127
* 5 5790
* 127 127
* 112 5792
* 5 5793
+ 112 5790
+ 5794 5795
+ 5791 5796
+ 5789 5797
+ 5787 5798
+ 5799 17
= 5800 1
+ 5784 5
+ 64 5802
+ 5798 17
+ 5787 5804
+ 5787 1
= 5805 5806
= 5804 1
+ 5783 5
+ 5764 5809
+ 5797 17
+ 5789 5811
+ 5789 1
= 5812 5813
= 5811 1
+ 5782 5
+ 5766 5816
+ 5796 17
+ 5791 5818
+ 5791 1
= 5819 5820
= 5818 1
+ 5770 5
+ 5769 5823
+ 5795 17
+ 5794 5825
+ 5794 1
= 5826 5827
= 5825 1
+ 5 5765
+ 17 5830
+ 112 25
+ 17 113
= 5832 5833
all 5549
spec 34 17 906
spec 5835 5 5836
spec 5834 5765 5837
+ 5765 5
+ 17 5839
+ 5790 17
+ 112 5841
= 5842 113
+ 5790 1
+ 1 5790
= 5844 5845
spec 15 5765 906
spec 5846 5 5847
refl 5840
law 5849
subst 5843 5839 5830 5848 5850
+ 5795 1
+ 112 5844
= 5852 5853
+ 2586 1
= 5855 5547
all 5856
spec 23 17 906
spec 5857 5765 5858
spec 5854 5 5859
subst 5829 5840 5831 5851 5860
subst 5829 5831 5771 5838 5861
refl 5824
law 5863
subst 5828 5823 5771 5862 5864
+ 5796 1
+ 5794 5852
= 5866 5867
* 364 364
* 127 5869
* 17 5870
+ 5871 5
+ 5872 1
+ 5871 8
= 5873 5874
all 5875
spec 23 5769 906
spec 5876 5770 5877
spec 5868 5 5878
subst 5822 5824 5772 5865 5879
refl 5817
law 5881
subst 5821 5816 5772 5880 5882
+ 5797 1
+ 5791 5866
= 5884 5885
* 17 4949
+ 5887 5
+ 5888 1
+ 5887 8
= 5889 5890
all 5891
spec 23 5766 906
spec 5892 5782 5893
spec 5886 5 5894
subst 5815 5817 5773 5883 5895
refl 5810
law 5897
subst 5814 5809 5773 5896 5898
+ 5798 1
+ 5789 5884
= 5900 5901
* 112 364
* 17 5903
+ 5904 5
+ 5905 1
+ 5904 8
= 5906 5907
all 5908
spec 23 5764 906
spec 5909 5783 5910
spec 5902 5 5911
subst 5808 5810 5774 5899 5912
refl 5803
law 5914
subst 5807 5802 5774 5913 5915
+ 5799 1
+ 5787 5900
= 5917 5918
+ 5839 1
+ 5765 8
= 5920 5921
all 5922
spec 23 64 906
spec 5923 5784 5924
spec 5919 5 5925
subst 5801 5803 5775 5916 5926
= 5779 42
= 5778 1
+ 5766 17
+ 64 5930
+ 51 112
* 5931 5932
+ 5791 112
+ 5787 5934
* 5935 5270
= 5936 1
+ 64 5764
+ 5938 5783
+ 5787 5789
+ 5940 1
+ 5787 5813
= 5941 5942
spec 5923 5764 5924
spec 5943 5783 5944
* 64 5932
* 5930 5932
+ 5946 5947
* 5787 5270
* 5934 5270
+ 5949 5950
= 5951 1
+ 5938 5947
+ 5940 5950
= 5954 5941
= 5950 1
+ 5766 5769
+ 5957 5770
+ 5791 5794
+ 5959 1
+ 5791 5827
= 5960 5961
spec 5892 5769 5893
spec 5962 5770 5963
* 5766 5932
* 17 5932
+ 5965 5966
* 5791 5270
* 112 5270
+ 5968 5969
= 5970 1
+ 5957 5966
+ 5959 5969
= 5973 5960
= 5969 1
+ 5124 5765
* 112 51
+ 5977 5790
= 5978 5845
spec 53 17 906
refl 5976
law 5981
subst 5979 5124 17 5980 5982
* 112 216
+ 5977 238
= 5984 5985
* 127 8
* 127 5
+ 5988 5634
= 5987 5989
all 5990
spec 74 17 906
spec 5991 51 5992
spec 5986 112 5993
subst 5975 5976 5770 5983 5994
refl 5972
law 5996
subst 5974 5966 5770 5995 5997
+ 1 5969
= 5970 5999
= 5968 1
* 5766 51
* 5766 112
+ 6002 6003
* 5791 51
* 5791 127
+ 6005 6006
= 6007 1
+ 5766 6003
+ 5791 6006
= 6010 5820
= 6006 1
* 5765 112
* 1 6013
* 5790 127
* 5 6015
= 6016 59
* 5790 1
* 112 5634
= 6018 6019
* 5988 1
* 127 59
= 6021 6022
all 6023
spec 86 17 906
spec 6024 112 6025
spec 6020 112 6026
refl 6014
law 6028
subst 6017 6013 5768 6027 6029
* 5791 1
* 5 6018
= 6031 6032
spec 85 5765 5631
spec 6033 112 6034
subst 6012 6014 5769 6030 6035
refl 6009
law 6037
subst 6011 6003 5769 6036 6038
+ 1 6006
= 6007 6040
spec 53 5766 906
refl 6004
law 6043
subst 6041 6002 5766 6042 6044
subst 6008 6009 5957 6039 6045
* 5791 216
+ 6005 6031
= 6047 6048
* 5887 8
* 5887 5
* 5887 1
+ 6051 6052
= 6050 6053
all 6054
spec 74 5766 906
spec 6055 51 6056
spec 6049 112 6057
subst 6001 6004 5957 6046 6058
refl 5967
law 6060
subst 6000 5965 5957 6059 6061
subst 5971 5972 5958 5998 6062
* 5934 1
+ 6031 238
= 6064 6065
* 5888 1
+ 6052 59
= 6067 6068
all 6069
spec 80 5766 906
spec 6070 17 6071
spec 6066 5932 6072
subst 5956 5967 5958 6063 6073
subst 5956 5958 5783 5964 6074
refl 5953
law 6076
subst 5955 5947 5783 6075 6077
+ 1 5950
= 5951 6079
= 5949 1
* 64 51
* 64 112
+ 6082 6083
* 5787 51
* 5787 127
+ 6085 6086
= 6087 1
+ 64 6083
+ 5787 6086
= 6090 5806
* 5787 1
* 5 70
= 6092 6093
spec 85 5 5631
spec 6094 112 6095
refl 6089
law 6097
subst 6091 6083 5764 6096 6098
+ 1 6086
= 6087 6100
spec 53 64 906
refl 6084
law 6103
subst 6101 6082 64 6102 6104
subst 6088 6089 5938 6099 6105
* 5787 216
+ 6085 6092
= 6107 6108
* 5765 8
* 5765 5
* 5765 1
+ 6111 6112
= 6110 6113
all 6114
spec 74 64 906
spec 6115 51 6116
spec 6109 112 6117
subst 6081 6084 5938 6106 6118
refl 5948
law 6120
subst 6080 5946 5938 6119 6121
subst 5952 5953 5939 6078 6122
* 5935 1
+ 6092 6064
= 6124 6125
* 5839 1
+ 6112 59
= 6127 6128
all 6129
spec 80 64 906
spec 6130 5930 6131
spec 6126 5932 6132
subst 5937 5948 5939 6123 6133
subst 5937 5939 5785 5945 6134
* 5931 283
* 5935 561
= 6137 6124
= 561 1
+ 112 51
spec 5527 51 5528
= 1 5302
= 5302 1
+ 112 0
s 6144
= 5309 193
add0 112
law 6147
refl 6145
law 6149
subst 6146 6144 112 6148 6150
addS 112 0
law 6152
subst 6143 6145 283 6151 6153
refl 6140
law 6155
subst 6142 6140 283 6154 6156
subst 6139 6140 5932 6141 6157
refl 6136
law 6159
subst 6138 283 5932 6158 6160
* 1 561
= 5778 6162
= 5777 1
+ 64 5766
+ 6165 17
+ 5787 5791
+ 6167 1
+ 5787 5820
= 6168 6169
spec 5923 5766 5924
spec 6170 17 6171
= 5777 2788
= 5776 1
* 1 5830
* 5 25
+ 5787 59
= 6176 6177
spec 73 5 5175
spec 6178 5765 6179
= 5776 59
= 5759 1
= 5759 42
= 5634 5626
spec 66 112 906
spec 6184 17 6185
refl 445
law 6187
subst 6183 348 5765 6186 6188
subst 6182 5839 5830 5848 6189
refl 448
law 6191
subst 6181 445 5830 6190 6192
subst 6174 6175 6165 6180 6193
refl 449
law 6195
subst 6173 448 6165 6194 6196
subst 6164 6166 5931 6172 6197
refl 450
law 6199
subst 6163 449 5931 6198 6200
subst 5929 6136 5933 6161 6201
subst 5929 5933 5785 6135 6202
refl 451
law 6204
subst 5928 450 5785 6203 6205
subst 5781 5786 5775 5927 6206
subst 5780 451 5775 6207 6205
+ 5769 5830
+ 5766 6209
+ 5764 6210
+ 64 6211
+ 17 6212
+ 17 5790
+ 5794 6214
+ 5791 6215
+ 5789 6216
+ 5787 6217
+ 112 6218
= 6219 1
+ 17 6211
+ 64 6221
+ 112 6217
+ 5787 6223
= 6224 5806
= 6223 1
+ 17 6210
+ 5764 6227
+ 112 6216
+ 5789 6229
= 6230 5813
= 6229 1
+ 17 6209
+ 5766 6233
+ 112 6215
+ 5791 6235
= 6236 5820
= 6235 1
+ 5769 5831
+ 112 6214
+ 5794 6240
= 6241 5827
refl 6239
law 6243
subst 6242 5831 5771 5838 6244
+ 112 5827
+ 5794 113
= 6246 6247
spec 5835 5769 5836
spec 6248 5830 6249
subst 6238 6239 5772 6245 6250
refl 6234
law 6252
subst 6237 6233 5772 6251 6253
+ 112 5820
+ 5791 113
= 6255 6256
spec 5835 5766 5836
spec 6257 6209 6258
subst 6232 6234 5773 6254 6259
refl 6228
law 6261
subst 6231 6227 5773 6260 6262
+ 112 5813
+ 5789 113
= 6264 6265
spec 5835 5764 5836
spec 6266 6210 6267
subst 6226 6228 5774 6263 6268
refl 6222
law 6270
subst 6225 6221 5774 6269 6271
+ 112 5806
+ 5787 113
= 6273 6274
spec 5835 64 5836
spec 6275 6211 6276
subst 6220 6222 5775 6272 6277
= 5761 113
= 5760 1
* 1 112
+ 1 6281
+ 51 6282
* 6283 5830
* 5 127
+ 5 6285
+ 51 6286
* 6287 6214
= 6288 1
+ 5764 5957
+ 64 6290
+ 5830 6291
+ 5789 5959
+ 5787 6293
+ 6214 6294
= 6295 1
+ 5769 5765
+ 5766 6297
+ 5764 6298
+ 64 6299
+ 5 6300
+ 5794 5790
+ 5791 6302
+ 5789 6303
+ 5787 6304
+ 17 6305
= 6306 1
+ 5 6299
+ 64 6308
+ 17 6304
+ 5787 6310
= 6311 5806
= 6310 1
+ 5 6298
+ 5764 6314
+ 17 6303
+ 5789 6316
= 6317 5813
= 6316 1
+ 5 6297
+ 5766 6320
+ 17 6302
+ 5791 6322
= 6323 5820
+ 17 5827
+ 5794 25
= 6325 6326
spec 5380 5769 5381
spec 6327 5765 6328
refl 6321
law 6330
subst 6324 6320 6209 6329 6331
+ 17 5820
+ 5791 25
= 6333 6334
spec 5380 5766 5381
spec 6335 6297 6336
subst 6319 6321 6210 6332 6337
refl 6315
law 6339
subst 6318 6314 6210 6338 6340
+ 17 5813
+ 5789 25
= 6342 6343
spec 5380 5764 5381
spec 6344 6298 6345
subst 6313 6315 6211 6341 6346
refl 6309
law 6348
subst 6312 6308 6211 6347 6349
+ 17 5806
+ 5787 25
= 6351 6352
spec 5380 64 5381
spec 6353 6299 6354
subst 6307 6309 6212 6350 6355
+ 5765 6291
+ 5 6357
+ 5790 6294
+ 17 6359
= 6360 25
= 6359 1
+ 5765 6290
+ 64 6363
+ 5790 6293
+ 5787 6365
= 6366 5806
= 6365 1
+ 5765 5957
+ 5764 6369
+ 5790 5959
+ 5789 6371
= 6372 5813
= 6371 1
+ 5765 5769
+ 5766 6375
+ 5790 5794
+ 5791 6377
= 6378 5820
spec 5846 5769 5847
refl 6376
law 6381
subst 6379 6375 6297 6380 6382
+ 5790 5820
+ 5791 5844
= 6384 6385
+ 4949 8
+ 4949 1
+ 5 6388
= 6387 6389
all 6390
spec 34 5765 906
spec 6391 5766 6392
spec 6386 5769 6393
subst 6374 6376 6298 6383 6394
refl 6370
law 6396
subst 6373 6369 6298 6395 6397
+ 5790 5813
+ 5789 5844
= 6399 6400
spec 6391 5764 6392
spec 6401 5957 6402
subst 6368 6370 6299 6398 6403
refl 6364
law 6405
subst 6367 6363 6299 6404 6406
+ 5790 5806
+ 5787 5844
= 6408 6409
spec 6391 64 6392
spec 6410 6290 6411
subst 6362 6364 6300 6407 6412
refl 6358
law 6414
subst 6361 6357 6300 6413 6415
+ 6214 1
+ 17 5844
= 6417 6418
spec 5027 5765 5028
spec 6419 6291 6420
subst 6296 6358 6301 6416 6421
subst 6296 6301 6212 6356 6422
* 51 5830
* 6282 5830
+ 6424 6425
* 51 6214
* 6286 6214
+ 6427 6428
= 6429 1
+ 5830 6425
+ 6214 6428
= 6432 6417
= 6428 1
+ 5764 5769
+ 6165 6435
+ 5789 5794
+ 6167 6437
= 6438 1
+ 5766 6435
+ 64 6440
+ 5791 6437
+ 5787 6442
= 6443 5806
+ 5791 5813
+ 5789 5820
= 6445 6446
+ 5887 1
+ 5 6448
= 5890 6449
all 6450
spec 34 5766 906
spec 6451 5764 6452
spec 6447 5769 6453
refl 6441
law 6455
subst 6444 6440 6290 6454 6456
spec 6170 6435 6171
subst 6439 6441 6291 6457 6458
* 6281 5830
+ 6175 6460
* 5 6214
* 6285 6214
+ 6462 6463
= 6464 1
+ 6165 6460
+ 6167 6463
= 6467 6168
= 6463 1
* 6281 5
* 6281 5765
+ 6470 6471
* 6285 17
* 6285 5790
+ 6473 6474
= 6475 1
+ 5764 6471
+ 5789 6474
= 6478 5813
= 6474 1
* 112 5765
* 1 6481
* 127 5790
* 5 6483
= 6484 59
= 6483 1
* 348 112
* 5758 127
= 6488 5626
refl 6487
law 6490
subst 6489 348 5765 6186 6491
= 1 6488
* 5758 1
* 127 238
= 6494 6495
all 5648
spec 86 112 906
spec 6497 17 6498
spec 6496 112 6499
subst 6493 6487 6481 6500 6491
subst 6486 6487 6013 6492 6501
subst 6486 6013 5768 6027 6502
refl 6482
law 6504
subst 6485 6481 5768 6503 6505
* 6285 1
* 5 5634
= 6507 6508
spec 85 112 5631
spec 6509 5765 6510
subst 6480 6482 5769 6506 6511
refl 6477
law 6513
subst 6479 6471 5769 6512 6514
+ 1 6474
= 6475 6516
= 6473 1
* 1 148
* 5 146
= 6520 59
spec 6184 5 6185
refl 6519
law 6523
subst 6521 148 5763 6522 6524
spec 6509 5 6510
subst 6518 6519 5764 6525 6526
refl 6472
law 6528
subst 6517 6470 5764 6527 6529
subst 6476 6477 6435 6515 6530
* 6285 25
+ 6473 6507
= 6532 6533
* 17 364
* 6535 8
* 6535 5
* 6535 1
+ 6537 6538
= 6536 6539
all 6540
spec 74 6281 906
spec 6541 5 6542
spec 6534 5765 6543
subst 6469 6472 6435 6531 6544
refl 6466
law 6546
subst 6468 6460 6435 6545 6547
+ 1 6463
= 6464 6549
refl 6461
law 6551
subst 6550 6175 6165 6180 6552
subst 6465 6466 6436 6548 6553
* 6286 1
+ 59 6507
= 6555 6556
spec 79 6281 5201
spec 6557 5830 6558
subst 6434 6461 6436 6554 6559
subst 6434 6436 6291 6459 6560
refl 6431
law 6562
subst 6433 6425 6291 6561 6563
+ 1 6428
= 6429 6565
= 6427 1
* 51 5765
+ 760 6568
* 51 5790
+ 1492 6570
= 6571 1
+ 5 6568
+ 17 6570
= 6574 25
spec 56 5765 906
refl 6573
law 6577
subst 6575 6568 5765 6576 6578
+ 1 6570
= 6571 6580
spec 56 5 906
refl 6569
law 6583
subst 6581 760 5 6582 6584
subst 6572 6573 5830 6579 6585
* 51 25
+ 1492 55
= 6587 6588
* 51 8
+ 760 55
= 6590 6591
all 6592
spec 74 51 906
spec 6593 5 6594
spec 6589 5765 6595
subst 6567 6569 5830 6586 6596
refl 6426
law 6598
subst 6566 6424 5830 6597 6599
subst 6430 6431 6292 6564 6600
* 6287 1
+ 55 6555
= 6602 6603
spec 5293 6282 5294
spec 6604 5830 6605
subst 6289 6426 6292 6601 6606
subst 6289 6292 6212 6423 6607
* 6283 445
* 6287 5759
= 6610 6602
refl 6609
law 6612
subst 6611 445 5830 6190 6613
* 1 5759
= 5760 6615
= 666 1
+ 6282 51
+ 6286 51
= 6619 1
+ 51 6281
+ 1 6621
+ 5 216
+ 51 8
= 6623 6624
spec 34 1 906
spec 33 51 6626
spec 6625 6281 6627
+ 6281 51
+ 1 6629
+ 6285 51
+ 5 6631
= 6632 8
+ 6285 1
+ 1 6285
= 6634 6635
spec 15 6281 906
spec 6636 51 6637
refl 6630
law 6639
subst 6633 6629 6621 6638 6640
+ 6286 1
+ 5 6634
= 6642 6643
spec 22 6281 5070
spec 6644 51 6645
subst 6620 6630 6622 6641 6646
subst 6620 6622 6283 6628 6647
s 6282
= 1 6619
+ 6282 0
s 6651
+ 6286 0
s 6653
= 6654 193
add0 6282
law 6656
refl 6652
law 6658
subst 6655 6651 6282 6657 6659
addS 6282 0
law 6661
subst 6620 6652 6649 6660 6662
refl 6618
law 6664
subst 6650 6618 6649 6663 6665
= 666 193
= 568 1
* 5932 1
* 5270 5
= 6670 1
+ 55 238
+ 760 5988
= 6673 1
+ 1 238
+ 5 5988
= 6676 8
spec 6184 1 6185
refl 6675
law 6679
subst 6677 238 6281 6678 6680
+ 1 5988
= 6673 6682
refl 6672
law 6684
subst 6683 55 1 5693 6685
subst 6674 6675 6282 6681 6686
* 5270 1
+ 55 5634
= 6688 6689
spec 5293 112 5294
spec 6690 1 6691
subst 6671 6672 6282 6687 6692
= 568 64
refl 288
law 6695
subst 6694 283 5932 6158 6696
subst 6668 6669 6282 6693 6697
refl 444
law 6699
subst 6667 288 6282 6698 6700
subst 6617 6649 6618 6666 6701
subst 6617 6618 6283 6648 6702
refl 446
law 6704
subst 6616 444 6283 6703 6705
subst 6280 6609 6284 6614 6706
subst 6280 6284 6212 6608 6707
refl 447
law 6709
subst 6279 446 6212 6708 6710
subst 5762 6213 5775 6278 6711
subst 5762 5775 451 6208 6712
gen 6713
gen 6714
gen 6715
gen 6716
mp 456 5757 6717
intro 6718
imp 423 4466
all 6720
imp 6721 89
all 6722
imp 6723 89
imp 204 6724
all 6725
spec 6725 1 906
spec 92 1 906
mp 92 6727 6728
intro 6729
imp 287 4466
all 6731
imp 6732 89
all 6733
imp 6734 89
imp 379 6735
imp 6725 6736
all 6737
= 7 0
imp 6739 89
all 6740
imp 6741 89
imp 6742 434
all 6743
imp 6744 89
all 6745
imp 6746 89
imp 97 6747
ind 6725
* 6 112
s 6750
* 6751 1
* 303 0
s 6753
= 6752 6754
imp 6755 89
all 6756
imp 6757 89
imp 6742 6758
all 6759
spec 6745 0 906
spec 181 1 906
imp 97 186
imp 855 6763
= 665 17
imp 6765 89
all 6766
imp 6767 89
imp 108 1141
imp 6768 6769
all 6770
spec 125 193 906
spec 6771 0 6772
spec 6764 1 6773
mp 6742 6774 906
spec 97 1 906
mp 97 6775 6776
mp 180 6762 6777
intro 6778
dne 6779
intro 6780
gen 6781
mp 6760 6761 6782
intro 6783
intro 6784
mp 6748 6749 6785
spec 3639 5 3640
mp 102 6787 3642
mp 379 6788 906
mp 204 906 6789
= 7 561
imp 6791 89
all 6792
imp 6793 89
* 3115 17
s 6795
= 4476 6796
imp 6797 89
all 6798
imp 6799 89
imp 6794 6800
all 6801
imp 6802 89
all 6803
imp 6804 89
* 384 5
= 6806 4688
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
all 6811
= 113 112
imp 6813 89
all 6814
imp 6815 89
* 514 5
= 6817 4699
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 4457 6824
imp 4627 6825
imp 3113 6826
imp 3106 6827
imp 2672 3163
imp 229 6829
all 6830
* 685 5
s 4724
= 6832 6833
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 379 6840
imp 3244 6841
imp 6831 6842
imp 3159 6843
all 6844
= 216 519
imp 6846 89
all 6847
imp 6848 89
= 59 690
imp 6850 89
all 6851
imp 6852 89
imp 363 6853
imp 229 6854
all 6855
* 718 5
* 2333 1
s 6858
= 6857 6859
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 379 6866
imp 375 6867
imp 6856 6868
imp 6849 6869
all 6870
all 6871
spec 400 112 906
spec 6872 17 6873
spec 6845 17 6874
spec 6828 5 6875
mp 359 6876 906
mp 371 6877 906
spec 92 17 906
mp 6816 6878 6879
mp 740 6880 906
= 7 563
imp 6882 89
all 6883
imp 6884 89
* 4829 17
s 6886
= 4861 6887
imp 6888 89
all 6889
imp 6890 89
imp 6885 6891
all 6892
imp 6893 89
all 6894
imp 6895 89
= 7 810
imp 6897 89
all 6898
imp 6899 89
* 3388 1
* 3419 17
s 6902
= 6901 6903
imp 6904 89
all 6905
imp 6906 89
imp 6900 6907
all 6908
imp 6909 89
all 6910
imp 6911 89
* 127 6887
+ 6913 17
* 4829 6914
s 6915
= 4861 6916
imp 6917 89
all 6918
imp 6919 89
imp 6885 6920
all 6921
* 17 4688
+ 6923 1
spec 6910 6924 906
* 718 1
= 6926 5
imp 6927 89
all 6928
imp 6929 89
s 4939
* 4525 6931
* 112 6931
+ 6933 5
* 3115 6934
s 6935
= 1 6916
* 4829 1
s 6938
* 127 6939
+ 6940 1
* 4829 6941
s 6942
* 4831 6939
= 6943 6944
* 3419 1
s 6946
* 5 6947
+ 6948 1
* 3419 6949
s 6950
* 3419 5
s 6952
* 6953 6947
= 6951 6954
all 6955
spec 411 3115 906
spec 6956 112 6957
spec 6945 5 6958
refl 6936
law 6960
subst 6937 6936 6932 6959 6961
= 1 127
imp 6963 89
* 4831 6887
= 4861 6965
imp 6966 89
all 6967
imp 6968 89
* 3419 364
s 6970
= 6926 6971
imp 6972 89
all 6973
imp 6974 89
* 6971 5
= 6926 6976
imp 6977 89
all 6978
imp 6979 89
imp 6975 6980
= 4781 17
imp 6982 89
all 6983
imp 6984 89
= 4781 69
imp 6986 89
all 6987
imp 6988 89
imp 6985 6989
all 6990
* 193 512
s 6992
spec 249 6993 906
spec 6991 4525 6994
spec 6981 6931 6995
= 7 364
imp 6997 89
all 6998
imp 6999 89
= 6901 6971
imp 7001 89
all 7002
imp 7003 89
imp 4858 7004
spec 7005 1 906
spec 209 127 4409
spec 252 1 906
spec 251 127 7008
mp 6885 7009 906
mp 2504 7007 7010
mp 6964 7011 906
mp 7000 7006 7012
mp 4865 6996 7013
mp 6969 906 7014
intro 7015
* 3419 112
s 7017
* 6971 7018
= 6901 7019
imp 7020 89
all 7021
imp 7022 89
subst 3875 1 127 906 3998
* 810 690
s 7025
* 7026 1
= 7027 5
imp 7028 89
all 7029
imp 7030 89
* 6931 4525
= 1 6965
* 4831 1
* 1 4831
= 7034 7035
spec 66 4525 906
spec 7036 6931 7037
refl 6932
law 7039
subst 7033 6932 7032 7038 7040
* 2303 1
= 7042 6887
imp 7043 89
all 7044
imp 7045 89
= 7027 7018
imp 7047 89
all 7048
imp 7049 89
* 7018 5
= 7027 7051
imp 7052 89
all 7053
imp 7054 89
imp 7050 7055
* 1179 723
s 7057
* 7058 1
= 7059 17
imp 7060 89
all 7061
imp 7062 89
= 7059 69
imp 7064 89
all 7065
imp 7066 89
imp 7063 7067
all 7068
spec 249 2274 906
spec 7069 6931 7070
spec 7056 4525 7071
* 2274 17
= 7073 6931
spec 7044 17 906
mp 7074 7075 906
intro 7076
mp 7046 7072 7077
subst 7031 7032 6932 7041 7078
subst 7023 127 1 7024 7079
mp 6969 906 7080
intro 7081
mp 6964 7016 7082
intro 7083
dne 7084
subst 6930 6932 6936 6962 7085
intro 7086
gen 7087
mp 6922 6925 7088
intro 7089
mp 6912 906 7090
intro 7091
gen 7092
mp 6809 906 7093
intro 7094
dne 7095
mp 6896 906 7096
intro 7097
gen 7098
mp 6812 6881 7099
intro 7100
dne 7101
mp 6805 906 7102
intro 7103
gen 7104
mp 6723 6790 7105
intro 7106
dne 7107
intro 7108
intro 7109
gen 7110
mp 6738 6786 7111
mp 6726 6730 7112
intro 7113
intro 7114
gen 7115
gen 7116
mp 443 6719 7117
intro 7118
s 148
* 17 7120
+ 7121 5
* 112 7122
s 7123
= 7124 1
* 17 17
* 5 7126
* 1 7127
* 1 17
+ 7129 5787
+ 7128 7130
+ 51 7131
s 348
* 7133 7120
= 1 7134
= 7134 1
+ 51 5787
+ 51 7129
* 7137 7138
+ 51 5765
+ 51 5763
* 7140 7141
= 7142 1
+ 7128 5787
+ 7138 7144
* 5 5768
+ 7146 5765
+ 7141 7147
= 7148 1
+ 7129 7144
+ 51 7150
+ 5763 7147
+ 51 7152
= 7153 216
+ 7146 1
+ 5763 7155
+ 5763 1
+ 7146 7157
= 7156 7158
+ 5788 8
+ 5788 1
+ 5 7161
= 7160 7162
all 7163
spec 34 7129 906
spec 7164 7128 7165
spec 7159 5787 7166
refl 7151
law 7168
subst 7154 7150 7131 7167 7169
+ 7141 1
+ 51 7157
= 7171 7172
+ 5289 1
= 7174 6624
all 7175
spec 23 51 906
spec 7176 7129 7177
spec 7173 7144 7178
subst 7149 7151 7132 7170 7179
* 51 7138
* 5787 7138
+ 7181 7182
* 51 7141
* 5765 7141
+ 7184 7185
= 7186 1
+ 7138 7182
+ 7141 7185
= 7189 7171
= 7185 1
+ 5787 7128
+ 5765 1
+ 1 5765
= 7193 7194
spec 15 5787 906
spec 7195 7128 7196
* 5787 7129
+ 6085 7198
* 5765 51
* 5765 5763
+ 7200 7201
= 7202 1
+ 5787 7198
+ 5765 7201
= 7205 7193
= 7201 1
* 1 7126
* 5 7208
* 5 5767
* 17 7210
= 7211 1
* 64 7126
spec 6094 7126 6095
* 59 7126
* 69 5767
* 1 5767
= 7216 7217
= 70 7129
spec 66 5 906
spec 7219 1 7220
refl 7215
law 7222
subst 7218 59 64 7221 7223
= 1 7216
* 148 1
* 112 59
= 7226 7227
all 7228
spec 86 5 906
spec 7229 1 7230
spec 84 7126 7231
subst 7225 7215 7209 7232 7223
subst 7212 7215 7213 7224 7233
subst 7212 7213 7128 7214 7234
* 17 7129
* 5 7236
* 112 5763
* 17 7238
= 7239 70
= 7238 1
* 7129 17
* 5763 1
* 5 238
= 7243 7244
spec 85 17 5631
spec 7245 17 7246
* 70 17
* 148 112
= 7249 6281
= 238 6281
spec 66 17 906
spec 7251 1 7252
refl 7248
law 7254
subst 7250 70 7129 7253 7255
= 1 7249
spec 6024 1 6025
spec 7228 17 7258
subst 7257 7248 7236 7259 7255
subst 7241 7248 7242 7256 7260
subst 7241 7242 7208 7247 7261
refl 7237
law 7263
subst 7240 7236 7208 7262 7264
* 17 238
= 6112 7266
spec 7229 17 7230
spec 7267 7129 7268
subst 7207 7237 7209 7265 7269
subst 7207 7209 7128 7235 7270
refl 7204
law 7272
subst 7206 7198 7128 7271 7273
+ 1 7201
= 7202 7275
spec 53 5787 906
refl 7199
law 7278
subst 7276 6085 5787 7277 7279
subst 7203 7204 7192 7274 7280
* 5765 216
+ 7200 6112
= 7282 7283
* 5790 8
* 5790 5
+ 7286 6018
= 7285 7287
all 7288
spec 74 5787 906
spec 7289 51 7290
spec 7284 7129 7291
subst 7191 7199 7192 7281 7292
subst 7191 7192 7144 7197 7293
refl 7188
law 7295
subst 7190 7182 7144 7294 7296
+ 1 7185
= 7186 7298
= 7184 1
* 51 7129
+ 905 7301
* 51 5763
+ 905 7303
= 7304 1
+ 51 7301
+ 51 7303
= 7307 216
spec 56 7129 906
refl 7306
law 7310
subst 7308 7301 7129 7309 7311
+ 1 7303
= 7304 7313
refl 7302
law 7315
subst 7314 905 51 907 7316
subst 7305 7306 7138 7312 7317
* 51 216
+ 905 55
= 7319 7320
spec 6593 51 6594
spec 7321 7129 7322
subst 7300 7302 7138 7318 7323
refl 7183
law 7325
subst 7299 7181 7138 7324 7326
subst 7187 7188 7145 7297 7327
* 7140 1
+ 55 6112
= 7329 7330
spec 5293 5787 5294
spec 7331 7138 7332
subst 7143 7183 7145 7328 7333
subst 7143 7145 7132 7180 7334
* 7137 402
* 7140 7120
= 7337 7329
= 7120 1
+ 7129 51
+ 1 5763
= 7157 7341
spec 15 7129 906
spec 7342 51 7343
s 7129
+ 5763 51
= 1 7346
= 7346 1
+ 7129 0
s 7349
+ 5763 0
s 7351
= 7352 193
add0 7129
law 7354
refl 7350
law 7356
subst 7353 7349 7129 7355 7357
addS 7129 0
law 7359
subst 7348 7350 7345 7358 7360
refl 7340
law 7362
subst 7347 7340 7345 7361 7363
= 7120 193
refl 402
law 7366
subst 7365 70 7129 7253 7367
subst 7339 7345 7340 7364 7368
subst 7339 7340 7138 7344 7369
refl 7336
law 7371
subst 7338 402 7138 7370 7372
* 1 7120
= 7134 7374
= 7133 1
+ 5787 51
spec 7195 51 7196
s 5787
+ 5765 51
= 1 7380
= 7380 1
+ 5787 0
s 7383
+ 5765 0
s 7385
= 7386 193
add0 5787
law 7388
refl 7384
law 7390
subst 7387 7383 5787 7389 7391
addS 5787 0
law 7393
subst 7382 7384 7379 7392 7394
refl 7377
law 7396
subst 7381 7377 7379 7395 7397
= 7133 193
spec 7251 5 7252
refl 407
law 7401
subst 7399 69 5787 7400 7402
subst 7376 7379 7377 7398 7403
subst 7376 7377 7137 7378 7404
refl 408
law 7406
subst 7375 407 7137 7405 7407
subst 7136 7336 7139 7373 7408
subst 7136 7139 7132 7335 7409
subst 7135 408 7132 7410 7407
+ 7131 51
+ 5763 5765
+ 7146 7413
+ 7414 51
= 7415 1
+ 51 7130
+ 7128 7417
+ 7146 216
+ 51 7155
= 7419 7420
* 17 5793
+ 7422 8
+ 7422 1
+ 5 7424
= 7423 7425
all 7426
spec 34 7128 906
spec 7427 51 7428
spec 7421 7130 7429
+ 7130 51
+ 7128 7431
+ 7413 51
+ 7146 7433
= 7434 7155
= 7433 1
+ 7129 7137
+ 5763 216
= 7438 7172
spec 7164 51 7165
spec 7439 5787 7440
+ 7129 7377
+ 5763 7380
= 7443 7157
refl 7442
law 7445
subst 7444 7377 7137 7378 7446
+ 7413 1
+ 5763 7193
= 7448 7449
+ 5788 5
+ 7451 1
= 7452 7160
all 7453
spec 23 7129 906
spec 7454 5787 7455
spec 7450 51 7456
subst 7436 7442 7437 7447 7457
subst 7436 7437 7417 7441 7458
refl 7432
law 7460
subst 7435 7431 7417 7459 7461
+ 7414 1
+ 7146 7448
= 7463 7464
+ 7422 5
+ 7466 1
= 7467 7423
all 7468
spec 23 7128 906
spec 7469 7130 7470
spec 7465 51 7471
subst 7416 7432 7418 7462 7472
subst 7416 7418 7132 7430 7473
s 7131
= 1 7415
+ 7131 0
s 7477
+ 7414 0
s 7479
= 7480 193
add0 7131
law 7482
refl 7478
law 7484
subst 7481 7477 7131 7483 7485
addS 7131 0
law 7487
subst 7416 7478 7475 7486 7488
refl 7412
law 7490
subst 7476 7412 7475 7489 7491
= 7124 193
= 7123 1
* 1 5787
+ 7495 5
+ 1 7496
* 17 7497
* 5 5765
+ 7499 17
+ 5 7500
* 112 7501
= 7502 1
* 17 7496
+ 70 7504
* 112 7500
+ 148 7506
= 7507 1
+ 7129 7504
+ 5763 7506
= 7510 7157
= 7506 1
* 17 7495
+ 7513 69
* 112 7499
+ 7515 348
= 7516 1
+ 7128 69
+ 7146 348
= 7519 7155
refl 7518
law 7521
subst 7520 69 5787 7400 7522
+ 1 348
= 7516 7524
= 7515 1
* 17 5787
* 1 7527
* 5 6481
= 7529 59
= 6481 1
* 5787 17
spec 7267 17 7268
* 69 17
= 6487 6281
refl 7534
law 7536
subst 7535 69 5787 7400 7537
= 1 6487
* 348 1
* 112 70
= 7540 7541
spec 6024 5 6025
spec 7542 17 7543
subst 7539 7534 7527 7544 7537
subst 7531 7534 7532 7538 7545
subst 7531 7532 7127 7533 7546
refl 7528
law 7548
subst 7530 7527 7127 7547 7549
* 7129 5787
spec 7245 5787 7246
* 70 5787
* 148 5765
= 7554 5766
refl 7553
law 7556
subst 7555 70 7129 7253 7557
= 1 7554
spec 7228 5787 7258
subst 7559 7553 7513 7560 7557
subst 7526 7553 7551 7558 7561
subst 7526 7551 7528 7552 7562
subst 7526 7528 7128 7550 7563
refl 7514
law 7565
subst 7525 7513 7128 7564 7566
subst 7517 7518 7144 7523 7567
+ 7499 1
* 112 7569
+ 7515 238
= 7570 7571
spec 5991 7495 5992
spec 7572 5 7573
subst 7512 7514 7144 7568 7574
refl 7509
law 7576
subst 7511 7504 7144 7575 7577
+ 1 7506
= 7507 7579
refl 7505
law 7581
subst 7580 70 7129 7253 7582
subst 7508 7509 7150 7578 7583
spec 5991 1 5992
spec 5137 7496 7585
subst 7503 7505 7150 7584 7586
subst 7503 7150 7131 7167 7587
= 7123 238
= 7122 1
+ 7496 1
+ 7500 5
= 7592 1
+ 7495 13
+ 7499 8
+ 5 7569
= 7595 7596
* 17 5790
+ 7598 8
+ 7598 1
+ 5 7600
= 7599 7601
all 7602
spec 34 7495 906
spec 7603 1 7604
spec 7597 5 7605
+ 7495 8
+ 7499 18
= 7608 7569
refl 7607
law 7610
subst 7609 8 13 5338 7611
+ 7500 1
+ 7499 25
= 7613 7614
+ 7598 5
+ 7616 1
= 7617 7599
all 7618
spec 23 7495 906
spec 7619 5 7620
spec 7615 1 7621
subst 7593 7607 7594 7612 7622
subst 7593 7594 7497 7606 7623
= 7122 13
= 7121 1
* 5 7138
* 17 7141
= 7628 1
+ 5 7495
spec 4435 7495 4436
* 5 7129
+ 5121 7632
* 17 5763
+ 5124 7634
= 7635 1
+ 5 7632
+ 17 7634
= 7638 25
= 7634 1
* 64 17
spec 6094 17 6095
* 59 17
* 69 112
= 7644 6281
refl 7643
law 7646
subst 7645 59 64 7221 7647
= 1 7644
spec 84 17 7231
subst 7649 7643 7632 7650 7647
subst 7640 7643 7641 7648 7651
subst 7640 7641 7495 7642 7652
refl 7637
law 7654
subst 7639 7632 7495 7653 7655
+ 1 7634
= 7635 7657
refl 7633
law 7659
subst 7658 5121 5 5147 7660
subst 7636 7637 7630 7656 7661
spec 5154 7129 5155
subst 7629 7633 7630 7662 7663
subst 7629 7630 7496 7631 7664
= 7121 70
refl 403
law 7667
subst 7666 402 7138 7370 7668
subst 7626 7627 7496 7665 7669
refl 404
law 7671
subst 7625 403 7496 7670 7672
subst 7590 7591 7497 7624 7673
refl 405
law 7675
subst 7589 404 7497 7674 7676
subst 7494 7498 7131 7588 7677
refl 406
law 7679
subst 7493 405 7131 7678 7680
subst 7125 7475 7412 7492 7681
subst 7125 7412 7132 7474 7682
subst 7125 7132 408 7411 7683
gen 7684
gen 7685
gen 7686
mp 412 7119 7687
intro 7688
* 1598 5
* 2274 1
s 7691
= 7690 7692
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
= 58 364
imp 7700 89
all 7701
spec 3112 193 906
spec 220 1 906
mp 220 7703 7704
= 113 127
imp 7706 89
all 7707
imp 7708 89
imp 635 186
imp 2986 7710
spec 6771 17 6772
spec 7711 112 7712
+ 193 5
= 7714 17
spec 421 5 906
+ 6 17
= 7717 1
+ 51 13
+ 168 5
= 1 7720
= 7720 1
+ 51 17
+ 7723 5
= 7724 1
+ 51 18
= 7726 216
refl 6624
law 7728
subst 7727 8 13 5338 7729
+ 7723 1
+ 51 25
= 7731 7732
spec 7176 5 7177
spec 7733 1 7734
subst 7725 6624 7719 7730 7735
= 7720 13
= 168 1
+ 5 51
spec 4435 51 4436
+ 17 51
= 1 7741
= 7741 1
+ 5 0
s 7744
+ 17 0
s 7746
= 7747 193
add0 5
law 7749
refl 7745
law 7751
subst 7748 7744 5 7750 7752
addS 5 0
law 7754
subst 7743 7745 6 7753 7755
refl 7739
law 7757
subst 7742 7739 6 7756 7758
subst 7738 7739 5289 7740 7759
refl 7
law 7761
subst 7737 6 5289 7760 7762
subst 7722 7174 7719 7736 7763
subst 7721 7 7719 7764 7762
+ 216 5
spec 7176 1 7177
spec 7175 5 7767
= 7717 42
= 6 1
spec 15 1 906
spec 14 51 7771
= 1 7739
= 7739 1
s 1087
= 7745 193
add0 1
law 7777
refl 7775
law 7779
subst 7776 1087 1 7778 7780
addS 1 0
law 7782
subst 7774 7775 193 7781 7783
refl 1105
law 7785
subst 7773 1105 193 7784 7786
subst 7770 1105 216 7772 7787
refl 7714
law 7789
subst 7769 193 216 7788 7790
subst 7718 7766 7719 7768 7791
subst 7718 7719 7 7765 7792
subst 7718 7 17 906 7793
mp 7715 7716 7794
intro 7795
mp 423 7713 7796
mp 7709 7797 906
mp 4457 7705 7798
* 3266 5
s 7042
= 7800 7801
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
* 1598 1
* 1597 1597
* 1597 7810
s 7811
= 7809 7812
imp 7813 89
all 7814
= 216 1597
imp 7816 89
all 7817
imp 7818 89
spec 346 380 906
= 216 568
imp 7821 89
all 7822
imp 7823 89
imp 229 7824
imp 4635 7825
spec 236 168 906
spec 7826 364 7827
mp 4631 7828 4666
mp 3159 7829 906
mp 7819 7820 7830
* 563 690
s 7832
* 7833 5
s 7027
= 7834 7835
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
* 561 17
* 561 3265
* 7843 7844
+ 7845 5
* 3266 7846
= 7847 7801
imp 7848 89
all 7849
imp 7850 89
* 283 1597
* 1612 7852
+ 7853 1
spec 7840 7854 906
* 1598 7854
* 2274 7853
s 7857
= 7856 7858
spec 7849 7853 906
= 7847 1
* 1598 7853
+ 7862 7809
* 3266 7845
+ 7864 7800
= 7865 1
+ 7862 7812
* 3265 3265
* 3265 7868
s 7869
+ 7864 7870
= 7871 1
* 513 7853
s 7873
+ 7862 7874
* 2187 7845
s 7876
+ 7864 7877
= 7878 1
+ 1598 513
* 7880 7853
s 7881
+ 3266 2187
* 7883 7845
s 7884
* 1 7845
s 7886
= 7885 7887
= 1 2303
= 2303 1
+ 283 168
* 7891 512
s 7892
+ 561 283
* 7894 519
s 7895
= 7896 1
+ 1597 513
s 7898
= 1 7883
+ 3266 1
+ 3265 1
s 7902
= 7901 7903
spec 11 1597 906
spec 7904 513 7905
refl 7880
law 7907
subst 7900 7880 7899 7906 7908
= 7896 193
* 7894 1
+ 571 288
= 7911 7912
+ 563 5
* 7914 1
+ 3871 59
= 7915 7916
all 7917
spec 80 283 906
spec 7918 168 7919
spec 7913 512 7920
refl 7893
law 7922
subst 7910 7892 7898 7921 7923
subst 7897 7899 7880 7909 7924
* 1 519
s 7926
= 2303 7927
+ 283 17
s 7929
= 1 7894
addS 283 17
law 7932
refl 7891
law 7934
subst 7931 7891 7930 7933 7935
= 563 193
+ 561 112
= 1 7938
refl 7929
law 7940
subst 7939 7929 127 906 7941
refl 561
law 7943
subst 7937 127 7929 7942 7944
subst 5301 7930 7891 7936 7945
refl 2274
law 7947
subst 7928 561 7891 7946 7948
subst 7890 7893 7880 7925 7949
subst 7889 2274 7880 7950 7948
refl 7882
law 7952
subst 7888 7880 2274 7951 7953
+ 7862 7873
s 7955
+ 7864 7876
s 7957
= 7958 193
= 1 7884
* 7883 1
* 3266 1
* 2187 1
+ 7962 7963
= 7961 7964
+ 7833 5
* 7966 1
* 7833 1
+ 7968 59
= 7967 7969
all 7970
spec 80 1598 906
spec 7971 513 7972
spec 7965 7853 7973
refl 7881
law 7975
subst 7960 7881 7955 7974 7976
refl 7956
law 7978
subst 7959 7955 7881 7977 7979
addS 7862 7873
law 7981
subst 7879 7956 7882 7980 7982
subst 7879 7882 7858 7954 7983
+ 7864 193
= 7871 7985
= 1 7876
= 7876 1
* 168 1612
* 512 7852
* 7989 7990
* 519 7844
* 1 7992
= 7993 7869
* 283 7843
= 1 7995
= 7995 1
* 283 775
* 561 1316
= 7999 571
refl 7998
law 8001
subst 8000 775 512 906 8002
+ 7499 5763
+ 5787 8004
+ 5 8005
= 1 7999
= 7999 1
+ 5 5787
* 5932 8009
* 5270 5770
= 8011 1
+ 8009 8004
+ 5770 1
+ 17 7193
= 8014 8015
spec 5027 5787 5028
spec 8016 8004 8017
* 51 8009
* 112 8009
+ 8019 8020
* 51 5770
* 127 5770
+ 8022 8023
= 8024 1
+ 8009 8020
+ 5770 8023
= 8027 8014
= 8023 1
+ 5763 7499
+ 1 5788
= 7161 8031
spec 15 5763 906
spec 8032 7499 8033
* 112 5787
+ 148 8035
* 127 5765
+ 146 8037
= 8038 1
+ 5763 8035
+ 5788 8037
= 8041 7161
= 8037 1
* 5 348
* 17 5758
= 8045 70
refl 8044
law 8047
subst 8046 348 5765 6186 8048
* 5763 17
* 5788 1
* 17 5634
= 8051 8052
spec 7229 112 7230
spec 8053 17 8054
* 148 17
* 146 112
= 8057 6281
refl 8056
law 8059
subst 8058 148 5763 6522 8060
= 1 8057
* 146 1
* 127 70
= 8063 8064
spec 6497 5 6498
spec 8065 17 8066
subst 8062 8056 8035 8067 8060
subst 8043 8056 8050 8061 8068
subst 8043 8050 8044 8055 8069
subst 8043 8044 7499 8049 8070
refl 8040
law 8072
subst 8042 8035 7499 8071 8073
+ 1 8037
= 8038 8075
refl 8036
law 8077
subst 8076 148 5763 6522 8078
subst 8039 8040 8030 8074 8079
* 127 25
+ 146 5634
= 8081 8082
* 364 8
+ 5636 5286
= 8084 8085
all 8086
spec 74 112 906
spec 8087 5 8088
spec 8083 5787 8089
subst 8029 8036 8030 8080 8090
subst 8029 8030 8004 8034 8091
refl 8026
law 8093
subst 8028 8020 8004 8092 8094
+ 1 8023
= 8024 8096
= 8022 1
* 51 5787
+ 760 8099
+ 1492 6568
= 8101 1
+ 5 8099
+ 17 6568
= 8104 25
spec 56 5787 906
refl 8103
law 8107
subst 8105 8099 5787 8106 8108
+ 1 6568
= 8101 8110
refl 8100
law 8112
subst 8111 760 5 6582 8113
subst 8102 8103 8009 8109 8114
spec 6589 5787 6595
subst 8098 8100 8009 8115 8116
refl 8021
law 8118
subst 8097 8019 8009 8117 8119
subst 8025 8026 8013 8095 8120
spec 6690 8009 6691
subst 8012 8021 8013 8121 8122
subst 8012 8013 8006 8018 8123
* 5932 775
* 5270 1316
= 8126 6688
= 1316 1
* 7723 5
* 5932 17
= 8130 1
+ 760 69
+ 1492 348
= 8133 1
+ 5 69
+ 17 348
= 8136 25
refl 8135
law 8138
subst 8137 69 5787 7400 8139
= 8133 7524
refl 8132
law 8142
subst 8141 760 5 6582 8143
subst 8134 8135 8009 8140 8144
= 6669 6672
spec 5293 17 5294
spec 8146 5 8147
subst 8131 8132 8009 8145 8148
= 1316 7129
= 283 1
spec 2789 51 2790
= 1 6140
= 6140 1
= 6145 193
add0 17
law 8156
refl 7747
law 8158
subst 8155 7746 17 8157 8159
addS 17 0
law 8161
subst 8154 7747 168 8160 8162
refl 7741
law 8164
subst 8153 7741 168 8163 8165
subst 8151 7741 7723 8152 8166
refl 775
law 8168
subst 8150 168 7723 8167 8169
subst 8128 8129 8009 8149 8170
refl 8125
law 8172
subst 8127 775 8009 8171 8173
* 1 1316
= 7999 8175
subst 8176 283 5932 6158 8002
subst 8008 8125 8010 8174 8177
subst 8008 8010 8006 8124 8178
subst 8007 7998 8006 8179 8002
+ 5 5763
* 7723 8181
+ 17 5788
* 5932 8183
= 8184 1
+ 5787 7499
+ 8181 8186
+ 5765 7598
+ 8183 8188
= 8189 1
+ 5763 8186
+ 5 8191
+ 5788 8188
+ 17 8193
= 8194 25
= 8193 1
+ 5787 8030
+ 5788 7598
+ 5765 8198
= 8199 7193
refl 8197
law 8201
subst 8200 8030 8004 8034 8202
+ 5788 7193
+ 5765 7161
= 8204 8205
+ 5903 8
+ 5903 1
+ 5 8208
= 8207 8209
all 8210
spec 34 5763 906
spec 8211 5787 8212
spec 8206 7499 8213
subst 8196 8197 8005 8203 8214
refl 8192
law 8216
subst 8195 8191 8005 8215 8217
+ 8183 1
+ 17 7161
= 8219 8220
spec 5027 5763 5028
spec 8221 8186 8222
subst 8190 8192 8006 8218 8223
* 51 8181
* 17 8181
+ 8225 8226
* 51 8183
* 112 8183
+ 8228 8229
= 8230 1
+ 8181 8226
+ 8183 8229
= 8233 8219
= 8229 1
+ 69 7634
* 112 5788
+ 348 8237
= 8238 1
+ 5787 7634
+ 5765 8237
= 8241 7193
= 8237 1
* 5787 112
spec 7267 112 7268
* 348 127
= 8246 5626
refl 7644
law 8248
subst 8247 69 5787 7400 8249
= 1 8246
spec 7542 112 7543
subst 8251 7644 7634 8252 8249
subst 8243 7644 8244 8250 8253
subst 8243 8244 7499 8245 8254
refl 8240
law 8256
subst 8242 7634 7499 8255 8257
+ 1 8237
= 8238 8259
refl 8236
law 8261
subst 8260 69 5787 7400 8262
subst 8239 8240 8186 8258 8263
* 112 25
+ 348 238
= 8265 8266
spec 5991 5 5992
spec 8267 5763 8268
subst 8235 8236 8186 8264 8269
refl 8232
law 8271
subst 8234 8226 8186 8270 8272
+ 1 8229
= 8230 8274
= 8228 1
+ 760 7303
* 51 5788
+ 1492 8278
= 8279 1
+ 5 7303
+ 17 8278
= 8282 25
spec 56 5763 906
refl 8281
law 8285
subst 8283 7303 5763 8284 8286
+ 1 8278
= 8279 8288
refl 8277
law 8290
subst 8289 760 5 6582 8291
subst 8280 8281 8181 8287 8292
spec 6589 5763 6595
subst 8276 8277 8181 8293 8294
refl 8227
law 8296
subst 8275 8225 8181 8295 8297
subst 8231 8232 8187 8273 8298
spec 8146 8181 8147
subst 8185 8227 8187 8299 8300
subst 8185 8187 8006 8224 8301
* 7723 1612
* 5932 7843
= 8304 6669
= 7843 1
* 5932 5
* 5270 17
= 8308 1
+ 760 148
+ 1492 146
= 8311 1
+ 5 148
+ 17 146
= 8314 25
refl 8313
law 8316
subst 8315 148 5763 6522 8317
+ 1 146
= 8311 8319
refl 8310
law 8321
subst 8320 760 5 6582 8322
subst 8312 8313 8181 8318 8323
spec 6690 5 6691
subst 8309 8310 8181 8324 8325
= 7843 7129
refl 1612
law 8328
subst 8327 283 5932 6158 8329
subst 8306 8307 8181 8326 8330
refl 8303
law 8332
subst 8305 1612 8181 8331 8333
* 1 7843
= 7995 8335
refl 7989
law 8337
subst 8336 168 7723 8167 8338
subst 7997 8303 8182 8334 8339
subst 7997 8182 8006 8302 8340
subst 7997 8006 7998 8180 8341
subst 7997 7998 1597 8003 8342
subst 7996 7989 1597 8343 8338
* 3265 1
= 8345 7869
= 1 7992
= 7992 1
* 512 283
* 8349 1597
* 519 561
* 8351 3265
* 1 3265
= 8352 8353
* 519 1
= 8355 7926
spec 66 512 906
spec 8356 283 8357
refl 8350
law 8359
subst 8354 8349 1597 8358 8360
= 1 8352
* 8351 1
* 519 571
= 8363 8364
* 690 5
* 8366 1
* 690 59
= 8367 8368
all 8369
spec 86 512 906
spec 8370 283 8371
spec 8365 1597 8372
subst 8362 8350 7990 8373 8360
subst 8348 8350 7810 8361 8374
refl 7990
law 8376
subst 8347 7990 7810 8375 8377
refl 7811
law 8379
subst 8346 7810 7990 8378 8380
subst 7994 1597 7989 8344 8381
* 7843 1
* 2187 8383
* 7995 8355
= 8384 8385
* 2233 59
* 690 1
* 568 8388
= 8387 8389
all 8390
* 3867 59
* 2458 70
= 8392 8393
all 8394
all 8395
spec 354 168 906
spec 8396 512 8397
spec 8391 1612 8398
spec 8386 7852 8399
subst 7988 7991 7811 8382 8400
refl 7873
law 8402
subst 7987 7873 7811 8401 8403
refl 7867
law 8405
subst 7986 7811 7873 8404 8406
subst 7872 7875 7858 7984 8407
+ 7864 1
= 7865 8409
refl 7863
law 8411
subst 8410 7809 7812 906 8412
subst 7866 7867 7858 8408 8413
+ 7845 1
* 3266 8415
+ 7864 7962
= 8416 8417
* 7833 8
+ 7834 7968
= 8419 8420
all 8421
spec 74 1598 906
spec 8422 7853 8423
spec 8418 1 8424
subst 7861 7863 7858 8414 8425
mp 7859 7860 8426
intro 8427
mp 7851 7855 8428
intro 8429
mp 7842 906 8430
intro 8431
gen 8432
mp 7815 7831 8433
intro 8434
dne 8435
mp 7808 906 8436
intro 8437
gen 8438
mp 7702 7799 8439
intro 8440
dne 8441
mp 7699 906 8442
intro 8443
gen 8444
mp 378 906 8445
intro 8446
dne 8447
intro 8448
intro 8449
intro 8450
intro 8451
gen 8452
gen 8453
gen 8454
gen 8455
mp 401 7689 8456
intro 8457
* 5758 69
= 8459 1
* 112 83
* 112 69
* 127 8462
= 8463 1
* 112 6093
* 146 148
= 1 8466
spec 8065 70 8066
refl 350
law 8469
subst 8467 350 8465 8468 8470
= 8463 5634
= 8462 1
* 17 148
= 1 8474
= 8474 1
= 8474 70
refl 6093
law 8478
subst 8477 70 7129 7253 8479
subst 8476 7632 7495 7653 8480
subst 8475 6093 7495 8481 8479
* 17 64
= 8035 1
* 1 69
= 8044 59
refl 8485
law 8487
subst 8486 69 5787 7400 8488
* 7129 5
spec 7245 5 7246
* 70 5
= 8056 7129
refl 8492
law 8494
subst 8493 70 7129 7253 8495
= 1 8056
spec 7228 5 7258
subst 8497 8492 8483 8498 8495
subst 8484 8492 8490 8496 8499
subst 8484 8490 8485 8491 8500
subst 8484 8485 7495 8489 8501
= 8462 238
refl 83
law 8504
subst 8503 59 64 7221 8505
subst 8473 8483 7495 8502 8506
subst 8473 7495 6093 8482 8507
refl 8461
law 8509
subst 8472 83 6093 8508 8510
subst 8464 8465 350 8471 8511
spec 6496 59 6499
subst 8460 8461 350 8512 8513
gen 8514
gen 8515
gen 8516
gen 8517
mp 355 8458 8518
intro 8519
spec 337 1 906
mp 229 8521 906
* 168 1
* 17 7126
s 8524
= 8523 8525
imp 8526 89
all 8527
imp 8528 89
s 59
* 6 8530
= 8531 341
spec 8527 8530 906
s 64
* 193 8534
* 1 1
* 1 8536
s 8537
= 8535 8538
subst 1872 5 193 906 1874
* 6 5
s 8541
* 1856 8542
= 8543 1
+ 8536 8537
+ 8536 8545
+ 8536 8546
+ 1 8547
+ 1 8548
+ 1 8549
+ 51 8550
+ 51 8551
* 193 193
* 193 8553
s 8554
* 6 6
* 6 8556
s 8557
= 1 8558
= 8558 1
+ 8551 51
+ 339 340
+ 339 8562
+ 339 8563
+ 5 8564
+ 5 8565
+ 5 8566
+ 51 8567
+ 8568 51
= 8569 1
+ 8550 51
+ 51 8571
+ 8567 51
+ 51 8573
= 8574 216
= 8573 1
+ 51 8549
+ 1 8577
spec 6625 8549 6627
+ 8549 51
+ 1 8580
+ 8566 51
+ 5 8582
= 8583 8
= 8582 1
+ 51 8548
+ 1 8586
spec 6625 8548 6627
+ 8548 51
+ 1 8589
+ 8565 51
+ 5 8591
= 8592 8
= 8591 1
+ 51 8547
+ 1 8595
spec 6625 8547 6627
+ 8547 51
+ 1 8598
+ 8564 51
+ 5 8600
= 8601 8
= 8600 1
+ 51 8546
+ 8536 8604
+ 339 216
+ 339 1
+ 51 8607
= 8606 8608
+ 7126 8
+ 7126 1
+ 5 8611
= 8610 8612
all 8613
spec 34 8536 906
spec 8614 51 8615
spec 8609 8546 8616
+ 8546 51
+ 8536 8618
+ 8563 51
+ 339 8620
= 8621 8607
= 8620 1
+ 51 8545
+ 8536 8624
spec 8609 8545 8616
+ 8545 51
+ 8536 8627
+ 8562 51
+ 339 8629
= 8630 8607
= 8629 1
+ 51 8537
+ 8536 8633
spec 8609 8537 8616
+ 8537 51
+ 8536 8636
+ 340 51
+ 339 8638
= 8639 8607
+ 340 1
+ 1 340
= 8641 8642
spec 15 8537 906
spec 8643 51 8644
refl 8637
law 8646
subst 8640 8636 8633 8645 8647
+ 8562 1
+ 339 8641
= 8649 8650
+ 7126 5
+ 8652 1
= 8653 8610
all 8654
spec 23 8536 906
spec 8655 8537 8656
spec 8651 51 8657
subst 8632 8637 8634 8648 8658
subst 8632 8634 8624 8635 8659
refl 8628
law 8661
subst 8631 8627 8624 8660 8662
+ 8563 1
+ 339 8649
= 8664 8665
spec 8655 8545 8656
spec 8666 51 8667
subst 8623 8628 8625 8663 8668
subst 8623 8625 8604 8626 8669
refl 8619
law 8671
subst 8622 8618 8604 8670 8672
+ 8564 1
+ 339 8664
= 8674 8675
spec 8655 8546 8656
spec 8676 51 8677
subst 8603 8619 8605 8673 8678
subst 8603 8605 8595 8617 8679
refl 8599
law 8681
subst 8602 8598 8595 8680 8682
+ 8565 1
+ 5 8674
= 8684 8685
spec 22 8547 5070
spec 8686 51 8687
subst 8594 8599 8596 8683 8688
subst 8594 8596 8586 8597 8689
refl 8590
law 8691
subst 8593 8589 8586 8690 8692
+ 8566 1
+ 5 8684
= 8694 8695
spec 22 8548 5070
spec 8696 51 8697
subst 8585 8590 8587 8693 8698
subst 8585 8587 8577 8588 8699
refl 8581
law 8701
subst 8584 8580 8577 8700 8702
+ 8567 1
+ 5 8694
= 8704 8705
spec 22 8549 5070
spec 8706 51 8707
subst 8576 8581 8578 8703 8708
subst 8576 8578 8551 8579 8709
refl 8572
law 8711
subst 8575 8571 8551 8710 8712
+ 8568 1
+ 51 8704
= 8714 8715
spec 7176 8550 7177
spec 8716 51 8717
subst 8570 8572 8552 8713 8718
s 8551
= 1 8569
+ 8551 0
s 8722
+ 8568 0
s 8724
= 8725 193
add0 8551
law 8727
refl 8723
law 8729
subst 8726 8722 8551 8728 8730
addS 8551 0
law 8732
subst 8570 8723 8720 8731 8733
refl 8561
law 8735
subst 8721 8561 8720 8734 8736
= 8558 193
= 8557 1
+ 1 8536
+ 1 8740
+ 51 8741
* 216 8742
+ 5 339
+ 5 8744
+ 51 8745
* 5289 8746
= 8747 1
+ 1 8546
+ 8742 8749
+ 5 8563
+ 8746 8751
= 8752 1
+ 8741 8749
+ 51 8754
+ 8745 8751
+ 51 8756
= 8757 216
= 8756 1
+ 8740 8749
+ 1 8760
+ 8744 8751
+ 5 8762
= 8763 8
= 8762 1
+ 8536 8749
+ 1 8766
+ 339 8751
+ 5 8768
= 8769 8
+ 339 8
+ 5 8607
= 8771 8772
spec 8614 1 8615
spec 8773 8546 8774
refl 8767
law 8776
subst 8770 8766 8548 8775 8777
+ 8744 1
= 8779 8772
spec 22 8536 5070
spec 8780 8749 8781
subst 8765 8767 8549 8778 8782
refl 8761
law 8784
subst 8764 8760 8549 8783 8785
+ 8745 1
+ 5 8779
= 8787 8788
spec 22 8740 5070
spec 8789 8749 8790
subst 8759 8761 8550 8786 8791
refl 8755
law 8793
subst 8758 8754 8550 8792 8794
+ 8746 1
+ 51 8787
= 8796 8797
spec 7176 8741 7177
spec 8798 8749 8799
subst 8753 8755 8551 8795 8800
* 51 8742
* 1 8742
+ 8802 8803
* 51 8746
* 5 8746
+ 8805 8806
= 8807 1
+ 8742 8803
+ 8746 8806
= 8810 8796
= 8806 1
* 1 8741
+ 52 8813
* 5 8745
+ 5121 8815
= 8816 1
+ 1 8813
+ 5 8815
= 8819 8
= 8815 1
* 1 8740
+ 8536 8822
* 5 8744
+ 339 8824
= 8825 8607
* 5 8
+ 339 59
= 8827 8828
spec 73 1 5175
spec 8829 8536 8830
refl 8823
law 8832
subst 8826 8822 8545 8831 8833
spec 8829 8740 8830
subst 8821 8823 8546 8834 8835
refl 8818
law 8837
subst 8820 8813 8546 8836 8838
+ 1 8815
= 8816 8840
refl 8814
law 8842
subst 8841 52 1 5183 8843
subst 8817 8818 8749 8839 8844
spec 5190 8741 5191
subst 8812 8814 8749 8845 8846
refl 8809
law 8848
subst 8811 8803 8749 8847 8849
+ 1 8806
= 8807 8851
= 8805 1
* 51 8741
+ 905 8854
* 51 8745
+ 905 8856
= 8857 1
+ 51 8854
+ 51 8856
= 8860 216
= 8856 1
* 51 8740
+ 55 8863
* 51 8744
+ 760 8865
= 8866 1
+ 1 8863
+ 5 8865
= 8869 8
= 8865 1
* 51 8536
+ 55 8872
* 51 339
+ 760 8874
= 8875 1
+ 1 8872
+ 5 8874
= 8878 8
spec 56 8536 906
refl 8877
law 8881
subst 8879 8872 8536 8880 8882
+ 1 8874
= 8875 8884
refl 8873
law 8886
subst 8885 55 1 5693 8887
subst 8876 8877 8740 8883 8888
spec 6593 1 6594
spec 6592 8536 8890
subst 8871 8873 8740 8889 8891
refl 8868
law 8893
subst 8870 8863 8740 8892 8894
+ 1 8865
= 8866 8896
refl 8864
law 8898
subst 8897 55 1 5693 8899
subst 8867 8868 8741 8895 8900
spec 6592 8740 8890
subst 8862 8864 8741 8901 8902
refl 8859
law 8904
subst 8861 8854 8741 8903 8905
+ 1 8856
= 8857 8907
refl 8855
law 8909
subst 8908 905 51 907 8910
subst 8858 8859 8742 8906 8911
spec 7321 8741 7322
subst 8853 8855 8742 8912 8913
refl 8804
law 8915
subst 8852 8802 8742 8914 8916
subst 8808 8809 8750 8850 8917
spec 5293 1 5294
spec 5292 8742 8919
subst 8748 8804 8750 8918 8920
subst 8748 8750 8551 8801 8921
* 216 8553
* 5289 8556
= 8924 5290
= 8556 1
* 216 216
* 5289 5289
= 8928 1
+ 216 8740
spec 7175 8740 7767
* 1 216
+ 7319 8932
* 51 5289
* 5 5289
+ 8934 8935
= 8936 1
+ 216 8932
+ 5289 8935
= 8939 7174
= 8935 1
+ 52 8536
+ 5121 339
+ 1 339
= 8943 8944
refl 8942
law 8946
subst 8945 52 1 5183 8947
spec 5190 1 5191
subst 8941 8942 8740 8948 8949
refl 8938
law 8951
subst 8940 8932 8740 8950 8952
+ 1 8935
= 8936 8954
= 8934 1
+ 905 760
= 8957 1
+ 51 55
+ 51 760
= 8960 216
refl 8959
law 8962
subst 8961 55 1 5693 8963
+ 1 760
= 8957 8965
refl 7320
law 8967
subst 8966 905 51 907 8968
subst 8958 8959 216 8964 8969
spec 7321 1 7322
subst 8956 7320 216 8970 8971
refl 8933
law 8973
subst 8955 7319 216 8972 8974
subst 8937 8938 8930 8953 8975
spec 5292 216 8919
subst 8929 8933 8930 8976 8977
subst 8929 8930 8742 8931 8978
* 216 193
* 5289 6
= 8981 5290
refl 8980
law 8983
subst 8982 193 216 7788 8984
* 1 6
= 8556 8986
refl 8553
law 8988
subst 8987 193 216 7788 8989
subst 8926 8980 8927 8985 8990
subst 8926 8927 8742 8979 8991
refl 8923
law 8993
subst 8925 8553 8742 8992 8994
* 1 8556
= 8557 8996
refl 8554
law 8998
subst 8997 193 216 7788 8999
subst 8739 8923 8743 8995 9000
subst 8739 8743 8551 8922 9001
refl 8555
law 9003
subst 8738 8554 8551 9002 9004
subst 8560 8720 8561 8737 9005
subst 8560 8561 8552 8719 9006
subst 8559 8555 8552 9007 9004
+ 51 216
+ 51 8740
* 9009 9010
+ 51 5289
+ 51 8744
* 9012 9013
= 9014 1
+ 1 8749
+ 51 9016
+ 9010 9017
+ 5 8751
+ 51 9019
+ 9013 9020
= 9021 1
+ 8740 9017
+ 51 9023
+ 8744 9020
+ 51 9025
= 9026 216
= 9025 1
+ 8536 9017
+ 1 9029
+ 339 9020
+ 5 9031
= 9032 8
= 9031 1
+ 8536 9016
+ 51 9035
+ 339 9019
+ 51 9037
= 9038 216
= 9037 1
spec 8773 8749 8774
subst 9040 8767 8549 8778 9041
refl 9036
law 9043
subst 9039 9035 8549 9042 9044
spec 8609 9016 8616
subst 9034 9036 8577 9045 9046
refl 9030
law 9048
subst 9033 9029 8577 9047 9049
spec 8780 9017 8781
subst 9028 9030 8578 9050 9051
subst 9028 8578 8551 8579 9052
refl 9024
law 9054
subst 9027 9023 8551 9053 9055
+ 9013 1
+ 51 8779
= 9057 9058
spec 7176 8740 7177
spec 9059 9017 9060
subst 9022 9024 8552 9056 9061
* 51 9010
* 216 9010
+ 9063 9064
* 51 9013
* 5289 9013
+ 9066 9067
= 9068 1
+ 9010 9064
+ 9013 9067
= 9071 9057
= 9067 1
+ 1 8545
+ 9010 9074
+ 5 8562
+ 9013 9076
= 9077 1
+ 8740 9074
+ 51 9079
+ 8744 9076
+ 51 9081
= 9082 216
= 9081 1
+ 8536 9074
+ 1 9085
+ 339 9076
+ 5 9087
= 9088 8
spec 8773 8545 8774
refl 9086
law 9091
subst 9089 9085 8749 9090 9092
spec 8780 9074 8781
subst 9084 9086 9016 9093 9094
refl 9080
law 9096
subst 9083 9079 9016 9095 9097
spec 9059 9074 9060
subst 9078 9080 9017 9098 9099
* 1 9010
+ 9063 9101
* 5 9013
+ 9066 9103
= 9104 1
+ 9010 9101
+ 9013 9103
= 9107 9057
= 9103 1
+ 52 8822
+ 5121 8824
= 9111 1
+ 1 8822
+ 5 8824
= 9114 8
refl 9113
law 9116
subst 9115 8822 8545 8831 9117
+ 1 8824
= 9111 9119
refl 9110
law 9121
subst 9120 52 1 5183 9122
subst 9112 9113 9074 9118 9123
spec 5190 8740 5191
subst 9109 9110 9074 9124 9125
refl 9106
law 9127
subst 9108 9101 9074 9126 9128
+ 1 9103
= 9104 9130
= 9066 1
+ 905 8863
+ 905 8865
= 9134 1
+ 51 8863
+ 51 8865
= 9137 216
refl 9136
law 9139
subst 9138 8863 8740 8892 9140
= 9134 8896
refl 9133
law 9143
subst 9142 905 51 907 9144
subst 9135 9136 9010 9141 9145
spec 7321 8740 7322
subst 9132 9133 9010 9146 9147
refl 9102
law 9149
subst 9131 9063 9010 9148 9150
subst 9105 9106 9075 9129 9151
spec 5292 9010 8919
subst 9073 9102 9075 9152 9153
subst 9073 9075 9017 9100 9154
refl 9070
law 9156
subst 9072 9064 9017 9155 9157
+ 1 9067
= 9068 9159
refl 9065
law 9161
subst 9160 9063 9010 9148 9162
subst 9069 9070 9018 9158 9163
* 9012 1
+ 55 5290
= 9165 9166
spec 5293 216 5294
spec 9167 9010 9168
subst 9015 9065 9018 9164 9169
subst 9015 9018 8552 9062 9170
* 193 1
s 9172
* 9009 9173
* 9012 8542
= 9175 9165
= 8542 1
+ 8740 51
+ 8744 51
= 9179 1
+ 51 8536
+ 1 9181
spec 6625 8536 6627
+ 8536 51
+ 1 9184
+ 339 51
+ 5 9186
= 9187 8
= 8607 8944
spec 15 8536 906
spec 9189 51 9190
refl 9185
law 9192
subst 9188 9184 9181 9191 9193
spec 8780 51 8781
subst 9180 9185 9182 9194 9195
subst 9180 9182 9010 9183 9196
s 8740
= 1 9179
+ 8740 0
s 9200
+ 8744 0
s 9202
= 9203 193
add0 8740
law 9205
refl 9201
law 9207
subst 9204 9200 8740 9206 9208
addS 8740 0
law 9210
subst 9180 9201 9198 9209 9211
refl 9178
law 9213
subst 9199 9178 9198 9212 9214
= 8542 193
= 8541 1
* 216 1
* 5289 5
= 9219 1
+ 55 8536
+ 760 339
= 9222 8944
refl 9221
law 9224
subst 9223 55 1 5693 9225
spec 5292 1 8919
subst 9220 9221 8740 9226 9227
= 8541 64
refl 9172
law 9230
subst 9229 193 216 7788 9231
subst 9217 9218 8740 9228 9232
refl 9173
law 9234
subst 9216 9172 8740 9233 9235
subst 9177 9198 9178 9215 9236
subst 9177 9178 9010 9197 9237
refl 9174
law 9239
subst 9176 9173 9010 9238 9240
* 1 8542
= 8543 9242
s 193
= 1856 1
+ 216 51
+ 5289 51
= 9247 1
+ 51 1105
+ 51 7739
= 9250 216
refl 9249
law 9252
subst 9251 1105 216 7772 9253
spec 7175 51 7767
subst 9248 9249 9009 9254 9255
s 216
= 1 9247
+ 216 0
s 9259
+ 5289 0
s 9261
= 9262 193
add0 216
law 9264
refl 9260
law 9266
subst 9263 9259 216 9265 9267
addS 216 0
law 9269
subst 9248 9260 9257 9268 9270
refl 9246
law 9272
subst 9258 9246 9257 9271 9273
= 1856 193
refl 9244
law 9276
subst 9275 193 216 7788 9277
subst 9245 9257 9246 9274 9278
subst 9245 9246 9009 9256 9279
* 9244 9173
refl 9281
law 9282
subst 9243 9244 9009 9280 9283
subst 8544 9174 9011 9241 9284
subst 8544 9011 8552 9171 9285
subst 8544 8552 8555 9008 9286
subst 8539 193 5 8540 9287
mp 8532 8533 9288
intro 9289
mp 8529 906 9290
intro 9291
gen 9292
mp 196 8522 9293
intro 9294
dne 9295
intro 9296
gen 9297
mp 347 8520 9298
intro 9299
spec 198 1 906
= 0 1
imp 9302 89
imp 229 9303
spec 189 0 906
spec 9304 1 9305
mp 229 9306 906
subst 3875 1 0 906 3998
mp 9302 9307 9308
intro 9309
mp 192 9301 9310
intro 9311
gen 9312
mp 338 9300 9313
intro 9314
imp 316 89
all 9316
= 3660 17
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
imp 616 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
* 193 5
spec 300 9328 906
spec 9327 17 9329
imp 624 89
all 9331
imp 9332 89
spec 9331 1 906
imp 3667 624
* 381 1
+ 9336 5
= 9337 512
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
imp 1260 9342
imp 9343 89
imp 9344 1269
all 9345
= 309 519
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 307 9351
imp 9352 89
= 519 318
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
imp 307 9358
imp 9359 89
imp 9353 9360
all 9361
all 9362
spec 329 112 906
spec 9363 17 9364
spec 9346 5 9365
spec 9335 1 9366
mp 316 9367 906
mp 325 9334 9368
intro 9369
mp 9333 906 9370
intro 9371
gen 9372
mp 9317 9330 9373
intro 9374
dne 9375
gen 9376
gen 9377
gen 9378
mp 336 9315 9379
intro 9380
mp 315 906 3806
intro 9382
dne 9383
mp 307 906 9384
mp 313 906 906
intro 9386
intro 9387
mp 315 906 9388
intro 9389
dne 9390
spec 464 1 906
= 364 1
= 1 3819
subst 9394 309 127 906 3830
subst 9393 309 318 3831 9395
mp 319 9392 9396
intro 9397
mp 466 906 9398
intro 9399
gen 9400
mp 312 9391 9401
intro 9402
dne 9403
mp 322 9385 9404
intro 9405
intro 9406
gen 9407
gen 9408
gen 9409
gen 9410
mp 330 9381 9411
intro 9412
= 289 168
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
imp 287 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 299 9423
all 9424
= 7 168
imp 9426 89
all 9427
imp 9428 89
+ 8523 5
= 9430 0
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
imp 9429 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
ind 299
+ 58 0
= 9442 0
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
imp 220 9447
imp 9448 89
spec 9438 0 906
mp 220 906 7704
* 193 0
+ 9452 0
= 9453 0
spec 9444 0 906
* 6 0
+ 9456 0
= 9457 1
mul0 193
law 9459
add0 9452
law 9461
subst 9458 9452 0 9460 9462
mp 9454 9455 9463
intro 9464
mp 9446 9451 9465
intro 9466
mp 9449 9450 9467
intro 9468
mp 9440 9441 9469
+ 571 5
= 9471 283
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
imp 6794 9476
imp 9477 89
imp 9478 89
all 9479
imp 9480 89
mp 293 906 906
intro 9482
intro 9483
mp 295 906 9484
intro 9485
dne 9486
+ 3871 5
= 9488 561
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
imp 6885 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
= 6 283
imp 9499 89
= 1536 561
imp 9501 89
all 9502
imp 9503 89
+ 571 168
= 9505 283
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
imp 9504 9510
imp 9511 89
spec 9496 6 906
imp 7738 89
= 1542 5
imp 9515 89
all 9516
imp 9517 89
imp 9514 9518
imp 1141 9519
spec 210 6 906
spec 9520 283 9521
mp 3007 9522 906
mp 9500 9523 906
mp 9504 906 9524
+ 288 6
= 9526 168
spec 9507 1 906
+ 568 168
= 9529 1
s 289
s 3853
= 9532 193
refl 9531
law 9534
subst 9533 289 17 906 9535
addS 288 5
law 9537
subst 9530 9531 168 9536 9538
mp 9527 9528 9539
intro 9540
mp 9509 9525 9541
intro 9542
mp 9512 9513 9543
intro 9544
mp 9498 906 9545
intro 9546
+ 571 0
= 9548 283
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
imp 4635 9553
imp 9554 89
spec 9496 0 906
spec 220 112 906
mp 4635 906 9557
* 283 193
+ 9559 0
= 9560 168
spec 9550 193 906
+ 4303 0
= 9563 1
+ 288 283
= 4144 1
+ 64 1
+ 64 168
= 9567 9568
= 1 561
= 1 168
refl 6
law 9572
subst 9571 6 283 906 9573
refl 283
law 9575
subst 9570 283 6 9574 9576
+ 58 6
refl 9578
law 9579
subst 9569 6 283 9577 9580
subst 9566 9526 168 9539 9581
mulS 283 1
law 9583
add0 9559
law 9585
subst 9564 9559 9565 9584 9586
subst 9564 9565 168 9582 9587
mp 9561 9562 9588
intro 9589
mp 9552 9558 9590
intro 9591
mp 9555 9556 9592
intro 9593
mp 9498 906 9594
intro 9595
mp 9500 9547 9596
intro 9597
dne 9598
mp 9498 906 9599
intro 9600
gen 9601
mp 292 9487 9602
intro 9603
dne 9604
intro 9605
mp 295 906 4033
intro 9607
dne 9608
mp 287 9606 9609
mp 9481 906 9610
intro 9611
gen 9612
mp 298 906 9613
intro 9614
dne 9615
intro 9616
gen 9617
mp 9425 9470 9618
gen 9619
mp 301 9413 9620
intro 9621
= 8 283
imp 9623 89
all 9624
imp 9625 89
imp 9626 268
imp 229 9627
all 9628
imp 9629 272
imp 9630 89
imp 9631 89
imp 229 9632
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
imp 280 9637
all 9638
= 8 0
imp 9640 89
all 9641
imp 9642 89
imp 9643 268
imp 229 9644
all 9645
imp 9646 200
imp 9647 89
imp 9648 89
imp 229 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
ind 280
= 59 168
imp 9656 89
all 9657
imp 9658 89
imp 9643 9659
imp 229 9660
all 9661
imp 102 89
imp 9662 9663
imp 9664 89
imp 9665 89
imp 220 9666
imp 9667 89
spec 9652 193 906
= 216 0
imp 9670 89
all 9671
imp 9672 89
spec 181 0 906
imp 108 229
imp 225 9675
all 9676
spec 125 51 906
spec 9677 1 9678
spec 9676 0 9679
mp 229 9680 906
mp 9643 9681 906
mp 9673 9674 9682
intro 9683
dne 9684
intro 9685
intro 9686
gen 9687
mp 9662 906 9688
mp 102 9689 3642
intro 9690
mp 9665 9451 9691
intro 9692
mp 9668 9669 9693
intro 9694
mp 9654 9655 9695
= 8 561
imp 9697 89
all 9698
imp 9699 89
imp 9700 268
imp 229 9701
all 9702
imp 635 89
imp 9703 9704
imp 9705 89
imp 9706 89
imp 229 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
* 5 168
= 216 9713
imp 9714 89
all 9715
imp 9716 89
* 17 283
= 59 9718
imp 9719 89
all 9720
imp 9721 89
imp 9626 9722
imp 229 9723
all 9724
= 113 9713
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
imp 9725 9730
imp 9731 89
imp 9732 89
imp 9717 9733
imp 9734 89
spec 9710 8986 906
= 216 168
imp 9737 89
all 9738
imp 9739 89
spec 236 1 906
spec 235 6 9741
mp 229 9742 906
spec 220 5 906
mp 9740 9743 9744
mp 9717 906 9745
imp 9571 89
= 70 112
imp 9748 89
all 9749
imp 9750 89
= 70 148
imp 9752 89
all 9753
imp 9754 89
imp 9751 9755
spec 249 1 906
spec 248 5 9757
spec 9756 168 9758
imp 363 416
imp 229 9760
spec 9761 1 906
mp 229 9762 906
spec 251 17 7008
spec 209 168 4409
mp 9626 9765 906
mp 9747 9766 906
mp 287 9764 9767
mp 264 9763 9768
mp 268 9759 9769
mp 9722 906 9770
intro 9771
= 64 9713
spec 9720 5 906
= 7129 9718
subst 3875 1 168 906 3998
* 1 283
= 288 9777
spec 66 168 906
spec 9778 5 9779
subst 9775 168 1 9776 9780
mp 9773 9774 9781
intro 9782
mp 9722 906 9783
intro 9784
mp 9747 9772 9785
intro 9786
dne 9787
intro 9788
intro 9789
gen 9790
mp 9725 906 9791
= 8 9713
imp 9793 89
all 9794
imp 9795 89
spec 2781 1 2782
spec 4576 8986 9797
mp 121 9798 906
spec 259 1 906
spec 258 6 9800
mp 9740 9801 9744
mp 9796 9799 9802
mp 9729 9792 9803
intro 9804
mp 9732 9746 9805
intro 9806
mp 9735 9736 9807
intro 9808
intro 9809
mp 121 906 906
intro 9811
intro 9812
mp 273 906 9813
intro 9814
dne 9815
mp 121 9810 9816
intro 9817
mp 271 906 906
intro 9819
intro 9820
mp 273 906 9821
intro 9822
dne 9823
mp 271 9818 9824
intro 9825
mp 274 906 906
intro 9827
intro 9828
mp 276 906 9829
intro 9830
dne 9831
mp 274 9826 9832
intro 9833
mp 276 906 2964
intro 9835
dne 9836
mp 229 9834 9837
intro 9838
mp 277 9839 906
mp 9712 906 9840
intro 9841
gen 9842
mp 279 906 9843
intro 9844
dne 9845
intro 9846
gen 9847
mp 9639 9696 9848
gen 9849
mp 282 9622 9850
intro 9851
+ 5124 1
= 9853 69
imp 9854 89
all 9855
imp 9856 89
= 25 5124
imp 9858 89
all 9859
imp 9860 89
= 113 5977
imp 9862 89
all 9863
imp 9864 89
+ 5977 1
= 9866 5
imp 9867 89
all 9868
imp 9869 89
imp 9870 121
imp 9865 9871
spec 4577 5121 4578
spec 9872 59 9873
= 5 5121
spec 4416 5121 4417
= 1 5124
refl 5121
law 9878
subst 9877 5121 5 5147 9879
mp 9875 9876 9880
mp 9861 9874 9881
= 9866 148
imp 9883 89
all 9884
imp 9885 89
imp 229 9886
imp 6816 9887
= 147 5988
imp 9889 89
all 9890
imp 9891 89
imp 108 9892
imp 4627 9893
all 9894
= 2496 112
imp 9896 89
all 9897
imp 9898 89
* 364 17
+ 9900 1
= 9901 148
imp 9902 89
all 9903
imp 9904 89
imp 108 9905
imp 9899 9906
all 9907
all 9908
spec 157 5 906
spec 9909 5 9910
spec 9895 51 9911
spec 9888 1 9912
mp 2999 9913 3001
mp 229 9914 906
mp 9857 9882 9915
intro 9916
gen 9917
gen 9918
mp 260 9852 9919
intro 9920
+ 7741 1
= 9922 7739
imp 9923 89
all 9924
imp 9925 89
= 5855 18
imp 9927 89
all 9928
imp 9929 89
imp 9930 4574
all 9931
spec 166 5 906
spec 9932 1 9933
spec 164 51 9934
= 169 7739
imp 9936 89
all 9937
imp 9938 89
= 9922 168
imp 9940 89
all 9941
imp 9942 89
+ 6140 1
= 9944 283
imp 9945 89
all 9946
imp 9947 89
= 9944 5
imp 9949 89
all 9950
imp 9951 89
imp 1141 9952
imp 9948 9953
+ 5302 1
= 9955 17
imp 9956 89
all 9957
imp 9958 89
= 9955 5
imp 9960 89
all 9961
imp 9962 89
imp 108 9963
imp 9959 9964
all 9965
spec 125 7739 906
spec 9966 6 9967
spec 9954 1105 9968
= 7739 6
imp 7743 9952
spec 110 7739 906
spec 9971 6 9972
subst 9571 6 5289 7760 9573
subst 7743 5289 6 9974 7740
mp 9970 9973 9975
mp 9943 9969 9976
= 7 7739
imp 9978 89
all 9979
imp 9980 89
= 665 168
imp 9982 89
all 9983
imp 9984 89
imp 186 1141
imp 9985 9986
spec 1154 193 1155
spec 9987 1105 9988
mp 173 9989 906
= 193 1105
imp 7770 186
spec 110 193 906
spec 9992 1105 9993
subst 7773 1105 216 7772 7786
subst 7770 216 1105 9995 7788
mp 9991 9994 9996
mp 9981 9990 9997
mp 9939 9977 9998
mp 9926 9935 9999
intro 10000
gen 10001
gen 10002
mp 253 9921 10003
intro 10004
= 5634 348
imp 10006 89
all 10007
imp 10008 89
* 112 64
= 10010 69
spec 10007 64 906
* 127 5787
= 10013 1
* 238 5
* 5988 17
= 10016 7129
refl 10015
law 10018
subst 10017 238 17 906 10019
= 1 10016
spec 6497 1 6498
spec 6023 5 10022
subst 10021 10015 10010 10023 10019
subst 10014 10015 69 10020 10024
mp 10011 10012 10025
intro 10026
mp 10009 906 10027
intro 10028
gen 10029
mp 241 906 10030
intro 10031
dne 10032
intro 10033
gen 10034
gen 10035
gen 10036
mp 250 10005 10037
intro 10038
+ 905 1
= 10040 69
imp 10041 89
all 10042
imp 10043 89
= 216 905
imp 10045 89
all 10046
imp 10047 89
= 10040 5
imp 10049 89
all 10050
imp 10051 89
imp 10052 229
imp 10048 10053
spec 9677 905 9678
spec 10054 59 10055
= 51 905
= 51 1
imp 10058 229
spec 110 51 906
spec 10059 905 10060
= 1 905
refl 905
law 10063
subst 10062 905 51 907 10064
mp 10057 10061 10065
mp 10048 10056 10066
= 10040 148
imp 10068 89
all 10069
imp 10070 89
imp 229 10071
imp 493 10072
= 4646 5988
imp 10074 89
all 10075
imp 10076 89
imp 108 10077
imp 359 10078
all 10079
spec 4661 5 4662
spec 10080 51 10081
spec 10073 1 10082
mp 225 10083 906
mp 229 10084 906
mp 10044 10067 10085
intro 10086
intro 10087
gen 10088
gen 10089
mp 237 10039 10090
intro 10091
imp 97 220
spec 175 0 906
spec 10093 1 10094
mp 97 10095 6776
gen 10096
mp 221 10092 10097
intro 10098
spec 1154 1 1155
spec 6770 5 10100
spec 1837 1 1838
mp 108 10102 906
mp 187 10103 906
mp 186 10101 10104
mp 204 10105 906
mp 1128 1129 10106
intro 10107
dne 10108
intro 10109
intro 10110
gen 10111
gen 10112
mp 215 10099 10113
intro 10114
mp 192 9301 906
= 562 112
imp 10117 89
all 10118
imp 10119 89
spec 10118 1 906
+ 561 5
= 10122 1
= 1 133
refl 135
law 10125
subst 10124 135 17 906 10126
subst 4938 17 135 10127 4945
= 10122 128
+ 51 2788
+ 112 193
+ 127 6
= 1 10132
= 10132 1
+ 112 216
+ 127 5289
= 10136 1
+ 51 113
+ 51 2586
= 10139 216
spec 5527 1 5528
refl 10138
law 10142
subst 10140 113 2788 10141 10143
+ 127 216
+ 51 128
= 10145 10146
spec 5539 51 5540
spec 10147 1 10148
subst 10137 10138 10130 10144 10149
= 10132 128
refl 10131
law 10152
subst 10151 193 216 7788 10153
subst 10134 10135 10130 10150 10154
subst 10133 10131 10130 10155 10153
+ 5932 1
+ 5270 5
= 10158 1
+ 5270 1
= 10160 10146
spec 7176 112 7177
spec 10161 1 10162
subst 10159 10138 10130 10144 10163
= 10122 13
refl 665
law 10166
subst 10165 283 5932 6158 10167
subst 10123 10157 10130 10164 10168
subst 10123 10130 10131 10156 10169
subst 10129 193 5 8540 10170
subst 10123 135 17 10128 10171
mp 6765 10121 10172
intro 10173
mp 10120 906 10174
intro 10175
gen 10176
mp 196 10116 10177
intro 10178
dne 10179
mp 6768 906 10180
intro 10181
= 112 1
= 112 113
= 1 6144
refl 7746
law 10186
subst 10185 7746 17 8157 10187
subst 10184 0 1 9308 10188
subst 10183 25 5 906 10189
mp 37 906 10190
intro 10191
dne 10192
mp 6768 906 10193
intro 10194
mp 192 10182 10195
intro 10196
dne 10197
mp 6768 906 10198
intro 10199
gen 10200
mp 107 906 10201
intro 10202
dne 10203
intro 10204
intro 10205
gen 10206
gen 10207
mp 211 10115 10208
intro 10209
imp 186 89
= 8 168
imp 10212 89
all 10213
imp 10214 89
imp 10211 10215
all 10216
imp 206 10217
all 10218
imp 97 89
imp 10220 9643
all 10221
ind 206
mp 97 906 6776
intro 10224
dne 10225
intro 10226
gen 10227
mp 10222 10223 10228
= 25 283
imp 10230 89
all 10231
imp 10232 89
spec 175 1 906
spec 174 17 10234
imp 9704 363
spec 10236 1 906
= 562 6
imp 10238 89
all 10239
imp 10240 89
imp 635 10241
spec 175 17 906
spec 10242 1 10243
mp 121 10244 906
subst 1151 193 5 8540 10245
mp 6768 906 10246
intro 10247
mp 272 10237 10248
mp 264 10235 10249
subst 9700 193 5 8540 10250
mp 10233 906 10251
intro 10252
gen 10253
mp 196 10116 10254
intro 10255
dne 10256
mp 10215 906 10257
intro 10258
spec 97 6 906
subst 9626 0 1 9308 10260
mp 10215 906 10261
intro 10262
mp 192 10259 10263
intro 10264
dne 10265
intro 10266
gen 10267
intro 10268
gen 10269
mp 10219 10229 10270
mp 207 10210 10271
intro 10272
= 193 0
imp 10274 89
= 6 193
imp 10276 89
all 10277
imp 10278 89
imp 10275 10279
imp 198 10280
all 10281
= 0 0
imp 10283 89
= 0 193
imp 10285 89
all 10286
imp 10287 89
imp 10284 10288
ind 198
refl 0
law 10291
mp 10283 906 10292
intro 10293
dne 10294
intro 10295
mp 10289 10290 10296
= 193 193
spec 10277 1 906
refl 193
law 10300
mp 10298 10299 10301
intro 10302
intro 10303
intro 10304
gen 10305
mp 10282 10297 10306
mp 199 10273 10307
intro 10308
mp 186 10101 906
spec 110 1 906
spec 109 5 10311
subst 1872 5 1 906 1874
mp 3875 10312 10313
mp 204 10310 10314
mp 1128 1129 10315
intro 10316
intro 10317
gen 10318
gen 10319
mp 190 10309 10320
intro 10321
nz 1
law 10323
+ 5 193
= 10325 7744
+ 1 6
= 10327 1087
= 6 0
imp 10328 10329
+ 1 168
= 10331 13
= 168 5
imp 10332 10333
all 10334
spec 46 193 906
spec 10335 0 10336
spec 10330 5 10337
+ 17 6
= 10339 1
= 1 7746
refl 7744
law 10342
subst 10341 7744 5 7750 10343
subst 7722 5 7744 10344 906
+ 17 5289
= 10346 1
+ 17 216
= 10348 7732
spec 5380 51 5381
spec 10349 1 10350
subst 10347 6624 7719 7730 10351
= 10339 25
refl 10325
law 10354
subst 10353 193 216 7788 10355
subst 10340 6623 7719 10352 10356
subst 10340 7719 7 7765 10357
subst 10340 7 7744 10345 10358
mp 10326 10338 10359
mp 10274 10324 10360
mp 89 906 10361
intro 10362
gen 10363
mp 179 906 10364
intro 10365
dne 10366
intro 10367
gen 10368
mp 182 10322 10369
intro 10370
spec 9983 1 906
+ 283 5
= 10373 193
= 1 135
refl 25
law 10376
subst 10375 25 5 906 10377
subst 1872 5 25 10378 1874
= 10373 1
+ 51 42
s 25
s 135
= 1 10383
= 10383 1
+ 42 51
+ 5 112
+ 10387 51
= 10388 1
+ 1 7723
spec 6625 17 6627
+ 1 7741
+ 5 6140
= 10393 8
refl 10392
law 10395
subst 10394 7741 7723 8152 10396
+ 10387 1
= 10398 5378
spec 22 17 5070
spec 10399 51 10400
subst 10389 10392 10390 10397 10401
subst 10389 10390 10381 10391 10402
s 42
= 1 10388
+ 42 0
s 10406
+ 10387 0
s 10408
= 10409 193
add0 42
law 10411
refl 10407
law 10413
subst 10410 10406 42 10412 10414
addS 42 0
law 10416
subst 10389 10407 10404 10415 10417
refl 10386
law 10419
subst 10405 10386 10404 10418 10420
= 10383 193
spec 2789 1 2790
refl 10382
law 10424
subst 10422 25 42 10423 10425
subst 10385 10404 10386 10421 10426
subst 10385 10386 10381 10403 10427
subst 10384 10382 10381 10428 10425
+ 5932 5
= 10430 1
+ 51 135
= 10432 216
refl 7732
law 10434
subst 10433 25 42 10423 10435
= 10157 10138
spec 7176 17 7177
spec 10437 1 10438
subst 10431 7732 10381 10436 10439
= 10373 13
refl 169
law 10442
subst 10441 168 7723 8167 10443
subst 10380 7731 10381 10440 10444
subst 10380 10381 10382 10429 10445
subst 10374 25 5 10379 10446
mp 170 10372 10447
intro 10448
mp 9985 906 10449
intro 10450
gen 10451
mp 107 906 10452
intro 10453
dne 10454
intro 10455
gen 10456
gen 10457
mp 176 10371 10458
intro 10459
spec 130 1 906
+ 113 5
= 10462 18
= 5855 113
= 2586 112
imp 10464 10465
= 2428 8
= 2427 5
imp 10467 10468
all 10469
spec 40 113 906
spec 10470 17 10471
spec 10466 5 10472
+ 2586 17
= 10474 1
+ 1 10387
+ 133 5
= 1 10477
= 10477 1
+ 17 127
+ 10480 5
= 10481 1
+ 5 2788
spec 32 112 5396
+ 17 2586
= 10485 25
refl 5378
law 10487
subst 10486 113 2788 10141 10488
+ 10480 1
+ 17 128
= 10490 10491
spec 5027 112 5028
spec 10492 1 10493
subst 10482 5378 10483 10489 10494
subst 10482 10483 10476 10484 10495
= 10477 13
spec 5527 5 5528
refl 159
law 10499
subst 10497 135 10387 10498 10500
subst 10479 10398 10476 10496 10501
subst 10478 159 10476 10502 10500
+ 2788 5
+ 5 127
+ 10505 17
= 10506 1
+ 1 135
+ 5 133
= 10509 8
refl 10508
law 10511
subst 10510 135 10387 10498 10512
+ 10505 1
= 10514 5548
spec 22 112 5070
spec 10515 5 10516
subst 10507 10508 10476 10513 10517
= 10474 42
refl 10462
law 10520
subst 10519 113 2788 10141 10521
subst 10475 10504 10476 10518 10522
subst 10475 10476 159 10503 10523
subst 10475 159 18 906 10524
mp 10463 10473 10525
mp 114 10461 10526
intro 10527
mp 132 906 10528
intro 10529
gen 10530
mp 162 906 10531
intro 10532
dne 10533
intro 10534
gen 10535
gen 10536
gen 10537
mp 167 10460 10538
intro 10539
* 364 112
+ 10541 1
= 10542 146
imp 10543 89
all 10544
imp 10545 89
* 512 127
+ 10547 1
= 10548 10541
imp 10549 89
all 10550
imp 10551 89
+ 5763 5634
+ 10541 10553
= 10554 146
spec 10550 10553 906
+ 5788 64
+ 10547 10557
= 10558 6281
= 1 4907
refl 475
law 10561
subst 10560 475 127 906 10562
subst 3821 127 475 10563 3823
* 4907 5
+ 5788 10565
+ 10547 10566
* 4907 1
= 10567 10568
= 1 2586
refl 113
law 10571
subst 10570 113 17 906 10572
subst 4938 17 113 10573 4945
= 10567 1
+ 5763 5903
+ 4951 10576
+ 64 10577
* 475 113
* 4907 2586
= 1 10580
= 10580 1
+ 5 364
* 10583 2788
+ 17 512
* 10585 10505
= 10586 1
+ 64 5763
+ 4951 5903
+ 10588 10589
+ 5787 5788
* 127 512
+ 4970 10592
+ 10591 10593
= 10594 1
+ 5763 10589
+ 64 10596
+ 5788 10593
+ 5787 10598
= 10599 5806
+ 5788 4997
+ 4970 7161
= 10601 10602
spec 8211 4951 8212
spec 10603 5903 10604
refl 10597
law 10606
subst 10600 10596 10577 10605 10607
+ 10591 1
+ 5787 7161
= 10609 10610
spec 5923 5763 5924
spec 10611 10589 10612
subst 10595 10597 10578 10608 10613
* 5 2788
* 364 2788
+ 10615 10616
* 17 10505
* 512 10505
+ 10618 10619
= 10620 1
+ 10588 10616
+ 10591 10619
= 10623 10609
= 10619 1
+ 5286 10541
+ 5607 10547
= 10627 1
+ 4951 10541
+ 4970 10547
= 10630 4997
spec 5614 112 5615
refl 10629
law 10633
subst 10631 10541 5903 10632 10634
+ 1 10547
= 10627 10636
refl 10626
law 10638
subst 10637 5286 4951 5616 10639
subst 10628 10629 10589 10635 10640
* 512 8
+ 5607 5613
= 10642 10643
* 519 8
* 519 5
+ 10646 8355
= 10645 10647
all 10648
spec 74 364 906
spec 10649 1 10650
spec 10644 112 10651
subst 10625 10626 10589 10641 10652
refl 10622
law 10654
subst 10624 10616 10589 10653 10655
+ 1 10619
= 10620 10657
= 10618 1
+ 59 5763
+ 69 5788
= 10661 8031
refl 10660
law 10663
subst 10662 59 64 7221 10664
spec 5138 1 5139
spec 72 112 10666
subst 10659 10660 10588 10665 10667
refl 10617
law 10669
subst 10658 10615 10588 10668 10670
subst 10621 10622 10590 10656 10671
* 10585 1
+ 70 5613
= 10673 10674
* 135 1
+ 238 59
= 10676 10677
all 10678
spec 80 5 906
spec 10679 364 10680
spec 10675 2788 10681
subst 10587 10617 10590 10672 10682
subst 10587 10590 10578 10614 10683
* 10583 113
* 10585 2586
= 10686 10673
refl 10685
law 10688
subst 10687 113 2788 10141 10689
* 1 2586
= 10580 10691
spec 5232 5 5233
refl 10579
law 10694
subst 10692 475 10583 10693 10695
subst 10582 10685 10584 10690 10696
subst 10582 10584 10578 10684 10697
subst 10581 10579 10578 10698 10695
+ 4951 5763
+ 64 10700
+ 5903 10701
+ 4970 5788
+ 5787 10703
+ 10592 10704
= 10705 1
+ 5903 10700
+ 64 10707
+ 10592 10703
+ 5787 10709
= 10710 5806
= 10709 1
+ 5903 5763
+ 4951 10713
+ 10592 5788
+ 4970 10715
= 10716 4997
+ 10592 1
+ 1 10592
= 10718 10719
spec 15 5903 906
spec 10720 5763 10721
refl 10714
law 10723
subst 10717 10713 10576 10722 10724
+ 10592 4997
+ 4970 10718
= 10726 10727
* 364 519
+ 10729 8
+ 10729 1
+ 5 10731
= 10730 10732
all 10733
spec 34 5903 906
spec 10734 4951 10735
spec 10728 5763 10736
subst 10712 10714 10577 10725 10737
refl 10708
law 10739
subst 10711 10707 10577 10738 10740
+ 10592 5806
+ 5787 10718
= 10742 10743
spec 10734 64 10735
spec 10744 10700 10745
subst 10706 10708 10578 10741 10746
* 475 1
+ 5763 10748
+ 5903 10749
+ 10592 10566
= 10751 10718
= 10566 1
+ 64 4951
+ 5763 10754
+ 5787 4970
+ 5788 10756
= 10757 1
+ 5763 4951
+ 64 10759
+ 5788 4970
+ 5787 10761
= 10762 5806
spec 8032 4951 8033
refl 10760
law 10765
subst 10763 10759 10700 10764 10766
+ 5788 5806
= 10768 10610
spec 8211 64 8212
spec 10769 4951 10770
subst 10758 10760 10701 10767 10771
= 10566 7161
= 10565 1
* 10583 1
* 10585 5
= 10776 1
+ 59 5286
+ 69 5607
= 10779 1
+ 64 5286
+ 5787 5607
= 10782 5806
refl 10781
law 10784
subst 10783 5286 4951 5616 10785
= 10779 5620
refl 10778
law 10788
subst 10787 59 64 7221 10789
subst 10780 10781 10754 10786 10790
spec 10675 1 10681
subst 10777 10778 10754 10791 10792
= 10565 64
refl 10748
law 10795
subst 10794 475 10583 10693 10796
subst 10774 10775 10754 10793 10797
refl 10749
law 10799
subst 10773 10748 10754 10798 10800
subst 10753 10755 10701 10772 10801
refl 10750
law 10803
subst 10752 10749 10701 10802 10804
+ 1 10566
= 10567 10806
+ 10541 10749
refl 10808
law 10809
subst 10807 10541 5903 10632 10810
subst 10575 10750 10702 10805 10811
subst 10575 10702 10578 10747 10812
subst 10575 10578 10579 10699 10813
subst 10569 113 17 10574 10814
subst 10559 475 127 10564 10815
mp 10555 10556 10816
intro 10817
mp 10552 906 10818
intro 10819
gen 10820
mp 116 906 10821
intro 10822
dne 10823
mp 10546 906 10824
intro 10825
gen 10826
mp 131 906 10827
intro 10828
dne 10829
intro 10830
intro 10831
gen 10832
gen 10833
gen 10834
gen 10835
mp 158 10540 10836
intro 10837
+ 364 112
+ 10839 1
= 10840 133
imp 10841 89
all 10842
imp 10843 89
+ 512 127
+ 10845 1
= 10846 10839
imp 10847 89
all 10848
imp 10849 89
+ 10839 8
= 10851 133
spec 10848 8 906
+ 10845 18
= 10854 2788
+ 4907 1
= 10854 10856
= 10854 1
+ 112 364
+ 5 10859
+ 1 10860
+ 475 113
+ 4907 2586
= 1 10863
= 10863 1
+ 10583 2788
+ 10585 10505
= 10867 1
+ 1 10859
+ 5 10869
spec 32 10859 5396
+ 364 2788
+ 5 10872
+ 512 10505
+ 17 10874
= 10875 25
= 10874 1
+ 1 10839
+ 5 10845
= 10879 8
spec 5232 112 5233
refl 10878
law 10882
subst 10880 10839 10859 10881 10883
+ 512 8
+ 5 2508
= 10885 10886
+ 519 8
+ 5 2523
= 10888 10889
all 10890
spec 34 364 906
spec 10891 1 10892
spec 10887 112 10893
subst 10877 10878 10869 10884 10894
refl 10873
law 10896
subst 10876 10872 10869 10895 10897
+ 10585 1
+ 17 2508
= 10899 10900
spec 5027 364 5028
spec 10901 2788 10902
subst 10868 10873 10870 10898 10903
subst 10868 10870 10861 10871 10904
+ 10583 113
+ 10585 2586
= 10907 10899
refl 10906
law 10909
subst 10908 113 2788 10141 10910
+ 1 2586
= 10863 10912
refl 10862
law 10914
subst 10913 475 10583 10693 10915
subst 10865 10906 10866 10911 10916
subst 10865 10866 10861 10905 10917
subst 10864 10862 10861 10918 10915
+ 10859 13
+ 127 512
+ 10921 5079
= 10922 1
+ 1 10583
+ 112 10924
+ 5 10585
+ 127 10926
= 10927 1
+ 112 10583
+ 1 10929
+ 127 10585
+ 5 10931
= 10932 8
+ 127 25
= 10934 10491
spec 5539 5 5540
spec 10935 364 10936
refl 10930
law 10938
subst 10933 10929 10860 10937 10939
spec 5549 10583 5550
subst 10928 10930 10861 10940 10941
+ 364 13
+ 112 10943
+ 512 5079
+ 127 10945
= 10946 128
= 10945 1
+ 1 475
+ 5 4907
= 10950 8
refl 10949
law 10952
subst 10951 475 10583 10693 10953
spec 10887 5 10893
subst 10948 10949 10924 10954 10955
refl 10944
law 10957
subst 10947 10943 10924 10956 10958
+ 10921 1
+ 127 2508
= 10960 10961
+ 475 1
= 10963 5536
all 10964
spec 23 112 906
spec 10965 364 10966
spec 10962 13 10967
subst 10923 10944 10925 10959 10968
subst 10923 10925 10861 10942 10969
+ 10859 8
+ 10921 18
= 10972 10960
refl 10971
law 10974
subst 10973 8 13 5338 10975
+ 1 18
= 10854 10977
refl 10851
law 10979
subst 10978 10839 10859 10881 10980
subst 10858 10971 10920 10976 10981
subst 10858 10920 10861 10970 10982
subst 10858 10861 10862 10919 10983
subst 10857 113 17 10574 10984
subst 10855 475 127 10564 10985
mp 10852 10853 10986
intro 10987
mp 10850 906 10988
intro 10989
gen 10990
mp 116 906 10991
intro 10992
dne 10993
mp 10844 906 10994
intro 10995
gen 10996
mp 131 906 10997
intro 10998
dne 10999
intro 11000
intro 11001
gen 11002
gen 11003
gen 11004
gen 11005
mp 145 10838 11006
intro 11007
= 5547 17
spec 9897 8 906
+ 364 18
= 11011 1
= 11011 13
= 1 2427
subst 11014 2586 112 906 2593
refl 112
law 11016
subst 6963 112 2586 11015 11017
+ 1 10505
+ 2427 5
= 1 11020
= 11020 1
+ 2785 5
= 11023 1
+ 5 3855
spec 32 127 5396
+ 17 475
= 11027 25
spec 5303 1 5304
refl 5548
law 11030
subst 11028 128 3855 11029 11031
+ 2785 1
+ 17 2496
= 11033 11034
spec 5027 127 5028
spec 11035 1 11036
subst 11024 5548 11025 11032 11037
subst 11024 11025 11019 11026 11038
= 11020 13
spec 5303 5 5304
refl 5855
law 11042
subst 11040 2586 10505 11041 11043
subst 11022 10514 11019 11039 11044
subst 11021 5855 11019 11045 11043
+ 127 13
+ 364 5079
= 11048 1
+ 5 2427
= 11050 8
refl 10912
law 11052
subst 11051 2586 10505 11041 11053
all 10887
spec 34 127 906
spec 11055 1 11056
spec 5538 5 11057
subst 11049 10912 11019 11054 11058
= 11011 2496
refl 5547
law 11061
subst 11060 8 13 5338 11062
subst 11012 11047 11019 11059 11063
subst 11012 11019 5855 11046 11064
subst 11013 2586 112 11018 11065
subst 11012 113 17 10574 11066
mp 11009 11010 11067
intro 11068
mp 9899 906 11069
intro 11070
gen 11071
mp 116 906 11072
intro 11073
dne 11074
mp 4574 906 11075
intro 11076
gen 11077
mp 116 906 11078
intro 11079
dne 11080
intro 11081
intro 11082
gen 11083
gen 11084
gen 11085
mp 126 11008 11086
intro 11087
= 7744 1
spec 106 0 906
= 7746 1
subst 11091 5 1 906 7750
mp 11089 11090 11092
intro 11093
intro 11094
gen 11095
gen 11096
mp 111 11088 11097
intro 11098
= 1105 193
spec 100 51 906
= 1 6
subst 11102 193 216 7788 10301
subst 7774 216 193 11103 7772
mp 11100 11101 11104
intro 11105
gen 11106
mp 103 11099 11107
intro 11108
spec 95 1 906
spec 3 1 906
mp 3 11110 11111
intro 11112
gen 11113
mp 98 11109 11114
intro 11115
= 1087 1
spec 90 0 906
mp 11117 11118 7778
intro 11119
gen 11120
mp 93 11116 11121
intro 11122
* 69 193
* 5 193
* 17 11125
= 11124 11126
imp 84 11127
all 11128
* 59 0
* 1 0
* 5 11131
= 11130 11132
ind 84
* 69 0
= 11135 1
* 5 0
* 17 0
= 11138 70
= 1 11137
mul0 1
law 11141
refl 11131
law 11143
subst 11140 11131 0 11142 11144
refl 11137
law 11146
subst 11139 0 11131 11145 11147
= 1 11138
mul0 5
law 11150
subst 11149 11137 0 11151 11147
subst 9302 11137 11132 11148 11152
mul0 59
law 11154
subst 11136 0 11132 11153 11155
mp 11133 11134 11156
* 348 6
= 11158 1
+ 82 69
* 348 5
+ 11161 348
= 11162 1
+ 83 69
+ 8462 348
= 11165 1
+ 59 5
* 17 11167
+ 69 17
* 112 11169
= 11170 238
* 17 6
= 1 11172
mulS 5 1
law 11174
refl 11125
law 11176
subst 11173 11125 11167 11175 11177
refl 11168
law 11179
subst 11171 11167 11125 11178 11180
= 1 11170
+ 69 1
* 112 11183
+ 8462 238
= 11184 11185
spec 5991 59 5992
spec 11186 5 11187
subst 11182 11168 11164 11188 11180
subst 11166 11168 11126 11181 11189
= 11162 7524
refl 11160
law 11192
subst 11191 82 83 906 11193
subst 11163 11164 11126 11190 11194
mulS 69 1
law 11196
subst 11159 11160 11126 11195 11197
intro 11198
gen 11199
mp 11129 11157 11200
gen 11201
gen 11202
mp 87 11123 11203
intro 11204
+ 112 17
* 11206 5
= 11207 1
* 1 18
* 5 11206
= 11210 1
+ 7129 64
+ 5763 5787
= 11213 1
+ 70 64
+ 148 5787
+ 148 1
= 11216 11217
spec 66 1 906
spec 65 5 11219
refl 11215
law 11221
subst 11218 64 59 11220 11222
+ 1 5787
= 11213 11224
spec 65 17 11219
refl 11212
law 11227
subst 11225 7129 70 11226 11228
subst 11214 11215 77 11223 11229
* 5 113
+ 5763 59
= 11231 11232
spec 73 17 5175
spec 11233 5 11234
subst 11211 11212 77 11230 11235
* 11206 1
* 1 11206
= 11237 11238
spec 66 18 906
spec 11239 1 11240
subst 11208 11209 77 11236 11241
gen 11242
gen 11243
gen 11244
mp 81 11205 11245
intro 11246
* 17 10325
* 17 193
+ 69 11249
= 11248 11250
imp 72 11251
all 11252
* 5 1087
+ 59 11137
= 11254 11255
ind 72
* 17 7744
= 11258 1
= 69 1
+ 59 0
+ 69 0
= 11262 11183
refl 11261
law 11264
subst 11263 0 11137 11152 11265
= 1 11262
add0 59
law 11268
subst 11267 11261 59 11269 11265
subst 11260 11261 11255 11266 11270
= 11258 70
refl 11254
law 11273
subst 11272 1087 1 7778 11274
subst 11259 59 11255 11271 11275
mp 11256 11257 11276
* 112 10339
= 11278 1
* 17 9
s 18
* 112 11281
= 11282 1
+ 68 17
* 112 18
+ 11285 112
= 11286 1
+ 71 17
+ 348 148
+ 11289 112
= 11290 1
+ 70 17
+ 69 11292
+ 148 112
+ 348 11294
+ 348 1
= 11295 11296
* 112 6
= 1 11298
mulS 17 1
law 11300
refl 11249
law 11302
subst 11299 11249 11292 11301 11303
refl 11293
law 11305
subst 11297 11292 11249 11304 11306
+ 11289 1
+ 348 11217
= 11308 11309
+ 5758 5
+ 11311 1
+ 5758 8
= 11312 11313
all 11314
spec 23 69 906
spec 11315 70 11316
spec 11310 17 11317
subst 11291 11293 11250 11307 11318
= 11286 2788
refl 11284
law 11321
subst 11320 68 71 906 11322
subst 11287 11288 11250 11319 11323
mulS 17 8
law 11325
subst 11283 11284 11250 11324 11326
= 11278 238
addS 5 1
law 11329
refl 11248
law 11331
subst 11328 10325 9 11330 11332
subst 11279 11280 11250 11327 11333
intro 11334
gen 11335
mp 11253 11277 11336
gen 11337
gen 11338
mp 75 11247 11339
intro 11340
= 11125 9328
imp 65 11342
all 11343
= 11131 48
ind 65
= 11137 1
* 0 5
= 1 11348
spec 49 1 906
refl 48
law 11351
subst 11349 48 0 11350 11352
subst 11347 0 48 11353 11142
mp 11345 11346 11354
= 11172 1
= 11169 1
+ 64 5
= 1 1853
spec 62 1 906
spec 61 5 11360
refl 9328
law 11362
subst 11359 9328 11358 11361 11363
= 11169 42
refl 11167
law 11366
subst 11365 59 64 906 11367
subst 11357 11358 9328 11364 11368
subst 11356 11167 9328 11369 11175
intro 11370
gen 11371
mp 11344 11355 11372
gen 11373
mp 67 11341 11374
intro 11375
* 6 193
+ 11125 193
= 11377 11378
imp 61 11379
all 11380
+ 11131 0
= 9452 11382
ind 61
= 9456 1
+ 11137 0
= 1 11386
add0 11131
law 11388
refl 11382
law 11390
subst 11387 11382 11131 11389 11391
subst 9302 11131 11382 11392 11145
subst 11385 0 11382 11393 9460
mp 11383 11384 11394
* 168 6
= 11396 1
+ 775 168
= 11398 1
+ 60 6
+ 69 5
+ 11401 168
= 11402 1
+ 60 5
s 11404
+ 11401 17
s 11406
= 11407 1
+ 11167 1
s 11409
+ 11169 5
s 11411
= 11412 1
+ 11167 193
+ 11169 6
= 11415 10327
refl 11414
law 11417
subst 11416 11167 11125 11178 11418
= 1 11415
addS 11167 1
law 11421
subst 11420 11414 11410 11422 11418
subst 11413 11414 11378 11419 11423
= 11407 193
+ 11401 1
+ 11183 5
= 11426 11427
+ 445 1
+ 11296 5
= 11429 11430
all 11431
spec 29 59 906
spec 11432 1 11433
spec 11428 5 11434
refl 11405
law 11436
subst 11425 11404 11409 11435 11437
subst 11408 11410 11378 11424 11438
addS 60 5
law 11440
subst 11403 11405 11378 11439 11441
= 11398 10331
subst 11443 58 60 906 9580
subst 11399 11400 11378 11442 11444
mulS 6 1
law 11446
subst 11397 9578 11378 11445 11447
intro 11448
gen 11449
mp 11381 11395 11450
gen 11451
mp 63 11376 11452
intro 11453
* 51 193
= 11455 193
imp 56 11456
all 11457
* 51 0
= 11459 0
ind 56
mul0 51
law 11462
mp 11460 11461 11463
* 51 6
= 11465 1
+ 55 51
+ 760 51
= 11468 1
+ 55 0
s 11470
+ 760 0
s 11472
= 11473 1
s 55
= 761 193
refl 11475
law 11477
subst 11476 55 1 906 11478
= 11473 193
add0 55
law 11481
refl 11471
law 11483
subst 11480 11470 55 11482 11484
subst 11474 11475 193 11479 11485
addS 55 0
law 11487
subst 11469 11471 193 11486 11488
mulS 51 1
law 11490
subst 11466 11467 193 11489 11491
intro 11492
gen 11493
mp 11458 11464 11494
mp 57 11454 11495
intro 11496
= 5121 1
+ 11131 1
+ 11137 5
= 11500 1
= 11500 13
refl 11499
law 11503
subst 11502 11131 0 11142 11504
subst 11501 2 1 11111 11505
mulS 1 0
law 11507
subst 11498 11499 1 11506 11508
gen 11509
mp 54 11497 11510
intro 11511
* 0 193
= 11513 0
imp 49 11514
all 11515
* 0 0
= 11517 0
ind 49
mul0 0
law 11520
mp 11518 11519 11521
* 0 6
= 11523 1
+ 48 0
+ 11348 0
= 11526 1
add0 48
law 11528
subst 11527 48 0 906 11529
mulS 0 1
law 11531
subst 11524 11525 0 11530 11532
intro 11533
gen 11534
mp 11516 11522 11535
mp 50 11512 11536
intro 11537
= 113 25
imp 11539 3852
= 128 8
= 127 5
imp 11541 11542
all 11543
spec 40 17 906
spec 11544 5 11545
spec 11540 1 11546
= 135 1
= 10387 1
spec 14 5 7771
subst 11549 13 8 11550 906
subst 11548 42 8 11551 10423
mp 36 11547 11552
intro 11553
gen 11554
gen 11555
gen 11556
mp 47 11538 11557
intro 11558
+ 17 193
= 11560 10325
imp 11561 37
imp 38 11562
all 11563
= 7744 1087
imp 11565 104
ind 38
subst 11091 1087 1 7778 906
subst 1834 7744 1 11568 10344
intro 11569
mp 11566 11567 11570
= 10382 9
inj 25 8
law 11573
+ 112 6
= 11575 1
subst 11576 10325 9 11330 906
= 1 11575
addS 17 1
law 11579
refl 11560
law 11581
subst 11578 11560 10382 11580 11582
subst 10385 11560 9 11577 11583
mp 11572 11574 11584
mp 36 906 11585
intro 11586
intro 11587
gen 11588
mp 11564 11571 11589
gen 11590
gen 11591
mp 41 11559 11592
intro 11593
+ 112 18
= 11595 1
+ 11206 5
= 11597 1
+ 5079 1
+ 17 112
+ 11600 1
= 11601 5833
spec 5027 17 5028
spec 11602 1 11603
= 11597 13
spec 2789 5 2790
refl 19
law 11607
subst 11605 18 5079 11606 11608
subst 11598 11599 31 11604 11609
= 1 11597
+ 11206 1
= 11612 5832
spec 5857 5 5858
spec 11613 1 11614
subst 11611 19 20 11615 11608
subst 11596 19 31 11610 11616
gen 11617
gen 11618
gen 11619
mp 35 11594 11620
intro 11621
+ 17 13
+ 135 17
= 1 11624
spec 5857 1 5858
spec 5026 5 11626
refl 26
law 11628
subst 11625 26 11623 11627 11629
= 11595 113
refl 20
law 11632
subst 11631 8 13 5338 11633
subst 11596 11623 26 11630 11634
subst 11598 20 26 11635 11615
gen 11636
gen 11637
gen 11638
mp 30 11622 11639
intro 11640
+ 18 193
+ 17 10325
= 11642 11643
imp 21 11644
all 11645
+ 8 0
+ 5 1087
= 11647 11648
ind 21
+ 18 0
= 11651 1
= 18 25
= 1 7744
refl 1087
law 11655
subst 11654 1087 1 7778 11656
refl 8
law 11658
subst 11653 1 1087 11657 11659
add0 8
law 11661
subst 11652 8 11648 11660 11662
mp 11649 11650 11663
+ 11206 6
= 11665 1
s 19
s 11597
= 11668 1
s 20
s 11595
= 11671 1
+ 17 9
+ 112 11281
= 11674 113
= 1 10339
subst 11676 10325 9 11330 10355
refl 11673
law 11678
subst 11675 9 10325 11677 11679
= 1 11674
addS 17 8
law 11682
subst 11681 11673 11670 11683 11679
subst 11672 11673 11643 11680 11684
= 11668 193
refl 11667
law 11687
subst 11686 19 20 906 11688
subst 11669 11670 11643 11685 11689
addS 18 1
law 11691
subst 11666 11667 11643 11690 11692
intro 11693
gen 11694
mp 11646 11664 11695
gen 11696
gen 11697
mp 24 11641 11698
intro 11699
= 10325 7714
imp 14 11701
all 11702
= 1087 2
ind 14
+ 0 5
= 1 11706
refl 2
law 11708
subst 11707 2 1 11111 11709
subst 11089 1 2 11710 7778
mp 11704 11705 11711
= 11281 1
s 13
= 1 7717
spec 11 1 906
spec 10 5 11716
subst 11715 7714 11714 11717 7790
= 11281 193
refl 9
law 11720
subst 11719 8 13 906 11721
subst 11713 11714 7714 11718 11722
subst 10340 9 7714 11723 11330
intro 11724
gen 11725
mp 11703 11712 11726
gen 11727
mp 16 11700 11728
intro 11729
+ 6 193
s 10325
= 11731 11732
imp 10 11733
all 11734
+ 193 0
= 11736 7775
ind 10
+ 6 0
= 11739 1
subst 10276 1 1087 11657 10301
add0 193
law 11742
subst 11740 193 7775 11741 11743
mp 11737 11738 11744
+ 168 6
= 11746 1
s 7
s 7720
= 11749 1
s 9
s 11281
= 11752 193
refl 11751
law 11754
subst 11753 9 10325 11677 11755
= 11749 193
refl 11748
law 11758
subst 11757 7 9 906 11759
subst 11750 11751 11732 11756 11760
addS 6 1
law 11762
subst 11747 11748 11732 11761 11763
intro 11764
gen 11765
mp 11735 11745 11766
gen 11767
mp 12 11730 11768
intro 11769
+ 0 193
= 11771 193
imp 3 11772
all 11773
+ 0 0
= 11775 0
ind 3
add0 0
law 11778
mp 11776 11777 11779
+ 0 6
= 11781 1
s 2
s 11706
= 11784 193
refl 11783
law 11786
subst 11785 2 1 906 11787
addS 0 1
law 11789
subst 11782 11783 193 11788 11790
intro 11791
gen 11792
mp 11774 11780 11793
mp 4 11770 11794"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    ((∀ n0 : Nat, (((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ 0)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ ((Nat.succ n2) * n3)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + ((Nat.succ n2) * n3))) → False)) → False) → False)) → False))))) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∃ n0 : Nat, (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) ∧ ((∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ 0))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∃ n4 : Nat, (((Nat.succ ((Nat.succ n2) * n3)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + ((Nat.succ n2) * n3))))))))) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0))))))))) :=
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
