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
v n7
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 23 5
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 39
+ 72 3
v n5
s 74
* 75 5
s 76
= 73 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 39
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 71 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
s 25
= 24 103
imp 104 9
all 105
imp 106 9
imp 107 68
all 108
all 109
s 32
+ 111 3
s 75
* 113 5
s 114
= 112 115
imp 116 9
all 117
imp 118 9
* 3 115
+ 120 32
= 13 121
imp 122 9
all 123
imp 124 9
imp 125 9
imp 119 126
imp 127 9
imp 128 9
imp 110 129
imp 130 9
imp 131 9
imp 22 132
imp 133 9
imp 134 9
all 135
imp 136 9
imp 137 9
all 138
imp 139 9
= 3 49
imp 140 141
imp 102 142
all 143
all 144
all 145"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 169 0
imp 358 89
all 359
imp 360 89
* 168 5
s 362
+ 363 1
s 168
* 365 112
s 366
= 364 367
imp 368 89
all 369
imp 370 89
* 1 367
+ 372 362
= 127 373
imp 374 89
all 375
imp 376 89
imp 377 89
imp 371 378
imp 379 89
imp 292 380
imp 361 381
all 382
all 383
+ 246 1
= 385 344
imp 386 89
all 387
imp 388 89
+ 349 112
= 17 390
imp 391 89
all 392
imp 393 89
imp 394 89
imp 389 395
imp 396 89
imp 397 89
imp 384 398
imp 399 89
imp 400 89
imp 357 401
imp 402 89
imp 403 89
all 404
imp 405 89
imp 406 89
all 407
imp 408 89
= 1 51
imp 409 410
all 411
+ 51 1
= 413 6
imp 414 89
all 415
imp 416 89
all 417
= 264 17
imp 419 89
all 420
imp 421 89
imp 422 89
imp 263 423
imp 424 89
imp 425 89
all 426
imp 427 89
all 428
all 429
imp 301 292
all 431
all 432
all 433
all 434
imp 292 89
all 436
imp 437 89
all 438
all 439
all 440
v n6
s 442
= 169 443
imp 444 89
all 445
imp 446 89
imp 447 381
all 448
all 449
s 223
* 451 5
s 452
= 385 453
imp 454 89
all 455
imp 456 89
* 1 453
+ 458 112
= 17 459
imp 460 89
all 461
imp 462 89
imp 463 89
imp 457 464
imp 465 89
imp 466 89
imp 450 467
imp 468 89
imp 469 89
imp 357 470
imp 471 89
imp 472 89
all 473
imp 474 89
imp 475 89
all 476
imp 477 89
v n7
= 169 479
imp 480 89
all 481
imp 482 89
imp 483 381
all 484
all 485
* 226 5
s 487
= 385 488
imp 489 89
all 490
imp 491 89
* 1 488
+ 493 112
= 17 494
imp 495 89
all 496
imp 497 89
imp 498 89
imp 492 499
imp 500 89
imp 501 89
imp 486 502
imp 503 89
imp 504 89
imp 357 505
imp 506 89
imp 507 89
all 508
imp 509 89
imp 510 89
all 511
imp 512 89
* 168 1
= 5 514
imp 515 89
imp 513 516
imp 517 89
imp 518 89
all 519
imp 520 89
imp 478 521
all 522
all 523
= 224 488
imp 525 89
all 526
imp 527 89
+ 493 127
= 17 529
imp 530 89
all 531
imp 532 89
imp 533 89
imp 528 534
imp 535 89
imp 536 89
imp 486 537
imp 538 89
imp 539 89
imp 357 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 545 89
all 546
imp 547 89
imp 513 104
imp 548 549
all 550
all 551
all 552
= 413 17
imp 554 89
all 555
imp 556 89
= 413 5
imp 558 89
all 559
imp 560 89
= 413 69
imp 562 89
all 563
imp 564 89
imp 561 565
imp 557 566
all 567
all 568
* 112 1
= 570 17
imp 571 89
all 572
imp 573 89
= 570 69
imp 575 89
all 576
imp 577 89
imp 574 578
all 579
all 580
all 581
imp 173 108
all 583
all 584
= 25 69
imp 586 89
all 587
imp 588 89
imp 561 589
all 590
all 591
= 8 112
imp 593 89
all 594
imp 595 89
= 59 17
imp 597 89
all 598
imp 599 89
imp 596 600
imp 561 601
all 602
imp 121 89
imp 603 604
imp 605 89
imp 606 89
imp 561 607
imp 608 89
imp 609 89
all 610
imp 611 89
all 612
all 613
imp 561 197
all 615
* 5 5
* 5 617
s 618
= 58 619
imp 620 89
all 621
imp 622 89
imp 561 623
all 624
* 112 17
* 626 59
* 148 70
= 627 628
all 629
all 630
all 631
all 632
= 413 127
imp 634 89
all 635
imp 636 89
= 8 127
imp 638 89
all 639
imp 640 89
= 59 225
imp 642 89
all 643
imp 644 89
imp 641 645
imp 561 646
all 647
= 25 112
imp 649 89
all 650
imp 651 89
* 168 225
s 653
* 654 5
* 246 225
s 656
* 657 1
s 658
= 655 659
imp 660 89
all 661
imp 662 89
imp 663 89
all 664
imp 665 89
imp 219 666
imp 652 667
imp 648 668
imp 637 669
all 670
all 671
all 672
all 673
s 70
* 5 675
+ 676 1
* 17 677
s 678
s 69
* 680 675
= 679 681
all 682
all 683
all 684
= 59 112
imp 686 89
all 687
imp 688 89
imp 204 689
imp 561 690
all 691
= 7 112
imp 693 89
all 694
imp 695 89
* 6 127
s 697
* 698 1
* 308 17
s 700
= 699 701
imp 702 89
all 703
imp 704 89
imp 696 705
all 706
imp 707 89
all 708
imp 709 89
imp 692 710
imp 557 711
all 712
all 713
s 251
+ 626 5
* 715 716
+ 17 717
* 1 716
+ 719 17
* 720 246
+ 721 5
= 718 722
all 723
all 724
all 725
all 726
* 308 1
= 728 5
imp 729 89
all 730
imp 731 89
+ 225 5
= 733 314
imp 734 89
all 735
imp 736 89
imp 737 89
imp 312 738
imp 739 89
imp 732 740
imp 321 741
all 742
all 743
all 744
all 745
all 746
= 413 112
imp 748 89
all 749
imp 750 89
= 59 127
imp 752 89
all 753
imp 754 89
imp 596 755
imp 561 756
all 757
= 5 314
imp 759 89
all 760
imp 761 89
imp 762 89
imp 312 763
imp 764 89
= 169 225
imp 766 89
all 767
imp 768 89
* 168 442
s 770
= 7 771
imp 772 89
all 773
imp 774 89
* 1 771
+ 776 5
= 479 777
imp 778 89
all 779
imp 780 89
imp 781 89
imp 775 782
imp 783 89
= 112 777
imp 785 89
all 786
imp 787 89
imp 788 89
imp 775 789
imp 790 89
imp 784 791
imp 769 792
all 793
all 794
imp 795 89
imp 765 796
imp 797 89
imp 798 89
all 799
imp 800 89
imp 596 801
imp 758 802
imp 751 803
all 804
all 805
all 806
all 807
imp 292 641
all 809
all 810
all 811
all 812
= 128 5
imp 814 89
all 815
imp 816 89
* 168 127
s 818
= 7 819
imp 820 89
all 821
imp 822 89
* 1 819
+ 824 5
= 112 825
imp 826 89
all 827
imp 828 89
imp 829 89
imp 823 830
imp 831 89
imp 784 832
imp 769 833
all 834
all 835
imp 836 89
all 837
imp 838 89
imp 817 839
imp 603 840
imp 561 841
all 842
all 843
all 844
all 845
s 231
= 385 847
imp 848 89
all 849
imp 850 89
* 1 847
+ 852 112
= 17 853
imp 854 89
all 855
imp 856 89
imp 857 89
imp 851 858
imp 859 89
= 169 442
imp 861 89
all 862
imp 863 89
* 168 479
s 865
= 7 866
imp 867 89
all 868
imp 869 89
v n8
* 1 866
+ 872 5
= 871 873
imp 874 89
all 875
imp 876 89
imp 877 89
imp 870 878
imp 879 89
imp 880 292
imp 864 881
all 882
all 883
imp 884 89
imp 860 885
imp 886 89
imp 887 89
all 888
imp 889 89
imp 890 89
all 891
imp 892 89
all 893
all 894
all 895
all 896
* 168 871
s 898
= 7 899
imp 900 89
all 901
imp 902 89
v n9
* 1 899
+ 905 5
= 904 906
imp 907 89
all 908
imp 909 89
imp 910 89
imp 903 911
imp 912 89
imp 913 784
imp 769 914
all 915
all 916
= 169 112
imp 918 89
all 919
imp 920 89
= 225 825
imp 922 89
all 923
imp 924 89
imp 925 89
imp 823 926
imp 927 89
imp 928 784
imp 921 929
imp 917 930
all 931
all 932
all 933
all 934
all 935
all 936
all 937
imp 864 381
all 939
all 940
imp 860 89
imp 941 942
imp 943 89
imp 944 89
imp 357 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 950 89
all 951
imp 952 89
* 223 112
s 954
+ 955 1
= 956 453
imp 957 89
all 958
imp 959 89
+ 458 954
= 17 961
imp 962 89
all 963
imp 964 89
imp 965 89
imp 960 966
imp 967 89
imp 968 89
imp 450 969
imp 970 89
imp 971 89
imp 357 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 953 980
all 981
all 982
s 479
= 169 984
imp 985 89
all 986
imp 987 89
imp 988 381
all 989
all 990
* 226 127
s 992
+ 993 1
s 226
* 995 5
s 996
= 994 997
imp 998 89
all 999
imp 1000 89
* 1 997
+ 1002 992
= 17 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1001 1008
imp 1009 89
imp 1010 89
imp 991 1011
imp 1012 89
imp 1013 89
imp 357 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
= 385 997
imp 1023 89
all 1024
imp 1025 89
+ 1002 112
= 17 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1026 1032
imp 1033 89
imp 1034 89
imp 991 1035
imp 1036 89
imp 1037 89
imp 357 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
s 871
= 169 1047
imp 1048 89
all 1049
imp 1050 89
imp 1051 381
all 1052
all 1053
s 443
* 1055 5
s 1056
= 224 1057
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
imp 1054 1071
imp 1072 89
imp 1073 89
imp 357 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
= 385 1057
imp 1083 89
all 1084
imp 1085 89
+ 1062 112
= 17 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 1086 1092
imp 1093 89
imp 1094 89
imp 1054 1095
imp 1096 89
imp 1097 89
imp 357 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 104
imp 1082 1107
s 904
= 169 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 381
all 1114
all 1115
s 984
* 1117 5
s 1118
= 224 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 127
= 17 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
imp 1132 89
imp 1116 1133
imp 1134 89
imp 1135 89
imp 357 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
= 385 1119
imp 1145 89
all 1146
imp 1147 89
+ 1124 112
= 17 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1148 1154
imp 1155 89
imp 1156 89
imp 1116 1157
imp 1158 89
imp 1159 89
imp 357 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 104
imp 1144 1169
all 1170
hyp
spec 552 168 1172
spec 1171 1 1173
spec 1108 362 1174
mp 1046 1175 1172
= 169 871
imp 1177 89
all 1178
imp 1179 89
imp 1180 381
all 1181
all 1182
* 443 5
s 1184
= 385 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 112
= 17 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1198 89
imp 1183 1199
imp 1200 89
imp 1201 89
imp 357 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
* 443 112
s 1211
+ 1212 1
= 1213 1057
imp 1214 89
all 1215
imp 1216 89
+ 1062 1211
= 17 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1217 1223
imp 1224 89
imp 1225 89
imp 1054 1226
imp 1227 89
imp 1228 89
imp 357 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1210 1237
spec 982 17 1172
spec 1238 5 1239
mp 548 1240 1172
mp 1022 1176 1241
intro 1242
intro 1243
gen 1244
gen 1245
gen 1246
intro 1247
* 443 225
s 1249
+ 1250 1
= 1251 1057
imp 1252 89
all 1253
imp 1254 89
+ 1062 1249
= 17 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1255 1261
imp 1262 89
imp 1263 89
imp 1054 1264
imp 1265 89
imp 1266 89
imp 357 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
= 7 654
imp 1276 89
all 1277
imp 1278 89
* 1 654
+ 1280 5
= 442 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1279 1286
imp 1287 89
imp 1288 292
imp 1051 1289
all 1290
all 1291
imp 1292 89
imp 1263 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
all 1299
imp 784 292
imp 1113 1301
all 1302
all 1303
imp 1304 89
imp 1156 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
* 246 17
= 904 873
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 870 1319
imp 1320 89
imp 1321 292
imp 864 1322
all 1323
all 1324
imp 1325 89
imp 860 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
all 1334
all 1335
spec 896 5 1172
spec 1336 1 1337
spec 894 246 1338
spec 1313 1314 1339
* 984 442
s 1341
+ 1342 1
= 1343 1119
imp 1344 89
all 1345
imp 1346 89
+ 1124 1341
= 17 1348
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
imp 1347 1353
imp 1354 89
imp 1355 89
imp 1116 1356
imp 1357 89
imp 1358 89
imp 357 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
v n10
s 1368
= 169 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 381
all 1374
all 1375
* 1047 479
s 1377
+ 1378 1
s 1047
* 1380 5
s 1381
= 1379 1382
imp 1383 89
all 1384
imp 1385 89
* 1 1382
+ 1387 1377
= 17 1388
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
imp 1386 1393
imp 1394 89
imp 1395 89
imp 1376 1396
imp 1397 89
imp 1398 89
imp 357 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
= 112 350
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 348 1412
imp 1413 89
= 225 285
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
imp 283 1419
imp 1420 89
= 225 373
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 371 1426
imp 1427 89
imp 1421 1428
imp 1113 1429
all 1430
all 1431
= 112 1348
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1347 1437
imp 1438 89
imp 1439 89
imp 1432 1440
imp 1441 89
imp 1442 89
imp 1414 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
spec 1405 5 1172
spec 1446 1 1172
* 51 112
s 1451
= 342 1452
imp 1453 89
all 1454
imp 1455 89
* 1 1452
+ 1457 51
= 127 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1456 1463
imp 1464 89
= 413 443
imp 1466 89
all 1467
imp 1468 89
= 413 984
imp 1470 89
all 1471
imp 1472 89
* 51 127
s 1474
= 7 1475
imp 1476 89
all 1477
imp 1478 89
* 1 1475
+ 1480 5
= 225 1481
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
imp 1479 1486
imp 1487 89
* 51 17
s 1489
= 7 1490
imp 1491 89
all 1492
imp 1493 89
* 1 1490
+ 1495 5
= 112 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1494 1501
imp 1502 89
imp 1488 1503
imp 1473 1504
spec 1291 0 1172
spec 1505 51 1506
spec 417 225 1172
mp 1469 1507 1508
mp 1465 1509 1172
mp 357 1172 1510
= 5 479
imp 1512 89
* 365 225
s 1514
= 364 1515
imp 1516 89
all 1517
imp 1518 89
* 1 1515
+ 1520 362
= 442 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1519 1526
imp 1527 89
+ 365 1
= 1529 1047
imp 1530 89
all 1531
imp 1532 89
s 246
+ 1534 1
= 1535 1109
imp 1536 89
all 1537
imp 1538 89
* 1534 442
s 1540
= 7 1541
imp 1542 89
all 1543
imp 1544 89
* 1 1541
+ 1546 5
= 479 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 1545 1552
imp 1553 89
* 1534 127
s 1555
= 7 1556
imp 1557 89
all 1558
imp 1559 89
* 1 1556
+ 1561 5
= 225 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1560 1567
imp 1568 89
imp 1554 1569
imp 1539 1570
imp 880 1288
imp 1373 1572
all 1573
spec 1574 6 1172
spec 1571 58 1575
= 385 5
imp 1577 89
all 1578
imp 1579 89
= 1535 6
imp 1581 89
all 1582
imp 1583 89
imp 1580 1584
spec 175 6 1172
spec 1585 479 1586
mp 1180 1587 1172
mp 1533 1576 1588
= 385 904
imp 1590 89
all 1591
imp 1592 89
* 246 442
s 1594
= 7 1595
imp 1596 89
all 1597
imp 1598 89
* 1 1595
+ 1600 5
= 479 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1599 1606
imp 1607 89
* 246 5
s 1609
+ 1610 1
= 1611 1541
imp 1612 89
all 1613
imp 1614 89
+ 1546 1609
= 479 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1615 1621
imp 1622 89
imp 1608 1623
imp 1593 1624
= 169 1368
imp 1626 89
all 1627
imp 1628 89
* 365 479
s 1630
= 364 1631
imp 1632 89
all 1633
imp 1634 89
* 1 1631
+ 1636 362
= 871 1637
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 1635 1642
imp 1643 89
imp 880 1644
imp 1629 1645
all 1646
spec 1647 5 1172
spec 1625 1 1648
mp 1180 1649 1172
all 1574
v n11
s 1652
= 169 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 914
all 1658
all 1659
= 385 1109
imp 1661 89
all 1662
imp 1663 89
imp 333 1608
imp 1664 1665
imp 1660 1666
v n12
s 1668
= 169 1669
imp 1670 89
all 1671
imp 1672 89
* 168 904
s 1674
= 7 1675
imp 1676 89
all 1677
imp 1678 89
* 1 1675
+ 1680 5
= 1368 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1679 1686
imp 1687 89
imp 1688 880
imp 1673 1689
all 1690
all 1691
imp 1288 880
imp 1373 1693
imp 1692 1694
all 1695
* 168 1368
s 1697
= 7 1698
imp 1699 89
all 1700
imp 1701 89
* 1 1698
+ 1703 5
= 1652 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 1702 1709
imp 1710 89
imp 1711 913
imp 769 1712
all 1713
all 1714
imp 784 913
imp 921 1716
imp 1715 1717
all 1718
all 1719
* 168 1652
s 1721
= 7 1722
imp 1723 89
all 1724
imp 1725 89
* 1 1722
+ 1727 5
= 1668 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1726 1733
imp 1734 89
= 1368 777
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 775 1740
imp 1741 89
imp 1735 1742
imp 769 1743
all 1744
all 1745
= 871 825
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 823 1751
imp 1752 89
imp 1753 1688
imp 921 1754
imp 1746 1755
all 1756
all 1757
all 1758
* 168 1668
s 1760
= 7 1761
imp 1762 89
all 1763
imp 1764 89
v n13
* 1 1761
+ 1767 5
= 1766 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1765 1773
imp 1774 89
imp 1775 784
imp 769 1776
all 1777
all 1778
imp 928 1711
imp 921 1780
imp 1779 1781
all 1782
all 1783
all 1784
all 1785
v n14
= 1787 906
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 903 1792
imp 1793 89
imp 1794 784
imp 769 1795
all 1796
all 1797
= 1668 777
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 775 1803
imp 1804 89
imp 928 1805
imp 921 1806
imp 1798 1807
all 1808
all 1809
all 1810
all 1811
all 1812
spec 937 225 1172
spec 1813 127 1814
spec 1786 112 1815
spec 1759 17 1816
spec 1720 984 1817
spec 1696 5 1818
spec 1667 1 1819
mp 1651 1820 1172
mp 1051 1821 1172
mp 292 1822 1172
mp 1288 1650 1823
mp 1528 1589 1824
intro 1825
= 25 871
imp 1827 89
all 1828
imp 1829 89
= 17 1
imp 1831 89
imp 1832 1580
imp 121 1833
spec 210 5 1172
spec 1834 479 1835
= 385 6
imp 1837 89
all 1838
imp 1839 89
imp 1840 121
spec 584 5 1172
spec 1841 479 1842
mp 1051 1843 1172
mp 1830 1836 1844
mp 1513 1845 1172
mp 1180 1826 1846
mp 380 1172 1847
intro 1848
* 6 17
s 1850
+ 1851 1
s 6
* 1853 127
s 1854
= 1852 1855
imp 1856 89
all 1857
imp 1858 89
* 1 1855
+ 1860 1850
= 225 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
imp 1859 1866
imp 1867 89
= 1 17
refl 5
law 1870
subst 1869 5 479 1172 1871
* 1109 5
s 1873
+ 1874 1
s 1109
* 1876 127
s 1877
= 1875 1878
imp 1879 89
all 1880
imp 1881 89
* 1 1878
+ 1883 1873
= 225 1884
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
imp 1882 1889
imp 1890 89
* 1047 112
s 1892
= 7 1893
imp 1894 89
all 1895
imp 1896 89
* 1 1893
+ 1898 5
= 127 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1897 1904
imp 1905 89
+ 984 1
= 1907 1893
imp 1908 89
all 1909
imp 1910 89
+ 1898 479
= 127 1912
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
imp 1911 1917
imp 1918 89
+ 1047 1
* 1109 127
s 1921
= 1920 1922
imp 1923 89
all 1924
imp 1925 89
* 1 1922
+ 1927 871
= 225 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1926 1933
imp 1934 89
= 7 1922
imp 1936 89
all 1937
imp 1938 89
+ 1927 5
= 225 1940
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
imp 1939 1945
imp 1946 89
= 479 1
imp 1947 1948
imp 1935 1949
* 1369 225
s 1951
= 169 1952
imp 1953 89
all 1954
imp 1955 89
* 1 1952
+ 1957 17
= 442 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1956 1963
imp 1964 89
= 7 1952
imp 1966 89
all 1967
imp 1968 89
+ 1957 5
= 442 1970
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 1969 1975
imp 1976 89
imp 1977 104
imp 1965 1978
all 1979
= 169 1595
imp 1981 89
all 1982
imp 1983 89
+ 1600 17
= 479 1985
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
imp 1984 1990
imp 1991 89
imp 1608 104
imp 1992 1993
all 1994
all 1995
= 871 314
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 312 2001
imp 2002 89
= 871 326
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 325 2008
imp 2009 89
imp 2010 104
imp 2003 2011
all 2012
all 2013
all 2014
spec 339 112 1172
spec 2015 17 2016
spec 1996 479 2017
spec 1980 442 2018
spec 1950 1 2019
* 1047 225
s 2021
= 1907 2022
imp 2023 89
all 2024
imp 2025 89
* 1 2022
+ 2027 479
= 442 2028
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
imp 2026 2033
imp 2034 89
= 1920 1047
imp 2036 89
all 2037
imp 2038 89
+ 1109 1
= 2040 1109
imp 2041 89
all 2042
imp 2043 89
* 1109 442
s 2045
= 7 2046
imp 2047 89
all 2048
imp 2049 89
* 1 2046
+ 2051 5
= 479 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 2050 2057
imp 2058 89
imp 2059 1947
imp 2044 2060
spec 1574 479 1172
spec 2061 442 2062
spec 92 984 1172
mp 2039 2063 2064
mp 2035 2065 1172
mp 1919 2020 2066
= 169 698
imp 2068 89
all 2069
imp 2070 89
* 1 698
+ 2072 17
= 225 2073
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
imp 2071 2078
imp 2079 89
subst 2080 5 479 1172 1172
mp 1906 2067 2081
subst 1891 442 1 2082 1172
subst 1868 479 5 1872 2083
mp 380 1172 2084
intro 2085
mp 1513 1849 2086
intro 2087
dne 2088
intro 2089
intro 2090
gen 2091
gen 2092
mp 1054 1172 2093
mp 1263 2094 1172
intro 2095
mp 1266 1511 2096
intro 2097
mp 1269 1450 2098
intro 2099
mp 1448 1449 2100
intro 2101
intro 2102
mp 1292 1172 1172
intro 2104
intro 2105
mp 1294 1172 2106
intro 2107
dne 2108
mp 1292 2103 2109
intro 2110
mp 1263 1172 1172
intro 2112
intro 2113
mp 1294 1172 2114
intro 2115
dne 2116
mp 1263 2111 2117
intro 2118
mp 1295 2119 1172
mp 1407 1172 2120
intro 2121
gen 2122
mp 1297 1172 2123
intro 2124
dne 2125
mp 1367 1172 2126
intro 2127
gen 2128
mp 1300 1340 2129
intro 2130
dne 2131
intro 2132
mp 860 1172 1172
intro 2134
intro 2135
mp 943 1172 2136
intro 2137
dne 2138
mp 860 2133 2139
intro 2140
mp 941 1172 1172
intro 2142
intro 2143
mp 943 1172 2144
intro 2145
dne 2146
mp 941 2141 2147
intro 2148
mp 944 1172 1172
intro 2150
intro 2151
mp 946 1172 2152
intro 2153
dne 2154
mp 944 2149 2155
intro 2156
mp 357 1172 1172
intro 2158
intro 2159
mp 946 1172 2160
intro 2161
dne 2162
mp 357 2157 2163
intro 2164
mp 947 2165 1172
mp 1275 1172 2166
intro 2167
gen 2168
mp 949 1172 2169
intro 2170
dne 2171
mp 1022 1172 2172
intro 2173
gen 2174
mp 952 1172 2175
intro 2176
dne 2177
intro 2178
gen 2179
gen 2180
mp 983 1248 2181
intro 2182
* 246 479
s 2184
= 7 2185
imp 2186 89
all 2187
imp 2188 89
* 1 2185
+ 2190 5
= 871 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2189 2196
imp 2197 89
imp 2198 89
all 2199
imp 913 89
all 2201
imp 2202 89
= 1368 285
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 283 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
all 2213
spec 440 442 1172
spec 2214 225 2215
spec 2203 5 2216
= 169 2185
imp 2218 89
all 2219
imp 2220 89
+ 2190 17
= 871 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 2221 2227
imp 2228 89
* 223 871
s 2230
= 7 2231
imp 2232 89
all 2233
imp 2234 89
* 1 2231
+ 2236 5
= 904 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2235 2242
imp 2243 89
= 169 657
imp 2245 89
all 2246
imp 2247 89
* 1 657
+ 2249 17
= 442 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
imp 2248 2255
imp 2256 89
= 7 657
imp 2258 89
all 2259
imp 2260 89
+ 2249 5
= 442 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2261 2267
imp 2268 89
* 223 442
s 2270
= 169 2271
imp 2272 89
all 2273
imp 2274 89
* 1 2271
+ 2276 17
= 479 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 2275 2282
imp 2283 89
= 7 2271
imp 2285 89
all 2286
imp 2287 89
+ 2276 5
= 479 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
imp 2288 2294
imp 2295 89
imp 2296 104
imp 2284 2297
* 226 479
s 2299
= 169 2300
imp 2301 89
all 2302
imp 2303 89
* 1 2300
+ 2305 17
= 871 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 2304 2311
imp 2312 89
= 7 2300
imp 2314 89
all 2315
imp 2316 89
+ 2305 5
= 871 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2317 2323
imp 2324 89
imp 2325 104
imp 2313 2326
all 2327
* 246 871
s 2329
= 169 2330
imp 2331 89
all 2332
imp 2333 89
* 1 2330
+ 2335 17
= 904 2336
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 2334 2341
imp 2342 89
= 7 2330
imp 2344 89
all 2345
imp 2346 89
+ 2335 5
= 904 2348
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 2347 2353
imp 2354 89
imp 2355 104
imp 2343 2356
all 2357
all 2358
= 1368 314
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 312 2364
imp 2365 89
= 1368 326
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 325 2371
imp 2372 89
imp 2373 104
imp 2366 2374
all 2375
all 2376
all 2377
spec 339 225 1172
spec 2378 127 2379
spec 2359 17 2380
spec 2328 1 2381
spec 2298 5 2382
= 385 127
imp 2384 89
all 2385
imp 2386 89
= 224 225
imp 2388 89
all 2389
imp 2390 89
imp 2244 2296
imp 2391 2392
imp 864 1689
all 2394
spec 2395 17 1172
spec 2393 1 2396
mp 2387 2397 1172
mp 2198 2398 1172
mp 2269 2383 2399
mp 2257 2400 1172
subst 2244 1 5 2401 1172
mp 2229 1172 2402
intro 2403
gen 2404
mp 2200 2217 2405
intro 2406
dne 2407
intro 2408
intro 2409
intro 2410
gen 2411
gen 2412
gen 2413
gen 2414
gen 2415
gen 2416
gen 2417
mp 938 2183 2418
intro 2419
imp 641 600
imp 561 2421
all 2422
+ 225 17
+ 2424 1
= 2425 5
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
imp 2423 2430
imp 2431 89
imp 2432 89
imp 561 2433
imp 2434 89
imp 2435 89
all 2436
+ 442 112
+ 2438 1
= 2439 5
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 603 2444
imp 2445 89
imp 2446 89
imp 561 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
spec 613 113 1172
spec 2452 5 2453
imp 913 292
imp 483 2455
all 2456
all 2457
imp 2458 89
imp 536 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 880 832
imp 864 2468
all 2469
all 2470
imp 2471 89
all 2472
+ 225 1
= 2474 5
imp 2475 89
all 2476
imp 2477 89
= 8 225
imp 2479 89
all 2480
imp 2481 89
imp 2482 600
imp 561 2483
all 2484
+ 442 1
= 2486 5
imp 2487 89
all 2488
imp 2489 89
imp 913 832
imp 483 2491
all 2492
all 2493
imp 2494 89
all 2495
imp 2496 89
imp 2490 2497
imp 2485 2498
imp 561 2499
+ 479 1
= 2501 5
imp 2502 89
all 2503
imp 2504 89
imp 1688 832
imp 769 2506
all 2507
all 2508
imp 2509 89
all 2510
imp 2511 89
imp 2505 2512
imp 603 2513
imp 561 2514
all 2515
+ 871 1
= 2517 5
imp 2518 89
all 2519
imp 2520 89
= 1652 777
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
imp 775 2526
imp 2527 89
imp 2528 832
imp 769 2529
all 2530
all 2531
imp 2532 89
all 2533
imp 2534 89
imp 2521 2535
imp 603 2536
imp 561 2537
all 2538
all 2539
spec 845 127 1172
spec 2540 112 2541
spec 2516 17 2542
spec 2500 1 2543
mp 561 2544 1172
mp 2423 2545 1172
= 2474 2424
imp 2547 89
all 2548
imp 2549 89
= 2486 2438
imp 2551 89
all 2552
imp 2553 89
imp 2443 2490
imp 2554 2555
= 2501 17
imp 2557 89
all 2558
imp 2559 89
imp 108 2505
imp 2560 2561
all 2562
+ 127 5
spec 125 127 1172
spec 2563 2564 2565
spec 2556 1 2566
= 2564 2564
spec 2548 5 1172
refl 2564
law 2570
mp 2568 2569 2571
intro 2572
mp 2550 2567 2573
mp 2429 2574 1172
mp 2478 2546 2575
+ 226 1
= 2577 1185
imp 2578 89
all 2579
imp 2580 89
+ 1190 225
= 17 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2581 2587
imp 2588 89
imp 1688 292
imp 1180 2590
all 2591
all 2592
imp 2593 89
imp 2589 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
* 226 112
s 2603
= 224 2604
imp 2605 89
all 2606
imp 2607 89
* 1 2604
+ 2609 127
= 5 2610
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
imp 2608 2615
imp 2616 89
= 127 1281
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
imp 1279 2622
imp 2623 89
= 112 1281
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 1279 2629
imp 2630 89
imp 2624 2631
imp 483 2632
all 2633
all 2634
imp 2635 89
imp 2617 2636
imp 2637 89
imp 2638 89
all 2639
imp 2482 689
imp 561 2641
all 2642
= 8 442
imp 2644 89
all 2645
imp 2646 89
imp 2647 755
imp 561 2648
all 2649
* 443 127
s 2651
= 169 2652
imp 2653 89
all 2654
imp 2655 89
* 1 2652
+ 2657 17
= 5 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2656 2663
imp 2664 89
= 225 777
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 775 2670
imp 2671 89
imp 2672 791
imp 1180 2673
all 2674
all 2675
imp 2676 89
imp 2665 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 596 2682
imp 2650 2683
imp 751 2684
imp 596 645
imp 561 2686
all 2687
= 5 2250
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 2248 2693
imp 2694 89
= 442 873
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 870 2700
imp 2701 89
= 112 873
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 870 2707
imp 2708 89
imp 2702 2709
imp 769 2710
all 2711
all 2712
imp 2713 89
imp 2695 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 641 2719
imp 2688 2720
imp 637 2721
all 2722
spec 807 1 1172
spec 806 5 2724
spec 2723 112 2725
spec 2685 17 2726
mp 557 2727 1172
mp 2643 2728 1172
= 2439 17
imp 2730 89
all 2731
imp 2732 89
= 113 2438
imp 2734 89
all 2735
imp 2736 89
+ 479 127
= 128 2738
imp 2739 89
all 2740
imp 2741 89
+ 2738 1
= 2743 5
imp 2744 89
all 2745
imp 2746 89
imp 2747 817
imp 2742 2748
= 2474 17
imp 2750 89
all 2751
imp 2752 89
imp 108 2478
imp 2753 2754
all 2755
spec 125 17 1172
spec 2756 2424 2757
spec 2749 5 2758
+ 17 225
= 2760 2424
spec 2735 225 1172
+ 1 112
= 113 2763
spec 15 17 1172
spec 2764 225 2765
mp 2761 2762 2766
intro 2767
mp 2737 2759 2768
mp 2733 2769 1172
mp 117 2729 2770
+ 443 1
* 984 5
s 2773
= 2772 2774
imp 2775 89
all 2776
imp 2777 89
* 1 2774
+ 2779 442
= 17 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2778 2785
imp 2786 89
= 169 904
imp 2788 89
all 2789
imp 2790 89
imp 1711 292
imp 2791 2792
all 2793
all 2794
imp 2795 89
imp 2787 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
spec 2802 1 1172
imp 913 2631
imp 483 2806
all 2807
all 2808
imp 2809 89
imp 2617 2810
imp 2811 89
spec 2597 17 1172
mp 2617 1172 1172
= 385 871
imp 2815 89
all 2816
imp 2817 89
= 225 1601
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 1599 2823
imp 2824 89
= 127 1601
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 1599 2830
imp 2831 89
imp 2825 2832
imp 2818 2833
= 225 873
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
imp 870 2839
imp 2840 89
imp 2702 2841
imp 2791 2842
all 2843
spec 2844 5 1172
spec 2834 1 2845
mp 483 2846 1172
* 246 904
s 2848
= 7 2849
imp 2850 89
all 2851
imp 2852 89
* 1 2849
+ 2854 5
= 1368 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 2853 2860
imp 2861 89
imp 2862 2825
imp 2818 2863
imp 1711 2702
imp 2791 2865
all 2866
spec 2867 5 1172
spec 2864 1 2868
mp 483 2869 1172
mp 913 2870 1172
mp 2624 2847 2871
intro 2872
intro 2873
gen 2874
gen 2875
mp 2809 2814 2876
intro 2877
mp 2812 2813 2878
intro 2879
mp 2599 2805 2880
intro 2881
intro 2882
mp 2635 1172 1172
intro 2884
intro 2885
mp 2637 1172 2886
intro 2887
dne 2888
mp 2635 2883 2889
intro 2890
intro 2814
intro 2892
mp 2637 1172 2893
intro 2894
dne 2895
mp 2617 2891 2896
intro 2897
mp 2638 2898 1172
mp 2804 1172 2899
intro 2900
gen 2901
mp 2640 2771 2902
intro 2903
dne 2904
mp 2602 1172 2905
intro 2906
gen 2907
mp 2473 2576 2908
intro 2909
dne 2910
intro 2911
mp 2429 1172 1172
intro 2913
intro 2914
mp 2431 1172 2915
intro 2916
dne 2917
mp 2429 2912 2918
intro 2919
mp 2423 1172 1172
intro 2921
intro 2922
mp 2431 1172 2923
intro 2924
dne 2925
mp 2423 2920 2926
intro 2927
mp 2432 1172 1172
intro 2929
intro 2930
mp 2434 1172 2931
intro 2932
dne 2933
mp 2432 2928 2934
intro 2935
mp 561 1172 1172
intro 2937
intro 2938
mp 2434 1172 2939
intro 2940
dne 2941
mp 561 2936 2942
intro 2943
mp 2435 2944 1172
mp 2467 1172 2945
intro 2946
gen 2947
mp 2437 2454 2948
intro 2949
dne 2950
gen 2951
gen 2952
gen 2953
gen 2954
mp 897 2420 2955
intro 2956
= 169 127
imp 2958 89
all 2959
imp 2960 89
imp 880 2631
imp 2961 2962
all 2963
all 2964
imp 2965 89
all 2966
imp 2967 89
imp 596 2968
all 2969
= 25 17
imp 2971 89
all 2972
imp 2973 89
spec 2969 5 1172
spec 92 5 1172
mp 2974 2975 2976
intro 2977
= 169 223
imp 2979 89
all 2980
imp 2981 89
imp 2982 2962
all 2983
all 2984
imp 2985 89
all 2986
imp 2987 89
imp 696 2988
imp 2969 2989
all 2990
= 2 17
imp 2992 89
all 2993
imp 2994 89
imp 361 833
all 2996
all 2997
imp 2998 89
all 2999
imp 3000 89
imp 2995 3001
ind 2969
= 0 285
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 283 3008
imp 3009 89
imp 1288 3010
imp 361 3011
all 3012
all 3013
spec 2999 0 1172
= 169 17
imp 3016 89
all 3017
imp 3018 89
spec 181 5 1172
= 385 0
imp 3021 89
all 3022
imp 3023 89
imp 97 1580
imp 3024 3025
= 224 17
imp 3027 89
all 3028
imp 3029 89
= 224 5
imp 3031 89
all 3032
imp 3033 89
imp 108 3034
imp 3030 3035
all 3036
spec 125 6 1172
spec 3037 0 3038
spec 3026 5 3039
mp 361 3040 1172
spec 97 5 1172
mp 2995 3041 3042
mp 3019 3020 3043
intro 3044
dne 3045
intro 3046
intro 3047
gen 3048
gen 3049
mp 3014 3015 3050
intro 3051
intro 3052
mp 3002 3003 3053
mp 596 1172 1172
= 169 226
imp 3056 89
all 3057
imp 3058 89
imp 913 791
imp 3059 3060
all 3061
all 3062
imp 3063 89
all 3064
imp 3065 89
imp 1608 89
all 3067
imp 880 89
all 3069
imp 3070 89
= 904 285
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 283 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
all 3081
spec 440 225 1172
spec 3082 127 3083
spec 3071 5 3084
imp 1688 2709
imp 447 3086
all 3087
all 3088
imp 3089 89
all 3090
imp 3091 89
* 223 225
s 3093
= 169 3094
imp 3095 89
all 3096
imp 3097 89
* 1 3094
+ 3099 17
= 5 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
imp 3098 3105
imp 3106 89
imp 2841 2709
imp 864 3108
all 3109
all 3110
imp 3111 89
imp 3107 3112
imp 3113 89
imp 3114 89
all 3115
= 413 225
imp 3117 89
all 3118
imp 3119 89
= 59 442
imp 3121 89
all 3122
imp 3123 89
imp 2482 3124
imp 561 3125
all 3126
* 226 442
s 3128
= 169 3129
imp 3130 89
all 3131
imp 3132 89
* 1 3129
+ 3134 17
= 5 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 3133 3140
imp 3141 89
= 442 906
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 903 3147
imp 3148 89
= 112 906
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 903 3154
imp 3155 89
imp 3149 3156
imp 483 3157
all 3158
all 3159
imp 3160 89
imp 3142 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 2482 3166
imp 3127 3167
imp 3120 3168
= 413 442
imp 3170 89
all 3171
imp 3172 89
= 59 479
imp 3174 89
all 3175
imp 3176 89
imp 596 3177
imp 561 3178
all 3179
= 5 2222
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 2221 3185
imp 3186 89
= 479 1681
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 1679 3192
imp 3193 89
= 112 1681
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 1679 3199
imp 3200 89
imp 3194 3201
imp 769 3202
all 3203
all 3204
imp 3205 89
imp 3187 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 2647 3211
imp 3180 3212
imp 3173 3213
all 3214
= 871 777
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 775 3220
imp 3221 89
imp 3222 791
imp 769 3223
all 3224
all 3225
imp 3226 89
imp 765 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 596 3232
imp 758 3233
imp 751 3234
all 3235
all 3236
spec 807 5 1172
spec 3237 112 3238
spec 3215 17 3239
spec 3169 1 3240
mp 637 3241 1172
= 8 479
imp 3243 89
all 3244
imp 3245 89
imp 3246 3124
imp 561 3247
spec 3248 1 1172
mp 561 3249 1172
= 128 442
imp 3251 89
all 3252
imp 3253 89
= 25 225
imp 3255 89
all 3256
imp 3257 89
imp 2478 108
imp 3258 3259
spec 125 1 1172
spec 124 112 3261
spec 3260 225 3262
mp 641 3263 1172
mp 3254 3264 1172
mp 2647 3250 3265
intro 3266
intro 3267
gen 3268
mp 648 3242 3269
= 2501 127
imp 3271 89
all 3272
imp 3273 89
imp 2521 108
imp 1830 3275
spec 124 442 3261
spec 3276 112 3277
* 223 479
s 3279
= 7 3280
imp 3281 89
all 3282
imp 3283 89
* 1 3280
+ 3285 5
= 871 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 3284 3291
imp 3292 89
= 8 871
imp 3294 89
all 3295
imp 3296 89
imp 3293 3297
= 8 904
imp 3299 89
all 3300
imp 3301 89
imp 913 3302
all 3303
= 8 1368
imp 3305 89
all 3306
imp 3307 89
imp 2210 3308
all 3309
all 3310
spec 812 442 1172
spec 3311 225 3312
spec 3304 17 3313
spec 3298 1 3314
mp 1608 3315 1172
mp 3246 3278 3316
mp 3274 3317 1172
mp 641 3270 3318
imp 1711 3156
imp 988 3320
all 3321
all 3322
imp 3323 89
all 3324
imp 3325 89
spec 3324 1 1172
= 5 225
imp 3328 89
= 385 479
imp 3330 89
all 3331
imp 3332 89
= 442 2348
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
imp 2347 3338
imp 3339 89
= 127 2348
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 2347 3345
imp 3346 89
imp 3340 3347
imp 3333 3348
= 225 1681
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 1679 3354
imp 3355 89
imp 3194 3356
imp 1180 3357
all 3358
spec 3359 5 1172
spec 3349 1 3360
mp 864 3361 1172
* 246 1368
s 3363
= 7 3364
imp 3365 89
all 3366
imp 3367 89
* 1 3364
+ 3369 5
= 1652 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3368 3375
imp 3376 89
imp 3377 3340
imp 3333 3378
imp 1735 3194
imp 1180 3380
all 3381
spec 3382 5 1172
spec 3379 1 3383
mp 864 3384 1172
mp 1688 3385 1172
mp 2841 3362 3386
intro 3387
= 25 442
imp 3389 89
all 3390
imp 3391 89
spec 1834 225 1835
spec 1841 225 1842
mp 447 3394 1172
mp 3392 3393 3395
mp 3329 3396 1172
mp 864 3388 3397
mp 2709 1172 3398
intro 3399
* 6 871
s 3401
= 169 3402
imp 3403 89
all 3404
imp 3405 89
* 1 3402
+ 3407 17
= 127 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3406 3413
imp 3414 89
subst 1869 5 225 1172 1871
* 443 904
s 3417
= 7 3418
imp 3419 89
all 3420
imp 3421 89
* 1 3418
+ 3423 5
= 1368 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3422 3429
imp 3430 89
* 984 871
s 3432
= 7 3433
imp 3434 89
all 3435
imp 3436 89
* 1 3433
+ 3438 5
= 127 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3437 3444
imp 3445 89
= 224 3418
imp 3447 89
all 3448
imp 3449 89
+ 3423 127
= 1368 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 3450 3456
imp 3457 89
* 984 1368
s 3459
= 2577 3460
imp 3461 89
all 3462
imp 3463 89
* 1 3460
+ 3465 225
= 1652 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 3464 3471
imp 3472 89
= 7 3460
imp 3474 89
all 3475
imp 3476 89
+ 3465 5
= 1652 3478
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
imp 3477 3483
imp 3484 89
= 127 1
imp 3485 3486
imp 3473 3487
* 1047 1652
s 3489
= 169 3490
imp 3491 89
all 3492
imp 3493 89
* 1 3490
+ 3495 17
= 1668 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
imp 3494 3501
imp 3502 89
= 7 3490
imp 3504 89
all 3505
imp 3506 89
+ 3495 5
= 1668 3508
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 3507 3513
imp 3514 89
imp 3515 104
imp 3503 3516
all 3517
* 246 1668
s 3519
= 169 3520
imp 3521 89
all 3522
imp 3523 89
* 1 3520
+ 3525 17
= 1766 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 3524 3531
imp 3532 89
= 7 3520
imp 3534 89
all 3535
imp 3536 89
+ 3525 5
= 1766 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3537 3543
imp 3544 89
imp 3545 104
imp 3533 3546
all 3547
all 3548
= 1787 314
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 312 3554
imp 3555 89
= 1787 326
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
imp 325 3561
imp 3562 89
imp 3563 104
imp 3556 3564
all 3565
all 3566
all 3567
spec 339 904 1172
spec 3568 871 3569
spec 3549 225 3570
spec 3518 112 3571
spec 3488 1 3572
mp 3458 3573 1172
mp 3431 3574 1172
subst 3446 112 1 3575 1172
intro 3576
* 6 1368
s 3578
= 169 3579
imp 3580 89
all 3581
imp 3582 89
* 1 3579
+ 3584 17
= 1652 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 3583 3590
imp 3591 89
= 1 442
refl 225
law 3594
subst 3593 225 5 3416 3595
subst 3592 5 225 3596 1172
mp 3431 3577 3597
subst 3415 225 5 3416 3598
mp 2709 1172 3599
intro 3600
mp 3329 3400 3601
intro 3602
dne 3603
intro 3604
intro 3605
gen 3606
gen 3607
mp 3089 3327 3608
intro 3609
intro 3610
mp 3111 1172 1172
intro 3612
intro 3613
mp 3113 1172 3614
intro 3615
dne 3616
mp 3111 3611 3617
intro 3618
mp 3107 1172 1172
intro 3620
intro 3621
mp 3113 1172 3622
intro 3623
dne 3624
mp 3107 3619 3625
intro 3626
mp 3114 3627 1172
mp 3326 1172 3628
intro 3629
gen 3630
mp 3116 3319 3631
intro 3632
dne 3633
mp 3092 1172 3634
intro 3635
gen 3636
mp 3068 3085 3637
intro 3638
dne 3639
mp 3066 1172 3640
intro 3641
gen 3642
mp 2967 3055 3643
intro 3644
dne 3645
intro 3646
= 25 168
imp 3648 89
all 3649
imp 3650 89
imp 186 108
imp 3651 3652
spec 124 193 3261
spec 3653 17 3654
spec 102 1 1172
mp 102 3655 3656
mp 696 3657 1172
mp 596 3647 3658
intro 3659
intro 3660
gen 3661
mp 2991 3054 3662
mp 2970 2978 3663
intro 3664
intro 3665
intro 3666
gen 3667
gen 3668
gen 3669
gen 3670
mp 846 2957 3671
intro 3672
mp 289 1172 1172
intro 3674
intro 3675
mp 291 1172 3676
intro 3677
dne 3678
+ 5 284
= 3680 127
spec 3256 284 1172
* 5 308
+ 17 3683
= 3684 1
= 1 225
refl 127
law 3687
subst 3686 127 285 1172 3688
= 25 42
spec 15 5 1172
spec 3690 284 3691
subst 3685 285 127 3689 3692
mp 3681 3682 3693
intro 3694
mp 3258 1172 3695
intro 3696
gen 3697
mp 288 3679 3698
intro 3699
dne 3700
intro 3701
gen 3702
gen 3703
gen 3704
gen 3705
mp 813 3673 3706
intro 3707
= 7 127
imp 3709 89
all 3710
imp 3711 89
* 6 225
s 3713
* 3714 1
* 3094 17
s 3716
= 3715 3717
imp 3718 89
all 3719
imp 3720 89
imp 3712 3721
all 3722
imp 3723 89
all 3724
imp 204 645
imp 561 3726
all 3727
* 6 442
s 3729
* 3730 1
* 1595 17
s 3732
= 3731 3733
imp 3734 89
all 3735
imp 3736 89
imp 696 3737
all 3738
imp 3739 89
all 3740
imp 3741 89
imp 3728 3742
imp 637 3743
spec 713 17 1172
spec 3744 5 3745
mp 751 3746 1172
mp 758 3747 1172
= 385 3094
imp 3749 89
all 3750
imp 3751 89
+ 3099 112
= 5 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
imp 3752 3758
imp 3759 89
imp 880 2709
imp 864 3761
all 3762
all 3763
imp 3764 89
imp 3760 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
* 308 5
s 3771
* 307 225
+ 3773 17
* 3772 3774
+ 225 3775
= 3776 314
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
imp 312 3781
imp 3782 89
* 3129 112
s 3784
* 3128 479
+ 3786 127
* 3785 3787
+ 479 3788
= 3789 777
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 775 3794
imp 3795 89
imp 784 3796
imp 769 3797
all 3798
all 3799
imp 3800 89
imp 3783 3801
imp 3802 89
s 293
* 278 127
+ 3805 5
* 3804 3806
+ 127 3807
spec 3768 3808 1172
= 25 307
imp 3810 89
all 3811
imp 3812 89
imp 121 1840
spec 175 5 1172
spec 3814 278 3815
= 128 307
imp 3817 89
all 3818
imp 3819 89
= 25 127
imp 3821 89
all 3822
imp 3823 89
= 113 225
imp 3825 89
all 3826
imp 3827 89
imp 2478 121
imp 3828 3829
= 128 17
imp 3831 89
all 3832
imp 3833 89
imp 108 817
imp 3834 3835
all 3836
spec 125 5 1172
spec 3837 112 3838
spec 3830 278 3839
mp 3824 3840 1172
+ 1474 1
= 3842 307
imp 3843 89
all 3844
imp 3845 89
= 128 1474
imp 3847 89
all 3848
imp 3849 89
* 51 225
= 2474 3851
imp 3852 89
all 3853
imp 3854 89
+ 3851 1
= 3856 5
imp 3857 89
all 3858
imp 3859 89
imp 3860 2478
imp 3855 3861
= 2486 17
imp 3863 89
all 3864
imp 3865 89
imp 108 2490
imp 3866 3867
all 3868
spec 125 112 1172
spec 3869 1451 3870
spec 3862 278 3871
= 112 1451
imp 3486 2478
spec 110 112 1172
spec 3874 1451 3875
= 1 1474
spec 56 112 1172
refl 1451
law 3879
subst 3877 1451 112 3878 3880
mp 3873 3876 3881
mp 3850 3872 3882
= 128 127
imp 3884 89
all 3885
imp 3886 89
= 413 246
imp 3888 89
all 3889
imp 3890 89
= 413 223
imp 3892 89
all 3893
imp 3894 89
= 3856 231
imp 3896 89
all 3897
imp 3898 89
imp 2478 3899
imp 3895 3900
= 413 226
imp 3902 89
all 3903
imp 3904 89
+ 1489 1
= 3906 487
imp 3907 89
all 3908
imp 3909 89
imp 108 3910
imp 3905 3911
all 3912
= 3906 148
imp 3914 89
all 3915
imp 3916 89
imp 108 3917
imp 751 3918
all 3919
all 3920
spec 157 51 1172
spec 3921 168 3922
spec 3913 112 3923
spec 3901 112 3924
spec 417 17 1172
mp 3891 3925 3926
spec 92 112 1172
mp 3887 3927 3928
mp 3846 3883 3929
mp 3820 3841 3930
mp 3813 3816 3931
mp 312 1172 3932
* 1 3806
+ 3934 127
* 3935 279
+ 3936 5
= 3808 3937
spec 3778 3935 1172
s 728
* 3940 3774
+ 225 3941
* 1 3774
+ 3943 225
* 3944 308
+ 3945 17
= 3942 3946
* 3094 1
s 3948
* 3093 442
+ 3950 5
* 3949 3951
+ 442 3952
* 1 3951
+ 3954 442
* 3955 3094
+ 3956 5
= 3953 3957
all 3958
* 3129 1
s 3960
* 3128 17
+ 3962 5
* 3961 3963
+ 17 3964
* 1 3963
+ 3966 17
* 3967 3129
+ 3968 5
= 3965 3969
all 3970
all 3971
spec 726 278 1172
spec 3972 127 3973
spec 3959 5 3974
spec 3947 1 3975
mp 3938 3939 3976
intro 3977
mp 3780 3933 3978
intro 3979
mp 3783 1172 3980
* 771 1
= 3982 3788
imp 3983 89
all 3984
imp 3985 89
* 2185 1
= 3987 5
imp 3988 89
all 3989
imp 3990 89
+ 871 5
= 3992 2222
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 2221 3997
imp 3998 89
imp 3991 3999
imp 2229 4000
+ 3950 112
* 3717 4002
= 169 2231
imp 4004 89
all 4005
imp 4006 89
+ 2236 17
= 904 4008
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 4007 4013
imp 4014 89
* 2231 1
= 4016 5
imp 4017 89
all 4018
imp 4019 89
+ 904 5
= 4021 4008
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4007 4026
imp 4027 89
imp 4020 4028
imp 4015 4029
all 4030
= 169 2849
imp 4032 89
all 4033
imp 4034 89
+ 2854 17
= 1368 4036
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
imp 4035 4041
imp 4042 89
* 2849 1
= 4044 5
imp 4045 89
all 4046
imp 4047 89
+ 1368 5
= 4049 4036
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 4035 4054
imp 4055 89
imp 4048 4056
imp 4043 4057
all 4058
all 4059
= 1652 314
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
imp 312 4065
imp 4066 89
+ 1652 5
= 4068 314
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
imp 312 4073
imp 4074 89
imp 732 4075
imp 4067 4076
all 4077
all 4078
all 4079
spec 746 442 1172
spec 4080 225 4081
spec 4060 5 4082
spec 4031 1 4083
spec 4001 4003 4084
mp 784 4085 1172
= 3982 3785
imp 4087 89
all 4088
imp 4089 89
* 443 479
s 4091
* 4092 127
s 4093
= 3987 4094
imp 4095 89
all 4096
imp 4097 89
* 4094 5
= 3987 4099
imp 4100 89
all 4101
imp 4102 89
imp 4098 4103
= 4016 17
imp 4105 89
all 4106
imp 4107 89
= 4016 69
imp 4109 89
all 4110
imp 4111 89
imp 4108 4112
all 4113
spec 581 3714 1172
spec 4114 3717 4115
spec 4104 4002 4116
= 7 442
imp 4118 89
all 4119
imp 4120 89
* 6 479
s 4122
* 4123 1
= 4124 4094
imp 4125 89
all 4126
imp 4127 89
imp 4121 4128
spec 4129 5 1172
mp 769 4130 1172
mp 4090 4117 4131
mp 3986 4086 4132
intro 4133
intro 4134
gen 4135
gen 4136
mp 3800 3981 4137
intro 4138
mp 3803 3809 4139
intro 4140
mp 3770 1172 4141
intro 4142
gen 4143
mp 3725 3748 4144
intro 4145
dne 4146
intro 4147
intro 4148
intro 4149
gen 4150
gen 4151
gen 4152
gen 4153
mp 808 3708 4154
intro 4155
mp 312 1172 1172
intro 4157
intro 4158
mp 320 1172 4159
intro 4160
dne 4161
mp 312 1172 4162
mp 318 1172 1172
intro 4164
intro 4165
mp 320 1172 4166
intro 4167
dne 4168
+ 442 17
= 4170 3753
imp 4171 89
all 4172
imp 4173 89
= 3948 17
imp 4175 89
all 4176
+ 479 112
+ 3134 127
= 4178 4179
imp 4180 89
all 4181
imp 4182 89
* 8 3094
+ 4184 112
= 4170 4185
spec 4181 8 1172
* 18 3129
+ 4188 127
= 2763 4189
* 5 3094
+ 4191 112
= 1 479
refl 442
law 4194
subst 4193 442 4192 1172 4195
* 17 3129
+ 4197 127
+ 4198 1
= 4199 4189
= 1 112
* 3129 5
= 1 4202
refl 3948
law 4204
subst 4203 3948 17 1172 4205
refl 17
law 4207
subst 4201 17 3948 4206 4208
+ 4198 4202
= 4210 1
* 127 225
* 1 4212
* 1 225
* 5 4212
* 5 225
+ 4216 112
+ 4215 4217
+ 5 4218
+ 4214 4219
+ 4213 4220
+ 1 4221
= 1 4189
= 4189 1
+ 4215 4216
+ 5 4225
+ 4214 4226
+ 4213 4227
+ 1 4228
+ 4229 112
* 225 442
* 5 4231
* 5 442
* 17 4231
* 17 442
+ 4234 4235
+ 17 4236
+ 4233 4237
+ 4232 4238
+ 5 4239
+ 4240 127
= 4241 1
+ 4228 112
+ 1 4243
+ 4239 127
+ 5 4245
= 4246 8
= 4245 1
+ 4227 112
+ 4213 4249
+ 4238 127
+ 4232 4251
+ 4232 1
= 4252 4253
= 4251 1
+ 4226 112
+ 4214 4256
+ 4237 127
+ 4233 4258
+ 4233 1
= 4259 4260
= 4258 1
+ 4225 112
+ 5 4263
+ 4236 127
+ 17 4265
= 4266 25
+ 4236 1
+ 4235 1
+ 4234 4269
= 4268 4270
* 442 479
* 112 4272
+ 4273 5
+ 4274 1
+ 4273 8
= 4275 4276
all 4277
spec 23 4215 1172
spec 4278 4216 4279
spec 4271 112 4280
refl 4264
law 4282
subst 4267 4263 4218 4281 4283
+ 4237 1
+ 17 4268
= 4285 4286
+ 112 8
= 159 4288
all 4289
spec 23 5 1172
spec 4290 4225 4291
spec 4287 112 4292
subst 4262 4264 4219 4284 4293
refl 4257
law 4295
subst 4261 4256 4219 4294 4296
+ 4238 1
+ 4233 4285
= 4298 4299
* 17 479
+ 4301 5
+ 4302 1
+ 4301 8
= 4303 4304
all 4305
spec 23 4214 1172
spec 4306 4226 4307
spec 4300 112 4308
subst 4255 4257 4220 4297 4309
refl 4250
law 4311
subst 4254 4249 4220 4310 4312
+ 4239 1
+ 4232 4298
= 4314 4315
* 17 4272
+ 4317 5
+ 4318 1
+ 4317 8
= 4319 4320
all 4321
spec 23 4213 1172
spec 4322 4227 4323
spec 4316 112 4324
subst 4248 4250 4221 4313 4325
refl 4244
law 4327
subst 4247 4243 4221 4326 4328
+ 4240 1
+ 5 4314
= 4330 4331
spec 23 1 1172
spec 22 4228 4333
spec 4332 112 4334
subst 4242 4244 4222 4329 4335
+ 1 127
= 4189 4337
= 4188 1
+ 4212 225
+ 51 4340
* 13 4341
+ 5 17
+ 4231 442
+ 51 4344
* 4343 4345
= 4346 1
+ 4213 4214
+ 1 4348
+ 4349 4226
+ 4232 4233
+ 5 4351
+ 4352 4237
= 4353 1
+ 4348 4226
+ 1 4355
+ 4351 4237
+ 5 4357
= 4358 8
+ 4351 1
+ 4232 4260
= 4360 4361
spec 4322 4214 4323
spec 4362 4226 4363
refl 4356
law 4365
subst 4359 4355 4228 4364 4366
+ 4352 1
+ 5 4360
= 4368 4369
spec 22 4348 4333
spec 4370 4226 4371
subst 4354 4356 4229 4367 4372
* 1 4341
* 5 4341
+ 4374 4375
* 5 4345
* 17 4345
+ 4377 4378
= 4379 1
+ 4349 4375
+ 4352 4378
= 4382 4368
= 4378 1
* 5 51
* 5 4340
+ 4385 4386
* 17 51
* 17 4344
+ 4388 4389
= 4390 1
+ 5 4386
+ 17 4389
= 4393 25
+ 4231 1
* 17 4395
+ 4234 70
= 4396 4397
* 112 8
+ 148 570
= 4399 4400
all 4401
spec 74 5 1172
spec 4402 4212 4403
spec 4398 225 4404
refl 4392
law 4406
subst 4394 4386 4225 4405 4407
+ 1 4389
= 4390 4409
spec 53 5 1172
refl 4387
law 4412
subst 4410 4385 5 4411 4413
subst 4391 4392 4226 4408 4414
* 17 413
+ 4388 70
= 4416 4417
spec 4402 51 4403
spec 4418 4340 4419
subst 4384 4387 4226 4415 4420
refl 4381
law 4422
subst 4383 4375 4226 4421 4423
+ 1 4378
= 4379 4425
= 4377 1
* 1 4340
+ 52 4428
* 5 4344
+ 4385 4430
= 4431 1
+ 1 4428
+ 5 4430
= 4434 8
* 5 4395
+ 4232 59
= 4436 4437
spec 74 1 1172
spec 73 4212 4439
spec 4438 225 4440
refl 4433
law 4442
subst 4435 4428 4348 4441 4443
+ 1 4430
= 4431 4445
spec 53 1 1172
refl 4429
law 4448
subst 4446 52 1 4447 4449
subst 4432 4433 4349 4444 4450
* 5 413
+ 4385 59
= 4452 4453
spec 73 51 4439
spec 4454 4340 4455
subst 4427 4429 4349 4451 4456
refl 4376
law 4458
subst 4426 4374 4349 4457 4459
subst 4380 4381 4350 4424 4460
* 4343 1
+ 59 70
= 4462 4463
spec 80 1 1172
spec 79 5 4465
spec 4464 4341 4466
subst 4347 4376 4350 4461 4467
subst 4347 4350 4229 4373 4468
* 13 3094
* 4343 3129
= 4471 4462
= 3129 1
+ 4340 51
+ 4344 51
= 4475 1
+ 51 225
+ 4212 4477
+ 4231 413
+ 51 4395
= 4479 4480
+ 4272 8
+ 4272 1
+ 5 4483
= 4482 4484
all 4485
spec 34 4212 1172
spec 4486 51 4487
spec 4481 225 4488
+ 225 51
+ 4212 4490
+ 442 51
+ 4231 4492
= 4493 4395
+ 1 442
= 2486 4495
spec 15 225 1172
spec 4496 51 4497
refl 4491
law 4499
subst 4494 4490 4477 4498 4500
+ 4344 1
+ 4231 2486
= 4502 4503
+ 4272 5
+ 4505 1
= 4506 4482
all 4507
spec 23 4212 1172
spec 4508 225 4509
spec 4504 51 4510
subst 4476 4491 4478 4501 4511
subst 4476 4478 4341 4489 4512
s 4340
= 1 4475
+ 4340 0
s 4516
+ 4344 0
s 4518
= 4519 193
add0 4340
law 4521
refl 4517
law 4523
subst 4520 4516 4340 4522 4524
addS 4340 0
law 4526
subst 4476 4517 4514 4525 4527
refl 4474
law 4529
subst 4515 4474 4514 4528 4530
= 3129 193
= 3128 1
+ 51 127
* 4534 225
* 4477 442
= 4536 1
+ 225 4212
spec 4496 4212 4497
+ 3851 4212
* 51 442
+ 4541 4231
+ 1 4231
= 4542 4543
spec 56 225 1172
refl 4540
law 4546
subst 4544 3851 225 4545 4547
* 4477 1
* 225 1
+ 55 4550
= 4549 4551
+ 51 5
* 4553 1
+ 55 59
= 4554 4555
all 4556
spec 80 51 1172
spec 4557 127 4558
spec 4552 225 4559
subst 4537 4540 4538 4548 4560
subst 4537 4538 4340 4539 4561
* 1 442
= 3128 4563
= 226 1
+ 127 51
+ 1 225
= 2474 4567
spec 15 127 1172
spec 4568 51 4569
= 1 4490
= 4490 1
+ 127 0
s 4573
+ 225 0
s 4575
= 4576 193
add0 127
law 4578
refl 4574
law 4580
subst 4577 4573 127 4579 4581
addS 127 0
law 4583
subst 4572 4574 223 4582 4584
refl 4566
law 4586
subst 4571 4566 223 4585 4587
subst 4565 4566 4534 4570 4588
refl 3093
law 4590
subst 4564 223 4534 4589 4591
subst 4533 4535 4340 4562 4592
refl 3094
law 4594
subst 4532 3093 4340 4593 4595
subst 4473 4514 4474 4531 4596
subst 4473 4474 4341 4513 4597
refl 4470
law 4599
subst 4472 3094 4341 4598 4600
= 4188 3134
spec 3690 1 3691
refl 4184
law 4604
subst 4602 8 13 4603 4605
subst 4339 4470 4342 4601 4606
subst 4339 4342 4229 4469 4607
refl 4185
law 4609
subst 4338 4184 4229 4608 4610
subst 4224 4230 4222 4336 4611
subst 4223 4185 4222 4612 4610
+ 4219 4349
+ 4235 127
+ 4234 4615
+ 17 4616
+ 4617 4352
= 4618 1
+ 4214 4218
+ 4213 4620
+ 1 4621
+ 5 4622
+ 4233 4616
+ 4232 4624
+ 5 4625
+ 17 4626
= 4627 1
+ 5 4621
+ 1 4629
+ 17 4625
+ 5 4631
= 4632 8
= 4631 1
+ 5 4620
+ 4213 4635
+ 17 4624
+ 4232 4637
= 4638 4253
+ 17 4260
+ 4233 25
= 4640 4641
+ 5 113
= 4288 4643
all 4644
spec 34 5 1172
spec 4645 4214 4646
spec 4642 4218 4647
refl 4636
law 4649
subst 4639 4635 4220 4648 4650
+ 17 4253
+ 4232 25
= 4652 4653
spec 4645 4213 4646
spec 4654 4620 4655
subst 4634 4636 4221 4651 4656
refl 4630
law 4658
subst 4633 4629 4221 4657 4659
spec 4645 1 4646
spec 32 4621 4661
subst 4628 4630 4222 4660 4662
+ 4218 4349
+ 5 4664
+ 4616 4352
+ 17 4666
= 4667 25
= 4666 1
+ 4214 4217
+ 4213 4670
+ 1 4671
+ 4215 4672
+ 4233 4615
+ 4232 4674
+ 5 4675
+ 4234 4676
= 4677 1
+ 4215 4671
+ 1 4679
+ 4234 4675
+ 5 4681
= 4682 8
= 4681 1
+ 4215 4670
+ 4213 4685
+ 4234 4674
+ 4232 4687
= 4688 4253
+ 4234 4260
+ 4234 1
+ 4233 4691
= 4690 4692
+ 4273 1
+ 5 4694
= 4276 4695
all 4696
spec 34 4215 1172
spec 4697 4214 4698
spec 4693 4217 4699
refl 4686
law 4701
subst 4689 4685 4620 4700 4702
+ 4234 4253
+ 4232 4691
= 4704 4705
spec 4697 4213 4698
spec 4706 4670 4707
subst 4684 4686 4621 4703 4708
refl 4680
law 4710
subst 4683 4679 4621 4709 4711
+ 4234 8
+ 5 4691
= 4713 4714
spec 4697 1 4698
spec 4715 4671 4716
subst 4678 4680 4622 4712 4717
+ 4217 4349
+ 4215 4719
+ 4615 4352
+ 4234 4721
= 4722 4691
= 4721 1
+ 4214 112
+ 4213 4725
+ 1 4726
+ 4216 4727
+ 4233 127
+ 4232 4729
+ 5 4730
+ 4235 4731
= 4732 1
+ 4216 4726
+ 1 4734
+ 4235 4730
+ 5 4736
= 4737 8
= 4736 1
+ 4216 4725
+ 4213 4740
+ 4235 4729
+ 4232 4742
= 4743 4253
+ 4235 4260
+ 4233 4269
= 4745 4746
* 112 479
+ 4748 8
+ 4748 1
+ 5 4750
= 4749 4751
all 4752
spec 34 4216 1172
spec 4753 4214 4754
spec 4747 112 4755
refl 4741
law 4757
subst 4744 4740 4670 4756 4758
+ 4235 4253
+ 4232 4269
= 4760 4761
spec 4753 4213 4754
spec 4762 4725 4763
subst 4739 4741 4671 4759 4764
refl 4735
law 4766
subst 4738 4734 4671 4765 4767
+ 4235 8
+ 5 4269
= 4769 4770
spec 4753 1 4754
spec 4771 4726 4772
subst 4733 4735 4672 4768 4773
+ 112 4349
+ 4216 4775
+ 127 4352
+ 4235 4777
= 4778 4269
= 4777 1
+ 112 4348
+ 1 4781
+ 127 4351
+ 5 4783
= 4784 8
= 4783 1
+ 112 4214
+ 4213 4787
+ 127 4233
+ 4232 4789
= 4790 4253
= 128 4337
spec 15 112 1172
spec 4792 4214 4793
refl 4788
law 4795
subst 4791 4787 4725 4794 4796
+ 127 4253
+ 4232 128
= 4798 4799
+ 225 8
+ 5 2474
= 4801 4802
all 4803
spec 34 112 1172
spec 4804 4213 4805
spec 4800 4214 4806
subst 4786 4788 4726 4797 4807
refl 4782
law 4809
subst 4785 4781 4726 4808 4810
+ 127 8
+ 5 128
= 4812 4813
spec 4804 1 4805
spec 4814 4348 4815
subst 4780 4782 4727 4811 4816
refl 4776
law 4818
subst 4779 4775 4727 4817 4819
+ 4615 1
+ 4235 128
= 4821 4822
+ 4748 5
+ 4824 1
= 4825 4749
all 4826
spec 23 4216 1172
spec 4827 112 4828
spec 4823 4349 4829
subst 4724 4776 4728 4820 4830
subst 4724 4728 4672 4774 4831
refl 4720
law 4833
subst 4723 4719 4672 4832 4834
+ 4616 1
+ 4234 4821
= 4836 4837
spec 4278 4217 4279
spec 4838 4349 4839
subst 4669 4720 4673 4835 4840
subst 4669 4673 4622 4718 4841
refl 4665
law 4843
subst 4668 4664 4622 4842 4844
+ 4617 1
+ 17 4836
= 4846 4847
spec 4290 4218 4291
spec 4848 4349 4849
subst 4619 4665 4623 4845 4850
subst 4619 4623 4222 4663 4851
+ 4219 3948
+ 4617 4202
= 4854 4846
= 4202 1
* 4341 1
* 4345 5
= 4858 1
* 4340 1
+ 55 4860
* 4344 5
+ 343 4862
= 4863 1
+ 1 4860
+ 5 4862
= 4866 8
= 4862 1
* 4212 1
+ 4869 4550
* 4231 5
* 442 5
+ 4871 4872
= 4873 1
+ 4213 4550
+ 4232 4872
= 4876 4253
* 442 1
= 4878 4563
spec 66 225 1172
spec 4879 1 4880
refl 4875
law 4882
subst 4877 4550 4214 4881 4883
+ 1 4872
= 4873 4885
= 4871 1
* 127 4214
* 225 4233
= 4889 1
* 1 127
* 4891 225
* 4216 1
* 5 4550
= 4893 4894
spec 86 1 1172
spec 85 127 4896
spec 4895 225 4897
* 127 1
* 4899 225
* 225 5
* 4901 442
= 4902 4563
= 4550 4214
spec 66 127 1172
spec 4904 1 4905
refl 4900
law 4907
subst 4903 4899 4891 4906 4908
= 1 4902
* 4901 1
* 225 59
= 4911 4912
* 4872 1
* 442 59
= 4914 4915
all 4916
spec 86 127 1172
spec 4917 1 4918
spec 4913 225 4919
subst 4910 4900 4888 4920 4908
subst 4890 4900 4892 4909 4921
subst 4890 4892 4213 4898 4922
* 127 4550
* 225 4872
= 4925 4550
refl 4924
law 4927
subst 4926 4550 4214 4881 4928
* 4231 1
* 225 4878
= 4930 4931
spec 4917 225 4918
spec 4932 1 4933
subst 4887 4924 4888 4929 4934
subst 4887 4888 4213 4923 4935
refl 4870
law 4937
subst 4886 4869 4213 4936 4938
subst 4874 4875 4348 4884 4939
* 4344 1
+ 4930 4878
= 4941 4942
* 4505 1
* 4272 1
+ 4945 59
= 4944 4946
all 4947
spec 80 4212 1172
spec 4948 225 4949
spec 4943 1 4950
subst 4868 4870 4348 4940 4951
refl 4865
law 4953
subst 4867 4860 4348 4952 4954
+ 1 4862
= 4863 4956
spec 56 1 1172
refl 4861
law 4959
subst 4957 55 1 4958 4960
subst 4864 4865 4349 4955 4961
* 4345 1
+ 55 4941
= 4963 4964
spec 4557 4340 4558
spec 4965 1 4966
subst 4859 4861 4349 4962 4967
= 4202 64
subst 4969 3094 4341 4598 4205
subst 4856 4857 4349 4968 4970
refl 4853
law 4972
subst 4855 3948 4349 4971 4973
+ 1 4202
= 4210 4975
= 4198 1
= 4198 4337
= 4197 1
= 4197 70
refl 4191
law 4981
subst 4980 3094 4341 4598 4982
subst 4979 4375 4226 4421 4983
refl 4192
law 4985
subst 4978 4191 4226 4984 4986
subst 4977 4256 4219 4294 4987
+ 4192 3948
refl 4989
law 4990
subst 4976 4192 4219 4988 4991
subst 4211 4853 4614 4974 4992
subst 4211 4614 4222 4852 4993
subst 4211 4222 4185 4613 4994
subst 4200 3948 17 4209 4995
subst 4190 4192 442 4196 4996
mp 4186 4187 4997
intro 4998
mp 4183 1172 4999
intro 5000
gen 5001
mp 4177 1172 5002
intro 5003
dne 5004
mp 4174 1172 5005
intro 5006
gen 5007
mp 317 4169 5008
intro 5009
dne 5010
mp 737 4163 5011
intro 5012
intro 5013
intro 5014
gen 5015
gen 5016
gen 5017
gen 5018
gen 5019
mp 747 4156 5020
intro 5021
* 127 112
+ 5023 17
* 847 5024
+ 112 5025
= 5026 1
* 5 112
* 1 5028
* 17 112
* 1 5030
* 112 112
* 17 5032
* 1 5033
+ 17 5030
+ 5 5035
+ 5034 5036
+ 5031 5037
+ 5029 5038
+ 64 5039
* 5 5024
+ 5041 112
* 5042 223
+ 5043 17
= 1 5044
= 5044 1
+ 5034 5035
+ 5031 5047
+ 5029 5048
+ 64 5049
+ 5050 5
* 5 17
* 17 127
* 5 5053
* 112 127
* 5 5055
* 127 127
* 112 5057
* 5 5058
+ 112 5055
+ 5059 5060
+ 5056 5061
+ 5054 5062
+ 5052 5063
+ 5064 17
= 5065 1
+ 5049 5
+ 64 5067
+ 5063 17
+ 5052 5069
+ 5052 1
= 5070 5071
= 5069 1
+ 5048 5
+ 5029 5074
+ 5062 17
+ 5054 5076
+ 5054 1
= 5077 5078
= 5076 1
+ 5047 5
+ 5031 5081
+ 5061 17
+ 5056 5083
+ 5056 1
= 5084 5085
= 5083 1
+ 5035 5
+ 5034 5088
+ 5060 17
+ 5059 5090
+ 5059 1
= 5091 5092
= 5090 1
+ 5 5030
+ 17 5095
+ 112 25
+ 17 113
= 5097 5098
all 4814
spec 34 17 1172
spec 5100 5 5101
spec 5099 5030 5102
+ 5030 5
+ 17 5104
+ 5055 17
+ 112 5106
= 5107 113
+ 5055 1
+ 1 5055
= 5109 5110
spec 15 5030 1172
spec 5111 5 5112
refl 5105
law 5114
subst 5108 5104 5095 5113 5115
+ 5060 1
+ 112 5109
= 5117 5118
+ 2564 1
= 5120 4812
all 5121
spec 23 17 1172
spec 5122 5030 5123
spec 5119 5 5124
subst 5094 5105 5096 5116 5125
subst 5094 5096 5036 5103 5126
refl 5089
law 5128
subst 5093 5088 5036 5127 5129
+ 5061 1
+ 5059 5117
= 5131 5132
* 225 225
* 127 5134
* 17 5135
+ 5136 5
+ 5137 1
+ 5136 8
= 5138 5139
all 5140
spec 23 5034 1172
spec 5141 5035 5142
spec 5133 5 5143
subst 5087 5089 5037 5130 5144
refl 5082
law 5146
subst 5086 5081 5037 5145 5147
+ 5062 1
+ 5056 5131
= 5149 5150
* 17 4212
+ 5152 5
+ 5153 1
+ 5152 8
= 5154 5155
all 5156
spec 23 5031 1172
spec 5157 5047 5158
spec 5151 5 5159
subst 5080 5082 5038 5148 5160
refl 5075
law 5162
subst 5079 5074 5038 5161 5163
+ 5063 1
+ 5054 5149
= 5165 5166
* 112 225
* 17 5168
+ 5169 5
+ 5170 1
+ 5169 8
= 5171 5172
all 5173
spec 23 5029 1172
spec 5174 5048 5175
spec 5167 5 5176
subst 5073 5075 5039 5164 5177
refl 5068
law 5179
subst 5072 5067 5039 5178 5180
+ 5064 1
+ 5052 5165
= 5182 5183
+ 5104 1
+ 5030 8
= 5185 5186
all 5187
spec 23 64 1172
spec 5188 5049 5189
spec 5184 5 5190
subst 5066 5068 5040 5181 5191
= 5044 42
= 5043 1
+ 5031 17
+ 64 5195
+ 51 112
* 5196 5197
+ 5056 112
+ 5052 5199
* 5200 4534
= 5201 1
+ 64 5029
+ 5203 5048
+ 5052 5054
+ 5205 1
+ 5052 5078
= 5206 5207
spec 5188 5029 5189
spec 5208 5048 5209
* 64 5197
* 5195 5197
+ 5211 5212
* 5052 4534
* 5199 4534
+ 5214 5215
= 5216 1
+ 5203 5212
+ 5205 5215
= 5219 5206
= 5215 1
+ 5031 5034
+ 5222 5035
+ 5056 5059
+ 5224 1
+ 5056 5092
= 5225 5226
spec 5157 5034 5158
spec 5227 5035 5228
* 5031 5197
* 17 5197
+ 5230 5231
* 5056 4534
* 112 4534
+ 5233 5234
= 5235 1
+ 5222 5231
+ 5224 5234
= 5238 5225
= 5234 1
+ 4388 5030
* 112 51
+ 5242 5055
= 5243 5110
spec 53 17 1172
refl 5241
law 5246
subst 5244 4388 17 5245 5247
* 112 413
+ 5242 570
= 5249 5250
* 127 8
* 127 5
+ 5253 4899
= 5252 5254
all 5255
spec 74 17 1172
spec 5256 51 5257
spec 5251 112 5258
subst 5240 5241 5035 5248 5259
refl 5237
law 5261
subst 5239 5231 5035 5260 5262
+ 1 5234
= 5235 5264
= 5233 1
* 5031 51
* 5031 112
+ 5267 5268
* 5056 51
* 5056 127
+ 5270 5271
= 5272 1
+ 5031 5268
+ 5056 5271
= 5275 5085
= 5271 1
* 5030 112
* 1 5278
* 5055 127
* 5 5280
= 5281 59
* 5055 1
* 112 4899
= 5283 5284
* 5253 1
* 127 59
= 5286 5287
all 5288
spec 86 17 1172
spec 5289 112 5290
spec 5285 112 5291
refl 5279
law 5293
subst 5282 5278 5033 5292 5294
* 5056 1
* 5 5283
= 5296 5297
spec 85 5030 4896
spec 5298 112 5299
subst 5277 5279 5034 5295 5300
refl 5274
law 5302
subst 5276 5268 5034 5301 5303
+ 1 5271
= 5272 5305
spec 53 5031 1172
refl 5269
law 5308
subst 5306 5267 5031 5307 5309
subst 5273 5274 5222 5304 5310
* 5056 413
+ 5270 5296
= 5312 5313
* 5152 8
* 5152 5
* 5152 1
+ 5316 5317
= 5315 5318
all 5319
spec 74 5031 1172
spec 5320 51 5321
spec 5314 112 5322
subst 5266 5269 5222 5311 5323
refl 5232
law 5325
subst 5265 5230 5222 5324 5326
subst 5236 5237 5223 5263 5327
* 5199 1
+ 5296 570
= 5329 5330
* 5153 1
+ 5317 59
= 5332 5333
all 5334
spec 80 5031 1172
spec 5335 17 5336
spec 5331 5197 5337
subst 5221 5232 5223 5328 5338
subst 5221 5223 5048 5229 5339
refl 5218
law 5341
subst 5220 5212 5048 5340 5342
+ 1 5215
= 5216 5344
= 5214 1
* 64 51
* 64 112
+ 5347 5348
* 5052 51
* 5052 127
+ 5350 5351
= 5352 1
+ 64 5348
+ 5052 5351
= 5355 5071
* 5052 1
* 5 70
= 5357 5358
spec 85 5 4896
spec 5359 112 5360
refl 5354
law 5362
subst 5356 5348 5029 5361 5363
+ 1 5351
= 5352 5365
spec 53 64 1172
refl 5349
law 5368
subst 5366 5347 64 5367 5369
subst 5353 5354 5203 5364 5370
* 5052 413
+ 5350 5357
= 5372 5373
* 5030 8
* 5030 5
* 5030 1
+ 5376 5377
= 5375 5378
all 5379
spec 74 64 1172
spec 5380 51 5381
spec 5374 112 5382
subst 5346 5349 5203 5371 5383
refl 5213
law 5385
subst 5345 5211 5203 5384 5386
subst 5217 5218 5204 5343 5387
* 5200 1
+ 5357 5329
= 5389 5390
* 5104 1
+ 5377 59
= 5392 5393
all 5394
spec 80 64 1172
spec 5395 5195 5396
spec 5391 5197 5397
subst 5202 5213 5204 5388 5398
subst 5202 5204 5050 5210 5399
* 5196 246
* 5200 223
= 5402 5389
= 223 1
+ 112 51
spec 4792 51 4793
= 1 4566
= 4566 1
+ 112 0
s 5409
= 4574 193
add0 112
law 5412
refl 5410
law 5414
subst 5411 5409 112 5413 5415
addS 112 0
law 5417
subst 5408 5410 246 5416 5418
refl 5405
law 5420
subst 5407 5405 246 5419 5421
subst 5404 5405 5197 5406 5422
refl 5401
law 5424
subst 5403 246 5197 5423 5425
* 1 223
= 5043 5427
= 5042 1
+ 64 5031
+ 5430 17
+ 5052 5056
+ 5432 1
+ 5052 5085
= 5433 5434
spec 5188 5031 5189
spec 5435 17 5436
= 5042 2763
= 5041 1
* 1 5095
* 5 25
+ 5052 59
= 5441 5442
spec 73 5 4439
spec 5443 5030 5444
= 5041 59
= 5024 1
= 5024 42
= 4899 4891
spec 66 112 1172
spec 5449 17 5450
refl 716
law 5452
subst 5448 626 5030 5451 5453
subst 5447 5104 5095 5113 5454
refl 719
law 5456
subst 5446 716 5095 5455 5457
subst 5439 5440 5430 5445 5458
refl 720
law 5460
subst 5438 719 5430 5459 5461
subst 5429 5431 5196 5437 5462
refl 721
law 5464
subst 5428 720 5196 5463 5465
subst 5194 5401 5198 5426 5466
subst 5194 5198 5050 5400 5467
refl 722
law 5469
subst 5193 721 5050 5468 5470
subst 5046 5051 5040 5192 5471
subst 5045 722 5040 5472 5470
+ 5034 5095
+ 5031 5474
+ 5029 5475
+ 64 5476
+ 17 5477
+ 17 5055
+ 5059 5479
+ 5056 5480
+ 5054 5481
+ 5052 5482
+ 112 5483
= 5484 1
+ 17 5476
+ 64 5486
+ 112 5482
+ 5052 5488
= 5489 5071
= 5488 1
+ 17 5475
+ 5029 5492
+ 112 5481
+ 5054 5494
= 5495 5078
= 5494 1
+ 17 5474
+ 5031 5498
+ 112 5480
+ 5056 5500
= 5501 5085
= 5500 1
+ 5034 5096
+ 112 5479
+ 5059 5505
= 5506 5092
refl 5504
law 5508
subst 5507 5096 5036 5103 5509
+ 112 5092
+ 5059 113
= 5511 5512
spec 5100 5034 5101
spec 5513 5095 5514
subst 5503 5504 5037 5510 5515
refl 5499
law 5517
subst 5502 5498 5037 5516 5518
+ 112 5085
+ 5056 113
= 5520 5521
spec 5100 5031 5101
spec 5522 5474 5523
subst 5497 5499 5038 5519 5524
refl 5493
law 5526
subst 5496 5492 5038 5525 5527
+ 112 5078
+ 5054 113
= 5529 5530
spec 5100 5029 5101
spec 5531 5475 5532
subst 5491 5493 5039 5528 5533
refl 5487
law 5535
subst 5490 5486 5039 5534 5536
+ 112 5071
+ 5052 113
= 5538 5539
spec 5100 64 5101
spec 5540 5476 5541
subst 5485 5487 5040 5537 5542
= 5026 113
= 5025 1
* 1 112
+ 1 5546
+ 51 5547
* 5548 5095
* 5 127
+ 5 5550
+ 51 5551
* 5552 5479
= 5553 1
+ 5029 5222
+ 64 5555
+ 5095 5556
+ 5054 5224
+ 5052 5558
+ 5479 5559
= 5560 1
+ 5034 5030
+ 5031 5562
+ 5029 5563
+ 64 5564
+ 5 5565
+ 5059 5055
+ 5056 5567
+ 5054 5568
+ 5052 5569
+ 17 5570
= 5571 1
+ 5 5564
+ 64 5573
+ 17 5569
+ 5052 5575
= 5576 5071
= 5575 1
+ 5 5563
+ 5029 5579
+ 17 5568
+ 5054 5581
= 5582 5078
= 5581 1
+ 5 5562
+ 5031 5585
+ 17 5567
+ 5056 5587
= 5588 5085
+ 17 5092
+ 5059 25
= 5590 5591
spec 4645 5034 4646
spec 5592 5030 5593
refl 5586
law 5595
subst 5589 5585 5474 5594 5596
+ 17 5085
+ 5056 25
= 5598 5599
spec 4645 5031 4646
spec 5600 5562 5601
subst 5584 5586 5475 5597 5602
refl 5580
law 5604
subst 5583 5579 5475 5603 5605
+ 17 5078
+ 5054 25
= 5607 5608
spec 4645 5029 4646
spec 5609 5563 5610
subst 5578 5580 5476 5606 5611
refl 5574
law 5613
subst 5577 5573 5476 5612 5614
+ 17 5071
+ 5052 25
= 5616 5617
spec 4645 64 4646
spec 5618 5564 5619
subst 5572 5574 5477 5615 5620
+ 5030 5556
+ 5 5622
+ 5055 5559
+ 17 5624
= 5625 25
= 5624 1
+ 5030 5555
+ 64 5628
+ 5055 5558
+ 5052 5630
= 5631 5071
= 5630 1
+ 5030 5222
+ 5029 5634
+ 5055 5224
+ 5054 5636
= 5637 5078
= 5636 1
+ 5030 5034
+ 5031 5640
+ 5055 5059
+ 5056 5642
= 5643 5085
spec 5111 5034 5112
refl 5641
law 5646
subst 5644 5640 5562 5645 5647
+ 5055 5085
+ 5056 5109
= 5649 5650
+ 4212 8
+ 4212 1
+ 5 5653
= 5652 5654
all 5655
spec 34 5030 1172
spec 5656 5031 5657
spec 5651 5034 5658
subst 5639 5641 5563 5648 5659
refl 5635
law 5661
subst 5638 5634 5563 5660 5662
+ 5055 5078
+ 5054 5109
= 5664 5665
spec 5656 5029 5657
spec 5666 5222 5667
subst 5633 5635 5564 5663 5668
refl 5629
law 5670
subst 5632 5628 5564 5669 5671
+ 5055 5071
+ 5052 5109
= 5673 5674
spec 5656 64 5657
spec 5675 5555 5676
subst 5627 5629 5565 5672 5677
refl 5623
law 5679
subst 5626 5622 5565 5678 5680
+ 5479 1
+ 17 5109
= 5682 5683
spec 4290 5030 4291
spec 5684 5556 5685
subst 5561 5623 5566 5681 5686
subst 5561 5566 5477 5621 5687
* 51 5095
* 5547 5095
+ 5689 5690
* 51 5479
* 5551 5479
+ 5692 5693
= 5694 1
+ 5095 5690
+ 5479 5693
= 5697 5682
= 5693 1
+ 5029 5034
+ 5430 5700
+ 5054 5059
+ 5432 5702
= 5703 1
+ 5031 5700
+ 64 5705
+ 5056 5702
+ 5052 5707
= 5708 5071
+ 5056 5078
+ 5054 5085
= 5710 5711
+ 5152 1
+ 5 5713
= 5155 5714
all 5715
spec 34 5031 1172
spec 5716 5029 5717
spec 5712 5034 5718
refl 5706
law 5720
subst 5709 5705 5555 5719 5721
spec 5435 5700 5436
subst 5704 5706 5556 5722 5723
* 5546 5095
+ 5440 5725
* 5 5479
* 5550 5479
+ 5727 5728
= 5729 1
+ 5430 5725
+ 5432 5728
= 5732 5433
= 5728 1
* 5546 5
* 5546 5030
+ 5735 5736
* 5550 17
* 5550 5055
+ 5738 5739
= 5740 1
+ 5029 5736
+ 5054 5739
= 5743 5078
= 5739 1
* 112 5030
* 1 5746
* 127 5055
* 5 5748
= 5749 59
= 5748 1
* 626 112
* 5023 127
= 5753 4891
refl 5752
law 5755
subst 5754 626 5030 5451 5756
= 1 5753
* 5023 1
* 127 570
= 5759 5760
all 4913
spec 86 112 1172
spec 5762 17 5763
spec 5761 112 5764
subst 5758 5752 5746 5765 5756
subst 5751 5752 5278 5757 5766
subst 5751 5278 5033 5292 5767
refl 5747
law 5769
subst 5750 5746 5033 5768 5770
* 5550 1
* 5 4899
= 5772 5773
spec 85 112 4896
spec 5774 5030 5775
subst 5745 5747 5034 5771 5776
refl 5742
law 5778
subst 5744 5736 5034 5777 5779
+ 1 5739
= 5740 5781
= 5738 1
* 1 148
* 5 146
= 5785 59
spec 5449 5 5450
refl 5784
law 5788
subst 5786 148 5028 5787 5789
spec 5774 5 5775
subst 5783 5784 5029 5790 5791
refl 5737
law 5793
subst 5782 5735 5029 5792 5794
subst 5741 5742 5700 5780 5795
* 5550 25
+ 5738 5772
= 5797 5798
* 17 225
* 5800 8
* 5800 5
* 5800 1
+ 5802 5803
= 5801 5804
all 5805
spec 74 5546 1172
spec 5806 5 5807
spec 5799 5030 5808
subst 5734 5737 5700 5796 5809
refl 5731
law 5811
subst 5733 5725 5700 5810 5812
+ 1 5728
= 5729 5814
refl 5726
law 5816
subst 5815 5440 5430 5445 5817
subst 5730 5731 5701 5813 5818
* 5551 1
+ 59 5772
= 5820 5821
spec 79 5546 4465
spec 5822 5095 5823
subst 5699 5726 5701 5819 5824
subst 5699 5701 5556 5724 5825
refl 5696
law 5827
subst 5698 5690 5556 5826 5828
+ 1 5693
= 5694 5830
= 5692 1
* 51 5030
+ 343 5833
* 51 5055
+ 1489 5835
= 5836 1
+ 5 5833
+ 17 5835
= 5839 25
spec 56 5030 1172
refl 5838
law 5842
subst 5840 5833 5030 5841 5843
+ 1 5835
= 5836 5845
spec 56 5 1172
refl 5834
law 5848
subst 5846 343 5 5847 5849
subst 5837 5838 5095 5844 5850
* 51 25
+ 1489 55
= 5852 5853
* 51 8
+ 343 55
= 5855 5856
all 5857
spec 74 51 1172
spec 5858 5 5859
spec 5854 5030 5860
subst 5832 5834 5095 5851 5861
refl 5691
law 5863
subst 5831 5689 5095 5862 5864
subst 5695 5696 5557 5829 5865
* 5552 1
+ 55 5820
= 5867 5868
spec 4557 5547 4558
spec 5869 5095 5870
subst 5554 5691 5557 5866 5871
subst 5554 5557 5477 5688 5872
* 5548 716
* 5552 5024
= 5875 5867
refl 5874
law 5877
subst 5876 716 5095 5455 5878
* 1 5024
= 5025 5880
= 847 1
+ 5547 51
+ 5551 51
= 5884 1
+ 51 5546
+ 1 5886
+ 5 413
+ 51 8
= 5888 5889
spec 34 1 1172
spec 33 51 5891
spec 5890 5546 5892
+ 5546 51
+ 1 5894
+ 5550 51
+ 5 5896
= 5897 8
+ 5550 1
+ 1 5550
= 5899 5900
spec 15 5546 1172
spec 5901 51 5902
refl 5895
law 5904
subst 5898 5894 5886 5903 5905
+ 5551 1
+ 5 5899
= 5907 5908
spec 22 5546 4333
spec 5909 51 5910
subst 5885 5895 5887 5906 5911
subst 5885 5887 5548 5893 5912
s 5547
= 1 5884
+ 5547 0
s 5916
+ 5551 0
s 5918
= 5919 193
add0 5547
law 5921
refl 5917
law 5923
subst 5920 5916 5547 5922 5924
addS 5547 0
law 5926
subst 5885 5917 5914 5925 5927
refl 5883
law 5929
subst 5915 5883 5914 5928 5930
= 847 193
= 231 1
* 5197 1
* 4534 5
= 5935 1
+ 55 570
+ 343 5253
= 5938 1
+ 1 570
+ 5 5253
= 5941 8
spec 5449 1 5450
refl 5940
law 5944
subst 5942 570 5546 5943 5945
+ 1 5253
= 5938 5947
refl 5937
law 5949
subst 5948 55 1 4958 5950
subst 5939 5940 5547 5946 5951
* 4534 1
+ 55 4899
= 5953 5954
spec 4557 112 4558
spec 5955 1 5956
subst 5936 5937 5547 5952 5957
= 231 64
refl 251
law 5960
subst 5959 246 5197 5423 5961
subst 5933 5934 5547 5958 5962
refl 715
law 5964
subst 5932 251 5547 5963 5965
subst 5882 5914 5883 5931 5966
subst 5882 5883 5548 5913 5967
refl 717
law 5969
subst 5881 715 5548 5968 5970
subst 5545 5874 5549 5879 5971
subst 5545 5549 5477 5873 5972
refl 718
law 5974
subst 5544 717 5477 5973 5975
subst 5027 5478 5040 5543 5976
subst 5027 5040 722 5473 5977
gen 5978
gen 5979
gen 5980
gen 5981
mp 727 5022 5982
intro 5983
imp 696 3721
all 5985
imp 5986 89
all 5987
imp 5988 89
imp 204 5989
all 5990
spec 5990 1 1172
spec 92 1 1172
mp 92 5992 5993
intro 5994
imp 263 3721
all 5996
imp 5997 89
all 5998
imp 5999 89
imp 219 6000
imp 5990 6001
all 6002
= 7 0
imp 6004 89
all 6005
imp 6006 89
imp 6007 705
all 6008
imp 6009 89
all 6010
imp 6011 89
imp 97 6012
ind 5990
* 6 112
s 6015
* 6016 1
* 279 0
s 6018
= 6017 6019
imp 6020 89
all 6021
imp 6022 89
imp 6007 6023
all 6024
spec 6010 0 1172
spec 181 1 1172
imp 97 186
imp 361 6028
= 385 17
imp 6030 89
all 6031
imp 6032 89
imp 108 1580
imp 6033 6034
all 6035
spec 125 193 1172
spec 6036 0 6037
spec 6029 1 6038
mp 6007 6039 1172
spec 97 1 1172
mp 97 6040 6041
mp 180 6027 6042
intro 6043
dne 6044
intro 6045
gen 6046
mp 6025 6026 6047
intro 6048
intro 6049
mp 6013 6014 6050
spec 3653 5 3654
mp 102 6052 3656
mp 219 6053 1172
mp 204 1172 6054
= 7 223
imp 6056 89
all 6057
imp 6058 89
* 3129 17
s 6060
= 3731 6061
imp 6062 89
all 6063
imp 6064 89
imp 6059 6065
all 6066
imp 6067 89
all 6068
imp 6069 89
* 657 5
= 6071 3949
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
all 6076
= 113 112
imp 6078 89
all 6079
imp 6080 89
* 771 5
= 6082 3961
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 3712 6089
imp 3887 6090
imp 3127 6091
imp 3120 6092
imp 2647 3177
imp 561 6094
all 6095
* 866 5
s 3987
= 6097 6098
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 219 6105
imp 3258 6106
imp 6096 6107
imp 3173 6108
all 6109
= 413 479
imp 6111 89
all 6112
imp 6113 89
= 59 871
imp 6115 89
all 6116
imp 6117 89
imp 641 6118
imp 561 6119
all 6120
* 899 5
* 2330 1
s 6123
= 6122 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 219 6131
imp 652 6132
imp 6121 6133
imp 6114 6134
all 6135
all 6136
spec 673 112 1172
spec 6137 17 6138
spec 6110 17 6139
spec 6093 5 6140
mp 637 6141 1172
mp 648 6142 1172
spec 92 17 1172
mp 6081 6143 6144
mp 921 6145 1172
= 7 226
imp 6147 89
all 6148
imp 6149 89
* 4092 17
s 6151
= 4124 6152
imp 6153 89
all 6154
imp 6155 89
imp 6150 6156
all 6157
imp 6158 89
all 6159
imp 6160 89
= 7 443
imp 6162 89
all 6163
imp 6164 89
* 3402 1
* 3433 17
s 6167
= 6166 6168
imp 6169 89
all 6170
imp 6171 89
imp 6165 6172
all 6173
imp 6174 89
all 6175
imp 6176 89
* 127 6152
+ 6178 17
* 4092 6179
s 6180
= 4124 6181
imp 6182 89
all 6183
imp 6184 89
imp 6150 6185
all 6186
* 17 3949
+ 6188 1
spec 6175 6189 1172
* 899 1
= 6191 5
imp 6192 89
all 6193
imp 6194 89
s 4202
* 3785 6196
* 112 6196
+ 6198 5
* 3129 6199
s 6200
= 1 6181
* 4092 1
s 6203
* 127 6204
+ 6205 1
* 4092 6206
s 6207
* 4094 6204
= 6208 6209
* 3433 1
s 6211
* 5 6212
+ 6213 1
* 3433 6214
s 6215
* 3433 5
s 6217
* 6218 6212
= 6216 6219
all 6220
spec 684 3129 1172
spec 6221 112 6222
spec 6210 5 6223
refl 6201
law 6225
subst 6202 6201 6197 6224 6226
= 1 127
imp 6228 89
* 4094 6152
= 4124 6230
imp 6231 89
all 6232
imp 6233 89
* 3433 225
s 6235
= 6191 6236
imp 6237 89
all 6238
imp 6239 89
* 6236 5
= 6191 6241
imp 6242 89
all 6243
imp 6244 89
imp 6240 6245
= 4044 17
imp 6247 89
all 6248
imp 6249 89
= 4044 69
imp 6251 89
all 6252
imp 6253 89
imp 6250 6254
all 6255
* 193 442
s 6257
spec 581 6258 1172
spec 6256 3785 6259
spec 6246 6196 6260
= 7 225
imp 6262 89
all 6263
imp 6264 89
= 6166 6236
imp 6266 89
all 6267
imp 6268 89
imp 4121 6269
spec 6270 1 1172
spec 210 1 1172
spec 209 127 6272
spec 584 1 1172
spec 583 127 6274
mp 6150 6275 1172
mp 2482 6273 6276
mp 6229 6277 1172
mp 6265 6271 6278
mp 4128 6261 6279
mp 6234 1172 6280
intro 6281
* 3433 112
s 6283
* 6236 6284
= 6166 6285
imp 6286 89
all 6287
imp 6288 89
= 1 5
refl 1
law 6291
subst 6290 1 127 1172 6292
* 443 871
s 6294
* 6295 1
= 6296 5
imp 6297 89
all 6298
imp 6299 89
* 6196 3785
= 1 6230
* 4094 1
* 1 4094
= 6303 6304
spec 66 3785 1172
spec 6305 6196 6306
refl 6197
law 6308
subst 6302 6197 6301 6307 6309
* 2300 1
= 6311 6152
imp 6312 89
all 6313
imp 6314 89
= 6296 6284
imp 6316 89
all 6317
imp 6318 89
* 6284 5
= 6296 6320
imp 6321 89
all 6322
imp 6323 89
imp 6319 6324
* 984 904
s 6326
* 6327 1
= 6328 17
imp 6329 89
all 6330
imp 6331 89
= 6328 69
imp 6333 89
all 6334
imp 6335 89
imp 6332 6336
all 6337
spec 581 2271 1172
spec 6338 6196 6339
spec 6325 3785 6340
* 2271 17
= 6342 6196
spec 6313 17 1172
mp 6343 6344 1172
intro 6345
mp 6315 6341 6346
subst 6300 6301 6197 6310 6347
subst 6289 127 1 6293 6348
mp 6234 1172 6349
intro 6350
mp 6229 6282 6351
intro 6352
dne 6353
subst 6195 6197 6201 6227 6354
intro 6355
gen 6356
mp 6187 6190 6357
intro 6358
mp 6177 1172 6359
intro 6360
gen 6361
mp 6074 1172 6362
intro 6363
dne 6364
mp 6161 1172 6365
intro 6366
gen 6367
mp 6077 6146 6368
intro 6369
dne 6370
mp 6070 1172 6371
intro 6372
gen 6373
mp 5988 6055 6374
intro 6375
dne 6376
intro 6377
intro 6378
gen 6379
mp 6003 6051 6380
mp 5991 5995 6381
intro 6382
intro 6383
gen 6384
gen 6385
mp 714 5984 6386
intro 6387
s 148
* 17 6389
+ 6390 5
* 112 6391
s 6392
= 6393 1
* 17 17
* 5 6395
* 1 6396
* 1 17
+ 6398 5052
+ 6397 6399
+ 51 6400
s 626
* 6402 6389
= 1 6403
= 6403 1
+ 51 5052
+ 51 6398
* 6406 6407
+ 51 5030
+ 51 5028
* 6409 6410
= 6411 1
+ 6397 5052
+ 6407 6413
* 5 5033
+ 6415 5030
+ 6410 6416
= 6417 1
+ 6398 6413
+ 51 6419
+ 5028 6416
+ 51 6421
= 6422 413
+ 6415 1
+ 5028 6424
+ 5028 1
+ 6415 6426
= 6425 6427
+ 5053 8
+ 5053 1
+ 5 6430
= 6429 6431
all 6432
spec 34 6398 1172
spec 6433 6397 6434
spec 6428 5052 6435
refl 6420
law 6437
subst 6423 6419 6400 6436 6438
+ 6410 1
+ 51 6426
= 6440 6441
+ 4553 1
= 6443 5889
all 6444
spec 23 51 1172
spec 6445 6398 6446
spec 6442 6413 6447
subst 6418 6420 6401 6439 6448
* 51 6407
* 5052 6407
+ 6450 6451
* 51 6410
* 5030 6410
+ 6453 6454
= 6455 1
+ 6407 6451
+ 6410 6454
= 6458 6440
= 6454 1
+ 5052 6397
+ 5030 1
+ 1 5030
= 6462 6463
spec 15 5052 1172
spec 6464 6397 6465
* 5052 6398
+ 5350 6467
* 5030 51
* 5030 5028
+ 6469 6470
= 6471 1
+ 5052 6467
+ 5030 6470
= 6474 6462
= 6470 1
* 1 6395
* 5 6477
* 5 5032
* 17 6479
= 6480 1
* 64 6395
spec 5359 6395 5360
* 59 6395
* 69 5032
* 1 5032
= 6485 6486
= 70 6398
spec 66 5 1172
spec 6488 1 6489
refl 6484
law 6491
subst 6487 59 64 6490 6492
= 1 6485
* 148 1
* 112 59
= 6495 6496
all 6497
spec 86 5 1172
spec 6498 1 6499
spec 84 6395 6500
subst 6494 6484 6478 6501 6492
subst 6481 6484 6482 6493 6502
subst 6481 6482 6397 6483 6503
* 17 6398
* 5 6505
* 112 5028
* 17 6507
= 6508 70
= 6507 1
* 6398 17
* 5028 1
* 5 570
= 6512 6513
spec 85 17 4896
spec 6514 17 6515
* 70 17
* 148 112
= 6518 5546
= 570 5546
spec 66 17 1172
spec 6520 1 6521
refl 6517
law 6523
subst 6519 70 6398 6522 6524
= 1 6518
spec 5289 1 5290
spec 6497 17 6527
subst 6526 6517 6505 6528 6524
subst 6510 6517 6511 6525 6529
subst 6510 6511 6477 6516 6530
refl 6506
law 6532
subst 6509 6505 6477 6531 6533
* 17 570
= 5377 6535
spec 6498 17 6499
spec 6536 6398 6537
subst 6476 6506 6478 6534 6538
subst 6476 6478 6397 6504 6539
refl 6473
law 6541
subst 6475 6467 6397 6540 6542
+ 1 6470
= 6471 6544
spec 53 5052 1172
refl 6468
law 6547
subst 6545 5350 5052 6546 6548
subst 6472 6473 6461 6543 6549
* 5030 413
+ 6469 5377
= 6551 6552
* 5055 8
* 5055 5
+ 6555 5283
= 6554 6556
all 6557
spec 74 5052 1172
spec 6558 51 6559
spec 6553 6398 6560
subst 6460 6468 6461 6550 6561
subst 6460 6461 6413 6466 6562
refl 6457
law 6564
subst 6459 6451 6413 6563 6565
+ 1 6454
= 6455 6567
= 6453 1
* 51 51
* 51 6398
+ 6570 6571
* 51 5028
+ 6570 6573
= 6574 1
+ 51 6571
+ 51 6573
= 6577 413
spec 56 6398 1172
refl 6576
law 6580
subst 6578 6571 6398 6579 6581
+ 1 6573
= 6574 6583
spec 56 51 1172
refl 6572
law 6586
subst 6584 6570 51 6585 6587
subst 6575 6576 6407 6582 6588
* 51 413
+ 6570 55
= 6590 6591
spec 5858 51 5859
spec 6592 6398 6593
subst 6569 6572 6407 6589 6594
refl 6452
law 6596
subst 6568 6450 6407 6595 6597
subst 6456 6457 6414 6566 6598
* 6409 1
+ 55 5377
= 6600 6601
spec 4557 5052 4558
spec 6602 6407 6603
subst 6412 6452 6414 6599 6604
subst 6412 6414 6401 6449 6605
* 6406 675
* 6409 6389
= 6608 6600
= 6389 1
+ 6398 51
+ 1 5028
= 6426 6612
spec 15 6398 1172
spec 6613 51 6614
s 6398
+ 5028 51
= 1 6617
= 6617 1
+ 6398 0
s 6620
+ 5028 0
s 6622
= 6623 193
add0 6398
law 6625
refl 6621
law 6627
subst 6624 6620 6398 6626 6628
addS 6398 0
law 6630
subst 6619 6621 6616 6629 6631
refl 6611
law 6633
subst 6618 6611 6616 6632 6634
= 6389 193
refl 675
law 6637
subst 6636 70 6398 6522 6638
subst 6610 6616 6611 6635 6639
subst 6610 6611 6407 6615 6640
refl 6607
law 6642
subst 6609 675 6407 6641 6643
* 1 6389
= 6403 6645
= 6402 1
+ 5052 51
spec 6464 51 6465
s 5052
+ 5030 51
= 1 6651
= 6651 1
+ 5052 0
s 6654
+ 5030 0
s 6656
= 6657 193
add0 5052
law 6659
refl 6655
law 6661
subst 6658 6654 5052 6660 6662
addS 5052 0
law 6664
subst 6653 6655 6650 6663 6665
refl 6648
law 6667
subst 6652 6648 6650 6666 6668
= 6402 193
spec 6520 5 6521
refl 680
law 6672
subst 6670 69 5052 6671 6673
subst 6647 6650 6648 6669 6674
subst 6647 6648 6406 6649 6675
refl 681
law 6677
subst 6646 680 6406 6676 6678
subst 6405 6607 6408 6644 6679
subst 6405 6408 6401 6606 6680
subst 6404 681 6401 6681 6678
+ 6400 51
+ 5028 5030
+ 6415 6684
+ 6685 51
= 6686 1
+ 51 6399
+ 6397 6688
+ 6415 413
+ 51 6424
= 6690 6691
* 17 5058
+ 6693 8
+ 6693 1
+ 5 6695
= 6694 6696
all 6697
spec 34 6397 1172
spec 6698 51 6699
spec 6692 6399 6700
+ 6399 51
+ 6397 6702
+ 6684 51
+ 6415 6704
= 6705 6424
= 6704 1
+ 6398 6406
+ 5028 413
= 6709 6441
spec 6433 51 6434
spec 6710 5052 6711
+ 6398 6648
+ 5028 6651
= 6714 6426
refl 6713
law 6716
subst 6715 6648 6406 6649 6717
+ 6684 1
+ 5028 6462
= 6719 6720
+ 5053 5
+ 6722 1
= 6723 6429
all 6724
spec 23 6398 1172
spec 6725 5052 6726
spec 6721 51 6727
subst 6707 6713 6708 6718 6728
subst 6707 6708 6688 6712 6729
refl 6703
law 6731
subst 6706 6702 6688 6730 6732
+ 6685 1
+ 6415 6719
= 6734 6735
+ 6693 5
+ 6737 1
= 6738 6694
all 6739
spec 23 6397 1172
spec 6740 6399 6741
spec 6736 51 6742
subst 6687 6703 6689 6733 6743
subst 6687 6689 6401 6701 6744
s 6400
= 1 6686
+ 6400 0
s 6748
+ 6685 0
s 6750
= 6751 193
add0 6400
law 6753
refl 6749
law 6755
subst 6752 6748 6400 6754 6756
addS 6400 0
law 6758
subst 6687 6749 6746 6757 6759
refl 6683
law 6761
subst 6747 6683 6746 6760 6762
= 6393 193
= 6392 1
* 1 5052
+ 6766 5
+ 1 6767
* 17 6768
* 5 5030
+ 6770 17
+ 5 6771
* 112 6772
= 6773 1
* 17 6767
+ 70 6775
* 112 6771
+ 148 6777
= 6778 1
+ 6398 6775
+ 5028 6777
= 6781 6426
= 6777 1
* 17 6766
+ 6784 69
* 112 6770
+ 6786 626
= 6787 1
+ 6397 69
+ 6415 626
= 6790 6424
refl 6789
law 6792
subst 6791 69 5052 6671 6793
+ 1 626
= 6787 6795
= 6786 1
* 17 5052
* 1 6798
* 5 5746
= 6800 59
= 5746 1
* 5052 17
spec 6536 17 6537
* 69 17
= 5752 5546
refl 6805
law 6807
subst 6806 69 5052 6671 6808
= 1 5752
* 626 1
* 112 70
= 6811 6812
spec 5289 5 5290
spec 6813 17 6814
subst 6810 6805 6798 6815 6808
subst 6802 6805 6803 6809 6816
subst 6802 6803 6396 6804 6817
refl 6799
law 6819
subst 6801 6798 6396 6818 6820
* 6398 5052
spec 6514 5052 6515
* 70 5052
* 148 5030
= 6825 5031
refl 6824
law 6827
subst 6826 70 6398 6522 6828
= 1 6825
spec 6497 5052 6527
subst 6830 6824 6784 6831 6828
subst 6797 6824 6822 6829 6832
subst 6797 6822 6799 6823 6833
subst 6797 6799 6397 6821 6834
refl 6785
law 6836
subst 6796 6784 6397 6835 6837
subst 6788 6789 6413 6794 6838
+ 6770 1
* 112 6840
+ 6786 570
= 6841 6842
spec 5256 6766 5257
spec 6843 5 6844
subst 6783 6785 6413 6839 6845
refl 6780
law 6847
subst 6782 6775 6413 6846 6848
+ 1 6777
= 6778 6850
refl 6776
law 6852
subst 6851 70 6398 6522 6853
subst 6779 6780 6419 6849 6854
spec 5256 1 5257
spec 4401 6767 6856
subst 6774 6776 6419 6855 6857
subst 6774 6419 6400 6436 6858
= 6392 570
= 6391 1
+ 6767 1
+ 6771 5
= 6863 1
+ 6766 13
+ 6770 8
+ 5 6840
= 6866 6867
* 17 5055
+ 6869 8
+ 6869 1
+ 5 6871
= 6870 6872
all 6873
spec 34 6766 1172
spec 6874 1 6875
spec 6868 5 6876
+ 6766 8
+ 6770 18
= 6879 6840
refl 6878
law 6881
subst 6880 8 13 4603 6882
+ 6771 1
+ 6770 25
= 6884 6885
+ 6869 5
+ 6887 1
= 6888 6870
all 6889
spec 23 6766 1172
spec 6890 5 6891
spec 6886 1 6892
subst 6864 6878 6865 6883 6893
subst 6864 6865 6768 6877 6894
= 6391 13
= 6390 1
* 5 6407
* 17 6410
= 6899 1
+ 5 6766
spec 3690 6766 3691
* 5 6398
+ 4385 6903
* 17 5028
+ 4388 6905
= 6906 1
+ 5 6903
+ 17 6905
= 6909 25
= 6905 1
* 64 17
spec 5359 17 5360
* 59 17
* 69 112
= 6915 5546
refl 6914
law 6917
subst 6916 59 64 6490 6918
= 1 6915
spec 84 17 6500
subst 6920 6914 6903 6921 6918
subst 6911 6914 6912 6919 6922
subst 6911 6912 6766 6913 6923
refl 6908
law 6925
subst 6910 6903 6766 6924 6926
+ 1 6905
= 6906 6928
refl 6904
law 6930
subst 6929 4385 5 4411 6931
subst 6907 6908 6901 6927 6932
spec 4418 6398 4419
subst 6900 6904 6901 6933 6934
subst 6900 6901 6767 6902 6935
= 6390 70
refl 676
law 6938
subst 6937 675 6407 6641 6939
subst 6897 6898 6767 6936 6940
refl 677
law 6942
subst 6896 676 6767 6941 6943
subst 6861 6862 6768 6895 6944
refl 678
law 6946
subst 6860 677 6768 6945 6947
subst 6765 6769 6400 6859 6948
refl 679
law 6950
subst 6764 678 6400 6949 6951
subst 6394 6746 6683 6763 6952
subst 6394 6683 6401 6745 6953
subst 6394 6401 681 6682 6954
gen 6955
gen 6956
gen 6957
mp 685 6388 6958
intro 6959
* 1595 5
* 2271 1
s 6962
= 6961 6963
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
= 58 225
imp 6971 89
all 6972
spec 3126 193 1172
spec 417 1 1172
mp 417 6974 6975
= 113 127
imp 6977 89
all 6978
imp 6979 89
imp 817 186
imp 2961 6981
spec 6036 17 6037
spec 6982 112 6983
+ 193 5
= 6985 17
spec 694 5 1172
+ 6 17
= 6988 1
+ 51 13
+ 168 5
= 1 6991
= 6991 1
+ 51 17
+ 6994 5
= 6995 1
+ 51 18
= 6997 413
refl 5889
law 6999
subst 6998 8 13 4603 7000
+ 6994 1
+ 51 25
= 7002 7003
spec 6445 5 6446
spec 7004 1 7005
subst 6996 5889 6990 7001 7006
= 6991 13
= 168 1
+ 5 51
spec 3690 51 3691
+ 17 51
= 1 7012
= 7012 1
+ 5 0
s 7015
+ 17 0
s 7017
= 7018 193
add0 5
law 7020
refl 7016
law 7022
subst 7019 7015 5 7021 7023
addS 5 0
law 7025
subst 7014 7016 6 7024 7026
refl 7010
law 7028
subst 7013 7010 6 7027 7029
subst 7009 7010 4553 7011 7030
refl 7
law 7032
subst 7008 6 4553 7031 7033
subst 6993 6443 6990 7007 7034
subst 6992 7 6990 7035 7033
+ 413 5
spec 6445 1 6446
spec 6444 5 7038
= 6988 42
= 6 1
+ 1 51
spec 15 1 1172
spec 14 51 7043
= 1 7010
= 7010 1
+ 1 0
s 7047
= 7016 193
add0 1
law 7050
refl 7048
law 7052
subst 7049 7047 1 7051 7053
addS 1 0
law 7055
subst 7046 7048 193 7054 7056
refl 7042
law 7058
subst 7045 7042 193 7057 7059
subst 7041 7042 413 7044 7060
refl 6985
law 7062
subst 7040 193 413 7061 7063
subst 6989 7037 6990 7039 7064
subst 6989 6990 7 7036 7065
subst 6989 7 17 1172 7066
mp 6986 6987 7067
intro 7068
mp 696 6984 7069
mp 6980 7070 1172
mp 3712 6976 7071
* 3280 5
s 6311
= 7073 7074
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
* 1595 1
* 1594 1594
* 1594 7083
s 7084
= 7082 7085
imp 7086 89
all 7087
= 413 1594
imp 7089 89
all 7090
imp 7091 89
spec 624 653 1172
= 413 231
imp 7094 89
all 7095
imp 7096 89
imp 561 7097
imp 3895 7098
spec 568 168 1172
spec 7099 225 7100
mp 3891 7101 3926
mp 3173 7102 1172
mp 7092 7093 7103
* 226 871
s 7105
* 7106 5
s 6296
= 7107 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
* 223 17
* 223 3279
* 7116 7117
+ 7118 5
* 3280 7119
= 7120 7074
imp 7121 89
all 7122
imp 7123 89
* 246 1594
* 1609 7125
+ 7126 1
spec 7113 7127 1172
* 1595 7127
* 2271 7126
s 7130
= 7129 7131
spec 7122 7126 1172
= 7120 1
* 1595 7126
+ 7135 7082
* 3280 7118
+ 7137 7073
= 7138 1
+ 7135 7085
* 3279 3279
* 3279 7141
s 7142
+ 7137 7143
= 7144 1
* 770 7126
s 7146
+ 7135 7147
* 2184 7118
s 7149
+ 7137 7150
= 7151 1
+ 1595 770
* 7153 7126
s 7154
+ 3280 2184
* 7156 7118
s 7157
* 1 7118
s 7159
= 7158 7160
= 1 2300
= 2300 1
+ 246 168
* 7164 442
s 7165
+ 223 246
* 7167 479
s 7168
= 7169 1
+ 1594 770
s 7171
= 1 7156
+ 3280 1
+ 3279 1
s 7175
= 7174 7176
spec 11 1594 1172
spec 7177 770 7178
refl 7153
law 7180
subst 7173 7153 7172 7179 7181
= 7169 193
* 7167 1
+ 234 251
= 7184 7185
+ 226 5
* 7187 1
* 226 1
+ 7189 59
= 7188 7190
all 7191
spec 80 246 1172
spec 7192 168 7193
spec 7186 442 7194
refl 7166
law 7196
subst 7183 7165 7171 7195 7197
subst 7170 7172 7153 7182 7198
* 1 479
s 7200
= 2300 7201
+ 246 17
s 7203
= 1 7167
addS 246 17
law 7206
refl 7164
law 7208
subst 7205 7164 7204 7207 7209
= 226 193
+ 223 112
= 1 7212
refl 7203
law 7214
subst 7213 7203 127 1172 7215
refl 223
law 7217
subst 7211 127 7203 7216 7218
subst 4565 7204 7164 7210 7219
refl 2271
law 7221
subst 7202 223 7164 7220 7222
subst 7163 7166 7153 7199 7223
subst 7162 2271 7153 7224 7222
refl 7155
law 7226
subst 7161 7153 2271 7225 7227
+ 7135 7146
s 7229
+ 7137 7149
s 7231
= 7232 193
= 1 7157
* 7156 1
* 3280 1
* 2184 1
+ 7236 7237
= 7235 7238
+ 7106 5
* 7240 1
* 7106 1
+ 7242 59
= 7241 7243
all 7244
spec 80 1595 1172
spec 7245 770 7246
spec 7239 7126 7247
refl 7154
law 7249
subst 7234 7154 7229 7248 7250
refl 7230
law 7252
subst 7233 7229 7154 7251 7253
addS 7135 7146
law 7255
subst 7152 7230 7155 7254 7256
subst 7152 7155 7131 7228 7257
+ 7137 193
= 7144 7259
= 1 7149
= 7149 1
* 168 1609
* 442 7125
* 7263 7264
* 479 7117
* 1 7266
= 7267 7142
* 246 7116
= 1 7269
= 7269 1
* 246 362
* 223 1314
= 7273 234
refl 7272
law 7275
subst 7274 362 442 1172 7276
+ 6770 5028
+ 5052 7278
+ 5 7279
= 1 7273
= 7273 1
+ 5 5052
* 5197 7283
* 4534 5035
= 7285 1
+ 7283 7278
+ 5035 1
+ 17 6462
= 7288 7289
spec 4290 5052 4291
spec 7290 7278 7291
* 51 7283
* 112 7283
+ 7293 7294
* 51 5035
* 127 5035
+ 7296 7297
= 7298 1
+ 7283 7294
+ 5035 7297
= 7301 7288
= 7297 1
+ 5028 6770
+ 1 5053
= 6430 7305
spec 15 5028 1172
spec 7306 6770 7307
* 112 5052
+ 148 7309
* 127 5030
+ 146 7311
= 7312 1
+ 5028 7309
+ 5053 7311
= 7315 6430
= 7311 1
* 5 626
* 17 5023
= 7319 70
refl 7318
law 7321
subst 7320 626 5030 5451 7322
* 5028 17
* 5053 1
* 17 4899
= 7325 7326
spec 6498 112 6499
spec 7327 17 7328
* 148 17
* 146 112
= 7331 5546
refl 7330
law 7333
subst 7332 148 5028 5787 7334
= 1 7331
* 146 1
* 127 70
= 7337 7338
spec 5762 5 5763
spec 7339 17 7340
subst 7336 7330 7309 7341 7334
subst 7317 7330 7324 7335 7342
subst 7317 7324 7318 7329 7343
subst 7317 7318 6770 7323 7344
refl 7314
law 7346
subst 7316 7309 6770 7345 7347
+ 1 7311
= 7312 7349
refl 7310
law 7351
subst 7350 148 5028 5787 7352
subst 7313 7314 7304 7348 7353
* 127 25
+ 146 4899
= 7355 7356
* 225 8
+ 4901 4550
= 7358 7359
all 7360
spec 74 112 1172
spec 7361 5 7362
spec 7357 5052 7363
subst 7303 7310 7304 7354 7364
subst 7303 7304 7278 7308 7365
refl 7300
law 7367
subst 7302 7294 7278 7366 7368
+ 1 7297
= 7298 7370
= 7296 1
* 51 5052
+ 343 7373
+ 1489 5833
= 7375 1
+ 5 7373
+ 17 5833
= 7378 25
spec 56 5052 1172
refl 7377
law 7381
subst 7379 7373 5052 7380 7382
+ 1 5833
= 7375 7384
refl 7374
law 7386
subst 7385 343 5 5847 7387
subst 7376 7377 7283 7383 7388
spec 5854 5052 5860
subst 7372 7374 7283 7389 7390
refl 7295
law 7392
subst 7371 7293 7283 7391 7393
subst 7299 7300 7287 7369 7394
spec 5955 7283 5956
subst 7286 7295 7287 7395 7396
subst 7286 7287 7280 7292 7397
* 5197 362
* 4534 1314
= 7400 5953
= 1314 1
* 6994 5
* 5197 17
= 7404 1
+ 343 69
+ 1489 626
= 7407 1
+ 5 69
+ 17 626
= 7410 25
refl 7409
law 7412
subst 7411 69 5052 6671 7413
= 7407 6795
refl 7406
law 7416
subst 7415 343 5 5847 7417
subst 7408 7409 7283 7414 7418
= 5934 5937
spec 4557 17 4558
spec 7420 5 7421
subst 7405 7406 7283 7419 7422
= 1314 6398
= 246 1
spec 2764 51 2765
= 1 5405
= 5405 1
= 5410 193
add0 17
law 7430
refl 7018
law 7432
subst 7429 7017 17 7431 7433
addS 17 0
law 7435
subst 7428 7018 168 7434 7436
refl 7012
law 7438
subst 7427 7012 168 7437 7439
subst 7425 7012 6994 7426 7440
refl 362
law 7442
subst 7424 168 6994 7441 7443
subst 7402 7403 7283 7423 7444
refl 7399
law 7446
subst 7401 362 7283 7445 7447
* 1 1314
= 7273 7449
subst 7450 246 5197 5423 7276
subst 7282 7399 7284 7448 7451
subst 7282 7284 7280 7398 7452
subst 7281 7272 7280 7453 7276
+ 5 5028
* 6994 7455
+ 17 5053
* 5197 7457
= 7458 1
+ 5052 6770
+ 7455 7460
+ 5030 6869
+ 7457 7462
= 7463 1
+ 5028 7460
+ 5 7465
+ 5053 7462
+ 17 7467
= 7468 25
= 7467 1
+ 5052 7304
+ 5053 6869
+ 5030 7472
= 7473 6462
refl 7471
law 7475
subst 7474 7304 7278 7308 7476
+ 5053 6462
+ 5030 6430
= 7478 7479
+ 5168 8
+ 5168 1
+ 5 7482
= 7481 7483
all 7484
spec 34 5028 1172
spec 7485 5052 7486
spec 7480 6770 7487
subst 7470 7471 7279 7477 7488
refl 7466
law 7490
subst 7469 7465 7279 7489 7491
+ 7457 1
+ 17 6430
= 7493 7494
spec 4290 5028 4291
spec 7495 7460 7496
subst 7464 7466 7280 7492 7497
* 51 7455
* 17 7455
+ 7499 7500
* 51 7457
* 112 7457
+ 7502 7503
= 7504 1
+ 7455 7500
+ 7457 7503
= 7507 7493
= 7503 1
+ 69 6905
* 112 5053
+ 626 7511
= 7512 1
+ 5052 6905
+ 5030 7511
= 7515 6462
= 7511 1
* 5052 112
spec 6536 112 6537
* 626 127
= 7520 4891
refl 6915
law 7522
subst 7521 69 5052 6671 7523
= 1 7520
spec 6813 112 6814
subst 7525 6915 6905 7526 7523
subst 7517 6915 7518 7524 7527
subst 7517 7518 6770 7519 7528
refl 7514
law 7530
subst 7516 6905 6770 7529 7531
+ 1 7511
= 7512 7533
refl 7510
law 7535
subst 7534 69 5052 6671 7536
subst 7513 7514 7460 7532 7537
* 112 25
+ 626 570
= 7539 7540
spec 5256 5 5257
spec 7541 5028 7542
subst 7509 7510 7460 7538 7543
refl 7506
law 7545
subst 7508 7500 7460 7544 7546
+ 1 7503
= 7504 7548
= 7502 1
+ 343 6573
* 51 5053
+ 1489 7552
= 7553 1
+ 5 6573
+ 17 7552
= 7556 25
spec 56 5028 1172
refl 7555
law 7559
subst 7557 6573 5028 7558 7560
+ 1 7552
= 7553 7562
refl 7551
law 7564
subst 7563 343 5 5847 7565
subst 7554 7555 7455 7561 7566
spec 5854 5028 5860
subst 7550 7551 7455 7567 7568
refl 7501
law 7570
subst 7549 7499 7455 7569 7571
subst 7505 7506 7461 7547 7572
spec 7420 7455 7421
subst 7459 7501 7461 7573 7574
subst 7459 7461 7280 7498 7575
* 6994 1609
* 5197 7116
= 7578 5934
= 7116 1
* 5197 5
* 4534 17
= 7582 1
+ 343 148
+ 1489 146
= 7585 1
+ 5 148
+ 17 146
= 7588 25
refl 7587
law 7590
subst 7589 148 5028 5787 7591
+ 1 146
= 7585 7593
refl 7584
law 7595
subst 7594 343 5 5847 7596
subst 7586 7587 7455 7592 7597
spec 5955 5 5956
subst 7583 7584 7455 7598 7599
= 7116 6398
refl 1609
law 7602
subst 7601 246 5197 5423 7603
subst 7580 7581 7455 7600 7604
refl 7577
law 7606
subst 7579 1609 7455 7605 7607
* 1 7116
= 7269 7609
refl 7263
law 7611
subst 7610 168 6994 7441 7612
subst 7271 7577 7456 7608 7613
subst 7271 7456 7280 7576 7614
subst 7271 7280 7272 7454 7615
subst 7271 7272 1594 7277 7616
subst 7270 7263 1594 7617 7612
* 3279 1
= 7619 7142
= 1 7266
= 7266 1
* 442 246
* 7623 1594
* 479 223
* 7625 3279
* 1 3279
= 7626 7627
* 479 1
= 7629 7200
spec 66 442 1172
spec 7630 246 7631
refl 7624
law 7633
subst 7628 7623 1594 7632 7634
= 1 7626
* 7625 1
* 479 234
= 7637 7638
* 871 5
* 7640 1
* 871 59
= 7641 7642
all 7643
spec 86 442 1172
spec 7644 246 7645
spec 7639 1594 7646
subst 7636 7624 7264 7647 7634
subst 7622 7624 7083 7635 7648
refl 7264
law 7650
subst 7621 7264 7083 7649 7651
refl 7084
law 7653
subst 7620 7083 7264 7652 7654
subst 7268 1594 7263 7618 7655
* 7116 1
* 2184 7657
* 7269 7629
= 7658 7659
* 2230 59
* 871 1
* 231 7662
= 7661 7663
all 7664
* 226 17
* 7666 59
* 487 70
= 7667 7668
all 7669
all 7670
spec 632 168 1172
spec 7671 442 7672
spec 7665 1609 7673
spec 7660 7125 7674
subst 7262 7265 7084 7656 7675
refl 7146
law 7677
subst 7261 7146 7084 7676 7678
refl 7140
law 7680
subst 7260 7084 7146 7679 7681
subst 7145 7148 7131 7258 7682
+ 7137 1
= 7138 7684
refl 7136
law 7686
subst 7685 7082 7085 1172 7687
subst 7139 7140 7131 7683 7688
+ 7118 1
* 3280 7690
+ 7137 7236
= 7691 7692
* 7106 8
+ 7107 7242
= 7694 7695
all 7696
spec 74 1595 1172
spec 7697 7126 7698
spec 7693 1 7699
subst 7134 7136 7131 7689 7700
mp 7132 7133 7701
intro 7702
mp 7124 7128 7703
intro 7704
mp 7115 1172 7705
intro 7706
gen 7707
mp 7088 7104 7708
intro 7709
dne 7710
mp 7081 1172 7711
intro 7712
gen 7713
mp 6973 7072 7714
intro 7715
dne 7716
mp 6970 1172 7717
intro 7718
gen 7719
mp 218 1172 7720
intro 7721
dne 7722
intro 7723
intro 7724
intro 7725
intro 7726
gen 7727
gen 7728
gen 7729
gen 7730
mp 674 6960 7731
intro 7732
* 5023 69
= 7734 1
* 112 83
* 112 69
* 127 7737
= 7738 1
* 112 5358
* 146 148
= 1 7741
spec 7339 70 7340
refl 628
law 7744
subst 7742 628 7740 7743 7745
= 7738 4899
= 7737 1
* 17 148
= 1 7749
= 7749 1
= 7749 70
refl 5358
law 7753
subst 7752 70 6398 6522 7754
subst 7751 6903 6766 6924 7755
subst 7750 5358 6766 7756 7754
* 17 64
= 7309 1
* 1 69
= 7318 59
refl 7760
law 7762
subst 7761 69 5052 6671 7763
* 6398 5
spec 6514 5 6515
* 70 5
= 7330 6398
refl 7767
law 7769
subst 7768 70 6398 6522 7770
= 1 7330
spec 6497 5 6527
subst 7772 7767 7758 7773 7770
subst 7759 7767 7765 7771 7774
subst 7759 7765 7760 7766 7775
subst 7759 7760 6766 7764 7776
= 7737 570
refl 83
law 7779
subst 7778 59 64 6490 7780
subst 7748 7758 6766 7777 7781
subst 7748 6766 5358 7757 7782
refl 7736
law 7784
subst 7747 83 5358 7783 7785
subst 7739 7740 628 7746 7786
spec 5761 59 5764
subst 7735 7736 628 7787 7788
gen 7789
gen 7790
gen 7791
gen 7792
mp 633 7733 7793
intro 7794
spec 615 1 1172
mp 561 7796 1172
* 17 6395
s 7798
= 514 7799
imp 7800 89
all 7801
imp 7802 89
s 59
* 6 7804
= 7805 619
spec 7801 7804 1172
s 64
* 193 7808
* 1 1
* 1 7810
s 7811
= 7809 7812
subst 1869 5 193 1172 1871
* 6 5
s 7815
* 1853 7816
= 7817 1
+ 7810 7811
+ 7810 7819
+ 7810 7820
+ 1 7821
+ 1 7822
+ 1 7823
+ 51 7824
+ 51 7825
* 193 193
* 193 7827
s 7828
* 6 6
* 6 7830
s 7831
= 1 7832
= 7832 1
+ 7825 51
+ 617 618
+ 617 7836
+ 617 7837
+ 5 7838
+ 5 7839
+ 5 7840
+ 51 7841
+ 7842 51
= 7843 1
+ 7824 51
+ 51 7845
+ 7841 51
+ 51 7847
= 7848 413
= 7847 1
+ 51 7823
+ 1 7851
spec 5890 7823 5892
+ 7823 51
+ 1 7854
+ 7840 51
+ 5 7856
= 7857 8
= 7856 1
+ 51 7822
+ 1 7860
spec 5890 7822 5892
+ 7822 51
+ 1 7863
+ 7839 51
+ 5 7865
= 7866 8
= 7865 1
+ 51 7821
+ 1 7869
spec 5890 7821 5892
+ 7821 51
+ 1 7872
+ 7838 51
+ 5 7874
= 7875 8
= 7874 1
+ 51 7820
+ 7810 7878
+ 617 413
+ 617 1
+ 51 7881
= 7880 7882
+ 6395 8
+ 6395 1
+ 5 7885
= 7884 7886
all 7887
spec 34 7810 1172
spec 7888 51 7889
spec 7883 7820 7890
+ 7820 51
+ 7810 7892
+ 7837 51
+ 617 7894
= 7895 7881
= 7894 1
+ 51 7819
+ 7810 7898
spec 7883 7819 7890
+ 7819 51
+ 7810 7901
+ 7836 51
+ 617 7903
= 7904 7881
= 7903 1
+ 51 7811
+ 7810 7907
spec 7883 7811 7890
+ 7811 51
+ 7810 7910
+ 618 51
+ 617 7912
= 7913 7881
+ 618 1
+ 1 618
= 7915 7916
spec 15 7811 1172
spec 7917 51 7918
refl 7911
law 7920
subst 7914 7910 7907 7919 7921
+ 7836 1
+ 617 7915
= 7923 7924
+ 6395 5
+ 7926 1
= 7927 7884
all 7928
spec 23 7810 1172
spec 7929 7811 7930
spec 7925 51 7931
subst 7906 7911 7908 7922 7932
subst 7906 7908 7898 7909 7933
refl 7902
law 7935
subst 7905 7901 7898 7934 7936
+ 7837 1
+ 617 7923
= 7938 7939
spec 7929 7819 7930
spec 7940 51 7941
subst 7897 7902 7899 7937 7942
subst 7897 7899 7878 7900 7943
refl 7893
law 7945
subst 7896 7892 7878 7944 7946
+ 7838 1
+ 617 7938
= 7948 7949
spec 7929 7820 7930
spec 7950 51 7951
subst 7877 7893 7879 7947 7952
subst 7877 7879 7869 7891 7953
refl 7873
law 7955
subst 7876 7872 7869 7954 7956
+ 7839 1
+ 5 7948
= 7958 7959
spec 22 7821 4333
spec 7960 51 7961
subst 7868 7873 7870 7957 7962
subst 7868 7870 7860 7871 7963
refl 7864
law 7965
subst 7867 7863 7860 7964 7966
+ 7840 1
+ 5 7958
= 7968 7969
spec 22 7822 4333
spec 7970 51 7971
subst 7859 7864 7861 7967 7972
subst 7859 7861 7851 7862 7973
refl 7855
law 7975
subst 7858 7854 7851 7974 7976
+ 7841 1
+ 5 7968
= 7978 7979
spec 22 7823 4333
spec 7980 51 7981
subst 7850 7855 7852 7977 7982
subst 7850 7852 7825 7853 7983
refl 7846
law 7985
subst 7849 7845 7825 7984 7986
+ 7842 1
+ 51 7978
= 7988 7989
spec 6445 7824 6446
spec 7990 51 7991
subst 7844 7846 7826 7987 7992
s 7825
= 1 7843
+ 7825 0
s 7996
+ 7842 0
s 7998
= 7999 193
add0 7825
law 8001
refl 7997
law 8003
subst 8000 7996 7825 8002 8004
addS 7825 0
law 8006
subst 7844 7997 7994 8005 8007
refl 7835
law 8009
subst 7995 7835 7994 8008 8010
= 7832 193
= 7831 1
+ 1 7810
+ 1 8014
+ 51 8015
* 413 8016
+ 5 617
+ 5 8018
+ 51 8019
* 4553 8020
= 8021 1
+ 1 7820
+ 8016 8023
+ 5 7837
+ 8020 8025
= 8026 1
+ 8015 8023
+ 51 8028
+ 8019 8025
+ 51 8030
= 8031 413
= 8030 1
+ 8014 8023
+ 1 8034
+ 8018 8025
+ 5 8036
= 8037 8
= 8036 1
+ 7810 8023
+ 1 8040
+ 617 8025
+ 5 8042
= 8043 8
+ 617 8
+ 5 7881
= 8045 8046
spec 7888 1 7889
spec 8047 7820 8048
refl 8041
law 8050
subst 8044 8040 7822 8049 8051
+ 8018 1
= 8053 8046
spec 22 7810 4333
spec 8054 8023 8055
subst 8039 8041 7823 8052 8056
refl 8035
law 8058
subst 8038 8034 7823 8057 8059
+ 8019 1
+ 5 8053
= 8061 8062
spec 22 8014 4333
spec 8063 8023 8064
subst 8033 8035 7824 8060 8065
refl 8029
law 8067
subst 8032 8028 7824 8066 8068
+ 8020 1
+ 51 8061
= 8070 8071
spec 6445 8015 6446
spec 8072 8023 8073
subst 8027 8029 7825 8069 8074
* 51 8016
* 1 8016
+ 8076 8077
* 51 8020
* 5 8020
+ 8079 8080
= 8081 1
+ 8016 8077
+ 8020 8080
= 8084 8070
= 8080 1
* 1 8015
+ 52 8087
* 5 8019
+ 4385 8089
= 8090 1
+ 1 8087
+ 5 8089
= 8093 8
= 8089 1
* 1 8014
+ 7810 8096
* 5 8018
+ 617 8098
= 8099 7881
* 5 8
+ 617 59
= 8101 8102
spec 73 1 4439
spec 8103 7810 8104
refl 8097
law 8106
subst 8100 8096 7819 8105 8107
spec 8103 8014 8104
subst 8095 8097 7820 8108 8109
refl 8092
law 8111
subst 8094 8087 7820 8110 8112
+ 1 8089
= 8090 8114
refl 8088
law 8116
subst 8115 52 1 4447 8117
subst 8091 8092 8023 8113 8118
spec 4454 8015 4455
subst 8086 8088 8023 8119 8120
refl 8083
law 8122
subst 8085 8077 8023 8121 8123
+ 1 8080
= 8081 8125
= 8079 1
* 51 8015
+ 6570 8128
* 51 8019
+ 6570 8130
= 8131 1
+ 51 8128
+ 51 8130
= 8134 413
= 8130 1
* 51 8014
+ 55 8137
* 51 8018
+ 343 8139
= 8140 1
+ 1 8137
+ 5 8139
= 8143 8
= 8139 1
* 51 7810
+ 55 8146
* 51 617
+ 343 8148
= 8149 1
+ 1 8146
+ 5 8148
= 8152 8
spec 56 7810 1172
refl 8151
law 8155
subst 8153 8146 7810 8154 8156
+ 1 8148
= 8149 8158
refl 8147
law 8160
subst 8159 55 1 4958 8161
subst 8150 8151 8014 8157 8162
spec 5858 1 5859
spec 5857 7810 8164
subst 8145 8147 8014 8163 8165
refl 8142
law 8167
subst 8144 8137 8014 8166 8168
+ 1 8139
= 8140 8170
refl 8138
law 8172
subst 8171 55 1 4958 8173
subst 8141 8142 8015 8169 8174
spec 5857 8014 8164
subst 8136 8138 8015 8175 8176
refl 8133
law 8178
subst 8135 8128 8015 8177 8179
+ 1 8130
= 8131 8181
refl 8129
law 8183
subst 8182 6570 51 6585 8184
subst 8132 8133 8016 8180 8185
spec 6592 8015 6593
subst 8127 8129 8016 8186 8187
refl 8078
law 8189
subst 8126 8076 8016 8188 8190
subst 8082 8083 8024 8124 8191
spec 4557 1 4558
spec 4556 8016 8193
subst 8022 8078 8024 8192 8194
subst 8022 8024 7825 8075 8195
* 413 7827
* 4553 7830
= 8198 4554
= 7830 1
* 413 413
* 4553 4553
= 8202 1
+ 413 8014
spec 6444 8014 7038
* 1 413
+ 6590 8206
* 51 4553
* 5 4553
+ 8208 8209
= 8210 1
+ 413 8206
+ 4553 8209
= 8213 6443
= 8209 1
+ 52 7810
+ 4385 617
+ 1 617
= 8217 8218
refl 8216
law 8220
subst 8219 52 1 4447 8221
spec 4454 1 4455
subst 8215 8216 8014 8222 8223
refl 8212
law 8225
subst 8214 8206 8014 8224 8226
+ 1 8209
= 8210 8228
= 8208 1
+ 6570 343
= 8231 1
+ 51 55
+ 51 343
= 8234 413
refl 8233
law 8236
subst 8235 55 1 4958 8237
+ 1 343
= 8231 8239
refl 6591
law 8241
subst 8240 6570 51 6585 8242
subst 8232 8233 413 8238 8243
spec 6592 1 6593
subst 8230 6591 413 8244 8245
refl 8207
law 8247
subst 8229 6590 413 8246 8248
subst 8211 8212 8204 8227 8249
spec 4556 413 8193
subst 8203 8207 8204 8250 8251
subst 8203 8204 8016 8205 8252
* 413 193
* 4553 6
= 8255 4554
refl 8254
law 8257
subst 8256 193 413 7061 8258
* 1 6
= 7830 8260
refl 7827
law 8262
subst 8261 193 413 7061 8263
subst 8200 8254 8201 8259 8264
subst 8200 8201 8016 8253 8265
refl 8197
law 8267
subst 8199 7827 8016 8266 8268
* 1 7830
= 7831 8270
refl 7828
law 8272
subst 8271 193 413 7061 8273
subst 8013 8197 8017 8269 8274
subst 8013 8017 7825 8196 8275
refl 7829
law 8277
subst 8012 7828 7825 8276 8278
subst 7834 7994 7835 8011 8279
subst 7834 7835 7826 7993 8280
subst 7833 7829 7826 8281 8278
+ 51 413
+ 51 8014
* 8283 8284
+ 51 4553
+ 51 8018
* 8286 8287
= 8288 1
+ 1 8023
+ 51 8290
+ 8284 8291
+ 5 8025
+ 51 8293
+ 8287 8294
= 8295 1
+ 8014 8291
+ 51 8297
+ 8018 8294
+ 51 8299
= 8300 413
= 8299 1
+ 7810 8291
+ 1 8303
+ 617 8294
+ 5 8305
= 8306 8
= 8305 1
+ 7810 8290
+ 51 8309
+ 617 8293
+ 51 8311
= 8312 413
= 8311 1
spec 8047 8023 8048
subst 8314 8041 7823 8052 8315
refl 8310
law 8317
subst 8313 8309 7823 8316 8318
spec 7883 8290 7890
subst 8308 8310 7851 8319 8320
refl 8304
law 8322
subst 8307 8303 7851 8321 8323
spec 8054 8291 8055
subst 8302 8304 7852 8324 8325
subst 8302 7852 7825 7853 8326
refl 8298
law 8328
subst 8301 8297 7825 8327 8329
+ 8287 1
+ 51 8053
= 8331 8332
spec 6445 8014 6446
spec 8333 8291 8334
subst 8296 8298 7826 8330 8335
* 51 8284
* 413 8284
+ 8337 8338
* 51 8287
* 4553 8287
+ 8340 8341
= 8342 1
+ 8284 8338
+ 8287 8341
= 8345 8331
= 8341 1
+ 1 7819
+ 8284 8348
+ 5 7836
+ 8287 8350
= 8351 1
+ 8014 8348
+ 51 8353
+ 8018 8350
+ 51 8355
= 8356 413
= 8355 1
+ 7810 8348
+ 1 8359
+ 617 8350
+ 5 8361
= 8362 8
spec 8047 7819 8048
refl 8360
law 8365
subst 8363 8359 8023 8364 8366
spec 8054 8348 8055
subst 8358 8360 8290 8367 8368
refl 8354
law 8370
subst 8357 8353 8290 8369 8371
spec 8333 8348 8334
subst 8352 8354 8291 8372 8373
* 1 8284
+ 8337 8375
* 5 8287
+ 8340 8377
= 8378 1
+ 8284 8375
+ 8287 8377
= 8381 8331
= 8377 1
+ 52 8096
+ 4385 8098
= 8385 1
+ 1 8096
+ 5 8098
= 8388 8
refl 8387
law 8390
subst 8389 8096 7819 8105 8391
+ 1 8098
= 8385 8393
refl 8384
law 8395
subst 8394 52 1 4447 8396
subst 8386 8387 8348 8392 8397
spec 4454 8014 4455
subst 8383 8384 8348 8398 8399
refl 8380
law 8401
subst 8382 8375 8348 8400 8402
+ 1 8377
= 8378 8404
= 8340 1
+ 6570 8137
+ 6570 8139
= 8408 1
+ 51 8137
+ 51 8139
= 8411 413
refl 8410
law 8413
subst 8412 8137 8014 8166 8414
= 8408 8170
refl 8407
law 8417
subst 8416 6570 51 6585 8418
subst 8409 8410 8284 8415 8419
spec 6592 8014 6593
subst 8406 8407 8284 8420 8421
refl 8376
law 8423
subst 8405 8337 8284 8422 8424
subst 8379 8380 8349 8403 8425
spec 4556 8284 8193
subst 8347 8376 8349 8426 8427
subst 8347 8349 8291 8374 8428
refl 8344
law 8430
subst 8346 8338 8291 8429 8431
+ 1 8341
= 8342 8433
refl 8339
law 8435
subst 8434 8337 8284 8422 8436
subst 8343 8344 8292 8432 8437
* 8286 1
+ 55 4554
= 8439 8440
spec 4557 413 4558
spec 8441 8284 8442
subst 8289 8339 8292 8438 8443
subst 8289 8292 7826 8336 8444
* 193 1
s 8446
* 8283 8447
* 8286 7816
= 8449 8439
= 7816 1
+ 8014 51
+ 8018 51
= 8453 1
+ 51 7810
+ 1 8455
spec 5890 7810 5892
+ 7810 51
+ 1 8458
+ 617 51
+ 5 8460
= 8461 8
= 7881 8218
spec 15 7810 1172
spec 8463 51 8464
refl 8459
law 8466
subst 8462 8458 8455 8465 8467
spec 8054 51 8055
subst 8454 8459 8456 8468 8469
subst 8454 8456 8284 8457 8470
s 8014
= 1 8453
+ 8014 0
s 8474
+ 8018 0
s 8476
= 8477 193
add0 8014
law 8479
refl 8475
law 8481
subst 8478 8474 8014 8480 8482
addS 8014 0
law 8484
subst 8454 8475 8472 8483 8485
refl 8452
law 8487
subst 8473 8452 8472 8486 8488
= 7816 193
= 7815 1
* 413 1
* 4553 5
= 8493 1
+ 55 7810
+ 343 617
= 8496 8218
refl 8495
law 8498
subst 8497 55 1 4958 8499
spec 4556 1 8193
subst 8494 8495 8014 8500 8501
= 7815 64
refl 8446
law 8504
subst 8503 193 413 7061 8505
subst 8491 8492 8014 8502 8506
refl 8447
law 8508
subst 8490 8446 8014 8507 8509
subst 8451 8472 8452 8489 8510
subst 8451 8452 8284 8471 8511
refl 8448
law 8513
subst 8450 8447 8284 8512 8514
* 1 7816
= 7817 8516
s 193
= 1853 1
+ 413 51
+ 4553 51
= 8521 1
+ 51 7042
+ 51 7010
= 8524 413
refl 8523
law 8526
subst 8525 7042 413 7044 8527
spec 6444 51 7038
subst 8522 8523 8283 8528 8529
s 413
= 1 8521
+ 413 0
s 8533
+ 4553 0
s 8535
= 8536 193
add0 413
law 8538
refl 8534
law 8540
subst 8537 8533 413 8539 8541
addS 413 0
law 8543
subst 8522 8534 8531 8542 8544
refl 8520
law 8546
subst 8532 8520 8531 8545 8547
= 1853 193
refl 8518
law 8550
subst 8549 193 413 7061 8551
subst 8519 8531 8520 8548 8552
subst 8519 8520 8283 8530 8553
* 8518 8447
refl 8555
law 8556
subst 8517 8518 8283 8554 8557
subst 7818 8448 8285 8515 8558
subst 7818 8285 7826 8445 8559
subst 7818 7826 7829 8282 8560
subst 7813 193 5 7814 8561
mp 7806 7807 8562
intro 8563
mp 7803 1172 8564
intro 8565
gen 8566
mp 196 7797 8567
intro 8568
dne 8569
intro 8570
gen 8571
mp 625 7795 8572
intro 8573
spec 198 1 1172
= 0 1
imp 8576 89
imp 561 8577
spec 189 0 1172
spec 8578 1 8579
mp 561 8580 1172
subst 6290 1 0 1172 6292
mp 8576 8581 8582
intro 8583
mp 192 8575 8584
intro 8585
gen 8586
mp 616 8574 8587
intro 8588
= 8 246
imp 8590 89
all 8591
imp 8592 89
imp 8593 600
imp 561 8594
all 8595
imp 8596 604
imp 8597 89
imp 8598 89
imp 561 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
imp 612 8604
all 8605
= 8 0
imp 8607 89
all 8608
imp 8609 89
imp 8610 600
imp 561 8611
all 8612
imp 8613 200
imp 8614 89
imp 8615 89
imp 561 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
ind 612
= 59 168
imp 8623 89
all 8624
imp 8625 89
imp 8610 8626
imp 561 8627
all 8628
imp 102 89
imp 8629 8630
imp 8631 89
imp 8632 89
imp 417 8633
imp 8634 89
spec 8619 193 1172
mp 417 1172 6975
= 413 0
imp 8638 89
all 8639
imp 8640 89
spec 181 0 1172
imp 108 561
imp 557 8643
all 8644
spec 125 51 1172
spec 8645 1 8646
spec 8644 0 8647
mp 561 8648 1172
mp 8610 8649 1172
mp 8641 8642 8650
intro 8651
dne 8652
intro 8653
intro 8654
gen 8655
mp 8629 1172 8656
mp 102 8657 3656
intro 8658
mp 8632 8637 8659
intro 8660
mp 8635 8636 8661
intro 8662
mp 8621 8622 8663
= 8 223
imp 8665 89
all 8666
imp 8667 89
imp 8668 600
imp 561 8669
all 8670
imp 817 89
imp 8671 8672
imp 8673 89
imp 8674 89
imp 561 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
* 5 168
= 413 8681
imp 8682 89
all 8683
imp 8684 89
* 17 246
= 59 8686
imp 8687 89
all 8688
imp 8689 89
imp 8593 8690
imp 561 8691
all 8692
= 113 8681
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
imp 8693 8698
imp 8699 89
imp 8700 89
imp 8685 8701
imp 8702 89
spec 8678 8260 1172
= 413 168
imp 8705 89
all 8706
imp 8707 89
spec 568 1 1172
spec 567 6 8709
mp 561 8710 1172
spec 417 5 1172
mp 8708 8711 8712
mp 8685 1172 8713
= 1 168
imp 8715 89
= 70 112
imp 8717 89
all 8718
imp 8719 89
= 70 148
imp 8721 89
all 8722
imp 8723 89
imp 8720 8724
spec 581 1 1172
spec 580 5 8726
spec 8725 168 8727
imp 641 689
imp 561 8729
spec 8730 1 1172
mp 561 8731 1172
spec 583 17 6274
spec 209 168 6272
mp 8593 8734 1172
mp 8716 8735 1172
mp 263 8733 8736
mp 596 8732 8737
mp 600 8728 8738
mp 8690 1172 8739
intro 8740
= 64 8681
spec 8688 5 1172
= 6398 8686
subst 6290 1 168 1172 6292
* 1 246
= 251 8746
spec 66 168 1172
spec 8747 5 8748
subst 8744 168 1 8745 8749
mp 8742 8743 8750
intro 8751
mp 8690 1172 8752
intro 8753
mp 8716 8741 8754
intro 8755
dne 8756
intro 8757
intro 8758
gen 8759
mp 8693 1172 8760
= 8 8681
imp 8762 89
all 8763
imp 8764 89
spec 2756 1 2757
spec 3836 8260 8766
mp 121 8767 1172
spec 591 1 1172
spec 590 6 8769
mp 8708 8770 8712
mp 8765 8768 8771
mp 8697 8761 8772
intro 8773
mp 8700 8714 8774
intro 8775
mp 8703 8704 8776
intro 8777
intro 8778
mp 121 1172 1172
intro 8780
intro 8781
mp 605 1172 8782
intro 8783
dne 8784
mp 121 8779 8785
intro 8786
mp 603 1172 1172
intro 8788
intro 8789
mp 605 1172 8790
intro 8791
dne 8792
mp 603 8787 8793
intro 8794
mp 606 1172 1172
intro 8796
intro 8797
mp 608 1172 8798
intro 8799
dne 8800
mp 606 8795 8801
intro 8802
mp 608 1172 2939
intro 8804
dne 8805
mp 561 8803 8806
intro 8807
mp 609 8808 1172
mp 8680 1172 8809
intro 8810
gen 8811
mp 611 1172 8812
intro 8813
dne 8814
intro 8815
gen 8816
mp 8606 8664 8817
gen 8818
mp 614 8589 8819
intro 8820
+ 4388 1
= 8822 69
imp 8823 89
all 8824
imp 8825 89
= 25 4388
imp 8827 89
all 8828
imp 8829 89
= 113 5242
imp 8831 89
all 8832
imp 8833 89
+ 5242 1
= 8835 5
imp 8836 89
all 8837
imp 8838 89
imp 8839 121
imp 8834 8840
spec 3837 4385 3838
spec 8841 59 8842
= 5 4385
imp 1831 121
spec 110 5 1172
spec 8845 4385 8846
= 1 4388
refl 4385
law 8849
subst 8848 4385 5 4411 8850
mp 8844 8847 8851
mp 8830 8843 8852
= 8835 148
imp 8854 89
all 8855
imp 8856 89
imp 561 8857
imp 6081 8858
= 147 5253
imp 8860 89
all 8861
imp 8862 89
imp 108 8863
imp 3887 8864
all 8865
= 2474 112
imp 8867 89
all 8868
imp 8869 89
* 225 17
+ 8871 1
= 8872 148
imp 8873 89
all 8874
imp 8875 89
imp 108 8876
imp 8870 8877
all 8878
all 8879
spec 157 5 1172
spec 8880 5 8881
spec 8866 51 8882
spec 8859 1 8883
mp 2974 8884 2976
mp 561 8885 1172
mp 8826 8853 8886
intro 8887
gen 8888
gen 8889
mp 592 8821 8890
intro 8891
+ 7012 1
= 8893 7010
imp 8894 89
all 8895
imp 8896 89
= 5120 18
imp 8898 89
all 8899
imp 8900 89
imp 8901 3834
all 8902
spec 166 5 1172
spec 8903 1 8904
spec 164 51 8905
= 169 7010
imp 8907 89
all 8908
imp 8909 89
= 8893 168
imp 8911 89
all 8912
imp 8913 89
+ 5405 1
= 8915 246
imp 8916 89
all 8917
imp 8918 89
= 8915 5
imp 8920 89
all 8921
imp 8922 89
imp 1580 8923
imp 8919 8924
+ 4566 1
= 8926 17
imp 8927 89
all 8928
imp 8929 89
= 8926 5
imp 8931 89
all 8932
imp 8933 89
imp 108 8934
imp 8930 8935
all 8936
spec 125 7010 1172
spec 8937 6 8938
spec 8925 7042 8939
= 7010 6
imp 7014 8923
spec 110 7010 1172
spec 8942 6 8943
refl 6
law 8945
subst 8715 6 4553 7031 8946
subst 7014 4553 6 8947 7011
mp 8941 8944 8948
mp 8914 8940 8949
= 7 7010
imp 8951 89
all 8952
imp 8953 89
= 385 168
imp 8955 89
all 8956
imp 8957 89
imp 186 1580
imp 8958 8959
spec 3037 193 3038
spec 8960 7042 8961
mp 173 8962 1172
= 193 7042
imp 7041 186
spec 110 193 1172
spec 8965 7042 8966
subst 7045 7042 413 7044 7059
subst 7041 413 7042 8968 7061
mp 8964 8967 8969
mp 8954 8963 8970
mp 8910 8950 8971
mp 8897 8906 8972
intro 8973
gen 8974
gen 8975
mp 585 8892 8976
intro 8977
= 4899 626
imp 8979 89
all 8980
imp 8981 89
* 112 64
= 8983 69
spec 8980 64 1172
* 127 5052
= 8986 1
* 570 5
* 5253 17
= 8989 6398
refl 8988
law 8991
subst 8990 570 17 1172 8992
= 1 8989
spec 5762 1 5763
spec 5288 5 8995
subst 8994 8988 8983 8996 8992
subst 8987 8988 69 8993 8997
mp 8984 8985 8998
intro 8999
mp 8982 1172 9000
intro 9001
gen 9002
mp 573 1172 9003
intro 9004
dne 9005
intro 9006
gen 9007
gen 9008
gen 9009
mp 582 8978 9010
intro 9011
+ 6570 1
= 9013 69
imp 9014 89
all 9015
imp 9016 89
= 413 6570
imp 9018 89
all 9019
imp 9020 89
= 9013 5
imp 9022 89
all 9023
imp 9024 89
imp 9025 561
imp 9021 9026
spec 8645 6570 8646
spec 9027 59 9028
= 51 6570
= 51 1
imp 9031 561
spec 110 51 1172
spec 9032 6570 9033
= 1 6570
refl 6570
law 9036
subst 9035 6570 51 6585 9037
mp 9030 9034 9038
mp 9021 9029 9039
= 9013 148
imp 9041 89
all 9042
imp 9043 89
imp 561 9044
imp 751 9045
= 3906 5253
imp 9047 89
all 9048
imp 9049 89
imp 108 9050
imp 637 9051
all 9052
spec 3921 5 3922
spec 9053 51 9054
spec 9046 1 9055
mp 557 9056 1172
mp 561 9057 1172
mp 9017 9040 9058
intro 9059
intro 9060
gen 9061
gen 9062
mp 569 9012 9063
intro 9064
= 224 997
imp 9066 89
all 9067
imp 9068 89
+ 1002 127
= 17 9070
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
imp 9069 9075
imp 9076 89
imp 9077 89
imp 991 9078
imp 9079 89
imp 9080 89
imp 357 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
imp 1046 104
imp 9089 9090
all 9091
all 9092
imp 552 9093
all 9094
= 224 344
imp 9096 89
all 9097
imp 9098 89
+ 349 127
= 17 9100
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
imp 9099 9105
imp 9106 89
imp 9107 89
imp 384 9108
imp 9109 89
imp 9110 89
imp 357 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
imp 409 104
imp 9119 9120
all 9121
all 9122
ind 552
spec 411 1 1172
mp 409 9125 1172
subst 6290 1 51 9126 6292
spec 411 5 1172
mp 9119 9128 1172
subst 1831 51 1 9127 9129
intro 9130
intro 9131
gen 9132
gen 9133
mp 9123 9124 9134
= 17 251
imp 9136 89
imp 1210 9137
imp 9138 89
imp 9139 89
all 9140
imp 2791 381
all 9142
all 9143
= 385 2774
imp 9145 89
all 9146
imp 9147 89
+ 2779 112
= 17 9149
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
imp 9148 9154
imp 9155 89
imp 9156 89
imp 9144 9157
imp 9158 89
imp 9159 89
imp 357 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
= 5 234
imp 9169 89
imp 9168 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 1106 9175
spec 523 17 1172
spec 9176 5 9177
mp 9089 9178 1172
= 17 234
imp 9180 89
imp 9168 9181
imp 9182 89
imp 9183 89
all 9184
imp 1629 381
all 9186
all 9187
* 1047 5
s 9189
= 385 9190
imp 9191 89
all 9192
imp 9193 89
* 1 9190
+ 9195 112
= 17 9196
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
imp 9194 9201
imp 9202 89
imp 9203 89
imp 9188 9204
imp 9205 89
imp 9206 89
imp 357 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
= 5 7189
imp 9216 89
imp 9215 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
imp 1168 9222
spec 523 112 1172
spec 9223 5 9224
mp 1082 9225 1172
= 112 17
= 7666 1
mp 9180 1172 1172
intro 9229
intro 9230
mp 9182 1172 9231
intro 9232
dne 9233
subst 4201 17 234 9234 4208
= 7666 7189
= 224 2774
imp 9237 89
all 9238
imp 9239 89
+ 2779 127
= 17 9241
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
imp 9240 9246
imp 9247 89
imp 9248 89
imp 9144 9249
imp 9250 89
imp 9251 89
imp 357 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
= 2577 9190
imp 9261 89
all 9262
imp 9263 89
+ 9195 225
= 17 9265
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
imp 9264 9270
imp 9271 89
imp 9272 89
imp 9188 9273
imp 9274 89
imp 9275 89
imp 357 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9215 1831
imp 9284 9285
= 169 1652
imp 9287 89
all 9288
imp 9289 89
imp 9290 381
all 9291
all 9292
= 224 1874
imp 9294 89
all 9295
imp 9296 89
* 1 1874
+ 9298 127
= 17 9299
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
imp 9297 9304
imp 9305 89
imp 9306 89
imp 9293 9307
imp 9308 89
imp 9309 89
imp 357 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
= 385 1874
imp 9319 89
all 9320
imp 9321 89
+ 9298 112
= 17 9323
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
imp 9322 9328
imp 9329 89
imp 9330 89
imp 9293 9331
imp 9332 89
imp 9333 89
imp 357 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 9342 104
imp 9318 9343
all 9344
spec 9345 5 1172
spec 9286 1 9346
= 112 231
imp 9348 89
imp 9260 9349
mp 9260 1172 1172
intro 9351
intro 9352
mp 9350 1172 9353
intro 9354
dne 9355
mp 9260 9347 9356
mp 9168 1172 1172
intro 9358
intro 9359
mp 9182 1172 9360
intro 9361
dne 9362
mp 9168 9357 9363
refl 231
law 9365
subst 9236 5 1 9364 9366
subst 9228 234 17 9235 9367
mp 9348 1172 1172
intro 9369
intro 9370
mp 9350 1172 9371
intro 9372
dne 9373
subst 3486 231 17 9368 9374
mp 9227 1172 9375
intro 9376
gen 9377
mp 9185 9226 9378
intro 9379
dne 9380
mp 37 1172 9381
intro 9382
gen 9383
mp 9141 9179 9384
intro 9385
dne 9386
intro 9387
intro 9388
gen 9389
gen 9390
intro 9391
gen 9392
mp 9095 9135 9393
mp 553 9065 9394
intro 9395
imp 9141 89
= 112 234
imp 9398 89
imp 9168 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
s 7666
= 7 9405
imp 9406 89
all 9407
imp 9408 89
* 1 9405
+ 9410 5
= 112 9411
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
imp 9409 9416
imp 9417 89
imp 9418 89
all 9419
imp 1421 89
all 9421
imp 9422 89
all 9423
spec 440 5 1172
spec 9424 1 9425
spec 438 112 9426
= 127 7189
imp 9428 89
imp 9215 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
spec 9432 1 1172
= 127 350
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
imp 348 9440
imp 9441 89
= 442 285
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
imp 283 9447
imp 9448 89
= 442 373
imp 9450 89
all 9451
imp 9452 89
imp 9453 89
imp 371 9454
imp 9455 89
imp 9449 9456
imp 1180 9457
all 9458
all 9459
= 169 1185
imp 9461 89
all 9462
imp 9463 89
+ 1190 17
= 127 9465
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
imp 9464 9470
imp 9471 89
imp 9472 89
imp 9460 9473
imp 9474 89
imp 9475 89
imp 9442 9476
imp 9477 89
imp 9478 89
all 9479
imp 9480 89
spec 9166 17 1172
= 342 1490
imp 9483 89
all 9484
imp 9485 89
+ 1495 51
= 112 9487
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
imp 9486 9492
imp 9493 89
* 365 127
s 9495
= 364 9496
imp 9497 89
all 9498
imp 9499 89
* 1 9496
+ 9501 362
= 225 9502
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
imp 9500 9507
imp 9508 89
imp 928 9509
imp 483 9510
all 9511
all 9512
imp 9513 9419
imp 9514 89
imp 9515 89
imp 9494 9516
imp 9517 89
spec 9479 5 1172
mp 9494 1172 1172
= 385 1047
imp 9521 89
all 9522
imp 9523 89
* 1534 225
s 9525
= 1611 9526
imp 9527 89
all 9528
imp 9529 89
* 1 9526
+ 9531 1609
= 442 9532
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
imp 9530 9537
imp 9538 89
imp 2269 9539
imp 9524 9540
* 365 442
s 9542
= 364 9543
imp 9544 89
all 9545
imp 9546 89
* 1 9543
+ 9548 362
= 479 9549
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
imp 9547 9554
imp 9555 89
imp 784 9556
imp 1113 9557
all 9558
spec 9559 5 1172
spec 9541 1 9560
= 2501 984
imp 9562 89
all 9563
imp 9564 89
imp 2521 1580
imp 2818 9566
spec 3037 442 3038
spec 9567 443 9568
mp 483 9569 1172
spec 102 442 1172
mp 9565 9570 9571
mp 988 9561 9572
mp 928 9573 1172
intro 9574
intro 9575
gen 9576
gen 9577
mp 9513 1172 9578
mp 9418 9579 1172
intro 9580
mp 9515 9520 9581
intro 9582
mp 9518 9519 9583
intro 9584
mp 9481 9482 9585
intro 9586
mp 9168 1172 9587
+ 488 1
* 995 17
s 9590
= 9589 9591
imp 9592 89
all 9593
imp 9594 89
* 1 9591
+ 9596 487
= 112 9597
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
imp 9595 9602
imp 9603 89
= 224 9591
imp 9605 89
all 9606
imp 9607 89
+ 9596 127
= 112 9609
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
imp 9608 9614
imp 9615 89
* 1055 112
s 9617
= 2577 9618
imp 9619 89
all 9620
imp 9621 89
* 1 9618
+ 9623 225
= 127 9624
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
imp 9622 9629
imp 9630 89
= 7 9618
imp 9632 89
all 9633
imp 9634 89
+ 9623 5
= 127 9636
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
imp 9635 9641
imp 9642 89
imp 9643 3486
imp 9631 9644
* 1117 127
s 9646
= 169 9647
imp 9648 89
all 9649
imp 9650 89
* 1 9647
+ 9652 17
= 225 9653
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
imp 9651 9658
imp 9659 89
= 7 9647
imp 9661 89
all 9662
imp 9663 89
+ 9652 5
= 225 9665
imp 9666 89
all 9667
imp 9668 89
imp 9669 89
imp 9664 9670
imp 9671 89
imp 9672 104
imp 9660 9673
all 9674
imp 2269 104
imp 2257 9676
all 9677
all 9678
= 479 314
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
imp 312 9684
imp 9685 89
= 479 326
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
imp 325 9691
imp 9692 89
imp 9693 104
imp 9686 9694
all 9695
all 9696
all 9697
spec 339 17 1172
spec 9698 5 9699
spec 9679 223 9700
spec 9675 112 9701
spec 9645 234 9702
mp 9616 9703 1172
= 2577 226
imp 9705 89
all 9706
imp 9707 89
= 2772 443
imp 9709 89
all 9710
imp 9711 89
= 7 1212
imp 9713 89
all 9714
imp 9715 89
* 1 1212
+ 9717 5
= 127 9718
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
imp 9716 9723
imp 9724 89
+ 1185 1
= 9726 9618
imp 9727 89
all 9728
imp 9729 89
+ 9623 1184
= 127 9731
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
imp 9730 9736
imp 9737 89
imp 9725 9738
imp 9712 9739
imp 988 9510
all 9741
spec 9742 127 1172
spec 9740 1 9743
spec 92 223 1172
mp 9708 9744 9745
mp 9418 9746 1172
mp 9604 9704 9747
mp 9398 9588 9748
intro 9749
mp 9401 9435 9750
intro 9751
mp 9434 1172 9752
intro 9753
gen 9754
mp 9420 9427 9755
intro 9756
dne 9757
intro 9758
mp 466 1172 1172
intro 9760
intro 9761
mp 468 1172 9762
intro 9763
dne 9764
mp 466 9759 9765
intro 9766
mp 450 1172 1172
intro 9768
intro 9769
mp 468 1172 9770
intro 9771
dne 9772
mp 450 9767 9773
intro 9774
mp 469 1172 1172
intro 9776
intro 9777
mp 471 1172 9778
intro 9779
dne 9780
mp 469 9775 9781
intro 9782
mp 471 1172 2160
intro 9784
dne 9785
mp 357 9783 9786
intro 9787
mp 472 9788 1172
mp 9404 1172 9789
intro 9790
gen 9791
mp 474 1172 9792
intro 9793
dne 9794
mp 9397 1172 9795
intro 9796
gen 9797
mp 477 1172 9798
intro 9799
dne 9800
intro 9801
gen 9802
gen 9803
mp 524 9396 9804
intro 9805
imp 301 89
all 9807
+ 728 5
= 9809 17
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
imp 325 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
* 193 5
spec 429 9820 1172
spec 9819 17 9821
imp 333 89
all 9823
imp 9824 89
spec 9823 1 1172
= 9809 225
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
imp 325 9831
imp 9832 89
imp 9833 333
* 654 1
+ 9835 5
= 9836 442
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
imp 1279 9841
imp 9842 89
imp 9843 1288
all 9844
= 294 479
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
imp 283 9850
imp 9851 89
= 479 285
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
imp 283 9857
imp 9858 89
imp 9852 9859
all 9860
all 9861
spec 434 112 1172
spec 9862 17 9863
spec 9845 5 9864
spec 9834 1 9865
mp 301 9866 1172
mp 292 9826 9867
intro 9868
mp 9825 1172 9869
intro 9870
gen 9871
mp 9808 9822 9872
intro 9873
dne 9874
gen 9875
gen 9876
gen 9877
mp 441 9806 9878
intro 9879
mp 283 1172 1172
intro 9881
intro 9882
mp 300 1172 9883
intro 9884
dne 9885
mp 283 1172 9886
mp 298 1172 1172
intro 9888
intro 9889
mp 300 1172 9890
intro 9891
dne 9892
spec 316 1 1172
= 225 1
+ 3771 17
= 9896 42
= 728 313
spec 66 279 1172
spec 9898 1 9899
refl 294
law 9901
subst 9897 293 284 9900 9902
= 1 9896
subst 9904 294 127 1172 9902
subst 9895 294 285 9903 9905
mp 286 9894 9906
intro 9907
mp 318 1172 9908
intro 9909
gen 9910
mp 297 9893 9911
intro 9912
dne 9913
mp 289 9887 9914
intro 9915
intro 9916
gen 9917
gen 9918
gen 9919
gen 9920
mp 435 9880 9921
intro 9922
= 264 168
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
imp 263 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 428 9933
all 9934
= 7 168
imp 9936 89
all 9937
imp 9938 89
+ 514 5
= 9940 0
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 9939 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
ind 428
+ 58 0
= 9952 0
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
imp 417 9957
imp 9958 89
spec 9948 0 1172
* 193 0
+ 9961 0
= 9962 0
spec 9954 0 1172
* 6 0
+ 9965 0
= 9966 1
mul0 193
law 9968
add0 9961
law 9970
subst 9967 9961 0 9969 9971
mp 9963 9964 9972
intro 9973
mp 9956 8637 9974
intro 9975
mp 9959 9960 9976
intro 9977
mp 9950 9951 9978
+ 234 5
= 9980 246
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
imp 6059 9985
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
mp 422 1172 1172
intro 9991
intro 9992
mp 424 1172 9993
intro 9994
dne 9995
+ 7189 5
= 9997 223
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
imp 6150 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
= 6 246
imp 10008 89
= 1529 223
imp 10010 89
all 10011
imp 10012 89
+ 234 168
= 10014 246
imp 10015 89
all 10016
imp 10017 89
imp 10018 89
imp 10013 10019
imp 10020 89
spec 10005 6 1172
imp 7009 89
= 1535 5
imp 10024 89
all 10025
imp 10026 89
imp 10023 10027
imp 1580 10028
spec 210 6 1172
spec 10029 246 10030
mp 2982 10031 1172
mp 10009 10032 1172
mp 10013 1172 10033
+ 251 6
= 10035 168
spec 10016 1 1172
+ 231 168
= 10038 1
s 264
+ 231 17
s 10041
= 10042 193
refl 10040
law 10044
subst 10043 264 17 1172 10045
addS 251 5
law 10047
subst 10039 10040 168 10046 10048
mp 10036 10037 10049
intro 10050
mp 10018 10034 10051
intro 10052
mp 10021 10022 10053
intro 10054
mp 10007 1172 10055
intro 10056
+ 234 0
= 10058 246
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 3895 10063
imp 10064 89
spec 10005 0 1172
spec 417 112 1172
mp 3895 1172 10067
* 246 193
+ 10069 0
= 10070 168
spec 10060 193 1172
* 223 6
+ 10073 0
= 10074 1
+ 251 246
+ 231 223
= 10077 1
+ 64 1
+ 64 168
= 10079 10080
= 1 223
subst 8715 6 246 1172 8946
refl 246
law 10084
subst 10082 246 6 10083 10085
+ 58 6
refl 10087
law 10088
subst 10081 6 246 10086 10089
subst 10078 10035 168 10049 10090
mulS 246 1
law 10092
add0 10069
law 10094
subst 10075 10069 10076 10093 10095
subst 10075 10076 168 10091 10096
mp 10071 10072 10097
intro 10098
mp 10062 10068 10099
intro 10100
mp 10065 10066 10101
intro 10102
mp 10007 1172 10103
intro 10104
mp 10009 10057 10105
intro 10106
dne 10107
mp 10007 1172 10108
intro 10109
gen 10110
mp 421 9996 10111
intro 10112
dne 10113
intro 10114
mp 263 1172 1172
intro 10116
intro 10117
mp 424 1172 10118
intro 10119
dne 10120
mp 263 10115 10121
mp 9990 1172 10122
intro 10123
gen 10124
mp 427 1172 10125
intro 10126
dne 10127
intro 10128
gen 10129
mp 9935 9979 10130
gen 10131
mp 430 9923 10132
intro 10133
imp 97 417
spec 175 0 1172
spec 10135 1 10136
mp 97 10137 6041
gen 10138
mp 418 10134 10139
intro 10140
= 5 51
= 17 51
= 224 1490
imp 10144 89
all 10145
imp 10146 89
+ 1495 127
= 112 10148
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
imp 10147 10153
imp 10154 89
= 112 1
imp 1503 10156
imp 10155 10157
= 169 1452
imp 10159 89
all 10160
imp 10161 89
+ 1457 17
= 127 10163
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
imp 10162 10168
imp 10169 89
= 7 1452
imp 10171 89
all 10172
imp 10173 89
+ 1457 5
= 127 10175
imp 10176 89
all 10177
imp 10178 89
imp 10179 89
imp 10174 10180
imp 10181 89
imp 10182 104
imp 10170 10183
all 10184
= 442 314
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
imp 312 10190
imp 10191 89
= 442 326
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
imp 325 10197
imp 10198 89
imp 10199 104
imp 10192 10200
all 10201
all 10202
all 10203
spec 339 5 1172
spec 10204 1 10205
spec 337 0 10206
spec 10185 17 10207
spec 10158 51 10208
mp 397 10209 1172
mp 357 10210 1172
intro 10211
mp 397 1172 1172
intro 10213
intro 10214
mp 399 1172 10215
intro 10216
dne 10217
mp 397 10212 10218
intro 10219
mp 384 1172 1172
intro 10221
intro 10222
mp 399 1172 10223
intro 10224
dne 10225
mp 384 10220 10226
intro 10227
mp 400 1172 1172
intro 10229
intro 10230
mp 402 1172 10231
intro 10232
dne 10233
mp 400 10228 10234
intro 10235
mp 402 1172 2160
intro 10237
dne 10238
mp 357 10236 10239
intro 10240
mp 403 10241 1172
mp 10143 1172 10242
intro 10243
gen 10244
mp 405 1172 10245
intro 10246
dne 10247
mp 10142 1172 10248
intro 10249
gen 10250
mp 408 1172 10251
intro 10252
dne 10253
intro 10254
gen 10255
mp 412 10141 10256
intro 10257
+ 728 17
= 10259 225
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
imp 312 10264
imp 10265 89
+ 3948 112
= 10267 442
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
imp 3752 10272
imp 10273 89
= 7 3094
imp 10275 89
all 10276
imp 10277 89
+ 3948 5
= 10279 442
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
imp 10278 10284
imp 10285 89
imp 10286 1831
imp 10274 10287
+ 3960 17
= 10289 479
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
imp 3133 10294
imp 10295 89
= 7 3129
imp 10297 89
all 10298
imp 10299 89
+ 3960 5
= 10301 479
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
imp 10300 10306
imp 10307 89
imp 10308 104
imp 10296 10309
all 10310
= 252 871
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
imp 250 10316
imp 10317 89
= 264 871
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
imp 263 10323
imp 10324 89
imp 10325 104
imp 10318 10326
all 10327
all 10328
spec 276 127 1172
spec 10329 278 10330
spec 10311 5 10331
spec 10288 1 10332
+ 3099 5
= 442 10334
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
imp 10278 10339
imp 10340 89
imp 10341 10286
+ 3982 5
= 10343 479
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
imp 775 10348
imp 10349 89
imp 784 10350
all 10351
= 871 285
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
imp 283 10357
imp 10358 89
= 294 871
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
imp 283 10364
imp 10365 89
imp 10359 10366
all 10367
all 10368
spec 305 127 1172
spec 10369 112 10370
spec 10352 17 10371
spec 10342 5 10372
mp 321 10373 1172
mp 10266 10333 10374
spec 10342 1 10372
mp 333 10376 1172
mp 9833 10375 10377
intro 10378
intro 10379
gen 10380
gen 10381
gen 10382
gen 10383
gen 10384
mp 340 10258 10385
intro 10386
mp 291 1172 9883
intro 10388
dne 10389
mp 283 1172 10390
spec 10261 1 1172
= 9896 1
subst 10393 285 127 3689 9903
mp 295 10392 10394
intro 10395
mp 10263 1172 10396
intro 10397
gen 10398
mp 288 3679 10399
intro 10400
dne 10401
mp 298 10391 10402
intro 10403
intro 10404
gen 10405
gen 10406
gen 10407
gen 10408
mp 306 10387 10409
intro 10410
imp 236 89
all 10412
= 232 10041
= 4337 2763
= 127 112
imp 10415 10416
= 4567 13
= 225 5
imp 10418 10419
all 10420
spec 46 112 1172
spec 10421 17 10422
spec 10417 231 10423
+ 7666 127
= 10425 1
= 442 1
+ 7189 112
+ 7666 112
= 10428 10429
imp 596 1831
imp 121 10431
spec 214 5 1172
spec 10432 1 10433
= 385 226
imp 10435 89
all 10436
imp 10437 89
= 224 443
imp 10439 89
all 10440
imp 10441 89
+ 487 112
= 10443 442
+ 7189 127
= 10445 442
imp 10446 204
imp 10444 10447
imp 10442 10448
= 2577 984
imp 10450 89
all 10451
imp 10452 89
+ 1184 127
= 10454 479
* 443 1
+ 10456 225
= 10457 479
imp 10458 204
imp 10455 10459
imp 10453 10460
all 10461
= 2772 1047
imp 10463 89
all 10464
imp 10465 89
+ 2773 225
= 10467 871
* 984 1
+ 10469 17
= 10470 871
imp 10471 204
imp 10468 10472
imp 10466 10473
all 10474
all 10475
= 224 1109
imp 10477 89
all 10478
imp 10479 89
+ 9189 112
= 10481 904
* 1047 1
+ 10483 17
= 10484 904
imp 10485 204
imp 10482 10486
imp 10480 10487
all 10488
all 10489
all 10490
= 232 1368
= 235 1368
imp 10493 204
imp 10492 10494
imp 230 10495
all 10496
all 10497
all 10498
all 10499
spec 244 225 1172
spec 10500 127 10501
spec 10491 17 10502
spec 10476 112 10503
spec 10462 1 10504
spec 10449 5 10505
mp 10438 10506 1172
mp 236 10507 1172
mp 233 10508 1172
mp 108 10434 10509
= 2577 443
imp 10511 89
all 10512
imp 10513 89
= 10425 442
= 10428 442
imp 10516 596
imp 10515 10517
imp 10514 10518
= 2772 984
imp 10520 89
all 10521
imp 10522 89
+ 1184 225
= 10524 479
+ 10456 127
= 10526 479
imp 10527 204
imp 10525 10528
imp 10523 10529
all 10530
= 1907 1047
imp 10532 89
all 10533
imp 10534 89
+ 2773 442
= 10536 871
imp 10537 10472
imp 10535 10538
all 10539
all 10540
spec 10491 112 10502
spec 10541 17 10542
spec 10531 5 10543
spec 10519 1 10544
mp 230 10545 1172
mp 233 10546 1172
mp 236 10547 1172
mp 204 10510 10548
subst 1869 5 1 10549 1871
subst 6290 1 5 10550 6292
refl 10041
law 10552
subst 10430 5 1 10551 10553
= 1 10443
refl 235
law 10556
subst 10555 235 225 1172 10557
subst 10427 235 10041 10554 10558
subst 10426 225 10041 10559 1172
mp 10414 10424 10560
mp 9227 1172 10561
intro 10562
gen 10563
mp 10413 1172 10564
intro 10565
dne 10566
mp 37 1172 10567
intro 10568
gen 10569
mp 255 1172 10570
intro 10571
dne 10572
intro 10573
mp 268 1172 1172
intro 10575
intro 10576
mp 270 1172 10577
intro 10578
dne 10579
mp 268 10574 10580
intro 10581
mp 270 1172 10118
intro 10583
dne 10584
mp 263 10582 10585
intro 10586
mp 271 10587 1172
intro 10588
mp 256 1172 1172
intro 10590
intro 10591
mp 258 1172 10592
intro 10593
dne 10594
mp 256 10589 10595
intro 10596
mp 250 1172 1172
intro 10598
intro 10599
mp 258 1172 10600
intro 10601
dne 10602
mp 250 10597 10603
intro 10604
mp 259 10605 1172
intro 10606
intro 10607
gen 10608
gen 10609
gen 10610
gen 10611
mp 277 10411 10612
intro 10613
s 10425
+ 10615 1
= 10616 10425
imp 10617 89
all 10618
imp 10619 89
spec 181 232 1172
+ 10443 1
= 10622 10425
imp 10623 89
all 10624
imp 10625 89
= 10616 10443
imp 10627 89
all 10628
imp 10629 89
+ 1211 225
s 10631
+ 10632 1
* 443 17
+ 10634 127
= 10633 10635
imp 10636 89
all 10637
imp 10638 89
+ 10635 1
= 10640 5
imp 10641 89
all 10642
imp 10643 89
= 10633 5
imp 10645 89
all 10646
imp 10647 89
imp 10644 10648
imp 10639 10649
* 984 127
+ 10651 442
s 10652
+ 10653 1
= 10654 17
imp 10655 89
all 10656
imp 10657 89
= 10654 5
imp 10659 89
all 10660
imp 10661 89
imp 108 10662
imp 10658 10663
all 10664
s 232
spec 125 10666 1172
spec 10665 235 10667
spec 10650 232 10668
+ 7666 226
+ 10670 1
= 10671 10443
imp 10672 89
all 10673
imp 10674 89
= 10616 10670
imp 10676 89
all 10677
imp 10678 89
+ 1211 443
= 10633 10680
imp 10681 89
all 10682
imp 10683 89
+ 10680 1
= 10685 5
imp 10686 89
all 10687
imp 10688 89
imp 10689 10648
imp 10684 10690
spec 10665 10077 10667
spec 10691 235 10692
+ 7666 223
+ 10694 1
= 10695 10670
imp 10696 89
all 10697
imp 10698 89
= 10616 10694
imp 10700 89
all 10701
imp 10702 89
+ 1211 226
= 10633 10704
imp 10705 89
all 10706
imp 10707 89
+ 10704 1
= 10709 5
imp 10710 89
all 10711
imp 10712 89
imp 10713 10648
imp 10708 10714
+ 231 246
spec 10665 10716 10667
spec 10715 10077 10717
= 10666 10716
= 10615 1
imp 10720 10648
spec 110 10666 1172
spec 10721 10716 10722
= 1 10694
addS 231 112
law 10725
refl 10716
law 10727
subst 10724 10716 10666 10726 10728
mp 10719 10723 10729
mp 10703 10718 10730
+ 7666 1
= 10732 7666
imp 10733 89
all 10734
imp 10735 89
+ 1211 1
= 10737 1211
imp 10738 89
all 10739
imp 10740 89
= 2577 5
imp 10742 89
all 10743
imp 10744 89
+ 1211 5
= 10709 10746
imp 10747 89
all 10748
imp 10749 89
imp 10745 10750
imp 10741 10751
+ 10651 1
= 10753 10651
imp 10754 89
all 10755
imp 10756 89
+ 10651 17
+ 10758 1
+ 10651 5
= 10759 10760
imp 10761 89
all 10762
imp 10763 89
imp 108 10764
imp 10757 10765
all 10766
+ 2021 1
= 10768 112
imp 10769 89
all 10770
imp 10771 89
+ 2021 17
+ 10773 1
= 10774 135
imp 10775 89
all 10776
imp 10777 89
imp 108 10778
imp 10772 10779
all 10780
all 10781
spec 144 231 1172
spec 10782 231 10783
spec 10767 246 10784
spec 10752 223 10785
spec 92 231 1172
mp 10736 10786 10787
mp 230 10788 1172
mp 10699 10731 10789
mp 10679 10693 10790
+ 487 1
= 10792 10443
imp 10793 89
all 10794
imp 10795 89
= 10671 487
imp 10797 89
all 10798
imp 10799 89
= 10685 10634
imp 10801 89
all 10802
imp 10803 89
+ 10634 1
= 10805 5
imp 10806 89
all 10807
imp 10808 89
imp 10809 10689
imp 10804 10810
+ 10651 984
+ 10812 1
= 10813 17
imp 10814 89
all 10815
imp 10816 89
= 10813 5
imp 10818 89
all 10819
imp 10820 89
imp 108 10821
imp 10817 10822
all 10823
spec 125 10077 1172
spec 10824 234 10825
spec 10811 235 10826
* 226 168
+ 10828 1
= 10829 487
imp 10830 89
all 10831
imp 10832 89
= 10671 10828
imp 10834 89
all 10835
imp 10836 89
* 443 246
= 10685 10838
imp 10839 89
all 10840
imp 10841 89
+ 10838 1
= 10843 5
imp 10844 89
all 10845
imp 10846 89
imp 10847 10689
imp 10842 10848
spec 10824 10073 10825
spec 10849 234 10850
= 10077 10073
= 10670 1
imp 10853 10689
spec 110 10077 1172
spec 10854 10073 10855
= 1 10828
mulS 223 5
law 10858
refl 10073
law 10860
subst 10857 10073 10077 10859 10861
mp 10852 10856 10862
mp 10837 10851 10863
= 10843 1184
imp 10865 89
all 10866
imp 10867 89
imp 1580 10868
imp 9712 10869
= 1907 984
imp 10871 89
all 10872
imp 10873 89
* 984 17
+ 10875 1
= 10876 2773
imp 10877 89
all 10878
imp 10879 89
imp 108 10880
imp 10874 10881
all 10882
= 1920 112
imp 10884 89
all 10885
imp 10886 89
* 1047 17
+ 10888 1
= 10889 148
imp 10890 89
all 10891
imp 10892 89
imp 108 10893
imp 10887 10894
all 10895
all 10896
spec 157 223 1172
spec 10897 223 10898
spec 10883 6 10899
spec 10870 1 10900
mp 9708 10901 9745
mp 186 10902 1172
mp 10833 10864 10903
mp 10800 10827 10904
= 235 235
spec 10794 17 1172
mp 10906 10907 10557
intro 10908
mp 10796 10905 10909
mp 10675 10791 10910
mp 10630 10669 10911
= 235 232
= 10443 1
imp 10914 10644
spec 110 235 1172
spec 10915 232 10916
= 1 10425
refl 232
law 10919
subst 10918 232 225 1172 10920
subst 10914 225 232 10921 1172
mp 10913 10917 10922
mp 10626 10912 10923
mp 10620 10621 10924
intro 10925
imp 204 89
spec 221 1 1172
spec 220 5 10928
mp 10927 10929 1172
mp 186 10926 10930
intro 10931
dne 10932
intro 10933
intro 10934
intro 10935
gen 10936
gen 10937
gen 10938
gen 10939
gen 10940
gen 10941
mp 245 10614 10942
intro 10943
imp 6290 89
spec 209 5 6272
imp 604 596
spec 206 5 1172
spec 10947 1 10948
mp 200 10949 1172
mp 204 10946 10950
spec 8845 1 8846
subst 6290 1 5 1172 6292
mp 104 10952 10953
mp 108 1172 10954
intro 10955
mp 10945 10951 10956
intro 10957
gen 10958
gen 10959
mp 222 10944 10960
intro 10961
spec 3037 1 3038
spec 6035 5 10963
spec 1834 1 1835
mp 108 10965 1172
mp 187 10966 1172
mp 186 10964 10967
mp 204 10968 1172
mp 3019 3020 10969
intro 10970
dne 10971
intro 10972
intro 10973
gen 10974
gen 10975
mp 215 10962 10976
intro 10977
mp 192 8575 1172
= 224 112
imp 10980 89
all 10981
imp 10982 89
spec 10981 1 1172
+ 223 5
= 10985 1
= 1 133
refl 135
law 10988
subst 10987 135 17 1172 10989
subst 4201 17 135 10990 4208
= 10985 128
+ 51 2763
+ 112 193
+ 127 6
= 1 10995
= 10995 1
+ 112 413
+ 127 4553
= 10999 1
+ 51 113
+ 51 2564
= 11002 413
spec 4792 1 4793
refl 11001
law 11005
subst 11003 113 2763 11004 11006
+ 127 413
+ 51 128
= 11008 11009
spec 4804 51 4805
spec 11010 1 11011
subst 11000 11001 10993 11007 11012
= 10995 128
refl 10994
law 11015
subst 11014 193 413 7061 11016
subst 10997 10998 10993 11013 11017
subst 10996 10994 10993 11018 11016
+ 5197 1
+ 4534 5
= 11021 1
+ 4534 1
= 11023 11009
spec 6445 112 6446
spec 11024 1 11025
subst 11022 11001 10993 11007 11026
= 10985 13
refl 385
law 11029
subst 11028 246 5197 5423 11030
subst 10986 11020 10993 11027 11031
subst 10986 10993 10994 11019 11032
subst 10992 193 5 7814 11033
subst 10986 135 17 10991 11034
mp 6030 10984 11035
intro 11036
mp 10983 1172 11037
intro 11038
gen 11039
mp 196 10979 11040
intro 11041
dne 11042
mp 6033 1172 11043
intro 11044
= 112 113
= 1 5409
refl 7017
law 11048
subst 11047 7017 17 7431 11049
subst 11046 0 1 8582 11050
subst 10156 25 5 1172 11051
mp 37 1172 11052
intro 11053
dne 11054
mp 6033 1172 11055
intro 11056
mp 192 11045 11057
intro 11058
dne 11059
mp 6033 1172 11060
intro 11061
gen 11062
mp 107 1172 11063
intro 11064
dne 11065
intro 11066
intro 11067
gen 11068
gen 11069
mp 211 10978 11070
intro 11071
imp 186 89
= 8 168
imp 11074 89
all 11075
imp 11076 89
imp 11073 11077
all 11078
imp 206 11079
all 11080
imp 97 89
imp 11082 8610
all 11083
ind 206
mp 97 1172 6041
intro 11086
dne 11087
intro 11088
gen 11089
mp 11084 11085 11090
= 25 246
imp 11092 89
all 11093
imp 11094 89
spec 175 1 1172
spec 174 17 11096
imp 8672 641
spec 11098 1 1172
= 224 6
imp 11100 89
all 11101
imp 11102 89
imp 817 11103
spec 175 17 1172
spec 11104 1 11105
mp 121 11106 1172
subst 3034 193 5 7814 11107
mp 6033 1172 11108
intro 11109
mp 604 11099 11110
mp 596 11097 11111
subst 8668 193 5 7814 11112
mp 11095 1172 11113
intro 11114
gen 11115
mp 196 10979 11116
intro 11117
dne 11118
mp 11077 1172 11119
intro 11120
spec 97 6 1172
subst 8593 0 1 8582 11122
mp 11077 1172 11123
intro 11124
mp 192 11121 11125
intro 11126
dne 11127
intro 11128
gen 11129
intro 11130
gen 11131
mp 11081 11091 11132
mp 207 11072 11133
intro 11134
= 193 0
imp 11136 89
= 6 193
imp 11138 89
all 11139
imp 11140 89
imp 11137 11141
imp 198 11142
all 11143
= 0 0
imp 11145 89
= 0 193
imp 11147 89
all 11148
imp 11149 89
imp 11146 11150
ind 198
refl 0
law 11153
mp 11145 1172 11154
intro 11155
dne 11156
intro 11157
mp 11151 11152 11158
= 193 193
spec 11139 1 1172
refl 193
law 11162
mp 11160 11161 11163
intro 11164
intro 11165
intro 11166
gen 11167
mp 11144 11159 11168
mp 199 11135 11169
intro 11170
mp 186 10964 1172
spec 110 1 1172
spec 109 5 11173
subst 1869 5 1 1172 1871
mp 6290 11174 11175
mp 204 11172 11176
mp 3019 3020 11177
intro 11178
intro 11179
gen 11180
gen 11181
mp 190 11171 11182
intro 11183
nz 1
law 11185
+ 5 193
= 11187 7015
+ 1 6
= 11189 7047
= 6 0
imp 11190 11191
+ 1 168
= 11193 13
= 168 5
imp 11194 11195
all 11196
spec 46 193 1172
spec 11197 0 11198
spec 11192 5 11199
+ 17 6
= 11201 1
= 1 7017
refl 7015
law 11204
subst 11203 7015 5 7021 11205
subst 6993 5 7015 11206 1172
+ 17 4553
= 11208 1
+ 17 413
= 11210 7003
spec 4645 51 4646
spec 11211 1 11212
subst 11209 5889 6990 7001 11213
= 11201 25
refl 11187
law 11216
subst 11215 193 413 7061 11217
subst 11202 5888 6990 11214 11218
subst 11202 6990 7 7036 11219
subst 11202 7 7015 11207 11220
mp 11188 11200 11221
mp 11136 11186 11222
mp 89 1172 11223
intro 11224
gen 11225
mp 179 1172 11226
intro 11227
dne 11228
intro 11229
gen 11230
mp 182 11184 11231
intro 11232
spec 8956 1 1172
+ 246 5
= 11235 193
= 1 135
refl 25
law 11238
subst 11237 25 5 1172 11239
subst 1869 5 25 11240 1871
= 11235 1
+ 51 42
s 25
s 135
= 1 11245
= 11245 1
+ 42 51
+ 5 112
+ 11249 51
= 11250 1
+ 1 6994
spec 5890 17 5892
+ 1 7012
+ 5 5405
= 11255 8
refl 11254
law 11257
subst 11256 7012 6994 7426 11258
+ 11249 1
= 11260 4643
spec 22 17 4333
spec 11261 51 11262
subst 11251 11254 11252 11259 11263
subst 11251 11252 11243 11253 11264
s 42
= 1 11250
+ 42 0
s 11268
+ 11249 0
s 11270
= 11271 193
add0 42
law 11273
refl 11269
law 11275
subst 11272 11268 42 11274 11276
addS 42 0
law 11278
subst 11251 11269 11266 11277 11279
refl 11248
law 11281
subst 11267 11248 11266 11280 11282
= 11245 193
spec 2764 1 2765
refl 11244
law 11286
subst 11284 25 42 11285 11287
subst 11247 11266 11248 11283 11288
subst 11247 11248 11243 11265 11289
subst 11246 11244 11243 11290 11287
+ 5197 5
= 11292 1
+ 51 135
= 11294 413
refl 7003
law 11296
subst 11295 25 42 11285 11297
= 11020 11001
spec 6445 17 6446
spec 11299 1 11300
subst 11293 7003 11243 11298 11301
= 11235 13
refl 169
law 11304
subst 11303 168 6994 7441 11305
subst 11242 7002 11243 11302 11306
subst 11242 11243 11244 11291 11307
subst 11236 25 5 11241 11308
mp 170 11234 11309
intro 11310
mp 8958 1172 11311
intro 11312
gen 11313
mp 107 1172 11314
intro 11315
dne 11316
intro 11317
gen 11318
gen 11319
mp 176 11233 11320
intro 11321
spec 130 1 1172
+ 113 5
= 11324 18
= 5120 113
= 2564 112
imp 11326 11327
= 2425 8
= 2424 5
imp 11329 11330
all 11331
spec 40 113 1172
spec 11332 17 11333
spec 11328 5 11334
+ 2564 17
= 11336 1
+ 1 11249
+ 133 5
= 1 11339
= 11339 1
+ 17 127
+ 11342 5
= 11343 1
+ 5 2763
spec 32 112 4661
+ 17 2564
= 11347 25
refl 4643
law 11349
subst 11348 113 2763 11004 11350
+ 11342 1
+ 17 128
= 11352 11353
spec 4290 112 4291
spec 11354 1 11355
subst 11344 4643 11345 11351 11356
subst 11344 11345 11338 11346 11357
= 11339 13
spec 4792 5 4793
refl 159
law 11361
subst 11359 135 11249 11360 11362
subst 11341 11260 11338 11358 11363
subst 11340 159 11338 11364 11362
+ 2763 5
+ 5 127
+ 11367 17
= 11368 1
+ 1 135
+ 5 133
= 11371 8
refl 11370
law 11373
subst 11372 135 11249 11360 11374
+ 11367 1
= 11376 4813
spec 22 112 4333
spec 11377 5 11378
subst 11369 11370 11338 11375 11379
= 11336 42
refl 11324
law 11382
subst 11381 113 2763 11004 11383
subst 11337 11366 11338 11380 11384
subst 11337 11338 159 11365 11385
subst 11337 159 18 1172 11386
mp 11325 11335 11387
mp 114 11323 11388
intro 11389
mp 132 1172 11390
intro 11391
gen 11392
mp 162 1172 11393
intro 11394
dne 11395
intro 11396
gen 11397
gen 11398
gen 11399
mp 167 11322 11400
intro 11401
* 225 112
+ 11403 1
= 11404 146
imp 11405 89
all 11406
imp 11407 89
* 442 127
+ 11409 1
= 11410 11403
imp 11411 89
all 11412
imp 11413 89
+ 5028 4899
+ 11403 11415
= 11416 146
spec 11412 11415 1172
+ 5053 64
+ 11409 11419
= 11420 5546
= 1 4170
refl 733
law 11423
subst 11422 733 127 1172 11424
subst 3686 127 733 11425 3688
* 4170 5
+ 5053 11427
+ 11409 11428
* 4170 1
= 11429 11430
= 1 2564
refl 113
law 11433
subst 11432 113 17 1172 11434
subst 4201 17 113 11435 4208
= 11429 1
+ 5028 5168
+ 4214 11438
+ 64 11439
* 733 113
* 4170 2564
= 1 11442
= 11442 1
+ 5 225
* 11445 2763
+ 17 442
* 11447 11367
= 11448 1
+ 64 5028
+ 4214 5168
+ 11450 11451
+ 5052 5053
* 127 442
+ 4233 11454
+ 11453 11455
= 11456 1
+ 5028 11451
+ 64 11458
+ 5053 11455
+ 5052 11460
= 11461 5071
+ 5053 4260
+ 4233 6430
= 11463 11464
spec 7485 4214 7486
spec 11465 5168 11466
refl 11459
law 11468
subst 11462 11458 11439 11467 11469
+ 11453 1
+ 5052 6430
= 11471 11472
spec 5188 5028 5189
spec 11473 11451 11474
subst 11457 11459 11440 11470 11475
* 5 2763
* 225 2763
+ 11477 11478
* 17 11367
* 442 11367
+ 11480 11481
= 11482 1
+ 11450 11478
+ 11453 11481
= 11485 11471
= 11481 1
+ 4550 11403
+ 4872 11409
= 11489 1
+ 4214 11403
+ 4233 11409
= 11492 4260
spec 4879 112 4880
refl 11491
law 11495
subst 11493 11403 5168 11494 11496
+ 1 11409
= 11489 11498
refl 11488
law 11500
subst 11499 4550 4214 4881 11501
subst 11490 11491 11451 11497 11502
* 442 8
+ 4872 4878
= 11504 11505
* 479 8
* 479 5
+ 11508 7629
= 11507 11509
all 11510
spec 74 225 1172
spec 11511 1 11512
spec 11506 112 11513
subst 11487 11488 11451 11503 11514
refl 11484
law 11516
subst 11486 11478 11451 11515 11517
+ 1 11481
= 11482 11519
= 11480 1
+ 59 5028
+ 69 5053
= 11523 7305
refl 11522
law 11525
subst 11524 59 64 6490 11526
spec 4402 1 4403
spec 72 112 11528
subst 11521 11522 11450 11527 11529
refl 11479
law 11531
subst 11520 11477 11450 11530 11532
subst 11483 11484 11452 11518 11533
* 11447 1
+ 70 4878
= 11535 11536
* 135 1
+ 570 59
= 11538 11539
all 11540
spec 80 5 1172
spec 11541 225 11542
spec 11537 2763 11543
subst 11449 11479 11452 11534 11544
subst 11449 11452 11440 11476 11545
* 11445 113
* 11447 2564
= 11548 11535
refl 11547
law 11550
subst 11549 113 2763 11004 11551
* 1 2564
= 11442 11553
spec 4496 5 4497
refl 11441
law 11556
subst 11554 733 11445 11555 11557
subst 11444 11547 11446 11552 11558
subst 11444 11446 11440 11546 11559
subst 11443 11441 11440 11560 11557
+ 4214 5028
+ 64 11562
+ 5168 11563
+ 4233 5053
+ 5052 11565
+ 11454 11566
= 11567 1
+ 5168 11562
+ 64 11569
+ 11454 11565
+ 5052 11571
= 11572 5071
= 11571 1
+ 5168 5028
+ 4214 11575
+ 11454 5053
+ 4233 11577
= 11578 4260
+ 11454 1
+ 1 11454
= 11580 11581
spec 15 5168 1172
spec 11582 5028 11583
refl 11576
law 11585
subst 11579 11575 11438 11584 11586
+ 11454 4260
+ 4233 11580
= 11588 11589
* 225 479
+ 11591 8
+ 11591 1
+ 5 11593
= 11592 11594
all 11595
spec 34 5168 1172
spec 11596 4214 11597
spec 11590 5028 11598
subst 11574 11576 11439 11587 11599
refl 11570
law 11601
subst 11573 11569 11439 11600 11602
+ 11454 5071
+ 5052 11580
= 11604 11605
spec 11596 64 11597
spec 11606 11562 11607
subst 11568 11570 11440 11603 11608
* 733 1
+ 5028 11610
+ 5168 11611
+ 11454 11428
= 11613 11580
= 11428 1
+ 64 4214
+ 5028 11616
+ 5052 4233
+ 5053 11618
= 11619 1
+ 5028 4214
+ 64 11621
+ 5053 4233
+ 5052 11623
= 11624 5071
spec 7306 4214 7307
refl 11622
law 11627
subst 11625 11621 11562 11626 11628
+ 5053 5071
= 11630 11472
spec 7485 64 7486
spec 11631 4214 11632
subst 11620 11622 11563 11629 11633
= 11428 6430
= 11427 1
* 11445 1
* 11447 5
= 11638 1
+ 59 4550
+ 69 4872
= 11641 1
+ 64 4550
+ 5052 4872
= 11644 5071
refl 11643
law 11646
subst 11645 4550 4214 4881 11647
= 11641 4885
refl 11640
law 11650
subst 11649 59 64 6490 11651
subst 11642 11643 11616 11648 11652
spec 11537 1 11543
subst 11639 11640 11616 11653 11654
= 11427 64
refl 11610
law 11657
subst 11656 733 11445 11555 11658
subst 11636 11637 11616 11655 11659
refl 11611
law 11661
subst 11635 11610 11616 11660 11662
subst 11615 11617 11563 11634 11663
refl 11612
law 11665
subst 11614 11611 11563 11664 11666
+ 1 11428
= 11429 11668
+ 11403 11611
refl 11670
law 11671
subst 11669 11403 5168 11494 11672
subst 11437 11612 11564 11667 11673
subst 11437 11564 11440 11609 11674
subst 11437 11440 11441 11561 11675
subst 11431 113 17 11436 11676
subst 11421 733 127 11426 11677
mp 11417 11418 11678
intro 11679
mp 11414 1172 11680
intro 11681
gen 11682
mp 116 1172 11683
intro 11684
dne 11685
mp 11408 1172 11686
intro 11687
gen 11688
mp 131 1172 11689
intro 11690
dne 11691
intro 11692
intro 11693
gen 11694
gen 11695
gen 11696
gen 11697
mp 158 11402 11698
intro 11699
+ 225 112
+ 11701 1
= 11702 133
imp 11703 89
all 11704
imp 11705 89
+ 442 127
+ 11707 1
= 11708 11701
imp 11709 89
all 11710
imp 11711 89
+ 11701 8
= 11713 133
spec 11710 8 1172
+ 11707 18
= 11716 2763
+ 4170 1
= 11716 11718
= 11716 1
+ 112 225
+ 5 11721
+ 1 11722
+ 733 113
+ 4170 2564
= 1 11725
= 11725 1
+ 11445 2763
+ 11447 11367
= 11729 1
+ 1 11721
+ 5 11731
spec 32 11721 4661
+ 225 2763
+ 5 11734
+ 442 11367
+ 17 11736
= 11737 25
= 11736 1
+ 1 11701
+ 5 11707
= 11741 8
spec 4496 112 4497
refl 11740
law 11744
subst 11742 11701 11721 11743 11745
+ 442 8
+ 5 2486
= 11747 11748
+ 479 8
+ 5 2501
= 11750 11751
all 11752
spec 34 225 1172
spec 11753 1 11754
spec 11749 112 11755
subst 11739 11740 11731 11746 11756
refl 11735
law 11758
subst 11738 11734 11731 11757 11759
+ 11447 1
+ 17 2486
= 11761 11762
spec 4290 225 4291
spec 11763 2763 11764
subst 11730 11735 11732 11760 11765
subst 11730 11732 11723 11733 11766
+ 11445 113
+ 11447 2564
= 11769 11761
refl 11768
law 11771
subst 11770 113 2763 11004 11772
+ 1 2564
= 11725 11774
refl 11724
law 11776
subst 11775 733 11445 11555 11777
subst 11727 11768 11728 11773 11778
subst 11727 11728 11723 11767 11779
subst 11726 11724 11723 11780 11777
+ 11721 13
+ 127 442
+ 11783 4343
= 11784 1
+ 1 11445
+ 112 11786
+ 5 11447
+ 127 11788
= 11789 1
+ 112 11445
+ 1 11791
+ 127 11447
+ 5 11793
= 11794 8
+ 127 25
= 11796 11353
spec 4804 5 4805
spec 11797 225 11798
refl 11792
law 11800
subst 11795 11791 11722 11799 11801
spec 4814 11445 4815
subst 11790 11792 11723 11802 11803
+ 225 13
+ 112 11805
+ 442 4343
+ 127 11807
= 11808 128
= 11807 1
+ 1 733
+ 5 4170
= 11812 8
refl 11811
law 11814
subst 11813 733 11445 11555 11815
spec 11749 5 11755
subst 11810 11811 11786 11816 11817
refl 11806
law 11819
subst 11809 11805 11786 11818 11820
+ 11783 1
+ 127 2486
= 11822 11823
+ 733 1
= 11825 4801
all 11826
spec 23 112 1172
spec 11827 225 11828
spec 11824 13 11829
subst 11785 11806 11787 11821 11830
subst 11785 11787 11723 11804 11831
+ 11721 8
+ 11783 18
= 11834 11822
refl 11833
law 11836
subst 11835 8 13 4603 11837
+ 1 18
= 11716 11839
refl 11713
law 11841
subst 11840 11701 11721 11743 11842
subst 11720 11833 11782 11838 11843
subst 11720 11782 11723 11832 11844
subst 11720 11723 11724 11781 11845
subst 11719 113 17 11436 11846
subst 11717 733 127 11426 11847
mp 11714 11715 11848
intro 11849
mp 11712 1172 11850
intro 11851
gen 11852
mp 116 1172 11853
intro 11854
dne 11855
mp 11706 1172 11856
intro 11857
gen 11858
mp 131 1172 11859
intro 11860
dne 11861
intro 11862
intro 11863
gen 11864
gen 11865
gen 11866
gen 11867
mp 145 11700 11868
intro 11869
= 4812 17
spec 8868 8 1172
+ 225 18
= 11873 1
= 11873 13
= 1 2424
subst 11876 2564 112 1172 2571
refl 112
law 11878
subst 6228 112 2564 11877 11879
+ 1 11367
+ 2424 5
= 1 11882
= 11882 1
+ 2760 5
= 11885 1
+ 5 4337
spec 32 127 4661
+ 17 733
= 11889 25
spec 4568 1 4569
refl 4813
law 11892
subst 11890 128 4337 11891 11893
+ 2760 1
+ 17 2474
= 11895 11896
spec 4290 127 4291
spec 11897 1 11898
subst 11886 4813 11887 11894 11899
subst 11886 11887 11881 11888 11900
= 11882 13
spec 4568 5 4569
refl 5120
law 11904
subst 11902 2564 11367 11903 11905
subst 11884 11376 11881 11901 11906
subst 11883 5120 11881 11907 11905
+ 127 13
+ 225 4343
= 11910 1
+ 5 2424
= 11912 8
refl 11774
law 11914
subst 11913 2564 11367 11903 11915
all 11749
spec 34 127 1172
spec 11917 1 11918
spec 4803 5 11919
subst 11911 11774 11881 11916 11920
= 11873 2474
refl 4812
law 11923
subst 11922 8 13 4603 11924
subst 11874 11909 11881 11921 11925
subst 11874 11881 5120 11908 11926
subst 11875 2564 112 11880 11927
subst 11874 113 17 11436 11928
mp 11871 11872 11929
intro 11930
mp 8870 1172 11931
intro 11932
gen 11933
mp 116 1172 11934
intro 11935
dne 11936
mp 3834 1172 11937
intro 11938
gen 11939
mp 116 1172 11940
intro 11941
dne 11942
intro 11943
intro 11944
gen 11945
gen 11946
gen 11947
mp 126 11870 11948
intro 11949
= 7015 1
spec 106 0 1172
= 7017 1
subst 11953 5 1 1172 7021
mp 11951 11952 11954
intro 11955
intro 11956
gen 11957
gen 11958
mp 111 11950 11959
intro 11960
= 7042 193
spec 100 51 1172
= 1 6
subst 11964 193 413 7061 11163
subst 7046 413 193 11965 7044
mp 11962 11963 11966
intro 11967
gen 11968
mp 103 11961 11969
intro 11970
spec 95 1 1172
spec 3 1 1172
mp 3 11972 11973
intro 11974
gen 11975
mp 98 11971 11976
intro 11977
= 7047 1
spec 90 0 1172
mp 11979 11980 7051
intro 11981
gen 11982
mp 93 11978 11983
intro 11984
* 69 193
* 5 193
* 17 11987
= 11986 11988
imp 84 11989
all 11990
* 59 0
* 1 0
* 5 11993
= 11992 11994
ind 84
* 69 0
= 11997 1
* 5 0
* 17 0
= 12000 70
= 1 11999
mul0 1
law 12003
refl 11993
law 12005
subst 12002 11993 0 12004 12006
refl 11999
law 12008
subst 12001 0 11993 12007 12009
= 1 12000
mul0 5
law 12012
subst 12011 11999 0 12013 12009
subst 8576 11999 11994 12010 12014
mul0 59
law 12016
subst 11998 0 11994 12015 12017
mp 11995 11996 12018
* 626 6
= 12020 1
+ 82 69
* 626 5
+ 12023 626
= 12024 1
+ 83 69
+ 7737 626
= 12027 1
+ 59 5
* 17 12029
+ 69 17
* 112 12031
= 12032 570
* 17 6
= 1 12034
mulS 5 1
law 12036
refl 11987
law 12038
subst 12035 11987 12029 12037 12039
refl 12030
law 12041
subst 12033 12029 11987 12040 12042
= 1 12032
+ 69 1
* 112 12045
+ 7737 570
= 12046 12047
spec 5256 59 5257
spec 12048 5 12049
subst 12044 12030 12026 12050 12042
subst 12028 12030 11988 12043 12051
= 12024 6795
refl 12022
law 12054
subst 12053 82 83 1172 12055
subst 12025 12026 11988 12052 12056
mulS 69 1
law 12058
subst 12021 12022 11988 12057 12059
intro 12060
gen 12061
mp 11991 12019 12062
gen 12063
gen 12064
mp 87 11985 12065
intro 12066
+ 112 17
* 12068 5
= 12069 1
* 1 18
* 5 12068
= 12072 1
+ 6398 64
+ 5028 5052
= 12075 1
+ 70 64
+ 148 5052
+ 148 1
= 12078 12079
spec 66 1 1172
spec 65 5 12081
refl 12077
law 12083
subst 12080 64 59 12082 12084
+ 1 5052
= 12075 12086
spec 65 17 12081
refl 12074
law 12089
subst 12087 6398 70 12088 12090
subst 12076 12077 77 12085 12091
* 5 113
+ 5028 59
= 12093 12094
spec 73 17 4439
spec 12095 5 12096
subst 12073 12074 77 12092 12097
* 12068 1
* 1 12068
= 12099 12100
spec 66 18 1172
spec 12101 1 12102
subst 12070 12071 77 12098 12103
gen 12104
gen 12105
gen 12106
mp 81 12067 12107
intro 12108
* 17 11187
* 17 193
+ 69 12111
= 12110 12112
imp 72 12113
all 12114
* 5 7047
+ 59 11999
= 12116 12117
ind 72
* 17 7015
= 12120 1
= 69 1
+ 59 0
+ 69 0
= 12124 12045
refl 12123
law 12126
subst 12125 0 11999 12014 12127
= 1 12124
add0 59
law 12130
subst 12129 12123 59 12131 12127
subst 12122 12123 12117 12128 12132
= 12120 70
refl 12116
law 12135
subst 12134 7047 1 7051 12136
subst 12121 59 12117 12133 12137
mp 12118 12119 12138
* 112 11201
= 12140 1
* 17 9
s 18
* 112 12143
= 12144 1
+ 68 17
* 112 18
+ 12147 112
= 12148 1
+ 71 17
+ 626 148
+ 12151 112
= 12152 1
+ 70 17
+ 69 12154
+ 148 112
+ 626 12156
+ 626 1
= 12157 12158
* 112 6
= 1 12160
mulS 17 1
law 12162
refl 12111
law 12164
subst 12161 12111 12154 12163 12165
refl 12155
law 12167
subst 12159 12154 12111 12166 12168
+ 12151 1
+ 626 12079
= 12170 12171
+ 5023 5
+ 12173 1
+ 5023 8
= 12174 12175
all 12176
spec 23 69 1172
spec 12177 70 12178
spec 12172 17 12179
subst 12153 12155 12112 12169 12180
= 12148 2763
refl 12146
law 12183
subst 12182 68 71 1172 12184
subst 12149 12150 12112 12181 12185
mulS 17 8
law 12187
subst 12145 12146 12112 12186 12188
= 12140 570
addS 5 1
law 12191
refl 12110
law 12193
subst 12190 11187 9 12192 12194
subst 12141 12142 12112 12189 12195
intro 12196
gen 12197
mp 12115 12139 12198
gen 12199
gen 12200
mp 75 12109 12201
intro 12202
= 11987 9820
imp 65 12204
all 12205
= 11993 48
ind 65
= 11999 1
* 0 5
= 1 12210
spec 49 1 1172
refl 48
law 12213
subst 12211 48 0 12212 12214
subst 12209 0 48 12215 12004
mp 12207 12208 12216
= 12034 1
= 12031 1
+ 64 5
= 1 1850
spec 62 1 1172
spec 61 5 12222
refl 9820
law 12224
subst 12221 9820 12220 12223 12225
= 12031 42
refl 12029
law 12228
subst 12227 59 64 1172 12229
subst 12219 12220 9820 12226 12230
subst 12218 12029 9820 12231 12037
intro 12232
gen 12233
mp 12206 12217 12234
gen 12235
mp 67 12203 12236
intro 12237
* 6 193
+ 11987 193
= 12239 12240
imp 61 12241
all 12242
+ 11993 0
= 9961 12244
ind 61
= 9965 1
+ 11999 0
= 1 12248
add0 11993
law 12250
refl 12244
law 12252
subst 12249 12244 11993 12251 12253
subst 8576 11993 12244 12254 12007
subst 12247 0 12244 12255 9969
mp 12245 12246 12256
* 168 6
= 12258 1
+ 362 168
= 12260 1
+ 60 6
+ 69 5
+ 12263 168
= 12264 1
+ 60 5
s 12266
+ 12263 17
s 12268
= 12269 1
+ 12029 1
s 12271
+ 12031 5
s 12273
= 12274 1
+ 12029 193
+ 12031 6
= 12277 11189
refl 12276
law 12279
subst 12278 12029 11987 12040 12280
= 1 12277
addS 12029 1
law 12283
subst 12282 12276 12272 12284 12280
subst 12275 12276 12240 12281 12285
= 12269 193
+ 12263 1
+ 12045 5
= 12288 12289
+ 716 1
+ 12158 5
= 12291 12292
all 12293
spec 29 59 1172
spec 12294 1 12295
spec 12290 5 12296
refl 12267
law 12298
subst 12287 12266 12271 12297 12299
subst 12270 12272 12240 12286 12300
addS 60 5
law 12302
subst 12265 12267 12240 12301 12303
= 12260 11193
subst 12305 58 60 1172 10089
subst 12261 12262 12240 12304 12306
mulS 6 1
law 12308
subst 12259 10087 12240 12307 12309
intro 12310
gen 12311
mp 12243 12257 12312
gen 12313
mp 63 12238 12314
intro 12315
* 51 193
= 12317 193
imp 56 12318
all 12319
* 51 0
= 12321 0
ind 56
mul0 51
law 12324
mp 12322 12323 12325
* 51 6
= 12327 1
+ 55 51
+ 343 51
= 12330 1
+ 55 0
s 12332
+ 343 0
s 12334
= 12335 1
s 55
= 344 193
refl 12337
law 12339
subst 12338 55 1 1172 12340
= 12335 193
add0 55
law 12343
refl 12333
law 12345
subst 12342 12332 55 12344 12346
subst 12336 12337 193 12341 12347
addS 55 0
law 12349
subst 12331 12333 193 12348 12350
mulS 51 1
law 12352
subst 12328 12329 193 12351 12353
intro 12354
gen 12355
mp 12320 12326 12356
mp 57 12316 12357
intro 12358
= 4385 1
+ 11993 1
+ 11999 5
= 12362 1
= 12362 13
refl 12361
law 12365
subst 12364 11993 0 12004 12366
subst 12363 2 1 11973 12367
mulS 1 0
law 12369
subst 12360 12361 1 12368 12370
gen 12371
mp 54 12359 12372
intro 12373
* 0 193
= 12375 0
imp 49 12376
all 12377
* 0 0
= 12379 0
ind 49
mul0 0
law 12382
mp 12380 12381 12383
* 0 6
= 12385 1
+ 48 0
+ 12210 0
= 12388 1
add0 48
law 12390
subst 12389 48 0 1172 12391
mulS 0 1
law 12393
subst 12386 12387 0 12392 12394
intro 12395
gen 12396
mp 12378 12384 12397
mp 50 12374 12398
intro 12399
= 113 25
imp 12401 9227
= 128 8
= 127 5
imp 12403 12404
all 12405
spec 40 17 1172
spec 12406 5 12407
spec 12402 1 12408
= 135 1
= 11249 1
spec 14 5 7043
subst 12411 13 8 12412 1172
subst 12410 42 8 12413 11285
mp 36 12409 12414
intro 12415
gen 12416
gen 12417
gen 12418
mp 47 12400 12419
intro 12420
+ 17 193
= 12422 11187
imp 12423 37
imp 38 12424
all 12425
= 7015 7047
imp 12427 104
ind 38
subst 11953 7047 1 7051 1172
subst 1831 7015 1 12430 11206
intro 12431
mp 12428 12429 12432
= 11244 9
inj 25 8
law 12435
+ 112 6
= 12437 1
subst 12438 11187 9 12192 1172
= 1 12437
addS 17 1
law 12441
refl 12422
law 12443
subst 12440 12422 11244 12442 12444
subst 11247 12422 9 12439 12445
mp 12434 12436 12446
mp 36 1172 12447
intro 12448
intro 12449
gen 12450
mp 12426 12433 12451
gen 12452
gen 12453
mp 41 12421 12454
intro 12455
+ 112 18
= 12457 1
+ 12068 5
= 12459 1
+ 4343 1
+ 17 112
+ 12462 1
= 12463 5098
spec 4290 17 4291
spec 12464 1 12465
= 12459 13
spec 2764 5 2765
refl 19
law 12469
subst 12467 18 4343 12468 12470
subst 12460 12461 31 12466 12471
= 1 12459
+ 12068 1
= 12474 5097
spec 5122 5 5123
spec 12475 1 12476
subst 12473 19 20 12477 12470
subst 12458 19 31 12472 12478
gen 12479
gen 12480
gen 12481
mp 35 12456 12482
intro 12483
+ 17 13
+ 135 17
= 1 12486
spec 5122 1 5123
spec 4289 5 12488
refl 26
law 12490
subst 12487 26 12485 12489 12491
= 12457 113
refl 20
law 12494
subst 12493 8 13 4603 12495
subst 12458 12485 26 12492 12496
subst 12460 20 26 12497 12477
gen 12498
gen 12499
gen 12500
mp 30 12484 12501
intro 12502
+ 18 193
+ 17 11187
= 12504 12505
imp 21 12506
all 12507
+ 8 0
+ 5 7047
= 12509 12510
ind 21
+ 18 0
= 12513 1
= 18 25
= 1 7015
refl 7047
law 12517
subst 12516 7047 1 7051 12518
refl 8
law 12520
subst 12515 1 7047 12519 12521
add0 8
law 12523
subst 12514 8 12510 12522 12524
mp 12511 12512 12525
+ 12068 6
= 12527 1
s 19
s 12459
= 12530 1
s 20
s 12457
= 12533 1
+ 17 9
+ 112 12143
= 12536 113
= 1 11201
subst 12538 11187 9 12192 11217
refl 12535
law 12540
subst 12537 9 11187 12539 12541
= 1 12536
addS 17 8
law 12544
subst 12543 12535 12532 12545 12541
subst 12534 12535 12505 12542 12546
= 12530 193
refl 12529
law 12549
subst 12548 19 20 1172 12550
subst 12531 12532 12505 12547 12551
addS 18 1
law 12553
subst 12528 12529 12505 12552 12554
intro 12555
gen 12556
mp 12508 12526 12557
gen 12558
gen 12559
mp 24 12503 12560
intro 12561
= 11187 6985
imp 14 12563
all 12564
= 7047 2
ind 14
+ 0 5
= 1 12568
refl 2
law 12570
subst 12569 2 1 11973 12571
subst 11951 1 2 12572 7051
mp 12566 12567 12573
= 12143 1
s 13
= 1 6988
spec 11 1 1172
spec 10 5 12578
subst 12577 6985 12576 12579 7063
= 12143 193
refl 9
law 12582
subst 12581 8 13 1172 12583
subst 12575 12576 6985 12580 12584
subst 11202 9 6985 12585 12192
intro 12586
gen 12587
mp 12565 12574 12588
gen 12589
mp 16 12562 12590
intro 12591
+ 6 193
s 11187
= 12593 12594
imp 10 12595
all 12596
+ 193 0
= 12598 7048
ind 10
+ 6 0
= 12601 1
subst 11138 1 7047 12519 11163
add0 193
law 12604
subst 12602 193 7048 12603 12605
mp 12599 12600 12606
+ 168 6
= 12608 1
s 7
s 6991
= 12611 1
s 9
s 12143
= 12614 193
refl 12613
law 12616
subst 12615 9 11187 12539 12617
= 12611 193
refl 12610
law 12620
subst 12619 7 9 1172 12621
subst 12612 12613 12594 12618 12622
addS 6 1
law 12624
subst 12609 12610 12594 12623 12625
intro 12626
gen 12627
mp 12597 12607 12628
gen 12629
mp 12 12592 12630
intro 12631
+ 0 193
= 12633 193
imp 3 12634
all 12635
+ 0 0
= 12637 0
ind 3
add0 0
law 12640
mp 12638 12639 12641
+ 0 6
= 12643 1
s 2
s 12568
= 12646 193
refl 12645
law 12648
subst 12647 2 1 1172 12649
addS 0 1
law 12651
subst 12644 12645 193 12650 12652
intro 12653
gen 12654
mp 12636 12642 12655
mp 4 12632 12656"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n0)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = ((Nat.succ n0) * n1))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n0))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2)))))))) → (n2 = ((Nat.succ n0) * n1))))))) :=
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
