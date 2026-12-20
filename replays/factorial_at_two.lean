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
= 24 2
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
s 2
+ 71 3
* 71 5
s 73
= 72 74
imp 75 9
all 76
imp 77 9
* 3 74
+ 79 2
= 13 80
imp 81 9
all 82
imp 83 9
imp 84 9
imp 78 85
imp 86 9
imp 87 9
imp 70 88
imp 89 9
imp 90 9
imp 22 91
imp 92 9
imp 93 9
all 94
imp 95 9
imp 96 9
all 97
imp 98 9"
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
= 759 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 51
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
= 169 758
imp 905 89
all 906
imp 907 89
imp 908 794
all 909
all 910
s 758
* 912 5
s 913
= 665 914
imp 915 89
all 916
imp 917 89
* 1 914
+ 919 112
= 17 920
imp 921 89
all 922
imp 923 89
imp 924 89
imp 918 925
imp 926 89
imp 927 89
imp 911 928
imp 929 89
imp 930 89
imp 774 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 936 89
all 937
imp 938 89
* 758 51
= 940 1
+ 51 51
= 1 758
= 1 942
= 942 1
+ 51 0
s 946
= 947 193
add0 51
law 949
refl 947
law 951
subst 948 946 51 950 952
addS 51 0
law 954
subst 945 947 758 953 955
refl 942
law 957
subst 944 942 758 956 958
refl 758
law 960
subst 943 758 942 959 961
* 942 51
= 963 1
* 51 51
+ 965 965
= 966 1
+ 51 965
= 968 216
hyp
spec 56 51 970
refl 968
law 972
subst 969 965 51 971 973
+ 1 965
= 966 975
refl 966
law 977
subst 976 965 51 971 978
subst 967 968 942 974 979
* 942 1
+ 55 55
= 981 982
+ 51 5
* 984 1
+ 55 59
= 985 986
all 987
spec 80 51 970
spec 988 51 989
spec 983 51 990
subst 964 966 942 980 991
= 940 52
refl 940
law 994
subst 993 758 942 959 995
subst 941 963 942 992 996
subst 941 942 758 962 997
= 665 879
imp 999 89
all 1000
imp 1001 89
+ 884 112
= 17 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1002 1008
imp 1009 89
imp 1010 89
imp 877 1011
imp 1012 89
imp 1013 89
imp 774 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
* 758 112
s 1023
+ 1024 1
= 1025 914
imp 1026 89
all 1027
imp 1028 89
+ 919 1023
= 17 1030
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
imp 1029 1035
imp 1036 89
imp 1037 89
imp 911 1038
imp 1039 89
imp 1040 89
imp 774 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1022 1049
spec 850 51 970
spec 1050 51 1051
mp 904 1052 970
subst 939 940 758 998 1053
intro 1054
= 665 761
imp 1056 89
all 1057
imp 1058 89
+ 766 112
= 17 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1059 1065
imp 1066 89
imp 1067 89
imp 858 1068
imp 1069 89
imp 1070 89
imp 774 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
* 51 112
s 1080
+ 1081 1
= 1082 879
imp 1083 89
all 1084
imp 1085 89
+ 884 1080
= 17 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 1086 1092
imp 1093 89
imp 1094 89
imp 877 1095
imp 1096 89
imp 1097 89
imp 774 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1079 1106
spec 850 0 970
spec 1107 51 1108
mp 870 1109 970
subst 1022 965 51 971 1110
mp 904 1055 1111
intro 1112
= 51 767
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
imp 765 1118
imp 1119 89
= 51 318
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
imp 307 1125
imp 1126 89
= 51 786
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 784 1132
imp 1133 89
imp 1127 1134
imp 855 1135
all 1136
all 1137
imp 1120 89
imp 1138 1139
imp 1140 89
imp 1141 89
imp 1120 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
spec 868 51 970
s 965
= 759 1149
imp 1150 89
all 1151
imp 1152 89
* 1 1149
+ 1154 51
= 51 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 1153 1160
imp 1161 89
* 168 51
s 1163
= 7 1164
imp 1165 89
all 1166
imp 1167 89
* 1 1164
+ 1169 5
= 51 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
imp 1168 1175
imp 1176 89
* 778 51
s 1178
= 777 1179
imp 1180 89
all 1181
imp 1182 89
* 1 1179
+ 1184 775
= 51 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1183 1190
imp 1191 89
imp 1177 1192
imp 855 1193
all 1194
all 1195
imp 1162 89
imp 1196 1197
imp 1198 89
imp 1199 89
imp 1162 1200
imp 1201 89
spec 1145 51 970
+ 758 0
= 1204 1149
spec 1151 0 970
= 1204 1
= 1 1149
= 1149 1
= 1149 193
refl 1149
law 1211
subst 1210 965 51 971 1212
subst 1209 758 942 959 1213
subst 1208 1149 942 1214 1212
+ 942 0
add0 942
law 1217
+ 1 0
= 1204 1219
refl 1204
law 1221
subst 1220 758 942 959 1222
subst 1207 1216 942 1218 1223
subst 1207 942 1149 1215 1224
mp 1205 1206 1225
intro 1226
mp 1153 970 1227
* 0 1149
+ 1229 51
= 51 1230
spec 1157 0 970
= 1 1230
= 1230 1
+ 0 51
spec 3 51 970
+ 1 51
= 1230 1237
= 1229 1
* 0 942
spec 49 942 970
= 1229 48
refl 1229
law 1243
subst 1242 1149 942 1214 1244
subst 1239 1240 0 1241 1245
refl 1230
law 1247
subst 1238 1229 0 1246 1248
subst 1234 1235 51 1236 1249
subst 1233 1230 51 1250 1248
mp 1231 1232 1251
intro 1252
mp 1159 1228 1253
intro 1254
mp 1162 970 1255
= 169 17
imp 1257 89
all 1258
imp 1259 89
spec 181 5 970
= 2 17
imp 1262 89
all 1263
imp 1264 89
= 665 0
imp 1266 89
all 1267
imp 1268 89
= 665 5
imp 1270 89
all 1271
imp 1272 89
imp 97 1273
imp 1269 1274
= 562 17
imp 1276 89
all 1277
imp 1278 89
= 562 5
imp 1280 89
all 1281
imp 1282 89
imp 108 1283
imp 1279 1284
all 1285
spec 125 6 970
spec 1286 0 1287
spec 1275 5 1288
mp 855 1289 970
spec 97 5 970
mp 1265 1290 1291
mp 1260 1261 1292
intro 1293
dne 1294
intro 1295
intro 1296
gen 1297
gen 1298
mp 1196 970 1299
mp 1162 1300 1255
intro 1301
mp 1199 1256 1302
intro 1303
mp 1202 1203 1304
intro 1305
mp 1147 1148 1306
intro 1307
mp 870 1113 1308
intro 1309
s 519
= 169 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 794
all 1316
all 1317
* 563 127
s 1319
+ 1320 1
s 563
* 1322 5
s 1323
= 1321 1324
imp 1325 89
all 1326
imp 1327 89
* 1 1324
+ 1329 1319
= 17 1330
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1328 1335
imp 1336 89
imp 1337 89
imp 1318 1338
imp 1339 89
imp 1340 89
imp 774 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
s 690
= 169 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 794
all 1355
all 1356
* 810 364
s 1358
+ 1359 1
s 810
* 1361 5
s 1362
= 1360 1363
imp 1364 89
all 1365
imp 1366 89
* 1 1363
+ 1368 1358
= 17 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1367 1374
imp 1375 89
imp 1376 89
imp 1357 1377
imp 1378 89
imp 1379 89
imp 774 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
= 7 381
imp 1389 89
all 1390
imp 1391 89
* 1 381
+ 1393 5
= 512 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1392 1399
imp 1400 89
imp 1401 325
imp 1354 1402
all 1403
all 1404
imp 1405 89
imp 1376 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
all 1412
s 1311
* 1414 5
s 1415
= 665 1416
imp 1417 89
all 1418
imp 1419 89
* 1 1416
+ 1421 112
= 17 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1420 1427
imp 1428 89
s 723
= 169 1430
imp 1431 89
all 1432
imp 1433 89
imp 528 325
imp 1434 1435
all 1436
all 1437
imp 1438 89
imp 1429 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
* 283 17
= 723 692
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
imp 689 1453
imp 1454 89
imp 1455 325
imp 683 1456
all 1457
all 1458
imp 1459 89
imp 679 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
all 1468
all 1469
spec 715 5 970
spec 1470 1 1471
spec 713 283 1472
spec 1447 1448 1473
imp 1434 794
all 1475
all 1476
* 1311 512
s 1478
+ 1479 1
= 1480 1416
imp 1481 89
all 1482
imp 1483 89
+ 1421 1478
= 17 1485
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
imp 1484 1490
imp 1491 89
imp 1492 89
imp 1477 1493
imp 1494 89
imp 1495 89
imp 774 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
v n10
s 1505
= 169 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 794
all 1511
all 1512
* 1350 519
s 1514
+ 1515 1
s 1350
* 1517 5
s 1518
= 1516 1519
imp 1520 89
all 1521
imp 1522 89
* 1 1519
+ 1524 1514
= 17 1525
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
imp 1523 1530
imp 1531 89
imp 1532 89
imp 1513 1533
imp 1534 89
imp 1535 89
imp 774 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
= 112 767
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 765 1549
imp 1550 89
= 364 318
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 307 1556
imp 1557 89
= 364 786
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 784 1563
imp 1564 89
imp 1558 1565
imp 1434 1566
all 1567
all 1568
= 112 1485
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1484 1574
imp 1575 89
imp 1576 89
imp 1569 1577
imp 1578 89
imp 1579 89
imp 1551 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
spec 1542 5 970
spec 1583 1 970
= 759 1081
imp 1588 89
all 1589
imp 1590 89
* 1 1081
+ 1592 51
= 127 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1591 1598
imp 1599 89
= 216 810
imp 1601 89
all 1602
imp 1603 89
= 216 1311
imp 1605 89
all 1606
imp 1607 89
* 51 127
s 1609
= 7 1610
imp 1611 89
all 1612
imp 1613 89
* 1 1610
+ 1615 5
= 364 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1614 1621
imp 1622 89
* 51 17
s 1624
= 7 1625
imp 1626 89
all 1627
imp 1628 89
* 1 1625
+ 1630 5
= 112 1631
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1629 1636
imp 1637 89
imp 1623 1638
imp 1608 1639
spec 1404 0 970
spec 1640 51 1641
spec 220 364 970
mp 1604 1642 1643
mp 1600 1644 970
mp 774 970 1645
= 5 519
imp 1647 89
= 169 690
imp 1649 89
all 1650
imp 1651 89
* 778 364
s 1653
= 777 1654
imp 1655 89
all 1656
imp 1657 89
* 1 1654
+ 1659 775
= 512 1660
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 1658 1665
imp 1666 89
+ 778 1
= 1668 1350
imp 1669 89
all 1670
imp 1671 89
s 283
+ 1673 1
= 1674 1430
imp 1675 89
all 1676
imp 1677 89
* 1673 512
s 1679
= 7 1680
imp 1681 89
all 1682
imp 1683 89
* 1 1680
+ 1685 5
= 519 1686
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
imp 1684 1691
imp 1692 89
* 1673 127
s 1694
= 7 1695
imp 1696 89
all 1697
imp 1698 89
* 1 1695
+ 1700 5
= 364 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1699 1706
imp 1707 89
imp 1693 1708
imp 1678 1709
imp 699 1401
imp 1510 1711
all 1712
spec 1713 6 970
spec 1710 58 1714
= 1674 6
imp 1716 89
all 1717
imp 1718 89
imp 1273 1719
spec 175 6 970
spec 1720 519 1721
mp 1652 1722 970
mp 1672 1715 1723
= 665 723
imp 1725 89
all 1726
imp 1727 89
* 283 512
s 1729
= 7 1730
imp 1731 89
all 1732
imp 1733 89
* 1 1730
+ 1735 5
= 519 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1734 1741
imp 1742 89
* 283 5
s 1744
+ 1745 1
= 1746 1680
imp 1747 89
all 1748
imp 1749 89
+ 1685 1744
= 519 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1750 1756
imp 1757 89
imp 1743 1758
imp 1728 1759
= 169 1505
imp 1761 89
all 1762
imp 1763 89
* 778 519
s 1765
= 777 1766
imp 1767 89
all 1768
imp 1769 89
* 1 1766
+ 1771 775
= 690 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1770 1777
imp 1778 89
imp 699 1779
imp 1764 1780
all 1781
spec 1782 5 970
spec 1760 1 1783
mp 1652 1784 970
all 1713
v n11
s 1787
= 169 1788
imp 1789 89
all 1790
imp 1791 89
imp 1792 733
all 1793
all 1794
= 665 1430
imp 1796 89
all 1797
imp 1798 89
imp 624 1743
imp 1799 1800
imp 1795 1801
v n12
s 1803
= 169 1804
imp 1805 89
all 1806
imp 1807 89
* 168 723
s 1809
= 7 1810
imp 1811 89
all 1812
imp 1813 89
* 1 1810
+ 1815 5
= 1505 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1814 1821
imp 1822 89
imp 1823 699
imp 1808 1824
all 1825
all 1826
imp 1401 699
imp 1510 1828
imp 1827 1829
all 1830
* 168 1505
s 1832
= 7 1833
imp 1834 89
all 1835
imp 1836 89
* 1 1833
+ 1838 5
= 1787 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1837 1844
imp 1845 89
imp 1846 732
imp 511 1847
all 1848
all 1849
imp 528 732
imp 740 1851
imp 1850 1852
all 1853
all 1854
* 168 1787
s 1856
= 7 1857
imp 1858 89
all 1859
imp 1860 89
* 1 1857
+ 1862 5
= 1803 1863
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 1861 1868
imp 1869 89
= 1505 521
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 518 1875
imp 1876 89
imp 1870 1877
imp 511 1878
all 1879
all 1880
= 690 643
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 641 1886
imp 1887 89
imp 1888 1823
imp 740 1889
imp 1881 1890
all 1891
all 1892
all 1893
* 168 1803
s 1895
= 7 1896
imp 1897 89
all 1898
imp 1899 89
v n13
* 1 1896
+ 1902 5
= 1901 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1900 1908
imp 1909 89
imp 1910 528
imp 511 1911
all 1912
all 1913
imp 747 1846
imp 740 1915
imp 1914 1916
all 1917
all 1918
all 1919
all 1920
v n14
= 1922 725
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 722 1927
imp 1928 89
imp 1929 528
imp 511 1930
all 1931
all 1932
= 1803 521
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
imp 518 1938
imp 1939 89
imp 747 1940
imp 740 1941
imp 1933 1942
all 1943
all 1944
all 1945
all 1946
all 1947
spec 756 364 970
spec 1948 127 1949
spec 1921 112 1950
spec 1894 17 1951
spec 1855 1311 1952
spec 1831 5 1953
spec 1802 1 1954
mp 1786 1955 970
mp 1354 1956 970
mp 325 1957 970
mp 1401 1785 1958
mp 1667 1724 1959
intro 1960
= 25 690
imp 1962 89
all 1963
imp 1964 89
= 17 1
imp 1966 89
imp 1967 1273
imp 121 1968
spec 210 5 970
spec 1969 519 1970
= 665 6
imp 1972 89
all 1973
imp 1974 89
imp 1975 121
spec 252 5 970
spec 1976 519 1977
mp 1354 1978 970
mp 1965 1971 1979
mp 1648 1980 970
mp 1652 1961 1981
mp 793 970 1982
intro 1983
* 6 17
s 1985
+ 1986 1
s 6
* 1988 127
s 1989
= 1987 1990
imp 1991 89
all 1992
imp 1993 89
* 1 1990
+ 1995 1985
= 364 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 1994 2001
imp 2002 89
= 1 17
refl 5
law 2005
subst 2004 5 519 970 2006
* 1430 5
s 2008
+ 2009 1
s 1430
* 2011 127
s 2012
= 2010 2013
imp 2014 89
all 2015
imp 2016 89
* 1 2013
+ 2018 2008
= 364 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 2017 2024
imp 2025 89
* 1350 112
s 2027
= 7 2028
imp 2029 89
all 2030
imp 2031 89
* 1 2028
+ 2033 5
= 127 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
imp 2032 2039
imp 2040 89
+ 1311 1
= 2042 2028
imp 2043 89
all 2044
imp 2045 89
+ 2033 519
= 127 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2046 2052
imp 2053 89
+ 1350 1
* 1430 127
s 2056
= 2055 2057
imp 2058 89
all 2059
imp 2060 89
* 1 2057
+ 2062 690
= 364 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2061 2068
imp 2069 89
= 7 2057
imp 2071 89
all 2072
imp 2073 89
+ 2062 5
= 364 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2074 2080
imp 2081 89
= 519 1
imp 2082 2083
imp 2070 2084
* 1506 364
s 2086
= 169 2087
imp 2088 89
all 2089
imp 2090 89
* 1 2087
+ 2092 17
= 512 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2091 2098
imp 2099 89
= 7 2087
imp 2101 89
all 2102
imp 2103 89
+ 2092 5
= 512 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2104 2110
imp 2111 89
imp 2112 104
imp 2100 2113
all 2114
= 169 1730
imp 2116 89
all 2117
imp 2118 89
+ 1735 17
= 519 2120
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
imp 2119 2125
imp 2126 89
imp 1743 104
imp 2127 2128
all 2129
all 2130
= 690 462
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 460 2136
imp 2137 89
= 690 617
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
imp 616 2143
imp 2144 89
imp 2145 104
imp 2138 2146
all 2147
all 2148
all 2149
spec 630 112 970
spec 2150 17 2151
spec 2131 519 2152
spec 2115 512 2153
spec 2085 1 2154
* 1350 364
s 2156
= 2042 2157
imp 2158 89
all 2159
imp 2160 89
* 1 2157
+ 2162 519
= 512 2163
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
imp 2161 2168
imp 2169 89
= 2055 1350
imp 2171 89
all 2172
imp 2173 89
+ 1430 1
= 2175 1430
imp 2176 89
all 2177
imp 2178 89
* 1430 512
s 2180
= 7 2181
imp 2182 89
all 2183
imp 2184 89
* 1 2181
+ 2186 5
= 519 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2185 2192
imp 2193 89
imp 2194 2082
imp 2179 2195
spec 1713 519 970
spec 2196 512 2197
spec 92 1311 970
mp 2174 2198 2199
mp 2170 2200 970
mp 2054 2155 2201
= 169 425
imp 2203 89
all 2204
imp 2205 89
* 1 425
+ 2207 17
= 364 2208
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
imp 2206 2213
imp 2214 89
subst 2215 5 519 970 970
mp 2041 2202 2216
subst 2026 512 1 2217 970
subst 2003 519 5 2007 2218
mp 793 970 2219
intro 2220
mp 1648 1984 2221
intro 2222
dne 2223
intro 2224
intro 2225
gen 2226
gen 2227
mp 1357 970 2228
mp 1376 2229 970
intro 2230
mp 1379 1646 2231
intro 2232
mp 1382 1587 2233
intro 2234
mp 1585 1586 2235
intro 2236
intro 2237
mp 1405 970 970
intro 2239
intro 2240
mp 1407 970 2241
intro 2242
dne 2243
mp 1405 2238 2244
intro 2245
mp 1376 970 970
intro 2247
intro 2248
mp 1407 970 2249
intro 2250
dne 2251
mp 1376 2246 2252
intro 2253
mp 1408 2254 970
mp 1544 970 2255
intro 2256
gen 2257
mp 1410 970 2258
intro 2259
dne 2260
mp 1504 970 2261
intro 2262
gen 2263
mp 1413 1474 2264
intro 2265
dne 2266
intro 2267
mp 679 970 970
intro 2269
intro 2270
mp 799 970 2271
intro 2272
dne 2273
mp 679 2268 2274
intro 2275
mp 797 970 970
intro 2277
intro 2278
mp 799 970 2279
intro 2280
dne 2281
mp 797 2276 2282
intro 2283
mp 800 970 970
intro 2285
intro 2286
mp 802 970 2287
intro 2288
dne 2289
mp 800 2284 2290
intro 2291
mp 774 970 970
intro 2293
intro 2294
mp 802 970 2295
intro 2296
dne 2297
mp 774 2292 2298
intro 2299
mp 803 2300 970
mp 1388 970 2301
intro 2302
gen 2303
mp 805 970 2304
intro 2305
dne 2306
mp 1349 970 2307
intro 2308
gen 2309
mp 808 970 2310
intro 2311
dne 2312
intro 2313
gen 2314
gen 2315
mp 851 1310 2316
intro 2317
* 283 519
s 2319
= 7 2320
imp 2321 89
all 2322
imp 2323 89
* 1 2320
+ 2325 5
= 690 2326
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
imp 2324 2331
imp 2332 89
imp 2333 89
all 2334
imp 732 89
all 2336
imp 2337 89
= 1505 318
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 307 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
all 2348
spec 335 512 970
spec 2349 364 2350
spec 2338 5 2351
= 169 2320
imp 2353 89
all 2354
imp 2355 89
+ 2325 17
= 690 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 2356 2362
imp 2363 89
* 561 690
s 2365
= 7 2366
imp 2367 89
all 2368
imp 2369 89
* 1 2366
+ 2371 5
= 723 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
imp 2370 2377
imp 2378 89
= 169 384
imp 2380 89
all 2381
imp 2382 89
* 1 384
+ 2384 17
= 512 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
imp 2383 2390
imp 2391 89
= 7 384
imp 2393 89
all 2394
imp 2395 89
+ 2384 5
= 512 2397
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 2396 2402
imp 2403 89
* 561 512
s 2405
= 169 2406
imp 2407 89
all 2408
imp 2409 89
* 1 2406
+ 2411 17
= 519 2412
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 2410 2417
imp 2418 89
= 7 2406
imp 2420 89
all 2421
imp 2422 89
+ 2411 5
= 519 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2423 2429
imp 2430 89
imp 2431 104
imp 2419 2432
* 563 519
s 2434
= 169 2435
imp 2436 89
all 2437
imp 2438 89
* 1 2435
+ 2440 17
= 690 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2439 2446
imp 2447 89
= 7 2435
imp 2449 89
all 2450
imp 2451 89
+ 2440 5
= 690 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2452 2458
imp 2459 89
imp 2460 104
imp 2448 2461
all 2462
* 283 690
s 2464
= 169 2465
imp 2466 89
all 2467
imp 2468 89
* 1 2465
+ 2470 17
= 723 2471
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 2469 2476
imp 2477 89
= 7 2465
imp 2479 89
all 2480
imp 2481 89
+ 2470 5
= 723 2483
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 2482 2488
imp 2489 89
imp 2490 104
imp 2478 2491
all 2492
all 2493
= 1505 462
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 460 2499
imp 2500 89
= 1505 617
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 616 2506
imp 2507 89
imp 2508 104
imp 2501 2509
all 2510
all 2511
all 2512
spec 630 364 970
spec 2513 127 2514
spec 2494 17 2515
spec 2463 1 2516
spec 2433 5 2517
= 665 127
imp 2519 89
all 2520
imp 2521 89
= 562 364
imp 2523 89
all 2524
imp 2525 89
imp 2379 2431
imp 2526 2527
imp 683 1824
all 2529
spec 2530 17 970
spec 2528 1 2531
mp 2522 2532 970
mp 2333 2533 970
mp 2404 2518 2534
mp 2392 2535 970
subst 2379 1 5 2536 970
mp 2364 970 2537
intro 2538
gen 2539
mp 2335 2352 2540
intro 2541
dne 2542
intro 2543
intro 2544
intro 2545
gen 2546
gen 2547
gen 2548
gen 2549
gen 2550
gen 2551
gen 2552
mp 757 2318 2553
intro 2554
imp 363 268
imp 229 2556
all 2557
+ 364 17
+ 2559 1
= 2560 5
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2558 2565
imp 2566 89
imp 2567 89
imp 229 2568
imp 2569 89
imp 2570 89
all 2571
+ 512 112
+ 2573 1
= 2574 5
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 271 2579
imp 2580 89
imp 2581 89
imp 229 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
spec 281 113 970
spec 2587 5 2588
* 563 5
s 2590
= 562 2591
imp 2592 89
all 2593
imp 2594 89
* 1 2591
+ 2596 127
= 17 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2595 2602
imp 2603 89
= 169 519
imp 2605 89
all 2606
imp 2607 89
imp 732 325
imp 2608 2609
all 2610
all 2611
imp 2612 89
imp 2604 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 699 650
imp 683 2622
all 2623
all 2624
imp 2625 89
all 2626
+ 364 1
= 2628 5
imp 2629 89
all 2630
imp 2631 89
= 8 364
imp 2633 89
all 2634
imp 2635 89
imp 2636 268
imp 229 2637
all 2638
+ 512 1
= 2640 5
imp 2641 89
all 2642
imp 2643 89
imp 732 650
imp 2608 2645
all 2646
all 2647
imp 2648 89
all 2649
imp 2650 89
imp 2644 2651
imp 2639 2652
imp 229 2653
+ 519 1
= 2655 5
imp 2656 89
all 2657
imp 2658 89
imp 1823 650
imp 511 2660
all 2661
all 2662
imp 2663 89
all 2664
imp 2665 89
imp 2659 2666
imp 271 2667
imp 229 2668
all 2669
+ 690 1
= 2671 5
imp 2672 89
all 2673
imp 2674 89
= 1787 521
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 518 2680
imp 2681 89
imp 2682 650
imp 511 2683
all 2684
all 2685
imp 2686 89
all 2687
imp 2688 89
imp 2675 2689
imp 271 2690
imp 229 2691
all 2692
all 2693
spec 663 127 970
spec 2694 112 2695
spec 2670 17 2696
spec 2654 1 2697
mp 229 2698 970
mp 2558 2699 970
= 2628 2559
imp 2701 89
all 2702
imp 2703 89
= 2640 2573
imp 2705 89
all 2706
imp 2707 89
imp 2578 2644
imp 2708 2709
= 2655 17
imp 2711 89
all 2712
imp 2713 89
imp 108 2659
imp 2714 2715
all 2716
+ 127 5
spec 125 127 970
spec 2717 2718 2719
spec 2710 1 2720
= 2718 2718
spec 2702 5 970
refl 2718
law 2724
mp 2722 2723 2725
intro 2726
mp 2704 2721 2727
mp 2564 2728 970
mp 2632 2700 2729
+ 563 1
* 810 5
s 2732
= 2731 2733
imp 2734 89
all 2735
imp 2736 89
* 1 2733
+ 2738 364
= 17 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 2737 2744
imp 2745 89
imp 1823 325
imp 1652 2747
all 2748
all 2749
imp 2750 89
imp 2746 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
* 563 112
s 2760
= 562 2761
imp 2762 89
all 2763
imp 2764 89
* 1 2761
+ 2766 127
= 5 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2765 2772
imp 2773 89
= 127 1394
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 1392 2779
imp 2780 89
= 112 1394
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 1392 2786
imp 2787 89
imp 2781 2788
imp 2608 2789
all 2790
all 2791
imp 2792 89
imp 2774 2793
imp 2794 89
imp 2795 89
all 2796
imp 2636 416
imp 229 2798
all 2799
= 8 512
imp 2801 89
all 2802
imp 2803 89
imp 2804 497
imp 229 2805
all 2806
* 810 127
s 2808
= 169 2809
imp 2810 89
all 2811
imp 2812 89
* 1 2809
+ 2814 17
= 5 2815
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 2813 2820
imp 2821 89
= 364 521
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
imp 518 2827
imp 2828 89
imp 2829 535
imp 1652 2830
all 2831
all 2832
imp 2833 89
imp 2822 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 264 2839
imp 2807 2840
imp 493 2841
imp 264 368
imp 229 2843
all 2844
= 5 2385
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
imp 2383 2850
imp 2851 89
= 512 692
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 689 2857
imp 2858 89
= 112 692
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 689 2864
imp 2865 89
imp 2859 2866
imp 511 2867
all 2868
all 2869
imp 2870 89
imp 2852 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 363 2876
imp 2845 2877
imp 359 2878
all 2879
spec 551 1 970
spec 550 5 2881
spec 2880 112 2882
spec 2842 17 2883
mp 225 2884 970
mp 2800 2885 970
= 2574 17
imp 2887 89
all 2888
imp 2889 89
= 113 2573
imp 2891 89
all 2892
imp 2893 89
+ 519 127
= 128 2895
imp 2896 89
all 2897
imp 2898 89
+ 2895 1
= 2900 5
imp 2901 89
all 2902
imp 2903 89
imp 2904 635
imp 2899 2905
= 2628 17
imp 2907 89
all 2908
imp 2909 89
imp 108 2632
imp 2910 2911
all 2912
spec 125 17 970
spec 2913 2559 2914
spec 2906 5 2915
+ 17 364
= 2917 2559
spec 2892 364 970
+ 1 112
= 113 2920
spec 15 17 970
spec 2921 364 2922
mp 2918 2919 2923
intro 2924
mp 2894 2916 2925
mp 2890 2926 970
mp 117 2886 2927
+ 810 1
* 1311 5
s 2930
= 2929 2931
imp 2932 89
all 2933
imp 2934 89
* 1 2931
+ 2936 512
= 17 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2935 2942
imp 2943 89
= 169 723
imp 2945 89
all 2946
imp 2947 89
imp 1846 325
imp 2948 2949
all 2950
all 2951
imp 2952 89
imp 2944 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
spec 2959 1 970
imp 732 2788
imp 2608 2963
all 2964
all 2965
imp 2966 89
imp 2774 2967
imp 2968 89
spec 2754 17 970
mp 2774 970 970
= 665 690
imp 2972 89
all 2973
imp 2974 89
= 364 1736
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 1734 2980
imp 2981 89
= 127 1736
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 1734 2987
imp 2988 89
imp 2982 2989
imp 2975 2990
= 364 692
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 689 2996
imp 2997 89
imp 2859 2998
imp 2948 2999
all 3000
spec 3001 5 970
spec 2991 1 3002
mp 2608 3003 970
* 283 723
s 3005
= 7 3006
imp 3007 89
all 3008
imp 3009 89
* 1 3006
+ 3011 5
= 1505 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 3010 3017
imp 3018 89
imp 3019 2982
imp 2975 3020
imp 1846 2859
imp 2948 3022
all 3023
spec 3024 5 970
spec 3021 1 3025
mp 2608 3026 970
mp 732 3027 970
mp 2781 3004 3028
intro 3029
intro 3030
gen 3031
gen 3032
mp 2966 2971 3033
intro 3034
mp 2969 2970 3035
intro 3036
mp 2756 2962 3037
intro 3038
intro 3039
mp 2792 970 970
intro 3041
intro 3042
mp 2794 970 3043
intro 3044
dne 3045
mp 2792 3040 3046
intro 3047
intro 2971
intro 3049
mp 2794 970 3050
intro 3051
dne 3052
mp 2774 3048 3053
intro 3054
mp 2795 3055 970
mp 2961 970 3056
intro 3057
gen 3058
mp 2797 2928 3059
intro 3060
dne 3061
mp 2759 970 3062
intro 3063
gen 3064
mp 2627 2730 3065
intro 3066
dne 3067
intro 3068
mp 2564 970 970
intro 3070
intro 3071
mp 2566 970 3072
intro 3073
dne 3074
mp 2564 3069 3075
intro 3076
mp 2558 970 970
intro 3078
intro 3079
mp 2566 970 3080
intro 3081
dne 3082
mp 2558 3077 3083
intro 3084
mp 2567 970 970
intro 3086
intro 3087
mp 2569 970 3088
intro 3089
dne 3090
mp 2567 3085 3091
intro 3092
mp 229 970 970
intro 3094
intro 3095
mp 2569 970 3096
intro 3097
dne 3098
mp 229 3093 3099
intro 3100
mp 2570 3101 970
mp 2621 970 3102
intro 3103
gen 3104
mp 2572 2589 3105
intro 3106
dne 3107
gen 3108
gen 3109
gen 3110
gen 3111
mp 716 2555 3112
intro 3113
= 169 127
imp 3115 89
all 3116
imp 3117 89
imp 699 2788
imp 3118 3119
all 3120
all 3121
imp 3122 89
all 3123
imp 3124 89
imp 264 3125
all 3126
= 25 17
imp 3128 89
all 3129
imp 3130 89
spec 3126 5 970
spec 92 5 970
mp 3131 3132 3133
intro 3134
= 169 561
imp 3136 89
all 3137
imp 3138 89
imp 3139 3119
all 3140
all 3141
imp 3142 89
all 3143
imp 3144 89
imp 423 3145
imp 3126 3146
all 3147
imp 855 651
all 3149
all 3150
imp 3151 89
all 3152
imp 3153 89
imp 1265 3154
ind 3126
= 0 318
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 307 3161
imp 3162 89
imp 1401 3163
imp 855 3164
all 3165
all 3166
spec 3152 0 970
mp 3167 3168 1299
intro 3169
intro 3170
mp 3155 3156 3171
mp 264 970 970
= 169 563
imp 3174 89
all 3175
imp 3176 89
imp 732 535
imp 3177 3178
all 3179
all 3180
imp 3181 89
all 3182
imp 3183 89
imp 1743 89
all 3185
imp 699 89
all 3187
imp 3188 89
= 723 318
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
imp 307 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
all 3199
spec 335 364 970
spec 3200 127 3201
spec 3189 5 3202
imp 1823 2866
imp 814 3204
all 3205
all 3206
imp 3207 89
all 3208
imp 3209 89
* 561 364
s 3211
= 169 3212
imp 3213 89
all 3214
imp 3215 89
* 1 3212
+ 3217 17
= 5 3218
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
imp 3216 3223
imp 3224 89
imp 2998 2866
imp 683 3226
all 3227
all 3228
imp 3229 89
imp 3225 3230
imp 3231 89
imp 3232 89
all 3233
= 216 364
imp 3235 89
all 3236
imp 3237 89
= 59 512
imp 3239 89
all 3240
imp 3241 89
imp 2636 3242
imp 229 3243
all 3244
* 563 512
s 3246
= 169 3247
imp 3248 89
all 3249
imp 3250 89
* 1 3247
+ 3252 17
= 5 3253
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 3251 3258
imp 3259 89
= 512 725
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
imp 722 3265
imp 3266 89
= 112 725
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 722 3272
imp 3273 89
imp 3267 3274
imp 2608 3275
all 3276
all 3277
imp 3278 89
imp 3260 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 2636 3284
imp 3245 3285
imp 3238 3286
= 216 512
imp 3288 89
all 3289
imp 3290 89
= 59 519
imp 3292 89
all 3293
imp 3294 89
imp 264 3295
imp 229 3296
all 3297
= 5 2357
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 2356 3303
imp 3304 89
= 519 1816
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 1814 3310
imp 3311 89
= 112 1816
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 1814 3317
imp 3318 89
imp 3312 3319
imp 511 3320
all 3321
all 3322
imp 3323 89
imp 3305 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 2804 3329
imp 3298 3330
imp 3291 3331
all 3332
= 690 521
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
imp 518 3338
imp 3339 89
imp 3340 535
imp 511 3341
all 3342
all 3343
imp 3344 89
imp 507 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 264 3350
imp 500 3351
imp 493 3352
all 3353
all 3354
spec 551 5 970
spec 3355 112 3356
spec 3333 17 3357
spec 3287 1 3358
mp 359 3359 970
= 8 519
imp 3361 89
all 3362
imp 3363 89
imp 3364 3242
imp 229 3365
spec 3366 1 970
mp 229 3367 970
= 128 512
imp 3369 89
all 3370
imp 3371 89
= 25 364
imp 3373 89
all 3374
imp 3375 89
imp 2632 108
imp 3376 3377
spec 125 1 970
spec 124 112 3379
spec 3378 364 3380
mp 363 3381 970
mp 3372 3382 970
mp 2804 3368 3383
intro 3384
intro 3385
gen 3386
mp 371 3360 3387
= 2655 127
imp 3389 89
all 3390
imp 3391 89
imp 2675 108
imp 1965 3393
spec 124 512 3379
spec 3394 112 3395
* 561 519
s 3397
= 7 3398
imp 3399 89
all 3400
imp 3401 89
* 1 3398
+ 3403 5
= 690 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 3402 3409
imp 3410 89
= 8 690
imp 3412 89
all 3413
imp 3414 89
imp 3411 3415
= 8 723
imp 3417 89
all 3418
imp 3419 89
imp 732 3420
all 3421
= 8 1505
imp 3423 89
all 3424
imp 3425 89
imp 2345 3426
all 3427
all 3428
spec 556 512 970
spec 3429 364 3430
spec 3422 17 3431
spec 3416 1 3432
mp 1743 3433 970
mp 3364 3396 3434
mp 3392 3435 970
mp 363 3388 3436
imp 1846 3274
imp 1315 3438
all 3439
all 3440
imp 3441 89
all 3442
imp 3443 89
spec 3442 1 970
= 5 364
imp 3446 89
= 665 519
imp 3448 89
all 3449
imp 3450 89
= 512 2483
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 2482 3456
imp 3457 89
= 127 2483
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
imp 2482 3463
imp 3464 89
imp 3458 3465
imp 3451 3466
= 364 1816
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 1814 3472
imp 3473 89
imp 3312 3474
imp 1652 3475
all 3476
spec 3477 5 970
spec 3467 1 3478
mp 683 3479 970
* 283 1505
s 3481
= 7 3482
imp 3483 89
all 3484
imp 3485 89
* 1 3482
+ 3487 5
= 1787 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 3486 3493
imp 3494 89
imp 3495 3458
imp 3451 3496
imp 1870 3312
imp 1652 3498
all 3499
spec 3500 5 970
spec 3497 1 3501
mp 683 3502 970
mp 1823 3503 970
mp 2998 3480 3504
intro 3505
= 25 512
imp 3507 89
all 3508
imp 3509 89
spec 1969 364 1970
spec 1976 364 1977
mp 814 3512 970
mp 3510 3511 3513
mp 3447 3514 970
mp 683 3506 3515
mp 2866 970 3516
intro 3517
* 6 690
s 3519
= 169 3520
imp 3521 89
all 3522
imp 3523 89
* 1 3520
+ 3525 17
= 127 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 3524 3531
imp 3532 89
subst 2004 5 364 970 2006
* 810 723
s 3535
= 7 3536
imp 3537 89
all 3538
imp 3539 89
* 1 3536
+ 3541 5
= 1505 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3540 3547
imp 3548 89
* 1311 690
s 3550
= 7 3551
imp 3552 89
all 3553
imp 3554 89
* 1 3551
+ 3556 5
= 127 3557
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 3555 3562
imp 3563 89
= 562 3536
imp 3565 89
all 3566
imp 3567 89
+ 3541 127
= 1505 3569
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 3568 3574
imp 3575 89
* 1311 1505
s 3577
= 2731 3578
imp 3579 89
all 3580
imp 3581 89
* 1 3578
+ 3583 364
= 1787 3584
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
imp 3582 3589
imp 3590 89
= 7 3578
imp 3592 89
all 3593
imp 3594 89
+ 3583 5
= 1787 3596
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
imp 3595 3601
imp 3602 89
= 127 1
imp 3603 3604
imp 3591 3605
* 1350 1787
s 3607
= 169 3608
imp 3609 89
all 3610
imp 3611 89
* 1 3608
+ 3613 17
= 1803 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 3612 3619
imp 3620 89
= 7 3608
imp 3622 89
all 3623
imp 3624 89
+ 3613 5
= 1803 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3625 3631
imp 3632 89
imp 3633 104
imp 3621 3634
all 3635
* 283 1803
s 3637
= 169 3638
imp 3639 89
all 3640
imp 3641 89
* 1 3638
+ 3643 17
= 1901 3644
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
imp 3642 3649
imp 3650 89
= 7 3638
imp 3652 89
all 3653
imp 3654 89
+ 3643 5
= 1901 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3655 3661
imp 3662 89
imp 3663 104
imp 3651 3664
all 3665
all 3666
= 1922 462
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
imp 460 3672
imp 3673 89
= 1922 617
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 616 3679
imp 3680 89
imp 3681 104
imp 3674 3682
all 3683
all 3684
all 3685
spec 630 723 970
spec 3686 690 3687
spec 3667 364 3688
spec 3636 112 3689
spec 3606 1 3690
mp 3576 3691 970
mp 3549 3692 970
subst 3564 112 1 3693 970
intro 3694
* 6 1505
s 3696
= 169 3697
imp 3698 89
all 3699
imp 3700 89
* 1 3697
+ 3702 17
= 1787 3703
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 3701 3708
imp 3709 89
= 1 512
refl 364
law 3712
subst 3711 364 5 3534 3713
subst 3710 5 364 3714 970
mp 3549 3695 3715
subst 3533 364 5 3534 3716
mp 2866 970 3717
intro 3718
mp 3447 3518 3719
intro 3720
dne 3721
intro 3722
intro 3723
gen 3724
gen 3725
mp 3207 3445 3726
intro 3727
intro 3728
mp 3229 970 970
intro 3730
intro 3731
mp 3231 970 3732
intro 3733
dne 3734
mp 3229 3729 3735
intro 3736
mp 3225 970 970
intro 3738
intro 3739
mp 3231 970 3740
intro 3741
dne 3742
mp 3225 3737 3743
intro 3744
mp 3232 3745 970
mp 3444 970 3746
intro 3747
gen 3748
mp 3234 3437 3749
intro 3750
dne 3751
mp 3210 970 3752
intro 3753
gen 3754
mp 3186 3203 3755
intro 3756
dne 3757
mp 3184 970 3758
intro 3759
gen 3760
mp 3124 3173 3761
intro 3762
dne 3763
intro 3764
= 25 168
imp 3766 89
all 3767
imp 3768 89
imp 186 108
imp 3769 3770
spec 124 193 3379
spec 3771 17 3772
spec 102 1 970
mp 102 3773 3774
mp 423 3775 970
mp 264 3765 3776
intro 3777
intro 3778
gen 3779
mp 3148 3172 3780
mp 3127 3135 3781
intro 3782
intro 3783
intro 3784
gen 3785
gen 3786
gen 3787
gen 3788
mp 664 3114 3789
intro 3790
+ 470 5
= 3792 364
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 616 3797
imp 3798 89
+ 470 17
= 3800 364
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
imp 460 3805
imp 3806 89
= 665 3212
imp 3808 89
all 3809
imp 3810 89
* 3212 1
+ 3812 112
= 3813 512
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
imp 3811 3818
imp 3819 89
= 7 3212
imp 3821 89
all 3822
imp 3823 89
+ 3812 5
= 3825 512
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3824 3830
imp 3831 89
imp 3832 1966
imp 3820 3833
* 3247 1
+ 3835 17
= 3836 519
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
imp 3251 3841
imp 3842 89
= 7 3247
imp 3844 89
all 3845
imp 3846 89
+ 3835 5
= 3848 519
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
imp 3847 3853
imp 3854 89
imp 3855 104
imp 3843 3856
all 3857
= 587 690
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 586 3863
imp 3864 89
= 289 690
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
imp 287 3870
imp 3871 89
imp 3872 104
imp 3865 3873
all 3874
all 3875
spec 606 127 970
spec 3876 302 3877
spec 3858 5 3878
spec 3834 1 3879
+ 3217 5
= 512 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 3824 3886
imp 3887 89
imp 3888 3832
* 514 1
+ 3890 5
= 3891 519
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 518 3896
imp 3897 89
imp 528 3898
all 3899
= 690 318
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 307 3905
imp 3906 89
= 309 690
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 307 3912
imp 3913 89
imp 3907 3914
all 3915
all 3916
spec 611 127 970
spec 3917 112 3918
spec 3900 17 3919
spec 3889 5 3920
mp 469 3921 970
mp 3807 3880 3922
spec 3889 1 3920
mp 624 3924 970
mp 3799 3923 3925
intro 3926
intro 3927
gen 3928
gen 3929
gen 3930
gen 3931
gen 3932
mp 631 3791 3933
intro 3934
mp 307 970 970
intro 3936
intro 3937
mp 324 970 3938
intro 3939
dne 3940
mp 307 970 3941
mp 322 970 970
intro 3943
intro 3944
mp 324 970 3945
intro 3946
dne 3947
spec 3802 1 970
* 428 5
+ 3950 17
= 3951 1
= 1 364
refl 127
law 3954
subst 3953 127 318 970 3955
= 3951 42
= 470 461
spec 66 303 970
spec 3958 1 3959
refl 309
law 3961
subst 3957 308 317 3960 3962
subst 3952 318 127 3956 3963
mp 310 3949 3964
intro 3965
mp 3804 970 3966
intro 3967
gen 3968
mp 321 3948 3969
intro 3970
dne 3971
mp 313 3942 3972
intro 3973
intro 3974
gen 3975
gen 3976
gen 3977
gen 3978
mp 612 3935 3979
intro 3980
imp 573 89
all 3982
= 112 17
+ 568 17
= 569 3985
+ 1 127
= 3987 2920
= 127 112
imp 3988 3989
+ 1 364
= 3991 13
= 364 5
imp 3992 3993
all 3994
spec 46 112 970
spec 3995 17 3996
spec 3990 568 3997
* 563 17
+ 3999 127
= 4000 1
= 512 1
* 563 1
+ 4003 112
+ 3999 112
= 4004 4005
= 1 5
imp 264 1966
imp 121 4008
spec 214 5 970
spec 4009 1 4010
= 665 563
imp 4012 89
all 4013
imp 4014 89
= 562 810
imp 4016 89
all 4017
imp 4018 89
+ 2590 112
= 4020 512
+ 4003 127
= 4022 512
imp 4023 204
imp 4021 4024
imp 4019 4025
= 2731 1311
imp 4027 89
all 4028
imp 4029 89
+ 2732 127
= 4031 519
* 810 1
+ 4033 364
= 4034 519
imp 4035 204
imp 4032 4036
imp 4030 4037
all 4038
= 2929 1350
imp 4040 89
all 4041
imp 4042 89
+ 2930 364
= 4044 690
* 1311 1
+ 4046 17
= 4047 690
imp 4048 204
imp 4045 4049
imp 4043 4050
all 4051
all 4052
= 562 1430
imp 4054 89
all 4055
imp 4056 89
* 1350 5
+ 4058 112
= 4059 723
* 1350 1
+ 4061 17
= 4062 723
imp 4063 204
imp 4060 4064
imp 4057 4065
all 4066
all 4067
all 4068
= 569 1505
= 572 1505
imp 4071 204
imp 4070 4072
imp 567 4073
all 4074
all 4075
all 4076
all 4077
spec 581 364 970
spec 4078 127 4079
spec 4069 17 4080
spec 4053 112 4081
spec 4039 1 4082
spec 4026 5 4083
mp 4015 4084 970
mp 573 4085 970
mp 570 4086 970
mp 108 4011 4087
= 2731 810
imp 4089 89
all 4090
imp 4091 89
= 4000 512
= 4004 512
imp 4094 264
imp 4093 4095
imp 4092 4096
= 2929 1311
imp 4098 89
all 4099
imp 4100 89
+ 2732 364
= 4102 519
+ 4033 127
= 4104 519
imp 4105 204
imp 4103 4106
imp 4101 4107
all 4108
= 2042 1350
imp 4110 89
all 4111
imp 4112 89
+ 2930 512
= 4114 690
imp 4115 4049
imp 4113 4116
all 4117
all 4118
spec 4069 112 4080
spec 4119 17 4120
spec 4109 5 4121
spec 4097 1 4122
mp 567 4123 970
mp 570 4124 970
mp 573 4125 970
mp 204 4088 4126
subst 2004 5 1 4127 2006
refl 1
law 4129
subst 4007 1 5 4128 4130
refl 3985
law 4132
subst 4006 5 1 4131 4133
= 1 4020
refl 572
law 4136
subst 4135 572 364 970 4137
subst 4002 572 3985 4134 4138
subst 4001 364 3985 4139 970
mp 3986 3998 4140
mp 3984 970 4141
intro 4142
gen 4143
mp 3983 970 4144
intro 4145
dne 4146
mp 37 970 4147
intro 4148
gen 4149
mp 590 970 4150
intro 4151
dne 4152
intro 4153
mp 598 970 970
intro 4155
intro 4156
mp 600 970 4157
intro 4158
dne 4159
mp 598 4154 4160
intro 4161
mp 287 970 970
intro 4163
intro 4164
mp 600 970 4165
intro 4166
dne 4167
mp 287 4162 4168
intro 4169
mp 601 4170 970
intro 4171
mp 591 970 970
intro 4173
intro 4174
mp 593 970 4175
intro 4176
dne 4177
mp 591 4172 4178
intro 4179
mp 586 970 970
intro 4181
intro 4182
mp 593 970 4183
intro 4184
dne 4185
mp 586 4180 4186
intro 4187
mp 594 4188 970
intro 4189
intro 4190
gen 4191
gen 4192
gen 4193
gen 4194
mp 607 3981 4195
intro 4196
s 4000
+ 4198 1
= 4199 4000
imp 4200 89
all 4201
imp 4202 89
spec 181 569 970
+ 4020 1
= 4205 4000
imp 4206 89
all 4207
imp 4208 89
= 4199 4020
imp 4210 89
all 4211
imp 4212 89
* 810 112
+ 4214 364
s 4215
+ 4216 1
* 810 17
+ 4218 127
= 4217 4219
imp 4220 89
all 4221
imp 4222 89
+ 4219 1
= 4224 5
imp 4225 89
all 4226
imp 4227 89
= 4217 5
imp 4229 89
all 4230
imp 4231 89
imp 4228 4232
imp 4223 4233
* 1311 127
+ 4235 512
s 4236
+ 4237 1
= 4238 17
imp 4239 89
all 4240
imp 4241 89
= 4238 5
imp 4243 89
all 4244
imp 4245 89
imp 108 4246
imp 4242 4247
all 4248
s 569
spec 125 4250 970
spec 4249 572 4251
spec 4234 569 4252
+ 3999 563
+ 4254 1
= 4255 4020
imp 4256 89
all 4257
imp 4258 89
= 4199 4254
imp 4260 89
all 4261
imp 4262 89
+ 4214 810
= 4217 4264
imp 4265 89
all 4266
imp 4267 89
+ 4264 1
= 4269 5
imp 4270 89
all 4271
imp 4272 89
imp 4273 4232
imp 4268 4274
+ 568 561
spec 4249 4276 4251
spec 4275 572 4277
+ 3999 561
+ 4279 1
= 4280 4254
imp 4281 89
all 4282
imp 4283 89
= 4199 4279
imp 4285 89
all 4286
imp 4287 89
+ 4214 563
= 4217 4289
imp 4290 89
all 4291
imp 4292 89
+ 4289 1
= 4294 5
imp 4295 89
all 4296
imp 4297 89
imp 4298 4232
imp 4293 4299
+ 568 283
spec 4249 4301 4251
spec 4300 4276 4302
= 4250 4301
= 4198 1
imp 4305 4232
spec 110 4250 970
spec 4306 4301 4307
= 1 4279
addS 568 112
law 4310
refl 4301
law 4312
subst 4309 4301 4250 4311 4313
mp 4304 4308 4314
mp 4288 4303 4315
+ 3999 1
= 4317 3999
imp 4318 89
all 4319
imp 4320 89
+ 4214 1
= 4322 4214
imp 4323 89
all 4324
imp 4325 89
= 2731 5
imp 4327 89
all 4328
imp 4329 89
+ 4214 5
= 4294 4331
imp 4332 89
all 4333
imp 4334 89
imp 4330 4335
imp 4326 4336
+ 4235 1
= 4338 4235
imp 4339 89
all 4340
imp 4341 89
+ 4235 17
+ 4343 1
+ 4235 5
= 4344 4345
imp 4346 89
all 4347
imp 4348 89
imp 108 4349
imp 4342 4350
all 4351
+ 2156 1
= 4353 112
imp 4354 89
all 4355
imp 4356 89
+ 2156 17
+ 4358 1
= 4359 135
imp 4360 89
all 4361
imp 4362 89
imp 108 4363
imp 4357 4364
all 4365
all 4366
spec 144 568 970
spec 4367 568 4368
spec 4352 283 4369
spec 4337 561 4370
spec 92 568 970
mp 4321 4371 4372
mp 567 4373 970
mp 4284 4316 4374
mp 4263 4278 4375
+ 2590 1
= 4377 4020
imp 4378 89
all 4379
imp 4380 89
= 4255 2590
imp 4382 89
all 4383
imp 4384 89
= 4269 4218
imp 4386 89
all 4387
imp 4388 89
+ 4218 1
= 4390 5
imp 4391 89
all 4392
imp 4393 89
imp 4394 4273
imp 4389 4395
+ 4235 1311
+ 4397 1
= 4398 17
imp 4399 89
all 4400
imp 4401 89
= 4398 5
imp 4403 89
all 4404
imp 4405 89
imp 108 4406
imp 4402 4407
all 4408
spec 125 4276 970
spec 4409 571 4410
spec 4396 572 4411
* 563 168
+ 4413 1
= 4414 2590
imp 4415 89
all 4416
imp 4417 89
= 4255 4413
imp 4419 89
all 4420
imp 4421 89
* 810 283
= 4269 4423
imp 4424 89
all 4425
imp 4426 89
+ 4423 1
= 4428 5
imp 4429 89
all 4430
imp 4431 89
imp 4432 4273
imp 4427 4433
* 561 6
spec 4409 4435 4410
spec 4434 571 4436
= 4276 4435
= 4254 1
imp 4439 4273
spec 110 4276 970
spec 4440 4435 4441
= 1 4413
mulS 561 5
law 4444
refl 4435
law 4446
subst 4443 4435 4276 4445 4447
mp 4438 4442 4448
mp 4422 4437 4449
= 2731 563
imp 4451 89
all 4452
imp 4453 89
= 2929 810
imp 4455 89
all 4456
imp 4457 89
= 4428 2732
imp 4459 89
all 4460
imp 4461 89
imp 1273 4462
imp 4458 4463
= 2042 1311
imp 4465 89
all 4466
imp 4467 89
* 1311 17
+ 4469 1
= 4470 2930
imp 4471 89
all 4472
imp 4473 89
imp 108 4474
imp 4468 4475
all 4476
= 2055 112
imp 4478 89
all 4479
imp 4480 89
* 1350 17
+ 4482 1
= 4483 148
imp 4484 89
all 4485
imp 4486 89
imp 108 4487
imp 4481 4488
all 4489
all 4490
spec 157 561 970
spec 4491 561 4492
spec 4477 6 4493
spec 4464 1 4494
spec 92 561 970
mp 4454 4495 4496
mp 186 4497 970
mp 4418 4450 4498
mp 4385 4412 4499
= 572 572
spec 4379 17 970
mp 4501 4502 4137
intro 4503
mp 4381 4500 4504
mp 4259 4376 4505
mp 4213 4253 4506
= 572 569
= 4020 1
imp 4509 4228
spec 110 572 970
spec 4510 569 4511
= 1 4000
refl 569
law 4514
subst 4513 569 364 970 4515
subst 4509 364 569 4516 970
mp 4508 4512 4517
mp 4209 4507 4518
mp 4203 4204 4519
intro 4520
imp 204 89
spec 559 1 970
spec 558 5 4523
mp 4522 4524 970
mp 186 4521 4525
intro 4526
dne 4527
intro 4528
intro 4529
intro 4530
gen 4531
gen 4532
gen 4533
gen 4534
gen 4535
gen 4536
mp 582 4197 4537
intro 4538
imp 4007 89
spec 210 1 970
spec 209 5 4541
imp 272 264
spec 206 5 970
spec 4543 1 4544
mp 200 4545 970
mp 204 4542 4546
imp 1966 121
spec 110 5 970
spec 4548 1 4549
subst 4007 1 5 970 4130
mp 104 4550 4551
mp 108 970 4552
intro 4553
mp 4540 4547 4554
intro 4555
gen 4556
gen 4557
mp 560 4539 4558
intro 4559
+ 5 317
= 4561 127
spec 3374 317 970
* 5 428
+ 17 4564
= 4565 1
= 25 42
spec 15 5 970
spec 4567 317 4568
subst 4566 318 127 3956 4569
mp 4562 4563 4570
intro 4571
mp 3376 970 4572
intro 4573
gen 4574
mp 321 3948 4575
intro 4576
dne 4577
intro 4578
gen 4579
gen 4580
gen 4581
gen 4582
mp 557 4560 4583
intro 4584
= 7 127
imp 4586 89
all 4587
imp 4588 89
* 6 364
s 4590
* 4591 1
* 3212 17
s 4593
= 4592 4594
imp 4595 89
all 4596
imp 4597 89
imp 4589 4598
all 4599
imp 4600 89
all 4601
imp 204 368
imp 229 4603
all 4604
* 6 512
s 4606
* 4607 1
* 1730 17
s 4609
= 4608 4610
imp 4611 89
all 4612
imp 4613 89
imp 423 4614
all 4615
imp 4616 89
all 4617
imp 4618 89
imp 4605 4619
imp 359 4620
spec 442 17 970
spec 4621 5 4622
mp 493 4623 970
mp 500 4624 970
+ 3217 112
= 5 4626
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
imp 3811 4631
imp 4632 89
imp 699 2866
imp 683 4634
all 4635
all 4636
imp 4637 89
imp 4633 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
s 3950
* 427 364
+ 4645 17
* 4644 4646
+ 364 4647
= 4648 462
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 460 4653
imp 4654 89
* 3247 112
s 4656
* 3246 519
+ 4658 127
* 4657 4659
+ 519 4660
= 4661 521
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
imp 518 4666
imp 4667 89
imp 528 4668
imp 511 4669
all 4670
all 4671
imp 4672 89
imp 4655 4673
imp 4674 89
s 308
* 302 127
+ 4677 5
* 4676 4678
+ 127 4679
spec 4641 4680 970
= 25 427
imp 4682 89
all 4683
imp 4684 89
imp 121 1975
spec 175 5 970
spec 4686 302 4687
= 128 427
imp 4689 89
all 4690
imp 4691 89
= 25 127
imp 4693 89
all 4694
imp 4695 89
= 113 364
imp 4697 89
all 4698
imp 4699 89
imp 2632 121
imp 4700 4701
= 128 17
imp 4703 89
all 4704
imp 4705 89
imp 108 635
imp 4706 4707
all 4708
spec 125 5 970
spec 4709 112 4710
spec 4702 302 4711
mp 4696 4712 970
+ 1609 1
= 4714 427
imp 4715 89
all 4716
imp 4717 89
= 128 1609
imp 4719 89
all 4720
imp 4721 89
* 51 364
= 2628 4723
imp 4724 89
all 4725
imp 4726 89
+ 4723 1
= 4728 5
imp 4729 89
all 4730
imp 4731 89
imp 4732 2632
imp 4727 4733
= 2640 17
imp 4735 89
all 4736
imp 4737 89
imp 108 2644
imp 4738 4739
all 4740
spec 125 112 970
spec 4741 1080 4742
spec 4734 302 4743
= 112 1080
imp 3604 2632
spec 110 112 970
spec 4746 1080 4747
= 1 1609
spec 56 112 970
refl 1080
law 4751
subst 4749 1080 112 4750 4752
mp 4745 4748 4753
mp 4722 4744 4754
= 128 127
imp 4756 89
all 4757
imp 4758 89
= 216 283
imp 4760 89
all 4761
imp 4762 89
= 216 561
imp 4764 89
all 4765
imp 4766 89
= 4728 568
imp 4768 89
all 4769
imp 4770 89
imp 2632 4771
imp 4767 4772
= 216 563
imp 4774 89
all 4775
imp 4776 89
+ 1624 1
= 4778 2590
imp 4779 89
all 4780
imp 4781 89
imp 108 4782
imp 4777 4783
all 4784
= 4778 148
imp 4786 89
all 4787
imp 4788 89
imp 108 4789
imp 493 4790
all 4791
all 4792
spec 157 51 970
spec 4793 168 4794
spec 4785 112 4795
spec 4773 112 4796
spec 220 17 970
mp 4763 4797 4798
spec 92 112 970
mp 4759 4799 4800
mp 4718 4755 4801
mp 4692 4713 4802
mp 4685 4688 4803
mp 460 970 4804
* 1 4678
+ 4806 127
* 4807 303
+ 4808 5
= 4680 4809
spec 4650 4807 970
s 470
* 4812 4646
+ 364 4813
* 1 4646
+ 4815 364
* 4816 428
+ 4817 17
= 4814 4818
s 3812
* 3211 512
+ 4821 5
* 4820 4822
+ 512 4823
* 1 4822
+ 4825 512
* 4826 3212
+ 4827 5
= 4824 4828
all 4829
s 3835
* 3246 17
+ 4832 5
* 4831 4833
+ 17 4834
* 1 4833
+ 4836 17
* 4837 3247
+ 4838 5
= 4835 4839
all 4840
all 4841
spec 455 302 970
spec 4842 127 4843
spec 4830 5 4844
spec 4819 1 4845
mp 4810 4811 4846
intro 4847
mp 4652 4805 4848
intro 4849
mp 4655 970 4850
= 3890 4660
imp 4852 89
all 4853
imp 4854 89
* 2320 1
= 4856 5
imp 4857 89
all 4858
imp 4859 89
+ 690 5
= 4861 2357
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 2356 4866
imp 4867 89
imp 4860 4868
imp 2364 4869
+ 4821 112
* 4594 4871
= 169 2366
imp 4873 89
all 4874
imp 4875 89
+ 2371 17
= 723 4877
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
imp 4876 4882
imp 4883 89
* 2366 1
= 4885 5
imp 4886 89
all 4887
imp 4888 89
+ 723 5
= 4890 4877
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4876 4895
imp 4896 89
imp 4889 4897
imp 4884 4898
all 4899
= 169 3006
imp 4901 89
all 4902
imp 4903 89
+ 3011 17
= 1505 4905
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
imp 4904 4910
imp 4911 89
* 3006 1
= 4913 5
imp 4914 89
all 4915
imp 4916 89
+ 1505 5
= 4918 4905
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 4904 4923
imp 4924 89
imp 4917 4925
imp 4912 4926
all 4927
all 4928
= 1787 462
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 460 4934
imp 4935 89
+ 1787 5
= 4937 462
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
imp 460 4942
imp 4943 89
imp 474 4944
imp 4936 4945
all 4946
all 4947
all 4948
spec 488 512 970
spec 4949 364 4950
spec 4929 5 4951
spec 4900 1 4952
spec 4870 4872 4953
mp 528 4954 970
= 3890 4657
imp 4956 89
all 4957
imp 4958 89
* 810 519
s 4960
* 4961 127
s 4962
= 4856 4963
imp 4964 89
all 4965
imp 4966 89
* 4963 5
= 4856 4968
imp 4969 89
all 4970
imp 4971 89
imp 4967 4972
= 4885 17
imp 4974 89
all 4975
imp 4976 89
= 4885 69
imp 4978 89
all 4979
imp 4980 89
imp 4977 4981
all 4982
spec 249 4591 970
spec 4983 4594 4984
spec 4973 4871 4985
= 7 512
imp 4987 89
all 4988
imp 4989 89
* 6 519
s 4991
* 4992 1
= 4993 4963
imp 4994 89
all 4995
imp 4996 89
imp 4990 4997
spec 4998 5 970
mp 511 4999 970
mp 4959 4986 5000
mp 4855 4955 5001
intro 5002
intro 5003
gen 5004
gen 5005
mp 4672 4851 5006
intro 5007
mp 4675 4681 5008
intro 5009
mp 4643 970 5010
intro 5011
gen 5012
mp 4602 4625 5013
intro 5014
dne 5015
intro 5016
intro 5017
intro 5018
gen 5019
gen 5020
gen 5021
gen 5022
mp 552 4585 5023
intro 5024
mp 460 970 970
intro 5026
intro 5027
mp 468 970 5028
intro 5029
dne 5030
mp 460 970 5031
mp 466 970 970
intro 5033
intro 5034
mp 468 970 5035
intro 5036
dne 5037
+ 512 17
= 5039 4626
imp 5040 89
all 5041
imp 5042 89
= 3812 17
imp 5044 89
all 5045
+ 519 112
+ 3252 127
= 5047 5048
imp 5049 89
all 5050
imp 5051 89
* 8 3212
+ 5053 112
= 5039 5054
spec 5050 8 970
* 18 3247
+ 5057 127
= 2920 5058
* 5 3212
+ 5060 112
= 1 519
refl 512
law 5063
subst 5062 512 5061 970 5064
* 17 3247
+ 5066 127
+ 5067 1
= 5068 5058
= 1 112
* 3247 5
= 1 5071
refl 3812
law 5073
subst 5072 3812 17 970 5074
refl 17
law 5076
subst 5070 17 3812 5075 5077
+ 5067 5071
= 5079 1
* 127 364
* 1 5081
* 1 364
* 5 5081
* 5 364
+ 5085 112
+ 5084 5086
+ 5 5087
+ 5083 5088
+ 5082 5089
+ 1 5090
= 1 5058
= 5058 1
+ 5084 5085
+ 5 5094
+ 5083 5095
+ 5082 5096
+ 1 5097
+ 5098 112
* 364 512
* 5 5100
* 5 512
* 17 5100
* 17 512
+ 5103 5104
+ 17 5105
+ 5102 5106
+ 5101 5107
+ 5 5108
+ 5109 127
= 5110 1
+ 5097 112
+ 1 5112
+ 5108 127
+ 5 5114
= 5115 8
= 5114 1
+ 5096 112
+ 5082 5118
+ 5107 127
+ 5101 5120
+ 5101 1
= 5121 5122
= 5120 1
+ 5095 112
+ 5083 5125
+ 5106 127
+ 5102 5127
+ 5102 1
= 5128 5129
= 5127 1
+ 5094 112
+ 5 5132
+ 5105 127
+ 17 5134
= 5135 25
+ 5105 1
+ 5104 1
+ 5103 5138
= 5137 5139
* 512 519
* 112 5141
+ 5142 5
+ 5143 1
+ 5142 8
= 5144 5145
all 5146
spec 23 5084 970
spec 5147 5085 5148
spec 5140 112 5149
refl 5133
law 5151
subst 5136 5132 5087 5150 5152
+ 5106 1
+ 17 5137
= 5154 5155
+ 112 8
= 159 5157
all 5158
spec 23 5 970
spec 5159 5094 5160
spec 5156 112 5161
subst 5131 5133 5088 5153 5162
refl 5126
law 5164
subst 5130 5125 5088 5163 5165
+ 5107 1
+ 5102 5154
= 5167 5168
* 17 519
+ 5170 5
+ 5171 1
+ 5170 8
= 5172 5173
all 5174
spec 23 5083 970
spec 5175 5095 5176
spec 5169 112 5177
subst 5124 5126 5089 5166 5178
refl 5119
law 5180
subst 5123 5118 5089 5179 5181
+ 5108 1
+ 5101 5167
= 5183 5184
* 17 5141
+ 5186 5
+ 5187 1
+ 5186 8
= 5188 5189
all 5190
spec 23 5082 970
spec 5191 5096 5192
spec 5185 112 5193
subst 5117 5119 5090 5182 5194
refl 5113
law 5196
subst 5116 5112 5090 5195 5197
+ 5109 1
+ 5 5183
= 5199 5200
spec 23 1 970
spec 22 5097 5202
spec 5201 112 5203
subst 5111 5113 5091 5198 5204
= 5058 3987
= 5057 1
+ 5081 364
+ 51 5208
* 13 5209
+ 5 17
+ 5100 512
+ 51 5212
* 5211 5213
= 5214 1
+ 5082 5083
+ 1 5216
+ 5217 5095
+ 5101 5102
+ 5 5219
+ 5220 5106
= 5221 1
+ 5216 5095
+ 1 5223
+ 5219 5106
+ 5 5225
= 5226 8
+ 5219 1
+ 5101 5129
= 5228 5229
spec 5191 5083 5192
spec 5230 5095 5231
refl 5224
law 5233
subst 5227 5223 5097 5232 5234
+ 5220 1
+ 5 5228
= 5236 5237
spec 22 5216 5202
spec 5238 5095 5239
subst 5222 5224 5098 5235 5240
* 1 5209
* 5 5209
+ 5242 5243
* 5 5213
* 17 5213
+ 5245 5246
= 5247 1
+ 5217 5243
+ 5220 5246
= 5250 5236
= 5246 1
* 5 51
* 5 5208
+ 5253 5254
* 17 51
* 17 5212
+ 5256 5257
= 5258 1
+ 5 5254
+ 17 5257
= 5261 25
+ 5100 1
* 17 5263
+ 5103 70
= 5264 5265
* 112 8
+ 148 238
= 5267 5268
all 5269
spec 74 5 970
spec 5270 5081 5271
spec 5266 364 5272
refl 5260
law 5274
subst 5262 5254 5094 5273 5275
+ 1 5257
= 5258 5277
spec 53 5 970
refl 5255
law 5280
subst 5278 5253 5 5279 5281
subst 5259 5260 5095 5276 5282
* 17 216
+ 5256 70
= 5284 5285
spec 5270 51 5271
spec 5286 5208 5287
subst 5252 5255 5095 5283 5288
refl 5249
law 5290
subst 5251 5243 5095 5289 5291
+ 1 5246
= 5247 5293
= 5245 1
* 1 5208
+ 52 5296
* 5 5212
+ 5253 5298
= 5299 1
+ 1 5296
+ 5 5298
= 5302 8
* 5 5263
+ 5101 59
= 5304 5305
spec 74 1 970
spec 73 5081 5307
spec 5306 364 5308
refl 5301
law 5310
subst 5303 5296 5216 5309 5311
+ 1 5298
= 5299 5313
spec 53 1 970
refl 5297
law 5316
subst 5314 52 1 5315 5317
subst 5300 5301 5217 5312 5318
* 5 216
+ 5253 59
= 5320 5321
spec 73 51 5307
spec 5322 5208 5323
subst 5295 5297 5217 5319 5324
refl 5244
law 5326
subst 5294 5242 5217 5325 5327
subst 5248 5249 5218 5292 5328
* 5211 1
+ 59 70
= 5330 5331
spec 80 1 970
spec 79 5 5333
spec 5332 5209 5334
subst 5215 5244 5218 5329 5335
subst 5215 5218 5098 5241 5336
* 13 3212
* 5211 3247
= 5339 5330
= 3247 1
+ 5208 51
+ 5212 51
= 5343 1
+ 51 364
+ 5081 5345
+ 5100 216
+ 51 5263
= 5347 5348
+ 5141 8
+ 5141 1
+ 5 5351
= 5350 5352
all 5353
spec 34 5081 970
spec 5354 51 5355
spec 5349 364 5356
+ 364 51
+ 5081 5358
+ 512 51
+ 5100 5360
= 5361 5263
+ 1 512
= 2640 5363
spec 15 364 970
spec 5364 51 5365
refl 5359
law 5367
subst 5362 5358 5345 5366 5368
+ 5212 1
+ 5100 2640
= 5370 5371
+ 5141 5
+ 5373 1
= 5374 5350
all 5375
spec 23 5081 970
spec 5376 364 5377
spec 5372 51 5378
subst 5344 5359 5346 5369 5379
subst 5344 5346 5209 5357 5380
s 5208
= 1 5343
+ 5208 0
s 5384
+ 5212 0
s 5386
= 5387 193
add0 5208
law 5389
refl 5385
law 5391
subst 5388 5384 5208 5390 5392
addS 5208 0
law 5394
subst 5344 5385 5382 5393 5395
refl 5342
law 5397
subst 5383 5342 5382 5396 5398
= 3247 193
= 3246 1
+ 51 127
* 5402 364
* 5345 512
= 5404 1
+ 364 5081
spec 5364 5081 5365
+ 4723 5081
* 51 512
+ 5409 5100
+ 1 5100
= 5410 5411
spec 56 364 970
refl 5408
law 5414
subst 5412 4723 364 5413 5415
* 5345 1
* 364 1
+ 55 5418
= 5417 5419
spec 988 127 989
spec 5420 364 5421
subst 5405 5408 5406 5416 5422
subst 5405 5406 5208 5407 5423
* 1 512
= 3246 5425
= 563 1
+ 127 51
= 2628 3991
spec 15 127 970
spec 5429 51 5430
= 1 5358
= 5358 1
+ 127 0
s 5434
+ 364 0
s 5436
= 5437 193
add0 127
law 5439
refl 5435
law 5441
subst 5438 5434 127 5440 5442
addS 127 0
law 5444
subst 5433 5435 561 5443 5445
refl 5428
law 5447
subst 5432 5428 561 5446 5448
subst 5427 5428 5402 5431 5449
refl 3211
law 5451
subst 5426 561 5402 5450 5452
subst 5401 5403 5208 5424 5453
refl 3212
law 5455
subst 5400 3211 5208 5454 5456
subst 5341 5382 5342 5399 5457
subst 5341 5342 5209 5381 5458
refl 5338
law 5460
subst 5340 3212 5209 5459 5461
= 5057 3252
spec 4567 1 4568
refl 5053
law 5465
subst 5463 8 13 5464 5466
subst 5207 5338 5210 5462 5467
subst 5207 5210 5098 5337 5468
refl 5054
law 5470
subst 5206 5053 5098 5469 5471
subst 5093 5099 5091 5205 5472
subst 5092 5054 5091 5473 5471
+ 5088 5217
+ 5104 127
+ 5103 5476
+ 17 5477
+ 5478 5220
= 5479 1
+ 5083 5087
+ 5082 5481
+ 1 5482
+ 5 5483
+ 5102 5477
+ 5101 5485
+ 5 5486
+ 17 5487
= 5488 1
+ 5 5482
+ 1 5490
+ 17 5486
+ 5 5492
= 5493 8
= 5492 1
+ 5 5481
+ 5082 5496
+ 17 5485
+ 5101 5498
= 5499 5122
+ 17 5129
+ 5102 25
= 5501 5502
+ 5 113
= 5157 5504
all 5505
spec 34 5 970
spec 5506 5083 5507
spec 5503 5087 5508
refl 5497
law 5510
subst 5500 5496 5089 5509 5511
+ 17 5122
+ 5101 25
= 5513 5514
spec 5506 5082 5507
spec 5515 5481 5516
subst 5495 5497 5090 5512 5517
refl 5491
law 5519
subst 5494 5490 5090 5518 5520
spec 5506 1 5507
spec 32 5482 5522
subst 5489 5491 5091 5521 5523
+ 5087 5217
+ 5 5525
+ 5477 5220
+ 17 5527
= 5528 25
= 5527 1
+ 5083 5086
+ 5082 5531
+ 1 5532
+ 5084 5533
+ 5102 5476
+ 5101 5535
+ 5 5536
+ 5103 5537
= 5538 1
+ 5084 5532
+ 1 5540
+ 5103 5536
+ 5 5542
= 5543 8
= 5542 1
+ 5084 5531
+ 5082 5546
+ 5103 5535
+ 5101 5548
= 5549 5122
+ 5103 5129
+ 5103 1
+ 5102 5552
= 5551 5553
+ 5142 1
+ 5 5555
= 5145 5556
all 5557
spec 34 5084 970
spec 5558 5083 5559
spec 5554 5086 5560
refl 5547
law 5562
subst 5550 5546 5481 5561 5563
+ 5103 5122
+ 5101 5552
= 5565 5566
spec 5558 5082 5559
spec 5567 5531 5568
subst 5545 5547 5482 5564 5569
refl 5541
law 5571
subst 5544 5540 5482 5570 5572
+ 5103 8
+ 5 5552
= 5574 5575
spec 5558 1 5559
spec 5576 5532 5577
subst 5539 5541 5483 5573 5578
+ 5086 5217
+ 5084 5580
+ 5476 5220
+ 5103 5582
= 5583 5552
= 5582 1
+ 5083 112
+ 5082 5586
+ 1 5587
+ 5085 5588
+ 5102 127
+ 5101 5590
+ 5 5591
+ 5104 5592
= 5593 1
+ 5085 5587
+ 1 5595
+ 5104 5591
+ 5 5597
= 5598 8
= 5597 1
+ 5085 5586
+ 5082 5601
+ 5104 5590
+ 5101 5603
= 5604 5122
+ 5104 5129
+ 5102 5138
= 5606 5607
* 112 519
+ 5609 8
+ 5609 1
+ 5 5611
= 5610 5612
all 5613
spec 34 5085 970
spec 5614 5083 5615
spec 5608 112 5616
refl 5602
law 5618
subst 5605 5601 5531 5617 5619
+ 5104 5122
+ 5101 5138
= 5621 5622
spec 5614 5082 5615
spec 5623 5586 5624
subst 5600 5602 5532 5620 5625
refl 5596
law 5627
subst 5599 5595 5532 5626 5628
+ 5104 8
+ 5 5138
= 5630 5631
spec 5614 1 5615
spec 5632 5587 5633
subst 5594 5596 5533 5629 5634
+ 112 5217
+ 5085 5636
+ 127 5220
+ 5104 5638
= 5639 5138
= 5638 1
+ 112 5216
+ 1 5642
+ 127 5219
+ 5 5644
= 5645 8
= 5644 1
+ 112 5083
+ 5082 5648
+ 127 5102
+ 5101 5650
= 5651 5122
= 128 3987
spec 15 112 970
spec 5653 5083 5654
refl 5649
law 5656
subst 5652 5648 5586 5655 5657
+ 127 5122
+ 5101 128
= 5659 5660
+ 364 8
+ 5 2628
= 5662 5663
all 5664
spec 34 112 970
spec 5665 5082 5666
spec 5661 5083 5667
subst 5647 5649 5587 5658 5668
refl 5643
law 5670
subst 5646 5642 5587 5669 5671
+ 127 8
+ 5 128
= 5673 5674
spec 5665 1 5666
spec 5675 5216 5676
subst 5641 5643 5588 5672 5677
refl 5637
law 5679
subst 5640 5636 5588 5678 5680
+ 5476 1
+ 5104 128
= 5682 5683
+ 5609 5
+ 5685 1
= 5686 5610
all 5687
spec 23 5085 970
spec 5688 112 5689
spec 5684 5217 5690
subst 5585 5637 5589 5681 5691
subst 5585 5589 5533 5635 5692
refl 5581
law 5694
subst 5584 5580 5533 5693 5695
+ 5477 1
+ 5103 5682
= 5697 5698
spec 5147 5086 5148
spec 5699 5217 5700
subst 5530 5581 5534 5696 5701
subst 5530 5534 5483 5579 5702
refl 5526
law 5704
subst 5529 5525 5483 5703 5705
+ 5478 1
+ 17 5697
= 5707 5708
spec 5159 5087 5160
spec 5709 5217 5710
subst 5480 5526 5484 5706 5711
subst 5480 5484 5091 5524 5712
+ 5088 3812
+ 5478 5071
= 5715 5707
= 5071 1
* 5209 1
* 5213 5
= 5719 1
* 5208 1
+ 55 5721
* 5212 5
+ 760 5723
= 5724 1
+ 1 5721
+ 5 5723
= 5727 8
= 5723 1
* 5081 1
+ 5730 5418
* 5100 5
* 512 5
+ 5732 5733
= 5734 1
+ 5082 5418
+ 5101 5733
= 5737 5122
* 512 1
= 5739 5425
spec 66 364 970
spec 5740 1 5741
refl 5736
law 5743
subst 5738 5418 5083 5742 5744
+ 1 5733
= 5734 5746
= 5732 1
* 127 5083
* 364 5102
= 5750 1
* 1 127
* 5752 364
* 5085 1
* 5 5418
= 5754 5755
spec 86 1 970
spec 85 127 5757
spec 5756 364 5758
* 127 1
* 5760 364
* 364 5
* 5762 512
= 5763 5425
= 5418 5083
spec 66 127 970
spec 5765 1 5766
refl 5761
law 5768
subst 5764 5760 5752 5767 5769
= 1 5763
* 5762 1
* 364 59
= 5772 5773
* 5733 1
* 512 59
= 5775 5776
all 5777
spec 86 127 970
spec 5778 1 5779
spec 5774 364 5780
subst 5771 5761 5749 5781 5769
subst 5751 5761 5753 5770 5782
subst 5751 5753 5082 5759 5783
* 127 5418
* 364 5733
= 5786 5418
refl 5785
law 5788
subst 5787 5418 5083 5742 5789
* 5100 1
* 364 5739
= 5791 5792
spec 5778 364 5779
spec 5793 1 5794
subst 5748 5785 5749 5790 5795
subst 5748 5749 5082 5784 5796
refl 5731
law 5798
subst 5747 5730 5082 5797 5799
subst 5735 5736 5216 5745 5800
* 5212 1
+ 5791 5739
= 5802 5803
* 5373 1
* 5141 1
+ 5806 59
= 5805 5807
all 5808
spec 80 5081 970
spec 5809 364 5810
spec 5804 1 5811
subst 5729 5731 5216 5801 5812
refl 5726
law 5814
subst 5728 5721 5216 5813 5815
+ 1 5723
= 5724 5817
spec 56 1 970
refl 5722
law 5820
subst 5818 55 1 5819 5821
subst 5725 5726 5217 5816 5822
* 5213 1
+ 55 5802
= 5824 5825
spec 988 5208 989
spec 5826 1 5827
subst 5720 5722 5217 5823 5828
= 5071 64
subst 5830 3212 5209 5459 5074
subst 5717 5718 5217 5829 5831
refl 5714
law 5833
subst 5716 3812 5217 5832 5834
+ 1 5071
= 5079 5836
= 5067 1
= 5067 3987
= 5066 1
= 5066 70
refl 5060
law 5842
subst 5841 3212 5209 5459 5843
subst 5840 5243 5095 5289 5844
refl 5061
law 5846
subst 5839 5060 5095 5845 5847
subst 5838 5125 5088 5163 5848
+ 5061 3812
refl 5850
law 5851
subst 5837 5061 5088 5849 5852
subst 5080 5714 5475 5835 5853
subst 5080 5475 5091 5713 5854
subst 5080 5091 5054 5474 5855
subst 5069 3812 17 5078 5856
subst 5059 5061 512 5065 5857
mp 5055 5056 5858
intro 5859
mp 5052 970 5860
intro 5861
gen 5862
mp 5046 970 5863
intro 5864
dne 5865
mp 5043 970 5866
intro 5867
gen 5868
mp 465 5038 5869
intro 5870
dne 5871
mp 479 5032 5872
intro 5873
intro 5874
intro 5875
gen 5876
gen 5877
gen 5878
gen 5879
gen 5880
mp 489 5025 5881
intro 5882
* 127 112
+ 5884 17
* 666 5885
+ 112 5886
= 5887 1
* 5 112
* 1 5889
* 17 112
* 1 5891
* 112 112
* 17 5893
* 1 5894
+ 17 5891
+ 5 5896
+ 5895 5897
+ 5892 5898
+ 5890 5899
+ 64 5900
* 5 5885
+ 5902 112
* 5903 561
+ 5904 17
= 1 5905
= 5905 1
+ 5895 5896
+ 5892 5908
+ 5890 5909
+ 64 5910
+ 5911 5
* 5 17
* 17 127
* 5 5914
* 112 127
* 5 5916
* 127 127
* 112 5918
* 5 5919
+ 112 5916
+ 5920 5921
+ 5917 5922
+ 5915 5923
+ 5913 5924
+ 5925 17
= 5926 1
+ 5910 5
+ 64 5928
+ 5924 17
+ 5913 5930
+ 5913 1
= 5931 5932
= 5930 1
+ 5909 5
+ 5890 5935
+ 5923 17
+ 5915 5937
+ 5915 1
= 5938 5939
= 5937 1
+ 5908 5
+ 5892 5942
+ 5922 17
+ 5917 5944
+ 5917 1
= 5945 5946
= 5944 1
+ 5896 5
+ 5895 5949
+ 5921 17
+ 5920 5951
+ 5920 1
= 5952 5953
= 5951 1
+ 5 5891
+ 17 5956
+ 112 25
+ 17 113
= 5958 5959
all 5675
spec 34 17 970
spec 5961 5 5962
spec 5960 5891 5963
+ 5891 5
+ 17 5965
+ 5916 17
+ 112 5967
= 5968 113
+ 5916 1
+ 1 5916
= 5970 5971
spec 15 5891 970
spec 5972 5 5973
refl 5966
law 5975
subst 5969 5965 5956 5974 5976
+ 5921 1
+ 112 5970
= 5978 5979
+ 2718 1
= 5981 5673
all 5982
spec 23 17 970
spec 5983 5891 5984
spec 5980 5 5985
subst 5955 5966 5957 5977 5986
subst 5955 5957 5897 5964 5987
refl 5950
law 5989
subst 5954 5949 5897 5988 5990
+ 5922 1
+ 5920 5978
= 5992 5993
* 364 364
* 127 5995
* 17 5996
+ 5997 5
+ 5998 1
+ 5997 8
= 5999 6000
all 6001
spec 23 5895 970
spec 6002 5896 6003
spec 5994 5 6004
subst 5948 5950 5898 5991 6005
refl 5943
law 6007
subst 5947 5942 5898 6006 6008
+ 5923 1
+ 5917 5992
= 6010 6011
* 17 5081
+ 6013 5
+ 6014 1
+ 6013 8
= 6015 6016
all 6017
spec 23 5892 970
spec 6018 5908 6019
spec 6012 5 6020
subst 5941 5943 5899 6009 6021
refl 5936
law 6023
subst 5940 5935 5899 6022 6024
+ 5924 1
+ 5915 6010
= 6026 6027
* 112 364
* 17 6029
+ 6030 5
+ 6031 1
+ 6030 8
= 6032 6033
all 6034
spec 23 5890 970
spec 6035 5909 6036
spec 6028 5 6037
subst 5934 5936 5900 6025 6038
refl 5929
law 6040
subst 5933 5928 5900 6039 6041
+ 5925 1
+ 5913 6026
= 6043 6044
+ 5965 1
+ 5891 8
= 6046 6047
all 6048
spec 23 64 970
spec 6049 5910 6050
spec 6045 5 6051
subst 5927 5929 5901 6042 6052
= 5905 42
= 5904 1
+ 5892 17
+ 64 6056
+ 51 112
* 6057 6058
+ 5917 112
+ 5913 6060
* 6061 5402
= 6062 1
+ 64 5890
+ 6064 5909
+ 5913 5915
+ 6066 1
+ 5913 5939
= 6067 6068
spec 6049 5890 6050
spec 6069 5909 6070
* 64 6058
* 6056 6058
+ 6072 6073
* 5913 5402
* 6060 5402
+ 6075 6076
= 6077 1
+ 6064 6073
+ 6066 6076
= 6080 6067
= 6076 1
+ 5892 5895
+ 6083 5896
+ 5917 5920
+ 6085 1
+ 5917 5953
= 6086 6087
spec 6018 5895 6019
spec 6088 5896 6089
* 5892 6058
* 17 6058
+ 6091 6092
* 5917 5402
* 112 5402
+ 6094 6095
= 6096 1
+ 6083 6092
+ 6085 6095
= 6099 6086
= 6095 1
+ 5256 5891
* 112 51
+ 6103 5916
= 6104 5971
spec 53 17 970
refl 6102
law 6107
subst 6105 5256 17 6106 6108
* 112 216
+ 6103 238
= 6110 6111
* 127 8
* 127 5
+ 6114 5760
= 6113 6115
all 6116
spec 74 17 970
spec 6117 51 6118
spec 6112 112 6119
subst 6101 6102 5896 6109 6120
refl 6098
law 6122
subst 6100 6092 5896 6121 6123
+ 1 6095
= 6096 6125
= 6094 1
* 5892 51
* 5892 112
+ 6128 6129
* 5917 51
* 5917 127
+ 6131 6132
= 6133 1
+ 5892 6129
+ 5917 6132
= 6136 5946
= 6132 1
* 5891 112
* 1 6139
* 5916 127
* 5 6141
= 6142 59
* 5916 1
* 112 5760
= 6144 6145
* 6114 1
* 127 59
= 6147 6148
all 6149
spec 86 17 970
spec 6150 112 6151
spec 6146 112 6152
refl 6140
law 6154
subst 6143 6139 5894 6153 6155
* 5917 1
* 5 6144
= 6157 6158
spec 85 5891 5757
spec 6159 112 6160
subst 6138 6140 5895 6156 6161
refl 6135
law 6163
subst 6137 6129 5895 6162 6164
+ 1 6132
= 6133 6166
spec 53 5892 970
refl 6130
law 6169
subst 6167 6128 5892 6168 6170
subst 6134 6135 6083 6165 6171
* 5917 216
+ 6131 6157
= 6173 6174
* 6013 8
* 6013 5
* 6013 1
+ 6177 6178
= 6176 6179
all 6180
spec 74 5892 970
spec 6181 51 6182
spec 6175 112 6183
subst 6127 6130 6083 6172 6184
refl 6093
law 6186
subst 6126 6091 6083 6185 6187
subst 6097 6098 6084 6124 6188
* 6060 1
+ 6157 238
= 6190 6191
* 6014 1
+ 6178 59
= 6193 6194
all 6195
spec 80 5892 970
spec 6196 17 6197
spec 6192 6058 6198
subst 6082 6093 6084 6189 6199
subst 6082 6084 5909 6090 6200
refl 6079
law 6202
subst 6081 6073 5909 6201 6203
+ 1 6076
= 6077 6205
= 6075 1
* 64 51
* 64 112
+ 6208 6209
* 5913 51
* 5913 127
+ 6211 6212
= 6213 1
+ 64 6209
+ 5913 6212
= 6216 5932
* 5913 1
* 5 70
= 6218 6219
spec 85 5 5757
spec 6220 112 6221
refl 6215
law 6223
subst 6217 6209 5890 6222 6224
+ 1 6212
= 6213 6226
spec 53 64 970
refl 6210
law 6229
subst 6227 6208 64 6228 6230
subst 6214 6215 6064 6225 6231
* 5913 216
+ 6211 6218
= 6233 6234
* 5891 8
* 5891 5
* 5891 1
+ 6237 6238
= 6236 6239
all 6240
spec 74 64 970
spec 6241 51 6242
spec 6235 112 6243
subst 6207 6210 6064 6232 6244
refl 6074
law 6246
subst 6206 6072 6064 6245 6247
subst 6078 6079 6065 6204 6248
* 6061 1
+ 6218 6190
= 6250 6251
* 5965 1
+ 6238 59
= 6253 6254
all 6255
spec 80 64 970
spec 6256 6056 6257
spec 6252 6058 6258
subst 6063 6074 6065 6249 6259
subst 6063 6065 5911 6071 6260
* 6057 283
* 6061 561
= 6263 6250
= 561 1
+ 112 51
spec 5653 51 5654
= 1 5428
= 5428 1
+ 112 0
s 6270
= 5435 193
add0 112
law 6273
refl 6271
law 6275
subst 6272 6270 112 6274 6276
addS 112 0
law 6278
subst 6269 6271 283 6277 6279
refl 6266
law 6281
subst 6268 6266 283 6280 6282
subst 6265 6266 6058 6267 6283
refl 6262
law 6285
subst 6264 283 6058 6284 6286
* 1 561
= 5904 6288
= 5903 1
+ 64 5892
+ 6291 17
+ 5913 5917
+ 6293 1
+ 5913 5946
= 6294 6295
spec 6049 5892 6050
spec 6296 17 6297
= 5903 2920
= 5902 1
* 1 5956
* 5 25
+ 5913 59
= 6302 6303
spec 73 5 5307
spec 6304 5891 6305
= 5902 59
= 5885 1
= 5885 42
= 5760 5752
spec 66 112 970
spec 6310 17 6311
refl 445
law 6313
subst 6309 348 5891 6312 6314
subst 6308 5965 5956 5974 6315
refl 448
law 6317
subst 6307 445 5956 6316 6318
subst 6300 6301 6291 6306 6319
refl 449
law 6321
subst 6299 448 6291 6320 6322
subst 6290 6292 6057 6298 6323
refl 450
law 6325
subst 6289 449 6057 6324 6326
subst 6055 6262 6059 6287 6327
subst 6055 6059 5911 6261 6328
refl 451
law 6330
subst 6054 450 5911 6329 6331
subst 5907 5912 5901 6053 6332
subst 5906 451 5901 6333 6331
+ 5895 5956
+ 5892 6335
+ 5890 6336
+ 64 6337
+ 17 6338
+ 17 5916
+ 5920 6340
+ 5917 6341
+ 5915 6342
+ 5913 6343
+ 112 6344
= 6345 1
+ 17 6337
+ 64 6347
+ 112 6343
+ 5913 6349
= 6350 5932
= 6349 1
+ 17 6336
+ 5890 6353
+ 112 6342
+ 5915 6355
= 6356 5939
= 6355 1
+ 17 6335
+ 5892 6359
+ 112 6341
+ 5917 6361
= 6362 5946
= 6361 1
+ 5895 5957
+ 112 6340
+ 5920 6366
= 6367 5953
refl 6365
law 6369
subst 6368 5957 5897 5964 6370
+ 112 5953
+ 5920 113
= 6372 6373
spec 5961 5895 5962
spec 6374 5956 6375
subst 6364 6365 5898 6371 6376
refl 6360
law 6378
subst 6363 6359 5898 6377 6379
+ 112 5946
+ 5917 113
= 6381 6382
spec 5961 5892 5962
spec 6383 6335 6384
subst 6358 6360 5899 6380 6385
refl 6354
law 6387
subst 6357 6353 5899 6386 6388
+ 112 5939
+ 5915 113
= 6390 6391
spec 5961 5890 5962
spec 6392 6336 6393
subst 6352 6354 5900 6389 6394
refl 6348
law 6396
subst 6351 6347 5900 6395 6397
+ 112 5932
+ 5913 113
= 6399 6400
spec 5961 64 5962
spec 6401 6337 6402
subst 6346 6348 5901 6398 6403
= 5887 113
= 5886 1
* 1 112
+ 1 6407
+ 51 6408
* 6409 5956
* 5 127
+ 5 6411
+ 51 6412
* 6413 6340
= 6414 1
+ 5890 6083
+ 64 6416
+ 5956 6417
+ 5915 6085
+ 5913 6419
+ 6340 6420
= 6421 1
+ 5895 5891
+ 5892 6423
+ 5890 6424
+ 64 6425
+ 5 6426
+ 5920 5916
+ 5917 6428
+ 5915 6429
+ 5913 6430
+ 17 6431
= 6432 1
+ 5 6425
+ 64 6434
+ 17 6430
+ 5913 6436
= 6437 5932
= 6436 1
+ 5 6424
+ 5890 6440
+ 17 6429
+ 5915 6442
= 6443 5939
= 6442 1
+ 5 6423
+ 5892 6446
+ 17 6428
+ 5917 6448
= 6449 5946
+ 17 5953
+ 5920 25
= 6451 6452
spec 5506 5895 5507
spec 6453 5891 6454
refl 6447
law 6456
subst 6450 6446 6335 6455 6457
+ 17 5946
+ 5917 25
= 6459 6460
spec 5506 5892 5507
spec 6461 6423 6462
subst 6445 6447 6336 6458 6463
refl 6441
law 6465
subst 6444 6440 6336 6464 6466
+ 17 5939
+ 5915 25
= 6468 6469
spec 5506 5890 5507
spec 6470 6424 6471
subst 6439 6441 6337 6467 6472
refl 6435
law 6474
subst 6438 6434 6337 6473 6475
+ 17 5932
+ 5913 25
= 6477 6478
spec 5506 64 5507
spec 6479 6425 6480
subst 6433 6435 6338 6476 6481
+ 5891 6417
+ 5 6483
+ 5916 6420
+ 17 6485
= 6486 25
= 6485 1
+ 5891 6416
+ 64 6489
+ 5916 6419
+ 5913 6491
= 6492 5932
= 6491 1
+ 5891 6083
+ 5890 6495
+ 5916 6085
+ 5915 6497
= 6498 5939
= 6497 1
+ 5891 5895
+ 5892 6501
+ 5916 5920
+ 5917 6503
= 6504 5946
spec 5972 5895 5973
refl 6502
law 6507
subst 6505 6501 6423 6506 6508
+ 5916 5946
+ 5917 5970
= 6510 6511
+ 5081 8
+ 5081 1
+ 5 6514
= 6513 6515
all 6516
spec 34 5891 970
spec 6517 5892 6518
spec 6512 5895 6519
subst 6500 6502 6424 6509 6520
refl 6496
law 6522
subst 6499 6495 6424 6521 6523
+ 5916 5939
+ 5915 5970
= 6525 6526
spec 6517 5890 6518
spec 6527 6083 6528
subst 6494 6496 6425 6524 6529
refl 6490
law 6531
subst 6493 6489 6425 6530 6532
+ 5916 5932
+ 5913 5970
= 6534 6535
spec 6517 64 6518
spec 6536 6416 6537
subst 6488 6490 6426 6533 6538
refl 6484
law 6540
subst 6487 6483 6426 6539 6541
+ 6340 1
+ 17 5970
= 6543 6544
spec 5159 5891 5160
spec 6545 6417 6546
subst 6422 6484 6427 6542 6547
subst 6422 6427 6338 6482 6548
* 51 5956
* 6408 5956
+ 6550 6551
* 51 6340
* 6412 6340
+ 6553 6554
= 6555 1
+ 5956 6551
+ 6340 6554
= 6558 6543
= 6554 1
+ 5890 5895
+ 6291 6561
+ 5915 5920
+ 6293 6563
= 6564 1
+ 5892 6561
+ 64 6566
+ 5917 6563
+ 5913 6568
= 6569 5932
+ 5917 5939
+ 5915 5946
= 6571 6572
+ 6013 1
+ 5 6574
= 6016 6575
all 6576
spec 34 5892 970
spec 6577 5890 6578
spec 6573 5895 6579
refl 6567
law 6581
subst 6570 6566 6416 6580 6582
spec 6296 6561 6297
subst 6565 6567 6417 6583 6584
* 6407 5956
+ 6301 6586
* 5 6340
* 6411 6340
+ 6588 6589
= 6590 1
+ 6291 6586
+ 6293 6589
= 6593 6294
= 6589 1
* 6407 5
* 6407 5891
+ 6596 6597
* 6411 17
* 6411 5916
+ 6599 6600
= 6601 1
+ 5890 6597
+ 5915 6600
= 6604 5939
= 6600 1
* 112 5891
* 1 6607
* 127 5916
* 5 6609
= 6610 59
= 6609 1
* 348 112
* 5884 127
= 6614 5752
refl 6613
law 6616
subst 6615 348 5891 6312 6617
= 1 6614
* 5884 1
* 127 238
= 6620 6621
all 5774
spec 86 112 970
spec 6623 17 6624
spec 6622 112 6625
subst 6619 6613 6607 6626 6617
subst 6612 6613 6139 6618 6627
subst 6612 6139 5894 6153 6628
refl 6608
law 6630
subst 6611 6607 5894 6629 6631
* 6411 1
* 5 5760
= 6633 6634
spec 85 112 5757
spec 6635 5891 6636
subst 6606 6608 5895 6632 6637
refl 6603
law 6639
subst 6605 6597 5895 6638 6640
+ 1 6600
= 6601 6642
= 6599 1
* 1 148
* 5 146
= 6646 59
spec 6310 5 6311
refl 6645
law 6649
subst 6647 148 5889 6648 6650
spec 6635 5 6636
subst 6644 6645 5890 6651 6652
refl 6598
law 6654
subst 6643 6596 5890 6653 6655
subst 6602 6603 6561 6641 6656
* 6411 25
+ 6599 6633
= 6658 6659
* 17 364
* 6661 8
* 6661 5
* 6661 1
+ 6663 6664
= 6662 6665
all 6666
spec 74 6407 970
spec 6667 5 6668
spec 6660 5891 6669
subst 6595 6598 6561 6657 6670
refl 6592
law 6672
subst 6594 6586 6561 6671 6673
+ 1 6589
= 6590 6675
refl 6587
law 6677
subst 6676 6301 6291 6306 6678
subst 6591 6592 6562 6674 6679
* 6412 1
+ 59 6633
= 6681 6682
spec 79 6407 5333
spec 6683 5956 6684
subst 6560 6587 6562 6680 6685
subst 6560 6562 6417 6585 6686
refl 6557
law 6688
subst 6559 6551 6417 6687 6689
+ 1 6554
= 6555 6691
= 6553 1
* 51 5891
+ 760 6694
* 51 5916
+ 1624 6696
= 6697 1
+ 5 6694
+ 17 6696
= 6700 25
spec 56 5891 970
refl 6699
law 6703
subst 6701 6694 5891 6702 6704
+ 1 6696
= 6697 6706
spec 56 5 970
refl 6695
law 6709
subst 6707 760 5 6708 6710
subst 6698 6699 5956 6705 6711
* 51 25
+ 1624 55
= 6713 6714
* 51 8
+ 760 55
= 6716 6717
all 6718
spec 74 51 970
spec 6719 5 6720
spec 6715 5891 6721
subst 6693 6695 5956 6712 6722
refl 6552
law 6724
subst 6692 6550 5956 6723 6725
subst 6556 6557 6418 6690 6726
* 6413 1
+ 55 6681
= 6728 6729
spec 988 6408 989
spec 6730 5956 6731
subst 6415 6552 6418 6727 6732
subst 6415 6418 6338 6549 6733
* 6409 445
* 6413 5885
= 6736 6728
refl 6735
law 6738
subst 6737 445 5956 6316 6739
* 1 5885
= 5886 6741
= 666 1
+ 6408 51
+ 6412 51
= 6745 1
+ 51 6407
+ 1 6747
+ 5 216
+ 51 8
= 6749 6750
spec 34 1 970
spec 33 51 6752
spec 6751 6407 6753
+ 6407 51
+ 1 6755
+ 6411 51
+ 5 6757
= 6758 8
+ 6411 1
+ 1 6411
= 6760 6761
spec 15 6407 970
spec 6762 51 6763
refl 6756
law 6765
subst 6759 6755 6747 6764 6766
+ 6412 1
+ 5 6760
= 6768 6769
spec 22 6407 5202
spec 6770 51 6771
subst 6746 6756 6748 6767 6772
subst 6746 6748 6409 6754 6773
s 6408
= 1 6745
+ 6408 0
s 6777
+ 6412 0
s 6779
= 6780 193
add0 6408
law 6782
refl 6778
law 6784
subst 6781 6777 6408 6783 6785
addS 6408 0
law 6787
subst 6746 6778 6775 6786 6788
refl 6744
law 6790
subst 6776 6744 6775 6789 6791
= 666 193
= 568 1
* 6058 1
* 5402 5
= 6796 1
+ 55 238
+ 760 6114
= 6799 1
+ 1 238
+ 5 6114
= 6802 8
spec 6310 1 6311
refl 6801
law 6805
subst 6803 238 6407 6804 6806
+ 1 6114
= 6799 6808
refl 6798
law 6810
subst 6809 55 1 5819 6811
subst 6800 6801 6408 6807 6812
* 5402 1
+ 55 5760
= 6814 6815
spec 988 112 989
spec 6816 1 6817
subst 6797 6798 6408 6813 6818
= 568 64
refl 288
law 6821
subst 6820 283 6058 6284 6822
subst 6794 6795 6408 6819 6823
refl 444
law 6825
subst 6793 288 6408 6824 6826
subst 6743 6775 6744 6792 6827
subst 6743 6744 6409 6774 6828
refl 446
law 6830
subst 6742 444 6409 6829 6831
subst 6406 6735 6410 6740 6832
subst 6406 6410 6338 6734 6833
refl 447
law 6835
subst 6405 446 6338 6834 6836
subst 5888 6339 5901 6404 6837
subst 5888 5901 451 6334 6838
gen 6839
gen 6840
gen 6841
gen 6842
mp 456 5883 6843
intro 6844
imp 423 4598
all 6846
imp 6847 89
all 6848
imp 6849 89
imp 204 6850
all 6851
spec 6851 1 970
spec 92 1 970
mp 92 6853 6854
intro 6855
imp 287 4598
all 6857
imp 6858 89
all 6859
imp 6860 89
imp 379 6861
imp 6851 6862
all 6863
= 7 0
imp 6865 89
all 6866
imp 6867 89
imp 6868 434
all 6869
imp 6870 89
all 6871
imp 6872 89
imp 97 6873
ind 6851
* 6 112
s 6876
* 6877 1
* 303 0
s 6879
= 6878 6880
imp 6881 89
all 6882
imp 6883 89
imp 6868 6884
all 6885
spec 6871 0 970
spec 181 1 970
imp 97 186
imp 855 6889
= 665 17
imp 6891 89
all 6892
imp 6893 89
imp 108 1273
imp 6894 6895
all 6896
spec 125 193 970
spec 6897 0 6898
spec 6890 1 6899
mp 6868 6900 970
spec 97 1 970
mp 97 6901 6902
mp 180 6888 6903
intro 6904
dne 6905
intro 6906
gen 6907
mp 6886 6887 6908
intro 6909
intro 6910
mp 6874 6875 6911
spec 3771 5 3772
mp 102 6913 3774
mp 379 6914 970
mp 204 970 6915
= 7 561
imp 6917 89
all 6918
imp 6919 89
* 3247 17
s 6921
= 4608 6922
imp 6923 89
all 6924
imp 6925 89
imp 6920 6926
all 6927
imp 6928 89
all 6929
imp 6930 89
* 384 5
= 6932 4820
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
all 6937
= 113 112
imp 6939 89
all 6940
imp 6941 89
* 514 5
= 6943 4831
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
imp 4589 6950
imp 4759 6951
imp 3245 6952
imp 3238 6953
imp 2804 3295
imp 229 6955
all 6956
* 685 5
s 4856
= 6958 6959
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 379 6966
imp 3376 6967
imp 6957 6968
imp 3291 6969
all 6970
= 216 519
imp 6972 89
all 6973
imp 6974 89
= 59 690
imp 6976 89
all 6977
imp 6978 89
imp 363 6979
imp 229 6980
all 6981
* 718 5
* 2465 1
s 6984
= 6983 6985
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 379 6992
imp 375 6993
imp 6982 6994
imp 6975 6995
all 6996
all 6997
spec 400 112 970
spec 6998 17 6999
spec 6971 17 7000
spec 6954 5 7001
mp 359 7002 970
mp 371 7003 970
spec 92 17 970
mp 6942 7004 7005
mp 740 7006 970
= 7 563
imp 7008 89
all 7009
imp 7010 89
* 4961 17
s 7012
= 4993 7013
imp 7014 89
all 7015
imp 7016 89
imp 7011 7017
all 7018
imp 7019 89
all 7020
imp 7021 89
= 7 810
imp 7023 89
all 7024
imp 7025 89
* 3520 1
* 3551 17
s 7028
= 7027 7029
imp 7030 89
all 7031
imp 7032 89
imp 7026 7033
all 7034
imp 7035 89
all 7036
imp 7037 89
* 127 7013
+ 7039 17
* 4961 7040
s 7041
= 4993 7042
imp 7043 89
all 7044
imp 7045 89
imp 7011 7046
all 7047
* 17 4820
+ 7049 1
spec 7036 7050 970
* 718 1
= 7052 5
imp 7053 89
all 7054
imp 7055 89
s 5071
* 4657 7057
* 112 7057
+ 7059 5
* 3247 7060
s 7061
= 1 7042
* 4961 1
s 7064
* 127 7065
+ 7066 1
* 4961 7067
s 7068
* 4963 7065
= 7069 7070
* 3551 1
s 7072
* 5 7073
+ 7074 1
* 3551 7075
s 7076
* 3551 5
s 7078
* 7079 7073
= 7077 7080
all 7081
spec 411 3247 970
spec 7082 112 7083
spec 7071 5 7084
refl 7062
law 7086
subst 7063 7062 7058 7085 7087
= 1 127
imp 7089 89
* 4963 7013
= 4993 7091
imp 7092 89
all 7093
imp 7094 89
* 3551 364
s 7096
= 7052 7097
imp 7098 89
all 7099
imp 7100 89
* 7097 5
= 7052 7102
imp 7103 89
all 7104
imp 7105 89
imp 7101 7106
= 4913 17
imp 7108 89
all 7109
imp 7110 89
= 4913 69
imp 7112 89
all 7113
imp 7114 89
imp 7111 7115
all 7116
* 193 512
s 7118
spec 249 7119 970
spec 7117 4657 7120
spec 7107 7057 7121
= 7 364
imp 7123 89
all 7124
imp 7125 89
= 7027 7097
imp 7127 89
all 7128
imp 7129 89
imp 4990 7130
spec 7131 1 970
spec 209 127 4541
spec 252 1 970
spec 251 127 7134
mp 7011 7135 970
mp 2636 7133 7136
mp 7090 7137 970
mp 7126 7132 7138
mp 4997 7122 7139
mp 7095 970 7140
intro 7141
* 3551 112
s 7143
* 7097 7144
= 7027 7145
imp 7146 89
all 7147
imp 7148 89
subst 4007 1 127 970 4130
* 810 690
s 7151
* 7152 1
= 7153 5
imp 7154 89
all 7155
imp 7156 89
* 7057 4657
= 1 7091
* 4963 1
* 1 4963
= 7160 7161
spec 66 4657 970
spec 7162 7057 7163
refl 7058
law 7165
subst 7159 7058 7158 7164 7166
* 2435 1
= 7168 7013
imp 7169 89
all 7170
imp 7171 89
= 7153 7144
imp 7173 89
all 7174
imp 7175 89
* 7144 5
= 7153 7177
imp 7178 89
all 7179
imp 7180 89
imp 7176 7181
* 1311 723
s 7183
* 7184 1
= 7185 17
imp 7186 89
all 7187
imp 7188 89
= 7185 69
imp 7190 89
all 7191
imp 7192 89
imp 7189 7193
all 7194
spec 249 2406 970
spec 7195 7057 7196
spec 7182 4657 7197
* 2406 17
= 7199 7057
spec 7170 17 970
mp 7200 7201 970
intro 7202
mp 7172 7198 7203
subst 7157 7158 7058 7167 7204
subst 7149 127 1 7150 7205
mp 7095 970 7206
intro 7207
mp 7090 7142 7208
intro 7209
dne 7210
subst 7056 7058 7062 7088 7211
intro 7212
gen 7213
mp 7048 7051 7214
intro 7215
mp 7038 970 7216
intro 7217
gen 7218
mp 6935 970 7219
intro 7220
dne 7221
mp 7022 970 7222
intro 7223
gen 7224
mp 6938 7007 7225
intro 7226
dne 7227
mp 6931 970 7228
intro 7229
gen 7230
mp 6849 6916 7231
intro 7232
dne 7233
intro 7234
intro 7235
gen 7236
mp 6864 6912 7237
mp 6852 6856 7238
intro 7239
intro 7240
gen 7241
gen 7242
mp 443 6845 7243
intro 7244
s 148
* 17 7246
+ 7247 5
* 112 7248
s 7249
= 7250 1
* 17 17
* 5 7252
* 1 7253
* 1 17
+ 7255 5913
+ 7254 7256
+ 51 7257
s 348
* 7259 7246
= 1 7260
= 7260 1
+ 51 5913
+ 51 7255
* 7263 7264
+ 51 5891
+ 51 5889
* 7266 7267
= 7268 1
+ 7254 5913
+ 7264 7270
* 5 5894
+ 7272 5891
+ 7267 7273
= 7274 1
+ 7255 7270
+ 51 7276
+ 5889 7273
+ 51 7278
= 7279 216
+ 7272 1
+ 5889 7281
+ 5889 1
+ 7272 7283
= 7282 7284
+ 5914 8
+ 5914 1
+ 5 7287
= 7286 7288
all 7289
spec 34 7255 970
spec 7290 7254 7291
spec 7285 5913 7292
refl 7277
law 7294
subst 7280 7276 7257 7293 7295
+ 7267 1
+ 51 7283
= 7297 7298
+ 984 1
= 7300 6750
all 7301
spec 23 51 970
spec 7302 7255 7303
spec 7299 7270 7304
subst 7275 7277 7258 7296 7305
* 51 7264
* 5913 7264
+ 7307 7308
* 51 7267
* 5891 7267
+ 7310 7311
= 7312 1
+ 7264 7308
+ 7267 7311
= 7315 7297
= 7311 1
+ 5913 7254
+ 5891 1
+ 1 5891
= 7319 7320
spec 15 5913 970
spec 7321 7254 7322
* 5913 7255
+ 6211 7324
* 5891 51
* 5891 5889
+ 7326 7327
= 7328 1
+ 5913 7324
+ 5891 7327
= 7331 7319
= 7327 1
* 1 7252
* 5 7334
* 5 5893
* 17 7336
= 7337 1
* 64 7252
spec 6220 7252 6221
* 59 7252
* 69 5893
* 1 5893
= 7342 7343
= 70 7255
spec 66 5 970
spec 7345 1 7346
refl 7341
law 7348
subst 7344 59 64 7347 7349
= 1 7342
* 148 1
* 112 59
= 7352 7353
all 7354
spec 86 5 970
spec 7355 1 7356
spec 84 7252 7357
subst 7351 7341 7335 7358 7349
subst 7338 7341 7339 7350 7359
subst 7338 7339 7254 7340 7360
* 17 7255
* 5 7362
* 112 5889
* 17 7364
= 7365 70
= 7364 1
* 7255 17
* 5889 1
* 5 238
= 7369 7370
spec 85 17 5757
spec 7371 17 7372
* 70 17
* 148 112
= 7375 6407
= 238 6407
spec 66 17 970
spec 7377 1 7378
refl 7374
law 7380
subst 7376 70 7255 7379 7381
= 1 7375
spec 6150 1 6151
spec 7354 17 7384
subst 7383 7374 7362 7385 7381
subst 7367 7374 7368 7382 7386
subst 7367 7368 7334 7373 7387
refl 7363
law 7389
subst 7366 7362 7334 7388 7390
* 17 238
= 6238 7392
spec 7355 17 7356
spec 7393 7255 7394
subst 7333 7363 7335 7391 7395
subst 7333 7335 7254 7361 7396
refl 7330
law 7398
subst 7332 7324 7254 7397 7399
+ 1 7327
= 7328 7401
spec 53 5913 970
refl 7325
law 7404
subst 7402 6211 5913 7403 7405
subst 7329 7330 7318 7400 7406
* 5891 216
+ 7326 6238
= 7408 7409
* 5916 8
* 5916 5
+ 7412 6144
= 7411 7413
all 7414
spec 74 5913 970
spec 7415 51 7416
spec 7410 7255 7417
subst 7317 7325 7318 7407 7418
subst 7317 7318 7270 7323 7419
refl 7314
law 7421
subst 7316 7308 7270 7420 7422
+ 1 7311
= 7312 7424
= 7310 1
* 51 7255
+ 965 7427
* 51 5889
+ 965 7429
= 7430 1
+ 51 7427
+ 51 7429
= 7433 216
spec 56 7255 970
refl 7432
law 7436
subst 7434 7427 7255 7435 7437
+ 1 7429
= 7430 7439
refl 7428
law 7441
subst 7440 965 51 971 7442
subst 7431 7432 7264 7438 7443
* 51 216
+ 965 55
= 7445 7446
spec 6719 51 6720
spec 7447 7255 7448
subst 7426 7428 7264 7444 7449
refl 7309
law 7451
subst 7425 7307 7264 7450 7452
subst 7313 7314 7271 7423 7453
* 7266 1
+ 55 6238
= 7455 7456
spec 988 5913 989
spec 7457 7264 7458
subst 7269 7309 7271 7454 7459
subst 7269 7271 7258 7306 7460
* 7263 402
* 7266 7246
= 7463 7455
= 7246 1
+ 7255 51
+ 1 5889
= 7283 7467
spec 15 7255 970
spec 7468 51 7469
s 7255
+ 5889 51
= 1 7472
= 7472 1
+ 7255 0
s 7475
+ 5889 0
s 7477
= 7478 193
add0 7255
law 7480
refl 7476
law 7482
subst 7479 7475 7255 7481 7483
addS 7255 0
law 7485
subst 7474 7476 7471 7484 7486
refl 7466
law 7488
subst 7473 7466 7471 7487 7489
= 7246 193
refl 402
law 7492
subst 7491 70 7255 7379 7493
subst 7465 7471 7466 7490 7494
subst 7465 7466 7264 7470 7495
refl 7462
law 7497
subst 7464 402 7264 7496 7498
* 1 7246
= 7260 7500
= 7259 1
+ 5913 51
spec 7321 51 7322
s 5913
+ 5891 51
= 1 7506
= 7506 1
+ 5913 0
s 7509
+ 5891 0
s 7511
= 7512 193
add0 5913
law 7514
refl 7510
law 7516
subst 7513 7509 5913 7515 7517
addS 5913 0
law 7519
subst 7508 7510 7505 7518 7520
refl 7503
law 7522
subst 7507 7503 7505 7521 7523
= 7259 193
spec 7377 5 7378
refl 407
law 7527
subst 7525 69 5913 7526 7528
subst 7502 7505 7503 7524 7529
subst 7502 7503 7263 7504 7530
refl 408
law 7532
subst 7501 407 7263 7531 7533
subst 7262 7462 7265 7499 7534
subst 7262 7265 7258 7461 7535
subst 7261 408 7258 7536 7533
+ 7257 51
+ 5889 5891
+ 7272 7539
+ 7540 51
= 7541 1
+ 51 7256
+ 7254 7543
+ 7272 216
+ 51 7281
= 7545 7546
* 17 5919
+ 7548 8
+ 7548 1
+ 5 7550
= 7549 7551
all 7552
spec 34 7254 970
spec 7553 51 7554
spec 7547 7256 7555
+ 7256 51
+ 7254 7557
+ 7539 51
+ 7272 7559
= 7560 7281
= 7559 1
+ 7255 7263
+ 5889 216
= 7564 7298
spec 7290 51 7291
spec 7565 5913 7566
+ 7255 7503
+ 5889 7506
= 7569 7283
refl 7568
law 7571
subst 7570 7503 7263 7504 7572
+ 7539 1
+ 5889 7319
= 7574 7575
+ 5914 5
+ 7577 1
= 7578 7286
all 7579
spec 23 7255 970
spec 7580 5913 7581
spec 7576 51 7582
subst 7562 7568 7563 7573 7583
subst 7562 7563 7543 7567 7584
refl 7558
law 7586
subst 7561 7557 7543 7585 7587
+ 7540 1
+ 7272 7574
= 7589 7590
+ 7548 5
+ 7592 1
= 7593 7549
all 7594
spec 23 7254 970
spec 7595 7256 7596
spec 7591 51 7597
subst 7542 7558 7544 7588 7598
subst 7542 7544 7258 7556 7599
s 7257
= 1 7541
+ 7257 0
s 7603
+ 7540 0
s 7605
= 7606 193
add0 7257
law 7608
refl 7604
law 7610
subst 7607 7603 7257 7609 7611
addS 7257 0
law 7613
subst 7542 7604 7601 7612 7614
refl 7538
law 7616
subst 7602 7538 7601 7615 7617
= 7250 193
= 7249 1
* 1 5913
+ 7621 5
+ 1 7622
* 17 7623
* 5 5891
+ 7625 17
+ 5 7626
* 112 7627
= 7628 1
* 17 7622
+ 70 7630
* 112 7626
+ 148 7632
= 7633 1
+ 7255 7630
+ 5889 7632
= 7636 7283
= 7632 1
* 17 7621
+ 7639 69
* 112 7625
+ 7641 348
= 7642 1
+ 7254 69
+ 7272 348
= 7645 7281
refl 7644
law 7647
subst 7646 69 5913 7526 7648
+ 1 348
= 7642 7650
= 7641 1
* 17 5913
* 1 7653
* 5 6607
= 7655 59
= 6607 1
* 5913 17
spec 7393 17 7394
* 69 17
= 6613 6407
refl 7660
law 7662
subst 7661 69 5913 7526 7663
= 1 6613
* 348 1
* 112 70
= 7666 7667
spec 6150 5 6151
spec 7668 17 7669
subst 7665 7660 7653 7670 7663
subst 7657 7660 7658 7664 7671
subst 7657 7658 7253 7659 7672
refl 7654
law 7674
subst 7656 7653 7253 7673 7675
* 7255 5913
spec 7371 5913 7372
* 70 5913
* 148 5891
= 7680 5892
refl 7679
law 7682
subst 7681 70 7255 7379 7683
= 1 7680
spec 7354 5913 7384
subst 7685 7679 7639 7686 7683
subst 7652 7679 7677 7684 7687
subst 7652 7677 7654 7678 7688
subst 7652 7654 7254 7676 7689
refl 7640
law 7691
subst 7651 7639 7254 7690 7692
subst 7643 7644 7270 7649 7693
+ 7625 1
* 112 7695
+ 7641 238
= 7696 7697
spec 6117 7621 6118
spec 7698 5 7699
subst 7638 7640 7270 7694 7700
refl 7635
law 7702
subst 7637 7630 7270 7701 7703
+ 1 7632
= 7633 7705
refl 7631
law 7707
subst 7706 70 7255 7379 7708
subst 7634 7635 7276 7704 7709
spec 6117 1 6118
spec 5269 7622 7711
subst 7629 7631 7276 7710 7712
subst 7629 7276 7257 7293 7713
= 7249 238
= 7248 1
+ 7622 1
+ 7626 5
= 7718 1
+ 7621 13
+ 7625 8
+ 5 7695
= 7721 7722
* 17 5916
+ 7724 8
+ 7724 1
+ 5 7726
= 7725 7727
all 7728
spec 34 7621 970
spec 7729 1 7730
spec 7723 5 7731
+ 7621 8
+ 7625 18
= 7734 7695
refl 7733
law 7736
subst 7735 8 13 5464 7737
+ 7626 1
+ 7625 25
= 7739 7740
+ 7724 5
+ 7742 1
= 7743 7725
all 7744
spec 23 7621 970
spec 7745 5 7746
spec 7741 1 7747
subst 7719 7733 7720 7738 7748
subst 7719 7720 7623 7732 7749
= 7248 13
= 7247 1
* 5 7264
* 17 7267
= 7754 1
+ 5 7621
spec 4567 7621 4568
* 5 7255
+ 5253 7758
* 17 5889
+ 5256 7760
= 7761 1
+ 5 7758
+ 17 7760
= 7764 25
= 7760 1
* 64 17
spec 6220 17 6221
* 59 17
* 69 112
= 7770 6407
refl 7769
law 7772
subst 7771 59 64 7347 7773
= 1 7770
spec 84 17 7357
subst 7775 7769 7758 7776 7773
subst 7766 7769 7767 7774 7777
subst 7766 7767 7621 7768 7778
refl 7763
law 7780
subst 7765 7758 7621 7779 7781
+ 1 7760
= 7761 7783
refl 7759
law 7785
subst 7784 5253 5 5279 7786
subst 7762 7763 7756 7782 7787
spec 5286 7255 5287
subst 7755 7759 7756 7788 7789
subst 7755 7756 7622 7757 7790
= 7247 70
refl 403
law 7793
subst 7792 402 7264 7496 7794
subst 7752 7753 7622 7791 7795
refl 404
law 7797
subst 7751 403 7622 7796 7798
subst 7716 7717 7623 7750 7799
refl 405
law 7801
subst 7715 404 7623 7800 7802
subst 7620 7624 7257 7714 7803
refl 406
law 7805
subst 7619 405 7257 7804 7806
subst 7251 7601 7538 7618 7807
subst 7251 7538 7258 7600 7808
subst 7251 7258 408 7537 7809
gen 7810
gen 7811
gen 7812
mp 412 7245 7813
intro 7814
* 1730 5
* 2406 1
s 7817
= 7816 7818
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
= 58 364
imp 7826 89
all 7827
spec 3244 193 970
spec 220 1 970
mp 220 7829 7830
= 113 127
imp 7832 89
all 7833
imp 7834 89
imp 635 186
imp 3118 7836
spec 6897 17 6898
spec 7837 112 7838
+ 193 5
= 7840 17
spec 421 5 970
+ 6 17
= 7843 1
+ 51 13
+ 168 5
= 1 7846
= 7846 1
+ 51 17
+ 7849 5
= 7850 1
+ 51 18
= 7852 216
refl 6750
law 7854
subst 7853 8 13 5464 7855
+ 7849 1
+ 51 25
= 7857 7858
spec 7302 5 7303
spec 7859 1 7860
subst 7851 6750 7845 7856 7861
= 7846 13
= 168 1
+ 5 51
spec 4567 51 4568
+ 17 51
= 1 7867
= 7867 1
+ 5 0
s 7870
+ 17 0
s 7872
= 7873 193
add0 5
law 7875
refl 7871
law 7877
subst 7874 7870 5 7876 7878
addS 5 0
law 7880
subst 7869 7871 6 7879 7881
refl 7865
law 7883
subst 7868 7865 6 7882 7884
subst 7864 7865 984 7866 7885
refl 7
law 7887
subst 7863 6 984 7886 7888
subst 7848 7300 7845 7862 7889
subst 7847 7 7845 7890 7888
+ 216 5
spec 7302 1 7303
spec 7301 5 7893
= 7843 42
= 6 1
spec 15 1 970
spec 14 51 7897
= 1 7865
= 7865 1
s 1219
= 7871 193
add0 1
law 7903
refl 7901
law 7905
subst 7902 1219 1 7904 7906
addS 1 0
law 7908
subst 7900 7901 193 7907 7909
refl 1237
law 7911
subst 7899 1237 193 7910 7912
subst 7896 1237 216 7898 7913
refl 7840
law 7915
subst 7895 193 216 7914 7916
subst 7844 7892 7845 7894 7917
subst 7844 7845 7 7891 7918
subst 7844 7 17 970 7919
mp 7841 7842 7920
intro 7921
mp 423 7839 7922
mp 7835 7923 970
mp 4589 7831 7924
* 3398 5
s 7168
= 7926 7927
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
* 1730 1
* 1729 1729
* 1729 7936
s 7937
= 7935 7938
imp 7939 89
all 7940
= 216 1729
imp 7942 89
all 7943
imp 7944 89
spec 346 380 970
= 216 568
imp 7947 89
all 7948
imp 7949 89
imp 229 7950
imp 4767 7951
spec 236 168 970
spec 7952 364 7953
mp 4763 7954 4798
mp 3291 7955 970
mp 7945 7946 7956
* 563 690
s 7958
* 7959 5
s 7153
= 7960 7961
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
* 561 17
* 561 3397
* 7969 7970
+ 7971 5
* 3398 7972
= 7973 7927
imp 7974 89
all 7975
imp 7976 89
* 283 1729
* 1744 7978
+ 7979 1
spec 7966 7980 970
* 1730 7980
* 2406 7979
s 7983
= 7982 7984
spec 7975 7979 970
= 7973 1
* 1730 7979
+ 7988 7935
* 3398 7971
+ 7990 7926
= 7991 1
+ 7988 7938
* 3397 3397
* 3397 7994
s 7995
+ 7990 7996
= 7997 1
* 513 7979
s 7999
+ 7988 8000
* 2319 7971
s 8002
+ 7990 8003
= 8004 1
+ 1730 513
* 8006 7979
s 8007
+ 3398 2319
* 8009 7971
s 8010
* 1 7971
s 8012
= 8011 8013
= 1 2435
= 2435 1
+ 283 168
* 8017 512
s 8018
+ 561 283
* 8020 519
s 8021
= 8022 1
+ 1729 513
s 8024
= 1 8009
+ 3398 1
+ 3397 1
s 8028
= 8027 8029
spec 11 1729 970
spec 8030 513 8031
refl 8006
law 8033
subst 8026 8006 8025 8032 8034
= 8022 193
* 8020 1
+ 571 288
= 8037 8038
+ 563 5
* 8040 1
+ 4003 59
= 8041 8042
all 8043
spec 80 283 970
spec 8044 168 8045
spec 8039 512 8046
refl 8019
law 8048
subst 8036 8018 8024 8047 8049
subst 8023 8025 8006 8035 8050
* 1 519
s 8052
= 2435 8053
+ 283 17
s 8055
= 1 8020
addS 283 17
law 8058
refl 8017
law 8060
subst 8057 8017 8056 8059 8061
= 563 193
+ 561 112
= 1 8064
refl 8055
law 8066
subst 8065 8055 127 970 8067
refl 561
law 8069
subst 8063 127 8055 8068 8070
subst 5427 8056 8017 8062 8071
refl 2406
law 8073
subst 8054 561 8017 8072 8074
subst 8016 8019 8006 8051 8075
subst 8015 2406 8006 8076 8074
refl 8008
law 8078
subst 8014 8006 2406 8077 8079
+ 7988 7999
s 8081
+ 7990 8002
s 8083
= 8084 193
= 1 8010
* 8009 1
* 3398 1
* 2319 1
+ 8088 8089
= 8087 8090
+ 7959 5
* 8092 1
* 7959 1
+ 8094 59
= 8093 8095
all 8096
spec 80 1730 970
spec 8097 513 8098
spec 8091 7979 8099
refl 8007
law 8101
subst 8086 8007 8081 8100 8102
refl 8082
law 8104
subst 8085 8081 8007 8103 8105
addS 7988 7999
law 8107
subst 8005 8082 8008 8106 8108
subst 8005 8008 7984 8080 8109
+ 7990 193
= 7997 8111
= 1 8002
= 8002 1
* 168 1744
* 512 7978
* 8115 8116
* 519 7970
* 1 8118
= 8119 7995
* 283 7969
= 1 8121
= 8121 1
* 283 775
* 561 1448
= 8125 571
refl 8124
law 8127
subst 8126 775 512 970 8128
+ 7625 5889
+ 5913 8130
+ 5 8131
= 1 8125
= 8125 1
+ 5 5913
* 6058 8135
* 5402 5896
= 8137 1
+ 8135 8130
+ 5896 1
+ 17 7319
= 8140 8141
spec 5159 5913 5160
spec 8142 8130 8143
* 51 8135
* 112 8135
+ 8145 8146
* 51 5896
* 127 5896
+ 8148 8149
= 8150 1
+ 8135 8146
+ 5896 8149
= 8153 8140
= 8149 1
+ 5889 7625
+ 1 5914
= 7287 8157
spec 15 5889 970
spec 8158 7625 8159
* 112 5913
+ 148 8161
* 127 5891
+ 146 8163
= 8164 1
+ 5889 8161
+ 5914 8163
= 8167 7287
= 8163 1
* 5 348
* 17 5884
= 8171 70
refl 8170
law 8173
subst 8172 348 5891 6312 8174
* 5889 17
* 5914 1
* 17 5760
= 8177 8178
spec 7355 112 7356
spec 8179 17 8180
* 148 17
* 146 112
= 8183 6407
refl 8182
law 8185
subst 8184 148 5889 6648 8186
= 1 8183
* 146 1
* 127 70
= 8189 8190
spec 6623 5 6624
spec 8191 17 8192
subst 8188 8182 8161 8193 8186
subst 8169 8182 8176 8187 8194
subst 8169 8176 8170 8181 8195
subst 8169 8170 7625 8175 8196
refl 8166
law 8198
subst 8168 8161 7625 8197 8199
+ 1 8163
= 8164 8201
refl 8162
law 8203
subst 8202 148 5889 6648 8204
subst 8165 8166 8156 8200 8205
* 127 25
+ 146 5760
= 8207 8208
* 364 8
+ 5762 5418
= 8210 8211
all 8212
spec 74 112 970
spec 8213 5 8214
spec 8209 5913 8215
subst 8155 8162 8156 8206 8216
subst 8155 8156 8130 8160 8217
refl 8152
law 8219
subst 8154 8146 8130 8218 8220
+ 1 8149
= 8150 8222
= 8148 1
* 51 5913
+ 760 8225
+ 1624 6694
= 8227 1
+ 5 8225
+ 17 6694
= 8230 25
spec 56 5913 970
refl 8229
law 8233
subst 8231 8225 5913 8232 8234
+ 1 6694
= 8227 8236
refl 8226
law 8238
subst 8237 760 5 6708 8239
subst 8228 8229 8135 8235 8240
spec 6715 5913 6721
subst 8224 8226 8135 8241 8242
refl 8147
law 8244
subst 8223 8145 8135 8243 8245
subst 8151 8152 8139 8221 8246
spec 6816 8135 6817
subst 8138 8147 8139 8247 8248
subst 8138 8139 8132 8144 8249
* 6058 775
* 5402 1448
= 8252 6814
= 1448 1
* 7849 5
* 6058 17
= 8256 1
+ 760 69
+ 1624 348
= 8259 1
+ 5 69
+ 17 348
= 8262 25
refl 8261
law 8264
subst 8263 69 5913 7526 8265
= 8259 7650
refl 8258
law 8268
subst 8267 760 5 6708 8269
subst 8260 8261 8135 8266 8270
= 6795 6798
spec 988 17 989
spec 8272 5 8273
subst 8257 8258 8135 8271 8274
= 1448 7255
= 283 1
spec 2921 51 2922
= 1 6266
= 6266 1
= 6271 193
add0 17
law 8282
refl 7873
law 8284
subst 8281 7872 17 8283 8285
addS 17 0
law 8287
subst 8280 7873 168 8286 8288
refl 7867
law 8290
subst 8279 7867 168 8289 8291
subst 8277 7867 7849 8278 8292
refl 775
law 8294
subst 8276 168 7849 8293 8295
subst 8254 8255 8135 8275 8296
refl 8251
law 8298
subst 8253 775 8135 8297 8299
* 1 1448
= 8125 8301
subst 8302 283 6058 6284 8128
subst 8134 8251 8136 8300 8303
subst 8134 8136 8132 8250 8304
subst 8133 8124 8132 8305 8128
+ 5 5889
* 7849 8307
+ 17 5914
* 6058 8309
= 8310 1
+ 5913 7625
+ 8307 8312
+ 5891 7724
+ 8309 8314
= 8315 1
+ 5889 8312
+ 5 8317
+ 5914 8314
+ 17 8319
= 8320 25
= 8319 1
+ 5913 8156
+ 5914 7724
+ 5891 8324
= 8325 7319
refl 8323
law 8327
subst 8326 8156 8130 8160 8328
+ 5914 7319
+ 5891 7287
= 8330 8331
+ 6029 8
+ 6029 1
+ 5 8334
= 8333 8335
all 8336
spec 34 5889 970
spec 8337 5913 8338
spec 8332 7625 8339
subst 8322 8323 8131 8329 8340
refl 8318
law 8342
subst 8321 8317 8131 8341 8343
+ 8309 1
+ 17 7287
= 8345 8346
spec 5159 5889 5160
spec 8347 8312 8348
subst 8316 8318 8132 8344 8349
* 51 8307
* 17 8307
+ 8351 8352
* 51 8309
* 112 8309
+ 8354 8355
= 8356 1
+ 8307 8352
+ 8309 8355
= 8359 8345
= 8355 1
+ 69 7760
* 112 5914
+ 348 8363
= 8364 1
+ 5913 7760
+ 5891 8363
= 8367 7319
= 8363 1
* 5913 112
spec 7393 112 7394
* 348 127
= 8372 5752
refl 7770
law 8374
subst 8373 69 5913 7526 8375
= 1 8372
spec 7668 112 7669
subst 8377 7770 7760 8378 8375
subst 8369 7770 8370 8376 8379
subst 8369 8370 7625 8371 8380
refl 8366
law 8382
subst 8368 7760 7625 8381 8383
+ 1 8363
= 8364 8385
refl 8362
law 8387
subst 8386 69 5913 7526 8388
subst 8365 8366 8312 8384 8389
* 112 25
+ 348 238
= 8391 8392
spec 6117 5 6118
spec 8393 5889 8394
subst 8361 8362 8312 8390 8395
refl 8358
law 8397
subst 8360 8352 8312 8396 8398
+ 1 8355
= 8356 8400
= 8354 1
+ 760 7429
* 51 5914
+ 1624 8404
= 8405 1
+ 5 7429
+ 17 8404
= 8408 25
spec 56 5889 970
refl 8407
law 8411
subst 8409 7429 5889 8410 8412
+ 1 8404
= 8405 8414
refl 8403
law 8416
subst 8415 760 5 6708 8417
subst 8406 8407 8307 8413 8418
spec 6715 5889 6721
subst 8402 8403 8307 8419 8420
refl 8353
law 8422
subst 8401 8351 8307 8421 8423
subst 8357 8358 8313 8399 8424
spec 8272 8307 8273
subst 8311 8353 8313 8425 8426
subst 8311 8313 8132 8350 8427
* 7849 1744
* 6058 7969
= 8430 6795
= 7969 1
* 6058 5
* 5402 17
= 8434 1
+ 760 148
+ 1624 146
= 8437 1
+ 5 148
+ 17 146
= 8440 25
refl 8439
law 8442
subst 8441 148 5889 6648 8443
+ 1 146
= 8437 8445
refl 8436
law 8447
subst 8446 760 5 6708 8448
subst 8438 8439 8307 8444 8449
spec 6816 5 6817
subst 8435 8436 8307 8450 8451
= 7969 7255
refl 1744
law 8454
subst 8453 283 6058 6284 8455
subst 8432 8433 8307 8452 8456
refl 8429
law 8458
subst 8431 1744 8307 8457 8459
* 1 7969
= 8121 8461
refl 8115
law 8463
subst 8462 168 7849 8293 8464
subst 8123 8429 8308 8460 8465
subst 8123 8308 8132 8428 8466
subst 8123 8132 8124 8306 8467
subst 8123 8124 1729 8129 8468
subst 8122 8115 1729 8469 8464
* 3397 1
= 8471 7995
= 1 8118
= 8118 1
* 512 283
* 8475 1729
* 519 561
* 8477 3397
* 1 3397
= 8478 8479
* 519 1
= 8481 8052
spec 66 512 970
spec 8482 283 8483
refl 8476
law 8485
subst 8480 8475 1729 8484 8486
= 1 8478
* 8477 1
* 519 571
= 8489 8490
* 690 5
* 8492 1
* 690 59
= 8493 8494
all 8495
spec 86 512 970
spec 8496 283 8497
spec 8491 1729 8498
subst 8488 8476 8116 8499 8486
subst 8474 8476 7936 8487 8500
refl 8116
law 8502
subst 8473 8116 7936 8501 8503
refl 7937
law 8505
subst 8472 7936 8116 8504 8506
subst 8120 1729 8115 8470 8507
* 7969 1
* 2319 8509
* 8121 8481
= 8510 8511
* 2365 59
* 690 1
* 568 8514
= 8513 8515
all 8516
* 3999 59
* 2590 70
= 8518 8519
all 8520
all 8521
spec 354 168 970
spec 8522 512 8523
spec 8517 1744 8524
spec 8512 7978 8525
subst 8114 8117 7937 8508 8526
refl 7999
law 8528
subst 8113 7999 7937 8527 8529
refl 7993
law 8531
subst 8112 7937 7999 8530 8532
subst 7998 8001 7984 8110 8533
+ 7990 1
= 7991 8535
refl 7989
law 8537
subst 8536 7935 7938 970 8538
subst 7992 7993 7984 8534 8539
+ 7971 1
* 3398 8541
+ 7990 8088
= 8542 8543
* 7959 8
+ 7960 8094
= 8545 8546
all 8547
spec 74 1730 970
spec 8548 7979 8549
spec 8544 1 8550
subst 7987 7989 7984 8540 8551
mp 7985 7986 8552
intro 8553
mp 7977 7981 8554
intro 8555
mp 7968 970 8556
intro 8557
gen 8558
mp 7941 7957 8559
intro 8560
dne 8561
mp 7934 970 8562
intro 8563
gen 8564
mp 7828 7925 8565
intro 8566
dne 8567
mp 7825 970 8568
intro 8569
gen 8570
mp 378 970 8571
intro 8572
dne 8573
intro 8574
intro 8575
intro 8576
intro 8577
gen 8578
gen 8579
gen 8580
gen 8581
mp 401 7815 8582
intro 8583
* 5884 69
= 8585 1
* 112 83
* 112 69
* 127 8588
= 8589 1
* 112 6219
* 146 148
= 1 8592
spec 8191 70 8192
refl 350
law 8595
subst 8593 350 8591 8594 8596
= 8589 5760
= 8588 1
* 17 148
= 1 8600
= 8600 1
= 8600 70
refl 6219
law 8604
subst 8603 70 7255 7379 8605
subst 8602 7758 7621 7779 8606
subst 8601 6219 7621 8607 8605
* 17 64
= 8161 1
* 1 69
= 8170 59
refl 8611
law 8613
subst 8612 69 5913 7526 8614
* 7255 5
spec 7371 5 7372
* 70 5
= 8182 7255
refl 8618
law 8620
subst 8619 70 7255 7379 8621
= 1 8182
spec 7354 5 7384
subst 8623 8618 8609 8624 8621
subst 8610 8618 8616 8622 8625
subst 8610 8616 8611 8617 8626
subst 8610 8611 7621 8615 8627
= 8588 238
refl 83
law 8630
subst 8629 59 64 7347 8631
subst 8599 8609 7621 8628 8632
subst 8599 7621 6219 8608 8633
refl 8587
law 8635
subst 8598 83 6219 8634 8636
subst 8590 8591 350 8597 8637
spec 6622 59 6625
subst 8586 8587 350 8638 8639
gen 8640
gen 8641
gen 8642
gen 8643
mp 355 8584 8644
intro 8645
spec 337 1 970
mp 229 8647 970
* 168 1
* 17 7252
s 8650
= 8649 8651
imp 8652 89
all 8653
imp 8654 89
s 59
* 6 8656
= 8657 341
spec 8653 8656 970
s 64
* 193 8660
* 1 1
* 1 8662
s 8663
= 8661 8664
subst 2004 5 193 970 2006
* 6 5
s 8667
* 1988 8668
= 8669 1
+ 8662 8663
+ 8662 8671
+ 8662 8672
+ 1 8673
+ 1 8674
+ 1 8675
+ 51 8676
+ 51 8677
* 193 193
* 193 8679
s 8680
* 6 6
* 6 8682
s 8683
= 1 8684
= 8684 1
+ 8677 51
+ 339 340
+ 339 8688
+ 339 8689
+ 5 8690
+ 5 8691
+ 5 8692
+ 51 8693
+ 8694 51
= 8695 1
+ 8676 51
+ 51 8697
+ 8693 51
+ 51 8699
= 8700 216
= 8699 1
+ 51 8675
+ 1 8703
spec 6751 8675 6753
+ 8675 51
+ 1 8706
+ 8692 51
+ 5 8708
= 8709 8
= 8708 1
+ 51 8674
+ 1 8712
spec 6751 8674 6753
+ 8674 51
+ 1 8715
+ 8691 51
+ 5 8717
= 8718 8
= 8717 1
+ 51 8673
+ 1 8721
spec 6751 8673 6753
+ 8673 51
+ 1 8724
+ 8690 51
+ 5 8726
= 8727 8
= 8726 1
+ 51 8672
+ 8662 8730
+ 339 216
+ 339 1
+ 51 8733
= 8732 8734
+ 7252 8
+ 7252 1
+ 5 8737
= 8736 8738
all 8739
spec 34 8662 970
spec 8740 51 8741
spec 8735 8672 8742
+ 8672 51
+ 8662 8744
+ 8689 51
+ 339 8746
= 8747 8733
= 8746 1
+ 51 8671
+ 8662 8750
spec 8735 8671 8742
+ 8671 51
+ 8662 8753
+ 8688 51
+ 339 8755
= 8756 8733
= 8755 1
+ 51 8663
+ 8662 8759
spec 8735 8663 8742
+ 8663 51
+ 8662 8762
+ 340 51
+ 339 8764
= 8765 8733
+ 340 1
+ 1 340
= 8767 8768
spec 15 8663 970
spec 8769 51 8770
refl 8763
law 8772
subst 8766 8762 8759 8771 8773
+ 8688 1
+ 339 8767
= 8775 8776
+ 7252 5
+ 8778 1
= 8779 8736
all 8780
spec 23 8662 970
spec 8781 8663 8782
spec 8777 51 8783
subst 8758 8763 8760 8774 8784
subst 8758 8760 8750 8761 8785
refl 8754
law 8787
subst 8757 8753 8750 8786 8788
+ 8689 1
+ 339 8775
= 8790 8791
spec 8781 8671 8782
spec 8792 51 8793
subst 8749 8754 8751 8789 8794
subst 8749 8751 8730 8752 8795
refl 8745
law 8797
subst 8748 8744 8730 8796 8798
+ 8690 1
+ 339 8790
= 8800 8801
spec 8781 8672 8782
spec 8802 51 8803
subst 8729 8745 8731 8799 8804
subst 8729 8731 8721 8743 8805
refl 8725
law 8807
subst 8728 8724 8721 8806 8808
+ 8691 1
+ 5 8800
= 8810 8811
spec 22 8673 5202
spec 8812 51 8813
subst 8720 8725 8722 8809 8814
subst 8720 8722 8712 8723 8815
refl 8716
law 8817
subst 8719 8715 8712 8816 8818
+ 8692 1
+ 5 8810
= 8820 8821
spec 22 8674 5202
spec 8822 51 8823
subst 8711 8716 8713 8819 8824
subst 8711 8713 8703 8714 8825
refl 8707
law 8827
subst 8710 8706 8703 8826 8828
+ 8693 1
+ 5 8820
= 8830 8831
spec 22 8675 5202
spec 8832 51 8833
subst 8702 8707 8704 8829 8834
subst 8702 8704 8677 8705 8835
refl 8698
law 8837
subst 8701 8697 8677 8836 8838
+ 8694 1
+ 51 8830
= 8840 8841
spec 7302 8676 7303
spec 8842 51 8843
subst 8696 8698 8678 8839 8844
s 8677
= 1 8695
+ 8677 0
s 8848
+ 8694 0
s 8850
= 8851 193
add0 8677
law 8853
refl 8849
law 8855
subst 8852 8848 8677 8854 8856
addS 8677 0
law 8858
subst 8696 8849 8846 8857 8859
refl 8687
law 8861
subst 8847 8687 8846 8860 8862
= 8684 193
= 8683 1
+ 1 8662
+ 1 8866
+ 51 8867
* 216 8868
+ 5 339
+ 5 8870
+ 51 8871
* 984 8872
= 8873 1
+ 1 8672
+ 8868 8875
+ 5 8689
+ 8872 8877
= 8878 1
+ 8867 8875
+ 51 8880
+ 8871 8877
+ 51 8882
= 8883 216
= 8882 1
+ 8866 8875
+ 1 8886
+ 8870 8877
+ 5 8888
= 8889 8
= 8888 1
+ 8662 8875
+ 1 8892
+ 339 8877
+ 5 8894
= 8895 8
+ 339 8
+ 5 8733
= 8897 8898
spec 8740 1 8741
spec 8899 8672 8900
refl 8893
law 8902
subst 8896 8892 8674 8901 8903
+ 8870 1
= 8905 8898
spec 22 8662 5202
spec 8906 8875 8907
subst 8891 8893 8675 8904 8908
refl 8887
law 8910
subst 8890 8886 8675 8909 8911
+ 8871 1
+ 5 8905
= 8913 8914
spec 22 8866 5202
spec 8915 8875 8916
subst 8885 8887 8676 8912 8917
refl 8881
law 8919
subst 8884 8880 8676 8918 8920
+ 8872 1
+ 51 8913
= 8922 8923
spec 7302 8867 7303
spec 8924 8875 8925
subst 8879 8881 8677 8921 8926
* 51 8868
* 1 8868
+ 8928 8929
* 51 8872
* 5 8872
+ 8931 8932
= 8933 1
+ 8868 8929
+ 8872 8932
= 8936 8922
= 8932 1
* 1 8867
+ 52 8939
* 5 8871
+ 5253 8941
= 8942 1
+ 1 8939
+ 5 8941
= 8945 8
= 8941 1
* 1 8866
+ 8662 8948
* 5 8870
+ 339 8950
= 8951 8733
* 5 8
+ 339 59
= 8953 8954
spec 73 1 5307
spec 8955 8662 8956
refl 8949
law 8958
subst 8952 8948 8671 8957 8959
spec 8955 8866 8956
subst 8947 8949 8672 8960 8961
refl 8944
law 8963
subst 8946 8939 8672 8962 8964
+ 1 8941
= 8942 8966
refl 8940
law 8968
subst 8967 52 1 5315 8969
subst 8943 8944 8875 8965 8970
spec 5322 8867 5323
subst 8938 8940 8875 8971 8972
refl 8935
law 8974
subst 8937 8929 8875 8973 8975
+ 1 8932
= 8933 8977
= 8931 1
* 51 8867
+ 965 8980
* 51 8871
+ 965 8982
= 8983 1
+ 51 8980
+ 51 8982
= 8986 216
= 8982 1
* 51 8866
+ 55 8989
* 51 8870
+ 760 8991
= 8992 1
+ 1 8989
+ 5 8991
= 8995 8
= 8991 1
* 51 8662
+ 55 8998
* 51 339
+ 760 9000
= 9001 1
+ 1 8998
+ 5 9000
= 9004 8
spec 56 8662 970
refl 9003
law 9007
subst 9005 8998 8662 9006 9008
+ 1 9000
= 9001 9010
refl 8999
law 9012
subst 9011 55 1 5819 9013
subst 9002 9003 8866 9009 9014
spec 6719 1 6720
spec 6718 8662 9016
subst 8997 8999 8866 9015 9017
refl 8994
law 9019
subst 8996 8989 8866 9018 9020
+ 1 8991
= 8992 9022
refl 8990
law 9024
subst 9023 55 1 5819 9025
subst 8993 8994 8867 9021 9026
spec 6718 8866 9016
subst 8988 8990 8867 9027 9028
refl 8985
law 9030
subst 8987 8980 8867 9029 9031
+ 1 8982
= 8983 9033
refl 8981
law 9035
subst 9034 965 51 971 9036
subst 8984 8985 8868 9032 9037
spec 7447 8867 7448
subst 8979 8981 8868 9038 9039
refl 8930
law 9041
subst 8978 8928 8868 9040 9042
subst 8934 8935 8876 8976 9043
spec 988 1 989
spec 987 8868 9045
subst 8874 8930 8876 9044 9046
subst 8874 8876 8677 8927 9047
* 216 8679
* 984 8682
= 9050 985
= 8682 1
* 216 216
* 984 984
= 9054 1
+ 216 8866
spec 7301 8866 7893
* 1 216
+ 7445 9058
* 51 984
* 5 984
+ 9060 9061
= 9062 1
+ 216 9058
+ 984 9061
= 9065 7300
= 9061 1
+ 52 8662
+ 5253 339
+ 1 339
= 9069 9070
refl 9068
law 9072
subst 9071 52 1 5315 9073
spec 5322 1 5323
subst 9067 9068 8866 9074 9075
refl 9064
law 9077
subst 9066 9058 8866 9076 9078
+ 1 9061
= 9062 9080
= 9060 1
+ 965 760
= 9083 1
+ 51 55
+ 51 760
= 9086 216
refl 9085
law 9088
subst 9087 55 1 5819 9089
+ 1 760
= 9083 9091
refl 7446
law 9093
subst 9092 965 51 971 9094
subst 9084 9085 216 9090 9095
spec 7447 1 7448
subst 9082 7446 216 9096 9097
refl 9059
law 9099
subst 9081 7445 216 9098 9100
subst 9063 9064 9056 9079 9101
spec 987 216 9045
subst 9055 9059 9056 9102 9103
subst 9055 9056 8868 9057 9104
* 216 193
* 984 6
= 9107 985
refl 9106
law 9109
subst 9108 193 216 7914 9110
* 1 6
= 8682 9112
refl 8679
law 9114
subst 9113 193 216 7914 9115
subst 9052 9106 9053 9111 9116
subst 9052 9053 8868 9105 9117
refl 9049
law 9119
subst 9051 8679 8868 9118 9120
* 1 8682
= 8683 9122
refl 8680
law 9124
subst 9123 193 216 7914 9125
subst 8865 9049 8869 9121 9126
subst 8865 8869 8677 9048 9127
refl 8681
law 9129
subst 8864 8680 8677 9128 9130
subst 8686 8846 8687 8863 9131
subst 8686 8687 8678 8845 9132
subst 8685 8681 8678 9133 9130
+ 51 216
+ 51 8866
* 9135 9136
+ 51 984
+ 51 8870
* 9138 9139
= 9140 1
+ 1 8875
+ 51 9142
+ 9136 9143
+ 5 8877
+ 51 9145
+ 9139 9146
= 9147 1
+ 8866 9143
+ 51 9149
+ 8870 9146
+ 51 9151
= 9152 216
= 9151 1
+ 8662 9143
+ 1 9155
+ 339 9146
+ 5 9157
= 9158 8
= 9157 1
+ 8662 9142
+ 51 9161
+ 339 9145
+ 51 9163
= 9164 216
= 9163 1
spec 8899 8875 8900
subst 9166 8893 8675 8904 9167
refl 9162
law 9169
subst 9165 9161 8675 9168 9170
spec 8735 9142 8742
subst 9160 9162 8703 9171 9172
refl 9156
law 9174
subst 9159 9155 8703 9173 9175
spec 8906 9143 8907
subst 9154 9156 8704 9176 9177
subst 9154 8704 8677 8705 9178
refl 9150
law 9180
subst 9153 9149 8677 9179 9181
+ 9139 1
+ 51 8905
= 9183 9184
spec 7302 8866 7303
spec 9185 9143 9186
subst 9148 9150 8678 9182 9187
* 51 9136
* 216 9136
+ 9189 9190
* 51 9139
* 984 9139
+ 9192 9193
= 9194 1
+ 9136 9190
+ 9139 9193
= 9197 9183
= 9193 1
+ 1 8671
+ 9136 9200
+ 5 8688
+ 9139 9202
= 9203 1
+ 8866 9200
+ 51 9205
+ 8870 9202
+ 51 9207
= 9208 216
= 9207 1
+ 8662 9200
+ 1 9211
+ 339 9202
+ 5 9213
= 9214 8
spec 8899 8671 8900
refl 9212
law 9217
subst 9215 9211 8875 9216 9218
spec 8906 9200 8907
subst 9210 9212 9142 9219 9220
refl 9206
law 9222
subst 9209 9205 9142 9221 9223
spec 9185 9200 9186
subst 9204 9206 9143 9224 9225
* 1 9136
+ 9189 9227
* 5 9139
+ 9192 9229
= 9230 1
+ 9136 9227
+ 9139 9229
= 9233 9183
= 9229 1
+ 52 8948
+ 5253 8950
= 9237 1
+ 1 8948
+ 5 8950
= 9240 8
refl 9239
law 9242
subst 9241 8948 8671 8957 9243
+ 1 8950
= 9237 9245
refl 9236
law 9247
subst 9246 52 1 5315 9248
subst 9238 9239 9200 9244 9249
spec 5322 8866 5323
subst 9235 9236 9200 9250 9251
refl 9232
law 9253
subst 9234 9227 9200 9252 9254
+ 1 9229
= 9230 9256
= 9192 1
+ 965 8989
+ 965 8991
= 9260 1
+ 51 8989
+ 51 8991
= 9263 216
refl 9262
law 9265
subst 9264 8989 8866 9018 9266
= 9260 9022
refl 9259
law 9269
subst 9268 965 51 971 9270
subst 9261 9262 9136 9267 9271
spec 7447 8866 7448
subst 9258 9259 9136 9272 9273
refl 9228
law 9275
subst 9257 9189 9136 9274 9276
subst 9231 9232 9201 9255 9277
spec 987 9136 9045
subst 9199 9228 9201 9278 9279
subst 9199 9201 9143 9226 9280
refl 9196
law 9282
subst 9198 9190 9143 9281 9283
+ 1 9193
= 9194 9285
refl 9191
law 9287
subst 9286 9189 9136 9274 9288
subst 9195 9196 9144 9284 9289
* 9138 1
+ 55 985
= 9291 9292
spec 988 216 989
spec 9293 9136 9294
subst 9141 9191 9144 9290 9295
subst 9141 9144 8678 9188 9296
* 193 1
s 9298
* 9135 9299
* 9138 8668
= 9301 9291
= 8668 1
+ 8866 51
+ 8870 51
= 9305 1
+ 51 8662
+ 1 9307
spec 6751 8662 6753
+ 8662 51
+ 1 9310
+ 339 51
+ 5 9312
= 9313 8
= 8733 9070
spec 15 8662 970
spec 9315 51 9316
refl 9311
law 9318
subst 9314 9310 9307 9317 9319
spec 8906 51 8907
subst 9306 9311 9308 9320 9321
subst 9306 9308 9136 9309 9322
s 8866
= 1 9305
+ 8866 0
s 9326
+ 8870 0
s 9328
= 9329 193
add0 8866
law 9331
refl 9327
law 9333
subst 9330 9326 8866 9332 9334
addS 8866 0
law 9336
subst 9306 9327 9324 9335 9337
refl 9304
law 9339
subst 9325 9304 9324 9338 9340
= 8668 193
= 8667 1
* 216 1
* 984 5
= 9345 1
+ 55 8662
+ 760 339
= 9348 9070
refl 9347
law 9350
subst 9349 55 1 5819 9351
spec 987 1 9045
subst 9346 9347 8866 9352 9353
= 8667 64
refl 9298
law 9356
subst 9355 193 216 7914 9357
subst 9343 9344 8866 9354 9358
refl 9299
law 9360
subst 9342 9298 8866 9359 9361
subst 9303 9324 9304 9341 9362
subst 9303 9304 9136 9323 9363
refl 9300
law 9365
subst 9302 9299 9136 9364 9366
* 1 8668
= 8669 9368
s 193
= 1988 1
+ 216 51
+ 984 51
= 9373 1
+ 51 1237
+ 51 7865
= 9376 216
refl 9375
law 9378
subst 9377 1237 216 7898 9379
spec 7301 51 7893
subst 9374 9375 9135 9380 9381
s 216
= 1 9373
+ 216 0
s 9385
+ 984 0
s 9387
= 9388 193
add0 216
law 9390
refl 9386
law 9392
subst 9389 9385 216 9391 9393
addS 216 0
law 9395
subst 9374 9386 9383 9394 9396
refl 9372
law 9398
subst 9384 9372 9383 9397 9399
= 1988 193
refl 9370
law 9402
subst 9401 193 216 7914 9403
subst 9371 9383 9372 9400 9404
subst 9371 9372 9135 9382 9405
* 9370 9299
refl 9407
law 9408
subst 9369 9370 9135 9406 9409
subst 8670 9300 9137 9367 9410
subst 8670 9137 8678 9297 9411
subst 8670 8678 8681 9134 9412
subst 8665 193 5 8666 9413
mp 8658 8659 9414
intro 9415
mp 8655 970 9416
intro 9417
gen 9418
mp 196 8648 9419
intro 9420
dne 9421
intro 9422
gen 9423
mp 347 8646 9424
intro 9425
spec 198 1 970
= 0 1
imp 9428 89
imp 229 9429
spec 189 0 970
spec 9430 1 9431
mp 229 9432 970
subst 4007 1 0 970 4130
mp 9428 9433 9434
intro 9435
mp 192 9427 9436
intro 9437
gen 9438
mp 338 9426 9439
intro 9440
imp 316 89
all 9442
= 3792 17
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
imp 616 9448
imp 9449 89
imp 9450 89
all 9451
imp 9452 89
* 193 5
spec 300 9454 970
spec 9453 17 9455
imp 624 89
all 9457
imp 9458 89
spec 9457 1 970
imp 3799 624
* 381 1
+ 9462 5
= 9463 512
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
imp 1392 9468
imp 9469 89
imp 9470 1401
all 9471
= 309 519
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
imp 307 9477
imp 9478 89
= 519 318
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
imp 307 9484
imp 9485 89
imp 9479 9486
all 9487
all 9488
spec 329 112 970
spec 9489 17 9490
spec 9472 5 9491
spec 9461 1 9492
mp 316 9493 970
mp 325 9460 9494
intro 9495
mp 9459 970 9496
intro 9497
gen 9498
mp 9443 9456 9499
intro 9500
dne 9501
gen 9502
gen 9503
gen 9504
mp 336 9441 9505
intro 9506
mp 315 970 3938
intro 9508
dne 9509
mp 307 970 9510
mp 313 970 970
intro 9512
intro 9513
mp 315 970 9514
intro 9515
dne 9516
spec 464 1 970
= 364 1
= 1 3951
subst 9520 309 127 970 3962
subst 9519 309 318 3963 9521
mp 319 9518 9522
intro 9523
mp 466 970 9524
intro 9525
gen 9526
mp 312 9517 9527
intro 9528
dne 9529
mp 322 9511 9530
intro 9531
intro 9532
gen 9533
gen 9534
gen 9535
gen 9536
mp 330 9507 9537
intro 9538
= 289 168
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 287 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
imp 299 9549
all 9550
= 7 168
imp 9552 89
all 9553
imp 9554 89
+ 8649 5
= 9556 0
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
imp 9555 9561
imp 9562 89
imp 9563 89
all 9564
imp 9565 89
ind 299
+ 58 0
= 9568 0
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
imp 220 9573
imp 9574 89
spec 9564 0 970
mp 220 970 7830
* 193 0
+ 9578 0
= 9579 0
spec 9570 0 970
* 6 0
+ 9582 0
= 9583 1
mul0 193
law 9585
add0 9578
law 9587
subst 9584 9578 0 9586 9588
mp 9580 9581 9589
intro 9590
mp 9572 9577 9591
intro 9592
mp 9575 9576 9593
intro 9594
mp 9566 9567 9595
+ 571 5
= 9597 283
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
imp 6920 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
mp 293 970 970
intro 9608
intro 9609
mp 295 970 9610
intro 9611
dne 9612
+ 4003 5
= 9614 561
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
imp 7011 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
= 6 283
imp 9625 89
= 1668 561
imp 9627 89
all 9628
imp 9629 89
+ 571 168
= 9631 283
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
imp 9630 9636
imp 9637 89
spec 9622 6 970
imp 7864 89
= 1674 5
imp 9641 89
all 9642
imp 9643 89
imp 9640 9644
imp 1273 9645
spec 210 6 970
spec 9646 283 9647
mp 3139 9648 970
mp 9626 9649 970
mp 9630 970 9650
+ 288 6
= 9652 168
spec 9633 1 970
+ 568 168
= 9655 1
s 289
s 3985
= 9658 193
refl 9657
law 9660
subst 9659 289 17 970 9661
addS 288 5
law 9663
subst 9656 9657 168 9662 9664
mp 9653 9654 9665
intro 9666
mp 9635 9651 9667
intro 9668
mp 9638 9639 9669
intro 9670
mp 9624 970 9671
intro 9672
+ 571 0
= 9674 283
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
imp 4767 9679
imp 9680 89
spec 9622 0 970
spec 220 112 970
mp 4767 970 9683
* 283 193
+ 9685 0
= 9686 168
spec 9676 193 970
+ 4435 0
= 9689 1
+ 288 283
= 4276 1
+ 64 1
+ 64 168
= 9693 9694
= 1 561
= 1 168
refl 6
law 9698
subst 9697 6 283 970 9699
refl 283
law 9701
subst 9696 283 6 9700 9702
+ 58 6
refl 9704
law 9705
subst 9695 6 283 9703 9706
subst 9692 9652 168 9665 9707
mulS 283 1
law 9709
add0 9685
law 9711
subst 9690 9685 9691 9710 9712
subst 9690 9691 168 9708 9713
mp 9687 9688 9714
intro 9715
mp 9678 9684 9716
intro 9717
mp 9681 9682 9718
intro 9719
mp 9624 970 9720
intro 9721
mp 9626 9673 9722
intro 9723
dne 9724
mp 9624 970 9725
intro 9726
gen 9727
mp 292 9613 9728
intro 9729
dne 9730
intro 9731
mp 295 970 4165
intro 9733
dne 9734
mp 287 9732 9735
mp 9607 970 9736
intro 9737
gen 9738
mp 298 970 9739
intro 9740
dne 9741
intro 9742
gen 9743
mp 9551 9596 9744
gen 9745
mp 301 9539 9746
intro 9747
= 8 283
imp 9749 89
all 9750
imp 9751 89
imp 9752 268
imp 229 9753
all 9754
imp 9755 272
imp 9756 89
imp 9757 89
imp 229 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 280 9763
all 9764
= 8 0
imp 9766 89
all 9767
imp 9768 89
imp 9769 268
imp 229 9770
all 9771
imp 9772 200
imp 9773 89
imp 9774 89
imp 229 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
ind 280
= 59 168
imp 9782 89
all 9783
imp 9784 89
imp 9769 9785
imp 229 9786
all 9787
imp 102 89
imp 9788 9789
imp 9790 89
imp 9791 89
imp 220 9792
imp 9793 89
spec 9778 193 970
= 216 0
imp 9796 89
all 9797
imp 9798 89
spec 181 0 970
imp 108 229
imp 225 9801
all 9802
spec 125 51 970
spec 9803 1 9804
spec 9802 0 9805
mp 229 9806 970
mp 9769 9807 970
mp 9799 9800 9808
intro 9809
dne 9810
intro 9811
intro 9812
gen 9813
mp 9788 970 9814
mp 102 9815 3774
intro 9816
mp 9791 9577 9817
intro 9818
mp 9794 9795 9819
intro 9820
mp 9780 9781 9821
= 8 561
imp 9823 89
all 9824
imp 9825 89
imp 9826 268
imp 229 9827
all 9828
imp 635 89
imp 9829 9830
imp 9831 89
imp 9832 89
imp 229 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
* 5 168
= 216 9839
imp 9840 89
all 9841
imp 9842 89
* 17 283
= 59 9844
imp 9845 89
all 9846
imp 9847 89
imp 9752 9848
imp 229 9849
all 9850
= 113 9839
imp 9852 89
all 9853
imp 9854 89
imp 9855 89
imp 9851 9856
imp 9857 89
imp 9858 89
imp 9843 9859
imp 9860 89
spec 9836 9112 970
= 216 168
imp 9863 89
all 9864
imp 9865 89
spec 236 1 970
spec 235 6 9867
mp 229 9868 970
spec 220 5 970
mp 9866 9869 9870
mp 9843 970 9871
imp 9697 89
= 70 112
imp 9874 89
all 9875
imp 9876 89
= 70 148
imp 9878 89
all 9879
imp 9880 89
imp 9877 9881
spec 249 1 970
spec 248 5 9883
spec 9882 168 9884
imp 363 416
imp 229 9886
spec 9887 1 970
mp 229 9888 970
spec 251 17 7134
spec 209 168 4541
mp 9752 9891 970
mp 9873 9892 970
mp 287 9890 9893
mp 264 9889 9894
mp 268 9885 9895
mp 9848 970 9896
intro 9897
= 64 9839
spec 9846 5 970
= 7255 9844
subst 4007 1 168 970 4130
* 1 283
= 288 9903
spec 66 168 970
spec 9904 5 9905
subst 9901 168 1 9902 9906
mp 9899 9900 9907
intro 9908
mp 9848 970 9909
intro 9910
mp 9873 9898 9911
intro 9912
dne 9913
intro 9914
intro 9915
gen 9916
mp 9851 970 9917
= 8 9839
imp 9919 89
all 9920
imp 9921 89
spec 2913 1 2914
spec 4708 9112 9923
mp 121 9924 970
spec 259 1 970
spec 258 6 9926
mp 9866 9927 9870
mp 9922 9925 9928
mp 9855 9918 9929
intro 9930
mp 9858 9872 9931
intro 9932
mp 9861 9862 9933
intro 9934
intro 9935
mp 121 970 970
intro 9937
intro 9938
mp 273 970 9939
intro 9940
dne 9941
mp 121 9936 9942
intro 9943
mp 271 970 970
intro 9945
intro 9946
mp 273 970 9947
intro 9948
dne 9949
mp 271 9944 9950
intro 9951
mp 274 970 970
intro 9953
intro 9954
mp 276 970 9955
intro 9956
dne 9957
mp 274 9952 9958
intro 9959
mp 276 970 3096
intro 9961
dne 9962
mp 229 9960 9963
intro 9964
mp 277 9965 970
mp 9838 970 9966
intro 9967
gen 9968
mp 279 970 9969
intro 9970
dne 9971
intro 9972
gen 9973
mp 9765 9822 9974
gen 9975
mp 282 9748 9976
intro 9977
+ 5256 1
= 9979 69
imp 9980 89
all 9981
imp 9982 89
= 25 5256
imp 9984 89
all 9985
imp 9986 89
= 113 6103
imp 9988 89
all 9989
imp 9990 89
+ 6103 1
= 9992 5
imp 9993 89
all 9994
imp 9995 89
imp 9996 121
imp 9991 9997
spec 4709 5253 4710
spec 9998 59 9999
= 5 5253
spec 4548 5253 4549
= 1 5256
refl 5253
law 10004
subst 10003 5253 5 5279 10005
mp 10001 10002 10006
mp 9987 10000 10007
= 9992 148
imp 10009 89
all 10010
imp 10011 89
imp 229 10012
imp 6942 10013
= 147 6114
imp 10015 89
all 10016
imp 10017 89
imp 108 10018
imp 4759 10019
all 10020
= 2628 112
imp 10022 89
all 10023
imp 10024 89
* 364 17
+ 10026 1
= 10027 148
imp 10028 89
all 10029
imp 10030 89
imp 108 10031
imp 10025 10032
all 10033
all 10034
spec 157 5 970
spec 10035 5 10036
spec 10021 51 10037
spec 10014 1 10038
mp 3131 10039 3133
mp 229 10040 970
mp 9983 10008 10041
intro 10042
gen 10043
gen 10044
mp 260 9978 10045
intro 10046
+ 7867 1
= 10048 7865
imp 10049 89
all 10050
imp 10051 89
= 5981 18
imp 10053 89
all 10054
imp 10055 89
imp 10056 4706
all 10057
spec 166 5 970
spec 10058 1 10059
spec 164 51 10060
= 169 7865
imp 10062 89
all 10063
imp 10064 89
= 10048 168
imp 10066 89
all 10067
imp 10068 89
+ 6266 1
= 10070 283
imp 10071 89
all 10072
imp 10073 89
= 10070 5
imp 10075 89
all 10076
imp 10077 89
imp 1273 10078
imp 10074 10079
+ 5428 1
= 10081 17
imp 10082 89
all 10083
imp 10084 89
= 10081 5
imp 10086 89
all 10087
imp 10088 89
imp 108 10089
imp 10085 10090
all 10091
spec 125 7865 970
spec 10092 6 10093
spec 10080 1237 10094
= 7865 6
imp 7869 10078
spec 110 7865 970
spec 10097 6 10098
subst 9697 6 984 7886 9699
subst 7869 984 6 10100 7866
mp 10096 10099 10101
mp 10069 10095 10102
= 7 7865
imp 10104 89
all 10105
imp 10106 89
= 665 168
imp 10108 89
all 10109
imp 10110 89
imp 186 1273
imp 10111 10112
spec 1286 193 1287
spec 10113 1237 10114
mp 173 10115 970
= 193 1237
imp 7896 186
spec 110 193 970
spec 10118 1237 10119
subst 7899 1237 216 7898 7912
subst 7896 216 1237 10121 7914
mp 10117 10120 10122
mp 10107 10116 10123
mp 10065 10103 10124
mp 10052 10061 10125
intro 10126
gen 10127
gen 10128
mp 253 10047 10129
intro 10130
= 5760 348
imp 10132 89
all 10133
imp 10134 89
* 112 64
= 10136 69
spec 10133 64 970
* 127 5913
= 10139 1
* 238 5
* 6114 17
= 10142 7255
refl 10141
law 10144
subst 10143 238 17 970 10145
= 1 10142
spec 6623 1 6624
spec 6149 5 10148
subst 10147 10141 10136 10149 10145
subst 10140 10141 69 10146 10150
mp 10137 10138 10151
intro 10152
mp 10135 970 10153
intro 10154
gen 10155
mp 241 970 10156
intro 10157
dne 10158
intro 10159
gen 10160
gen 10161
gen 10162
mp 250 10131 10163
intro 10164
+ 965 1
= 10166 69
imp 10167 89
all 10168
imp 10169 89
= 216 965
imp 10171 89
all 10172
imp 10173 89
= 10166 5
imp 10175 89
all 10176
imp 10177 89
imp 10178 229
imp 10174 10179
spec 9803 965 9804
spec 10180 59 10181
= 51 965
= 51 1
imp 10184 229
spec 110 51 970
spec 10185 965 10186
= 1 965
refl 965
law 10189
subst 10188 965 51 971 10190
mp 10183 10187 10191
mp 10174 10182 10192
= 10166 148
imp 10194 89
all 10195
imp 10196 89
imp 229 10197
imp 493 10198
= 4778 6114
imp 10200 89
all 10201
imp 10202 89
imp 108 10203
imp 359 10204
all 10205
spec 4793 5 4794
spec 10206 51 10207
spec 10199 1 10208
mp 225 10209 970
mp 229 10210 970
mp 10170 10193 10211
intro 10212
intro 10213
gen 10214
gen 10215
mp 237 10165 10216
intro 10217
imp 97 220
spec 175 0 970
spec 10219 1 10220
mp 97 10221 6902
gen 10222
mp 221 10218 10223
intro 10224
spec 1286 1 1287
spec 6896 5 10226
spec 1969 1 1970
mp 108 10228 970
mp 187 10229 970
mp 186 10227 10230
mp 204 10231 970
mp 1260 1261 10232
intro 10233
dne 10234
intro 10235
intro 10236
gen 10237
gen 10238
mp 215 10225 10239
intro 10240
mp 192 9427 970
= 562 112
imp 10243 89
all 10244
imp 10245 89
spec 10244 1 970
+ 561 5
= 10248 1
= 1 133
refl 135
law 10251
subst 10250 135 17 970 10252
subst 5070 17 135 10253 5077
= 10248 128
+ 51 2920
+ 112 193
+ 127 6
= 1 10258
= 10258 1
+ 112 216
+ 127 984
= 10262 1
+ 51 113
+ 51 2718
= 10265 216
spec 5653 1 5654
refl 10264
law 10268
subst 10266 113 2920 10267 10269
+ 127 216
+ 51 128
= 10271 10272
spec 5665 51 5666
spec 10273 1 10274
subst 10263 10264 10256 10270 10275
= 10258 128
refl 10257
law 10278
subst 10277 193 216 7914 10279
subst 10260 10261 10256 10276 10280
subst 10259 10257 10256 10281 10279
+ 6058 1
+ 5402 5
= 10284 1
+ 5402 1
= 10286 10272
spec 7302 112 7303
spec 10287 1 10288
subst 10285 10264 10256 10270 10289
= 10248 13
refl 665
law 10292
subst 10291 283 6058 6284 10293
subst 10249 10283 10256 10290 10294
subst 10249 10256 10257 10282 10295
subst 10255 193 5 8666 10296
subst 10249 135 17 10254 10297
mp 6891 10247 10298
intro 10299
mp 10246 970 10300
intro 10301
gen 10302
mp 196 10242 10303
intro 10304
dne 10305
mp 6894 970 10306
intro 10307
= 112 1
= 112 113
= 1 6270
refl 7872
law 10312
subst 10311 7872 17 8283 10313
subst 10310 0 1 9434 10314
subst 10309 25 5 970 10315
mp 37 970 10316
intro 10317
dne 10318
mp 6894 970 10319
intro 10320
mp 192 10308 10321
intro 10322
dne 10323
mp 6894 970 10324
intro 10325
gen 10326
mp 107 970 10327
intro 10328
dne 10329
intro 10330
intro 10331
gen 10332
gen 10333
mp 211 10241 10334
intro 10335
imp 186 89
= 8 168
imp 10338 89
all 10339
imp 10340 89
imp 10337 10341
all 10342
imp 206 10343
all 10344
imp 97 89
imp 10346 9769
all 10347
ind 206
mp 97 970 6902
intro 10350
dne 10351
intro 10352
gen 10353
mp 10348 10349 10354
= 25 283
imp 10356 89
all 10357
imp 10358 89
spec 175 1 970
spec 174 17 10360
imp 9830 363
spec 10362 1 970
= 562 6
imp 10364 89
all 10365
imp 10366 89
imp 635 10367
spec 175 17 970
spec 10368 1 10369
mp 121 10370 970
subst 1283 193 5 8666 10371
mp 6894 970 10372
intro 10373
mp 272 10363 10374
mp 264 10361 10375
subst 9826 193 5 8666 10376
mp 10359 970 10377
intro 10378
gen 10379
mp 196 10242 10380
intro 10381
dne 10382
mp 10341 970 10383
intro 10384
spec 97 6 970
subst 9752 0 1 9434 10386
mp 10341 970 10387
intro 10388
mp 192 10385 10389
intro 10390
dne 10391
intro 10392
gen 10393
intro 10394
gen 10395
mp 10345 10355 10396
mp 207 10336 10397
intro 10398
= 193 0
imp 10400 89
= 6 193
imp 10402 89
all 10403
imp 10404 89
imp 10401 10405
imp 198 10406
all 10407
= 0 0
imp 10409 89
= 0 193
imp 10411 89
all 10412
imp 10413 89
imp 10410 10414
ind 198
refl 0
law 10417
mp 10409 970 10418
intro 10419
dne 10420
intro 10421
mp 10415 10416 10422
= 193 193
spec 10403 1 970
refl 193
law 10426
mp 10424 10425 10427
intro 10428
intro 10429
intro 10430
gen 10431
mp 10408 10423 10432
mp 199 10399 10433
intro 10434
mp 186 10227 970
spec 110 1 970
spec 109 5 10437
subst 2004 5 1 970 2006
mp 4007 10438 10439
mp 204 10436 10440
mp 1260 1261 10441
intro 10442
intro 10443
gen 10444
gen 10445
mp 190 10435 10446
intro 10447
nz 1
law 10449
+ 5 193
= 10451 7870
+ 1 6
= 10453 1219
= 6 0
imp 10454 10455
+ 1 168
= 10457 13
= 168 5
imp 10458 10459
all 10460
spec 46 193 970
spec 10461 0 10462
spec 10456 5 10463
+ 17 6
= 10465 1
= 1 7872
refl 7870
law 10468
subst 10467 7870 5 7876 10469
subst 7848 5 7870 10470 970
+ 17 984
= 10472 1
+ 17 216
= 10474 7858
spec 5506 51 5507
spec 10475 1 10476
subst 10473 6750 7845 7856 10477
= 10465 25
refl 10451
law 10480
subst 10479 193 216 7914 10481
subst 10466 6749 7845 10478 10482
subst 10466 7845 7 7891 10483
subst 10466 7 7870 10471 10484
mp 10452 10464 10485
mp 10400 10450 10486
mp 89 970 10487
intro 10488
gen 10489
mp 179 970 10490
intro 10491
dne 10492
intro 10493
gen 10494
mp 182 10448 10495
intro 10496
spec 10109 1 970
+ 283 5
= 10499 193
= 1 135
refl 25
law 10502
subst 10501 25 5 970 10503
subst 2004 5 25 10504 2006
= 10499 1
+ 51 42
s 25
s 135
= 1 10509
= 10509 1
+ 42 51
+ 5 112
+ 10513 51
= 10514 1
+ 1 7849
spec 6751 17 6753
+ 1 7867
+ 5 6266
= 10519 8
refl 10518
law 10521
subst 10520 7867 7849 8278 10522
+ 10513 1
= 10524 5504
spec 22 17 5202
spec 10525 51 10526
subst 10515 10518 10516 10523 10527
subst 10515 10516 10507 10517 10528
s 42
= 1 10514
+ 42 0
s 10532
+ 10513 0
s 10534
= 10535 193
add0 42
law 10537
refl 10533
law 10539
subst 10536 10532 42 10538 10540
addS 42 0
law 10542
subst 10515 10533 10530 10541 10543
refl 10512
law 10545
subst 10531 10512 10530 10544 10546
= 10509 193
spec 2921 1 2922
refl 10508
law 10550
subst 10548 25 42 10549 10551
subst 10511 10530 10512 10547 10552
subst 10511 10512 10507 10529 10553
subst 10510 10508 10507 10554 10551
+ 6058 5
= 10556 1
+ 51 135
= 10558 216
refl 7858
law 10560
subst 10559 25 42 10549 10561
= 10283 10264
spec 7302 17 7303
spec 10563 1 10564
subst 10557 7858 10507 10562 10565
= 10499 13
refl 169
law 10568
subst 10567 168 7849 8293 10569
subst 10506 7857 10507 10566 10570
subst 10506 10507 10508 10555 10571
subst 10500 25 5 10505 10572
mp 170 10498 10573
intro 10574
mp 10111 970 10575
intro 10576
gen 10577
mp 107 970 10578
intro 10579
dne 10580
intro 10581
gen 10582
gen 10583
mp 176 10497 10584
intro 10585
spec 130 1 970
+ 113 5
= 10588 18
= 5981 113
= 2718 112
imp 10590 10591
= 2560 8
= 2559 5
imp 10593 10594
all 10595
spec 40 113 970
spec 10596 17 10597
spec 10592 5 10598
+ 2718 17
= 10600 1
+ 1 10513
+ 133 5
= 1 10603
= 10603 1
+ 17 127
+ 10606 5
= 10607 1
+ 5 2920
spec 32 112 5522
+ 17 2718
= 10611 25
refl 5504
law 10613
subst 10612 113 2920 10267 10614
+ 10606 1
+ 17 128
= 10616 10617
spec 5159 112 5160
spec 10618 1 10619
subst 10608 5504 10609 10615 10620
subst 10608 10609 10602 10610 10621
= 10603 13
spec 5653 5 5654
refl 159
law 10625
subst 10623 135 10513 10624 10626
subst 10605 10524 10602 10622 10627
subst 10604 159 10602 10628 10626
+ 2920 5
+ 5 127
+ 10631 17
= 10632 1
+ 1 135
+ 5 133
= 10635 8
refl 10634
law 10637
subst 10636 135 10513 10624 10638
+ 10631 1
= 10640 5674
spec 22 112 5202
spec 10641 5 10642
subst 10633 10634 10602 10639 10643
= 10600 42
refl 10588
law 10646
subst 10645 113 2920 10267 10647
subst 10601 10630 10602 10644 10648
subst 10601 10602 159 10629 10649
subst 10601 159 18 970 10650
mp 10589 10599 10651
mp 114 10587 10652
intro 10653
mp 132 970 10654
intro 10655
gen 10656
mp 162 970 10657
intro 10658
dne 10659
intro 10660
gen 10661
gen 10662
gen 10663
mp 167 10586 10664
intro 10665
* 364 112
+ 10667 1
= 10668 146
imp 10669 89
all 10670
imp 10671 89
* 512 127
+ 10673 1
= 10674 10667
imp 10675 89
all 10676
imp 10677 89
+ 5889 5760
+ 10667 10679
= 10680 146
spec 10676 10679 970
+ 5914 64
+ 10673 10683
= 10684 6407
= 1 5039
refl 475
law 10687
subst 10686 475 127 970 10688
subst 3953 127 475 10689 3955
* 5039 5
+ 5914 10691
+ 10673 10692
* 5039 1
= 10693 10694
= 1 2718
refl 113
law 10697
subst 10696 113 17 970 10698
subst 5070 17 113 10699 5077
= 10693 1
+ 5889 6029
+ 5083 10702
+ 64 10703
* 475 113
* 5039 2718
= 1 10706
= 10706 1
+ 5 364
* 10709 2920
+ 17 512
* 10711 10631
= 10712 1
+ 64 5889
+ 5083 6029
+ 10714 10715
+ 5913 5914
* 127 512
+ 5102 10718
+ 10717 10719
= 10720 1
+ 5889 10715
+ 64 10722
+ 5914 10719
+ 5913 10724
= 10725 5932
+ 5914 5129
+ 5102 7287
= 10727 10728
spec 8337 5083 8338
spec 10729 6029 10730
refl 10723
law 10732
subst 10726 10722 10703 10731 10733
+ 10717 1
+ 5913 7287
= 10735 10736
spec 6049 5889 6050
spec 10737 10715 10738
subst 10721 10723 10704 10734 10739
* 5 2920
* 364 2920
+ 10741 10742
* 17 10631
* 512 10631
+ 10744 10745
= 10746 1
+ 10714 10742
+ 10717 10745
= 10749 10735
= 10745 1
+ 5418 10667
+ 5733 10673
= 10753 1
+ 5083 10667
+ 5102 10673
= 10756 5129
spec 5740 112 5741
refl 10755
law 10759
subst 10757 10667 6029 10758 10760
+ 1 10673
= 10753 10762
refl 10752
law 10764
subst 10763 5418 5083 5742 10765
subst 10754 10755 10715 10761 10766
* 512 8
+ 5733 5739
= 10768 10769
* 519 8
* 519 5
+ 10772 8481
= 10771 10773
all 10774
spec 74 364 970
spec 10775 1 10776
spec 10770 112 10777
subst 10751 10752 10715 10767 10778
refl 10748
law 10780
subst 10750 10742 10715 10779 10781
+ 1 10745
= 10746 10783
= 10744 1
+ 59 5889
+ 69 5914
= 10787 8157
refl 10786
law 10789
subst 10788 59 64 7347 10790
spec 5270 1 5271
spec 72 112 10792
subst 10785 10786 10714 10791 10793
refl 10743
law 10795
subst 10784 10741 10714 10794 10796
subst 10747 10748 10716 10782 10797
* 10711 1
+ 70 5739
= 10799 10800
* 135 1
+ 238 59
= 10802 10803
all 10804
spec 80 5 970
spec 10805 364 10806
spec 10801 2920 10807
subst 10713 10743 10716 10798 10808
subst 10713 10716 10704 10740 10809
* 10709 113
* 10711 2718
= 10812 10799
refl 10811
law 10814
subst 10813 113 2920 10267 10815
* 1 2718
= 10706 10817
spec 5364 5 5365
refl 10705
law 10820
subst 10818 475 10709 10819 10821
subst 10708 10811 10710 10816 10822
subst 10708 10710 10704 10810 10823
subst 10707 10705 10704 10824 10821
+ 5083 5889
+ 64 10826
+ 6029 10827
+ 5102 5914
+ 5913 10829
+ 10718 10830
= 10831 1
+ 6029 10826
+ 64 10833
+ 10718 10829
+ 5913 10835
= 10836 5932
= 10835 1
+ 6029 5889
+ 5083 10839
+ 10718 5914
+ 5102 10841
= 10842 5129
+ 10718 1
+ 1 10718
= 10844 10845
spec 15 6029 970
spec 10846 5889 10847
refl 10840
law 10849
subst 10843 10839 10702 10848 10850
+ 10718 5129
+ 5102 10844
= 10852 10853
* 364 519
+ 10855 8
+ 10855 1
+ 5 10857
= 10856 10858
all 10859
spec 34 6029 970
spec 10860 5083 10861
spec 10854 5889 10862
subst 10838 10840 10703 10851 10863
refl 10834
law 10865
subst 10837 10833 10703 10864 10866
+ 10718 5932
+ 5913 10844
= 10868 10869
spec 10860 64 10861
spec 10870 10826 10871
subst 10832 10834 10704 10867 10872
* 475 1
+ 5889 10874
+ 6029 10875
+ 10718 10692
= 10877 10844
= 10692 1
+ 64 5083
+ 5889 10880
+ 5913 5102
+ 5914 10882
= 10883 1
+ 5889 5083
+ 64 10885
+ 5914 5102
+ 5913 10887
= 10888 5932
spec 8158 5083 8159
refl 10886
law 10891
subst 10889 10885 10826 10890 10892
+ 5914 5932
= 10894 10736
spec 8337 64 8338
spec 10895 5083 10896
subst 10884 10886 10827 10893 10897
= 10692 7287
= 10691 1
* 10709 1
* 10711 5
= 10902 1
+ 59 5418
+ 69 5733
= 10905 1
+ 64 5418
+ 5913 5733
= 10908 5932
refl 10907
law 10910
subst 10909 5418 5083 5742 10911
= 10905 5746
refl 10904
law 10914
subst 10913 59 64 7347 10915
subst 10906 10907 10880 10912 10916
spec 10801 1 10807
subst 10903 10904 10880 10917 10918
= 10691 64
refl 10874
law 10921
subst 10920 475 10709 10819 10922
subst 10900 10901 10880 10919 10923
refl 10875
law 10925
subst 10899 10874 10880 10924 10926
subst 10879 10881 10827 10898 10927
refl 10876
law 10929
subst 10878 10875 10827 10928 10930
+ 1 10692
= 10693 10932
+ 10667 10875
refl 10934
law 10935
subst 10933 10667 6029 10758 10936
subst 10701 10876 10828 10931 10937
subst 10701 10828 10704 10873 10938
subst 10701 10704 10705 10825 10939
subst 10695 113 17 10700 10940
subst 10685 475 127 10690 10941
mp 10681 10682 10942
intro 10943
mp 10678 970 10944
intro 10945
gen 10946
mp 116 970 10947
intro 10948
dne 10949
mp 10672 970 10950
intro 10951
gen 10952
mp 131 970 10953
intro 10954
dne 10955
intro 10956
intro 10957
gen 10958
gen 10959
gen 10960
gen 10961
mp 158 10666 10962
intro 10963
+ 364 112
+ 10965 1
= 10966 133
imp 10967 89
all 10968
imp 10969 89
+ 512 127
+ 10971 1
= 10972 10965
imp 10973 89
all 10974
imp 10975 89
+ 10965 8
= 10977 133
spec 10974 8 970
+ 10971 18
= 10980 2920
+ 5039 1
= 10980 10982
= 10980 1
+ 112 364
+ 5 10985
+ 1 10986
+ 475 113
+ 5039 2718
= 1 10989
= 10989 1
+ 10709 2920
+ 10711 10631
= 10993 1
+ 1 10985
+ 5 10995
spec 32 10985 5522
+ 364 2920
+ 5 10998
+ 512 10631
+ 17 11000
= 11001 25
= 11000 1
+ 1 10965
+ 5 10971
= 11005 8
spec 5364 112 5365
refl 11004
law 11008
subst 11006 10965 10985 11007 11009
+ 512 8
+ 5 2640
= 11011 11012
+ 519 8
+ 5 2655
= 11014 11015
all 11016
spec 34 364 970
spec 11017 1 11018
spec 11013 112 11019
subst 11003 11004 10995 11010 11020
refl 10999
law 11022
subst 11002 10998 10995 11021 11023
+ 10711 1
+ 17 2640
= 11025 11026
spec 5159 364 5160
spec 11027 2920 11028
subst 10994 10999 10996 11024 11029
subst 10994 10996 10987 10997 11030
+ 10709 113
+ 10711 2718
= 11033 11025
refl 11032
law 11035
subst 11034 113 2920 10267 11036
+ 1 2718
= 10989 11038
refl 10988
law 11040
subst 11039 475 10709 10819 11041
subst 10991 11032 10992 11037 11042
subst 10991 10992 10987 11031 11043
subst 10990 10988 10987 11044 11041
+ 10985 13
+ 127 512
+ 11047 5211
= 11048 1
+ 1 10709
+ 112 11050
+ 5 10711
+ 127 11052
= 11053 1
+ 112 10709
+ 1 11055
+ 127 10711
+ 5 11057
= 11058 8
+ 127 25
= 11060 10617
spec 5665 5 5666
spec 11061 364 11062
refl 11056
law 11064
subst 11059 11055 10986 11063 11065
spec 5675 10709 5676
subst 11054 11056 10987 11066 11067
+ 364 13
+ 112 11069
+ 512 5211
+ 127 11071
= 11072 128
= 11071 1
+ 1 475
+ 5 5039
= 11076 8
refl 11075
law 11078
subst 11077 475 10709 10819 11079
spec 11013 5 11019
subst 11074 11075 11050 11080 11081
refl 11070
law 11083
subst 11073 11069 11050 11082 11084
+ 11047 1
+ 127 2640
= 11086 11087
+ 475 1
= 11089 5662
all 11090
spec 23 112 970
spec 11091 364 11092
spec 11088 13 11093
subst 11049 11070 11051 11085 11094
subst 11049 11051 10987 11068 11095
+ 10985 8
+ 11047 18
= 11098 11086
refl 11097
law 11100
subst 11099 8 13 5464 11101
+ 1 18
= 10980 11103
refl 10977
law 11105
subst 11104 10965 10985 11007 11106
subst 10984 11097 11046 11102 11107
subst 10984 11046 10987 11096 11108
subst 10984 10987 10988 11045 11109
subst 10983 113 17 10700 11110
subst 10981 475 127 10690 11111
mp 10978 10979 11112
intro 11113
mp 10976 970 11114
intro 11115
gen 11116
mp 116 970 11117
intro 11118
dne 11119
mp 10970 970 11120
intro 11121
gen 11122
mp 131 970 11123
intro 11124
dne 11125
intro 11126
intro 11127
gen 11128
gen 11129
gen 11130
gen 11131
mp 145 10964 11132
intro 11133
= 5673 17
spec 10023 8 970
+ 364 18
= 11137 1
= 11137 13
= 1 2559
subst 11140 2718 112 970 2725
refl 112
law 11142
subst 7089 112 2718 11141 11143
+ 1 10631
+ 2559 5
= 1 11146
= 11146 1
+ 2917 5
= 11149 1
+ 5 3987
spec 32 127 5522
+ 17 475
= 11153 25
spec 5429 1 5430
refl 5674
law 11156
subst 11154 128 3987 11155 11157
+ 2917 1
+ 17 2628
= 11159 11160
spec 5159 127 5160
spec 11161 1 11162
subst 11150 5674 11151 11158 11163
subst 11150 11151 11145 11152 11164
= 11146 13
spec 5429 5 5430
refl 5981
law 11168
subst 11166 2718 10631 11167 11169
subst 11148 10640 11145 11165 11170
subst 11147 5981 11145 11171 11169
+ 127 13
+ 364 5211
= 11174 1
+ 5 2559
= 11176 8
refl 11038
law 11178
subst 11177 2718 10631 11167 11179
all 11013
spec 34 127 970
spec 11181 1 11182
spec 5664 5 11183
subst 11175 11038 11145 11180 11184
= 11137 2628
refl 5673
law 11187
subst 11186 8 13 5464 11188
subst 11138 11173 11145 11185 11189
subst 11138 11145 5981 11172 11190
subst 11139 2718 112 11144 11191
subst 11138 113 17 10700 11192
mp 11135 11136 11193
intro 11194
mp 10025 970 11195
intro 11196
gen 11197
mp 116 970 11198
intro 11199
dne 11200
mp 4706 970 11201
intro 11202
gen 11203
mp 116 970 11204
intro 11205
dne 11206
intro 11207
intro 11208
gen 11209
gen 11210
gen 11211
mp 126 11134 11212
intro 11213
= 7870 1
spec 106 0 970
= 7872 1
subst 11217 5 1 970 7876
mp 11215 11216 11218
intro 11219
intro 11220
gen 11221
gen 11222
mp 111 11214 11223
intro 11224
= 1237 193
spec 100 51 970
= 1 6
subst 11228 193 216 7914 10427
subst 7900 216 193 11229 7898
mp 11226 11227 11230
intro 11231
gen 11232
mp 103 11225 11233
intro 11234
spec 95 1 970
spec 3 1 970
mp 3 11236 11237
intro 11238
gen 11239
mp 98 11235 11240
intro 11241
= 1219 1
spec 90 0 970
mp 11243 11244 7904
intro 11245
gen 11246
mp 93 11242 11247
intro 11248
* 69 193
* 5 193
* 17 11251
= 11250 11252
imp 84 11253
all 11254
* 59 0
* 1 0
* 5 11257
= 11256 11258
ind 84
* 69 0
= 11261 1
* 5 0
* 17 0
= 11264 70
= 1 11263
mul0 1
law 11267
refl 11257
law 11269
subst 11266 11257 0 11268 11270
refl 11263
law 11272
subst 11265 0 11257 11271 11273
= 1 11264
mul0 5
law 11276
subst 11275 11263 0 11277 11273
subst 9428 11263 11258 11274 11278
mul0 59
law 11280
subst 11262 0 11258 11279 11281
mp 11259 11260 11282
* 348 6
= 11284 1
+ 82 69
* 348 5
+ 11287 348
= 11288 1
+ 83 69
+ 8588 348
= 11291 1
+ 59 5
* 17 11293
+ 69 17
* 112 11295
= 11296 238
* 17 6
= 1 11298
mulS 5 1
law 11300
refl 11251
law 11302
subst 11299 11251 11293 11301 11303
refl 11294
law 11305
subst 11297 11293 11251 11304 11306
= 1 11296
+ 69 1
* 112 11309
+ 8588 238
= 11310 11311
spec 6117 59 6118
spec 11312 5 11313
subst 11308 11294 11290 11314 11306
subst 11292 11294 11252 11307 11315
= 11288 7650
refl 11286
law 11318
subst 11317 82 83 970 11319
subst 11289 11290 11252 11316 11320
mulS 69 1
law 11322
subst 11285 11286 11252 11321 11323
intro 11324
gen 11325
mp 11255 11283 11326
gen 11327
gen 11328
mp 87 11249 11329
intro 11330
+ 112 17
* 11332 5
= 11333 1
* 1 18
* 5 11332
= 11336 1
+ 7255 64
+ 5889 5913
= 11339 1
+ 70 64
+ 148 5913
+ 148 1
= 11342 11343
spec 66 1 970
spec 65 5 11345
refl 11341
law 11347
subst 11344 64 59 11346 11348
+ 1 5913
= 11339 11350
spec 65 17 11345
refl 11338
law 11353
subst 11351 7255 70 11352 11354
subst 11340 11341 77 11349 11355
* 5 113
+ 5889 59
= 11357 11358
spec 73 17 5307
spec 11359 5 11360
subst 11337 11338 77 11356 11361
* 11332 1
* 1 11332
= 11363 11364
spec 66 18 970
spec 11365 1 11366
subst 11334 11335 77 11362 11367
gen 11368
gen 11369
gen 11370
mp 81 11331 11371
intro 11372
* 17 10451
* 17 193
+ 69 11375
= 11374 11376
imp 72 11377
all 11378
* 5 1219
+ 59 11263
= 11380 11381
ind 72
* 17 7870
= 11384 1
= 69 1
+ 59 0
+ 69 0
= 11388 11309
refl 11387
law 11390
subst 11389 0 11263 11278 11391
= 1 11388
add0 59
law 11394
subst 11393 11387 59 11395 11391
subst 11386 11387 11381 11392 11396
= 11384 70
refl 11380
law 11399
subst 11398 1219 1 7904 11400
subst 11385 59 11381 11397 11401
mp 11382 11383 11402
* 112 10465
= 11404 1
* 17 9
s 18
* 112 11407
= 11408 1
+ 68 17
* 112 18
+ 11411 112
= 11412 1
+ 71 17
+ 348 148
+ 11415 112
= 11416 1
+ 70 17
+ 69 11418
+ 148 112
+ 348 11420
+ 348 1
= 11421 11422
* 112 6
= 1 11424
mulS 17 1
law 11426
refl 11375
law 11428
subst 11425 11375 11418 11427 11429
refl 11419
law 11431
subst 11423 11418 11375 11430 11432
+ 11415 1
+ 348 11343
= 11434 11435
+ 5884 5
+ 11437 1
+ 5884 8
= 11438 11439
all 11440
spec 23 69 970
spec 11441 70 11442
spec 11436 17 11443
subst 11417 11419 11376 11433 11444
= 11412 2920
refl 11410
law 11447
subst 11446 68 71 970 11448
subst 11413 11414 11376 11445 11449
mulS 17 8
law 11451
subst 11409 11410 11376 11450 11452
= 11404 238
addS 5 1
law 11455
refl 11374
law 11457
subst 11454 10451 9 11456 11458
subst 11405 11406 11376 11453 11459
intro 11460
gen 11461
mp 11379 11403 11462
gen 11463
gen 11464
mp 75 11373 11465
intro 11466
= 11251 9454
imp 65 11468
all 11469
= 11257 48
ind 65
= 11263 1
* 0 5
= 1 11474
spec 49 1 970
refl 48
law 11477
subst 11475 48 0 11476 11478
subst 11473 0 48 11479 11268
mp 11471 11472 11480
= 11298 1
= 11295 1
+ 64 5
= 1 1985
spec 62 1 970
spec 61 5 11486
refl 9454
law 11488
subst 11485 9454 11484 11487 11489
= 11295 42
refl 11293
law 11492
subst 11491 59 64 970 11493
subst 11483 11484 9454 11490 11494
subst 11482 11293 9454 11495 11301
intro 11496
gen 11497
mp 11470 11481 11498
gen 11499
mp 67 11467 11500
intro 11501
* 6 193
+ 11251 193
= 11503 11504
imp 61 11505
all 11506
+ 11257 0
= 9578 11508
ind 61
= 9582 1
+ 11263 0
= 1 11512
add0 11257
law 11514
refl 11508
law 11516
subst 11513 11508 11257 11515 11517
subst 9428 11257 11508 11518 11271
subst 11511 0 11508 11519 9586
mp 11509 11510 11520
* 168 6
= 11522 1
+ 775 168
= 11524 1
+ 60 6
+ 69 5
+ 11527 168
= 11528 1
+ 60 5
s 11530
+ 11527 17
s 11532
= 11533 1
+ 11293 1
s 11535
+ 11295 5
s 11537
= 11538 1
+ 11293 193
+ 11295 6
= 11541 10453
refl 11540
law 11543
subst 11542 11293 11251 11304 11544
= 1 11541
addS 11293 1
law 11547
subst 11546 11540 11536 11548 11544
subst 11539 11540 11504 11545 11549
= 11533 193
+ 11527 1
+ 11309 5
= 11552 11553
+ 445 1
+ 11422 5
= 11555 11556
all 11557
spec 29 59 970
spec 11558 1 11559
spec 11554 5 11560
refl 11531
law 11562
subst 11551 11530 11535 11561 11563
subst 11534 11536 11504 11550 11564
addS 60 5
law 11566
subst 11529 11531 11504 11565 11567
= 11524 10457
subst 11569 58 60 970 9706
subst 11525 11526 11504 11568 11570
mulS 6 1
law 11572
subst 11523 9704 11504 11571 11573
intro 11574
gen 11575
mp 11507 11521 11576
gen 11577
mp 63 11502 11578
intro 11579
* 51 193
= 11581 193
imp 56 11582
all 11583
* 51 0
= 11585 0
ind 56
mul0 51
law 11588
mp 11586 11587 11589
* 51 6
= 11591 1
+ 55 51
+ 760 51
= 11594 1
+ 55 0
s 11596
+ 760 0
s 11598
= 11599 1
s 55
= 761 193
refl 11601
law 11603
subst 11602 55 1 970 11604
= 11599 193
add0 55
law 11607
refl 11597
law 11609
subst 11606 11596 55 11608 11610
subst 11600 11601 193 11605 11611
addS 55 0
law 11613
subst 11595 11597 193 11612 11614
mulS 51 1
law 11616
subst 11592 11593 193 11615 11617
intro 11618
gen 11619
mp 11584 11590 11620
mp 57 11580 11621
intro 11622
= 5253 1
+ 11257 1
+ 11263 5
= 11626 1
= 11626 13
refl 11625
law 11629
subst 11628 11257 0 11268 11630
subst 11627 2 1 11237 11631
mulS 1 0
law 11633
subst 11624 11625 1 11632 11634
gen 11635
mp 54 11623 11636
intro 11637
* 0 193
= 11639 0
imp 49 11640
all 11641
* 0 0
= 11643 0
ind 49
mul0 0
law 11646
mp 11644 11645 11647
* 0 6
= 11649 1
+ 48 0
+ 11474 0
= 11652 1
add0 48
law 11654
subst 11653 48 0 970 11655
mulS 0 1
law 11657
subst 11650 11651 0 11656 11658
intro 11659
gen 11660
mp 11642 11648 11661
mp 50 11638 11662
intro 11663
= 113 25
imp 11665 3984
= 128 8
= 127 5
imp 11667 11668
all 11669
spec 40 17 970
spec 11670 5 11671
spec 11666 1 11672
= 135 1
= 10513 1
spec 14 5 7897
subst 11675 13 8 11676 970
subst 11674 42 8 11677 10549
mp 36 11673 11678
intro 11679
gen 11680
gen 11681
gen 11682
mp 47 11664 11683
intro 11684
+ 17 193
= 11686 10451
imp 11687 37
imp 38 11688
all 11689
= 7870 1219
imp 11691 104
ind 38
subst 11217 1219 1 7904 970
subst 1966 7870 1 11694 10470
intro 11695
mp 11692 11693 11696
= 10508 9
inj 25 8
law 11699
+ 112 6
= 11701 1
subst 11702 10451 9 11456 970
= 1 11701
addS 17 1
law 11705
refl 11686
law 11707
subst 11704 11686 10508 11706 11708
subst 10511 11686 9 11703 11709
mp 11698 11700 11710
mp 36 970 11711
intro 11712
intro 11713
gen 11714
mp 11690 11697 11715
gen 11716
gen 11717
mp 41 11685 11718
intro 11719
+ 112 18
= 11721 1
+ 11332 5
= 11723 1
+ 5211 1
+ 17 112
+ 11726 1
= 11727 5959
spec 5159 17 5160
spec 11728 1 11729
= 11723 13
spec 2921 5 2922
refl 19
law 11733
subst 11731 18 5211 11732 11734
subst 11724 11725 31 11730 11735
= 1 11723
+ 11332 1
= 11738 5958
spec 5983 5 5984
spec 11739 1 11740
subst 11737 19 20 11741 11734
subst 11722 19 31 11736 11742
gen 11743
gen 11744
gen 11745
mp 35 11720 11746
intro 11747
+ 17 13
+ 135 17
= 1 11750
spec 5983 1 5984
spec 5158 5 11752
refl 26
law 11754
subst 11751 26 11749 11753 11755
= 11721 113
refl 20
law 11758
subst 11757 8 13 5464 11759
subst 11722 11749 26 11756 11760
subst 11724 20 26 11761 11741
gen 11762
gen 11763
gen 11764
mp 30 11748 11765
intro 11766
+ 18 193
+ 17 10451
= 11768 11769
imp 21 11770
all 11771
+ 8 0
+ 5 1219
= 11773 11774
ind 21
+ 18 0
= 11777 1
= 18 25
= 1 7870
refl 1219
law 11781
subst 11780 1219 1 7904 11782
refl 8
law 11784
subst 11779 1 1219 11783 11785
add0 8
law 11787
subst 11778 8 11774 11786 11788
mp 11775 11776 11789
+ 11332 6
= 11791 1
s 19
s 11723
= 11794 1
s 20
s 11721
= 11797 1
+ 17 9
+ 112 11407
= 11800 113
= 1 10465
subst 11802 10451 9 11456 10481
refl 11799
law 11804
subst 11801 9 10451 11803 11805
= 1 11800
addS 17 8
law 11808
subst 11807 11799 11796 11809 11805
subst 11798 11799 11769 11806 11810
= 11794 193
refl 11793
law 11813
subst 11812 19 20 970 11814
subst 11795 11796 11769 11811 11815
addS 18 1
law 11817
subst 11792 11793 11769 11816 11818
intro 11819
gen 11820
mp 11772 11790 11821
gen 11822
gen 11823
mp 24 11767 11824
intro 11825
= 10451 7840
imp 14 11827
all 11828
= 1219 2
ind 14
+ 0 5
= 1 11832
refl 2
law 11834
subst 11833 2 1 11237 11835
subst 11215 1 2 11836 7904
mp 11830 11831 11837
= 11407 1
s 13
= 1 7843
spec 11 1 970
spec 10 5 11842
subst 11841 7840 11840 11843 7916
= 11407 193
refl 9
law 11846
subst 11845 8 13 970 11847
subst 11839 11840 7840 11844 11848
subst 10466 9 7840 11849 11456
intro 11850
gen 11851
mp 11829 11838 11852
gen 11853
mp 16 11826 11854
intro 11855
+ 6 193
s 10451
= 11857 11858
imp 10 11859
all 11860
+ 193 0
= 11862 7901
ind 10
+ 6 0
= 11865 1
subst 10402 1 1219 11783 10427
add0 193
law 11868
subst 11866 193 7901 11867 11869
mp 11863 11864 11870
+ 168 6
= 11872 1
s 7
s 7846
= 11875 1
s 9
s 11407
= 11878 193
refl 11877
law 11880
subst 11879 9 10451 11803 11881
= 11875 193
refl 11874
law 11884
subst 11883 7 9 970 11885
subst 11876 11877 11858 11882 11886
addS 6 1
law 11888
subst 11873 11874 11858 11887 11889
intro 11890
gen 11891
mp 11861 11871 11892
gen 11893
mp 12 11856 11894
intro 11895
+ 0 193
= 11897 193
imp 3 11898
all 11899
+ 0 0
= 11901 0
ind 3
add0 0
law 11904
mp 11902 11903 11905
+ 0 6
= 11907 1
s 2
s 11832
= 11910 193
refl 11909
law 11912
subst 11911 2 1 970 11913
addS 0 1
law 11915
subst 11908 11909 193 11914 11916
intro 11917
gen 11918
mp 11900 11906 11919
mp 4 11896 11920"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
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
    (link Peanis.Theory.pa target part7.rest 3 result8 bodyOk)))))))))
theorem exportedNegative :
    ((∀ n0 : Nat, (((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ ((Nat.succ n2) * n3)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + ((Nat.succ n2) * n3))) → False)) → False) → False)) → False))))) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∃ n0 : Nat, (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) ∧ ((∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0)))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∃ n4 : Nat, (((Nat.succ ((Nat.succ n2) * n3)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + ((Nat.succ n2) * n3))))))))) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + (Nat.succ (Nat.succ 0)))))))))) :=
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
