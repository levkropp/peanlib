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
= 24 0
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
s 31
+ 71 3
= 72 7
imp 73 9
all 74
imp 75 9
+ 14 31
= 13 77
imp 78 9
all 79
imp 80 9
imp 81 9
imp 76 82
imp 83 9
imp 84 9
imp 70 85
imp 86 9
imp 87 9
imp 22 88
imp 89 9
imp 90 9
all 91
imp 92 9
imp 93 9
all 94
imp 95 9
= 3 1
imp 96 97
all 98"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
imp 182 99
imp 103 195
all 196
all 197
= 7 17
imp 199 89
all 200
imp 201 89
imp 178 202
all 203
all 204
s 122
+ 206 1
v n5
s 208
= 207 209
imp 210 89
all 211
imp 212 89
* 206 5
+ 214 107
= 215 208
* 206 1
+ 217 17
= 218 208
imp 219 182
imp 216 220
imp 213 221
all 222
all 223
all 224
all 225
all 226
all 227
s 107
= 155 229
imp 230 89
all 231
imp 232 89
* 229 1
+ 234 17
= 235 122
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 7 229
imp 243 89
all 244
imp 245 89
+ 234 5
= 247 122
imp 248 89
all 249
imp 250 89
imp 251 89
imp 246 252
imp 253 89
imp 254 99
imp 242 255
all 256
all 257
all 258
all 259
* 154 107
s 261
= 7 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 5
= 122 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
* 262 1
+ 276 5
= 277 122
imp 278 89
all 279
imp 280 89
imp 281 89
imp 266 282
imp 283 89
imp 275 284
all 285
all 286
all 287
all 288
* 229 122
s 290
= 155 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 17
= 208 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
= 7 291
imp 305 89
all 306
imp 307 89
+ 296 5
= 208 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 316 99
imp 304 317
all 318
all 319
all 320
all 321
all 322
s 51
+ 324 1
* 51 5
s 326
= 325 327
imp 328 89
all 329
imp 330 89
* 1 327
+ 332 51
= 17 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 331 338
imp 339 89
= 155 0
imp 341 89
all 342
imp 343 89
* 154 5
s 345
+ 346 1
s 154
* 348 107
s 349
= 347 350
imp 351 89
all 352
imp 353 89
* 1 350
+ 355 345
= 122 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 354 361
imp 362 89
imp 275 363
imp 344 364
all 365
all 366
+ 229 1
= 368 327
imp 369 89
all 370
imp 371 89
+ 332 107
= 17 373
imp 374 89
all 375
imp 376 89
imp 377 89
imp 372 378
imp 379 89
imp 380 89
imp 367 381
imp 382 89
imp 383 89
imp 340 384
imp 385 89
imp 386 89
all 387
imp 388 89
imp 389 89
all 390
hyp
= 5 51
= 17 51
* 51 17
s 395
= 207 396
imp 397 89
all 398
imp 399 89
* 1 396
+ 401 122
= 107 402
imp 403 89
all 404
imp 405 89
imp 406 89
imp 400 407
imp 408 89
= 7 396
imp 410 89
all 411
imp 412 89
+ 401 5
= 107 414
imp 415 89
all 416
imp 417 89
imp 418 89
imp 413 419
imp 420 89
= 107 1
imp 421 422
imp 409 423
* 51 107
s 425
= 155 426
imp 427 89
all 428
imp 429 89
* 1 426
+ 431 17
= 122 432
imp 433 89
all 434
imp 435 89
imp 436 89
imp 430 437
imp 438 89
= 7 426
imp 440 89
all 441
imp 442 89
+ 431 5
= 122 444
imp 445 89
all 446
imp 447 89
imp 448 89
imp 443 449
imp 450 89
imp 451 99
imp 439 452
all 453
v n6
= 455 297
imp 456 89
all 457
imp 458 89
imp 459 89
imp 295 460
imp 461 89
= 455 309
imp 463 89
all 464
imp 465 89
imp 466 89
imp 308 467
imp 468 89
imp 469 99
imp 462 470
all 471
all 472
all 473
spec 322 5 392
spec 474 1 475
spec 320 0 476
spec 454 17 477
spec 424 51 478
mp 380 479 392
mp 340 480 392
intro 481
mp 380 392 392
intro 483
intro 484
mp 382 392 485
intro 486
dne 487
mp 380 482 488
intro 489
mp 367 392 392
intro 491
intro 492
mp 382 392 493
intro 494
dne 495
mp 367 490 496
intro 497
mp 383 392 392
intro 499
intro 500
mp 385 392 501
intro 502
dne 503
mp 383 498 504
intro 505
mp 340 392 392
intro 507
intro 508
mp 385 392 509
intro 510
dne 511
mp 340 506 512
intro 513
mp 386 514 392
mp 394 392 515
intro 516
gen 517
mp 388 392 518
intro 519
dne 520
mp 393 392 521
intro 522
gen 523
mp 391 392 524
intro 525
dne 526
intro 527
gen 528
intro 529
* 291 1
+ 531 5
= 532 208
imp 533 89
all 534
imp 535 89
imp 536 89
imp 308 537
imp 538 89
+ 531 17
= 540 208
imp 541 89
all 542
imp 543 89
imp 544 89
imp 295 545
imp 546 89
* 206 208
s 548
= 368 549
imp 550 89
all 551
imp 552 89
* 549 1
+ 554 107
= 555 455
imp 556 89
all 557
imp 558 89
imp 559 89
imp 553 560
imp 561 89
= 7 549
imp 563 89
all 564
imp 565 89
+ 554 5
= 567 455
imp 568 89
all 569
imp 570 89
imp 571 89
imp 566 572
imp 573 89
= 17 1
imp 574 575
imp 562 576
* 209 455
s 578
= 155 579
imp 580 89
all 581
imp 582 89
* 579 1
+ 584 17
v n7
= 585 586
imp 587 89
all 588
imp 589 89
imp 590 89
imp 583 591
imp 592 89
= 7 579
imp 594 89
all 595
imp 596 89
+ 584 5
= 598 586
imp 599 89
all 600
imp 601 89
imp 602 89
imp 597 603
imp 604 89
imp 605 99
imp 593 606
all 607
v n8
= 235 609
imp 610 89
all 611
imp 612 89
imp 613 89
imp 233 614
imp 615 89
= 247 609
imp 617 89
all 618
imp 619 89
imp 620 89
imp 246 621
imp 622 89
imp 623 99
imp 616 624
all 625
all 626
spec 259 122 392
spec 627 261 628
spec 608 5 629
spec 577 1 630
* 1 549
+ 632 5
= 455 633
imp 634 89
all 635
imp 636 89
imp 637 89
imp 566 638
imp 639 89
imp 640 574
* 154 455
s 642
= 7 643
imp 644 89
all 645
imp 646 89
* 1 643
+ 648 5
= 586 649
imp 650 89
all 651
imp 652 89
imp 653 89
imp 647 654
imp 655 89
* 643 1
+ 657 5
= 658 586
imp 659 89
all 660
imp 661 89
imp 662 89
imp 647 663
imp 664 89
imp 656 665
all 666
= 609 268
imp 668 89
all 669
imp 670 89
imp 671 89
imp 266 672
imp 673 89
= 277 609
imp 675 89
all 676
imp 677 89
imp 678 89
imp 266 679
imp 680 89
imp 674 681
all 682
all 683
spec 288 122 392
spec 684 107 685
spec 667 17 686
spec 641 5 687
mp 304 688 392
mp 547 631 689
spec 641 1 687
mp 316 691 392
mp 539 690 692
intro 693
intro 694
gen 695
gen 696
gen 697
gen 698
gen 699
mp 323 530 700
intro 701
mp 266 392 392
intro 703
intro 704
mp 274 392 705
intro 706
dne 707
mp 266 392 708
mp 272 392 392
intro 710
intro 711
mp 274 392 712
intro 713
dne 714
spec 542 1 392
* 291 5
+ 717 17
= 718 1
= 1 208
refl 122
law 721
subst 720 122 268 392 722
= 718 42
= 531 296
spec 66 262 392
spec 725 1 726
refl 277
law 728
subst 724 276 267 727 729
subst 719 268 122 723 730
mp 278 716 731
intro 732
mp 544 392 733
intro 734
gen 735
mp 271 715 736
intro 737
dne 738
mp 281 709 739
intro 740
intro 741
gen 742
gen 743
gen 744
gen 745
mp 289 702 746
intro 747
imp 219 89
all 749
= 107 17
+ 214 17
= 215 752
+ 1 122
+ 1 107
= 754 755
= 122 107
imp 756 757
+ 1 208
= 759 13
= 208 5
imp 760 761
all 762
spec 46 107 392
spec 763 17 764
spec 758 214 765
* 209 17
+ 767 122
= 768 1
= 455 1
* 209 1
+ 771 107
+ 767 107
= 772 773
= 1 5
= 1 17
= 8 107
imp 777 89
all 778
imp 779 89
imp 780 575
imp 116 781
spec 197 5 392
spec 782 1 783
= 368 209
imp 785 89
all 786
imp 787 89
s 455
= 207 789
imp 790 89
all 791
imp 792 89
* 209 5
+ 794 107
= 795 455
+ 771 122
= 797 455
imp 798 182
imp 796 799
imp 793 800
+ 209 1
s 586
= 802 803
imp 804 89
all 805
imp 806 89
* 789 5
+ 808 122
= 809 586
* 789 1
+ 811 208
= 812 586
imp 813 182
imp 810 814
imp 807 815
all 816
+ 789 1
s 609
= 818 819
imp 820 89
all 821
imp 822 89
* 803 5
+ 824 208
= 825 609
* 803 1
+ 827 17
= 828 609
imp 829 182
imp 826 830
imp 823 831
all 832
all 833
v n9
s 835
= 207 836
imp 837 89
all 838
imp 839 89
* 819 5
+ 841 107
= 842 835
* 819 1
+ 844 17
= 845 835
imp 846 182
imp 843 847
imp 840 848
all 849
all 850
all 851
v n10
= 215 853
= 218 853
imp 855 182
imp 854 856
imp 213 857
all 858
all 859
all 860
all 861
spec 227 208 392
spec 862 122 863
spec 852 17 864
spec 834 107 865
spec 817 1 866
spec 801 5 867
mp 788 868 392
mp 219 869 392
mp 216 870 392
mp 103 784 871
= 802 789
imp 873 89
all 874
imp 875 89
= 768 455
= 772 455
imp 878 780
imp 877 879
imp 876 880
= 818 803
imp 882 89
all 883
imp 884 89
+ 808 208
= 886 586
+ 811 122
= 888 586
imp 889 182
imp 887 890
imp 885 891
all 892
+ 803 1
= 894 819
imp 895 89
all 896
imp 897 89
+ 824 455
= 899 609
imp 900 830
imp 898 901
all 902
all 903
spec 852 107 864
spec 904 17 905
spec 893 5 906
spec 881 1 907
mp 213 908 392
mp 216 909 392
mp 219 910 392
mp 182 872 911
refl 5
law 913
subst 776 5 1 912 914
refl 1
law 916
subst 775 1 5 915 917
refl 752
law 919
subst 774 5 1 918 920
= 1 795
refl 218
law 923
subst 922 218 208 392 924
subst 770 218 752 921 925
subst 769 208 752 926 392
mp 753 766 927
mp 751 392 928
intro 929
gen 930
mp 750 392 931
intro 932
dne 933
mp 37 392 934
intro 935
gen 936
mp 238 392 937
intro 938
dne 939
intro 940
mp 251 392 392
intro 942
intro 943
mp 253 392 944
intro 945
dne 946
mp 251 941 947
intro 948
mp 246 392 392
intro 950
intro 951
mp 253 392 952
intro 953
dne 954
mp 246 949 955
intro 956
mp 254 957 392
intro 958
mp 239 392 392
intro 960
intro 961
mp 241 392 962
intro 963
dne 964
mp 239 959 965
intro 966
mp 233 392 392
intro 968
intro 969
mp 241 392 970
intro 971
dne 972
mp 233 967 973
intro 974
mp 242 975 392
intro 976
intro 977
gen 978
gen 979
gen 980
gen 981
mp 260 748 982
intro 983
s 768
+ 985 1
= 986 768
imp 987 89
all 988
imp 989 89
spec 167 215 392
+ 795 1
= 992 768
imp 993 89
all 994
imp 995 89
= 986 795
imp 997 89
all 998
imp 999 89
* 789 107
+ 1001 208
s 1002
+ 1003 1
* 789 17
+ 1005 122
= 1004 1006
imp 1007 89
all 1008
imp 1009 89
+ 1006 1
= 1011 5
imp 1012 89
all 1013
imp 1014 89
= 1004 5
imp 1016 89
all 1017
imp 1018 89
imp 1015 1019
imp 1010 1020
* 803 122
+ 1022 455
s 1023
+ 1024 1
= 1025 17
imp 1026 89
all 1027
imp 1028 89
= 1025 5
imp 1030 89
all 1031
imp 1032 89
imp 103 1033
imp 1029 1034
all 1035
s 215
spec 120 1037 392
spec 1036 218 1038
spec 1021 215 1039
+ 767 209
+ 1041 1
= 1042 795
imp 1043 89
all 1044
imp 1045 89
= 986 1041
imp 1047 89
all 1048
imp 1049 89
+ 1001 789
= 1004 1051
imp 1052 89
all 1053
imp 1054 89
+ 1051 1
= 1056 5
imp 1057 89
all 1058
imp 1059 89
imp 1060 1019
imp 1055 1061
+ 214 206
spec 1036 1063 1038
spec 1062 218 1064
+ 767 206
+ 1066 1
= 1067 1041
imp 1068 89
all 1069
imp 1070 89
= 986 1066
imp 1072 89
all 1073
imp 1074 89
+ 1001 209
= 1004 1076
imp 1077 89
all 1078
imp 1079 89
+ 1076 1
= 1081 5
imp 1082 89
all 1083
imp 1084 89
imp 1085 1019
imp 1080 1086
+ 214 229
spec 1036 1088 1038
spec 1087 1063 1089
= 1037 1088
= 985 1
imp 1092 1019
spec 105 1037 392
spec 1093 1088 1094
= 1 1066
addS 214 107
law 1097
refl 1088
law 1099
subst 1096 1088 1037 1098 1100
mp 1091 1095 1101
mp 1075 1090 1102
+ 767 1
= 1104 767
imp 1105 89
all 1106
imp 1107 89
+ 1001 1
= 1109 1001
imp 1110 89
all 1111
imp 1112 89
= 802 5
imp 1114 89
all 1115
imp 1116 89
+ 1001 5
= 1081 1118
imp 1119 89
all 1120
imp 1121 89
imp 1117 1122
imp 1113 1123
+ 1022 1
= 1125 1022
imp 1126 89
all 1127
imp 1128 89
+ 1022 17
+ 1130 1
+ 1022 5
= 1131 1132
imp 1133 89
all 1134
imp 1135 89
imp 103 1136
imp 1129 1137
all 1138
* 819 208
+ 1140 1
= 1141 107
imp 1142 89
all 1143
imp 1144 89
+ 1140 17
+ 1146 1
= 1147 130
imp 1148 89
all 1149
imp 1150 89
imp 103 1151
imp 1145 1152
all 1153
all 1154
spec 139 214 392
spec 1155 214 1156
spec 1139 229 1157
spec 1124 206 1158
spec 92 214 392
mp 1108 1159 1160
mp 213 1161 392
mp 1071 1103 1162
mp 1050 1065 1163
+ 794 1
= 1165 795
imp 1166 89
all 1167
imp 1168 89
= 1042 794
imp 1170 89
all 1171
imp 1172 89
= 1056 1005
imp 1174 89
all 1175
imp 1176 89
+ 1005 1
= 1178 5
imp 1179 89
all 1180
imp 1181 89
imp 1182 1060
imp 1177 1183
+ 1022 803
+ 1185 1
= 1186 17
imp 1187 89
all 1188
imp 1189 89
= 1186 5
imp 1191 89
all 1192
imp 1193 89
imp 103 1194
imp 1190 1195
all 1196
spec 120 1063 392
spec 1197 217 1198
spec 1184 218 1199
* 209 154
+ 1201 1
= 1202 794
imp 1203 89
all 1204
imp 1205 89
= 1042 1201
imp 1207 89
all 1208
imp 1209 89
* 789 229
= 1056 1211
imp 1212 89
all 1213
imp 1214 89
+ 1211 1
= 1216 5
imp 1217 89
all 1218
imp 1219 89
imp 1220 1060
imp 1215 1221
* 206 6
spec 1197 1223 1198
spec 1222 217 1224
= 1063 1223
= 1041 1
imp 1227 1060
spec 105 1063 392
spec 1228 1223 1229
= 1 1201
mulS 206 5
law 1232
refl 1223
law 1234
subst 1231 1223 1063 1233 1235
mp 1226 1230 1236
mp 1210 1225 1237
= 802 209
imp 1239 89
all 1240
imp 1241 89
= 818 789
imp 1243 89
all 1244
imp 1245 89
= 368 5
imp 1247 89
all 1248
imp 1249 89
= 1216 808
imp 1251 89
all 1252
imp 1253 89
imp 1250 1254
imp 1246 1255
= 894 803
imp 1257 89
all 1258
imp 1259 89
* 803 17
+ 1261 1
= 1262 824
imp 1263 89
all 1264
imp 1265 89
imp 103 1266
imp 1260 1267
all 1268
+ 819 1
= 1270 107
imp 1271 89
all 1272
imp 1273 89
* 819 17
+ 1275 1
= 1276 143
imp 1277 89
all 1278
imp 1279 89
imp 103 1280
imp 1274 1281
all 1282
all 1283
spec 152 206 392
spec 1284 206 1285
spec 1269 6 1286
spec 1256 1 1287
spec 92 206 392
mp 1242 1288 1289
mp 190 1290 392
mp 1206 1238 1291
mp 1173 1200 1292
= 218 218
spec 1167 17 392
mp 1294 1295 924
intro 1296
mp 1169 1293 1297
mp 1046 1164 1298
mp 1000 1040 1299
= 218 215
= 795 1
imp 1302 1015
spec 105 218 392
spec 1303 215 1304
= 1 768
refl 215
law 1307
subst 1306 215 208 392 1308
subst 1302 208 215 1309 392
mp 1301 1305 1310
mp 996 1300 1311
mp 990 991 1312
intro 1313
imp 182 89
spec 204 1 392
spec 203 5 1316
mp 1315 1317 392
mp 190 1314 1318
intro 1319
dne 1320
intro 1321
intro 1322
intro 1323
gen 1324
gen 1325
gen 1326
gen 1327
gen 1328
gen 1329
mp 228 984 1330
intro 1331
imp 775 89
spec 193 1 392
spec 192 5 1334
imp 116 89
imp 1336 780
spec 184 5 392
spec 1337 1 1338
mp 178 1339 392
mp 182 1335 1340
imp 575 116
spec 105 5 392
spec 1342 1 1343
subst 775 1 5 392 917
mp 99 1344 1345
mp 103 392 1346
intro 1347
mp 1333 1341 1348
intro 1349
gen 1350
gen 1351
mp 205 1332 1352
intro 1353
= 155 17
imp 1355 89
all 1356
imp 1357 89
spec 167 5 392
= 368 17
imp 1360 89
all 1361
imp 1362 89
imp 103 1250
imp 1363 1364
= 207 17
imp 1366 89
all 1367
imp 1368 89
= 207 5
imp 1370 89
all 1371
imp 1372 89
imp 103 1373
imp 1369 1374
all 1375
spec 120 6 392
spec 1376 1 1377
spec 1365 5 1378
imp 575 89
imp 1380 1250
imp 116 1381
spec 193 5 392
spec 1382 1 1383
mp 103 1384 392
mp 186 1385 392
mp 190 1379 1386
mp 182 1387 392
mp 1358 1359 1388
intro 1389
dne 1390
intro 1391
intro 1392
gen 1393
gen 1394
mp 198 1354 1395
intro 1396
spec 176 1 392
mp 170 1398 392
= 207 107
imp 1400 89
all 1401
imp 1402 89
spec 1401 1 392
+ 206 5
= 1405 1
= 1 107
= 1 128
refl 130
law 1409
subst 1408 130 17 392 1410
refl 17
law 1412
subst 1407 17 130 1411 1413
= 1405 123
subst 776 5 171 392 914
+ 51 755
+ 107 171
+ 122 6
= 1 1419
= 1419 1
+ 51 1
+ 107 1422
+ 51 5
+ 122 1424
= 1425 1
+ 51 108
+ 122 5
+ 51 1428
= 1429 1422
= 123 754
spec 15 107 392
spec 1431 1 1432
refl 1427
law 1434
subst 1430 108 755 1433 1435
+ 122 1422
+ 51 123
= 1437 1438
+ 208 8
+ 208 1
+ 5 1441
= 1440 1442
all 1443
spec 34 107 392
spec 1444 51 1445
spec 1439 1 1446
subst 1426 1427 1417 1436 1447
= 1419 123
= 6 1
+ 1 51
spec 15 1 392
spec 14 51 1452
+ 5 51
= 1 1454
= 1454 1
+ 1 0
s 1457
+ 5 0
s 1459
= 1460 171
add0 1
law 1462
refl 1458
law 1464
subst 1461 1457 1 1463 1465
addS 1 0
law 1467
subst 1456 1458 171 1466 1468
refl 1451
law 1470
subst 1455 1451 171 1469 1471
subst 1450 1451 1422 1453 1472
refl 1418
law 1474
subst 1449 171 1422 1473 1475
subst 1421 1423 1417 1448 1476
subst 1420 1418 1417 1477 1475
+ 51 107
+ 1479 1
+ 51 122
+ 1481 5
= 1482 1
+ 1481 1
= 1484 1438
+ 1424 1
+ 51 8
= 1486 1487
all 1488
spec 23 51 392
spec 1489 107 1490
spec 1485 1 1491
subst 1483 1427 1417 1436 1492
= 1405 13
= 206 1
+ 107 51
spec 1431 51 1432
+ 122 51
= 1 1498
= 1498 1
+ 107 0
s 1501
+ 122 0
s 1503
= 1504 171
add0 107
law 1506
refl 1502
law 1508
subst 1505 1501 107 1507 1509
addS 107 0
law 1511
subst 1500 1502 229 1510 1512
refl 1496
law 1514
subst 1499 1496 229 1513 1515
subst 1495 1496 1479 1497 1516
refl 368
law 1518
subst 1494 229 1479 1517 1519
subst 1406 1480 1417 1493 1520
subst 1406 1417 1418 1478 1521
subst 1415 171 5 1416 1522
subst 1406 130 17 1414 1523
mp 1360 1404 1524
intro 1525
mp 1403 392 1526
intro 1527
gen 1528
mp 174 1399 1529
intro 1530
dne 1531
mp 1363 392 1532
intro 1533
= 107 108
subst 775 1 0 392 917
= 1 1501
+ 17 0
add0 17
law 1539
refl 1538
law 1541
subst 1537 1538 17 1540 1542
subst 1535 0 1 1536 1543
subst 422 25 5 392 1544
mp 37 392 1545
intro 1546
dne 1547
mp 1363 392 1548
intro 1549
mp 170 1534 1550
intro 1551
dne 1552
mp 1363 392 1553
intro 1554
gen 1555
mp 102 392 1556
intro 1557
dne 1558
intro 1559
intro 1560
gen 1561
gen 1562
mp 194 1397 1563
intro 1564
imp 190 89
= 8 154
imp 1567 89
all 1568
imp 1569 89
imp 1566 1570
all 1571
imp 184 1572
all 1573
imp 97 89
= 8 0
imp 1576 89
all 1577
imp 1578 89
imp 1575 1579
all 1580
ind 184
spec 97 1 392
mp 97 392 1583
intro 1584
dne 1585
intro 1586
gen 1587
mp 1581 1582 1588
= 25 229
imp 1590 89
all 1591
imp 1592 89
= 8 206
imp 1594 89
all 1595
imp 1596 89
spec 161 1 392
spec 160 17 1598
= 123 5
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
= 8 122
imp 1605 89
all 1606
imp 1607 89
imp 1604 1608
spec 1609 1 392
= 207 6
imp 1611 89
all 1612
imp 1613 89
imp 1603 1614
spec 161 17 392
spec 1615 1 1616
mp 116 1617 392
subst 1373 171 5 1416 1618
mp 1363 392 1619
intro 1620
mp 1336 1610 1621
mp 780 1599 1622
subst 1597 171 5 1416 1623
mp 1593 392 1624
intro 1625
gen 1626
mp 174 1399 1627
intro 1628
dne 1629
mp 1570 392 1630
intro 1631
= 8 229
imp 1633 89
all 1634
imp 1635 89
spec 97 6 392
subst 1636 0 1 1536 1637
mp 1570 392 1638
intro 1639
mp 170 1632 1640
intro 1641
dne 1642
intro 1643
gen 1644
intro 1645
gen 1646
mp 1574 1589 1647
mp 185 1565 1648
intro 1649
= 171 0
imp 1651 89
= 6 171
imp 1653 89
all 1654
imp 1655 89
imp 1652 1656
imp 176 1657
all 1658
= 0 0
imp 1660 89
= 0 171
imp 1662 89
all 1663
imp 1664 89
imp 1661 1665
ind 176
refl 0
law 1668
mp 1660 392 1669
intro 1670
dne 1671
intro 1672
mp 1666 1667 1673
= 171 171
spec 1654 1 392
refl 171
law 1677
mp 1675 1676 1678
intro 1679
intro 1680
intro 1681
gen 1682
mp 1659 1674 1683
mp 177 1650 1684
intro 1685
nz 1
law 1687
+ 5 171
= 1689 1459
+ 1 6
= 1691 1457
= 6 0
imp 1692 1693
+ 1 154
= 1695 13
= 154 5
imp 1696 1697
all 1698
spec 46 171 392
spec 1699 0 1700
spec 1694 5 1701
+ 17 6
= 1703 1
+ 154 5
= 1705 1
= 1 1538
add0 5
law 1708
refl 1459
law 1710
subst 1707 1459 5 1709 1711
subst 1706 5 1459 1712 392
+ 51 13
= 1 1705
+ 51 17
+ 1716 5
= 1717 1
+ 51 18
= 1719 1422
= 25 42
spec 15 5 392
spec 1721 1 1722
refl 1487
law 1724
subst 1720 8 13 1723 1725
+ 1716 1
+ 51 25
= 1727 1728
spec 1489 5 1490
spec 1729 1 1730
subst 1718 1487 1714 1726 1731
= 1705 13
= 154 1
spec 1721 51 1722
+ 17 51
= 1 1736
= 1736 1
s 1538
= 1739 171
refl 1460
law 1741
subst 1740 1459 5 1709 1742
addS 5 0
law 1744
subst 1738 1460 6 1743 1745
refl 1454
law 1747
subst 1737 1454 6 1746 1748
subst 1734 1454 1424 1735 1749
refl 7
law 1751
subst 1733 6 1424 1750 1752
subst 1706 1486 1714 1732 1753
subst 1715 7 1714 1754 1752
+ 5 1422
+ 17 1424
= 1757 1
+ 17 1422
= 1759 1728
+ 107 8
+ 5 108
= 1761 1762
all 1763
spec 34 5 392
spec 1764 51 1765
spec 1760 1 1766
subst 1758 1487 1714 1726 1767
= 1703 25
refl 1689
law 1770
subst 1769 171 1422 1473 1771
subst 1704 1756 1714 1768 1772
subst 1704 1714 7 1755 1773
subst 1704 7 1459 1713 1774
mp 1690 1702 1775
mp 1651 1688 1776
mp 89 392 1777
intro 1778
gen 1779
mp 165 392 1780
intro 1781
dne 1782
intro 1783
gen 1784
mp 168 1686 1785
intro 1786
= 368 154
imp 1788 89
all 1789
imp 1790 89
spec 1789 1 392
+ 229 5
= 1793 171
= 1 130
refl 25
law 1796
subst 1795 25 5 392 1797
subst 776 5 25 1798 914
= 1793 1
+ 51 42
s 25
s 130
= 1 1803
= 1803 1
+ 42 51
+ 5 107
+ 1807 51
= 1808 1
+ 1 1716
= 1756 1487
spec 34 1 392
spec 33 51 1812
spec 1811 17 1813
+ 1 1736
+ 5 1496
= 1816 8
= 108 755
spec 15 17 392
spec 1818 51 1819
refl 1815
law 1821
subst 1817 1736 1716 1820 1822
+ 1807 1
= 1824 1762
spec 23 1 392
spec 22 17 1826
spec 1825 51 1827
subst 1809 1815 1810 1823 1828
subst 1809 1810 1801 1814 1829
s 42
= 1 1808
+ 42 0
s 1833
+ 1807 0
s 1835
= 1836 171
add0 42
law 1838
refl 1834
law 1840
subst 1837 1833 42 1839 1841
addS 42 0
law 1843
subst 1809 1834 1831 1842 1844
refl 1806
law 1846
subst 1832 1806 1831 1845 1847
= 1803 171
spec 1818 1 1819
refl 1802
law 1851
subst 1849 25 42 1850 1852
subst 1805 1831 1806 1848 1853
subst 1805 1806 1801 1830 1854
subst 1804 1802 1801 1855 1852
+ 1479 5
= 1857 1
+ 51 130
= 1859 1422
refl 1728
law 1861
subst 1860 25 42 1850 1862
= 1480 1427
spec 1489 17 1490
spec 1864 1 1865
subst 1858 1728 1801 1863 1866
= 1793 13
= 229 1
= 1 1496
= 1496 1
= 1502 171
refl 1739
law 1873
subst 1872 1538 17 1540 1874
addS 17 0
law 1876
subst 1871 1739 154 1875 1877
refl 1736
law 1879
subst 1870 1736 154 1878 1880
subst 1869 1736 1716 1820 1881
refl 155
law 1883
subst 1868 154 1716 1882 1884
subst 1800 1727 1801 1867 1885
subst 1800 1801 1802 1856 1886
subst 1794 25 5 1799 1887
mp 156 1792 1888
intro 1889
mp 1791 392 1890
intro 1891
gen 1892
mp 102 392 1893
intro 1894
dne 1895
intro 1896
gen 1897
gen 1898
mp 162 1787 1899
intro 1900
* 208 107
+ 1902 1
= 1903 141
imp 1904 89
all 1905
imp 1906 89
* 455 122
+ 1908 1
= 1909 1902
imp 1910 89
all 1911
imp 1912 89
* 5 107
* 122 1
+ 1914 1915
+ 1902 1916
= 1917 141
spec 1911 1916 392
* 17 122
+ 1920 64
+ 1908 1921
* 1 107
= 1922 1923
+ 208 5
+ 455 17
= 1 1926
refl 1925
law 1928
subst 1927 1925 122 392 1929
subst 720 122 1925 1930 722
* 1926 5
+ 1920 1932
+ 1908 1933
* 1926 1
= 1934 1935
= 1 1428
refl 108
law 1938
subst 1937 108 17 392 1939
subst 1407 17 108 1940 1413
= 1934 1
* 1 208
* 107 208
+ 1914 1944
+ 1943 1945
+ 64 1946
* 1925 108
* 1926 1428
= 1 1949
= 1949 1
+ 5 208
* 1952 755
+ 17 455
+ 5 122
* 1954 1955
= 1956 1
+ 64 1914
+ 1943 1944
+ 1958 1959
* 5 17
+ 1961 1920
* 5 455
* 122 455
+ 1963 1964
+ 1962 1965
= 1966 1
+ 1914 1959
+ 64 1968
+ 1920 1965
+ 1961 1970
+ 1961 1
= 1971 1972
+ 1963 1
+ 1920 1974
+ 1920 1
+ 1963 1976
= 1975 1977
+ 1944 8
+ 1944 1
+ 5 1980
= 1979 1981
all 1982
spec 34 1914 392
spec 1983 1943 1984
spec 1978 1944 1985
refl 1969
law 1987
subst 1973 1968 1946 1986 1988
+ 1962 1
+ 1961 1976
= 1990 1991
* 17 107
+ 1993 5
+ 1994 1
+ 1993 8
= 1995 1996
all 1997
spec 23 64 392
spec 1998 1914 1999
spec 1992 1959 2000
subst 1967 1969 1947 1989 2001
* 5 755
* 208 755
+ 2003 2004
* 17 1955
* 455 1955
+ 2006 2007
= 2008 1
+ 1958 2004
+ 1962 2007
= 2011 1990
= 2007 1
* 208 1
+ 2014 1902
* 455 5
+ 2016 1908
= 2017 1
+ 1943 1902
+ 1963 1908
= 2020 1974
* 455 1
* 1 455
= 2022 2023
spec 66 208 392
spec 2024 107 2025
refl 2019
law 2027
subst 2021 1902 1944 2026 2028
+ 1 1908
= 2017 2030
spec 2024 1 2025
refl 2015
law 2033
subst 2031 2014 1943 2032 2034
subst 2018 2019 1959 2029 2035
* 455 8
+ 2016 2022
= 2037 2038
* 586 8
* 586 5
* 586 1
+ 2041 2042
= 2040 2043
all 2044
spec 74 208 392
spec 2045 1 2046
spec 2039 107 2047
subst 2013 2015 1959 2036 2048
refl 2010
law 2050
subst 2012 2004 1959 2049 2051
+ 1 2007
= 2008 2053
= 2006 1
+ 59 1914
+ 69 1920
+ 1 1920
= 2057 2058
* 1 17
= 70 2060
spec 66 5 392
spec 2061 1 2062
refl 2056
law 2064
subst 2059 59 64 2063 2065
* 107 8
* 107 1
+ 143 2068
= 2067 2069
all 2070
spec 74 5 392
spec 2071 1 2072
spec 72 107 2073
subst 2055 2056 1958 2066 2074
refl 2005
law 2076
subst 2054 2003 1958 2075 2077
subst 2009 2010 1960 2052 2078
* 1954 1
+ 70 2022
= 2080 2081
* 130 1
+ 2068 59
= 2083 2084
all 2085
spec 80 5 392
spec 2086 208 2087
spec 2082 755 2088
subst 1957 2005 1960 2079 2089
subst 1957 1960 1947 2002 2090
* 1952 108
* 1954 1428
= 2093 2080
refl 2092
law 2095
subst 2094 108 755 1433 2096
* 1 1428
= 1949 2098
+ 455 1
+ 1 455
= 2100 2101
spec 15 208 392
spec 2102 5 2103
refl 1948
law 2105
subst 2099 1925 1952 2104 2106
subst 1951 2092 1953 2097 2107
subst 1951 1953 1947 2091 2108
subst 1950 1948 1947 2109 2106
+ 1943 1914
+ 64 2111
+ 1944 2112
+ 1963 1920
+ 1961 2114
+ 1964 2115
= 2116 1
+ 1944 2111
+ 64 2118
+ 1964 2114
+ 1961 2120
= 2121 1972
= 2120 1
+ 1944 1914
+ 1943 2124
+ 1964 1920
+ 1963 2126
= 2127 1974
+ 1964 1
+ 1 1964
= 2129 2130
spec 15 1944 392
spec 2131 1914 2132
refl 2125
law 2134
subst 2128 2124 1945 2133 2135
+ 1964 1974
+ 1963 2129
= 2137 2138
* 208 586
+ 2140 8
+ 2140 1
+ 5 2142
= 2141 2143
all 2144
spec 34 1944 392
spec 2145 1943 2146
spec 2139 1914 2147
subst 2123 2125 1946 2136 2148
refl 2119
law 2150
subst 2122 2118 1946 2149 2151
+ 1964 1972
+ 1961 2129
= 2153 2154
spec 2145 64 2146
spec 2155 2111 2156
subst 2117 2119 1947 2152 2157
* 1925 1
+ 1914 2159
+ 1944 2160
+ 1964 1933
= 2162 2129
= 1933 1
+ 64 1943
+ 1914 2165
+ 1961 1963
+ 1920 2167
= 2168 1
+ 1914 1943
+ 64 2170
+ 1920 1963
+ 1961 2172
= 2173 1972
= 1976 2058
spec 15 1914 392
spec 2175 1943 2176
refl 2171
law 2178
subst 2174 2170 2111 2177 2179
+ 1920 1972
= 2181 1991
spec 1983 64 1984
spec 2182 1943 2183
subst 2169 2171 2112 2180 2184
= 1933 1976
= 1932 1
* 1952 1
* 1954 5
= 2189 1
+ 59 2014
+ 69 2016
= 2192 1
+ 64 2014
+ 1961 2016
= 2195 1972
refl 2194
law 2197
subst 2196 2014 1943 2032 2198
+ 1 2016
= 2192 2200
refl 2191
law 2202
subst 2201 59 64 2063 2203
subst 2193 2194 2165 2199 2204
spec 2082 1 2088
subst 2190 2191 2165 2205 2206
= 1932 64
refl 2159
law 2209
subst 2208 1925 1952 2104 2210
subst 2187 2188 2165 2207 2211
refl 2160
law 2213
subst 2186 2159 2165 2212 2214
subst 2164 2166 2112 2185 2215
refl 2161
law 2217
subst 2163 2160 2112 2216 2218
+ 1 1933
= 1934 2220
+ 1902 2160
refl 2222
law 2223
subst 2221 1902 1944 2026 2224
subst 1942 2161 2113 2219 2225
subst 1942 2113 1947 2158 2226
subst 1942 1947 1948 2110 2227
subst 1936 108 17 1941 2228
subst 1924 1925 122 1931 2229
mp 1918 1919 2230
intro 2231
mp 1913 392 2232
intro 2233
gen 2234
mp 111 392 2235
intro 2236
dne 2237
mp 1907 392 2238
intro 2239
gen 2240
mp 126 392 2241
intro 2242
dne 2243
intro 2244
intro 2245
gen 2246
gen 2247
gen 2248
gen 2249
mp 153 1901 2250
intro 2251
+ 208 107
+ 2253 1
= 2254 128
imp 2255 89
all 2256
imp 2257 89
+ 455 122
+ 2259 1
= 2260 2253
imp 2261 89
all 2262
imp 2263 89
+ 2253 8
= 2265 128
spec 2262 8 392
+ 2259 18
= 2268 755
+ 1926 1
= 2268 2270
= 2268 1
+ 107 208
+ 5 2273
+ 1 2274
+ 1925 108
+ 1926 1428
= 1 2277
= 2277 1
+ 1952 755
+ 1954 1955
= 2281 1
+ 1 2273
+ 5 2283
spec 1764 1 1765
spec 32 2273 2285
+ 208 755
+ 5 2287
+ 455 1955
+ 17 2289
= 2290 25
= 2289 1
+ 1 2253
+ 5 2259
= 2294 8
spec 2102 107 2103
refl 2293
law 2297
subst 2295 2253 2273 2296 2298
+ 455 8
+ 5 2100
= 2300 2301
+ 586 8
+ 586 1
+ 5 2304
= 2303 2305
all 2306
spec 34 208 392
spec 2307 1 2308
spec 2302 107 2309
subst 2292 2293 2283 2299 2310
refl 2288
law 2312
subst 2291 2287 2283 2311 2313
+ 1954 1
+ 17 2100
= 2315 2316
+ 130 1
= 2318 1761
all 2319
spec 23 5 392
spec 2320 208 2321
spec 2317 755 2322
subst 2282 2288 2284 2314 2323
subst 2282 2284 2275 2286 2324
+ 1952 108
+ 1954 1428
= 2327 2315
refl 2326
law 2329
subst 2328 108 755 1433 2330
+ 1 1428
= 2277 2332
refl 2276
law 2334
subst 2333 1925 1952 2104 2335
subst 2279 2326 2280 2331 2336
subst 2279 2280 2275 2325 2337
subst 2278 2276 2275 2338 2335
+ 2273 13
+ 122 455
+ 5 17
+ 2341 2342
= 2343 1
+ 1 1952
+ 107 2345
+ 5 1954
+ 122 2347
= 2348 1
+ 107 1952
+ 1 2350
+ 122 1954
+ 5 2352
= 2353 8
+ 122 25
+ 17 123
= 2355 2356
spec 1444 5 1445
spec 2357 208 2358
refl 2351
law 2360
subst 2354 2350 2274 2359 2361
+ 122 8
+ 5 123
= 2363 2364
spec 1444 1 1445
spec 2365 1952 2366
subst 2349 2351 2275 2362 2367
+ 208 13
+ 107 2369
+ 455 2342
+ 122 2371
= 2372 123
= 2371 1
+ 1 1925
+ 5 1926
= 2376 8
refl 2375
law 2378
subst 2377 1925 1952 2104 2379
spec 2302 5 2309
subst 2374 2375 2345 2380 2381
refl 2370
law 2383
subst 2373 2369 2345 2382 2384
+ 2341 1
+ 122 2100
= 2386 2387
+ 1925 1
= 2389 1440
all 2390
spec 23 107 392
spec 2391 208 2392
spec 2388 13 2393
subst 2344 2370 2346 2385 2394
subst 2344 2346 2275 2368 2395
+ 2273 8
+ 2341 18
= 2398 2386
refl 2397
law 2400
subst 2399 8 13 1723 2401
+ 1 18
= 2268 2403
refl 2265
law 2405
subst 2404 2253 2273 2296 2406
subst 2272 2397 2340 2402 2407
subst 2272 2340 2275 2396 2408
subst 2272 2275 2276 2339 2409
subst 2271 108 17 1941 2410
subst 2269 1925 122 1931 2411
mp 2266 2267 2412
intro 2413
mp 2264 392 2414
intro 2415
gen 2416
mp 111 392 2417
intro 2418
dne 2419
mp 2258 392 2420
intro 2421
gen 2422
mp 126 392 2423
intro 2424
dne 2425
intro 2426
intro 2427
gen 2428
gen 2429
gen 2430
gen 2431
mp 140 2252 2432
intro 2433
= 123 17
imp 2435 89
all 2436
imp 2437 89
= 1441 107
imp 2439 89
all 2440
imp 2441 89
= 2363 17
spec 2440 8 392
+ 208 18
= 2445 1
= 2445 13
= 1 122
+ 208 17
= 1 2449
refl 1428
law 2451
subst 2450 1428 107 392 2452
refl 107
law 2454
subst 2448 107 1428 2453 2455
+ 1 1955
+ 1428 1
+ 2449 5
= 1 2459
= 2459 1
+ 1955 1
+ 17 208
+ 2463 5
= 2464 1
+ 5 754
spec 32 122 2285
+ 17 1925
= 2468 25
= 1441 759
spec 15 122 392
spec 2470 1 2471
refl 2364
law 2473
subst 2469 123 754 2472 2474
+ 2463 1
+ 17 1441
= 2476 2477
spec 2320 122 2321
spec 2478 1 2479
subst 2465 2364 2466 2475 2480
subst 2465 2466 2457 2467 2481
= 2459 13
spec 2470 5 2471
refl 2458
law 2485
subst 2483 1428 1955 2484 2486
subst 2461 2462 2457 2482 2487
subst 2460 2458 2457 2488 2486
+ 122 13
+ 208 2342
= 2491 1
+ 5 2449
= 2493 8
refl 2332
law 2495
subst 2494 1428 1955 2484 2496
all 2302
spec 34 122 392
spec 2498 1 2499
spec 1443 5 2500
subst 2492 2332 2457 2497 2501
= 2445 1441
refl 2363
law 2504
subst 2503 8 13 1723 2505
subst 2446 2490 2457 2502 2506
subst 2446 2457 2458 2489 2507
subst 2447 1428 107 2456 2508
subst 2446 108 17 1941 2509
mp 2443 2444 2510
intro 2511
mp 2442 392 2512
intro 2513
gen 2514
mp 111 392 2515
intro 2516
dne 2517
mp 2438 392 2518
intro 2519
gen 2520
mp 111 392 2521
intro 2522
dne 2523
intro 2524
intro 2525
gen 2526
gen 2527
gen 2528
mp 121 2434 2529
intro 2530
= 1459 1
spec 101 0 392
= 1538 1
subst 2534 5 1 392 1709
mp 2532 2533 2535
intro 2536
intro 2537
gen 2538
gen 2539
mp 106 2531 2540
intro 2541
spec 95 1 392
spec 3 1 392
mp 3 2543 2544
intro 2545
gen 2546
mp 98 2542 2547
intro 2548
= 1457 1
spec 90 0 392
mp 2550 2551 1463
intro 2552
gen 2553
mp 93 2549 2554
intro 2555
* 69 171
* 5 171
* 17 2558
= 2557 2559
imp 84 2560
all 2561
* 59 0
* 1 0
* 5 2564
= 2563 2565
ind 84
* 69 0
= 2568 1
= 0 1
* 5 0
* 17 0
= 2572 70
= 1 2571
mul0 1
law 2575
refl 2564
law 2577
subst 2574 2564 0 2576 2578
refl 2571
law 2580
subst 2573 0 2564 2579 2581
= 1 2572
mul0 5
law 2584
subst 2583 2571 0 2585 2581
subst 2570 2571 2565 2582 2586
mul0 59
law 2588
subst 2569 0 2565 2587 2589
mp 2566 2567 2590
* 107 17
* 2592 6
= 2593 1
+ 82 69
* 2592 5
+ 2596 2592
= 2597 1
+ 83 69
* 107 69
+ 2600 2592
= 2601 1
+ 59 5
* 17 2603
+ 69 17
* 107 2605
= 2606 2068
* 17 6
= 1 2608
mulS 5 1
law 2610
refl 2558
law 2612
subst 2609 2558 2603 2611 2613
refl 2604
law 2615
subst 2607 2603 2558 2614 2616
= 1 2606
+ 69 1
* 107 2619
+ 2600 2068
= 2620 2621
* 122 8
* 122 5
+ 2624 1915
= 2623 2625
all 2626
spec 74 17 392
spec 2627 59 2628
spec 2622 5 2629
subst 2618 2604 2599 2630 2616
subst 2602 2604 2559 2617 2631
+ 1 2592
= 2597 2633
refl 2595
law 2635
subst 2634 82 83 392 2636
subst 2598 2599 2559 2632 2637
mulS 69 1
law 2639
subst 2594 2595 2559 2638 2640
intro 2641
gen 2642
mp 2562 2591 2643
gen 2644
gen 2645
mp 87 2556 2646
intro 2647
+ 107 17
* 2649 5
= 2650 1
* 1 18
* 5 2649
= 2653 1
+ 2060 64
+ 1914 1961
= 2656 1
+ 70 64
+ 143 1961
+ 143 1
= 2659 2660
spec 66 1 392
spec 65 5 2662
refl 2658
law 2664
subst 2661 64 59 2663 2665
+ 1 1961
= 2656 2667
spec 65 17 2662
refl 2655
law 2670
subst 2668 2060 70 2669 2671
subst 2657 2658 77 2666 2672
* 5 108
+ 1914 59
= 2674 2675
spec 74 1 392
spec 73 17 2677
spec 2676 5 2678
subst 2654 2655 77 2673 2679
* 2649 1
* 1 2649
= 2681 2682
spec 66 18 392
spec 2683 1 2684
subst 2651 2652 77 2680 2685
gen 2686
gen 2687
gen 2688
mp 81 2648 2689
intro 2690
* 17 1689
* 17 171
+ 69 2693
= 2692 2694
imp 72 2695
all 2696
* 5 1457
+ 59 2571
= 2698 2699
ind 72
* 17 1459
= 2702 1
= 69 1
+ 59 0
+ 69 0
= 2706 2619
refl 2705
law 2708
subst 2707 0 2571 2586 2709
= 1 2706
add0 59
law 2712
subst 2711 2705 59 2713 2709
subst 2704 2705 2699 2710 2714
= 2702 70
refl 2698
law 2717
subst 2716 1457 1 1463 2718
subst 2703 59 2699 2715 2719
mp 2700 2701 2720
* 107 1703
= 2722 1
* 17 9
s 18
* 107 2725
= 2726 1
+ 68 17
* 107 18
+ 2729 107
= 2730 1
+ 71 17
+ 2592 143
+ 2733 107
= 2734 1
+ 70 17
+ 69 2736
+ 143 107
+ 2592 2738
+ 2592 1
= 2739 2740
* 107 6
= 1 2742
mulS 17 1
law 2744
refl 2693
law 2746
subst 2743 2693 2736 2745 2747
refl 2737
law 2749
subst 2741 2736 2693 2748 2750
+ 2733 1
+ 2592 2660
= 2752 2753
* 122 107
+ 2755 5
+ 2756 1
+ 2755 8
= 2757 2758
all 2759
spec 23 69 392
spec 2760 70 2761
spec 2754 17 2762
subst 2735 2737 2694 2751 2763
= 2730 755
refl 2728
law 2766
subst 2765 68 71 392 2767
subst 2731 2732 2694 2764 2768
mulS 17 8
law 2770
subst 2727 2728 2694 2769 2771
= 2722 2068
addS 5 1
law 2774
refl 2692
law 2776
subst 2773 1689 9 2775 2777
subst 2723 2724 2694 2772 2778
intro 2779
gen 2780
mp 2697 2721 2781
gen 2782
gen 2783
mp 75 2691 2784
intro 2785
* 171 5
= 2558 2787
imp 65 2788
all 2789
= 2564 48
ind 65
= 2571 1
* 0 5
= 1 2794
spec 49 1 392
refl 48
law 2797
subst 2795 48 0 2796 2798
subst 2793 0 48 2799 2576
mp 2791 2792 2800
= 2608 1
= 2605 1
+ 64 5
* 6 17
= 1 2805
spec 62 1 392
spec 61 5 2807
refl 2787
law 2809
subst 2806 2787 2804 2808 2810
= 2605 42
refl 2603
law 2813
subst 2812 59 64 392 2814
subst 2803 2804 2787 2811 2815
subst 2802 2603 2787 2816 2611
intro 2817
gen 2818
mp 2790 2801 2819
gen 2820
mp 67 2786 2821
intro 2822
* 6 171
+ 2558 171
= 2824 2825
imp 61 2826
all 2827
* 171 0
+ 2564 0
= 2829 2830
ind 61
* 6 0
= 2833 1
+ 2571 0
= 1 2835
add0 2564
law 2837
refl 2830
law 2839
subst 2836 2830 2564 2838 2840
subst 2570 2564 2830 2841 2579
mul0 171
law 2843
subst 2834 0 2830 2842 2844
mp 2831 2832 2845
* 154 6
= 2847 1
+ 58 6
+ 345 154
= 2850 1
+ 60 6
+ 69 5
+ 2853 154
= 2854 1
+ 60 5
s 2856
+ 2853 17
s 2858
= 2859 1
+ 2603 1
s 2861
+ 2605 5
s 2863
= 2864 1
+ 2603 171
+ 2605 6
= 2867 1691
refl 2866
law 2869
subst 2868 2603 2558 2614 2870
= 1 2867
addS 2603 1
law 2873
subst 2872 2866 2862 2874 2870
subst 2865 2866 2825 2871 2875
= 2859 171
+ 2853 1
+ 2619 5
= 2878 2879
+ 2592 5
+ 2881 1
+ 2740 5
= 2882 2883
all 2884
spec 29 59 392
spec 2885 1 2886
spec 2880 5 2887
refl 2857
law 2889
subst 2877 2856 2861 2888 2890
subst 2860 2862 2825 2876 2891
addS 60 5
law 2893
subst 2855 2857 2825 2892 2894
= 2850 1695
refl 2849
law 2897
subst 2896 58 60 392 2898
subst 2851 2852 2825 2895 2899
mulS 6 1
law 2901
subst 2848 2849 2825 2900 2902
intro 2903
gen 2904
mp 2828 2846 2905
gen 2906
mp 63 2823 2907
intro 2908
* 51 171
= 2910 171
imp 56 2911
all 2912
* 51 0
= 2914 0
ind 56
mul0 51
law 2917
mp 2915 2916 2918
* 51 6
= 2920 1
+ 55 51
+ 326 51
= 2923 1
+ 55 0
s 2925
+ 326 0
s 2927
= 2928 1
s 55
= 327 171
refl 2930
law 2932
subst 2931 55 1 392 2933
= 2928 171
add0 55
law 2936
refl 2926
law 2938
subst 2935 2925 55 2937 2939
subst 2929 2930 171 2934 2940
addS 55 0
law 2942
subst 2924 2926 171 2941 2943
mulS 51 1
law 2945
subst 2921 2922 171 2944 2946
intro 2947
gen 2948
mp 2913 2919 2949
mp 57 2909 2950
intro 2951
* 5 51
= 2953 1
+ 2564 1
+ 2571 5
= 2956 1
= 2956 13
refl 2955
law 2959
subst 2958 2564 0 2576 2960
subst 2957 2 1 2544 2961
mulS 1 0
law 2963
subst 2954 2955 1 2962 2964
gen 2965
mp 54 2952 2966
intro 2967
* 0 171
= 2969 0
imp 49 2970
all 2971
* 0 0
= 2973 0
ind 49
mul0 0
law 2976
mp 2974 2975 2977
* 0 6
= 2979 1
+ 48 0
+ 2794 0
= 2982 1
add0 48
law 2984
subst 2983 48 0 392 2985
mulS 0 1
law 2987
subst 2980 2981 0 2986 2988
intro 2989
gen 2990
mp 2972 2978 2991
mp 50 2968 2992
intro 2993
= 108 25
imp 2995 751
= 123 8
= 122 5
imp 2997 2998
all 2999
spec 40 17 392
spec 3000 5 3001
spec 2996 1 3002
= 130 1
= 1807 1
spec 14 5 1452
subst 3005 13 8 3006 392
subst 3004 42 8 3007 1850
mp 36 3003 3008
intro 3009
gen 3010
gen 3011
gen 3012
mp 47 2994 3013
intro 3014
+ 17 171
= 3016 1689
imp 3017 37
imp 38 3018
all 3019
= 1459 1457
imp 3021 99
ind 38
subst 2534 1457 1 1463 392
subst 575 1459 1 3024 1712
intro 3025
mp 3022 3023 3026
= 1802 9
inj 25 8
law 3029
+ 107 6
= 3031 1
subst 3032 1689 9 2775 392
= 1 3031
addS 17 1
law 3035
refl 3016
law 3037
subst 3034 3016 1802 3036 3038
subst 1805 3016 9 3033 3039
mp 3028 3030 3040
mp 36 392 3041
intro 3042
intro 3043
gen 3044
mp 3020 3027 3045
gen 3046
gen 3047
mp 41 3015 3048
intro 3049
+ 107 18
= 3051 1
+ 2649 5
= 3053 1
+ 2342 1
+ 17 107
+ 3056 1
+ 17 108
= 3057 3058
spec 2320 17 2321
spec 3059 1 3060
= 3053 13
spec 1818 5 1819
refl 19
law 3064
subst 3062 18 2342 3063 3065
subst 3054 3055 31 3061 3066
= 1 3053
+ 2649 1
+ 107 25
= 3069 3070
= 2458 2363
all 3072
spec 23 17 392
spec 3073 5 3074
spec 3071 1 3075
subst 3068 19 20 3076 3065
subst 3052 19 31 3067 3077
gen 3078
gen 3079
gen 3080
mp 35 3050 3081
intro 3082
+ 17 13
+ 130 17
= 1 3085
spec 3073 1 3074
spec 2319 5 3087
refl 26
law 3089
subst 3086 26 3084 3088 3090
= 3051 108
refl 20
law 3093
subst 3092 8 13 1723 3094
subst 3052 3084 26 3091 3095
subst 3054 20 26 3096 3076
gen 3097
gen 3098
gen 3099
mp 30 3083 3100
intro 3101
+ 18 171
+ 17 1689
= 3103 3104
imp 21 3105
all 3106
+ 8 0
+ 5 1457
= 3108 3109
ind 21
+ 18 0
= 3112 1
= 18 25
= 1 1459
refl 1457
law 3116
subst 3115 1457 1 1463 3117
refl 8
law 3119
subst 3114 1 1457 3118 3120
add0 8
law 3122
subst 3113 8 3109 3121 3123
mp 3110 3111 3124
+ 2649 6
= 3126 1
s 19
s 3053
= 3129 1
s 20
s 3051
= 3132 1
+ 17 9
+ 107 2725
= 3135 108
= 1 1703
subst 3137 1689 9 2775 1771
refl 3134
law 3139
subst 3136 9 1689 3138 3140
= 1 3135
addS 17 8
law 3143
subst 3142 3134 3131 3144 3140
subst 3133 3134 3104 3141 3145
= 3129 171
refl 3128
law 3148
subst 3147 19 20 392 3149
subst 3130 3131 3104 3146 3150
addS 18 1
law 3152
subst 3127 3128 3104 3151 3153
intro 3154
gen 3155
mp 3107 3125 3156
gen 3157
gen 3158
mp 24 3102 3159
intro 3160
+ 171 5
= 1689 3162
imp 14 3163
all 3164
= 1457 2
ind 14
+ 0 5
= 1 3168
refl 2
law 3170
subst 3169 2 1 2544 3171
subst 2532 1 2 3172 1463
mp 3166 3167 3173
= 2725 1
s 13
+ 6 17
= 1 3177
spec 11 1 392
spec 10 5 3179
refl 3162
law 3181
subst 3178 3162 3176 3180 3182
= 2725 171
refl 9
law 3185
subst 3184 8 13 392 3186
subst 3175 3176 3162 3183 3187
subst 1704 9 3162 3188 2775
intro 3189
gen 3190
mp 3165 3174 3191
gen 3192
mp 16 3161 3193
intro 3194
+ 6 171
s 1689
= 3196 3197
imp 10 3198
all 3199
+ 171 0
= 3201 1458
ind 10
+ 6 0
= 3204 1
subst 1653 1 1457 3118 1678
add0 171
law 3207
subst 3205 171 1458 3206 3208
mp 3202 3203 3209
+ 154 6
= 3211 1
s 7
s 1705
= 3214 1
s 9
s 2725
= 3217 171
refl 3216
law 3219
subst 3218 9 1689 3138 3220
= 3214 171
refl 3213
law 3223
subst 3222 7 9 392 3224
subst 3215 3216 3197 3221 3225
addS 6 1
law 3227
subst 3212 3213 3197 3226 3228
intro 3229
gen 3230
mp 3200 3210 3231
gen 3232
mp 12 3195 3233
intro 3234
+ 0 171
= 3236 171
imp 3 3237
all 3238
+ 0 0
= 3240 0
ind 3
add0 0
law 3243
mp 3241 3242 3244
+ 0 6
= 3246 1
s 2
s 3168
= 3249 171
refl 3248
law 3251
subst 3250 2 1 392 3252
addS 0 1
law 3254
subst 3247 3248 171 3253 3255
intro 3256
gen 3257
mp 3239 3245 3258
mp 4 3235 3259"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = 0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ ((Nat.succ n3) * n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + ((Nat.succ n3) * n4))) → False)) → False) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = (Nat.succ 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = 0)) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ ((Nat.succ n3) * n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + ((Nat.succ n3) * n4))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + n0)))))))) → (n0 = (Nat.succ 0)))) :=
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
