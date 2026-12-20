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
v n4
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 1 11
s 12
= 4 13
imp 14 7
all 15
imp 16 7
v n2
* 3 13
+ 19 1
= 18 20
imp 21 7
all 22
imp 23 7
imp 24 7
imp 17 25
imp 26 7
s 18
+ 28 3
v n8
= 29 30
imp 31 7
all 32
imp 33 7
s 11
+ 35 3
v n3
* 28 37
s 38
= 36 39
imp 40 7
all 41
imp 42 7
* 3 39
+ 44 11
= 5 45
imp 46 7
all 47
imp 48 7
imp 49 7
imp 43 50
imp 51 7
* 28 11
s 53
+ 54 3
s 28
* 56 37
s 57
= 55 58
imp 59 7
all 60
imp 61 7
* 3 58
+ 63 53
= 5 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 62 69
imp 70 7
imp 52 71
imp 34 72
all 73
all 74
s 5
+ 76 3
v n6
s 78
* 79 11
s 80
= 77 81
imp 82 7
all 83
imp 84 7
* 3 81
+ 86 5
= 18 87
imp 88 7
all 89
imp 90 7
imp 91 7
imp 85 92
imp 93 7
imp 94 7
imp 75 95
imp 96 7
imp 97 7
imp 27 98
imp 99 7
imp 100 7
all 101
imp 102 7
imp 103 7
all 104
imp 105 7
v n7
= 29 107
imp 108 7
all 109
imp 110 7
imp 111 72
all 112
all 113
s 37
+ 115 3
v n5
s 117
* 118 11
s 119
= 116 120
imp 121 7
all 122
imp 123 7
* 3 120
+ 125 37
= 18 126
imp 127 7
all 128
imp 129 7
imp 130 7
imp 124 131
imp 132 7
imp 133 7
imp 114 134
imp 135 7
imp 136 7
imp 27 137
imp 138 7
imp 139 7
all 140
imp 141 7
imp 142 7
all 143
imp 144 7
= 11 3
= 37 18
imp 146 147
imp 145 148
imp 106 149
imp 10 150
all 151
all 152
all 153
all 154"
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
= 7 17
imp 221 89
all 222
imp 223 89
imp 205 224
all 225
all 226
imp 191 89
imp 228 209
all 229
all 230
s 132
+ 232 1
= 233 117
imp 234 89
all 235
imp 236 89
+ 51 1
= 238 17
imp 239 89
all 240
imp 241 89
s 151
+ 243 1
= 244 153
imp 245 89
all 246
imp 247 89
imp 113 248
imp 242 249
imp 237 250
all 251
all 252
all 253
all 254
v n5
s 256
= 233 257
imp 258 89
all 259
imp 260 89
* 232 5
+ 262 117
= 263 256
* 232 1
+ 265 17
= 266 256
imp 267 209
imp 264 268
imp 261 269
all 270
all 271
all 272
all 273
all 274
all 275
s 117
= 174 277
imp 278 89
all 279
imp 280 89
* 277 1
+ 282 17
= 283 132
imp 284 89
all 285
imp 286 89
imp 287 89
imp 281 288
imp 289 89
= 7 277
imp 291 89
all 292
imp 293 89
+ 282 5
= 295 132
imp 296 89
all 297
imp 298 89
imp 299 89
imp 294 300
imp 301 89
imp 302 109
imp 290 303
all 304
all 305
all 306
all 307
* 173 117
s 309
= 7 310
imp 311 89
all 312
imp 313 89
* 1 310
+ 315 5
= 132 316
imp 317 89
all 318
imp 319 89
imp 320 89
imp 314 321
imp 322 89
* 310 1
+ 324 5
= 325 132
imp 326 89
all 327
imp 328 89
imp 329 89
imp 314 330
imp 331 89
imp 323 332
all 333
all 334
all 335
all 336
* 277 132
s 338
= 174 339
imp 340 89
all 341
imp 342 89
* 1 339
+ 344 17
= 256 345
imp 346 89
all 347
imp 348 89
imp 349 89
imp 343 350
imp 351 89
= 7 339
imp 353 89
all 354
imp 355 89
+ 344 5
= 256 357
imp 358 89
all 359
imp 360 89
imp 361 89
imp 356 362
imp 363 89
imp 364 109
imp 352 365
all 366
all 367
all 368
all 369
all 370
s 51
+ 372 1
* 51 5
s 374
= 373 375
imp 376 89
all 377
imp 378 89
* 1 375
+ 380 51
= 17 381
imp 382 89
all 383
imp 384 89
imp 385 89
imp 379 386
imp 387 89
= 174 0
imp 389 89
all 390
imp 391 89
* 173 5
s 393
+ 394 1
s 173
* 396 117
s 397
= 395 398
imp 399 89
all 400
imp 401 89
* 1 398
+ 403 393
= 132 404
imp 405 89
all 406
imp 407 89
imp 408 89
imp 402 409
imp 410 89
imp 323 411
imp 392 412
all 413
all 414
+ 277 1
= 416 375
imp 417 89
all 418
imp 419 89
+ 380 117
= 17 421
imp 422 89
all 423
imp 424 89
imp 425 89
imp 420 426
imp 427 89
imp 428 89
imp 415 429
imp 430 89
imp 431 89
imp 388 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
= 1 51
imp 440 441
all 442
= 238 6
imp 444 89
all 445
imp 446 89
all 447
= 295 17
imp 449 89
all 450
imp 451 89
imp 452 89
imp 294 453
imp 454 89
imp 455 89
all 456
imp 457 89
all 458
all 459
imp 332 323
all 461
all 462
all 463
all 464
imp 323 89
all 466
imp 467 89
all 468
all 469
all 470
v n6
s 472
= 174 473
imp 474 89
all 475
imp 476 89
imp 477 412
all 478
all 479
s 232
* 481 5
s 482
= 416 483
imp 484 89
all 485
imp 486 89
* 1 483
+ 488 117
= 17 489
imp 490 89
all 491
imp 492 89
imp 493 89
imp 487 494
imp 495 89
imp 496 89
imp 480 497
imp 498 89
imp 499 89
imp 388 500
imp 501 89
imp 502 89
all 503
imp 504 89
imp 505 89
all 506
imp 507 89
v n7
= 174 509
imp 510 89
all 511
imp 512 89
imp 513 412
all 514
all 515
* 257 5
s 517
= 416 518
imp 519 89
all 520
imp 521 89
* 1 518
+ 523 117
= 17 524
imp 525 89
all 526
imp 527 89
imp 528 89
imp 522 529
imp 530 89
imp 531 89
imp 516 532
imp 533 89
imp 534 89
imp 388 535
imp 536 89
imp 537 89
all 538
imp 539 89
imp 540 89
all 541
imp 542 89
* 173 1
= 5 544
imp 545 89
imp 543 546
imp 547 89
imp 548 89
all 549
imp 550 89
imp 508 551
all 552
all 553
= 238 5
imp 555 89
all 556
imp 557 89
= 238 69
imp 559 89
all 560
imp 561 89
imp 558 562
imp 242 563
all 564
all 565
= 174 472
imp 567 89
all 568
imp 569 89
imp 570 412
all 571
all 572
s 262
= 416 574
imp 575 89
all 576
imp 577 89
* 1 574
+ 579 117
= 17 580
imp 581 89
all 582
imp 583 89
imp 584 89
imp 578 585
imp 586 89
imp 587 89
imp 573 588
imp 589 89
imp 590 89
imp 388 591
imp 592 89
imp 593 89
all 594
imp 595 89
imp 596 89
all 597
imp 598 89
imp 599 558
all 600
all 601
= 25 69
imp 603 89
all 604
imp 605 89
imp 558 606
all 607
all 608
= 70 5
imp 610 89
all 611
imp 612 89
imp 197 113
imp 613 614
all 615
all 616
imp 109 613
all 618
all 619
= 233 518
imp 621 89
all 622
imp 623 89
+ 523 132
= 17 625
imp 626 89
all 627
imp 628 89
imp 629 89
imp 624 630
imp 631 89
imp 632 89
imp 516 633
imp 634 89
imp 635 89
imp 388 636
imp 637 89
imp 638 89
all 639
imp 640 89
imp 641 89
all 642
imp 643 89
imp 543 109
imp 644 645
all 646
all 647
all 648
* 117 1
= 650 17
imp 651 89
all 652
imp 653 89
= 650 69
imp 655 89
all 656
imp 657 89
imp 654 658
all 659
all 660
all 661
v n8
+ 663 472
= 174 664
imp 665 89
all 666
imp 667 89
imp 668 412
all 669
all 670
+ 472 132
s 672
* 673 5
s 674
= 416 675
imp 676 89
all 677
imp 678 89
* 1 675
+ 680 117
= 17 681
imp 682 89
all 683
imp 684 89
imp 685 89
imp 679 686
imp 687 89
imp 688 89
imp 671 689
imp 690 89
imp 691 89
imp 388 692
imp 693 89
imp 694 89
all 695
imp 696 89
imp 697 89
all 698
imp 699 89
= 650 5
imp 701 89
all 702
imp 703 89
imp 700 704
all 705
all 706
imp 599 707
all 708
all 709
= 174 663
imp 711 89
all 712
imp 713 89
imp 714 412
all 715
all 716
* 473 5
s 718
= 233 719
imp 720 89
all 721
imp 722 89
* 1 719
+ 724 132
= 17 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 723 730
imp 731 89
imp 732 89
imp 717 733
imp 734 89
imp 735 89
imp 388 736
imp 737 89
imp 738 89
all 739
imp 740 89
imp 741 89
all 742
imp 743 89
imp 543 613
imp 744 745
all 746
all 747
imp 113 748
all 749
all 750
imp 543 113
imp 744 752
all 753
all 754
imp 113 755
all 756
all 757
imp 178 113
all 759
all 760
= 8 117
imp 762 89
all 763
imp 764 89
= 59 17
imp 766 89
all 767
imp 768 89
imp 765 769
imp 558 770
all 771
imp 126 89
imp 772 773
imp 774 89
imp 775 89
imp 558 776
imp 777 89
imp 778 89
all 779
imp 780 89
all 781
all 782
imp 558 202
all 784
* 5 5
* 5 786
s 787
= 58 788
imp 789 89
all 790
imp 791 89
imp 558 792
all 793
* 117 17
* 795 59
* 153 70
= 796 797
all 798
all 799
all 800
all 801
= 238 132
imp 803 89
all 804
imp 805 89
= 8 132
imp 807 89
all 808
imp 809 89
= 59 256
imp 811 89
all 812
imp 813 89
imp 810 814
imp 558 815
all 816
= 25 117
imp 818 89
all 819
imp 820 89
* 173 256
s 822
* 823 5
* 277 256
s 825
* 826 1
s 827
= 824 828
imp 829 89
all 830
imp 831 89
imp 832 89
all 833
imp 834 89
imp 224 835
imp 821 836
imp 817 837
imp 806 838
all 839
all 840
all 841
all 842
s 70
* 5 844
+ 845 1
* 17 846
s 847
s 69
* 849 844
= 848 850
all 851
all 852
all 853
= 59 117
imp 855 89
all 856
imp 857 89
imp 209 858
imp 558 859
all 860
= 7 117
imp 862 89
all 863
imp 864 89
* 6 132
s 866
* 867 1
* 339 17
s 869
= 868 870
imp 871 89
all 872
imp 873 89
imp 865 874
all 875
imp 876 89
all 877
imp 878 89
imp 861 879
imp 242 880
all 881
all 882
s 282
+ 795 5
* 884 885
+ 17 886
* 1 885
+ 888 17
* 889 277
+ 890 5
= 887 891
all 892
all 893
all 894
all 895
* 339 1
= 897 5
imp 898 89
all 899
imp 900 89
+ 256 5
= 902 345
imp 903 89
all 904
imp 905 89
imp 906 89
imp 343 907
imp 908 89
imp 901 909
imp 352 910
all 911
all 912
all 913
all 914
all 915
= 238 117
imp 917 89
all 918
imp 919 89
= 59 132
imp 921 89
all 922
imp 923 89
imp 765 924
imp 558 925
all 926
= 5 345
imp 928 89
all 929
imp 930 89
imp 931 89
imp 343 932
imp 933 89
= 174 256
imp 935 89
all 936
imp 937 89
* 173 472
s 939
= 7 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 5
= 509 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
= 117 946
imp 954 89
all 955
imp 956 89
imp 957 89
imp 944 958
imp 959 89
imp 953 960
imp 938 961
all 962
all 963
imp 964 89
imp 934 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 765 970
imp 927 971
imp 920 972
all 973
all 974
all 975
all 976
imp 323 810
all 978
all 979
all 980
all 981
= 133 5
imp 983 89
all 984
imp 985 89
* 173 132
s 987
= 7 988
imp 989 89
all 990
imp 991 89
* 1 988
+ 993 5
= 117 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 992 999
imp 1000 89
imp 953 1001
imp 938 1002
all 1003
all 1004
imp 1005 89
all 1006
imp 1007 89
imp 986 1008
imp 772 1009
imp 558 1010
all 1011
all 1012
all 1013
all 1014
* 173 509
s 1016
= 7 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 5
= 663 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 323
imp 570 1031
all 1032
all 1033
imp 1034 89
imp 587 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
all 1043
all 1044
all 1045
all 1046
* 173 663
s 1048
= 7 1049
imp 1050 89
all 1051
imp 1052 89
v n9
* 1 1049
+ 1055 5
= 1054 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1053 1061
imp 1062 89
imp 1063 953
imp 938 1064
all 1065
all 1066
= 174 117
imp 1068 89
all 1069
imp 1070 89
= 256 994
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 992 1076
imp 1077 89
imp 1078 953
imp 1071 1079
imp 1067 1080
all 1081
all 1082
all 1083
all 1084
all 1085
all 1086
all 1087
* 232 117
s 1089
+ 1090 1
= 1091 483
imp 1092 89
all 1093
imp 1094 89
+ 488 1089
= 17 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
imp 1095 1101
imp 1102 89
imp 1103 89
imp 480 1104
imp 1105 89
imp 1106 89
imp 388 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 599 1115
all 1116
all 1117
= 416 719
imp 1119 89
all 1120
imp 1121 89
+ 724 117
= 17 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 1122 1128
imp 1129 89
imp 1130 89
imp 717 1131
imp 1132 89
imp 1133 89
imp 388 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
imp 1142 191
imp 644 1143
all 1144
all 1145
imp 224 1146
imp 558 1147
all 1148
all 1149
imp 388 89
imp 415 1151
imp 1152 89
imp 1153 89
imp 388 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
= 174 51
imp 1163 89
all 1164
imp 1165 89
imp 1166 412
all 1167
all 1168
* 372 5
s 1170
= 373 1171
imp 1172 89
all 1173
imp 1174 89
* 1 1171
+ 1176 51
= 17 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1175 1182
imp 1183 89
imp 1184 89
imp 1169 1185
imp 1186 89
imp 1187 89
imp 388 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
= 118 132
imp 1197 89
all 1198
imp 1199 89
+ 256 1
= 1201 5
imp 1202 89
all 1203
imp 1204 89
= 8 256
imp 1206 89
all 1207
imp 1208 89
= 132 1
imp 1209 1210
imp 1205 1211
hyp
spec 219 117 1213
spec 1212 17 1214
= 416 132
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
= 233 5
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
imp 1225 810
spec 230 17 1213
spec 1226 117 1227
= 1 5
spec 194 1 1213
spec 193 5 1230
= 174 1054
imp 1232 89
all 1233
imp 1234 89
imp 1235 412
all 1236
all 1237
s 509
* 1239 5
s 1240
= 416 1241
imp 1242 89
all 1243
imp 1244 89
* 1 1241
+ 1246 117
= 17 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1245 1252
imp 1253 89
imp 1254 89
imp 1238 1255
imp 1256 89
imp 1257 89
imp 388 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 191
imp 744 1267
= 233 1241
imp 1269 89
all 1270
imp 1271 89
+ 1246 132
= 17 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
imp 1238 1281
imp 1282 89
imp 1283 89
imp 388 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
v n10
= 174 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 412
all 1298
all 1299
s 663
* 1301 5
s 1302
= 416 1303
imp 1304 89
all 1305
imp 1306 89
* 1 1303
+ 1308 117
= 17 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 1307 1314
imp 1315 89
imp 1316 89
imp 1300 1317
imp 1318 89
imp 1319 89
imp 388 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1328 191
imp 1292 1329
all 1330
= 7 256
imp 1332 89
all 1333
imp 1334 89
v n11
= 174 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 412
all 1341
all 1342
s 1054
* 1344 5
s 1345
= 416 1346
imp 1347 89
all 1348
imp 1349 89
* 1 1346
+ 1351 117
= 17 1352
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
imp 1350 1357
imp 1358 89
imp 1359 89
imp 1343 1360
imp 1361 89
imp 1362 89
imp 388 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 191
imp 644 1372
all 1373
all 1374
imp 1335 1375
imp 558 1376
spec 1149 117 1213
spec 1377 17 1378
= 373 117
imp 1380 89
all 1381
imp 1382 89
= 238 372
imp 1384 89
all 1385
imp 1386 89
= 373 5
imp 1388 89
all 1389
imp 1390 89
imp 1391 558
imp 1387 1392
imp 113 558
imp 242 1394
all 1395
spec 130 51 1213
spec 1396 372 1397
spec 1393 17 1398
spec 107 51 1213
mp 1387 1399 1400
= 373 51
imp 1402 89
all 1403
imp 1404 89
spec 186 51 1213
= 8 51
imp 1407 89
all 1408
imp 1409 89
= 373 17
imp 1411 89
all 1412
imp 1413 89
imp 113 1391
imp 1414 1415
all 1416
spec 130 372 1213
spec 1417 1 1418
spec 1416 51 1419
imp 1266 1391
imp 1196 1421
= 233 1171
imp 1423 89
all 1424
imp 1425 89
+ 1176 132
= 17 1427
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
imp 1426 1432
imp 1433 89
imp 1434 89
imp 1169 1435
imp 1436 89
imp 1437 89
imp 388 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1446 1329
all 1447
= 373 132
imp 1449 89
all 1450
imp 1451 89
= 238 51
imp 1453 89
all 1454
imp 1455 89
spec 1377 51 1378
spec 447 0 1213
mp 1456 1457 1458
mp 1452 1459 1213
spec 1448 51 1460
spec 1422 5 1461
mp 1196 1462 1213
mp 744 1463 1213
subst 1391 5 1 1213 1464
mp 1391 1420 1465
= 416 1171
imp 1467 89
all 1468
imp 1469 89
+ 1176 117
= 17 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1470 1476
imp 1477 89
imp 1478 89
imp 1169 1479
imp 1480 89
imp 1481 89
imp 388 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1490 113
imp 744 1491
imp 1292 1491
all 1493
= 118 51
imp 1495 89
all 1496
imp 1497 89
= 233 1303
imp 1499 89
all 1500
imp 1501 89
+ 1308 132
= 17 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 1502 1508
imp 1509 89
imp 1510 89
imp 1300 1511
imp 1512 89
imp 1513 89
imp 388 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
imp 1522 752
all 1523
all 1524
imp 986 1525
spec 757 17 1213
spec 1526 51 1527
imp 1383 89
imp 1391 89
imp 1530 1410
spec 230 51 1213
spec 1531 17 1532
mp 1529 1533 1213
mp 1498 1528 1534
spec 1494 1 1535
spec 1492 51 1536
mp 543 1537 1213
mp 1196 1538 1213
mp 1410 1466 1539
mp 1405 1406 1540
intro 1541
dne 1542
mp 1383 1401 1543
mp 920 1379 1544
mp 1219 1545 1213
spec 1331 1 1546
spec 1268 5 1547
mp 543 1548 1213
mp 744 1549 1213
mp 224 1231 1550
= 1 17
refl 5
law 1553
subst 1552 5 1 1213 1554
mp 1229 1551 1555
intro 1556
mp 1220 1228 1557
mp 137 1215 1558
imp 237 89
+ 257 1
= 1561 5
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 1566 1209
spec 230 117 1213
spec 1567 17 1568
= 416 5
imp 1570 89
all 1571
imp 1572 89
= 17 1
imp 1574 89
imp 1573 1575
spec 194 5 1213
spec 1576 1 1577
= 1561 1241
imp 1579 89
all 1580
imp 1581 89
+ 1246 256
= 17 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1582 1588
imp 1589 89
imp 1590 89
imp 1238 1591
imp 1592 89
imp 1593 89
imp 388 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1142 1573
imp 1602 1603
imp 1522 1267
all 1605
= 7 132
imp 1607 89
all 1608
imp 1609 89
imp 644 1329
all 1611
all 1612
imp 1610 1613
imp 558 1614
spec 1149 17 1213
spec 1615 117 1616
spec 1393 117 1398
mp 1387 1618 1400
mp 1452 1619 1213
mp 806 1617 1620
mp 237 1621 1213
spec 1606 5 1622
spec 1604 1 1623
mp 744 1624 1213
mp 543 1625 1213
mp 191 1578 1626
mp 109 1627 1213
intro 1628
mp 1560 1569 1629
mp 1200 1559 1630
intro 1631
intro 1632
intro 1633
intro 1634
gen 1635
gen 1636
gen 1637
gen 1638
intro 1639
* 51 51
spec 56 51 1213
* 51 117
s 1643
+ 1644 1
= 1645 1171
imp 1646 89
all 1647
imp 1648 89
+ 1176 1643
= 17 1650
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
imp 1649 1655
imp 1656 89
imp 1657 89
imp 1169 1658
imp 1659 89
imp 1660 89
imp 388 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 440 1669
spec 1117 0 1213
spec 1670 51 1671
mp 1162 1672 1213
subst 1490 1641 51 1642 1673
mp 1196 1640 1674
intro 1675
= 51 381
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 379 1681
imp 1682 89
= 51 316
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 314 1688
imp 1689 89
= 51 404
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 402 1695
imp 1696 89
imp 1690 1697
imp 392 1698
all 1699
all 1700
imp 1683 89
imp 1701 1702
imp 1703 89
imp 1704 89
imp 1683 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
spec 1160 51 1213
s 1641
= 373 1712
imp 1713 89
all 1714
imp 1715 89
* 1 1712
+ 1717 51
= 51 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1716 1723
imp 1724 89
* 173 51
s 1726
= 7 1727
imp 1728 89
all 1729
imp 1730 89
* 1 1727
+ 1732 5
= 51 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 1731 1738
imp 1739 89
* 396 51
s 1741
= 395 1742
imp 1743 89
all 1744
imp 1745 89
* 1 1742
+ 1747 393
= 51 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1746 1753
imp 1754 89
imp 1740 1755
imp 392 1756
all 1757
all 1758
imp 1725 89
imp 1759 1760
imp 1761 89
imp 1762 89
imp 1725 1763
imp 1764 89
spec 1708 51 1213
+ 372 0
= 1767 1712
spec 1714 0 1213
= 1767 1
+ 51 51
= 1 1712
= 1712 1
= 1 1771
= 1771 1
+ 51 0
s 1776
= 1777 198
add0 51
law 1779
refl 1777
law 1781
subst 1778 1776 51 1780 1782
addS 51 0
law 1784
subst 1775 1777 372 1783 1785
refl 1771
law 1787
subst 1774 1771 372 1786 1788
= 1712 198
refl 1712
law 1791
subst 1790 1641 51 1642 1792
subst 1773 372 1771 1789 1793
subst 1772 1712 1771 1794 1792
+ 1771 0
add0 1771
law 1797
+ 1 0
= 1767 1799
refl 1767
law 1801
subst 1800 372 1771 1789 1802
subst 1770 1796 1771 1798 1803
subst 1770 1771 1712 1795 1804
mp 1768 1769 1805
intro 1806
mp 1716 1213 1807
* 0 1712
+ 1809 51
= 51 1810
spec 1720 0 1213
= 1 1810
= 1810 1
+ 0 51
spec 3 51 1213
+ 1 51
= 1810 1817
= 1809 1
* 0 1771
spec 49 1771 1213
= 1809 48
refl 1809
law 1823
subst 1822 1712 1771 1794 1824
subst 1819 1820 0 1821 1825
refl 1810
law 1827
subst 1818 1809 0 1826 1828
subst 1814 1815 51 1816 1829
subst 1813 1810 51 1830 1828
mp 1811 1812 1831
intro 1832
mp 1722 1808 1833
intro 1834
mp 1725 1213 1835
= 174 17
imp 1837 89
all 1838
imp 1839 89
spec 186 5 1213
= 2 17
imp 1842 89
all 1843
imp 1844 89
= 416 0
imp 1846 89
all 1847
imp 1848 89
imp 102 1573
imp 1849 1850
= 233 17
imp 1852 89
all 1853
imp 1854 89
imp 113 1224
imp 1855 1856
all 1857
spec 130 6 1213
spec 1858 0 1859
spec 1851 5 1860
mp 392 1861 1213
spec 102 5 1213
mp 1845 1862 1863
mp 1840 1841 1864
intro 1865
dne 1866
intro 1867
intro 1868
gen 1869
gen 1870
mp 1759 1213 1871
mp 1725 1872 1835
intro 1873
mp 1762 1836 1874
intro 1875
mp 1765 1766 1876
intro 1877
mp 1710 1711 1878
intro 1879
mp 1162 1676 1880
intro 1881
* 277 17
+ 1883 1
= 1884 5
imp 1885 89
all 1886
imp 1887 89
= 174 1883
imp 1889 89
all 1890
imp 1891 89
= 416 1089
imp 1893 89
all 1894
imp 1895 89
+ 1089 1
= 1897 5
imp 1898 89
all 1899
imp 1900 89
imp 1901 1573
imp 1896 1902
spec 1858 393 1859
spec 1903 1 1904
= 7 1089
imp 1906 89
all 1907
imp 1908 89
spec 56 5 1213
= 25 17
imp 1911 89
all 1912
imp 1913 89
= 373 277
imp 1915 89
all 1916
imp 1917 89
= 373 232
imp 1919 89
all 1920
imp 1921 89
= 1645 262
imp 1923 89
all 1924
imp 1925 89
imp 126 1926
imp 920 1927
imp 1922 1928
= 373 257
imp 1930 89
all 1931
imp 1932 89
* 51 17
s 1934
+ 1935 1
= 1936 517
imp 1937 89
all 1938
imp 1939 89
imp 113 1940
imp 242 1941
imp 1933 1942
all 1943
= 1936 153
imp 1945 89
all 1946
imp 1947 89
imp 113 1948
imp 242 1949
imp 1383 1950
all 1951
all 1952
spec 254 51 1213
spec 1953 173 1954
spec 1944 5 1955
spec 1929 5 1956
= 373 6
imp 1958 89
all 1959
imp 1960 89
imp 558 1961
spec 180 51 1213
spec 1962 17 1963
mp 920 1964 1213
mp 1918 1957 1965
imp 1142 558
spec 601 17 1213
spec 1967 5 1968
mp 644 1969 1213
mp 242 1966 1970
spec 97 5 1213
mp 1914 1971 1972
subst 1909 374 5 1910 1973
mp 1892 1905 1974
= 174 1239
imp 1976 89
all 1977
imp 1978 89
imp 1979 412
all 1980
all 1981
* 257 132
s 1983
+ 1984 1
s 257
* 1986 5
s 1987
= 1985 1988
imp 1989 89
all 1990
imp 1991 89
* 1 1988
+ 1993 1983
= 17 1994
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
imp 1992 1999
imp 2000 89
imp 2001 89
imp 1982 2002
imp 2003 89
imp 2004 89
imp 388 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
= 174 1301
imp 2014 89
all 2015
imp 2016 89
imp 2017 412
all 2018
all 2019
* 473 256
s 2021
+ 2022 1
s 473
* 2024 5
s 2025
= 2023 2026
imp 2027 89
all 2028
imp 2029 89
* 1 2026
+ 2031 2021
= 17 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 2030 2037
imp 2038 89
imp 2039 89
imp 2020 2040
imp 2041 89
imp 2042 89
imp 388 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 1266 1901
imp 2051 2052
= 174 1344
imp 2054 89
all 2055
imp 2056 89
imp 2057 412
all 2058
all 2059
s 1239
* 2061 5
s 2062
= 233 2063
imp 2064 89
all 2065
imp 2066 89
* 1 2063
+ 2068 132
= 17 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2067 2074
imp 2075 89
imp 2076 89
imp 2060 2077
imp 2078 89
imp 2079 89
imp 388 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 1328 113
imp 2088 2089
all 2090
s 1293
= 174 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 412
all 2097
all 2098
s 1301
* 2100 5
s 2101
= 233 2102
imp 2103 89
all 2104
imp 2105 89
* 1 2102
+ 2107 132
= 17 2108
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
imp 2106 2113
imp 2114 89
imp 2115 89
imp 2099 2116
imp 2117 89
imp 2118 89
imp 388 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 752
all 2128
all 2129
imp 1224 2130
spec 757 173 1213
spec 2131 117 2132
mp 1219 2133 1213
spec 2091 393 2134
spec 2053 1 2135
* 473 117
s 2137
+ 2138 1
= 2139 2026
imp 2140 89
all 2141
imp 2142 89
+ 2031 2137
= 17 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2143 2149
imp 2150 89
imp 2151 89
imp 2020 2152
imp 2153 89
imp 2154 89
imp 388 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 1142 2163
spec 1117 17 1213
spec 2164 5 2165
mp 644 2166 1213
mp 2013 2136 2167
mp 1142 2168 1213
mp 1888 1975 2169
intro 2170
intro 2171
gen 2172
gen 2173
intro 2174
intro 2175
gen 2176
gen 2177
mp 1150 1882 2178
intro 2179
= 7 823
imp 2181 89
all 2182
imp 2183 89
* 1 823
+ 2185 5
= 472 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 2184 2191
imp 2192 89
imp 2193 323
imp 2017 2194
all 2195
all 2196
imp 2197 89
imp 2039 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
= 416 2063
imp 2206 89
all 2207
imp 2208 89
+ 2068 117
= 17 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2209 2215
imp 2216 89
imp 953 323
imp 2057 2218
all 2219
all 2220
imp 2221 89
imp 2217 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
= 1054 1023
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 1021 2235
imp 2236 89
imp 2237 323
imp 570 2238
all 2239
all 2240
imp 2241 89
imp 587 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
all 2250
all 2251
spec 1046 5 1213
spec 2252 1 2253
spec 1044 277 2254
spec 2230 1883 2255
* 1239 472
s 2257
+ 2258 1
= 2259 2063
imp 2260 89
all 2261
imp 2262 89
+ 2068 2257
= 17 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 2263 2269
imp 2270 89
imp 2271 89
imp 2060 2272
imp 2273 89
imp 2274 89
imp 388 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
* 1301 509
s 2284
+ 2285 1
= 2286 2102
imp 2287 89
all 2288
imp 2289 89
+ 2107 2284
= 17 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 2290 2296
imp 2297 89
imp 2298 89
imp 2099 2299
imp 2300 89
imp 2301 89
imp 388 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
= 117 381
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
imp 379 2315
imp 2316 89
= 256 316
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
imp 314 2322
imp 2323 89
= 256 404
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 402 2329
imp 2330 89
imp 2324 2331
imp 2057 2332
all 2333
all 2334
= 117 2264
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 2263 2340
imp 2341 89
imp 2342 89
imp 2335 2343
imp 2344 89
imp 2345 89
imp 2317 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
spec 2308 5 1213
spec 2349 1 1213
= 373 1644
imp 2354 89
all 2355
imp 2356 89
* 1 1644
+ 2358 51
= 132 2359
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 2357 2364
imp 2365 89
= 238 473
imp 2367 89
all 2368
imp 2369 89
= 238 1239
imp 2371 89
all 2372
imp 2373 89
* 51 132
s 2375
= 7 2376
imp 2377 89
all 2378
imp 2379 89
* 1 2376
+ 2381 5
= 256 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2380 2387
imp 2388 89
= 7 1935
imp 2390 89
all 2391
imp 2392 89
* 1 1935
+ 2394 5
= 117 2395
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
imp 2393 2400
imp 2401 89
imp 2389 2402
imp 2374 2403
spec 2196 0 1213
spec 2404 51 2405
spec 447 256 1213
mp 2370 2406 2407
mp 2366 2408 1213
mp 388 1213 2409
= 5 509
imp 2411 89
* 396 256
s 2413
= 395 2414
imp 2415 89
all 2416
imp 2417 89
* 1 2414
+ 2419 393
= 472 2420
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 2418 2425
imp 2426 89
+ 396 1
= 2428 1301
imp 2429 89
all 2430
imp 2431 89
s 277
+ 2433 1
= 2434 1344
imp 2435 89
all 2436
imp 2437 89
* 2433 472
s 2439
= 7 2440
imp 2441 89
all 2442
imp 2443 89
* 1 2440
+ 2445 5
= 509 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 2444 2451
imp 2452 89
* 2433 132
s 2454
= 7 2455
imp 2456 89
all 2457
imp 2458 89
* 1 2455
+ 2460 5
= 256 2461
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
imp 2459 2466
imp 2467 89
imp 2453 2468
imp 2438 2469
imp 1030 2193
imp 2096 2471
all 2472
spec 2473 6 1213
spec 2470 58 2474
= 2434 6
imp 2476 89
all 2477
imp 2478 89
imp 1573 2479
spec 180 6 1213
spec 2480 509 2481
mp 714 2482 1213
mp 2432 2475 2483
= 416 1054
imp 2485 89
all 2486
imp 2487 89
* 277 472
s 2489
= 7 2490
imp 2491 89
all 2492
imp 2493 89
* 1 2490
+ 2495 5
= 509 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2494 2501
imp 2502 89
* 277 5
s 2504
+ 2505 1
= 2506 2440
imp 2507 89
all 2508
imp 2509 89
+ 2445 2504
= 509 2511
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
imp 2510 2516
imp 2517 89
imp 2503 2518
imp 2488 2519
* 396 509
s 2521
= 395 2522
imp 2523 89
all 2524
imp 2525 89
* 1 2522
+ 2527 393
= 663 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2526 2533
imp 2534 89
imp 1030 2535
imp 1297 2536
all 2537
spec 2538 5 1213
spec 2520 1 2539
mp 714 2540 1213
all 2473
s 1336
= 174 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 1064
all 2548
all 2549
= 416 1344
imp 2551 89
all 2552
imp 2553 89
imp 364 2503
imp 2554 2555
imp 2550 2556
v n12
s 2558
= 174 2559
imp 2560 89
all 2561
imp 2562 89
* 173 1054
s 2564
= 7 2565
imp 2566 89
all 2567
imp 2568 89
* 1 2565
+ 2570 5
= 1293 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2569 2576
imp 2577 89
imp 2578 1030
imp 2563 2579
all 2580
all 2581
imp 2193 1030
imp 2096 2583
imp 2582 2584
all 2585
* 173 1293
s 2587
= 7 2588
imp 2589 89
all 2590
imp 2591 89
* 1 2588
+ 2593 5
= 1336 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2592 2599
imp 2600 89
imp 2601 1063
imp 938 2602
all 2603
all 2604
imp 953 1063
imp 1071 2606
imp 2605 2607
all 2608
all 2609
* 173 1336
s 2611
= 7 2612
imp 2613 89
all 2614
imp 2615 89
* 1 2612
+ 2617 5
= 2558 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2616 2623
imp 2624 89
= 1293 946
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 944 2630
imp 2631 89
imp 2625 2632
imp 938 2633
all 2634
all 2635
= 663 994
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 992 2641
imp 2642 89
imp 2643 2578
imp 1071 2644
imp 2636 2645
all 2646
all 2647
all 2648
* 173 2558
s 2650
= 7 2651
imp 2652 89
all 2653
imp 2654 89
v n13
* 1 2651
+ 2657 5
= 2656 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2655 2663
imp 2664 89
imp 2665 953
imp 938 2666
all 2667
all 2668
imp 1078 2601
imp 1071 2670
imp 2669 2671
all 2672
all 2673
all 2674
all 2675
v n14
= 2677 1056
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 1053 2682
imp 2683 89
imp 2684 953
imp 938 2685
all 2686
all 2687
= 2558 946
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 944 2693
imp 2694 89
imp 1078 2695
imp 1071 2696
imp 2688 2697
all 2698
all 2699
all 2700
all 2701
all 2702
spec 1087 256 1213
spec 2703 132 2704
spec 2676 117 2705
spec 2649 17 2706
spec 2610 1239 2707
spec 2586 5 2708
spec 2557 1 2709
mp 2542 2710 1213
mp 2017 2711 1213
mp 323 2712 1213
mp 2193 2541 2713
mp 2427 2484 2714
intro 2715
= 25 663
imp 2717 89
all 2718
imp 2719 89
imp 1575 1573
imp 126 2721
spec 215 5 1213
spec 2722 509 2723
= 416 6
imp 2725 89
all 2726
imp 2727 89
imp 2728 126
spec 760 5 1213
spec 2729 509 2730
mp 2017 2731 1213
mp 2720 2724 2732
mp 2412 2733 1213
mp 714 2716 2734
mp 411 1213 2735
intro 2736
* 6 17
s 2738
+ 2739 1
s 6
* 2741 132
s 2742
= 2740 2743
imp 2744 89
all 2745
imp 2746 89
* 1 2743
+ 2748 2738
= 256 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2747 2754
imp 2755 89
subst 1552 5 509 1213 1554
+ 1346 1
s 1344
* 2759 132
s 2760
= 2758 2761
imp 2762 89
all 2763
imp 2764 89
* 1 2761
+ 2766 1345
= 256 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2765 2772
imp 2773 89
* 1301 117
s 2775
= 7 2776
imp 2777 89
all 2778
imp 2779 89
* 1 2776
+ 2781 5
= 132 2782
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 2780 2787
imp 2788 89
+ 1239 1
= 2790 2776
imp 2791 89
all 2792
imp 2793 89
+ 2781 509
= 132 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2794 2800
imp 2801 89
+ 1301 1
* 1344 132
s 2804
= 2803 2805
imp 2806 89
all 2807
imp 2808 89
* 1 2805
+ 2810 663
= 256 2811
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
imp 2809 2816
imp 2817 89
= 7 2805
imp 2819 89
all 2820
imp 2821 89
+ 2810 5
= 256 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2822 2828
imp 2829 89
= 509 1
imp 2830 2831
imp 2818 2832
* 2092 256
s 2834
= 174 2835
imp 2836 89
all 2837
imp 2838 89
* 1 2835
+ 2840 17
= 472 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2839 2846
imp 2847 89
= 7 2835
imp 2849 89
all 2850
imp 2851 89
+ 2840 5
= 472 2853
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 2852 2858
imp 2859 89
imp 2860 109
imp 2848 2861
all 2862
= 174 2490
imp 2864 89
all 2865
imp 2866 89
+ 2495 17
= 509 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2867 2873
imp 2874 89
imp 2503 109
imp 2875 2876
all 2877
all 2878
= 663 345
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 343 2884
imp 2885 89
= 663 357
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
imp 356 2891
imp 2892 89
imp 2893 109
imp 2886 2894
all 2895
all 2896
all 2897
spec 370 117 1213
spec 2898 17 2899
spec 2879 509 2900
spec 2863 472 2901
spec 2833 1 2902
* 1301 256
s 2904
= 2790 2905
imp 2906 89
all 2907
imp 2908 89
* 1 2905
+ 2910 509
= 472 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 2909 2916
imp 2917 89
= 2803 1301
imp 2919 89
all 2920
imp 2921 89
+ 1344 1
= 2923 1344
imp 2924 89
all 2925
imp 2926 89
* 1344 472
s 2928
= 7 2929
imp 2930 89
all 2931
imp 2932 89
* 1 2929
+ 2934 5
= 509 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2933 2940
imp 2941 89
imp 2942 2830
imp 2927 2943
spec 2473 509 1213
spec 2944 472 2945
spec 97 1239 1213
mp 2922 2946 2947
mp 2918 2948 1213
mp 2802 2903 2949
= 174 867
imp 2951 89
all 2952
imp 2953 89
* 1 867
+ 2955 17
= 256 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
imp 2954 2961
imp 2962 89
subst 2963 5 509 1213 1213
mp 2789 2950 2964
subst 2774 472 1 2965 1213
subst 2756 509 5 2757 2966
mp 411 1213 2967
intro 2968
mp 2412 2737 2969
intro 2970
dne 2971
intro 2972
intro 2973
gen 2974
gen 2975
mp 2020 1213 2976
mp 2039 2977 1213
intro 2978
mp 2042 2410 2979
intro 2980
mp 2045 2353 2981
intro 2982
mp 2351 2352 2983
intro 2984
intro 2985
mp 2197 1213 1213
intro 2987
intro 2988
mp 2199 1213 2989
intro 2990
dne 2991
mp 2197 2986 2992
intro 2993
mp 2039 1213 1213
intro 2995
intro 2996
mp 2199 1213 2997
intro 2998
dne 2999
mp 2039 2994 3000
intro 3001
mp 2200 3002 1213
mp 2310 1213 3003
intro 3004
gen 3005
mp 2202 1213 3006
intro 3007
dne 3008
mp 2283 1213 3009
intro 3010
gen 3011
mp 2205 2256 3012
intro 3013
dne 3014
intro 3015
mp 587 1213 1213
intro 3017
intro 3018
mp 589 1213 3019
intro 3020
dne 3021
mp 587 3016 3022
intro 3023
mp 573 1213 1213
intro 3025
intro 3026
mp 589 1213 3027
intro 3028
dne 3029
mp 573 3024 3030
intro 3031
mp 590 1213 1213
intro 3033
intro 3034
mp 592 1213 3035
intro 3036
dne 3037
mp 590 3032 3038
intro 3039
mp 388 1213 1213
intro 3041
intro 3042
mp 592 1213 3043
intro 3044
dne 3045
mp 388 3040 3046
intro 3047
mp 593 3048 1213
mp 2051 1213 3049
intro 3050
gen 3051
mp 595 1213 3052
intro 3053
dne 3054
mp 2013 1213 3055
intro 3056
gen 3057
mp 598 1213 3058
intro 3059
dne 3060
intro 3061
gen 3062
gen 3063
mp 1118 2180 3064
intro 3065
* 277 509
s 3067
= 7 3068
imp 3069 89
all 3070
imp 3071 89
* 1 3068
+ 3073 5
= 663 3074
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 3072 3079
imp 3080 89
imp 3081 89
all 3082
imp 1063 89
all 3084
imp 3085 89
= 1293 316
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 314 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
all 3096
spec 470 472 1213
spec 3097 256 3098
spec 3086 5 3099
= 174 3068
imp 3101 89
all 3102
imp 3103 89
+ 3073 17
= 663 3105
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
imp 3104 3110
imp 3111 89
* 232 663
s 3113
= 7 3114
imp 3115 89
all 3116
imp 3117 89
* 1 3114
+ 3119 5
= 1054 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3118 3125
imp 3126 89
= 174 826
imp 3128 89
all 3129
imp 3130 89
* 1 826
+ 3132 17
= 472 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3131 3138
imp 3139 89
= 7 826
imp 3141 89
all 3142
imp 3143 89
+ 3132 5
= 472 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3144 3150
imp 3151 89
* 232 472
s 3153
= 174 3154
imp 3155 89
all 3156
imp 3157 89
* 1 3154
+ 3159 17
= 509 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 3158 3165
imp 3166 89
= 7 3154
imp 3168 89
all 3169
imp 3170 89
+ 3159 5
= 509 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3171 3177
imp 3178 89
imp 3179 109
imp 3167 3180
* 257 509
s 3182
= 174 3183
imp 3184 89
all 3185
imp 3186 89
* 1 3183
+ 3188 17
= 663 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
imp 3187 3194
imp 3195 89
= 7 3183
imp 3197 89
all 3198
imp 3199 89
+ 3188 5
= 663 3201
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
imp 3200 3206
imp 3207 89
imp 3208 109
imp 3196 3209
all 3210
* 277 663
s 3212
= 174 3213
imp 3214 89
all 3215
imp 3216 89
* 1 3213
+ 3218 17
= 1054 3219
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 3217 3224
imp 3225 89
= 7 3213
imp 3227 89
all 3228
imp 3229 89
+ 3218 5
= 1054 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3230 3236
imp 3237 89
imp 3238 109
imp 3226 3239
all 3240
all 3241
= 1293 345
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 343 3247
imp 3248 89
= 1293 357
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 356 3254
imp 3255 89
imp 3256 109
imp 3249 3257
all 3258
all 3259
all 3260
spec 370 256 1213
spec 3261 132 3262
spec 3242 17 3263
spec 3211 1 3264
spec 3181 5 3265
= 233 256
imp 3267 89
all 3268
imp 3269 89
imp 3127 3179
imp 3270 3271
imp 570 2579
all 3273
spec 3274 17 1213
spec 3272 1 3275
mp 1219 3276 1213
mp 3081 3277 1213
mp 3152 3266 3278
mp 3140 3279 1213
subst 3127 1 5 3280 1213
mp 3112 1213 3281
intro 3282
gen 3283
mp 3083 3100 3284
intro 3285
dne 3286
intro 3287
intro 3288
intro 3289
gen 3290
gen 3291
gen 3292
gen 3293
gen 3294
gen 3295
gen 3296
mp 1088 3066 3297
intro 3298
imp 810 769
imp 558 3300
all 3301
+ 256 17
+ 3303 1
= 3304 5
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 3302 3309
imp 3310 89
imp 3311 89
imp 558 3312
imp 3313 89
imp 3314 89
all 3315
+ 472 117
+ 3317 1
= 3318 5
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 772 3323
imp 3324 89
imp 3325 89
imp 558 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
spec 782 118 1213
spec 3331 5 3332
imp 1063 323
imp 513 3334
all 3335
all 3336
imp 3337 89
imp 632 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 1030 1001
imp 570 3347
all 3348
all 3349
imp 3350 89
all 3351
imp 1209 769
imp 558 3353
all 3354
+ 472 1
= 3356 5
imp 3357 89
all 3358
imp 3359 89
imp 1063 1001
imp 513 3361
all 3362
all 3363
imp 3364 89
all 3365
imp 3366 89
imp 3360 3367
imp 3355 3368
imp 558 3369
+ 509 1
= 3371 5
imp 3372 89
all 3373
imp 3374 89
imp 2578 1001
imp 938 3376
all 3377
all 3378
imp 3379 89
all 3380
imp 3381 89
imp 3375 3382
imp 772 3383
imp 558 3384
all 3385
+ 663 1
= 3387 5
imp 3388 89
all 3389
imp 3390 89
= 1336 946
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 944 3396
imp 3397 89
imp 3398 1001
imp 938 3399
all 3400
all 3401
imp 3402 89
all 3403
imp 3404 89
imp 3391 3405
imp 772 3406
imp 558 3407
all 3408
all 3409
spec 1014 132 1213
spec 3410 117 3411
spec 3386 17 3412
spec 3370 1 3413
mp 558 3414 1213
mp 3302 3415 1213
= 1201 3303
imp 3417 89
all 3418
imp 3419 89
= 3356 3317
imp 3421 89
all 3422
imp 3423 89
imp 3322 3360
imp 3424 3425
= 3371 17
imp 3427 89
all 3428
imp 3429 89
imp 113 3375
imp 3430 3431
all 3432
+ 132 5
spec 130 132 1213
spec 3433 3434 3435
spec 3426 1 3436
= 3434 3434
spec 3418 5 1213
refl 3434
law 3440
mp 3438 3439 3441
intro 3442
mp 3420 3437 3443
mp 3308 3444 1213
mp 1205 3416 3445
= 1561 719
imp 3447 89
all 3448
imp 3449 89
+ 724 256
= 17 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 3450 3456
imp 3457 89
imp 2578 323
imp 714 3459
all 3460
all 3461
imp 3462 89
imp 3458 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
* 257 117
s 3472
= 233 3473
imp 3474 89
all 3475
imp 3476 89
* 1 3473
+ 3478 132
= 5 3479
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
imp 3477 3484
imp 3485 89
= 132 2186
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 2184 3491
imp 3492 89
= 117 2186
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
imp 2184 3498
imp 3499 89
imp 3493 3500
imp 513 3501
all 3502
all 3503
imp 3504 89
imp 3486 3505
imp 3506 89
imp 3507 89
all 3508
imp 1209 858
imp 558 3510
all 3511
= 8 472
imp 3513 89
all 3514
imp 3515 89
imp 3516 924
imp 558 3517
all 3518
* 473 132
s 3520
= 174 3521
imp 3522 89
all 3523
imp 3524 89
* 1 3521
+ 3526 17
= 5 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 3525 3532
imp 3533 89
= 256 946
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 944 3539
imp 3540 89
imp 3541 960
imp 714 3542
all 3543
all 3544
imp 3545 89
imp 3534 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 765 3551
imp 3519 3552
imp 920 3553
imp 765 814
imp 558 3555
all 3556
= 5 3133
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 3131 3562
imp 3563 89
= 472 1023
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 1021 3569
imp 3570 89
= 117 1023
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 1021 3576
imp 3577 89
imp 3571 3578
imp 938 3579
all 3580
all 3581
imp 3582 89
imp 3564 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 810 3588
imp 3557 3589
imp 806 3590
all 3591
spec 976 1 1213
spec 975 5 3593
spec 3592 117 3594
spec 3554 17 3595
mp 242 3596 1213
mp 3512 3597 1213
= 3318 17
imp 3599 89
all 3600
imp 3601 89
= 118 3317
imp 3603 89
all 3604
imp 3605 89
+ 509 132
= 133 3607
imp 3608 89
all 3609
imp 3610 89
+ 3607 1
= 3612 5
imp 3613 89
all 3614
imp 3615 89
imp 3616 986
imp 3611 3617
= 1201 17
imp 3619 89
all 3620
imp 3621 89
imp 113 1205
imp 3622 3623
all 3624
spec 130 17 1213
spec 3625 3303 3626
spec 3618 5 3627
+ 17 256
= 3629 3303
spec 3604 256 1213
+ 1 117
= 118 3632
spec 15 17 1213
spec 3633 256 3634
mp 3630 3631 3635
intro 3636
mp 3606 3628 3637
mp 3602 3638 1213
mp 122 3598 3639
+ 473 1
= 3641 1241
imp 3642 89
all 3643
imp 3644 89
+ 1246 472
= 17 3646
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
imp 3645 3651
imp 3652 89
imp 2601 323
imp 1235 3654
all 3655
all 3656
imp 3657 89
imp 3653 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
spec 3664 1 1213
imp 1063 3500
imp 513 3668
all 3669
all 3670
imp 3671 89
imp 3486 3672
imp 3673 89
spec 3466 17 1213
mp 3486 1213 1213
= 416 663
imp 3677 89
all 3678
imp 3679 89
= 256 2496
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 2494 3685
imp 3686 89
= 132 2496
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
imp 2494 3692
imp 3693 89
imp 3687 3694
imp 3680 3695
= 256 1023
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 1021 3701
imp 3702 89
imp 3571 3703
imp 1235 3704
all 3705
spec 3706 5 1213
spec 3696 1 3707
mp 513 3708 1213
* 277 1054
s 3710
= 7 3711
imp 3712 89
all 3713
imp 3714 89
* 1 3711
+ 3716 5
= 1293 3717
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
imp 3715 3722
imp 3723 89
imp 3724 3687
imp 3680 3725
imp 2601 3571
imp 1235 3727
all 3728
spec 3729 5 1213
spec 3726 1 3730
mp 513 3731 1213
mp 1063 3732 1213
mp 3493 3709 3733
intro 3734
intro 3735
gen 3736
gen 3737
mp 3671 3676 3738
intro 3739
mp 3674 3675 3740
intro 3741
mp 3468 3667 3742
intro 3743
intro 3744
mp 3504 1213 1213
intro 3746
intro 3747
mp 3506 1213 3748
intro 3749
dne 3750
mp 3504 3745 3751
intro 3752
intro 3676
intro 3754
mp 3506 1213 3755
intro 3756
dne 3757
mp 3486 3753 3758
intro 3759
mp 3507 3760 1213
mp 3666 1213 3761
intro 3762
gen 3763
mp 3509 3640 3764
intro 3765
dne 3766
mp 3471 1213 3767
intro 3768
gen 3769
mp 3352 3446 3770
intro 3771
dne 3772
intro 3773
mp 3308 1213 1213
intro 3775
intro 3776
mp 3310 1213 3777
intro 3778
dne 3779
mp 3308 3774 3780
intro 3781
mp 3302 1213 1213
intro 3783
intro 3784
mp 3310 1213 3785
intro 3786
dne 3787
mp 3302 3782 3788
intro 3789
mp 3311 1213 1213
intro 3791
intro 3792
mp 3313 1213 3793
intro 3794
dne 3795
mp 3311 3790 3796
intro 3797
mp 558 1213 1213
intro 3799
intro 3800
mp 3313 1213 3801
intro 3802
dne 3803
mp 558 3798 3804
intro 3805
mp 3314 3806 1213
mp 3346 1213 3807
intro 3808
gen 3809
mp 3316 3333 3810
intro 3811
dne 3812
gen 3813
gen 3814
gen 3815
gen 3816
mp 1047 3299 3817
intro 3818
= 174 132
imp 3820 89
all 3821
imp 3822 89
imp 1030 3500
imp 3823 3824
all 3825
all 3826
imp 3827 89
all 3828
imp 3829 89
imp 765 3830
all 3831
spec 3831 5 1213
mp 1914 3833 1972
intro 3834
= 174 232
imp 3836 89
all 3837
imp 3838 89
imp 3839 3824
all 3840
all 3841
imp 3842 89
all 3843
imp 3844 89
imp 865 3845
imp 3831 3846
all 3847
imp 392 1002
all 3849
all 3850
imp 3851 89
all 3852
imp 3853 89
imp 1845 3854
ind 3831
= 0 316
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
imp 314 3861
imp 3862 89
imp 2193 3863
imp 392 3864
all 3865
all 3866
spec 3852 0 1213
mp 3867 3868 1871
intro 3869
intro 3870
mp 3855 3856 3871
mp 765 1213 1213
= 174 257
imp 3874 89
all 3875
imp 3876 89
imp 1063 960
imp 3877 3878
all 3879
all 3880
imp 3881 89
all 3882
imp 3883 89
imp 2503 89
all 3885
imp 1030 89
all 3887
imp 3888 89
= 1054 316
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 314 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
all 3899
spec 470 256 1213
spec 3900 132 3901
spec 3889 5 3902
imp 2578 3578
imp 477 3904
all 3905
all 3906
imp 3907 89
all 3908
imp 3909 89
* 232 256
s 3911
= 174 3912
imp 3913 89
all 3914
imp 3915 89
* 1 3912
+ 3917 17
= 5 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3916 3923
imp 3924 89
imp 3703 3578
imp 570 3926
all 3927
all 3928
imp 3929 89
imp 3925 3930
imp 3931 89
imp 3932 89
all 3933
= 238 256
imp 3935 89
all 3936
imp 3937 89
= 59 472
imp 3939 89
all 3940
imp 3941 89
imp 1209 3942
imp 558 3943
all 3944
* 257 472
s 3946
= 174 3947
imp 3948 89
all 3949
imp 3950 89
* 1 3947
+ 3952 17
= 5 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3951 3958
imp 3959 89
= 472 1056
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 1053 3965
imp 3966 89
= 117 1056
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
imp 1053 3972
imp 3973 89
imp 3967 3974
imp 513 3975
all 3976
all 3977
imp 3978 89
imp 3960 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 1209 3984
imp 3945 3985
imp 3938 3986
= 238 472
imp 3988 89
all 3989
imp 3990 89
= 59 509
imp 3992 89
all 3993
imp 3994 89
imp 765 3995
imp 558 3996
all 3997
= 5 3105
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 3104 4003
imp 4004 89
= 509 2571
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
imp 2569 4010
imp 4011 89
= 117 2571
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 2569 4017
imp 4018 89
imp 4012 4019
imp 938 4020
all 4021
all 4022
imp 4023 89
imp 4005 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 3516 4029
imp 3998 4030
imp 3991 4031
all 4032
= 663 946
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 944 4038
imp 4039 89
imp 4040 960
imp 938 4041
all 4042
all 4043
imp 4044 89
imp 934 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 765 4050
imp 927 4051
imp 920 4052
all 4053
all 4054
spec 976 5 1213
spec 4055 117 4056
spec 4033 17 4057
spec 3987 1 4058
mp 806 4059 1213
= 8 509
imp 4061 89
all 4062
imp 4063 89
imp 4064 3942
imp 558 4065
spec 4066 1 1213
mp 558 4067 1213
= 133 472
imp 4069 89
all 4070
imp 4071 89
= 25 256
imp 4073 89
all 4074
imp 4075 89
imp 1205 113
imp 4076 4077
spec 130 1 1213
spec 129 117 4079
spec 4078 256 4080
mp 810 4081 1213
mp 4072 4082 1213
mp 3516 4068 4083
intro 4084
intro 4085
gen 4086
mp 817 4060 4087
= 3371 132
imp 4089 89
all 4090
imp 4091 89
imp 3391 113
imp 2720 4093
spec 129 472 4079
spec 4094 117 4095
* 232 509
s 4097
= 7 4098
imp 4099 89
all 4100
imp 4101 89
* 1 4098
+ 4103 5
= 663 4104
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
imp 4102 4109
imp 4110 89
= 8 663
imp 4112 89
all 4113
imp 4114 89
imp 4111 4115
= 8 1054
imp 4117 89
all 4118
imp 4119 89
imp 1063 4120
all 4121
= 8 1293
imp 4123 89
all 4124
imp 4125 89
imp 3093 4126
all 4127
all 4128
spec 981 472 1213
spec 4129 256 4130
spec 4122 17 4131
spec 4116 1 4132
mp 2503 4133 1213
mp 4064 4096 4134
mp 4092 4135 1213
mp 810 4088 4136
imp 2601 3974
imp 1979 4138
all 4139
all 4140
imp 4141 89
all 4142
imp 4143 89
spec 4142 1 1213
= 5 256
imp 4146 89
= 416 509
imp 4148 89
all 4149
imp 4150 89
= 472 3231
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 3230 4156
imp 4157 89
= 132 3231
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
imp 3230 4163
imp 4164 89
imp 4158 4165
imp 4151 4166
= 256 2571
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
imp 2569 4172
imp 4173 89
imp 4012 4174
imp 714 4175
all 4176
spec 4177 5 1213
spec 4167 1 4178
mp 570 4179 1213
* 277 1293
s 4181
= 7 4182
imp 4183 89
all 4184
imp 4185 89
* 1 4182
+ 4187 5
= 1336 4188
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
imp 4186 4193
imp 4194 89
imp 4195 4158
imp 4151 4196
imp 2625 4012
imp 714 4198
all 4199
spec 4200 5 1213
spec 4197 1 4201
mp 570 4202 1213
mp 2578 4203 1213
mp 3703 4180 4204
intro 4205
= 25 472
imp 4207 89
all 4208
imp 4209 89
spec 2722 256 2723
spec 2729 256 2730
mp 477 4212 1213
mp 4210 4211 4213
mp 4147 4214 1213
mp 570 4206 4215
mp 3578 1213 4216
intro 4217
* 6 663
s 4219
= 174 4220
imp 4221 89
all 4222
imp 4223 89
* 1 4220
+ 4225 17
= 132 4226
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
imp 4224 4231
imp 4232 89
subst 1552 5 256 1213 1554
* 473 1054
s 4235
= 7 4236
imp 4237 89
all 4238
imp 4239 89
* 1 4236
+ 4241 5
= 1293 4242
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
imp 4240 4247
imp 4248 89
* 1239 663
s 4250
= 7 4251
imp 4252 89
all 4253
imp 4254 89
* 1 4251
+ 4256 5
= 132 4257
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
imp 4255 4262
imp 4263 89
= 233 4236
imp 4265 89
all 4266
imp 4267 89
+ 4241 132
= 1293 4269
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 4268 4274
imp 4275 89
* 1239 1293
s 4277
= 1561 4278
imp 4279 89
all 4280
imp 4281 89
* 1 4278
+ 4283 256
= 1336 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 4282 4289
imp 4290 89
= 7 4278
imp 4292 89
all 4293
imp 4294 89
+ 4283 5
= 1336 4296
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
imp 4295 4301
imp 4302 89
imp 4303 1210
imp 4291 4304
* 1301 1336
s 4306
= 174 4307
imp 4308 89
all 4309
imp 4310 89
* 1 4307
+ 4312 17
= 2558 4313
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
imp 4311 4318
imp 4319 89
= 7 4307
imp 4321 89
all 4322
imp 4323 89
+ 4312 5
= 2558 4325
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 4324 4330
imp 4331 89
imp 4332 109
imp 4320 4333
all 4334
* 277 2558
s 4336
= 174 4337
imp 4338 89
all 4339
imp 4340 89
* 1 4337
+ 4342 17
= 2656 4343
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 4341 4348
imp 4349 89
= 7 4337
imp 4351 89
all 4352
imp 4353 89
+ 4342 5
= 2656 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4354 4360
imp 4361 89
imp 4362 109
imp 4350 4363
all 4364
all 4365
= 2677 345
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 343 4371
imp 4372 89
= 2677 357
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
imp 356 4378
imp 4379 89
imp 4380 109
imp 4373 4381
all 4382
all 4383
all 4384
spec 370 1054 1213
spec 4385 663 4386
spec 4366 256 4387
spec 4335 117 4388
spec 4305 1 4389
mp 4276 4390 1213
mp 4249 4391 1213
subst 4264 117 1 4392 1213
intro 4393
* 6 1293
s 4395
= 174 4396
imp 4397 89
all 4398
imp 4399 89
* 1 4396
+ 4401 17
= 1336 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 4400 4407
imp 4408 89
= 1 472
refl 256
law 4411
subst 4410 256 5 4234 4412
subst 4409 5 256 4413 1213
mp 4249 4394 4414
subst 4233 256 5 4234 4415
mp 3578 1213 4416
intro 4417
mp 4147 4218 4418
intro 4419
dne 4420
intro 4421
intro 4422
gen 4423
gen 4424
mp 3907 4145 4425
intro 4426
intro 4427
mp 3929 1213 1213
intro 4429
intro 4430
mp 3931 1213 4431
intro 4432
dne 4433
mp 3929 4428 4434
intro 4435
mp 3925 1213 1213
intro 4437
intro 4438
mp 3931 1213 4439
intro 4440
dne 4441
mp 3925 4436 4442
intro 4443
mp 3932 4444 1213
mp 4144 1213 4445
intro 4446
gen 4447
mp 3934 4137 4448
intro 4449
dne 4450
mp 3910 1213 4451
intro 4452
gen 4453
mp 3886 3903 4454
intro 4455
dne 4456
mp 3884 1213 4457
intro 4458
gen 4459
mp 3829 3873 4460
intro 4461
dne 4462
intro 4463
= 25 173
imp 4465 89
all 4466
imp 4467 89
imp 191 113
imp 4468 4469
spec 129 198 4079
spec 4470 17 4471
spec 107 1 1213
mp 107 4472 4473
mp 865 4474 1213
mp 765 4464 4475
intro 4476
intro 4477
gen 4478
mp 3848 3872 4479
mp 3832 3835 4480
intro 4481
intro 4482
intro 4483
gen 4484
gen 4485
gen 4486
gen 4487
mp 1015 3819 4488
intro 4489
mp 320 1213 1213
intro 4491
intro 4492
mp 322 1213 4493
intro 4494
dne 4495
+ 5 315
= 4497 132
spec 4074 315 1213
* 5 339
+ 17 4500
= 4501 1
= 1 256
refl 132
law 4504
subst 4503 132 316 1213 4505
= 25 42
spec 15 5 1213
spec 4507 315 4508
subst 4502 316 132 4506 4509
mp 4498 4499 4510
intro 4511
mp 4076 1213 4512
intro 4513
gen 4514
mp 319 4496 4515
intro 4516
dne 4517
intro 4518
gen 4519
gen 4520
gen 4521
gen 4522
mp 982 4490 4523
intro 4524
* 6 256
s 4526
* 4527 1
* 3912 17
s 4529
= 4528 4530
imp 4531 89
all 4532
imp 4533 89
imp 1610 4534
all 4535
imp 4536 89
all 4537
imp 209 814
imp 558 4539
all 4540
* 6 472
s 4542
* 4543 1
* 2490 17
s 4545
= 4544 4546
imp 4547 89
all 4548
imp 4549 89
imp 865 4550
all 4551
imp 4552 89
all 4553
imp 4554 89
imp 4541 4555
imp 806 4556
spec 882 17 1213
spec 4557 5 4558
mp 920 4559 1213
mp 927 4560 1213
= 416 3912
imp 4562 89
all 4563
imp 4564 89
+ 3917 117
= 5 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 4565 4571
imp 4572 89
imp 1030 3578
imp 570 4574
all 4575
all 4576
imp 4577 89
imp 4573 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
* 339 5
s 4584
* 338 256
+ 4586 17
* 4585 4587
+ 256 4588
= 4589 345
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 343 4594
imp 4595 89
* 3947 117
s 4597
* 3946 509
+ 4599 132
* 4598 4600
+ 509 4601
= 4602 946
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
imp 944 4607
imp 4608 89
imp 953 4609
imp 938 4610
all 4611
all 4612
imp 4613 89
imp 4596 4614
imp 4615 89
s 324
* 309 132
+ 4618 5
* 4617 4619
+ 132 4620
spec 4581 4621 1213
= 25 338
imp 4623 89
all 4624
imp 4625 89
imp 126 2728
spec 180 5 1213
spec 4627 309 4628
= 133 338
imp 4630 89
all 4631
imp 4632 89
= 25 132
imp 4634 89
all 4635
imp 4636 89
= 118 256
imp 4638 89
all 4639
imp 4640 89
imp 1205 126
imp 4641 4642
= 133 17
imp 4644 89
all 4645
imp 4646 89
imp 113 986
imp 4647 4648
all 4649
spec 130 5 1213
spec 4650 117 4651
spec 4643 309 4652
mp 4637 4653 1213
+ 2375 1
= 4655 338
imp 4656 89
all 4657
imp 4658 89
= 133 2375
imp 4660 89
all 4661
imp 4662 89
* 51 256
= 1201 4664
imp 4665 89
all 4666
imp 4667 89
+ 4664 1
= 4669 5
imp 4670 89
all 4671
imp 4672 89
imp 4673 1205
imp 4668 4674
= 3356 17
imp 4676 89
all 4677
imp 4678 89
imp 113 3360
imp 4679 4680
all 4681
spec 130 117 1213
spec 4682 1643 4683
spec 4675 309 4684
= 117 1643
imp 1210 1205
spec 115 117 1213
spec 4687 1643 4688
= 1 2375
spec 56 117 1213
refl 1643
law 4692
subst 4690 1643 117 4691 4693
mp 4686 4689 4694
mp 4663 4685 4695
= 133 132
imp 4697 89
all 4698
imp 4699 89
= 238 277
imp 4701 89
all 4702
imp 4703 89
= 238 232
imp 4705 89
all 4706
imp 4707 89
= 4669 262
imp 4709 89
all 4710
imp 4711 89
imp 1205 4712
imp 4708 4713
= 238 257
imp 4715 89
all 4716
imp 4717 89
+ 1934 1
= 4719 517
imp 4720 89
all 4721
imp 4722 89
imp 113 4723
imp 4718 4724
all 4725
= 4719 153
imp 4727 89
all 4728
imp 4729 89
imp 113 4730
imp 920 4731
all 4732
all 4733
spec 162 51 1213
spec 4734 173 4735
spec 4726 117 4736
spec 4714 117 4737
spec 447 17 1213
mp 4704 4738 4739
spec 97 117 1213
mp 4700 4740 4741
mp 4659 4696 4742
mp 4633 4654 4743
mp 4626 4629 4744
mp 343 1213 4745
* 1 4619
+ 4747 132
* 4748 310
+ 4749 5
= 4621 4750
spec 4591 4748 1213
s 897
* 4753 4587
+ 256 4754
* 1 4587
+ 4756 256
* 4757 339
+ 4758 17
= 4755 4759
* 3912 1
s 4761
* 3911 472
+ 4763 5
* 4762 4764
+ 472 4765
* 1 4764
+ 4767 472
* 4768 3912
+ 4769 5
= 4766 4770
all 4771
* 3947 1
s 4773
* 3946 17
+ 4775 5
* 4774 4776
+ 17 4777
* 1 4776
+ 4779 17
* 4780 3947
+ 4781 5
= 4778 4782
all 4783
all 4784
spec 895 309 1213
spec 4785 132 4786
spec 4772 5 4787
spec 4760 1 4788
mp 4751 4752 4789
intro 4790
mp 4593 4746 4791
intro 4792
mp 4596 1213 4793
* 940 1
= 4795 4601
imp 4796 89
all 4797
imp 4798 89
* 3068 1
= 4800 5
imp 4801 89
all 4802
imp 4803 89
+ 663 5
= 4805 3105
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 3104 4810
imp 4811 89
imp 4804 4812
imp 3112 4813
+ 4763 117
* 4530 4815
= 174 3114
imp 4817 89
all 4818
imp 4819 89
+ 3119 17
= 1054 4821
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
imp 4820 4826
imp 4827 89
* 3114 1
= 4829 5
imp 4830 89
all 4831
imp 4832 89
+ 1054 5
= 4834 4821
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 4820 4839
imp 4840 89
imp 4833 4841
imp 4828 4842
all 4843
= 174 3711
imp 4845 89
all 4846
imp 4847 89
+ 3716 17
= 1293 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 4848 4854
imp 4855 89
* 3711 1
= 4857 5
imp 4858 89
all 4859
imp 4860 89
+ 1293 5
= 4862 4849
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
imp 4848 4867
imp 4868 89
imp 4861 4869
imp 4856 4870
all 4871
all 4872
= 1336 345
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 343 4878
imp 4879 89
+ 1336 5
= 4881 345
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
imp 343 4886
imp 4887 89
imp 901 4888
imp 4880 4889
all 4890
all 4891
all 4892
spec 915 472 1213
spec 4893 256 4894
spec 4873 5 4895
spec 4844 1 4896
spec 4814 4816 4897
mp 953 4898 1213
= 4795 4598
imp 4900 89
all 4901
imp 4902 89
* 473 509
s 4904
* 4905 132
s 4906
= 4800 4907
imp 4908 89
all 4909
imp 4910 89
* 4907 5
= 4800 4912
imp 4913 89
all 4914
imp 4915 89
imp 4911 4916
= 4829 17
imp 4918 89
all 4919
imp 4920 89
= 4829 69
imp 4922 89
all 4923
imp 4924 89
imp 4921 4925
all 4926
spec 661 4527 1213
spec 4927 4530 4928
spec 4917 4815 4929
= 7 472
imp 4931 89
all 4932
imp 4933 89
* 6 509
s 4935
* 4936 1
= 4937 4907
imp 4938 89
all 4939
imp 4940 89
imp 4934 4941
spec 4942 5 1213
mp 938 4943 1213
mp 4903 4930 4944
mp 4799 4899 4945
intro 4946
intro 4947
gen 4948
gen 4949
mp 4613 4794 4950
intro 4951
mp 4616 4622 4952
intro 4953
mp 4583 1213 4954
intro 4955
gen 4956
mp 4538 4561 4957
intro 4958
dne 4959
intro 4960
intro 4961
intro 4962
gen 4963
gen 4964
gen 4965
gen 4966
mp 977 4525 4967
intro 4968
mp 343 1213 1213
intro 4970
intro 4971
mp 351 1213 4972
intro 4973
dne 4974
mp 343 1213 4975
mp 349 1213 1213
intro 4977
intro 4978
mp 351 1213 4979
intro 4980
dne 4981
+ 472 17
= 4983 4566
imp 4984 89
all 4985
imp 4986 89
= 4761 17
imp 4988 89
all 4989
+ 509 117
+ 3952 132
= 4991 4992
imp 4993 89
all 4994
imp 4995 89
* 8 3912
+ 4997 117
= 4983 4998
spec 4994 8 1213
* 18 3947
+ 5001 132
= 3632 5002
* 5 3912
+ 5004 117
= 1 509
refl 472
law 5007
subst 5006 472 5005 1213 5008
* 17 3947
+ 5010 132
+ 5011 1
= 5012 5002
= 1 117
* 3947 5
= 1 5015
refl 4761
law 5017
subst 5016 4761 17 1213 5018
refl 17
law 5020
subst 5014 17 4761 5019 5021
+ 5011 5015
= 5023 1
* 132 256
* 1 5025
* 1 256
* 5 5025
* 5 256
+ 5029 117
+ 5028 5030
+ 5 5031
+ 5027 5032
+ 5026 5033
+ 1 5034
= 1 5002
= 5002 1
+ 5028 5029
+ 5 5038
+ 5027 5039
+ 5026 5040
+ 1 5041
+ 5042 117
* 256 472
* 5 5044
* 5 472
* 17 5044
* 17 472
+ 5047 5048
+ 17 5049
+ 5046 5050
+ 5045 5051
+ 5 5052
+ 5053 132
= 5054 1
+ 5041 117
+ 1 5056
+ 5052 132
+ 5 5058
= 5059 8
= 5058 1
+ 5040 117
+ 5026 5062
+ 5051 132
+ 5045 5064
+ 5045 1
= 5065 5066
= 5064 1
+ 5039 117
+ 5027 5069
+ 5050 132
+ 5046 5071
+ 5046 1
= 5072 5073
= 5071 1
+ 5038 117
+ 5 5076
+ 5049 132
+ 17 5078
= 5079 25
+ 5049 1
+ 5048 1
+ 5047 5082
= 5081 5083
* 472 509
* 117 5085
+ 5086 5
+ 5087 1
+ 5086 8
= 5088 5089
all 5090
spec 23 5028 1213
spec 5091 5029 5092
spec 5084 117 5093
refl 5077
law 5095
subst 5080 5076 5031 5094 5096
+ 5050 1
+ 17 5081
= 5098 5099
+ 117 8
= 164 5101
all 5102
spec 23 5 1213
spec 5103 5038 5104
spec 5100 117 5105
subst 5075 5077 5032 5097 5106
refl 5070
law 5108
subst 5074 5069 5032 5107 5109
+ 5051 1
+ 5046 5098
= 5111 5112
* 17 509
+ 5114 5
+ 5115 1
+ 5114 8
= 5116 5117
all 5118
spec 23 5027 1213
spec 5119 5039 5120
spec 5113 117 5121
subst 5068 5070 5033 5110 5122
refl 5063
law 5124
subst 5067 5062 5033 5123 5125
+ 5052 1
+ 5045 5111
= 5127 5128
* 17 5085
+ 5130 5
+ 5131 1
+ 5130 8
= 5132 5133
all 5134
spec 23 5026 1213
spec 5135 5040 5136
spec 5129 117 5137
subst 5061 5063 5034 5126 5138
refl 5057
law 5140
subst 5060 5056 5034 5139 5141
+ 5053 1
+ 5 5127
= 5143 5144
spec 23 1 1213
spec 22 5041 5146
spec 5145 117 5147
subst 5055 5057 5035 5142 5148
+ 1 132
= 5002 5150
= 5001 1
+ 5025 256
+ 51 5153
* 13 5154
+ 5 17
+ 5044 472
+ 51 5157
* 5156 5158
= 5159 1
+ 5026 5027
+ 1 5161
+ 5162 5039
+ 5045 5046
+ 5 5164
+ 5165 5050
= 5166 1
+ 5161 5039
+ 1 5168
+ 5164 5050
+ 5 5170
= 5171 8
+ 5164 1
+ 5045 5073
= 5173 5174
spec 5135 5027 5136
spec 5175 5039 5176
refl 5169
law 5178
subst 5172 5168 5041 5177 5179
+ 5165 1
+ 5 5173
= 5181 5182
spec 22 5161 5146
spec 5183 5039 5184
subst 5167 5169 5042 5180 5185
* 1 5154
* 5 5154
+ 5187 5188
* 5 5158
* 17 5158
+ 5190 5191
= 5192 1
+ 5162 5188
+ 5165 5191
= 5195 5181
= 5191 1
* 5 51
* 5 5153
+ 5198 5199
* 17 51
* 17 5157
+ 5201 5202
= 5203 1
+ 5 5199
+ 17 5202
= 5206 25
+ 5044 1
* 17 5208
+ 5047 70
= 5209 5210
* 117 8
+ 153 650
= 5212 5213
all 5214
spec 74 5 1213
spec 5215 5025 5216
spec 5211 256 5217
refl 5205
law 5219
subst 5207 5199 5038 5218 5220
+ 1 5202
= 5203 5222
spec 53 5 1213
refl 5200
law 5225
subst 5223 5198 5 5224 5226
subst 5204 5205 5039 5221 5227
* 17 238
+ 5201 70
= 5229 5230
spec 5215 51 5216
spec 5231 5153 5232
subst 5197 5200 5039 5228 5233
refl 5194
law 5235
subst 5196 5188 5039 5234 5236
+ 1 5191
= 5192 5238
= 5190 1
* 1 5153
+ 52 5241
* 5 5157
+ 5198 5243
= 5244 1
+ 1 5241
+ 5 5243
= 5247 8
* 5 5208
+ 5045 59
= 5249 5250
spec 74 1 1213
spec 73 5025 5252
spec 5251 256 5253
refl 5246
law 5255
subst 5248 5241 5161 5254 5256
+ 1 5243
= 5244 5258
spec 53 1 1213
refl 5242
law 5261
subst 5259 52 1 5260 5262
subst 5245 5246 5162 5257 5263
* 5 238
+ 5198 59
= 5265 5266
spec 73 51 5252
spec 5267 5153 5268
subst 5240 5242 5162 5264 5269
refl 5189
law 5271
subst 5239 5187 5162 5270 5272
subst 5193 5194 5163 5237 5273
* 5156 1
+ 59 70
= 5275 5276
spec 80 1 1213
spec 79 5 5278
spec 5277 5154 5279
subst 5160 5189 5163 5274 5280
subst 5160 5163 5042 5186 5281
* 13 3912
* 5156 3947
= 5284 5275
= 3947 1
+ 5153 51
+ 5157 51
= 5288 1
+ 51 256
+ 5025 5290
+ 5044 238
+ 51 5208
= 5292 5293
+ 5085 8
+ 5085 1
+ 5 5296
= 5295 5297
all 5298
spec 34 5025 1213
spec 5299 51 5300
spec 5294 256 5301
+ 256 51
+ 5025 5303
+ 472 51
+ 5044 5305
= 5306 5208
+ 1 472
= 3356 5308
spec 15 256 1213
spec 5309 51 5310
refl 5304
law 5312
subst 5307 5303 5290 5311 5313
+ 5157 1
+ 5044 3356
= 5315 5316
+ 5085 5
+ 5318 1
= 5319 5295
all 5320
spec 23 5025 1213
spec 5321 256 5322
spec 5317 51 5323
subst 5289 5304 5291 5314 5324
subst 5289 5291 5154 5302 5325
s 5153
= 1 5288
+ 5153 0
s 5329
+ 5157 0
s 5331
= 5332 198
add0 5153
law 5334
refl 5330
law 5336
subst 5333 5329 5153 5335 5337
addS 5153 0
law 5339
subst 5289 5330 5327 5338 5340
refl 5287
law 5342
subst 5328 5287 5327 5341 5343
= 3947 198
= 3946 1
+ 51 132
* 5347 256
* 5290 472
= 5349 1
+ 256 5025
spec 5309 5025 5310
+ 4664 5025
* 51 472
+ 5354 5044
+ 1 5044
= 5355 5356
spec 56 256 1213
refl 5353
law 5359
subst 5357 4664 256 5358 5360
* 5290 1
* 256 1
+ 55 5363
= 5362 5364
+ 51 5
* 5366 1
+ 55 59
= 5367 5368
all 5369
spec 80 51 1213
spec 5370 132 5371
spec 5365 256 5372
subst 5350 5353 5351 5361 5373
subst 5350 5351 5153 5352 5374
* 1 472
= 3946 5376
= 257 1
+ 132 51
+ 1 256
= 1201 5380
spec 15 132 1213
spec 5381 51 5382
= 1 5303
= 5303 1
+ 132 0
s 5386
+ 256 0
s 5388
= 5389 198
add0 132
law 5391
refl 5387
law 5393
subst 5390 5386 132 5392 5394
addS 132 0
law 5396
subst 5385 5387 232 5395 5397
refl 5379
law 5399
subst 5384 5379 232 5398 5400
subst 5378 5379 5347 5383 5401
refl 3911
law 5403
subst 5377 232 5347 5402 5404
subst 5346 5348 5153 5375 5405
refl 3912
law 5407
subst 5345 3911 5153 5406 5408
subst 5286 5327 5287 5344 5409
subst 5286 5287 5154 5326 5410
refl 5283
law 5412
subst 5285 3912 5154 5411 5413
= 5001 3952
spec 4507 1 4508
refl 4997
law 5417
subst 5415 8 13 5416 5418
subst 5152 5283 5155 5414 5419
subst 5152 5155 5042 5282 5420
refl 4998
law 5422
subst 5151 4997 5042 5421 5423
subst 5037 5043 5035 5149 5424
subst 5036 4998 5035 5425 5423
+ 5032 5162
+ 5048 132
+ 5047 5428
+ 17 5429
+ 5430 5165
= 5431 1
+ 5027 5031
+ 5026 5433
+ 1 5434
+ 5 5435
+ 5046 5429
+ 5045 5437
+ 5 5438
+ 17 5439
= 5440 1
+ 5 5434
+ 1 5442
+ 17 5438
+ 5 5444
= 5445 8
= 5444 1
+ 5 5433
+ 5026 5448
+ 17 5437
+ 5045 5450
= 5451 5066
+ 17 5073
+ 5046 25
= 5453 5454
+ 5 118
= 5101 5456
all 5457
spec 34 5 1213
spec 5458 5027 5459
spec 5455 5031 5460
refl 5449
law 5462
subst 5452 5448 5033 5461 5463
+ 17 5066
+ 5045 25
= 5465 5466
spec 5458 5026 5459
spec 5467 5433 5468
subst 5447 5449 5034 5464 5469
refl 5443
law 5471
subst 5446 5442 5034 5470 5472
spec 5458 1 5459
spec 32 5434 5474
subst 5441 5443 5035 5473 5475
+ 5031 5162
+ 5 5477
+ 5429 5165
+ 17 5479
= 5480 25
= 5479 1
+ 5027 5030
+ 5026 5483
+ 1 5484
+ 5028 5485
+ 5046 5428
+ 5045 5487
+ 5 5488
+ 5047 5489
= 5490 1
+ 5028 5484
+ 1 5492
+ 5047 5488
+ 5 5494
= 5495 8
= 5494 1
+ 5028 5483
+ 5026 5498
+ 5047 5487
+ 5045 5500
= 5501 5066
+ 5047 5073
+ 5047 1
+ 5046 5504
= 5503 5505
+ 5086 1
+ 5 5507
= 5089 5508
all 5509
spec 34 5028 1213
spec 5510 5027 5511
spec 5506 5030 5512
refl 5499
law 5514
subst 5502 5498 5433 5513 5515
+ 5047 5066
+ 5045 5504
= 5517 5518
spec 5510 5026 5511
spec 5519 5483 5520
subst 5497 5499 5434 5516 5521
refl 5493
law 5523
subst 5496 5492 5434 5522 5524
+ 5047 8
+ 5 5504
= 5526 5527
spec 5510 1 5511
spec 5528 5484 5529
subst 5491 5493 5435 5525 5530
+ 5030 5162
+ 5028 5532
+ 5428 5165
+ 5047 5534
= 5535 5504
= 5534 1
+ 5027 117
+ 5026 5538
+ 1 5539
+ 5029 5540
+ 5046 132
+ 5045 5542
+ 5 5543
+ 5048 5544
= 5545 1
+ 5029 5539
+ 1 5547
+ 5048 5543
+ 5 5549
= 5550 8
= 5549 1
+ 5029 5538
+ 5026 5553
+ 5048 5542
+ 5045 5555
= 5556 5066
+ 5048 5073
+ 5046 5082
= 5558 5559
* 117 509
+ 5561 8
+ 5561 1
+ 5 5563
= 5562 5564
all 5565
spec 34 5029 1213
spec 5566 5027 5567
spec 5560 117 5568
refl 5554
law 5570
subst 5557 5553 5483 5569 5571
+ 5048 5066
+ 5045 5082
= 5573 5574
spec 5566 5026 5567
spec 5575 5538 5576
subst 5552 5554 5484 5572 5577
refl 5548
law 5579
subst 5551 5547 5484 5578 5580
+ 5048 8
+ 5 5082
= 5582 5583
spec 5566 1 5567
spec 5584 5539 5585
subst 5546 5548 5485 5581 5586
+ 117 5162
+ 5029 5588
+ 132 5165
+ 5048 5590
= 5591 5082
= 5590 1
+ 117 5161
+ 1 5594
+ 132 5164
+ 5 5596
= 5597 8
= 5596 1
+ 117 5027
+ 5026 5600
+ 132 5046
+ 5045 5602
= 5603 5066
= 133 5150
spec 15 117 1213
spec 5605 5027 5606
refl 5601
law 5608
subst 5604 5600 5538 5607 5609
+ 132 5066
+ 5045 133
= 5611 5612
+ 256 8
+ 5 1201
= 5614 5615
all 5616
spec 34 117 1213
spec 5617 5026 5618
spec 5613 5027 5619
subst 5599 5601 5539 5610 5620
refl 5595
law 5622
subst 5598 5594 5539 5621 5623
+ 132 8
+ 5 133
= 5625 5626
spec 5617 1 5618
spec 5627 5161 5628
subst 5593 5595 5540 5624 5629
refl 5589
law 5631
subst 5592 5588 5540 5630 5632
+ 5428 1
+ 5048 133
= 5634 5635
+ 5561 5
+ 5637 1
= 5638 5562
all 5639
spec 23 5029 1213
spec 5640 117 5641
spec 5636 5162 5642
subst 5537 5589 5541 5633 5643
subst 5537 5541 5485 5587 5644
refl 5533
law 5646
subst 5536 5532 5485 5645 5647
+ 5429 1
+ 5047 5634
= 5649 5650
spec 5091 5030 5092
spec 5651 5162 5652
subst 5482 5533 5486 5648 5653
subst 5482 5486 5435 5531 5654
refl 5478
law 5656
subst 5481 5477 5435 5655 5657
+ 5430 1
+ 17 5649
= 5659 5660
spec 5103 5031 5104
spec 5661 5162 5662
subst 5432 5478 5436 5658 5663
subst 5432 5436 5035 5476 5664
+ 5032 4761
+ 5430 5015
= 5667 5659
= 5015 1
* 5154 1
* 5158 5
= 5671 1
* 5153 1
+ 55 5673
* 5157 5
+ 374 5675
= 5676 1
+ 1 5673
+ 5 5675
= 5679 8
= 5675 1
* 5025 1
+ 5682 5363
* 5044 5
* 472 5
+ 5684 5685
= 5686 1
+ 5026 5363
+ 5045 5685
= 5689 5066
* 472 1
= 5691 5376
spec 66 256 1213
spec 5692 1 5693
refl 5688
law 5695
subst 5690 5363 5027 5694 5696
+ 1 5685
= 5686 5698
= 5684 1
* 132 5027
* 256 5046
= 5702 1
* 1 132
* 5704 256
* 5029 1
* 5 5363
= 5706 5707
spec 86 1 1213
spec 85 132 5709
spec 5708 256 5710
* 132 1
* 5712 256
* 256 5
* 5714 472
= 5715 5376
= 5363 5027
spec 66 132 1213
spec 5717 1 5718
refl 5713
law 5720
subst 5716 5712 5704 5719 5721
= 1 5715
* 5714 1
* 256 59
= 5724 5725
* 5685 1
* 472 59
= 5727 5728
all 5729
spec 86 132 1213
spec 5730 1 5731
spec 5726 256 5732
subst 5723 5713 5701 5733 5721
subst 5703 5713 5705 5722 5734
subst 5703 5705 5026 5711 5735
* 132 5363
* 256 5685
= 5738 5363
refl 5737
law 5740
subst 5739 5363 5027 5694 5741
* 5044 1
* 256 5691
= 5743 5744
spec 5730 256 5731
spec 5745 1 5746
subst 5700 5737 5701 5742 5747
subst 5700 5701 5026 5736 5748
refl 5683
law 5750
subst 5699 5682 5026 5749 5751
subst 5687 5688 5161 5697 5752
* 5157 1
+ 5743 5691
= 5754 5755
* 5318 1
* 5085 1
+ 5758 59
= 5757 5759
all 5760
spec 80 5025 1213
spec 5761 256 5762
spec 5756 1 5763
subst 5681 5683 5161 5753 5764
refl 5678
law 5766
subst 5680 5673 5161 5765 5767
+ 1 5675
= 5676 5769
spec 56 1 1213
refl 5674
law 5772
subst 5770 55 1 5771 5773
subst 5677 5678 5162 5768 5774
* 5158 1
+ 55 5754
= 5776 5777
spec 5370 5153 5371
spec 5778 1 5779
subst 5672 5674 5162 5775 5780
= 5015 64
subst 5782 3912 5154 5411 5018
subst 5669 5670 5162 5781 5783
refl 5666
law 5785
subst 5668 4761 5162 5784 5786
+ 1 5015
= 5023 5788
= 5011 1
= 5011 5150
= 5010 1
= 5010 70
refl 5004
law 5794
subst 5793 3912 5154 5411 5795
subst 5792 5188 5039 5234 5796
refl 5005
law 5798
subst 5791 5004 5039 5797 5799
subst 5790 5069 5032 5107 5800
+ 5005 4761
refl 5802
law 5803
subst 5789 5005 5032 5801 5804
subst 5024 5666 5427 5787 5805
subst 5024 5427 5035 5665 5806
subst 5024 5035 4998 5426 5807
subst 5013 4761 17 5022 5808
subst 5003 5005 472 5009 5809
mp 4999 5000 5810
intro 5811
mp 4996 1213 5812
intro 5813
gen 5814
mp 4990 1213 5815
intro 5816
dne 5817
mp 4987 1213 5818
intro 5819
gen 5820
mp 348 4982 5821
intro 5822
dne 5823
mp 906 4976 5824
intro 5825
intro 5826
intro 5827
gen 5828
gen 5829
gen 5830
gen 5831
gen 5832
mp 916 4969 5833
intro 5834
* 132 117
+ 5836 17
* 574 5837
+ 117 5838
= 5839 1
* 5 117
* 1 5841
* 17 117
* 1 5843
* 117 117
* 17 5845
* 1 5846
+ 17 5843
+ 5 5848
+ 5847 5849
+ 5844 5850
+ 5842 5851
+ 64 5852
* 5 5837
+ 5854 117
* 5855 232
+ 5856 17
= 1 5857
= 5857 1
+ 5847 5848
+ 5844 5860
+ 5842 5861
+ 64 5862
+ 5863 5
* 5 17
* 17 132
* 5 5866
* 117 132
* 5 5868
* 132 132
* 117 5870
* 5 5871
+ 117 5868
+ 5872 5873
+ 5869 5874
+ 5867 5875
+ 5865 5876
+ 5877 17
= 5878 1
+ 5862 5
+ 64 5880
+ 5876 17
+ 5865 5882
+ 5865 1
= 5883 5884
= 5882 1
+ 5861 5
+ 5842 5887
+ 5875 17
+ 5867 5889
+ 5867 1
= 5890 5891
= 5889 1
+ 5860 5
+ 5844 5894
+ 5874 17
+ 5869 5896
+ 5869 1
= 5897 5898
= 5896 1
+ 5848 5
+ 5847 5901
+ 5873 17
+ 5872 5903
+ 5872 1
= 5904 5905
= 5903 1
+ 5 5843
+ 17 5908
+ 117 25
+ 17 118
= 5910 5911
all 5627
spec 34 17 1213
spec 5913 5 5914
spec 5912 5843 5915
+ 5843 5
+ 17 5917
+ 5868 17
+ 117 5919
= 5920 118
+ 5868 1
+ 1 5868
= 5922 5923
spec 15 5843 1213
spec 5924 5 5925
refl 5918
law 5927
subst 5921 5917 5908 5926 5928
+ 5873 1
+ 117 5922
= 5930 5931
+ 3434 1
= 5933 5625
all 5934
spec 23 17 1213
spec 5935 5843 5936
spec 5932 5 5937
subst 5907 5918 5909 5929 5938
subst 5907 5909 5849 5916 5939
refl 5902
law 5941
subst 5906 5901 5849 5940 5942
+ 5874 1
+ 5872 5930
= 5944 5945
* 256 256
* 132 5947
* 17 5948
+ 5949 5
+ 5950 1
+ 5949 8
= 5951 5952
all 5953
spec 23 5847 1213
spec 5954 5848 5955
spec 5946 5 5956
subst 5900 5902 5850 5943 5957
refl 5895
law 5959
subst 5899 5894 5850 5958 5960
+ 5875 1
+ 5869 5944
= 5962 5963
* 17 5025
+ 5965 5
+ 5966 1
+ 5965 8
= 5967 5968
all 5969
spec 23 5844 1213
spec 5970 5860 5971
spec 5964 5 5972
subst 5893 5895 5851 5961 5973
refl 5888
law 5975
subst 5892 5887 5851 5974 5976
+ 5876 1
+ 5867 5962
= 5978 5979
* 117 256
* 17 5981
+ 5982 5
+ 5983 1
+ 5982 8
= 5984 5985
all 5986
spec 23 5842 1213
spec 5987 5861 5988
spec 5980 5 5989
subst 5886 5888 5852 5977 5990
refl 5881
law 5992
subst 5885 5880 5852 5991 5993
+ 5877 1
+ 5865 5978
= 5995 5996
+ 5917 1
+ 5843 8
= 5998 5999
all 6000
spec 23 64 1213
spec 6001 5862 6002
spec 5997 5 6003
subst 5879 5881 5853 5994 6004
= 5857 42
= 5856 1
+ 5844 17
+ 64 6008
+ 51 117
* 6009 6010
+ 5869 117
+ 5865 6012
* 6013 5347
= 6014 1
+ 64 5842
+ 6016 5861
+ 5865 5867
+ 6018 1
+ 5865 5891
= 6019 6020
spec 6001 5842 6002
spec 6021 5861 6022
* 64 6010
* 6008 6010
+ 6024 6025
* 5865 5347
* 6012 5347
+ 6027 6028
= 6029 1
+ 6016 6025
+ 6018 6028
= 6032 6019
= 6028 1
+ 5844 5847
+ 6035 5848
+ 5869 5872
+ 6037 1
+ 5869 5905
= 6038 6039
spec 5970 5847 5971
spec 6040 5848 6041
* 5844 6010
* 17 6010
+ 6043 6044
* 5869 5347
* 117 5347
+ 6046 6047
= 6048 1
+ 6035 6044
+ 6037 6047
= 6051 6038
= 6047 1
+ 5201 5843
* 117 51
+ 6055 5868
= 6056 5923
spec 53 17 1213
refl 6054
law 6059
subst 6057 5201 17 6058 6060
* 117 238
+ 6055 650
= 6062 6063
* 132 8
* 132 5
+ 6066 5712
= 6065 6067
all 6068
spec 74 17 1213
spec 6069 51 6070
spec 6064 117 6071
subst 6053 6054 5848 6061 6072
refl 6050
law 6074
subst 6052 6044 5848 6073 6075
+ 1 6047
= 6048 6077
= 6046 1
* 5844 51
* 5844 117
+ 6080 6081
* 5869 51
* 5869 132
+ 6083 6084
= 6085 1
+ 5844 6081
+ 5869 6084
= 6088 5898
= 6084 1
* 5843 117
* 1 6091
* 5868 132
* 5 6093
= 6094 59
* 5868 1
* 117 5712
= 6096 6097
* 6066 1
* 132 59
= 6099 6100
all 6101
spec 86 17 1213
spec 6102 117 6103
spec 6098 117 6104
refl 6092
law 6106
subst 6095 6091 5846 6105 6107
* 5869 1
* 5 6096
= 6109 6110
spec 85 5843 5709
spec 6111 117 6112
subst 6090 6092 5847 6108 6113
refl 6087
law 6115
subst 6089 6081 5847 6114 6116
+ 1 6084
= 6085 6118
spec 53 5844 1213
refl 6082
law 6121
subst 6119 6080 5844 6120 6122
subst 6086 6087 6035 6117 6123
* 5869 238
+ 6083 6109
= 6125 6126
* 5965 8
* 5965 5
* 5965 1
+ 6129 6130
= 6128 6131
all 6132
spec 74 5844 1213
spec 6133 51 6134
spec 6127 117 6135
subst 6079 6082 6035 6124 6136
refl 6045
law 6138
subst 6078 6043 6035 6137 6139
subst 6049 6050 6036 6076 6140
* 6012 1
+ 6109 650
= 6142 6143
* 5966 1
+ 6130 59
= 6145 6146
all 6147
spec 80 5844 1213
spec 6148 17 6149
spec 6144 6010 6150
subst 6034 6045 6036 6141 6151
subst 6034 6036 5861 6042 6152
refl 6031
law 6154
subst 6033 6025 5861 6153 6155
+ 1 6028
= 6029 6157
= 6027 1
* 64 51
* 64 117
+ 6160 6161
* 5865 51
* 5865 132
+ 6163 6164
= 6165 1
+ 64 6161
+ 5865 6164
= 6168 5884
* 5865 1
* 5 70
= 6170 6171
spec 85 5 5709
spec 6172 117 6173
refl 6167
law 6175
subst 6169 6161 5842 6174 6176
+ 1 6164
= 6165 6178
spec 53 64 1213
refl 6162
law 6181
subst 6179 6160 64 6180 6182
subst 6166 6167 6016 6177 6183
* 5865 238
+ 6163 6170
= 6185 6186
* 5843 8
* 5843 5
* 5843 1
+ 6189 6190
= 6188 6191
all 6192
spec 74 64 1213
spec 6193 51 6194
spec 6187 117 6195
subst 6159 6162 6016 6184 6196
refl 6026
law 6198
subst 6158 6024 6016 6197 6199
subst 6030 6031 6017 6156 6200
* 6013 1
+ 6170 6142
= 6202 6203
* 5917 1
+ 6190 59
= 6205 6206
all 6207
spec 80 64 1213
spec 6208 6008 6209
spec 6204 6010 6210
subst 6015 6026 6017 6201 6211
subst 6015 6017 5863 6023 6212
* 6009 277
* 6013 232
= 6215 6202
= 232 1
+ 117 51
spec 5605 51 5606
= 1 5379
= 5379 1
+ 117 0
s 6222
= 5387 198
add0 117
law 6225
refl 6223
law 6227
subst 6224 6222 117 6226 6228
addS 117 0
law 6230
subst 6221 6223 277 6229 6231
refl 6218
law 6233
subst 6220 6218 277 6232 6234
subst 6217 6218 6010 6219 6235
refl 6214
law 6237
subst 6216 277 6010 6236 6238
* 1 232
= 5856 6240
= 5855 1
+ 64 5844
+ 6243 17
+ 5865 5869
+ 6245 1
+ 5865 5898
= 6246 6247
spec 6001 5844 6002
spec 6248 17 6249
= 5855 3632
= 5854 1
* 1 5908
* 5 25
+ 5865 59
= 6254 6255
spec 73 5 5252
spec 6256 5843 6257
= 5854 59
= 5837 1
= 5837 42
= 5712 5704
spec 66 117 1213
spec 6262 17 6263
refl 885
law 6265
subst 6261 795 5843 6264 6266
subst 6260 5917 5908 5926 6267
refl 888
law 6269
subst 6259 885 5908 6268 6270
subst 6252 6253 6243 6258 6271
refl 889
law 6273
subst 6251 888 6243 6272 6274
subst 6242 6244 6009 6250 6275
refl 890
law 6277
subst 6241 889 6009 6276 6278
subst 6007 6214 6011 6239 6279
subst 6007 6011 5863 6213 6280
refl 891
law 6282
subst 6006 890 5863 6281 6283
subst 5859 5864 5853 6005 6284
subst 5858 891 5853 6285 6283
+ 5847 5908
+ 5844 6287
+ 5842 6288
+ 64 6289
+ 17 6290
+ 17 5868
+ 5872 6292
+ 5869 6293
+ 5867 6294
+ 5865 6295
+ 117 6296
= 6297 1
+ 17 6289
+ 64 6299
+ 117 6295
+ 5865 6301
= 6302 5884
= 6301 1
+ 17 6288
+ 5842 6305
+ 117 6294
+ 5867 6307
= 6308 5891
= 6307 1
+ 17 6287
+ 5844 6311
+ 117 6293
+ 5869 6313
= 6314 5898
= 6313 1
+ 5847 5909
+ 117 6292
+ 5872 6318
= 6319 5905
refl 6317
law 6321
subst 6320 5909 5849 5916 6322
+ 117 5905
+ 5872 118
= 6324 6325
spec 5913 5847 5914
spec 6326 5908 6327
subst 6316 6317 5850 6323 6328
refl 6312
law 6330
subst 6315 6311 5850 6329 6331
+ 117 5898
+ 5869 118
= 6333 6334
spec 5913 5844 5914
spec 6335 6287 6336
subst 6310 6312 5851 6332 6337
refl 6306
law 6339
subst 6309 6305 5851 6338 6340
+ 117 5891
+ 5867 118
= 6342 6343
spec 5913 5842 5914
spec 6344 6288 6345
subst 6304 6306 5852 6341 6346
refl 6300
law 6348
subst 6303 6299 5852 6347 6349
+ 117 5884
+ 5865 118
= 6351 6352
spec 5913 64 5914
spec 6353 6289 6354
subst 6298 6300 5853 6350 6355
= 5839 118
= 5838 1
* 1 117
+ 1 6359
+ 51 6360
* 6361 5908
* 5 132
+ 5 6363
+ 51 6364
* 6365 6292
= 6366 1
+ 5842 6035
+ 64 6368
+ 5908 6369
+ 5867 6037
+ 5865 6371
+ 6292 6372
= 6373 1
+ 5847 5843
+ 5844 6375
+ 5842 6376
+ 64 6377
+ 5 6378
+ 5872 5868
+ 5869 6380
+ 5867 6381
+ 5865 6382
+ 17 6383
= 6384 1
+ 5 6377
+ 64 6386
+ 17 6382
+ 5865 6388
= 6389 5884
= 6388 1
+ 5 6376
+ 5842 6392
+ 17 6381
+ 5867 6394
= 6395 5891
= 6394 1
+ 5 6375
+ 5844 6398
+ 17 6380
+ 5869 6400
= 6401 5898
+ 17 5905
+ 5872 25
= 6403 6404
spec 5458 5847 5459
spec 6405 5843 6406
refl 6399
law 6408
subst 6402 6398 6287 6407 6409
+ 17 5898
+ 5869 25
= 6411 6412
spec 5458 5844 5459
spec 6413 6375 6414
subst 6397 6399 6288 6410 6415
refl 6393
law 6417
subst 6396 6392 6288 6416 6418
+ 17 5891
+ 5867 25
= 6420 6421
spec 5458 5842 5459
spec 6422 6376 6423
subst 6391 6393 6289 6419 6424
refl 6387
law 6426
subst 6390 6386 6289 6425 6427
+ 17 5884
+ 5865 25
= 6429 6430
spec 5458 64 5459
spec 6431 6377 6432
subst 6385 6387 6290 6428 6433
+ 5843 6369
+ 5 6435
+ 5868 6372
+ 17 6437
= 6438 25
= 6437 1
+ 5843 6368
+ 64 6441
+ 5868 6371
+ 5865 6443
= 6444 5884
= 6443 1
+ 5843 6035
+ 5842 6447
+ 5868 6037
+ 5867 6449
= 6450 5891
= 6449 1
+ 5843 5847
+ 5844 6453
+ 5868 5872
+ 5869 6455
= 6456 5898
spec 5924 5847 5925
refl 6454
law 6459
subst 6457 6453 6375 6458 6460
+ 5868 5898
+ 5869 5922
= 6462 6463
+ 5025 8
+ 5025 1
+ 5 6466
= 6465 6467
all 6468
spec 34 5843 1213
spec 6469 5844 6470
spec 6464 5847 6471
subst 6452 6454 6376 6461 6472
refl 6448
law 6474
subst 6451 6447 6376 6473 6475
+ 5868 5891
+ 5867 5922
= 6477 6478
spec 6469 5842 6470
spec 6479 6035 6480
subst 6446 6448 6377 6476 6481
refl 6442
law 6483
subst 6445 6441 6377 6482 6484
+ 5868 5884
+ 5865 5922
= 6486 6487
spec 6469 64 6470
spec 6488 6368 6489
subst 6440 6442 6378 6485 6490
refl 6436
law 6492
subst 6439 6435 6378 6491 6493
+ 6292 1
+ 17 5922
= 6495 6496
spec 5103 5843 5104
spec 6497 6369 6498
subst 6374 6436 6379 6494 6499
subst 6374 6379 6290 6434 6500
* 51 5908
* 6360 5908
+ 6502 6503
* 51 6292
* 6364 6292
+ 6505 6506
= 6507 1
+ 5908 6503
+ 6292 6506
= 6510 6495
= 6506 1
+ 5842 5847
+ 6243 6513
+ 5867 5872
+ 6245 6515
= 6516 1
+ 5844 6513
+ 64 6518
+ 5869 6515
+ 5865 6520
= 6521 5884
+ 5869 5891
+ 5867 5898
= 6523 6524
+ 5965 1
+ 5 6526
= 5968 6527
all 6528
spec 34 5844 1213
spec 6529 5842 6530
spec 6525 5847 6531
refl 6519
law 6533
subst 6522 6518 6368 6532 6534
spec 6248 6513 6249
subst 6517 6519 6369 6535 6536
* 6359 5908
+ 6253 6538
* 5 6292
* 6363 6292
+ 6540 6541
= 6542 1
+ 6243 6538
+ 6245 6541
= 6545 6246
= 6541 1
* 6359 5
* 6359 5843
+ 6548 6549
* 6363 17
* 6363 5868
+ 6551 6552
= 6553 1
+ 5842 6549
+ 5867 6552
= 6556 5891
= 6552 1
* 117 5843
* 1 6559
* 132 5868
* 5 6561
= 6562 59
= 6561 1
* 795 117
* 5836 132
= 6566 5704
refl 6565
law 6568
subst 6567 795 5843 6264 6569
= 1 6566
* 5836 1
* 132 650
= 6572 6573
all 5726
spec 86 117 1213
spec 6575 17 6576
spec 6574 117 6577
subst 6571 6565 6559 6578 6569
subst 6564 6565 6091 6570 6579
subst 6564 6091 5846 6105 6580
refl 6560
law 6582
subst 6563 6559 5846 6581 6583
* 6363 1
* 5 5712
= 6585 6586
spec 85 117 5709
spec 6587 5843 6588
subst 6558 6560 5847 6584 6589
refl 6555
law 6591
subst 6557 6549 5847 6590 6592
+ 1 6552
= 6553 6594
= 6551 1
* 1 153
* 5 151
= 6598 59
spec 6262 5 6263
refl 6597
law 6601
subst 6599 153 5841 6600 6602
spec 6587 5 6588
subst 6596 6597 5842 6603 6604
refl 6550
law 6606
subst 6595 6548 5842 6605 6607
subst 6554 6555 6513 6593 6608
* 6363 25
+ 6551 6585
= 6610 6611
* 17 256
* 6613 8
* 6613 5
* 6613 1
+ 6615 6616
= 6614 6617
all 6618
spec 74 6359 1213
spec 6619 5 6620
spec 6612 5843 6621
subst 6547 6550 6513 6609 6622
refl 6544
law 6624
subst 6546 6538 6513 6623 6625
+ 1 6541
= 6542 6627
refl 6539
law 6629
subst 6628 6253 6243 6258 6630
subst 6543 6544 6514 6626 6631
* 6364 1
+ 59 6585
= 6633 6634
spec 79 6359 5278
spec 6635 5908 6636
subst 6512 6539 6514 6632 6637
subst 6512 6514 6369 6537 6638
refl 6509
law 6640
subst 6511 6503 6369 6639 6641
+ 1 6506
= 6507 6643
= 6505 1
* 51 5843
+ 374 6646
* 51 5868
+ 1934 6648
= 6649 1
+ 5 6646
+ 17 6648
= 6652 25
spec 56 5843 1213
refl 6651
law 6655
subst 6653 6646 5843 6654 6656
+ 1 6648
= 6649 6658
refl 6647
law 6660
subst 6659 374 5 1910 6661
subst 6650 6651 5908 6657 6662
* 51 25
+ 1934 55
= 6664 6665
* 51 8
+ 374 55
= 6667 6668
all 6669
spec 74 51 1213
spec 6670 5 6671
spec 6666 5843 6672
subst 6645 6647 5908 6663 6673
refl 6504
law 6675
subst 6644 6502 5908 6674 6676
subst 6508 6509 6370 6642 6677
* 6365 1
+ 55 6633
= 6679 6680
spec 5370 6360 5371
spec 6681 5908 6682
subst 6367 6504 6370 6678 6683
subst 6367 6370 6290 6501 6684
* 6361 885
* 6365 5837
= 6687 6679
refl 6686
law 6689
subst 6688 885 5908 6268 6690
* 1 5837
= 5838 6692
= 574 1
+ 6360 51
+ 6364 51
= 6696 1
+ 51 6359
+ 1 6698
+ 5 238
+ 51 8
= 6700 6701
spec 34 1 1213
spec 33 51 6703
spec 6702 6359 6704
+ 6359 51
+ 1 6706
+ 6363 51
+ 5 6708
= 6709 8
+ 6363 1
+ 1 6363
= 6711 6712
spec 15 6359 1213
spec 6713 51 6714
refl 6707
law 6716
subst 6710 6706 6698 6715 6717
+ 6364 1
+ 5 6711
= 6719 6720
spec 22 6359 5146
spec 6721 51 6722
subst 6697 6707 6699 6718 6723
subst 6697 6699 6361 6705 6724
s 6360
= 1 6696
+ 6360 0
s 6728
+ 6364 0
s 6730
= 6731 198
add0 6360
law 6733
refl 6729
law 6735
subst 6732 6728 6360 6734 6736
addS 6360 0
law 6738
subst 6697 6729 6726 6737 6739
refl 6695
law 6741
subst 6727 6695 6726 6740 6742
= 574 198
= 262 1
* 6010 1
* 5347 5
= 6747 1
+ 55 650
+ 374 6066
= 6750 1
+ 1 650
+ 5 6066
= 6753 8
spec 6262 1 6263
refl 6752
law 6756
subst 6754 650 6359 6755 6757
+ 1 6066
= 6750 6759
refl 6749
law 6761
subst 6760 55 1 5771 6762
subst 6751 6752 6360 6758 6763
* 5347 1
+ 55 5712
= 6765 6766
spec 5370 117 5371
spec 6767 1 6768
subst 6748 6749 6360 6764 6769
= 262 64
refl 282
law 6772
subst 6771 277 6010 6236 6773
subst 6745 6746 6360 6770 6774
refl 884
law 6776
subst 6744 282 6360 6775 6777
subst 6694 6726 6695 6743 6778
subst 6694 6695 6361 6725 6779
refl 886
law 6781
subst 6693 884 6361 6780 6782
subst 6358 6686 6362 6691 6783
subst 6358 6362 6290 6685 6784
refl 887
law 6786
subst 6357 886 6290 6785 6787
subst 5840 6291 5853 6356 6788
subst 5840 5853 891 6286 6789
gen 6790
gen 6791
gen 6792
gen 6793
mp 896 5835 6794
intro 6795
imp 865 4534
all 6797
imp 6798 89
all 6799
imp 6800 89
imp 209 6801
all 6802
spec 6802 1 1213
spec 97 1 1213
mp 97 6804 6805
intro 6806
imp 294 4534
all 6808
imp 6809 89
all 6810
imp 6811 89
imp 224 6812
imp 6802 6813
all 6814
= 7 0
imp 6816 89
all 6817
imp 6818 89
imp 6819 874
all 6820
imp 6821 89
all 6822
imp 6823 89
imp 102 6824
ind 6802
* 6 117
s 6827
* 6828 1
* 310 0
s 6830
= 6829 6831
imp 6832 89
all 6833
imp 6834 89
imp 6819 6835
all 6836
spec 6822 0 1213
spec 186 1 1213
imp 102 191
imp 392 6840
= 416 17
imp 6842 89
all 6843
imp 6844 89
imp 113 1573
imp 6845 6846
all 6847
spec 130 198 1213
spec 6848 0 6849
spec 6841 1 6850
mp 6819 6851 1213
spec 102 1 1213
mp 102 6852 6853
mp 185 6839 6854
intro 6855
dne 6856
intro 6857
gen 6858
mp 6837 6838 6859
intro 6860
intro 6861
mp 6825 6826 6862
spec 4470 5 4471
mp 107 6864 4473
mp 224 6865 1213
mp 209 1213 6866
= 7 232
imp 6868 89
all 6869
imp 6870 89
* 3947 17
s 6872
= 4544 6873
imp 6874 89
all 6875
imp 6876 89
imp 6871 6877
all 6878
imp 6879 89
all 6880
imp 6881 89
* 826 5
= 6883 4762
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
= 118 117
imp 6890 89
all 6891
imp 6892 89
* 940 5
= 6894 4774
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 1610 6901
imp 4700 6902
imp 3945 6903
imp 3938 6904
imp 3516 3995
imp 558 6906
all 6907
* 1017 5
s 4800
= 6909 6910
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 224 6917
imp 4076 6918
imp 6908 6919
imp 3991 6920
all 6921
= 238 509
imp 6923 89
all 6924
imp 6925 89
= 59 663
imp 6927 89
all 6928
imp 6929 89
imp 810 6930
imp 558 6931
all 6932
* 1049 5
* 3213 1
s 6935
= 6934 6936
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 224 6943
imp 821 6944
imp 6933 6945
imp 6926 6946
all 6947
all 6948
spec 842 117 1213
spec 6949 17 6950
spec 6922 17 6951
spec 6905 5 6952
mp 806 6953 1213
mp 817 6954 1213
spec 97 17 1213
mp 6893 6955 6956
mp 1071 6957 1213
= 7 257
imp 6959 89
all 6960
imp 6961 89
* 4905 17
s 6963
= 4937 6964
imp 6965 89
all 6966
imp 6967 89
imp 6962 6968
all 6969
imp 6970 89
all 6971
imp 6972 89
= 7 473
imp 6974 89
all 6975
imp 6976 89
* 4220 1
* 4251 17
s 6979
= 6978 6980
imp 6981 89
all 6982
imp 6983 89
imp 6977 6984
all 6985
imp 6986 89
all 6987
imp 6988 89
* 132 6964
+ 6990 17
* 4905 6991
s 6992
= 4937 6993
imp 6994 89
all 6995
imp 6996 89
imp 6962 6997
all 6998
* 17 4762
+ 7000 1
spec 6987 7001 1213
* 1049 1
= 7003 5
imp 7004 89
all 7005
imp 7006 89
s 5015
* 4598 7008
* 117 7008
+ 7010 5
* 3947 7011
s 7012
= 1 6993
* 4905 1
s 7015
* 132 7016
+ 7017 1
* 4905 7018
s 7019
* 4907 7016
= 7020 7021
* 4251 1
s 7023
* 5 7024
+ 7025 1
* 4251 7026
s 7027
* 4251 5
s 7029
* 7030 7024
= 7028 7031
all 7032
spec 853 3947 1213
spec 7033 117 7034
spec 7022 5 7035
refl 7013
law 7037
subst 7014 7013 7009 7036 7038
= 1 132
imp 7040 89
* 4907 6964
= 4937 7042
imp 7043 89
all 7044
imp 7045 89
* 4251 256
s 7047
= 7003 7048
imp 7049 89
all 7050
imp 7051 89
* 7048 5
= 7003 7053
imp 7054 89
all 7055
imp 7056 89
imp 7052 7057
= 4857 17
imp 7059 89
all 7060
imp 7061 89
= 4857 69
imp 7063 89
all 7064
imp 7065 89
imp 7062 7066
all 7067
* 198 472
s 7069
spec 661 7070 1213
spec 7068 4598 7071
spec 7058 7008 7072
= 6978 7048
imp 7074 89
all 7075
imp 7076 89
imp 4934 7077
spec 7078 1 1213
spec 215 1 1213
spec 214 132 7080
spec 760 1 1213
spec 759 132 7082
mp 6962 7083 1213
mp 1209 7081 7084
mp 7041 7085 1213
mp 1335 7079 7086
mp 4941 7073 7087
mp 7046 1213 7088
intro 7089
* 4251 117
s 7091
* 7048 7092
= 6978 7093
imp 7094 89
all 7095
imp 7096 89
refl 1
law 7098
subst 1229 1 132 1213 7099
* 473 663
s 7101
* 7102 1
= 7103 5
imp 7104 89
all 7105
imp 7106 89
* 7008 4598
= 1 7042
* 4907 1
* 1 4907
= 7110 7111
spec 66 4598 1213
spec 7112 7008 7113
refl 7009
law 7115
subst 7109 7009 7108 7114 7116
* 3183 1
= 7118 6964
imp 7119 89
all 7120
imp 7121 89
= 7103 7092
imp 7123 89
all 7124
imp 7125 89
* 7092 5
= 7103 7127
imp 7128 89
all 7129
imp 7130 89
imp 7126 7131
* 1239 1054
s 7133
* 7134 1
= 7135 17
imp 7136 89
all 7137
imp 7138 89
= 7135 69
imp 7140 89
all 7141
imp 7142 89
imp 7139 7143
all 7144
spec 661 3154 1213
spec 7145 7008 7146
spec 7132 4598 7147
* 3154 17
= 7149 7008
spec 7120 17 1213
mp 7150 7151 1213
intro 7152
mp 7122 7148 7153
subst 7107 7108 7009 7117 7154
subst 7097 132 1 7100 7155
mp 7046 1213 7156
intro 7157
mp 7041 7090 7158
intro 7159
dne 7160
subst 7007 7009 7013 7039 7161
intro 7162
gen 7163
mp 6999 7002 7164
intro 7165
mp 6989 1213 7166
intro 7167
gen 7168
mp 6886 1213 7169
intro 7170
dne 7171
mp 6973 1213 7172
intro 7173
gen 7174
mp 6889 6958 7175
intro 7176
dne 7177
mp 6882 1213 7178
intro 7179
gen 7180
mp 6800 6867 7181
intro 7182
dne 7183
intro 7184
intro 7185
gen 7186
mp 6815 6863 7187
mp 6803 6807 7188
intro 7189
intro 7190
gen 7191
gen 7192
mp 883 6796 7193
intro 7194
s 153
* 17 7196
+ 7197 5
* 117 7198
s 7199
= 7200 1
* 17 17
* 5 7202
* 1 7203
* 1 17
+ 7205 5865
+ 7204 7206
+ 51 7207
s 795
* 7209 7196
= 1 7210
= 7210 1
+ 51 5865
+ 51 7205
* 7213 7214
+ 51 5843
+ 51 5841
* 7216 7217
= 7218 1
+ 7204 5865
+ 7214 7220
* 5 5846
+ 7222 5843
+ 7217 7223
= 7224 1
+ 7205 7220
+ 51 7226
+ 5841 7223
+ 51 7228
= 7229 238
+ 7222 1
+ 5841 7231
+ 5841 1
+ 7222 7233
= 7232 7234
+ 5866 8
+ 5866 1
+ 5 7237
= 7236 7238
all 7239
spec 34 7205 1213
spec 7240 7204 7241
spec 7235 5865 7242
refl 7227
law 7244
subst 7230 7226 7207 7243 7245
+ 7217 1
+ 51 7233
= 7247 7248
+ 5366 1
= 7250 6701
all 7251
spec 23 51 1213
spec 7252 7205 7253
spec 7249 7220 7254
subst 7225 7227 7208 7246 7255
* 51 7214
* 5865 7214
+ 7257 7258
* 51 7217
* 5843 7217
+ 7260 7261
= 7262 1
+ 7214 7258
+ 7217 7261
= 7265 7247
= 7261 1
+ 5865 7204
+ 5843 1
+ 1 5843
= 7269 7270
spec 15 5865 1213
spec 7271 7204 7272
* 5865 7205
+ 6163 7274
* 5843 51
* 5843 5841
+ 7276 7277
= 7278 1
+ 5865 7274
+ 5843 7277
= 7281 7269
= 7277 1
* 1 7202
* 5 7284
* 5 5845
* 17 7286
= 7287 1
* 64 7202
spec 6172 7202 6173
* 59 7202
* 69 5845
* 1 5845
= 7292 7293
= 70 7205
spec 66 5 1213
spec 7295 1 7296
refl 7291
law 7298
subst 7294 59 64 7297 7299
= 1 7292
* 153 1
* 117 59
= 7302 7303
all 7304
spec 86 5 1213
spec 7305 1 7306
spec 84 7202 7307
subst 7301 7291 7285 7308 7299
subst 7288 7291 7289 7300 7309
subst 7288 7289 7204 7290 7310
* 17 7205
* 5 7312
* 117 5841
* 17 7314
= 7315 70
= 7314 1
* 7205 17
* 5841 1
* 5 650
= 7319 7320
spec 85 17 5709
spec 7321 17 7322
* 70 17
* 153 117
= 7325 6359
= 650 6359
spec 66 17 1213
spec 7327 1 7328
refl 7324
law 7330
subst 7326 70 7205 7329 7331
= 1 7325
spec 6102 1 6103
spec 7304 17 7334
subst 7333 7324 7312 7335 7331
subst 7317 7324 7318 7332 7336
subst 7317 7318 7284 7323 7337
refl 7313
law 7339
subst 7316 7312 7284 7338 7340
* 17 650
= 6190 7342
spec 7305 17 7306
spec 7343 7205 7344
subst 7283 7313 7285 7341 7345
subst 7283 7285 7204 7311 7346
refl 7280
law 7348
subst 7282 7274 7204 7347 7349
+ 1 7277
= 7278 7351
spec 53 5865 1213
refl 7275
law 7354
subst 7352 6163 5865 7353 7355
subst 7279 7280 7268 7350 7356
* 5843 238
+ 7276 6190
= 7358 7359
* 5868 8
* 5868 5
+ 7362 6096
= 7361 7363
all 7364
spec 74 5865 1213
spec 7365 51 7366
spec 7360 7205 7367
subst 7267 7275 7268 7357 7368
subst 7267 7268 7220 7273 7369
refl 7264
law 7371
subst 7266 7258 7220 7370 7372
+ 1 7261
= 7262 7374
= 7260 1
* 51 7205
+ 1641 7377
* 51 5841
+ 1641 7379
= 7380 1
+ 51 7377
+ 51 7379
= 7383 238
spec 56 7205 1213
refl 7382
law 7386
subst 7384 7377 7205 7385 7387
+ 1 7379
= 7380 7389
refl 7378
law 7391
subst 7390 1641 51 1642 7392
subst 7381 7382 7214 7388 7393
* 51 238
+ 1641 55
= 7395 7396
spec 6670 51 6671
spec 7397 7205 7398
subst 7376 7378 7214 7394 7399
refl 7259
law 7401
subst 7375 7257 7214 7400 7402
subst 7263 7264 7221 7373 7403
* 7216 1
+ 55 6190
= 7405 7406
spec 5370 5865 5371
spec 7407 7214 7408
subst 7219 7259 7221 7404 7409
subst 7219 7221 7208 7256 7410
* 7213 844
* 7216 7196
= 7413 7405
= 7196 1
+ 7205 51
+ 1 5841
= 7233 7417
spec 15 7205 1213
spec 7418 51 7419
s 7205
+ 5841 51
= 1 7422
= 7422 1
+ 7205 0
s 7425
+ 5841 0
s 7427
= 7428 198
add0 7205
law 7430
refl 7426
law 7432
subst 7429 7425 7205 7431 7433
addS 7205 0
law 7435
subst 7424 7426 7421 7434 7436
refl 7416
law 7438
subst 7423 7416 7421 7437 7439
= 7196 198
refl 844
law 7442
subst 7441 70 7205 7329 7443
subst 7415 7421 7416 7440 7444
subst 7415 7416 7214 7420 7445
refl 7412
law 7447
subst 7414 844 7214 7446 7448
* 1 7196
= 7210 7450
= 7209 1
+ 5865 51
spec 7271 51 7272
s 5865
+ 5843 51
= 1 7456
= 7456 1
+ 5865 0
s 7459
+ 5843 0
s 7461
= 7462 198
add0 5865
law 7464
refl 7460
law 7466
subst 7463 7459 5865 7465 7467
addS 5865 0
law 7469
subst 7458 7460 7455 7468 7470
refl 7453
law 7472
subst 7457 7453 7455 7471 7473
= 7209 198
spec 7327 5 7328
refl 849
law 7477
subst 7475 69 5865 7476 7478
subst 7452 7455 7453 7474 7479
subst 7452 7453 7213 7454 7480
refl 850
law 7482
subst 7451 849 7213 7481 7483
subst 7212 7412 7215 7449 7484
subst 7212 7215 7208 7411 7485
subst 7211 850 7208 7486 7483
+ 7207 51
+ 5841 5843
+ 7222 7489
+ 7490 51
= 7491 1
+ 51 7206
+ 7204 7493
+ 7222 238
+ 51 7231
= 7495 7496
* 17 5871
+ 7498 8
+ 7498 1
+ 5 7500
= 7499 7501
all 7502
spec 34 7204 1213
spec 7503 51 7504
spec 7497 7206 7505
+ 7206 51
+ 7204 7507
+ 7489 51
+ 7222 7509
= 7510 7231
= 7509 1
+ 7205 7213
+ 5841 238
= 7514 7248
spec 7240 51 7241
spec 7515 5865 7516
+ 7205 7453
+ 5841 7456
= 7519 7233
refl 7518
law 7521
subst 7520 7453 7213 7454 7522
+ 7489 1
+ 5841 7269
= 7524 7525
+ 5866 5
+ 7527 1
= 7528 7236
all 7529
spec 23 7205 1213
spec 7530 5865 7531
spec 7526 51 7532
subst 7512 7518 7513 7523 7533
subst 7512 7513 7493 7517 7534
refl 7508
law 7536
subst 7511 7507 7493 7535 7537
+ 7490 1
+ 7222 7524
= 7539 7540
+ 7498 5
+ 7542 1
= 7543 7499
all 7544
spec 23 7204 1213
spec 7545 7206 7546
spec 7541 51 7547
subst 7492 7508 7494 7538 7548
subst 7492 7494 7208 7506 7549
s 7207
= 1 7491
+ 7207 0
s 7553
+ 7490 0
s 7555
= 7556 198
add0 7207
law 7558
refl 7554
law 7560
subst 7557 7553 7207 7559 7561
addS 7207 0
law 7563
subst 7492 7554 7551 7562 7564
refl 7488
law 7566
subst 7552 7488 7551 7565 7567
= 7200 198
= 7199 1
* 1 5865
+ 7571 5
+ 1 7572
* 17 7573
* 5 5843
+ 7575 17
+ 5 7576
* 117 7577
= 7578 1
* 17 7572
+ 70 7580
* 117 7576
+ 153 7582
= 7583 1
+ 7205 7580
+ 5841 7582
= 7586 7233
= 7582 1
* 17 7571
+ 7589 69
* 117 7575
+ 7591 795
= 7592 1
+ 7204 69
+ 7222 795
= 7595 7231
refl 7594
law 7597
subst 7596 69 5865 7476 7598
+ 1 795
= 7592 7600
= 7591 1
* 17 5865
* 1 7603
* 5 6559
= 7605 59
= 6559 1
* 5865 17
spec 7343 17 7344
* 69 17
= 6565 6359
refl 7610
law 7612
subst 7611 69 5865 7476 7613
= 1 6565
* 795 1
* 117 70
= 7616 7617
spec 6102 5 6103
spec 7618 17 7619
subst 7615 7610 7603 7620 7613
subst 7607 7610 7608 7614 7621
subst 7607 7608 7203 7609 7622
refl 7604
law 7624
subst 7606 7603 7203 7623 7625
* 7205 5865
spec 7321 5865 7322
* 70 5865
* 153 5843
= 7630 5844
refl 7629
law 7632
subst 7631 70 7205 7329 7633
= 1 7630
spec 7304 5865 7334
subst 7635 7629 7589 7636 7633
subst 7602 7629 7627 7634 7637
subst 7602 7627 7604 7628 7638
subst 7602 7604 7204 7626 7639
refl 7590
law 7641
subst 7601 7589 7204 7640 7642
subst 7593 7594 7220 7599 7643
+ 7575 1
* 117 7645
+ 7591 650
= 7646 7647
spec 6069 7571 6070
spec 7648 5 7649
subst 7588 7590 7220 7644 7650
refl 7585
law 7652
subst 7587 7580 7220 7651 7653
+ 1 7582
= 7583 7655
refl 7581
law 7657
subst 7656 70 7205 7329 7658
subst 7584 7585 7226 7654 7659
spec 6069 1 6070
spec 5214 7572 7661
subst 7579 7581 7226 7660 7662
subst 7579 7226 7207 7243 7663
= 7199 650
= 7198 1
+ 7572 1
+ 7576 5
= 7668 1
+ 7571 13
+ 7575 8
+ 5 7645
= 7671 7672
* 17 5868
+ 7674 8
+ 7674 1
+ 5 7676
= 7675 7677
all 7678
spec 34 7571 1213
spec 7679 1 7680
spec 7673 5 7681
+ 7571 8
+ 7575 18
= 7684 7645
refl 7683
law 7686
subst 7685 8 13 5416 7687
+ 7576 1
+ 7575 25
= 7689 7690
+ 7674 5
+ 7692 1
= 7693 7675
all 7694
spec 23 7571 1213
spec 7695 5 7696
spec 7691 1 7697
subst 7669 7683 7670 7688 7698
subst 7669 7670 7573 7682 7699
= 7198 13
= 7197 1
* 5 7214
* 17 7217
= 7704 1
+ 5 7571
spec 4507 7571 4508
* 5 7205
+ 5198 7708
* 17 5841
+ 5201 7710
= 7711 1
+ 5 7708
+ 17 7710
= 7714 25
= 7710 1
* 64 17
spec 6172 17 6173
* 59 17
* 69 117
= 7720 6359
refl 7719
law 7722
subst 7721 59 64 7297 7723
= 1 7720
spec 84 17 7307
subst 7725 7719 7708 7726 7723
subst 7716 7719 7717 7724 7727
subst 7716 7717 7571 7718 7728
refl 7713
law 7730
subst 7715 7708 7571 7729 7731
+ 1 7710
= 7711 7733
refl 7709
law 7735
subst 7734 5198 5 5224 7736
subst 7712 7713 7706 7732 7737
spec 5231 7205 5232
subst 7705 7709 7706 7738 7739
subst 7705 7706 7572 7707 7740
= 7197 70
refl 845
law 7743
subst 7742 844 7214 7446 7744
subst 7702 7703 7572 7741 7745
refl 846
law 7747
subst 7701 845 7572 7746 7748
subst 7666 7667 7573 7700 7749
refl 847
law 7751
subst 7665 846 7573 7750 7752
subst 7570 7574 7207 7664 7753
refl 848
law 7755
subst 7569 847 7207 7754 7756
subst 7201 7551 7488 7568 7757
subst 7201 7488 7208 7550 7758
subst 7201 7208 850 7487 7759
gen 7760
gen 7761
gen 7762
mp 854 7195 7763
intro 7764
* 2490 5
* 3154 1
s 7767
= 7766 7768
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
= 58 256
imp 7776 89
all 7777
spec 3944 198 1213
spec 447 1 1213
mp 447 7779 7780
imp 986 191
imp 3823 7782
spec 6848 17 6849
spec 7783 117 7784
+ 198 5
= 7786 17
spec 863 5 1213
+ 6 17
= 7789 1
+ 51 13
+ 173 5
= 1 7792
= 7792 1
+ 51 17
+ 7795 5
= 7796 1
+ 51 18
= 7798 238
refl 6701
law 7800
subst 7799 8 13 5416 7801
+ 7795 1
+ 51 25
= 7803 7804
spec 7252 5 7253
spec 7805 1 7806
subst 7797 6701 7791 7802 7807
= 7792 13
= 173 1
+ 5 51
spec 4507 51 4508
+ 17 51
= 1 7813
= 7813 1
+ 5 0
s 7816
+ 17 0
s 7818
= 7819 198
add0 5
law 7821
refl 7817
law 7823
subst 7820 7816 5 7822 7824
addS 5 0
law 7826
subst 7815 7817 6 7825 7827
refl 7811
law 7829
subst 7814 7811 6 7828 7830
subst 7810 7811 5366 7812 7831
refl 7
law 7833
subst 7809 6 5366 7832 7834
subst 7794 7250 7791 7808 7835
subst 7793 7 7791 7836 7834
+ 238 5
spec 7252 1 7253
spec 7251 5 7839
= 7789 42
= 6 1
spec 15 1 1213
spec 14 51 7843
= 1 7811
= 7811 1
s 1799
= 7817 198
add0 1
law 7849
refl 7847
law 7851
subst 7848 1799 1 7850 7852
addS 1 0
law 7854
subst 7846 7847 198 7853 7855
refl 1817
law 7857
subst 7845 1817 198 7856 7858
subst 7842 1817 238 7844 7859
refl 7786
law 7861
subst 7841 198 238 7860 7862
subst 7790 7838 7791 7840 7863
subst 7790 7791 7 7837 7864
subst 7790 7 17 1213 7865
mp 7787 7788 7866
intro 7867
mp 865 7785 7868
mp 1200 7869 1213
mp 1610 7781 7870
* 4098 5
s 7118
= 7872 7873
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
* 2490 1
* 2489 2489
* 2489 7882
s 7883
= 7881 7884
imp 7885 89
all 7886
= 238 2489
imp 7888 89
all 7889
imp 7890 89
spec 793 822 1213
= 238 262
imp 7893 89
all 7894
imp 7895 89
imp 558 7896
imp 4708 7897
spec 565 173 1213
spec 7898 256 7899
mp 4704 7900 4739
mp 3991 7901 1213
mp 7891 7892 7902
* 257 663
s 7904
* 7905 5
s 7103
= 7906 7907
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
* 232 17
* 232 4097
* 7915 7916
+ 7917 5
* 4098 7918
= 7919 7873
imp 7920 89
all 7921
imp 7922 89
* 277 2489
* 2504 7924
+ 7925 1
spec 7912 7926 1213
* 2490 7926
* 3154 7925
s 7929
= 7928 7930
spec 7921 7925 1213
= 7919 1
* 2490 7925
+ 7934 7881
* 4098 7917
+ 7936 7872
= 7937 1
+ 7934 7884
* 4097 4097
* 4097 7940
s 7941
+ 7936 7942
= 7943 1
* 939 7925
s 7945
+ 7934 7946
* 3067 7917
s 7948
+ 7936 7949
= 7950 1
+ 2490 939
* 7952 7925
s 7953
+ 4098 3067
* 7955 7917
s 7956
* 1 7917
s 7958
= 7957 7959
= 1 3183
= 3183 1
+ 277 173
* 7963 472
s 7964
+ 232 277
* 7966 509
s 7967
= 7968 1
+ 2489 939
s 7970
= 1 7955
+ 4098 1
+ 4097 1
s 7974
= 7973 7975
spec 11 2489 1213
spec 7976 939 7977
refl 7952
law 7979
subst 7972 7952 7971 7978 7980
= 7968 198
* 7966 1
+ 265 282
= 7983 7984
+ 257 5
* 7986 1
* 257 1
+ 7988 59
= 7987 7989
all 7990
spec 80 277 1213
spec 7991 173 7992
spec 7985 472 7993
refl 7965
law 7995
subst 7982 7964 7970 7994 7996
subst 7969 7971 7952 7981 7997
* 1 509
s 7999
= 3183 8000
+ 277 17
s 8002
= 1 7966
addS 277 17
law 8005
refl 7963
law 8007
subst 8004 7963 8003 8006 8008
= 257 198
+ 232 117
= 1 8011
refl 8002
law 8013
subst 8012 8002 132 1213 8014
refl 232
law 8016
subst 8010 132 8002 8015 8017
subst 5378 8003 7963 8009 8018
refl 3154
law 8020
subst 8001 232 7963 8019 8021
subst 7962 7965 7952 7998 8022
subst 7961 3154 7952 8023 8021
refl 7954
law 8025
subst 7960 7952 3154 8024 8026
+ 7934 7945
s 8028
+ 7936 7948
s 8030
= 8031 198
= 1 7956
* 7955 1
* 4098 1
* 3067 1
+ 8035 8036
= 8034 8037
+ 7905 5
* 8039 1
* 7905 1
+ 8041 59
= 8040 8042
all 8043
spec 80 2490 1213
spec 8044 939 8045
spec 8038 7925 8046
refl 7953
law 8048
subst 8033 7953 8028 8047 8049
refl 8029
law 8051
subst 8032 8028 7953 8050 8052
addS 7934 7945
law 8054
subst 7951 8029 7954 8053 8055
subst 7951 7954 7930 8027 8056
+ 7936 198
= 7943 8058
= 1 7948
= 7948 1
* 173 2504
* 472 7924
* 8062 8063
* 509 7916
* 1 8065
= 8066 7941
* 277 7915
= 1 8068
= 8068 1
* 277 393
* 232 1883
= 8072 265
refl 8071
law 8074
subst 8073 393 472 1213 8075
+ 7575 5841
+ 5865 8077
+ 5 8078
= 1 8072
= 8072 1
+ 5 5865
* 6010 8082
* 5347 5848
= 8084 1
+ 8082 8077
+ 5848 1
+ 17 7269
= 8087 8088
spec 5103 5865 5104
spec 8089 8077 8090
* 51 8082
* 117 8082
+ 8092 8093
* 51 5848
* 132 5848
+ 8095 8096
= 8097 1
+ 8082 8093
+ 5848 8096
= 8100 8087
= 8096 1
+ 5841 7575
+ 1 5866
= 7237 8104
spec 15 5841 1213
spec 8105 7575 8106
* 117 5865
+ 153 8108
* 132 5843
+ 151 8110
= 8111 1
+ 5841 8108
+ 5866 8110
= 8114 7237
= 8110 1
* 5 795
* 17 5836
= 8118 70
refl 8117
law 8120
subst 8119 795 5843 6264 8121
* 5841 17
* 5866 1
* 17 5712
= 8124 8125
spec 7305 117 7306
spec 8126 17 8127
* 153 17
* 151 117
= 8130 6359
refl 8129
law 8132
subst 8131 153 5841 6600 8133
= 1 8130
* 151 1
* 132 70
= 8136 8137
spec 6575 5 6576
spec 8138 17 8139
subst 8135 8129 8108 8140 8133
subst 8116 8129 8123 8134 8141
subst 8116 8123 8117 8128 8142
subst 8116 8117 7575 8122 8143
refl 8113
law 8145
subst 8115 8108 7575 8144 8146
+ 1 8110
= 8111 8148
refl 8109
law 8150
subst 8149 153 5841 6600 8151
subst 8112 8113 8103 8147 8152
* 132 25
+ 151 5712
= 8154 8155
* 256 8
+ 5714 5363
= 8157 8158
all 8159
spec 74 117 1213
spec 8160 5 8161
spec 8156 5865 8162
subst 8102 8109 8103 8153 8163
subst 8102 8103 8077 8107 8164
refl 8099
law 8166
subst 8101 8093 8077 8165 8167
+ 1 8096
= 8097 8169
= 8095 1
* 51 5865
+ 374 8172
+ 1934 6646
= 8174 1
+ 5 8172
+ 17 6646
= 8177 25
spec 56 5865 1213
refl 8176
law 8180
subst 8178 8172 5865 8179 8181
+ 1 6646
= 8174 8183
refl 8173
law 8185
subst 8184 374 5 1910 8186
subst 8175 8176 8082 8182 8187
spec 6666 5865 6672
subst 8171 8173 8082 8188 8189
refl 8094
law 8191
subst 8170 8092 8082 8190 8192
subst 8098 8099 8086 8168 8193
spec 6767 8082 6768
subst 8085 8094 8086 8194 8195
subst 8085 8086 8079 8091 8196
* 6010 393
* 5347 1883
= 8199 6765
= 1883 1
* 7795 5
* 6010 17
= 8203 1
+ 374 69
+ 1934 795
= 8206 1
+ 5 69
+ 17 795
= 8209 25
refl 8208
law 8211
subst 8210 69 5865 7476 8212
= 8206 7600
refl 8205
law 8215
subst 8214 374 5 1910 8216
subst 8207 8208 8082 8213 8217
= 6746 6749
spec 5370 17 5371
spec 8219 5 8220
subst 8204 8205 8082 8218 8221
= 1883 7205
= 277 1
spec 3633 51 3634
= 1 6218
= 6218 1
= 6223 198
add0 17
law 8229
refl 7819
law 8231
subst 8228 7818 17 8230 8232
addS 17 0
law 8234
subst 8227 7819 173 8233 8235
refl 7813
law 8237
subst 8226 7813 173 8236 8238
subst 8224 7813 7795 8225 8239
refl 393
law 8241
subst 8223 173 7795 8240 8242
subst 8201 8202 8082 8222 8243
refl 8198
law 8245
subst 8200 393 8082 8244 8246
* 1 1883
= 8072 8248
subst 8249 277 6010 6236 8075
subst 8081 8198 8083 8247 8250
subst 8081 8083 8079 8197 8251
subst 8080 8071 8079 8252 8075
+ 5 5841
* 7795 8254
+ 17 5866
* 6010 8256
= 8257 1
+ 5865 7575
+ 8254 8259
+ 5843 7674
+ 8256 8261
= 8262 1
+ 5841 8259
+ 5 8264
+ 5866 8261
+ 17 8266
= 8267 25
= 8266 1
+ 5865 8103
+ 5866 7674
+ 5843 8271
= 8272 7269
refl 8270
law 8274
subst 8273 8103 8077 8107 8275
+ 5866 7269
+ 5843 7237
= 8277 8278
+ 5981 8
+ 5981 1
+ 5 8281
= 8280 8282
all 8283
spec 34 5841 1213
spec 8284 5865 8285
spec 8279 7575 8286
subst 8269 8270 8078 8276 8287
refl 8265
law 8289
subst 8268 8264 8078 8288 8290
+ 8256 1
+ 17 7237
= 8292 8293
spec 5103 5841 5104
spec 8294 8259 8295
subst 8263 8265 8079 8291 8296
* 51 8254
* 17 8254
+ 8298 8299
* 51 8256
* 117 8256
+ 8301 8302
= 8303 1
+ 8254 8299
+ 8256 8302
= 8306 8292
= 8302 1
+ 69 7710
* 117 5866
+ 795 8310
= 8311 1
+ 5865 7710
+ 5843 8310
= 8314 7269
= 8310 1
* 5865 117
spec 7343 117 7344
* 795 132
= 8319 5704
refl 7720
law 8321
subst 8320 69 5865 7476 8322
= 1 8319
spec 7618 117 7619
subst 8324 7720 7710 8325 8322
subst 8316 7720 8317 8323 8326
subst 8316 8317 7575 8318 8327
refl 8313
law 8329
subst 8315 7710 7575 8328 8330
+ 1 8310
= 8311 8332
refl 8309
law 8334
subst 8333 69 5865 7476 8335
subst 8312 8313 8259 8331 8336
* 117 25
+ 795 650
= 8338 8339
spec 6069 5 6070
spec 8340 5841 8341
subst 8308 8309 8259 8337 8342
refl 8305
law 8344
subst 8307 8299 8259 8343 8345
+ 1 8302
= 8303 8347
= 8301 1
+ 374 7379
* 51 5866
+ 1934 8351
= 8352 1
+ 5 7379
+ 17 8351
= 8355 25
spec 56 5841 1213
refl 8354
law 8358
subst 8356 7379 5841 8357 8359
+ 1 8351
= 8352 8361
refl 8350
law 8363
subst 8362 374 5 1910 8364
subst 8353 8354 8254 8360 8365
spec 6666 5841 6672
subst 8349 8350 8254 8366 8367
refl 8300
law 8369
subst 8348 8298 8254 8368 8370
subst 8304 8305 8260 8346 8371
spec 8219 8254 8220
subst 8258 8300 8260 8372 8373
subst 8258 8260 8079 8297 8374
* 7795 2504
* 6010 7915
= 8377 6746
= 7915 1
* 6010 5
* 5347 17
= 8381 1
+ 374 153
+ 1934 151
= 8384 1
+ 5 153
+ 17 151
= 8387 25
refl 8386
law 8389
subst 8388 153 5841 6600 8390
+ 1 151
= 8384 8392
refl 8383
law 8394
subst 8393 374 5 1910 8395
subst 8385 8386 8254 8391 8396
spec 6767 5 6768
subst 8382 8383 8254 8397 8398
= 7915 7205
refl 2504
law 8401
subst 8400 277 6010 6236 8402
subst 8379 8380 8254 8399 8403
refl 8376
law 8405
subst 8378 2504 8254 8404 8406
* 1 7915
= 8068 8408
refl 8062
law 8410
subst 8409 173 7795 8240 8411
subst 8070 8376 8255 8407 8412
subst 8070 8255 8079 8375 8413
subst 8070 8079 8071 8253 8414
subst 8070 8071 2489 8076 8415
subst 8069 8062 2489 8416 8411
* 4097 1
= 8418 7941
= 1 8065
= 8065 1
* 472 277
* 8422 2489
* 509 232
* 8424 4097
* 1 4097
= 8425 8426
* 509 1
= 8428 7999
spec 66 472 1213
spec 8429 277 8430
refl 8423
law 8432
subst 8427 8422 2489 8431 8433
= 1 8425
* 8424 1
* 509 265
= 8436 8437
* 663 5
* 8439 1
* 663 59
= 8440 8441
all 8442
spec 86 472 1213
spec 8443 277 8444
spec 8438 2489 8445
subst 8435 8423 8063 8446 8433
subst 8421 8423 7882 8434 8447
refl 8063
law 8449
subst 8420 8063 7882 8448 8450
refl 7883
law 8452
subst 8419 7882 8063 8451 8453
subst 8067 2489 8062 8417 8454
* 7915 1
* 3067 8456
* 8068 8428
= 8457 8458
* 3113 59
* 663 1
* 262 8461
= 8460 8462
all 8463
* 257 17
* 8465 59
* 517 70
= 8466 8467
all 8468
all 8469
spec 801 173 1213
spec 8470 472 8471
spec 8464 2504 8472
spec 8459 7924 8473
subst 8061 8064 7883 8455 8474
refl 7945
law 8476
subst 8060 7945 7883 8475 8477
refl 7939
law 8479
subst 8059 7883 7945 8478 8480
subst 7944 7947 7930 8057 8481
+ 7936 1
= 7937 8483
refl 7935
law 8485
subst 8484 7881 7884 1213 8486
subst 7938 7939 7930 8482 8487
+ 7917 1
* 4098 8489
+ 7936 8035
= 8490 8491
* 7905 8
+ 7906 8041
= 8493 8494
all 8495
spec 74 2490 1213
spec 8496 7925 8497
spec 8492 1 8498
subst 7933 7935 7930 8488 8499
mp 7931 7932 8500
intro 8501
mp 7923 7927 8502
intro 8503
mp 7914 1213 8504
intro 8505
gen 8506
mp 7887 7903 8507
intro 8508
dne 8509
mp 7880 1213 8510
intro 8511
gen 8512
mp 7778 7871 8513
intro 8514
dne 8515
mp 7775 1213 8516
intro 8517
gen 8518
mp 223 1213 8519
intro 8520
dne 8521
intro 8522
intro 8523
intro 8524
intro 8525
gen 8526
gen 8527
gen 8528
gen 8529
mp 843 7765 8530
intro 8531
* 5836 69
= 8533 1
* 117 83
* 117 69
* 132 8536
= 8537 1
* 117 6171
* 151 153
= 1 8540
spec 8138 70 8139
refl 797
law 8543
subst 8541 797 8539 8542 8544
= 8537 5712
= 8536 1
* 17 153
= 1 8548
= 8548 1
= 8548 70
refl 6171
law 8552
subst 8551 70 7205 7329 8553
subst 8550 7708 7571 7729 8554
subst 8549 6171 7571 8555 8553
* 17 64
= 8108 1
* 1 69
= 8117 59
refl 8559
law 8561
subst 8560 69 5865 7476 8562
* 7205 5
spec 7321 5 7322
* 70 5
= 8129 7205
refl 8566
law 8568
subst 8567 70 7205 7329 8569
= 1 8129
spec 7304 5 7334
subst 8571 8566 8557 8572 8569
subst 8558 8566 8564 8570 8573
subst 8558 8564 8559 8565 8574
subst 8558 8559 7571 8563 8575
= 8536 650
refl 83
law 8578
subst 8577 59 64 7297 8579
subst 8547 8557 7571 8576 8580
subst 8547 7571 6171 8556 8581
refl 8535
law 8583
subst 8546 83 6171 8582 8584
subst 8538 8539 797 8545 8585
spec 6574 59 6577
subst 8534 8535 797 8586 8587
gen 8588
gen 8589
gen 8590
gen 8591
mp 802 8532 8592
intro 8593
spec 784 1 1213
mp 558 8595 1213
* 17 7202
s 8597
= 544 8598
imp 8599 89
all 8600
imp 8601 89
s 59
* 6 8603
= 8604 788
spec 8600 8603 1213
s 64
* 198 8607
* 1 1
* 1 8609
s 8610
= 8608 8611
subst 1552 5 198 1213 1554
* 6 5
s 8614
* 2741 8615
= 8616 1
+ 8609 8610
+ 8609 8618
+ 8609 8619
+ 1 8620
+ 1 8621
+ 1 8622
+ 51 8623
+ 51 8624
* 198 198
* 198 8626
s 8627
* 6 6
* 6 8629
s 8630
= 1 8631
= 8631 1
+ 8624 51
+ 786 787
+ 786 8635
+ 786 8636
+ 5 8637
+ 5 8638
+ 5 8639
+ 51 8640
+ 8641 51
= 8642 1
+ 8623 51
+ 51 8644
+ 8640 51
+ 51 8646
= 8647 238
= 8646 1
+ 51 8622
+ 1 8650
spec 6702 8622 6704
+ 8622 51
+ 1 8653
+ 8639 51
+ 5 8655
= 8656 8
= 8655 1
+ 51 8621
+ 1 8659
spec 6702 8621 6704
+ 8621 51
+ 1 8662
+ 8638 51
+ 5 8664
= 8665 8
= 8664 1
+ 51 8620
+ 1 8668
spec 6702 8620 6704
+ 8620 51
+ 1 8671
+ 8637 51
+ 5 8673
= 8674 8
= 8673 1
+ 51 8619
+ 8609 8677
+ 786 238
+ 786 1
+ 51 8680
= 8679 8681
+ 7202 8
+ 7202 1
+ 5 8684
= 8683 8685
all 8686
spec 34 8609 1213
spec 8687 51 8688
spec 8682 8619 8689
+ 8619 51
+ 8609 8691
+ 8636 51
+ 786 8693
= 8694 8680
= 8693 1
+ 51 8618
+ 8609 8697
spec 8682 8618 8689
+ 8618 51
+ 8609 8700
+ 8635 51
+ 786 8702
= 8703 8680
= 8702 1
+ 51 8610
+ 8609 8706
spec 8682 8610 8689
+ 8610 51
+ 8609 8709
+ 787 51
+ 786 8711
= 8712 8680
+ 787 1
+ 1 787
= 8714 8715
spec 15 8610 1213
spec 8716 51 8717
refl 8710
law 8719
subst 8713 8709 8706 8718 8720
+ 8635 1
+ 786 8714
= 8722 8723
+ 7202 5
+ 8725 1
= 8726 8683
all 8727
spec 23 8609 1213
spec 8728 8610 8729
spec 8724 51 8730
subst 8705 8710 8707 8721 8731
subst 8705 8707 8697 8708 8732
refl 8701
law 8734
subst 8704 8700 8697 8733 8735
+ 8636 1
+ 786 8722
= 8737 8738
spec 8728 8618 8729
spec 8739 51 8740
subst 8696 8701 8698 8736 8741
subst 8696 8698 8677 8699 8742
refl 8692
law 8744
subst 8695 8691 8677 8743 8745
+ 8637 1
+ 786 8737
= 8747 8748
spec 8728 8619 8729
spec 8749 51 8750
subst 8676 8692 8678 8746 8751
subst 8676 8678 8668 8690 8752
refl 8672
law 8754
subst 8675 8671 8668 8753 8755
+ 8638 1
+ 5 8747
= 8757 8758
spec 22 8620 5146
spec 8759 51 8760
subst 8667 8672 8669 8756 8761
subst 8667 8669 8659 8670 8762
refl 8663
law 8764
subst 8666 8662 8659 8763 8765
+ 8639 1
+ 5 8757
= 8767 8768
spec 22 8621 5146
spec 8769 51 8770
subst 8658 8663 8660 8766 8771
subst 8658 8660 8650 8661 8772
refl 8654
law 8774
subst 8657 8653 8650 8773 8775
+ 8640 1
+ 5 8767
= 8777 8778
spec 22 8622 5146
spec 8779 51 8780
subst 8649 8654 8651 8776 8781
subst 8649 8651 8624 8652 8782
refl 8645
law 8784
subst 8648 8644 8624 8783 8785
+ 8641 1
+ 51 8777
= 8787 8788
spec 7252 8623 7253
spec 8789 51 8790
subst 8643 8645 8625 8786 8791
s 8624
= 1 8642
+ 8624 0
s 8795
+ 8641 0
s 8797
= 8798 198
add0 8624
law 8800
refl 8796
law 8802
subst 8799 8795 8624 8801 8803
addS 8624 0
law 8805
subst 8643 8796 8793 8804 8806
refl 8634
law 8808
subst 8794 8634 8793 8807 8809
= 8631 198
= 8630 1
+ 1 8609
+ 1 8813
+ 51 8814
* 238 8815
+ 5 786
+ 5 8817
+ 51 8818
* 5366 8819
= 8820 1
+ 1 8619
+ 8815 8822
+ 5 8636
+ 8819 8824
= 8825 1
+ 8814 8822
+ 51 8827
+ 8818 8824
+ 51 8829
= 8830 238
= 8829 1
+ 8813 8822
+ 1 8833
+ 8817 8824
+ 5 8835
= 8836 8
= 8835 1
+ 8609 8822
+ 1 8839
+ 786 8824
+ 5 8841
= 8842 8
+ 786 8
+ 5 8680
= 8844 8845
spec 8687 1 8688
spec 8846 8619 8847
refl 8840
law 8849
subst 8843 8839 8621 8848 8850
+ 8817 1
= 8852 8845
spec 22 8609 5146
spec 8853 8822 8854
subst 8838 8840 8622 8851 8855
refl 8834
law 8857
subst 8837 8833 8622 8856 8858
+ 8818 1
+ 5 8852
= 8860 8861
spec 22 8813 5146
spec 8862 8822 8863
subst 8832 8834 8623 8859 8864
refl 8828
law 8866
subst 8831 8827 8623 8865 8867
+ 8819 1
+ 51 8860
= 8869 8870
spec 7252 8814 7253
spec 8871 8822 8872
subst 8826 8828 8624 8868 8873
* 51 8815
* 1 8815
+ 8875 8876
* 51 8819
* 5 8819
+ 8878 8879
= 8880 1
+ 8815 8876
+ 8819 8879
= 8883 8869
= 8879 1
* 1 8814
+ 52 8886
* 5 8818
+ 5198 8888
= 8889 1
+ 1 8886
+ 5 8888
= 8892 8
= 8888 1
* 1 8813
+ 8609 8895
* 5 8817
+ 786 8897
= 8898 8680
* 5 8
+ 786 59
= 8900 8901
spec 73 1 5252
spec 8902 8609 8903
refl 8896
law 8905
subst 8899 8895 8618 8904 8906
spec 8902 8813 8903
subst 8894 8896 8619 8907 8908
refl 8891
law 8910
subst 8893 8886 8619 8909 8911
+ 1 8888
= 8889 8913
refl 8887
law 8915
subst 8914 52 1 5260 8916
subst 8890 8891 8822 8912 8917
spec 5267 8814 5268
subst 8885 8887 8822 8918 8919
refl 8882
law 8921
subst 8884 8876 8822 8920 8922
+ 1 8879
= 8880 8924
= 8878 1
* 51 8814
+ 1641 8927
* 51 8818
+ 1641 8929
= 8930 1
+ 51 8927
+ 51 8929
= 8933 238
= 8929 1
* 51 8813
+ 55 8936
* 51 8817
+ 374 8938
= 8939 1
+ 1 8936
+ 5 8938
= 8942 8
= 8938 1
* 51 8609
+ 55 8945
* 51 786
+ 374 8947
= 8948 1
+ 1 8945
+ 5 8947
= 8951 8
spec 56 8609 1213
refl 8950
law 8954
subst 8952 8945 8609 8953 8955
+ 1 8947
= 8948 8957
refl 8946
law 8959
subst 8958 55 1 5771 8960
subst 8949 8950 8813 8956 8961
spec 6670 1 6671
spec 6669 8609 8963
subst 8944 8946 8813 8962 8964
refl 8941
law 8966
subst 8943 8936 8813 8965 8967
+ 1 8938
= 8939 8969
refl 8937
law 8971
subst 8970 55 1 5771 8972
subst 8940 8941 8814 8968 8973
spec 6669 8813 8963
subst 8935 8937 8814 8974 8975
refl 8932
law 8977
subst 8934 8927 8814 8976 8978
+ 1 8929
= 8930 8980
refl 8928
law 8982
subst 8981 1641 51 1642 8983
subst 8931 8932 8815 8979 8984
spec 7397 8814 7398
subst 8926 8928 8815 8985 8986
refl 8877
law 8988
subst 8925 8875 8815 8987 8989
subst 8881 8882 8823 8923 8990
spec 5370 1 5371
spec 5369 8815 8992
subst 8821 8877 8823 8991 8993
subst 8821 8823 8624 8874 8994
* 238 8626
* 5366 8629
= 8997 5367
= 8629 1
* 238 238
* 5366 5366
= 9001 1
+ 238 8813
spec 7251 8813 7839
* 1 238
+ 7395 9005
* 51 5366
* 5 5366
+ 9007 9008
= 9009 1
+ 238 9005
+ 5366 9008
= 9012 7250
= 9008 1
+ 52 8609
+ 5198 786
+ 1 786
= 9016 9017
refl 9015
law 9019
subst 9018 52 1 5260 9020
spec 5267 1 5268
subst 9014 9015 8813 9021 9022
refl 9011
law 9024
subst 9013 9005 8813 9023 9025
+ 1 9008
= 9009 9027
= 9007 1
+ 1641 374
= 9030 1
+ 51 55
+ 51 374
= 9033 238
refl 9032
law 9035
subst 9034 55 1 5771 9036
+ 1 374
= 9030 9038
refl 7396
law 9040
subst 9039 1641 51 1642 9041
subst 9031 9032 238 9037 9042
spec 7397 1 7398
subst 9029 7396 238 9043 9044
refl 9006
law 9046
subst 9028 7395 238 9045 9047
subst 9010 9011 9003 9026 9048
spec 5369 238 8992
subst 9002 9006 9003 9049 9050
subst 9002 9003 8815 9004 9051
* 238 198
* 5366 6
= 9054 5367
refl 9053
law 9056
subst 9055 198 238 7860 9057
* 1 6
= 8629 9059
refl 8626
law 9061
subst 9060 198 238 7860 9062
subst 8999 9053 9000 9058 9063
subst 8999 9000 8815 9052 9064
refl 8996
law 9066
subst 8998 8626 8815 9065 9067
* 1 8629
= 8630 9069
refl 8627
law 9071
subst 9070 198 238 7860 9072
subst 8812 8996 8816 9068 9073
subst 8812 8816 8624 8995 9074
refl 8628
law 9076
subst 8811 8627 8624 9075 9077
subst 8633 8793 8634 8810 9078
subst 8633 8634 8625 8792 9079
subst 8632 8628 8625 9080 9077
+ 51 238
+ 51 8813
* 9082 9083
+ 51 5366
+ 51 8817
* 9085 9086
= 9087 1
+ 1 8822
+ 51 9089
+ 9083 9090
+ 5 8824
+ 51 9092
+ 9086 9093
= 9094 1
+ 8813 9090
+ 51 9096
+ 8817 9093
+ 51 9098
= 9099 238
= 9098 1
+ 8609 9090
+ 1 9102
+ 786 9093
+ 5 9104
= 9105 8
= 9104 1
+ 8609 9089
+ 51 9108
+ 786 9092
+ 51 9110
= 9111 238
= 9110 1
spec 8846 8822 8847
subst 9113 8840 8622 8851 9114
refl 9109
law 9116
subst 9112 9108 8622 9115 9117
spec 8682 9089 8689
subst 9107 9109 8650 9118 9119
refl 9103
law 9121
subst 9106 9102 8650 9120 9122
spec 8853 9090 8854
subst 9101 9103 8651 9123 9124
subst 9101 8651 8624 8652 9125
refl 9097
law 9127
subst 9100 9096 8624 9126 9128
+ 9086 1
+ 51 8852
= 9130 9131
spec 7252 8813 7253
spec 9132 9090 9133
subst 9095 9097 8625 9129 9134
* 51 9083
* 238 9083
+ 9136 9137
* 51 9086
* 5366 9086
+ 9139 9140
= 9141 1
+ 9083 9137
+ 9086 9140
= 9144 9130
= 9140 1
+ 1 8618
+ 9083 9147
+ 5 8635
+ 9086 9149
= 9150 1
+ 8813 9147
+ 51 9152
+ 8817 9149
+ 51 9154
= 9155 238
= 9154 1
+ 8609 9147
+ 1 9158
+ 786 9149
+ 5 9160
= 9161 8
spec 8846 8618 8847
refl 9159
law 9164
subst 9162 9158 8822 9163 9165
spec 8853 9147 8854
subst 9157 9159 9089 9166 9167
refl 9153
law 9169
subst 9156 9152 9089 9168 9170
spec 9132 9147 9133
subst 9151 9153 9090 9171 9172
* 1 9083
+ 9136 9174
* 5 9086
+ 9139 9176
= 9177 1
+ 9083 9174
+ 9086 9176
= 9180 9130
= 9176 1
+ 52 8895
+ 5198 8897
= 9184 1
+ 1 8895
+ 5 8897
= 9187 8
refl 9186
law 9189
subst 9188 8895 8618 8904 9190
+ 1 8897
= 9184 9192
refl 9183
law 9194
subst 9193 52 1 5260 9195
subst 9185 9186 9147 9191 9196
spec 5267 8813 5268
subst 9182 9183 9147 9197 9198
refl 9179
law 9200
subst 9181 9174 9147 9199 9201
+ 1 9176
= 9177 9203
= 9139 1
+ 1641 8936
+ 1641 8938
= 9207 1
+ 51 8936
+ 51 8938
= 9210 238
refl 9209
law 9212
subst 9211 8936 8813 8965 9213
= 9207 8969
refl 9206
law 9216
subst 9215 1641 51 1642 9217
subst 9208 9209 9083 9214 9218
spec 7397 8813 7398
subst 9205 9206 9083 9219 9220
refl 9175
law 9222
subst 9204 9136 9083 9221 9223
subst 9178 9179 9148 9202 9224
spec 5369 9083 8992
subst 9146 9175 9148 9225 9226
subst 9146 9148 9090 9173 9227
refl 9143
law 9229
subst 9145 9137 9090 9228 9230
+ 1 9140
= 9141 9232
refl 9138
law 9234
subst 9233 9136 9083 9221 9235
subst 9142 9143 9091 9231 9236
* 9085 1
+ 55 5367
= 9238 9239
spec 5370 238 5371
spec 9240 9083 9241
subst 9088 9138 9091 9237 9242
subst 9088 9091 8625 9135 9243
* 198 1
s 9245
* 9082 9246
* 9085 8615
= 9248 9238
= 8615 1
+ 8813 51
+ 8817 51
= 9252 1
+ 51 8609
+ 1 9254
spec 6702 8609 6704
+ 8609 51
+ 1 9257
+ 786 51
+ 5 9259
= 9260 8
= 8680 9017
spec 15 8609 1213
spec 9262 51 9263
refl 9258
law 9265
subst 9261 9257 9254 9264 9266
spec 8853 51 8854
subst 9253 9258 9255 9267 9268
subst 9253 9255 9083 9256 9269
s 8813
= 1 9252
+ 8813 0
s 9273
+ 8817 0
s 9275
= 9276 198
add0 8813
law 9278
refl 9274
law 9280
subst 9277 9273 8813 9279 9281
addS 8813 0
law 9283
subst 9253 9274 9271 9282 9284
refl 9251
law 9286
subst 9272 9251 9271 9285 9287
= 8615 198
= 8614 1
* 238 1
* 5366 5
= 9292 1
+ 55 8609
+ 374 786
= 9295 9017
refl 9294
law 9297
subst 9296 55 1 5771 9298
spec 5369 1 8992
subst 9293 9294 8813 9299 9300
= 8614 64
refl 9245
law 9303
subst 9302 198 238 7860 9304
subst 9290 9291 8813 9301 9305
refl 9246
law 9307
subst 9289 9245 8813 9306 9308
subst 9250 9271 9251 9288 9309
subst 9250 9251 9083 9270 9310
refl 9247
law 9312
subst 9249 9246 9083 9311 9313
* 1 8615
= 8616 9315
s 198
= 2741 1
+ 238 51
+ 5366 51
= 9320 1
+ 51 1817
+ 51 7811
= 9323 238
refl 9322
law 9325
subst 9324 1817 238 7844 9326
spec 7251 51 7839
subst 9321 9322 9082 9327 9328
s 238
= 1 9320
+ 238 0
s 9332
+ 5366 0
s 9334
= 9335 198
add0 238
law 9337
refl 9333
law 9339
subst 9336 9332 238 9338 9340
addS 238 0
law 9342
subst 9321 9333 9330 9341 9343
refl 9319
law 9345
subst 9331 9319 9330 9344 9346
= 2741 198
refl 9317
law 9349
subst 9348 198 238 7860 9350
subst 9318 9330 9319 9347 9351
subst 9318 9319 9082 9329 9352
* 9317 9246
refl 9354
law 9355
subst 9316 9317 9082 9353 9356
subst 8617 9247 9084 9314 9357
subst 8617 9084 8625 9244 9358
subst 8617 8625 8628 9081 9359
subst 8612 198 5 8613 9360
mp 8605 8606 9361
intro 9362
mp 8602 1213 9363
intro 9364
gen 9365
mp 201 8596 9366
intro 9367
dne 9368
intro 9369
gen 9370
mp 794 8594 9371
intro 9372
spec 203 1 1213
= 0 1
imp 9375 89
imp 558 9376
spec 194 0 1213
spec 9377 1 9378
mp 558 9379 1213
subst 1229 1 0 1213 7099
mp 9375 9380 9381
intro 9382
mp 197 9374 9383
intro 9384
gen 9385
mp 785 9373 9386
intro 9387
= 8 277
imp 9389 89
all 9390
imp 9391 89
imp 9392 769
imp 558 9393
all 9394
imp 9395 773
imp 9396 89
imp 9397 89
imp 558 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
imp 781 9403
all 9404
= 8 0
imp 9406 89
all 9407
imp 9408 89
imp 9409 769
imp 558 9410
all 9411
imp 9412 205
imp 9413 89
imp 9414 89
imp 558 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
ind 781
= 59 173
imp 9422 89
all 9423
imp 9424 89
imp 9409 9425
imp 558 9426
all 9427
imp 107 89
imp 9428 9429
imp 9430 89
imp 9431 89
imp 447 9432
imp 9433 89
spec 9418 198 1213
mp 447 1213 7780
= 238 0
imp 9437 89
all 9438
imp 9439 89
spec 186 0 1213
spec 1396 1 1397
spec 1395 0 9442
mp 558 9443 1213
mp 9409 9444 1213
mp 9440 9441 9445
intro 9446
dne 9447
intro 9448
intro 9449
gen 9450
mp 9428 1213 9451
mp 107 9452 4473
intro 9453
mp 9431 9436 9454
intro 9455
mp 9434 9435 9456
intro 9457
mp 9420 9421 9458
= 8 232
imp 9460 89
all 9461
imp 9462 89
imp 9463 769
imp 558 9464
all 9465
imp 986 89
imp 9466 9467
imp 9468 89
imp 9469 89
imp 558 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
* 5 173
= 238 9476
imp 9477 89
all 9478
imp 9479 89
* 17 277
= 59 9481
imp 9482 89
all 9483
imp 9484 89
imp 9392 9485
imp 558 9486
all 9487
= 118 9476
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
imp 9488 9493
imp 9494 89
imp 9495 89
imp 9480 9496
imp 9497 89
spec 9473 9059 1213
= 238 173
imp 9500 89
all 9501
imp 9502 89
spec 565 1 1213
spec 564 6 9504
mp 558 9505 1213
spec 447 5 1213
mp 9503 9506 9507
mp 9480 1213 9508
= 1 173
imp 9510 89
= 70 117
imp 9512 89
all 9513
imp 9514 89
= 70 153
imp 9516 89
all 9517
imp 9518 89
imp 9515 9519
spec 661 1 1213
spec 660 5 9521
spec 9520 173 9522
imp 810 858
imp 558 9524
spec 9525 1 1213
mp 558 9526 1213
spec 759 17 7082
spec 214 173 7080
mp 9392 9529 1213
mp 9511 9530 1213
mp 294 9528 9531
mp 765 9527 9532
mp 769 9523 9533
mp 9485 1213 9534
intro 9535
= 64 9476
spec 9483 5 1213
= 7205 9481
subst 1229 1 173 1213 7099
* 1 277
= 282 9541
spec 66 173 1213
spec 9542 5 9543
subst 9539 173 1 9540 9544
mp 9537 9538 9545
intro 9546
mp 9485 1213 9547
intro 9548
mp 9511 9536 9549
intro 9550
dne 9551
intro 9552
intro 9553
gen 9554
mp 9488 1213 9555
= 8 9476
imp 9557 89
all 9558
imp 9559 89
spec 3625 1 3626
spec 4649 9059 9561
mp 126 9562 1213
spec 608 1 1213
spec 607 6 9564
mp 9503 9565 9507
mp 9560 9563 9566
mp 9492 9556 9567
intro 9568
mp 9495 9509 9569
intro 9570
mp 9498 9499 9571
intro 9572
intro 9573
mp 126 1213 1213
intro 9575
intro 9576
mp 774 1213 9577
intro 9578
dne 9579
mp 126 9574 9580
intro 9581
mp 772 1213 1213
intro 9583
intro 9584
mp 774 1213 9585
intro 9586
dne 9587
mp 772 9582 9588
intro 9589
mp 775 1213 1213
intro 9591
intro 9592
mp 777 1213 9593
intro 9594
dne 9595
mp 775 9590 9596
intro 9597
mp 777 1213 3801
intro 9599
dne 9600
mp 558 9598 9601
intro 9602
mp 778 9603 1213
mp 9475 1213 9604
intro 9605
gen 9606
mp 780 1213 9607
intro 9608
dne 9609
intro 9610
gen 9611
mp 9405 9459 9612
gen 9613
mp 783 9388 9614
intro 9615
+ 7813 1
= 9617 7811
imp 9618 89
all 9619
imp 9620 89
= 5933 18
imp 9622 89
all 9623
imp 9624 89
imp 9625 4647
all 9626
spec 171 5 1213
spec 9627 1 9628
spec 169 51 9629
= 174 7811
imp 9631 89
all 9632
imp 9633 89
= 9617 173
imp 9635 89
all 9636
imp 9637 89
+ 6218 1
= 9639 277
imp 9640 89
all 9641
imp 9642 89
= 9639 5
imp 9644 89
all 9645
imp 9646 89
imp 1573 9647
imp 9643 9648
+ 5379 1
= 9650 17
imp 9651 89
all 9652
imp 9653 89
= 9650 5
imp 9655 89
all 9656
imp 9657 89
imp 113 9658
imp 9654 9659
all 9660
spec 130 7811 1213
spec 9661 6 9662
spec 9649 1817 9663
= 7811 6
imp 7815 9647
spec 115 7811 1213
spec 9666 6 9667
refl 6
law 9669
subst 9510 6 5366 7832 9670
subst 7815 5366 6 9671 7812
mp 9665 9668 9672
mp 9638 9664 9673
= 7 7811
imp 9675 89
all 9676
imp 9677 89
= 416 173
imp 9679 89
all 9680
imp 9681 89
imp 191 1573
imp 9682 9683
spec 1858 198 1859
spec 9684 1817 9685
mp 178 9686 1213
= 198 1817
imp 7842 191
spec 115 198 1213
spec 9689 1817 9690
subst 7845 1817 238 7844 7858
subst 7842 238 1817 9692 7860
mp 9688 9691 9693
mp 9678 9687 9694
mp 9634 9674 9695
mp 9621 9630 9696
intro 9697
gen 9698
gen 9699
mp 761 9616 9700
intro 9701
imp 197 126
imp 704 9703
spec 616 5 1213
spec 9704 1 9705
imp 1142 704
imp 1602 9707
imp 1266 613
imp 1522 9709
all 9710
= 233 1346
imp 9712 89
all 9713
imp 9714 89
+ 1351 132
= 17 9716
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
imp 9715 9721
imp 9722 89
imp 9723 89
imp 1343 9724
imp 9725 89
imp 9726 89
imp 388 9727
imp 9728 89
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
imp 9735 745
all 9736
all 9737
imp 1205 9738
spec 750 117 1213
spec 9739 17 9740
mp 137 9741 1213
spec 9711 5 9742
spec 9708 1 9743
mp 744 9744 1213
mp 543 9745 1213
mp 613 9706 9746
spec 1967 1 1968
mp 543 9748 1213
mp 558 9379 9749
mp 9375 9750 9381
intro 9751
mp 197 9747 9752
intro 9753
intro 9754
gen 9755
gen 9756
intro 9757
gen 9758
gen 9759
mp 758 9702 9760
intro 9761
+ 1054 256
= 174 9763
imp 9764 89
all 9765
imp 9766 89
imp 9767 412
all 9768
all 9769
s 4991
* 9771 5
s 9772
= 233 9773
imp 9774 89
all 9775
imp 9776 89
* 1 9773
+ 9778 132
= 17 9779
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
imp 9777 9784
imp 9785 89
imp 9786 89
imp 9770 9787
imp 9788 89
imp 9789 89
imp 388 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
+ 1293 472
= 174 9799
imp 9800 89
all 9801
imp 9802 89
imp 9803 412
all 9804
all 9805
+ 663 132
s 9807
* 9808 5
s 9809
= 416 9810
imp 9811 89
all 9812
imp 9813 89
* 1 9810
+ 9815 117
= 17 9816
imp 9817 89
all 9818
imp 9819 89
imp 9820 89
imp 9814 9821
imp 9822 89
imp 9823 89
imp 9806 9824
imp 9825 89
imp 9826 89
imp 388 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
= 5712 5
imp 9836 89
all 9837
imp 9838 89
imp 9835 9839
+ 1336 472
= 174 9841
imp 9842 89
all 9843
imp 9844 89
imp 9845 412
all 9846
all 9847
+ 1054 132
s 9849
* 9850 5
s 9851
= 416 9852
imp 9853 89
all 9854
imp 9855 89
* 1 9852
+ 9857 117
= 17 9858
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
imp 9856 9863
imp 9864 89
imp 9865 89
imp 9848 9866
imp 9867 89
imp 9868 89
imp 388 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
= 5363 5
imp 9878 89
all 9879
imp 9880 89
imp 9877 9881
all 9882
+ 2558 472
= 174 9884
imp 9885 89
all 9886
imp 9887 89
imp 9888 412
all 9889
all 9890
+ 1293 132
s 9892
* 9893 5
s 9894
= 416 9895
imp 9896 89
all 9897
imp 9898 89
* 1 9895
+ 9900 117
= 17 9901
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
imp 9899 9906
imp 9907 89
imp 9908 89
imp 9891 9909
imp 9910 89
imp 9911 89
imp 388 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
all 9918
imp 9919 89
imp 9920 704
all 9921
all 9922
imp 1328 9923
spec 709 132 1213
spec 9924 17 9925
mp 1602 9926 1213
spec 9883 1 9927
spec 9840 5 9928
imp 938 412
all 9930
all 9931
= 1561 2505
imp 9933 89
all 9934
imp 9935 89
* 1 2505
+ 9937 256
= 17 9938
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
imp 9936 9943
imp 9944 89
imp 9945 89
imp 9932 9946
imp 9947 89
imp 9948 89
imp 388 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
= 1 902
refl 133
law 9959
subst 9958 133 117 1213 9960
subst 9957 117 133 9961 1213
mp 9798 9929 9962
mp 654 1213 9963
intro 9964
gen 9965
mp 136 1213 9966
intro 9967
dne 9968
intro 9969
intro 9970
gen 9971
gen 9972
intro 9973
gen 9974
gen 9975
mp 751 9762 9976
intro 9977
+ 663 473
= 174 9979
imp 9980 89
all 9981
imp 9982 89
imp 9983 412
all 9984
all 9985
+ 472 232
s 9987
* 9988 5
s 9989
= 416 9990
imp 9991 89
all 9992
imp 9993 89
* 1 9990
+ 9995 117
= 17 9996
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
imp 9994 10001
imp 10002 89
imp 10003 89
imp 9986 10004
imp 10005 89
imp 10006 89
imp 388 10007
imp 10008 89
imp 10009 89
all 10010
imp 10011 89
imp 10012 89
all 10013
imp 10014 89
imp 10015 704
all 10016
imp 706 10017
all 10018
+ 509 0
= 174 10020
imp 10021 89
all 10022
imp 10023 89
imp 10024 412
all 10025
all 10026
* 5389 5
s 10028
= 416 10029
imp 10030 89
all 10031
imp 10032 89
* 1 10029
+ 10034 117
= 17 10035
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
imp 10033 10040
imp 10041 89
imp 10042 89
imp 10027 10043
imp 10044 89
imp 10045 89
imp 388 10046
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 10054 613
all 10055
ind 706
imp 1574 704
spec 619 5 1213
spec 10058 1 10059
imp 3458 89
imp 717 10061
imp 10062 89
imp 10063 89
imp 388 10064
imp 10065 89
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 1142 1574
imp 10072 10073
imp 1266 109
imp 1292 10075
all 10076
spec 648 17 1213
spec 10077 5 10078
spec 10074 1 10079
mp 644 10080 1213
= 233 2505
imp 10082 89
all 10083
imp 10084 89
+ 9937 132
= 17 10086
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
imp 10085 10091
imp 10092 89
imp 10093 89
imp 9932 10094
imp 10095 89
imp 10096 89
imp 388 10097
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
subst 10105 7818 17 8230 1213
mp 543 10081 10106
mp 109 10060 10107
intro 10108
gen 10109
mp 10056 10057 10110
+ 1054 509
= 174 10112
imp 10113 89
all 10114
imp 10115 89
imp 10116 412
all 10117
all 10118
+ 509 256
s 10120
* 10121 5
s 10122
= 416 10123
imp 10124 89
all 10125
imp 10126 89
* 1 10123
+ 10128 117
= 17 10129
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
imp 10127 10134
imp 10135 89
imp 10136 89
imp 10119 10137
imp 10138 89
imp 10139 89
imp 388 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
s 138
* 10149 1
= 5 10150
imp 10151 89
imp 10148 10152
imp 10153 89
imp 10154 89
all 10155
s 664
= 174 10157
imp 10158 89
all 10159
imp 10160 89
imp 10161 412
all 10162
all 10163
s 673
* 10165 5
s 10166
= 416 10167
imp 10168 89
all 10169
imp 10170 89
* 1 10167
+ 10172 117
= 17 10173
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
imp 10171 10178
imp 10179 89
imp 10180 89
imp 10164 10181
imp 10182 89
imp 10183 89
imp 388 10184
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
s 10112
= 174 10193
imp 10194 89
all 10195
imp 10196 89
imp 10197 412
all 10198
all 10199
s 10121
* 10201 5
s 10202
= 416 10203
imp 10204 89
all 10205
imp 10206 89
* 1 10203
+ 10208 117
= 17 10209
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
imp 10207 10214
imp 10215 89
imp 10216 89
imp 10200 10217
imp 10218 89
imp 10219 89
imp 388 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
+ 1293 663
= 174 10229
imp 10230 89
all 10231
imp 10232 89
imp 10233 412
all 10234
all 10235
* 10157 5
s 10237
= 416 10238
imp 10239 89
all 10240
imp 10241 89
* 1 10238
+ 10243 117
= 17 10244
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
imp 10242 10249
imp 10250 89
imp 10251 89
imp 10236 10252
imp 10253 89
imp 10254 89
imp 388 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
+ 256 117
s 10264
* 10265 1
= 5 10266
imp 10267 89
imp 10263 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 10228 10273
spec 553 140 1213
spec 10274 1 10275
+ 117 6
s 140
+ 132 173
= 10279 1
+ 5 117
+ 51 10281
= 1 10149
= 10149 1
+ 10281 51
+ 17 132
+ 10286 51
= 10287 1
+ 5 6010
+ 17 238
= 10290 7804
spec 5458 51 5459
spec 10291 117 10292
+ 5 6218
+ 17 5379
= 10295 25
refl 10294
law 10297
subst 10296 6218 6010 6219 10298
+ 10286 1
+ 17 133
= 10300 10301
spec 5103 117 5104
spec 10302 51 10303
subst 10288 10294 10289 10299 10304
subst 10288 10289 10282 10293 10305
s 10281
= 1 10287
+ 10281 0
s 10309
+ 10286 0
s 10311
= 10312 198
add0 10281
law 10314
refl 10310
law 10316
subst 10313 10309 10281 10315 10317
addS 10281 0
law 10319
subst 10288 10310 10307 10318 10320
refl 10285
law 10322
subst 10308 10285 10307 10321 10323
= 10149 198
spec 5605 5 5606
refl 10278
law 10327
subst 10325 140 10281 10326 10328
subst 10284 10307 10285 10324 10329
subst 10284 10285 10282 10306 10330
subst 10283 10278 10282 10331 10328
+ 117 5366
+ 132 7795
= 10334 1
+ 51 140
+ 51 138
= 10337 238
refl 10336
law 10339
subst 10338 140 10281 10326 10340
+ 132 238
+ 51 133
= 10342 10343
spec 5617 51 5618
spec 10344 5 10345
subst 10335 10336 10282 10341 10346
= 10279 133
refl 10277
law 10349
subst 10348 6 5366 7832 10350
subst 10280 10333 10282 10347 10351
subst 10280 10282 10278 10332 10352
subst 10105 10277 10278 10353 1213
mp 10192 10276 10354
= 5712 17
imp 10356 89
all 10357
imp 10358 89
subst 1552 5 10150 1213 1554
* 1 10149
* 5 10265
= 10362 1
+ 7205 5704
+ 1 10364
* 10265 5
= 1 10366
= 10366 1
+ 51 10286
* 10369 1
+ 117 256
+ 51 10371
* 10372 5
= 10373 1
* 10286 1
+ 55 10375
* 10371 5
+ 374 10377
= 10378 1
+ 1 10375
+ 5 10377
= 10381 8
= 10377 1
+ 70 5712
+ 153 5714
= 10385 1
+ 7205 5712
+ 5841 5714
= 10388 7233
refl 10387
law 10390
subst 10389 5712 5704 5719 10391
+ 1 5714
= 10385 10393
refl 10384
law 10395
subst 10394 70 7205 7329 10396
subst 10386 10387 10364 10392 10397
* 10371 1
+ 650 5363
= 10399 10400
* 3434 1
+ 5712 59
= 10402 10403
all 10404
spec 80 17 1213
spec 10405 132 10406
spec 10401 1 10407
subst 10383 10384 10364 10398 10408
refl 10380
law 10410
subst 10382 10375 10364 10409 10411
+ 1 10377
= 10378 10413
refl 10376
law 10415
subst 10414 55 1 5771 10416
subst 10379 10380 10365 10412 10417
* 10372 1
+ 55 10399
= 10419 10420
spec 5370 10286 5371
spec 10421 1 10422
subst 10374 10376 10365 10418 10423
= 10366 64
= 10265 1
+ 10371 51
= 10427 1
+ 17 5347
+ 117 238
+ 51 118
= 10430 10431
spec 5913 51 5914
spec 10432 132 10433
+ 117 5303
= 10435 118
refl 10295
law 10437
subst 10436 5379 5347 5383 10438
+ 10371 1
+ 117 1201
= 10440 10441
spec 5935 132 5936
spec 10442 51 10443
subst 10428 10295 10429 10439 10444
subst 10428 10429 10369 10434 10445
s 10286
= 1 10427
+ 10371 0
s 10449
= 10450 198
add0 10286
law 10452
refl 10312
law 10454
subst 10451 10311 10286 10453 10455
addS 10286 0
law 10457
subst 10428 10312 10447 10456 10458
refl 10287
law 10460
subst 10448 10287 10447 10459 10461
= 10265 198
spec 5381 17 5382
refl 10149
law 10465
subst 10463 138 10286 10464 10466
subst 10426 10447 10287 10462 10467
subst 10426 10287 10369 10446 10468
refl 10150
law 10470
subst 10425 10149 10369 10469 10471
subst 10368 10370 10365 10424 10472
subst 10367 10150 10365 10473 10471
* 1 10369
* 5 10372
= 10476 1
* 1 10286
+ 52 10478
* 5 10371
+ 5198 10480
= 10481 1
+ 1 10478
+ 5 10480
= 10484 8
* 5 118
+ 5841 59
= 10486 10487
spec 73 17 5252
spec 10488 132 10489
refl 10483
law 10491
subst 10485 10478 10364 10490 10492
+ 1 10480
= 10481 10494
refl 10479
law 10496
subst 10495 52 1 5260 10497
subst 10482 10483 10365 10493 10498
spec 5267 10286 5268
subst 10477 10479 10365 10499 10500
= 10362 59
refl 10361
law 10503
subst 10502 10149 10369 10469 10504
subst 10363 10475 10365 10501 10505
subst 10363 10365 10150 10474 10506
= 5363 17
imp 10508 89
all 10509
imp 10510 89
= 5363 69
imp 10512 89
all 10513
imp 10514 89
imp 10511 10515
= 5691 17
imp 10517 89
all 10518
imp 10519 89
= 5691 69
imp 10521 89
all 10522
imp 10523 89
imp 10520 10524
all 10525
spec 661 117 1213
spec 10526 1 10527
spec 10516 10149 10528
imp 10263 9881
spec 10530 1 1213
mp 10148 10531 1213
mp 9839 10529 10532
subst 9881 10361 10150 10507 10533
subst 9881 10150 5 10360 10534
intro 10535
mp 10151 1213 1213
intro 10537
intro 10538
mp 10153 1213 10539
intro 10540
dne 10541
mp 10151 10536 10542
intro 10543
mp 10148 1213 1213
intro 10545
intro 10546
mp 10153 1213 10547
intro 10548
dne 10549
mp 10148 10544 10550
intro 10551
mp 10154 10552 1213
mp 10359 1213 10553
intro 10554
gen 10555
mp 10156 10355 10556
intro 10557
dne 10558
intro 10559
gen 10560
intro 10561
gen 10562
mp 10019 10111 10563
intro 10564
gen 10565
gen 10566
mp 710 9978 10567
intro 10568
= 5712 795
imp 10570 89
all 10571
imp 10572 89
* 117 64
= 10574 69
spec 10571 64 1213
* 132 5865
= 10577 1
* 650 5
* 6066 17
= 10580 7205
refl 10579
law 10582
subst 10581 650 17 1213 10583
= 1 10580
spec 6575 1 6576
spec 6101 5 10586
subst 10585 10579 10574 10587 10583
subst 10578 10579 69 10584 10588
mp 10575 10576 10589
intro 10590
mp 10573 1213 10591
intro 10592
gen 10593
mp 653 1213 10594
intro 10595
dne 10596
intro 10597
gen 10598
gen 10599
gen 10600
mp 662 10569 10601
intro 10602
= 233 1988
imp 10604 89
all 10605
imp 10606 89
+ 1993 132
= 17 10608
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 10607 10613
imp 10614 89
imp 10615 89
imp 1982 10616
imp 10617 89
imp 10618 89
imp 388 10619
imp 10620 89
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
= 416 1988
imp 10628 89
all 10629
imp 10630 89
+ 1993 117
= 17 10632
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
imp 10631 10637
imp 10638 89
imp 10639 89
imp 1982 10640
imp 10641 89
imp 10642 89
imp 388 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
imp 10651 109
imp 10627 10652
all 10653
all 10654
imp 648 10655
all 10656
= 233 375
imp 10658 89
all 10659
imp 10660 89
+ 380 132
= 17 10662
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
imp 10661 10667
imp 10668 89
imp 10669 89
imp 415 10670
imp 10671 89
imp 10672 89
imp 388 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
imp 440 109
imp 10681 10682
all 10683
all 10684
ind 648
spec 442 1 1213
mp 440 10687 1213
subst 1229 1 51 10688 7099
spec 442 5 1213
mp 10681 10690 1213
subst 1574 51 1 10689 10691
intro 10692
intro 10693
gen 10694
gen 10695
mp 10685 10686 10696
= 17 282
imp 10698 89
imp 1142 10699
imp 10700 89
imp 10701 89
all 10702
= 416 2026
imp 10704 89
all 10705
imp 10706 89
+ 2031 117
= 17 10708
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
imp 10707 10713
imp 10714 89
imp 10715 89
imp 2020 10716
imp 10717 89
imp 10718 89
imp 388 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
= 5 265
imp 10728 89
imp 1266 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
imp 10727 10734
spec 553 17 1213
spec 10735 5 10736
mp 10627 10737 1213
= 17 265
imp 10739 89
imp 1266 10740
imp 10741 89
imp 10742 89
all 10743
= 233 2026
imp 10745 89
all 10746
imp 10747 89
+ 2031 132
= 17 10749
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
imp 10748 10754
imp 10755 89
imp 10756 89
imp 2020 10757
imp 10758 89
imp 10759 89
imp 388 10760
imp 10761 89
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 2217 89
imp 2060 10769
imp 10770 89
imp 10771 89
imp 388 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
= 5 7988
imp 10781 89
imp 1328 10782
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
imp 10780 10787
spec 553 117 1213
spec 10788 5 10789
mp 10768 10790 1213
= 117 17
= 8465 1
mp 10739 1213 1213
intro 10794
intro 10795
mp 10741 1213 10796
intro 10797
dne 10798
subst 5014 17 265 10799 5021
= 8465 7988
= 1561 1303
imp 10802 89
all 10803
imp 10804 89
+ 1308 256
= 17 10806
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 10805 10811
imp 10812 89
imp 10813 89
imp 1300 10814
imp 10815 89
imp 10816 89
imp 388 10817
imp 10818 89
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 1328 1574
imp 10825 10826
imp 1371 109
imp 9735 10828
all 10829
spec 10830 5 1213
spec 10827 1 10831
= 117 262
imp 10833 89
imp 1292 10834
mp 1292 1213 1213
intro 10836
intro 10837
mp 10835 1213 10838
intro 10839
dne 10840
mp 1292 10832 10841
mp 1266 1213 1213
intro 10843
intro 10844
mp 10741 1213 10845
intro 10846
dne 10847
mp 1266 10842 10848
refl 262
law 10850
subst 10801 5 1 10849 10851
subst 10793 265 17 10800 10852
mp 10833 1213 1213
intro 10854
intro 10855
mp 10835 1213 10856
intro 10857
dne 10858
subst 1210 262 17 10853 10859
mp 10792 1213 10860
intro 10861
gen 10862
mp 10744 10791 10863
intro 10864
dne 10865
mp 37 1213 10866
intro 10867
gen 10868
mp 10703 10738 10869
intro 10870
dne 10871
intro 10872
intro 10873
gen 10874
gen 10875
intro 10876
gen 10877
mp 10657 10697 10878
mp 649 10603 10879
intro 10880
spec 92 5 1213
subst 704 5 1 1213 10882
intro 10883
gen 10884
gen 10885
mp 620 10881 10886
intro 10887
+ 153 1
= 10889 17
imp 10890 89
all 10891
imp 10892 89
= 118 153
imp 10894 89
all 10895
imp 10896 89
= 133 151
imp 10898 89
all 10899
imp 10900 89
= 152 5
imp 10902 89
all 10903
imp 10904 89
imp 10905 986
imp 10901 10906
spec 3625 70 3626
spec 10907 5 10908
= 133 6066
imp 10910 89
all 10911
imp 10912 89
imp 558 10913
spec 608 17 1213
spec 10914 1 10915
imp 9376 558
imp 102 10917
spec 215 0 1213
spec 10918 1 10919
mp 102 10920 6853
refl 0
law 10922
subst 196 0 1 1213 10923
mp 196 1213 10924
intro 10925
mp 9376 10921 10926
mp 558 10916 10927
mp 10897 10909 10928
= 153 1
imp 10930 10905
spec 115 70 1213
spec 10931 5 10932
mp 610 10933 1213
mp 10893 10929 10934
intro 10935
= 5 0
* 17 0
mul0 17
law 10939
= 153 650
refl 70
law 10942
subst 10941 1 0 1213 10943
subst 10930 10938 0 10940 10944
= 1 153
subst 10946 70 5 1213 10943
subst 1574 70 0 10945 10947
mp 10937 1213 10948
intro 10949
mp 197 10936 10950
mp 122 1213 10951
intro 10952
gen 10953
mp 612 1213 10954
intro 10955
dne 10956
intro 10957
intro 10958
gen 10959
gen 10960
mp 617 10888 10961
intro 10962
+ 5201 1
= 10964 69
imp 10965 89
all 10966
imp 10967 89
= 25 5201
imp 10969 89
all 10970
imp 10971 89
= 118 6055
imp 10973 89
all 10974
imp 10975 89
+ 6055 1
= 10977 5
imp 10978 89
all 10979
imp 10980 89
imp 10981 126
imp 10976 10982
spec 4650 5198 4651
spec 10983 59 10984
= 5 5198
imp 1574 126
spec 115 5 1213
spec 10987 5198 10988
= 1 5201
refl 5198
law 10991
subst 10990 5198 5 5224 10992
mp 10986 10989 10993
mp 10972 10985 10994
= 10977 153
imp 10996 89
all 10997
imp 10998 89
imp 558 10999
imp 6893 11000
= 152 6066
imp 11002 89
all 11003
imp 11004 89
imp 113 11005
imp 4700 11006
all 11007
= 1201 117
imp 11009 89
all 11010
imp 11011 89
* 256 17
+ 11013 1
= 11014 153
imp 11015 89
all 11016
imp 11017 89
imp 113 11018
imp 11012 11019
all 11020
all 11021
spec 162 5 1213
spec 11022 5 11023
spec 11008 51 11024
spec 11001 1 11025
mp 1914 11026 1972
mp 558 11027 1213
mp 10968 10995 11028
intro 11029
gen 11030
gen 11031
mp 609 10963 11032
intro 11033
imp 508 558
all 11035
imp 601 11036
all 11037
imp 440 558
all 11039
ind 601
subst 558 51 1 10689 1458
intro 11042
gen 11043
mp 11040 11041 11044
= 5 282
imp 11046 89
imp 1142 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
imp 10651 11052
spec 553 5 1213
spec 11053 1 11054
mp 508 11055 1213
subst 1552 5 544 1213 1554
spec 7898 1 7899
mp 4704 11058 4739
spec 1967 1 1213
mp 543 11060 1213
mp 558 11059 11061
subst 558 544 5 11057 11062
intro 11063
mp 545 1213 1213
intro 11065
intro 11066
mp 547 1213 11067
intro 11068
dne 11069
mp 545 11064 11070
intro 11071
mp 543 1213 1213
intro 11073
intro 11074
mp 547 1213 11075
intro 11076
dne 11077
mp 543 11072 11078
intro 11079
mp 548 11080 1213
mp 242 1213 11081
intro 11082
gen 11083
mp 550 11056 11084
intro 11085
dne 11086
intro 11087
gen 11088
intro 11089
gen 11090
mp 11038 11045 11091
mp 602 11034 11092
intro 11093
+ 1641 1
= 11095 69
imp 11096 89
all 11097
imp 11098 89
= 238 1641
imp 11100 89
all 11101
imp 11102 89
= 11095 5
imp 11104 89
all 11105
imp 11106 89
imp 11107 558
imp 11103 11108
spec 1396 1641 1397
spec 11109 59 11110
= 51 1641
= 51 1
imp 11113 558
spec 115 51 1213
spec 11114 1641 11115
= 1 1641
refl 1641
law 11118
subst 11117 1641 51 1642 11119
mp 11112 11116 11120
mp 11103 11111 11121
= 11095 153
imp 11123 89
all 11124
imp 11125 89
imp 558 11126
imp 920 11127
= 4719 6066
imp 11129 89
all 11130
imp 11131 89
imp 113 11132
imp 806 11133
all 11134
spec 4734 5 4735
spec 11135 51 11136
spec 11128 1 11137
mp 242 11138 1213
mp 558 11139 1213
mp 11099 11122 11140
intro 11141
intro 11142
gen 11143
gen 11144
mp 566 11094 11145
intro 11146
imp 10703 89
= 117 265
imp 11149 89
imp 1266 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
s 8465
= 7 11156
imp 11157 89
all 11158
imp 11159 89
* 1 11156
+ 11161 5
= 117 11162
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
imp 11160 11167
imp 11168 89
imp 11169 89
all 11170
imp 2324 89
all 11172
imp 11173 89
all 11174
spec 470 5 1213
spec 11175 1 11176
spec 468 117 11177
= 132 7988
imp 11179 89
imp 1328 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
spec 11183 1 1213
= 132 381
imp 11187 89
all 11188
imp 11189 89
imp 11190 89
imp 379 11191
imp 11192 89
= 472 316
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
imp 314 11198
imp 11199 89
= 472 404
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
imp 402 11205
imp 11206 89
imp 11200 11207
imp 714 11208
all 11209
all 11210
= 174 719
imp 11212 89
all 11213
imp 11214 89
+ 724 17
= 132 11216
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
imp 11215 11221
imp 11222 89
imp 11223 89
imp 11211 11224
imp 11225 89
imp 11226 89
imp 11193 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
spec 1264 17 1213
= 373 1935
imp 11234 89
all 11235
imp 11236 89
+ 2394 51
= 117 11238
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
imp 11237 11243
imp 11244 89
* 396 132
s 11246
= 395 11247
imp 11248 89
all 11249
imp 11250 89
* 1 11247
+ 11252 393
= 256 11253
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
imp 11251 11258
imp 11259 89
imp 1078 11260
imp 513 11261
all 11262
all 11263
imp 11264 11170
imp 11265 89
imp 11266 89
imp 11245 11267
imp 11268 89
spec 11230 5 1213
mp 11245 1213 1213
= 416 1301
imp 11272 89
all 11273
imp 11274 89
* 2433 256
s 11276
= 2506 11277
imp 11278 89
all 11279
imp 11280 89
* 1 11277
+ 11282 2504
= 472 11283
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
imp 11281 11288
imp 11289 89
imp 3152 11290
imp 11275 11291
* 396 472
s 11293
= 395 11294
imp 11295 89
all 11296
imp 11297 89
* 1 11294
+ 11299 393
= 509 11300
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
imp 11298 11305
imp 11306 89
imp 953 11307
imp 2057 11308
all 11309
spec 11310 5 1213
spec 11292 1 11311
= 3371 1239
imp 11313 89
all 11314
imp 11315 89
imp 3391 1573
imp 3680 11317
spec 1858 472 1859
spec 11318 473 11319
mp 513 11320 1213
spec 107 472 1213
mp 11316 11321 11322
mp 1979 11312 11323
mp 1078 11324 1213
intro 11325
intro 11326
gen 11327
gen 11328
mp 11264 1213 11329
mp 11169 11330 1213
intro 11331
mp 11266 11271 11332
intro 11333
mp 11269 11270 11334
intro 11335
mp 11232 11233 11336
intro 11337
mp 1266 1213 11338
+ 518 1
* 1986 17
s 11341
= 11340 11342
imp 11343 89
all 11344
imp 11345 89
* 1 11342
+ 11347 517
= 117 11348
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
imp 11346 11353
imp 11354 89
= 233 11342
imp 11356 89
all 11357
imp 11358 89
+ 11347 132
= 117 11360
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
imp 11359 11365
imp 11366 89
* 2024 117
s 11368
= 1561 11369
imp 11370 89
all 11371
imp 11372 89
* 1 11369
+ 11374 256
= 132 11375
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
imp 11373 11380
imp 11381 89
= 7 11369
imp 11383 89
all 11384
imp 11385 89
+ 11374 5
= 132 11387
imp 11388 89
all 11389
imp 11390 89
imp 11391 89
imp 11386 11392
imp 11393 89
imp 11394 1210
imp 11382 11395
* 2061 132
s 11397
= 174 11398
imp 11399 89
all 11400
imp 11401 89
* 1 11398
+ 11403 17
= 256 11404
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
imp 11402 11409
imp 11410 89
= 7 11398
imp 11412 89
all 11413
imp 11414 89
+ 11403 5
= 256 11416
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
imp 11415 11421
imp 11422 89
imp 11423 109
imp 11411 11424
all 11425
imp 3152 109
imp 3140 11427
all 11428
all 11429
= 509 345
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
imp 343 11435
imp 11436 89
= 509 357
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
imp 356 11442
imp 11443 89
imp 11444 109
imp 11437 11445
all 11446
all 11447
all 11448
spec 370 17 1213
spec 11449 5 11450
spec 11430 232 11451
spec 11426 117 11452
spec 11396 265 11453
mp 11367 11454 1213
= 1561 257
imp 11456 89
all 11457
imp 11458 89
= 3641 473
imp 11460 89
all 11461
imp 11462 89
= 7 2138
imp 11464 89
all 11465
imp 11466 89
* 1 2138
+ 11468 5
= 132 11469
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
imp 11467 11474
imp 11475 89
+ 719 1
= 11477 11369
imp 11478 89
all 11479
imp 11480 89
+ 11374 718
= 132 11482
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
imp 11481 11487
imp 11488 89
imp 11476 11489
imp 11463 11490
imp 1979 11261
all 11492
spec 11493 132 1213
spec 11491 1 11494
spec 97 232 1213
mp 11459 11495 11496
mp 11169 11497 1213
mp 11355 11455 11498
mp 11149 11339 11499
intro 11500
mp 11152 11186 11501
intro 11502
mp 11185 1213 11503
intro 11504
gen 11505
mp 11171 11178 11506
intro 11507
dne 11508
intro 11509
mp 496 1213 1213
intro 11511
intro 11512
mp 498 1213 11513
intro 11514
dne 11515
mp 496 11510 11516
intro 11517
mp 480 1213 1213
intro 11519
intro 11520
mp 498 1213 11521
intro 11522
dne 11523
mp 480 11518 11524
intro 11525
mp 499 1213 1213
intro 11527
intro 11528
mp 501 1213 11529
intro 11530
dne 11531
mp 499 11526 11532
intro 11533
mp 501 1213 3043
intro 11535
dne 11536
mp 388 11534 11537
intro 11538
mp 502 11539 1213
mp 11155 1213 11540
intro 11541
gen 11542
mp 504 1213 11543
intro 11544
dne 11545
mp 11148 1213 11546
intro 11547
gen 11548
mp 507 1213 11549
intro 11550
dne 11551
intro 11552
gen 11553
gen 11554
mp 554 11147 11555
intro 11556
imp 332 89
all 11558
+ 897 5
= 11560 17
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 356 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
* 198 5
spec 459 11571 1213
spec 11570 17 11572
imp 364 89
all 11574
imp 11575 89
spec 11574 1 1213
= 11560 256
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
imp 356 11582
imp 11583 89
imp 11584 364
* 823 1
+ 11586 5
= 11587 472
imp 11588 89
all 11589
imp 11590 89
imp 11591 89
imp 2184 11592
imp 11593 89
imp 11594 2193
all 11595
= 325 509
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
imp 314 11601
imp 11602 89
= 509 316
imp 11604 89
all 11605
imp 11606 89
imp 11607 89
imp 314 11608
imp 11609 89
imp 11603 11610
all 11611
all 11612
spec 464 117 1213
spec 11613 17 11614
spec 11596 5 11615
spec 11585 1 11616
mp 332 11617 1213
mp 323 11577 11618
intro 11619
mp 11576 1213 11620
intro 11621
gen 11622
mp 11559 11573 11623
intro 11624
dne 11625
gen 11626
gen 11627
gen 11628
mp 471 11557 11629
intro 11630
mp 314 1213 1213
intro 11632
intro 11633
mp 331 1213 11634
intro 11635
dne 11636
mp 314 1213 11637
mp 329 1213 1213
intro 11639
intro 11640
mp 331 1213 11641
intro 11642
dne 11643
spec 347 1 1213
= 256 1
+ 4584 17
= 11647 42
= 897 344
spec 66 310 1213
spec 11649 1 11650
refl 325
law 11652
subst 11648 324 315 11651 11653
= 1 11647
subst 11655 325 132 1213 11653
subst 11646 325 316 11654 11656
mp 317 11645 11657
intro 11658
mp 349 1213 11659
intro 11660
gen 11661
mp 328 11644 11662
intro 11663
dne 11664
mp 320 11638 11665
intro 11666
intro 11667
gen 11668
gen 11669
gen 11670
gen 11671
mp 465 11631 11672
intro 11673
= 295 173
imp 11675 89
all 11676
imp 11677 89
imp 11678 89
imp 294 11679
imp 11680 89
imp 11681 89
all 11682
imp 11683 89
imp 458 11684
all 11685
= 7 173
imp 11687 89
all 11688
imp 11689 89
+ 544 5
= 11691 0
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
imp 11690 11696
imp 11697 89
imp 11698 89
all 11699
imp 11700 89
ind 458
+ 58 0
= 11703 0
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
imp 447 11708
imp 11709 89
spec 11699 0 1213
* 198 0
+ 11712 0
= 11713 0
spec 11705 0 1213
* 6 0
+ 11716 0
= 11717 1
mul0 198
law 11719
add0 11712
law 11721
subst 11718 11712 0 11720 11722
mp 11714 11715 11723
intro 11724
mp 11707 9436 11725
intro 11726
mp 11710 11711 11727
intro 11728
mp 11701 11702 11729
+ 265 5
= 11731 277
imp 11732 89
all 11733
imp 11734 89
imp 11735 89
imp 6871 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
mp 452 1213 1213
intro 11742
intro 11743
mp 454 1213 11744
intro 11745
dne 11746
+ 7988 5
= 11748 232
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
imp 6962 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
= 6 277
imp 11759 89
= 2428 232
imp 11761 89
all 11762
imp 11763 89
+ 265 173
= 11765 277
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
imp 11764 11770
imp 11771 89
spec 11756 6 1213
imp 7810 89
= 2434 5
imp 11775 89
all 11776
imp 11777 89
imp 11774 11778
imp 1573 11779
spec 215 6 1213
spec 11780 277 11781
mp 3839 11782 1213
mp 11760 11783 1213
mp 11764 1213 11784
+ 282 6
= 11786 173
spec 11767 1 1213
+ 262 173
= 11789 1
s 295
+ 262 17
s 11792
= 11793 198
refl 11791
law 11795
subst 11794 295 17 1213 11796
addS 282 5
law 11798
subst 11790 11791 173 11797 11799
mp 11787 11788 11800
intro 11801
mp 11769 11785 11802
intro 11803
mp 11772 11773 11804
intro 11805
mp 11758 1213 11806
intro 11807
+ 265 0
= 11809 277
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
imp 4708 11814
imp 11815 89
spec 11756 0 1213
spec 447 117 1213
mp 4708 1213 11818
* 277 198
+ 11820 0
= 11821 173
spec 11811 198 1213
* 232 6
+ 11824 0
= 11825 1
+ 282 277
+ 262 232
= 11828 1
+ 64 1
+ 64 173
= 11830 11831
= 1 232
subst 9510 6 277 1213 9670
refl 277
law 11835
subst 11833 277 6 11834 11836
+ 58 6
refl 11838
law 11839
subst 11832 6 277 11837 11840
subst 11829 11786 173 11800 11841
mulS 277 1
law 11843
add0 11820
law 11845
subst 11826 11820 11827 11844 11846
subst 11826 11827 173 11842 11847
mp 11822 11823 11848
intro 11849
mp 11813 11819 11850
intro 11851
mp 11816 11817 11852
intro 11853
mp 11758 1213 11854
intro 11855
mp 11760 11808 11856
intro 11857
dne 11858
mp 11758 1213 11859
intro 11860
gen 11861
mp 451 11747 11862
intro 11863
dne 11864
intro 11865
mp 294 1213 1213
intro 11867
intro 11868
mp 454 1213 11869
intro 11870
dne 11871
mp 294 11866 11872
mp 11741 1213 11873
intro 11874
gen 11875
mp 457 1213 11876
intro 11877
dne 11878
intro 11879
gen 11880
mp 11686 11730 11881
gen 11882
mp 460 11674 11883
intro 11884
imp 102 447
spec 180 0 1213
spec 11886 1 11887
mp 102 11888 6853
gen 11889
mp 448 11885 11890
intro 11891
= 5 51
= 17 51
= 233 1935
imp 11895 89
all 11896
imp 11897 89
+ 2394 132
= 117 11899
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
imp 11898 11904
imp 11905 89
= 117 1
imp 2402 11907
imp 11906 11908
= 174 1644
imp 11910 89
all 11911
imp 11912 89
+ 2358 17
= 132 11914
imp 11915 89
all 11916
imp 11917 89
imp 11918 89
imp 11913 11919
imp 11920 89
= 7 1644
imp 11922 89
all 11923
imp 11924 89
+ 2358 5
= 132 11926
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
imp 11925 11931
imp 11932 89
imp 11933 109
imp 11921 11934
all 11935
= 472 345
imp 11937 89
all 11938
imp 11939 89
imp 11940 89
imp 343 11941
imp 11942 89
= 472 357
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
imp 356 11948
imp 11949 89
imp 11950 109
imp 11943 11951
all 11952
all 11953
all 11954
spec 370 5 1213
spec 11955 1 11956
spec 368 0 11957
spec 11936 17 11958
spec 11909 51 11959
mp 428 11960 1213
mp 388 11961 1213
intro 11962
mp 428 1213 1213
intro 11964
intro 11965
mp 430 1213 11966
intro 11967
dne 11968
mp 428 11963 11969
intro 11970
mp 415 1213 1213
intro 11972
intro 11973
mp 430 1213 11974
intro 11975
dne 11976
mp 415 11971 11977
intro 11978
mp 431 1213 1213
intro 11980
intro 11981
mp 433 1213 11982
intro 11983
dne 11984
mp 431 11979 11985
intro 11986
mp 433 1213 3043
intro 11988
dne 11989
mp 388 11987 11990
intro 11991
mp 434 11992 1213
mp 11894 1213 11993
intro 11994
gen 11995
mp 436 1213 11996
intro 11997
dne 11998
mp 11893 1213 11999
intro 12000
gen 12001
mp 439 1213 12002
intro 12003
dne 12004
intro 12005
gen 12006
mp 443 11892 12007
intro 12008
+ 897 17
= 12010 256
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
imp 343 12015
imp 12016 89
+ 4761 117
= 12018 472
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
imp 4565 12023
imp 12024 89
= 7 3912
imp 12026 89
all 12027
imp 12028 89
+ 4761 5
= 12030 472
imp 12031 89
all 12032
imp 12033 89
imp 12034 89
imp 12029 12035
imp 12036 89
imp 12037 1574
imp 12025 12038
+ 4773 17
= 12040 509
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
imp 3951 12045
imp 12046 89
= 7 3947
imp 12048 89
all 12049
imp 12050 89
+ 4773 5
= 12052 509
imp 12053 89
all 12054
imp 12055 89
imp 12056 89
imp 12051 12057
imp 12058 89
imp 12059 109
imp 12047 12060
all 12061
= 283 663
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
imp 281 12067
imp 12068 89
= 295 663
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
imp 294 12074
imp 12075 89
imp 12076 109
imp 12069 12077
all 12078
all 12079
spec 307 132 1213
spec 12080 309 12081
spec 12062 5 12082
spec 12039 1 12083
+ 3917 5
= 472 12085
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
imp 12029 12090
imp 12091 89
imp 12092 12037
+ 4795 5
= 12094 509
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
imp 944 12099
imp 12100 89
imp 953 12101
all 12102
= 663 316
imp 12104 89
all 12105
imp 12106 89
imp 12107 89
imp 314 12108
imp 12109 89
= 325 663
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
imp 314 12115
imp 12116 89
imp 12110 12117
all 12118
all 12119
spec 336 132 1213
spec 12120 117 12121
spec 12103 17 12122
spec 12093 5 12123
mp 352 12124 1213
mp 12017 12084 12125
spec 12093 1 12123
mp 364 12127 1213
mp 11584 12126 12128
intro 12129
intro 12130
gen 12131
gen 12132
gen 12133
gen 12134
gen 12135
mp 371 12009 12136
intro 12137
mp 322 1213 11634
intro 12139
dne 12140
mp 314 1213 12141
spec 12012 1 1213
= 11647 1
subst 12144 316 132 4506 11654
mp 326 12143 12145
intro 12146
mp 12014 1213 12147
intro 12148
gen 12149
mp 319 4496 12150
intro 12151
dne 12152
mp 329 12142 12153
intro 12154
intro 12155
gen 12156
gen 12157
gen 12158
gen 12159
mp 337 12138 12160
intro 12161
imp 267 89
all 12163
= 263 11792
= 5150 3632
= 132 117
imp 12166 12167
= 5380 13
= 256 5
imp 12169 12170
all 12171
spec 46 117 1213
spec 12172 17 12173
spec 12168 262 12174
+ 8465 132
= 12176 1
= 472 1
+ 7988 117
+ 8465 117
= 12179 12180
imp 765 1574
imp 126 12182
spec 219 5 1213
spec 12183 1 12184
= 416 257
imp 12186 89
all 12187
imp 12188 89
= 233 473
imp 12190 89
all 12191
imp 12192 89
+ 517 117
= 12194 472
+ 7988 132
= 12196 472
imp 12197 209
imp 12195 12198
imp 12193 12199
= 1561 1239
imp 12201 89
all 12202
imp 12203 89
+ 718 132
= 12205 509
* 473 1
+ 12207 256
= 12208 509
imp 12209 209
imp 12206 12210
imp 12204 12211
all 12212
= 3641 1301
imp 12214 89
all 12215
imp 12216 89
+ 1240 256
= 12218 663
* 1239 1
+ 12220 17
= 12221 663
imp 12222 209
imp 12219 12223
imp 12217 12224
all 12225
all 12226
= 233 1344
imp 12228 89
all 12229
imp 12230 89
+ 1302 117
= 12232 1054
* 1301 1
+ 12234 17
= 12235 1054
imp 12236 209
imp 12233 12237
imp 12231 12238
all 12239
all 12240
all 12241
= 263 1293
= 266 1293
imp 12244 209
imp 12243 12245
imp 261 12246
all 12247
all 12248
all 12249
all 12250
spec 275 256 1213
spec 12251 132 12252
spec 12242 17 12253
spec 12227 117 12254
spec 12213 1 12255
spec 12200 5 12256
mp 12189 12257 1213
mp 267 12258 1213
mp 264 12259 1213
mp 113 12185 12260
= 1561 473
imp 12262 89
all 12263
imp 12264 89
= 12176 472
= 12179 472
imp 12267 765
imp 12266 12268
imp 12265 12269
= 3641 1239
imp 12271 89
all 12272
imp 12273 89
+ 718 256
= 12275 509
+ 12207 132
= 12277 509
imp 12278 209
imp 12276 12279
imp 12274 12280
all 12281
= 2790 1301
imp 12283 89
all 12284
imp 12285 89
+ 1240 472
= 12287 663
imp 12288 12223
imp 12286 12289
all 12290
all 12291
spec 12242 117 12253
spec 12292 17 12293
spec 12282 5 12294
spec 12270 1 12295
mp 261 12296 1213
mp 264 12297 1213
mp 267 12298 1213
mp 209 12261 12299
subst 1552 5 1 12300 1554
subst 1229 1 5 12301 7099
refl 11792
law 12303
subst 12181 5 1 12302 12304
= 1 12194
refl 266
law 12307
subst 12306 266 256 1213 12308
subst 12178 266 11792 12305 12309
subst 12177 256 11792 12310 1213
mp 12165 12175 12311
mp 10792 1213 12312
intro 12313
gen 12314
mp 12164 1213 12315
intro 12316
dne 12317
mp 37 1213 12318
intro 12319
gen 12320
mp 286 1213 12321
intro 12322
dne 12323
intro 12324
mp 299 1213 1213
intro 12326
intro 12327
mp 301 1213 12328
intro 12329
dne 12330
mp 299 12325 12331
intro 12332
mp 301 1213 11869
intro 12334
dne 12335
mp 294 12333 12336
intro 12337
mp 302 12338 1213
intro 12339
mp 287 1213 1213
intro 12341
intro 12342
mp 289 1213 12343
intro 12344
dne 12345
mp 287 12340 12346
intro 12347
mp 281 1213 1213
intro 12349
intro 12350
mp 289 1213 12351
intro 12352
dne 12353
mp 281 12348 12354
intro 12355
mp 290 12356 1213
intro 12357
intro 12358
gen 12359
gen 12360
gen 12361
gen 12362
mp 308 12162 12363
intro 12364
s 12176
+ 12366 1
= 12367 12176
imp 12368 89
all 12369
imp 12370 89
spec 186 263 1213
+ 12194 1
= 12373 12176
imp 12374 89
all 12375
imp 12376 89
= 12367 12194
imp 12378 89
all 12379
imp 12380 89
+ 2137 256
s 12382
+ 12383 1
* 473 17
+ 12385 132
= 12384 12386
imp 12387 89
all 12388
imp 12389 89
+ 12386 1
= 12391 5
imp 12392 89
all 12393
imp 12394 89
= 12384 5
imp 12396 89
all 12397
imp 12398 89
imp 12395 12399
imp 12390 12400
* 1239 132
+ 12402 472
s 12403
+ 12404 1
= 12405 17
imp 12406 89
all 12407
imp 12408 89
= 12405 5
imp 12410 89
all 12411
imp 12412 89
imp 113 12413
imp 12409 12414
all 12415
s 263
spec 130 12417 1213
spec 12416 266 12418
spec 12401 263 12419
+ 8465 257
+ 12421 1
= 12422 12194
imp 12423 89
all 12424
imp 12425 89
= 12367 12421
imp 12427 89
all 12428
imp 12429 89
+ 2137 473
= 12384 12431
imp 12432 89
all 12433
imp 12434 89
+ 12431 1
= 12436 5
imp 12437 89
all 12438
imp 12439 89
imp 12440 12399
imp 12435 12441
spec 12416 11828 12418
spec 12442 266 12443
+ 8465 232
+ 12445 1
= 12446 12421
imp 12447 89
all 12448
imp 12449 89
= 12367 12445
imp 12451 89
all 12452
imp 12453 89
+ 2137 257
= 12384 12455
imp 12456 89
all 12457
imp 12458 89
+ 12455 1
= 12460 5
imp 12461 89
all 12462
imp 12463 89
imp 12464 12399
imp 12459 12465
+ 262 277
spec 12416 12467 12418
spec 12466 11828 12468
= 12417 12467
= 12366 1
imp 12471 12399
spec 115 12417 1213
spec 12472 12467 12473
= 1 12445
addS 262 117
law 12476
refl 12467
law 12478
subst 12475 12467 12417 12477 12479
mp 12470 12474 12480
mp 12454 12469 12481
+ 8465 1
= 12483 8465
imp 12484 89
all 12485
imp 12486 89
+ 2137 1
= 12488 2137
imp 12489 89
all 12490
imp 12491 89
+ 2137 5
= 12460 12493
imp 12494 89
all 12495
imp 12496 89
imp 1565 12497
imp 12492 12498
+ 12402 1
= 12500 12402
imp 12501 89
all 12502
imp 12503 89
+ 12402 17
+ 12505 1
+ 12402 5
= 12506 12507
imp 12508 89
all 12509
imp 12510 89
imp 113 12511
imp 12504 12512
all 12513
+ 2904 1
= 12515 117
imp 12516 89
all 12517
imp 12518 89
+ 2904 17
+ 12520 1
= 12521 140
imp 12522 89
all 12523
imp 12524 89
imp 113 12525
imp 12519 12526
all 12527
all 12528
spec 149 262 1213
spec 12529 262 12530
spec 12514 277 12531
spec 12499 232 12532
spec 97 262 1213
mp 12487 12533 12534
mp 261 12535 1213
mp 12450 12482 12536
mp 12430 12444 12537
+ 517 1
= 12539 12194
imp 12540 89
all 12541
imp 12542 89
= 12422 517
imp 12544 89
all 12545
imp 12546 89
= 12436 12385
imp 12548 89
all 12549
imp 12550 89
+ 12385 1
= 12552 5
imp 12553 89
all 12554
imp 12555 89
imp 12556 12440
imp 12551 12557
+ 12402 1239
+ 12559 1
= 12560 17
imp 12561 89
all 12562
imp 12563 89
= 12560 5
imp 12565 89
all 12566
imp 12567 89
imp 113 12568
imp 12564 12569
all 12570
spec 130 11828 1213
spec 12571 265 12572
spec 12558 266 12573
* 257 173
+ 12575 1
= 12576 517
imp 12577 89
all 12578
imp 12579 89
= 12422 12575
imp 12581 89
all 12582
imp 12583 89
* 473 277
= 12436 12585
imp 12586 89
all 12587
imp 12588 89
+ 12585 1
= 12590 5
imp 12591 89
all 12592
imp 12593 89
imp 12594 12440
imp 12589 12595
spec 12571 11824 12572
spec 12596 265 12597
= 11828 11824
= 12421 1
imp 12600 12440
spec 115 11828 1213
spec 12601 11824 12602
= 1 12575
mulS 232 5
law 12605
refl 11824
law 12607
subst 12604 11824 11828 12606 12608
mp 12599 12603 12609
mp 12584 12598 12610
= 12590 718
imp 12612 89
all 12613
imp 12614 89
imp 1573 12615
imp 11463 12616
= 2790 1239
imp 12618 89
all 12619
imp 12620 89
* 1239 17
+ 12622 1
= 12623 1240
imp 12624 89
all 12625
imp 12626 89
imp 113 12627
imp 12621 12628
all 12629
= 2803 117
imp 12631 89
all 12632
imp 12633 89
* 1301 17
+ 12635 1
= 12636 153
imp 12637 89
all 12638
imp 12639 89
imp 113 12640
imp 12634 12641
all 12642
all 12643
spec 162 232 1213
spec 12644 232 12645
spec 12630 6 12646
spec 12617 1 12647
mp 11459 12648 11496
mp 191 12649 1213
mp 12580 12611 12650
mp 12547 12574 12651
= 266 266
spec 12541 17 1213
mp 12653 12654 12308
intro 12655
mp 12543 12652 12656
mp 12426 12538 12657
mp 12381 12420 12658
= 266 263
= 12194 1
imp 12661 12395
spec 115 266 1213
spec 12662 263 12663
= 1 12176
refl 263
law 12666
subst 12665 263 256 1213 12667
subst 12661 256 263 12668 1213
mp 12660 12664 12669
mp 12377 12659 12670
mp 12371 12372 12671
intro 12672
imp 209 89
spec 226 1 1213
spec 225 5 12675
mp 12674 12676 1213
mp 191 12673 12677
intro 12678
dne 12679
intro 12680
intro 12681
intro 12682
gen 12683
gen 12684
gen 12685
gen 12686
gen 12687
gen 12688
mp 276 12365 12689
intro 12690
+ 7915 1
= 12692 153
imp 12693 89
all 12694
imp 12695 89
= 244 7915
imp 12697 89
all 12698
imp 12699 89
* 256 117
s 12701
+ 12702 1
= 12703 3472
imp 12704 89
all 12705
imp 12706 89
+ 3472 1
= 12708 5
imp 12709 89
all 12710
imp 12711 89
= 12703 5
imp 12713 89
all 12714
imp 12715 89
imp 12712 12716
imp 12707 12717
* 472 132
s 12719
+ 12720 1
= 12721 17
imp 12722 89
all 12723
imp 12724 89
= 12721 5
imp 12726 89
all 12727
imp 12728 89
imp 113 12729
imp 12725 12730
all 12731
spec 130 7196 1213
spec 12732 2504 12733
spec 12718 70 12734
+ 151 51
+ 12736 1
= 12737 7915
imp 12738 89
all 12739
imp 12740 89
= 244 12736
imp 12742 89
all 12743
imp 12744 89
+ 12701 51
= 12703 12746
imp 12747 89
all 12748
imp 12749 89
+ 12746 1
= 12751 5
imp 12752 89
all 12753
imp 12754 89
imp 12755 12716
imp 12750 12756
+ 153 51
spec 12732 12758 12733
spec 12757 2504 12759
= 7196 12758
= 243 1
imp 12762 12716
spec 115 7196 1213
spec 12763 12758 12764
= 1 12736
= 12736 1
spec 8105 51 8106
= 12736 1817
refl 12758
law 12770
subst 12769 153 5841 6600 12771
subst 12767 7422 7217 12768 12772
subst 12766 12758 7217 12773 12771
s 5841
+ 5866 51
= 1 12776
= 12776 1
+ 5866 0
s 12779
= 12780 198
add0 5841
law 12782
refl 7428
law 12784
subst 12781 7427 5841 12783 12785
addS 5841 0
law 12787
subst 12778 7428 12775 12786 12788
refl 7422
law 12790
subst 12777 7422 12775 12789 12791
= 243 198
refl 7196
law 12794
subst 12793 153 5841 6600 12795
subst 12762 12775 7422 12792 12796
subst 12762 7422 7217 12768 12797
subst 12762 7217 12758 12774 12798
mp 12761 12765 12799
mp 12745 12760 12800
+ 151 17
+ 12802 1
= 12803 7915
imp 12804 89
all 12805
imp 12806 89
= 12737 12802
imp 12808 89
all 12809
imp 12810 89
+ 12701 117
= 12751 12812
imp 12813 89
all 12814
imp 12815 89
+ 12812 1
= 12817 5
imp 12818 89
all 12819
imp 12820 89
imp 12821 12755
imp 12816 12822
+ 12719 51
+ 12824 1
= 12825 17
imp 12826 89
all 12827
imp 12828 89
= 12825 5
imp 12830 89
all 12831
imp 12832 89
imp 113 12833
imp 12829 12834
all 12835
+ 153 5
spec 130 12758 1213
spec 12836 12837 12838
spec 12823 2504 12839
= 152 151
imp 12841 89
all 12842
imp 12843 89
+ 12701 1
= 12845 12701
imp 12846 89
all 12847
imp 12848 89
+ 12701 5
= 12751 12850
imp 12851 89
all 12852
imp 12853 89
imp 558 12854
imp 12849 12855
+ 12719 1
= 12857 12719
imp 12858 89
all 12859
imp 12860 89
+ 12719 17
+ 12862 1
+ 12719 5
= 12863 12864
imp 12865 89
all 12866
imp 12867 89
imp 113 12868
imp 12861 12869
all 12870
* 509 256
+ 12872 1
= 12873 117
imp 12874 89
all 12875
imp 12876 89
+ 12872 17
+ 12878 1
= 12879 140
imp 12880 89
all 12881
imp 12882 89
imp 113 12883
imp 12877 12884
all 12885
all 12886
spec 149 153 1213
spec 12887 153 12888
spec 12871 51 12889
spec 12856 5 12890
spec 97 153 1213
mp 12844 12891 12892
mp 242 12893 1213
mp 12811 12840 12894
= 12837 2504
= 12802 1
imp 12897 12821
spec 115 12837 1213
spec 12898 2504 12899
= 1 7915
subst 12901 2504 8254 8404 8402
+ 5841 5
spec 8105 5 8106
= 12802 42
refl 12837
law 12906
subst 12905 153 5841 6600 12907
subst 12897 12903 8254 12904 12908
subst 12897 8254 2504 12902 12909
mp 12896 12900 12910
mp 12807 12895 12911
mp 12741 12801 12912
mp 12700 12735 12913
= 1561 132
imp 12915 89
all 12916
imp 12917 89
= 12708 6066
imp 12919 89
all 12920
imp 12921 89
imp 126 12922
imp 12918 12923
= 3641 256
imp 12925 89
all 12926
imp 12927 89
= 12552 5714
imp 12929 89
all 12930
imp 12931 89
imp 113 12932
imp 12928 12933
all 12934
= 2790 117
imp 12936 89
all 12937
imp 12938 89
= 12623 153
imp 12940 89
all 12941
imp 12942 89
imp 113 12943
imp 12939 12944
all 12945
all 12946
spec 162 277 1213
spec 12947 17 12948
spec 12935 5 12949
spec 12924 1 12950
mp 237 12951 1213
mp 113 12952 1213
mp 12696 12914 12953
intro 12954
intro 12955
intro 12956
gen 12957
gen 12958
gen 12959
gen 12960
mp 255 12691 12961
intro 12962
mp 191 1213 12677
intro 12964
dne 12965
intro 12966
gen 12967
gen 12968
mp 231 12963 12969
intro 12970
imp 1229 89
spec 214 5 7080
imp 773 765
spec 211 5 1213
spec 12974 1 12975
mp 205 12976 1213
mp 209 12973 12977
spec 10987 1 10988
subst 1229 1 5 1213 7099
mp 109 12979 12980
mp 113 1213 12981
intro 12982
mp 12972 12978 12983
intro 12984
gen 12985
gen 12986
mp 227 12971 12987
intro 12988
spec 1858 1 1859
spec 6847 5 12990
spec 2722 1 2723
mp 113 12992 1213
mp 192 12993 1213
mp 191 12991 12994
mp 209 12995 1213
mp 1840 1841 12996
intro 12997
dne 12998
intro 12999
intro 13000
gen 13001
gen 13002
mp 220 12989 13003
intro 13004
mp 197 9374 1213
spec 235 1 1213
+ 232 5
= 13008 1
= 1 138
refl 140
law 13011
subst 13010 140 17 1213 13012
subst 5014 17 140 13013 5021
= 13008 133
+ 51 3632
+ 117 198
+ 132 6
= 1 13018
= 13018 1
+ 132 5366
= 13021 1
+ 51 3434
= 13023 238
spec 5605 1 5606
refl 10431
law 13026
subst 13024 118 3632 13025 13027
spec 10344 1 10345
subst 13022 10431 13016 13028 13029
= 13018 133
refl 13017
law 13032
subst 13031 198 238 7860 13033
subst 13020 10430 13016 13030 13034
subst 13019 13017 13016 13035 13033
+ 6010 1
+ 5347 5
= 13038 1
+ 5347 1
= 13040 10343
spec 7252 117 7253
spec 13041 1 13042
subst 13039 10431 13016 13028 13043
= 13008 13
refl 416
law 13046
subst 13045 277 6010 6236 13047
subst 13009 13037 13016 13044 13048
subst 13009 13016 13017 13036 13049
subst 13015 198 5 8613 13050
subst 13009 140 17 13014 13051
mp 6842 13007 13052
intro 13053
mp 237 1213 13054
intro 13055
gen 13056
mp 201 13006 13057
intro 13058
dne 13059
mp 6845 1213 13060
intro 13061
= 117 118
= 1 6222
refl 7818
law 13065
subst 13064 7818 17 8230 13066
subst 13063 0 1 9381 13067
subst 11907 25 5 1213 13068
mp 37 1213 13069
intro 13070
dne 13071
mp 6845 1213 13072
intro 13073
mp 197 13062 13074
intro 13075
dne 13076
mp 6845 1213 13077
intro 13078
gen 13079
mp 112 1213 13080
intro 13081
dne 13082
intro 13083
intro 13084
gen 13085
gen 13086
mp 216 13005 13087
intro 13088
= 8 173
imp 13090 89
all 13091
imp 13092 89
imp 228 13093
all 13094
imp 211 13095
all 13096
imp 102 89
imp 13098 9409
all 13099
ind 211
mp 102 1213 6853
intro 13102
dne 13103
intro 13104
gen 13105
mp 13100 13101 13106
= 25 277
imp 13108 89
all 13109
imp 13110 89
spec 180 1 1213
spec 179 17 13112
imp 9467 810
spec 13114 1 1213
= 233 6
imp 13116 89
all 13117
imp 13118 89
imp 986 13119
spec 180 17 1213
spec 13120 1 13121
mp 126 13122 1213
subst 1224 198 5 8613 13123
mp 6845 1213 13124
intro 13125
mp 773 13115 13126
mp 765 13113 13127
subst 9463 198 5 8613 13128
mp 13111 1213 13129
intro 13130
gen 13131
mp 201 13006 13132
intro 13133
dne 13134
mp 13093 1213 13135
intro 13136
spec 102 6 1213
subst 9392 0 1 9381 13138
mp 13093 1213 13139
intro 13140
mp 197 13137 13141
intro 13142
dne 13143
intro 13144
gen 13145
intro 13146
gen 13147
mp 13097 13107 13148
mp 212 13089 13149
intro 13150
= 198 0
imp 13152 89
= 6 198
imp 13154 89
all 13155
imp 13156 89
imp 13153 13157
imp 203 13158
all 13159
= 0 0
imp 13161 89
= 0 198
imp 13163 89
all 13164
imp 13165 89
imp 13162 13166
ind 203
mp 13161 1213 10923
intro 13169
dne 13170
intro 13171
mp 13167 13168 13172
= 198 198
spec 13155 1 1213
refl 198
law 13176
mp 13174 13175 13177
intro 13178
intro 13179
intro 13180
gen 13181
mp 13160 13173 13182
mp 204 13151 13183
intro 13184
mp 191 12991 1213
spec 115 1 1213
spec 114 5 13187
mp 1229 13188 1555
mp 209 13186 13189
mp 1840 1841 13190
intro 13191
intro 13192
gen 13193
gen 13194
mp 195 13185 13195
intro 13196
nz 1
law 13198
+ 5 198
= 13200 7816
+ 1 6
= 13202 1799
= 6 0
imp 13203 13204
+ 1 173
= 13206 13
= 173 5
imp 13207 13208
all 13209
spec 46 198 1213
spec 13210 0 13211
spec 13205 5 13212
+ 17 6
= 13214 1
= 1 7818
refl 7816
law 13217
subst 13216 7816 5 7822 13218
subst 7794 5 7816 13219 1213
+ 17 5366
= 13221 1
spec 10291 1 10292
subst 13222 6701 7791 7802 13223
= 13214 25
refl 13200
law 13226
subst 13225 198 238 7860 13227
subst 13215 6700 7791 13224 13228
subst 13215 7791 7 7837 13229
subst 13215 7 7816 13220 13230
mp 13201 13213 13231
mp 13152 13199 13232
mp 89 1213 13233
intro 13234
gen 13235
mp 184 1213 13236
intro 13237
dne 13238
intro 13239
gen 13240
mp 187 13197 13241
intro 13242
spec 9680 1 1213
+ 277 5
= 13245 198
= 1 140
refl 25
law 13248
subst 13247 25 5 1213 13249
subst 1552 5 25 13250 1554
= 13245 1
+ 51 42
s 25
= 1 10278
= 10278 1
+ 42 51
= 10285 1
+ 1 7795
spec 6702 17 6704
+ 1 7813
= 10294 8
refl 13261
law 13263
subst 13262 7813 7795 8225 13264
+ 10281 1
= 13266 5456
spec 22 17 5146
spec 13267 51 13268
subst 13258 13261 13259 13265 13269
subst 13258 13259 13253 13260 13270
s 42
= 1 10285
+ 42 0
s 13274
= 10310 198
add0 42
law 13277
refl 13275
law 13279
subst 13276 13274 42 13278 13280
addS 42 0
law 13282
subst 13258 13275 13272 13281 13283
refl 13257
law 13285
subst 13273 13257 13272 13284 13286
= 10278 198
spec 3633 1 3634
refl 13254
law 13290
subst 13288 25 42 13289 13291
subst 13256 13272 13257 13287 13292
subst 13256 13257 13253 13271 13293
subst 13255 13254 13253 13294 13291
+ 6010 5
= 13296 1
= 10336 238
refl 7804
law 13299
subst 13298 25 42 13289 13300
= 13037 10431
spec 7252 17 7253
spec 13302 1 13303
subst 13297 7804 13253 13301 13304
= 13245 13
refl 174
law 13307
subst 13306 173 7795 8240 13308
subst 13252 7803 13253 13305 13309
subst 13252 13253 13254 13295 13310
subst 13246 25 5 13251 13311
mp 175 13244 13312
intro 13313
mp 9682 1213 13314
intro 13315
gen 13316
mp 112 1213 13317
intro 13318
dne 13319
intro 13320
gen 13321
gen 13322
mp 181 13243 13323
intro 13324
spec 135 1 1213
+ 118 5
= 13327 18
= 5933 118
= 3434 117
imp 13329 13330
= 3304 8
= 3303 5
imp 13332 13333
all 13334
spec 40 118 1213
spec 13335 17 13336
spec 13331 5 13337
+ 3434 17
= 13339 1
+ 1 10281
+ 138 5
= 1 13342
= 13342 1
+ 10286 5
= 13345 1
+ 5 3632
spec 32 117 5474
+ 17 3434
= 13349 25
refl 5456
law 13351
subst 13350 118 3632 13025 13352
spec 10302 1 10303
subst 13346 5456 13347 13353 13354
subst 13346 13347 13341 13348 13355
= 13342 13
refl 164
law 13358
subst 13357 140 10281 10326 13359
subst 13344 13266 13341 13356 13360
subst 13343 164 13341 13361 13359
+ 3632 5
+ 5 132
+ 13364 17
= 13365 1
+ 1 140
+ 5 138
= 13368 8
refl 13367
law 13370
subst 13369 140 10281 10326 13371
+ 13364 1
= 13373 5626
spec 22 117 5146
spec 13374 5 13375
subst 13366 13367 13341 13372 13376
= 13339 42
refl 13327
law 13379
subst 13378 118 3632 13025 13380
subst 13340 13363 13341 13377 13381
subst 13340 13341 164 13362 13382
subst 13340 164 18 1213 13383
mp 13328 13338 13384
mp 119 13326 13385
intro 13386
mp 137 1213 13387
intro 13388
gen 13389
mp 167 1213 13390
intro 13391
dne 13392
intro 13393
gen 13394
gen 13395
gen 13396
mp 172 13325 13397
intro 13398
= 12845 151
imp 13400 89
all 13401
imp 13402 89
= 12857 12701
imp 13404 89
all 13405
imp 13406 89
+ 5841 5712
+ 12701 13408
= 13409 151
spec 13405 13408 1213
+ 5866 64
+ 12719 13412
= 13413 6359
= 1 4983
refl 902
law 13416
subst 13415 902 132 1213 13417
subst 4503 132 902 13418 4505
* 4983 5
+ 5866 13420
+ 12719 13421
* 4983 1
= 13422 13423
= 1 3434
refl 118
law 13426
subst 13425 118 17 1213 13427
subst 5014 17 118 13428 5021
= 13422 1
+ 5841 5981
+ 5027 13431
+ 64 13432
* 902 118
* 4983 3434
= 1 13435
= 13435 1
+ 5 256
* 13438 3632
+ 17 472
* 13440 13364
= 13441 1
+ 64 5841
+ 5027 5981
+ 13443 13444
+ 5865 5866
* 132 472
+ 5046 13447
+ 13446 13448
= 13449 1
+ 5841 13444
+ 64 13451
+ 5866 13448
+ 5865 13453
= 13454 5884
+ 5866 5073
+ 5046 7237
= 13456 13457
spec 8284 5027 8285
spec 13458 5981 13459
refl 13452
law 13461
subst 13455 13451 13432 13460 13462
+ 13446 1
+ 5865 7237
= 13464 13465
spec 6001 5841 6002
spec 13466 13444 13467
subst 13450 13452 13433 13463 13468
* 5 3632
* 256 3632
+ 13470 13471
* 17 13364
* 472 13364
+ 13473 13474
= 13475 1
+ 13443 13471
+ 13446 13474
= 13478 13464
= 13474 1
+ 5363 12701
+ 5685 12719
= 13482 1
+ 5027 12701
+ 5046 12719
= 13485 5073
spec 5692 117 5693
refl 13484
law 13488
subst 13486 12701 5981 13487 13489
+ 1 12719
= 13482 13491
refl 13481
law 13493
subst 13492 5363 5027 5694 13494
subst 13483 13484 13444 13490 13495
* 472 8
+ 5685 5691
= 13497 13498
* 509 8
* 509 5
+ 13501 8428
= 13500 13502
all 13503
spec 74 256 1213
spec 13504 1 13505
spec 13499 117 13506
subst 13480 13481 13444 13496 13507
refl 13477
law 13509
subst 13479 13471 13444 13508 13510
+ 1 13474
= 13475 13512
= 13473 1
+ 59 5841
+ 69 5866
= 13516 8104
refl 13515
law 13518
subst 13517 59 64 7297 13519
spec 5215 1 5216
spec 72 117 13521
subst 13514 13515 13443 13520 13522
refl 13472
law 13524
subst 13513 13470 13443 13523 13525
subst 13476 13477 13445 13511 13526
* 13440 1
+ 70 5691
= 13528 13529
* 140 1
+ 650 59
= 13531 13532
all 13533
spec 80 5 1213
spec 13534 256 13535
spec 13530 3632 13536
subst 13442 13472 13445 13527 13537
subst 13442 13445 13433 13469 13538
* 13438 118
* 13440 3434
= 13541 13528
refl 13540
law 13543
subst 13542 118 3632 13025 13544
* 1 3434
= 13435 13546
spec 5309 5 5310
refl 13434
law 13549
subst 13547 902 13438 13548 13550
subst 13437 13540 13439 13545 13551
subst 13437 13439 13433 13539 13552
subst 13436 13434 13433 13553 13550
+ 5027 5841
+ 64 13555
+ 5981 13556
+ 5046 5866
+ 5865 13558
+ 13447 13559
= 13560 1
+ 5981 13555
+ 64 13562
+ 13447 13558
+ 5865 13564
= 13565 5884
= 13564 1
+ 5981 5841
+ 5027 13568
+ 13447 5866
+ 5046 13570
= 13571 5073
+ 13447 1
+ 1 13447
= 13573 13574
spec 15 5981 1213
spec 13575 5841 13576
refl 13569
law 13578
subst 13572 13568 13431 13577 13579
+ 13447 5073
+ 5046 13573
= 13581 13582
* 256 509
+ 13584 8
+ 13584 1
+ 5 13586
= 13585 13587
all 13588
spec 34 5981 1213
spec 13589 5027 13590
spec 13583 5841 13591
subst 13567 13569 13432 13580 13592
refl 13563
law 13594
subst 13566 13562 13432 13593 13595
+ 13447 5884
+ 5865 13573
= 13597 13598
spec 13589 64 13590
spec 13599 13555 13600
subst 13561 13563 13433 13596 13601
* 902 1
+ 5841 13603
+ 5981 13604
+ 13447 13421
= 13606 13573
= 13421 1
+ 64 5027
+ 5841 13609
+ 5865 5046
+ 5866 13611
= 13612 1
+ 5841 5027
+ 64 13614
+ 5866 5046
+ 5865 13616
= 13617 5884
spec 8105 5027 8106
refl 13615
law 13620
subst 13618 13614 13555 13619 13621
+ 5866 5884
= 13623 13465
spec 8284 64 8285
spec 13624 5027 13625
subst 13613 13615 13556 13622 13626
= 13421 7237
= 13420 1
* 13438 1
* 13440 5
= 13631 1
+ 59 5363
+ 69 5685
= 13634 1
+ 64 5363
+ 5865 5685
= 13637 5884
refl 13636
law 13639
subst 13638 5363 5027 5694 13640
= 13634 5698
refl 13633
law 13643
subst 13642 59 64 7297 13644
subst 13635 13636 13609 13641 13645
spec 13530 1 13536
subst 13632 13633 13609 13646 13647
= 13420 64
refl 13603
law 13650
subst 13649 902 13438 13548 13651
subst 13629 13630 13609 13648 13652
refl 13604
law 13654
subst 13628 13603 13609 13653 13655
subst 13608 13610 13556 13627 13656
refl 13605
law 13658
subst 13607 13604 13556 13657 13659
+ 1 13421
= 13422 13661
+ 12701 13604
refl 13663
law 13664
subst 13662 12701 5981 13487 13665
subst 13430 13605 13557 13660 13666
subst 13430 13557 13433 13602 13667
subst 13430 13433 13434 13554 13668
subst 13424 118 17 13429 13669
subst 13414 902 132 13419 13670
mp 13410 13411 13671
intro 13672
mp 13407 1213 13673
intro 13674
gen 13675
mp 121 1213 13676
intro 13677
dne 13678
mp 13403 1213 13679
intro 13680
gen 13681
mp 136 1213 13682
intro 13683
dne 13684
intro 13685
intro 13686
gen 13687
gen 13688
gen 13689
gen 13690
mp 163 13399 13691
intro 13692
+ 10264 1
= 13694 138
imp 13695 89
all 13696
imp 13697 89
+ 672 1
= 13699 10264
imp 13700 89
all 13701
imp 13702 89
+ 10264 8
= 13704 138
spec 13701 8 1213
+ 672 18
= 13707 3632
+ 4983 1
= 13707 13709
= 13707 1
+ 5 10371
+ 1 13712
+ 902 118
+ 4983 3434
= 1 13715
= 13715 1
+ 13438 3632
+ 13440 13364
= 13719 1
+ 1 10371
+ 5 13721
spec 32 10371 5474
+ 256 3632
+ 5 13724
+ 472 13364
+ 17 13726
= 13727 25
= 13726 1
+ 1 10264
+ 5 672
= 13731 8
spec 5309 117 5310
refl 13730
law 13734
subst 13732 10264 10371 13733 13735
+ 472 8
+ 5 3356
= 13737 13738
+ 509 8
+ 5 3371
= 13740 13741
all 13742
spec 34 256 1213
spec 13743 1 13744
spec 13739 117 13745
subst 13729 13730 13721 13736 13746
refl 13725
law 13748
subst 13728 13724 13721 13747 13749
+ 13440 1
+ 17 3356
= 13751 13752
spec 5103 256 5104
spec 13753 3632 13754
subst 13720 13725 13722 13750 13755
subst 13720 13722 13713 13723 13756
+ 13438 118
+ 13440 3434
= 13759 13751
refl 13758
law 13761
subst 13760 118 3632 13025 13762
+ 1 3434
= 13715 13764
refl 13714
law 13766
subst 13765 902 13438 13548 13767
subst 13717 13758 13718 13763 13768
subst 13717 13718 13713 13757 13769
subst 13716 13714 13713 13770 13767
+ 10371 13
+ 132 472
+ 13773 5156
= 13774 1
+ 1 13438
+ 117 13776
+ 5 13440
+ 132 13778
= 13779 1
+ 117 13438
+ 1 13781
+ 132 13440
+ 5 13783
= 13784 8
+ 132 25
= 13786 10301
spec 5617 5 5618
spec 13787 256 13788
refl 13782
law 13790
subst 13785 13781 13712 13789 13791
spec 5627 13438 5628
subst 13780 13782 13713 13792 13793
+ 256 13
+ 117 13795
+ 472 5156
+ 132 13797
= 13798 133
= 13797 1
+ 1 902
+ 5 4983
= 13802 8
refl 13801
law 13804
subst 13803 902 13438 13548 13805
spec 13739 5 13745
subst 13800 13801 13776 13806 13807
refl 13796
law 13809
subst 13799 13795 13776 13808 13810
+ 13773 1
+ 132 3356
= 13812 13813
+ 902 1
= 13815 5614
all 13816
spec 23 117 1213
spec 13817 256 13818
spec 13814 13 13819
subst 13775 13796 13777 13811 13820
subst 13775 13777 13713 13794 13821
+ 10371 8
+ 13773 18
= 13824 13812
refl 13823
law 13826
subst 13825 8 13 5416 13827
+ 1 18
= 13707 13829
refl 13704
law 13831
subst 13830 10264 10371 13733 13832
subst 13711 13823 13772 13828 13833
subst 13711 13772 13713 13822 13834
subst 13711 13713 13714 13771 13835
subst 13710 118 17 13429 13836
subst 13708 902 132 13419 13837
mp 13705 13706 13838
intro 13839
mp 13703 1213 13840
intro 13841
gen 13842
mp 121 1213 13843
intro 13844
dne 13845
mp 13698 1213 13846
intro 13847
gen 13848
mp 136 1213 13849
intro 13850
dne 13851
intro 13852
intro 13853
gen 13854
gen 13855
gen 13856
gen 13857
mp 150 13693 13858
intro 13859
= 5625 17
spec 11010 8 1213
+ 256 18
= 13863 1
= 13863 13
= 1 3303
subst 13866 3434 117 1213 3441
refl 117
law 13868
subst 7040 117 3434 13867 13869
+ 1 13364
+ 3303 5
= 1 13872
= 13872 1
+ 3629 5
= 13875 1
+ 5 5150
spec 32 132 5474
+ 17 902
= 13879 25
spec 5381 1 5382
refl 5626
law 13882
subst 13880 133 5150 13881 13883
+ 3629 1
+ 17 1201
= 13885 13886
spec 5103 132 5104
spec 13887 1 13888
subst 13876 5626 13877 13884 13889
subst 13876 13877 13871 13878 13890
= 13872 13
spec 5381 5 5382
refl 5933
law 13894
subst 13892 3434 13364 13893 13895
subst 13874 13373 13871 13891 13896
subst 13873 5933 13871 13897 13895
+ 132 13
+ 256 5156
= 13900 1
+ 5 3303
= 13902 8
refl 13764
law 13904
subst 13903 3434 13364 13893 13905
all 13739
spec 34 132 1213
spec 13907 1 13908
spec 5616 5 13909
subst 13901 13764 13871 13906 13910
= 13863 1201
refl 5625
law 13913
subst 13912 8 13 5416 13914
subst 13864 13899 13871 13911 13915
subst 13864 13871 5933 13898 13916
subst 13865 3434 117 13870 13917
subst 13864 118 17 13429 13918
mp 13861 13862 13919
intro 13920
mp 11012 1213 13921
intro 13922
gen 13923
mp 121 1213 13924
intro 13925
dne 13926
mp 4647 1213 13927
intro 13928
gen 13929
mp 121 1213 13930
intro 13931
dne 13932
intro 13933
intro 13934
gen 13935
gen 13936
gen 13937
mp 131 13860 13938
intro 13939
= 7816 1
spec 111 0 1213
= 7818 1
subst 13943 5 1 1213 7822
mp 13941 13942 13944
intro 13945
intro 13946
gen 13947
gen 13948
mp 116 13940 13949
intro 13950
= 1817 198
spec 105 51 1213
= 1 6
subst 13954 198 238 7860 13177
subst 7846 238 198 13955 7844
mp 13952 13953 13956
intro 13957
gen 13958
mp 108 13951 13959
intro 13960
spec 100 1 1213
spec 3 1 1213
mp 3 13962 13963
intro 13964
gen 13965
mp 103 13961 13966
intro 13967
= 1799 1
spec 95 0 1213
mp 13969 13970 7850
intro 13971
gen 13972
mp 98 13968 13973
intro 13974
spec 90 51 1213
mp 53 13976 5260
intro 13977
gen 13978
mp 93 13975 13979
intro 13980
* 69 198
* 5 198
* 17 13983
= 13982 13984
imp 84 13985
all 13986
* 59 0
* 1 0
* 5 13989
= 13988 13990
ind 84
* 69 0
= 13993 1
* 5 0
= 10938 70
= 1 13995
mul0 1
law 13998
refl 13989
law 14000
subst 13997 13989 0 13999 14001
refl 13995
law 14003
subst 13996 0 13989 14002 14004
= 1 10938
mul0 5
law 14007
subst 14006 13995 0 14008 14004
subst 9375 13995 13990 14005 14009
mul0 59
law 14011
subst 13994 0 13990 14010 14012
mp 13991 13992 14013
* 795 6
= 14015 1
+ 82 69
* 795 5
+ 14018 795
= 14019 1
+ 83 69
+ 8536 795
= 14022 1
+ 59 5
* 17 14024
+ 69 17
* 117 14026
= 14027 650
* 17 6
= 1 14029
mulS 5 1
law 14031
refl 13983
law 14033
subst 14030 13983 14024 14032 14034
refl 14025
law 14036
subst 14028 14024 13983 14035 14037
= 1 14027
+ 69 1
* 117 14040
+ 8536 650
= 14041 14042
spec 6069 59 6070
spec 14043 5 14044
subst 14039 14025 14021 14045 14037
subst 14023 14025 13984 14038 14046
= 14019 7600
refl 14017
law 14049
subst 14048 82 83 1213 14050
subst 14020 14021 13984 14047 14051
mulS 69 1
law 14053
subst 14016 14017 13984 14052 14054
intro 14055
gen 14056
mp 13987 14014 14057
gen 14058
gen 14059
mp 87 13981 14060
intro 14061
+ 117 17
* 14063 5
= 14064 1
* 1 18
* 5 14063
= 14067 1
+ 7205 64
+ 5841 5865
= 14070 1
+ 70 64
+ 153 5865
= 14073 10889
spec 66 1 1213
spec 65 5 14075
refl 14072
law 14077
subst 14074 64 59 14076 14078
+ 1 5865
= 14070 14080
spec 65 17 14075
refl 14069
law 14083
subst 14081 7205 70 14082 14084
subst 14071 14072 77 14079 14085
spec 10488 5 10489
subst 14068 14069 77 14086 14087
* 14063 1
* 1 14063
= 14089 14090
spec 66 18 1213
spec 14091 1 14092
subst 14065 14066 77 14088 14093
gen 14094
gen 14095
gen 14096
mp 81 14062 14097
intro 14098
* 17 13200
* 17 198
+ 69 14101
= 14100 14102
imp 72 14103
all 14104
* 5 1799
+ 59 13995
= 14106 14107
ind 72
* 17 7816
= 14110 1
= 69 1
+ 59 0
+ 69 0
= 14114 14040
refl 14113
law 14116
subst 14115 0 13995 14009 14117
= 1 14114
add0 59
law 14120
subst 14119 14113 59 14121 14117
subst 14112 14113 14107 14118 14122
= 14110 70
refl 14106
law 14125
subst 14124 1799 1 7850 14126
subst 14111 59 14107 14123 14127
mp 14108 14109 14128
* 117 13214
= 14130 1
* 17 9
s 18
* 117 14133
= 14134 1
+ 68 17
* 117 18
+ 14137 117
= 14138 1
+ 71 17
+ 795 153
+ 14141 117
= 14142 1
+ 70 17
+ 69 14144
+ 153 117
+ 795 14146
+ 795 1
= 14147 14148
* 117 6
= 1 14150
mulS 17 1
law 14152
refl 14101
law 14154
subst 14151 14101 14144 14153 14155
refl 14145
law 14157
subst 14149 14144 14101 14156 14158
+ 14141 1
+ 795 10889
= 14160 14161
+ 5836 5
+ 14163 1
+ 5836 8
= 14164 14165
all 14166
spec 23 69 1213
spec 14167 70 14168
spec 14162 17 14169
subst 14143 14145 14102 14159 14170
= 14138 3632
refl 14136
law 14173
subst 14172 68 71 1213 14174
subst 14139 14140 14102 14171 14175
mulS 17 8
law 14177
subst 14135 14136 14102 14176 14178
= 14130 650
addS 5 1
law 14181
refl 14100
law 14183
subst 14180 13200 9 14182 14184
subst 14131 14132 14102 14179 14185
intro 14186
gen 14187
mp 14105 14129 14188
gen 14189
gen 14190
mp 75 14099 14191
intro 14192
= 13983 11571
imp 65 14194
all 14195
= 13989 48
ind 65
= 13995 1
* 0 5
= 1 14200
spec 49 1 1213
refl 48
law 14203
subst 14201 48 0 14202 14204
subst 14199 0 48 14205 13999
mp 14197 14198 14206
= 14029 1
= 14026 1
+ 64 5
= 1 2738
spec 62 1 1213
spec 61 5 14212
refl 11571
law 14214
subst 14211 11571 14210 14213 14215
= 14026 42
refl 14024
law 14218
subst 14217 59 64 1213 14219
subst 14209 14210 11571 14216 14220
subst 14208 14024 11571 14221 14032
intro 14222
gen 14223
mp 14196 14207 14224
gen 14225
mp 67 14193 14226
intro 14227
* 6 198
+ 13983 198
= 14229 14230
imp 61 14231
all 14232
+ 13989 0
= 11712 14234
ind 61
= 11716 1
+ 13995 0
= 1 14238
add0 13989
law 14240
refl 14234
law 14242
subst 14239 14234 13989 14241 14243
subst 9375 13989 14234 14244 14002
subst 14237 0 14234 14245 11720
mp 14235 14236 14246
* 173 6
= 14248 1
+ 393 173
= 14250 1
+ 60 6
+ 69 5
+ 14253 173
= 14254 1
+ 60 5
s 14256
+ 14253 17
s 14258
= 14259 1
+ 14024 1
s 14261
+ 14026 5
s 14263
= 14264 1
+ 14024 198
+ 14026 6
= 14267 13202
refl 14266
law 14269
subst 14268 14024 13983 14035 14270
= 1 14267
addS 14024 1
law 14273
subst 14272 14266 14262 14274 14270
subst 14265 14266 14230 14271 14275
= 14259 198
+ 14253 1
+ 14040 5
= 14278 14279
+ 885 1
+ 14148 5
= 14281 14282
all 14283
spec 29 59 1213
spec 14284 1 14285
spec 14280 5 14286
refl 14257
law 14288
subst 14277 14256 14261 14287 14289
subst 14260 14262 14230 14276 14290
addS 60 5
law 14292
subst 14255 14257 14230 14291 14293
= 14250 13206
subst 14295 58 60 1213 11840
subst 14251 14252 14230 14294 14296
mulS 6 1
law 14298
subst 14249 11838 14230 14297 14299
intro 14300
gen 14301
mp 14233 14247 14302
gen 14303
mp 63 14228 14304
intro 14305
* 51 198
= 14307 198
imp 56 14308
all 14309
* 51 0
= 14311 0
ind 56
mul0 51
law 14314
mp 14312 14313 14315
* 51 6
= 14317 1
+ 55 51
+ 374 51
= 14320 1
+ 55 0
s 14322
+ 374 0
s 14324
= 14325 1
s 55
= 375 198
refl 14327
law 14329
subst 14328 55 1 1213 14330
= 14325 198
add0 55
law 14333
refl 14323
law 14335
subst 14332 14322 55 14334 14336
subst 14326 14327 198 14331 14337
addS 55 0
law 14339
subst 14321 14323 198 14338 14340
mulS 51 1
law 14342
subst 14318 14319 198 14341 14343
intro 14344
gen 14345
mp 14310 14316 14346
mp 57 14306 14347
intro 14348
= 5198 1
+ 13989 1
+ 13995 5
= 14352 1
= 14352 13
refl 14351
law 14355
subst 14354 13989 0 13999 14356
subst 14353 2 1 13963 14357
mulS 1 0
law 14359
subst 14350 14351 1 14358 14360
gen 14361
mp 54 14349 14362
intro 14363
* 0 198
= 14365 0
imp 49 14366
all 14367
* 0 0
= 14369 0
ind 49
mul0 0
law 14372
mp 14370 14371 14373
* 0 6
= 14375 1
+ 48 0
+ 14200 0
= 14378 1
add0 48
law 14380
subst 14379 48 0 1213 14381
mulS 0 1
law 14383
subst 14376 14377 0 14382 14384
intro 14385
gen 14386
mp 14368 14374 14387
mp 50 14364 14388
intro 14389
= 118 25
imp 14391 10792
= 133 8
= 132 5
imp 14393 14394
all 14395
spec 40 17 1213
spec 14396 5 14397
spec 14392 1 14398
= 140 1
= 10281 1
spec 14 5 7843
subst 14401 13 8 14402 1213
subst 14400 42 8 14403 13289
mp 36 14399 14404
intro 14405
gen 14406
gen 14407
gen 14408
mp 47 14390 14409
intro 14410
+ 17 198
= 14412 13200
imp 14413 37
imp 38 14414
all 14415
= 7816 1799
imp 14417 109
ind 38
subst 13943 1799 1 7850 1213
subst 1574 7816 1 14420 13219
intro 14421
mp 14418 14419 14422
= 13254 9
inj 25 8
law 14425
= 10277 1
subst 14427 13200 9 14182 1213
= 1 10277
addS 17 1
law 14430
refl 14412
law 14432
subst 14429 14412 13254 14431 14433
subst 13256 14412 9 14428 14434
mp 14424 14426 14435
mp 36 1213 14436
intro 14437
intro 14438
gen 14439
mp 14416 14423 14440
gen 14441
gen 14442
mp 41 14411 14443
intro 14444
+ 117 18
= 14446 1
+ 14063 5
= 14448 1
+ 5156 1
+ 17 117
+ 14451 1
= 14452 5911
spec 5103 17 5104
spec 14453 1 14454
= 14448 13
spec 3633 5 3634
refl 19
law 14458
subst 14456 18 5156 14457 14459
subst 14449 14450 31 14455 14460
= 1 14448
+ 14063 1
= 14463 5910
spec 5935 5 5936
spec 14464 1 14465
subst 14462 19 20 14466 14459
subst 14447 19 31 14461 14467
gen 14468
gen 14469
gen 14470
mp 35 14445 14471
intro 14472
+ 17 13
+ 140 17
= 1 14475
spec 5935 1 5936
spec 5102 5 14477
refl 26
law 14479
subst 14476 26 14474 14478 14480
= 14446 118
refl 20
law 14483
subst 14482 8 13 5416 14484
subst 14447 14474 26 14481 14485
subst 14449 20 26 14486 14466
gen 14487
gen 14488
gen 14489
mp 30 14473 14490
intro 14491
+ 18 198
+ 17 13200
= 14493 14494
imp 21 14495
all 14496
+ 8 0
+ 5 1799
= 14498 14499
ind 21
+ 18 0
= 14502 1
= 18 25
= 1 7816
refl 1799
law 14506
subst 14505 1799 1 7850 14507
refl 8
law 14509
subst 14504 1 1799 14508 14510
add0 8
law 14512
subst 14503 8 14499 14511 14513
mp 14500 14501 14514
+ 14063 6
= 14516 1
s 19
s 14448
= 14519 1
s 20
s 14446
= 14522 1
+ 17 9
+ 117 14133
= 14525 118
= 1 13214
subst 14527 13200 9 14182 13227
refl 14524
law 14529
subst 14526 9 13200 14528 14530
= 1 14525
addS 17 8
law 14533
subst 14532 14524 14521 14534 14530
subst 14523 14524 14494 14531 14535
= 14519 198
refl 14518
law 14538
subst 14537 19 20 1213 14539
subst 14520 14521 14494 14536 14540
addS 18 1
law 14542
subst 14517 14518 14494 14541 14543
intro 14544
gen 14545
mp 14497 14515 14546
gen 14547
gen 14548
mp 24 14492 14549
intro 14550
= 13200 7786
imp 14 14552
all 14553
= 1799 2
ind 14
+ 0 5
= 1 14557
refl 2
law 14559
subst 14558 2 1 13963 14560
subst 13941 1 2 14561 7850
mp 14555 14556 14562
= 14133 1
s 13
= 1 7789
spec 11 1 1213
spec 10 5 14567
subst 14566 7786 14565 14568 7862
= 14133 198
refl 9
law 14571
subst 14570 8 13 1213 14572
subst 14564 14565 7786 14569 14573
subst 13215 9 7786 14574 14182
intro 14575
gen 14576
mp 14554 14563 14577
gen 14578
mp 16 14551 14579
intro 14580
+ 6 198
s 13200
= 14582 14583
imp 10 14584
all 14585
+ 198 0
= 14587 7847
ind 10
+ 6 0
= 14590 1
subst 13154 1 1799 14508 13177
add0 198
law 14593
subst 14591 198 7847 14592 14594
mp 14588 14589 14595
+ 173 6
= 14597 1
s 7
s 7792
= 14600 1
s 9
s 14133
= 14603 198
refl 14602
law 14605
subst 14604 9 13200 14528 14606
= 14600 198
refl 14599
law 14609
subst 14608 7 9 1213 14610
subst 14601 14602 14583 14607 14611
addS 6 1
law 14613
subst 14598 14599 14583 14612 14614
intro 14615
gen 14616
mp 14586 14596 14617
gen 14618
mp 12 14581 14619
intro 14620
+ 0 198
= 14622 198
imp 3 14623
all 14624
+ 0 0
= 14626 0
ind 3
add0 0
law 14629
mp 14627 14628 14630
+ 0 6
= 14632 1
s 2
s 14557
= 14635 198
refl 14634
law 14637
subst 14636 2 1 1213 14638
addS 0 1
law 14640
subst 14633 14634 198 14639 14641
intro 14642
gen 14643
mp 14625 14631 14644
mp 4 14621 14645"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 14
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 14 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 = n3) → (n0 = n1))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → ((n2 = n3) → (n0 = n1))))))))) :=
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
