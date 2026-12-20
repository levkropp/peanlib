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
v n2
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
* 3 13
+ 18 1
= 5 19
imp 20 7
all 21
imp 22 7
imp 23 7
imp 17 24
imp 25 7
s 5
+ 27 3
v n6
= 28 29
imp 30 7
all 31
imp 32 7
s 11
+ 34 3
v n3
* 27 36
s 37
= 35 38
imp 39 7
all 40
imp 41 7
v n4
* 3 38
+ 44 11
= 43 45
imp 46 7
all 47
imp 48 7
imp 49 7
imp 42 50
imp 51 7
* 27 11
s 53
+ 54 3
s 27
* 56 36
s 57
= 55 58
imp 59 7
all 60
imp 61 7
* 3 58
+ 63 53
= 43 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 62 69
imp 70 7
imp 52 71
imp 33 72
all 73
all 74
s 36
+ 76 3
s 43
* 78 11
s 79
= 77 80
imp 81 7
all 82
imp 83 7
* 3 80
+ 85 36
= 5 86
imp 87 7
all 88
imp 89 7
imp 90 7
imp 84 91
imp 92 7
imp 93 7
imp 75 94
imp 95 7
imp 96 7
imp 26 97
imp 98 7
imp 99 7
all 100
imp 101 7
imp 102 7
all 103
imp 104 7
s 34
+ 106 3
= 107 53
imp 108 7
all 109
imp 110 7
imp 105 111
imp 10 112
all 113
all 114"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 83
all 156
imp 157 83
imp 102 158
all 159
all 160
= 7 5
imp 162 83
all 163
imp 164 83
imp 165 83
all 166
= 1 0
imp 168 83
s 1
= 5 170
imp 171 83
all 172
imp 173 83
imp 169 174
all 175
imp 102 83
= 8 17
imp 178 83
all 179
imp 180 83
imp 177 181
all 182
all 183
imp 98 83
= 154 5
imp 186 83
all 187
imp 188 83
imp 185 189
imp 102 190
all 191
all 192
imp 181 98
imp 102 194
all 195
all 196
= 7 17
imp 198 83
all 199
imp 200 83
imp 177 201
all 202
all 203
s 121
+ 205 1
v n5
s 207
= 206 208
imp 209 83
all 210
imp 211 83
* 205 5
+ 213 106
= 214 207
* 205 1
+ 216 17
= 217 207
imp 218 181
imp 215 219
imp 212 220
all 221
all 222
all 223
all 224
all 225
all 226
s 106
= 154 228
imp 229 83
all 230
imp 231 83
* 228 1
+ 233 17
= 234 121
imp 235 83
all 236
imp 237 83
imp 238 83
imp 232 239
imp 240 83
= 7 228
imp 242 83
all 243
imp 244 83
+ 233 5
= 246 121
imp 247 83
all 248
imp 249 83
imp 250 83
imp 245 251
imp 252 83
imp 253 98
imp 241 254
all 255
all 256
all 257
all 258
* 153 106
s 260
= 7 261
imp 262 83
all 263
imp 264 83
* 1 261
+ 266 5
= 121 267
imp 268 83
all 269
imp 270 83
imp 271 83
imp 265 272
imp 273 83
* 261 1
+ 275 5
= 276 121
imp 277 83
all 278
imp 279 83
imp 280 83
imp 265 281
imp 282 83
imp 274 283
all 284
all 285
all 286
all 287
* 228 121
s 289
= 154 290
imp 291 83
all 292
imp 293 83
* 1 290
+ 295 17
= 207 296
imp 297 83
all 298
imp 299 83
imp 300 83
imp 294 301
imp 302 83
= 7 290
imp 304 83
all 305
imp 306 83
+ 295 5
= 207 308
imp 309 83
all 310
imp 311 83
imp 312 83
imp 307 313
imp 314 83
imp 315 98
imp 303 316
all 317
all 318
all 319
all 320
all 321
s 51
+ 323 1
* 51 5
s 325
= 324 326
imp 327 83
all 328
imp 329 83
* 1 326
+ 331 51
= 17 332
imp 333 83
all 334
imp 335 83
imp 336 83
imp 330 337
imp 338 83
= 154 0
imp 340 83
all 341
imp 342 83
* 153 5
s 344
+ 345 1
s 153
* 347 106
s 348
= 346 349
imp 350 83
all 351
imp 352 83
* 1 349
+ 354 344
= 121 355
imp 356 83
all 357
imp 358 83
imp 359 83
imp 353 360
imp 361 83
imp 274 362
imp 343 363
all 364
all 365
+ 228 1
= 367 326
imp 368 83
all 369
imp 370 83
+ 331 106
= 17 372
imp 373 83
all 374
imp 375 83
imp 376 83
imp 371 377
imp 378 83
imp 379 83
imp 366 380
imp 381 83
imp 382 83
imp 339 383
imp 384 83
imp 385 83
all 386
imp 387 83
imp 388 83
all 389
imp 390 83
= 1 51
imp 391 392
all 393
+ 51 1
= 395 6
imp 396 83
all 397
imp 398 83
all 399
= 246 17
imp 401 83
all 402
imp 403 83
imp 404 83
imp 245 405
imp 406 83
imp 407 83
all 408
imp 409 83
all 410
all 411
imp 283 274
all 413
all 414
all 415
all 416
imp 274 83
all 418
imp 419 83
all 420
all 421
all 422
v n6
s 424
= 154 425
imp 426 83
all 427
imp 428 83
imp 429 363
all 430
all 431
s 205
* 433 5
s 434
= 367 435
imp 436 83
all 437
imp 438 83
* 1 435
+ 440 106
= 17 441
imp 442 83
all 443
imp 444 83
imp 445 83
imp 439 446
imp 447 83
imp 448 83
imp 432 449
imp 450 83
imp 451 83
imp 339 452
imp 453 83
imp 454 83
all 455
imp 456 83
imp 457 83
all 458
imp 459 83
v n7
= 154 461
imp 462 83
all 463
imp 464 83
imp 465 363
all 466
all 467
* 208 5
s 469
= 367 470
imp 471 83
all 472
imp 473 83
* 1 470
+ 475 106
= 17 476
imp 477 83
all 478
imp 479 83
imp 480 83
imp 474 481
imp 482 83
imp 483 83
imp 468 484
imp 485 83
imp 486 83
imp 339 487
imp 488 83
imp 489 83
all 490
imp 491 83
imp 492 83
all 493
imp 494 83
* 153 1
= 5 496
imp 497 83
imp 495 498
imp 499 83
imp 500 83
all 501
imp 502 83
imp 460 503
all 504
all 505
= 395 17
imp 507 83
all 508
imp 509 83
= 395 5
imp 511 83
all 512
imp 513 83
= 395 69
imp 515 83
all 516
imp 517 83
imp 514 518
imp 510 519
all 520
all 521
= 154 424
imp 523 83
all 524
imp 525 83
imp 526 363
all 527
all 528
s 213
= 367 530
imp 531 83
all 532
imp 533 83
* 1 530
+ 535 106
= 17 536
imp 537 83
all 538
imp 539 83
imp 540 83
imp 534 541
imp 542 83
imp 543 83
imp 529 544
imp 545 83
imp 546 83
imp 339 547
imp 548 83
imp 549 83
all 550
imp 551 83
imp 552 83
all 553
imp 554 83
imp 555 514
all 556
all 557
+ 5 323
+ 559 1
= 560 344
imp 561 83
all 562
imp 563 83
s 6
+ 565 1
= 566 559
imp 567 83
all 568
imp 569 83
+ 347 1
+ 17 323
= 571 572
imp 573 83
all 574
imp 575 83
+ 572 1
= 577 5
imp 578 83
all 579
imp 580 83
= 571 5
imp 582 83
all 583
imp 584 83
imp 581 585
imp 576 586
s 228
+ 588 1
= 589 17
imp 590 83
all 591
imp 592 83
= 589 5
imp 594 83
all 595
imp 596 83
imp 102 597
imp 593 598
all 599
+ 1 323
s 170
hyp
spec 119 602 603
spec 600 601 604
spec 587 58 605
= 602 601
= 565 1
imp 608 585
spec 104 602 603
spec 609 601 610
+ 51 395
= 1 559
= 559 1
+ 51 51
+ 1 615
+ 5 615
= 617 1
+ 1 51
+ 51 619
+ 5 51
+ 51 621
= 622 395
spec 15 1 603
spec 14 51 624
refl 620
law 626
subst 623 619 395 625 627
+ 5 395
+ 51 8
= 629 630
spec 34 1 603
spec 33 51 632
spec 631 51 633
subst 618 620 612 628 634
= 559 8
= 1 615
= 615 1
+ 51 0
s 639
= 640 170
add0 51
law 642
refl 640
law 644
subst 641 639 51 643 645
addS 51 0
law 647
subst 638 640 323 646 648
refl 615
law 650
subst 637 615 323 649 651
refl 601
law 653
subst 636 323 615 652 654
subst 614 616 612 635 655
subst 613 601 612 656 654
+ 395 51
+ 51 5
+ 659 51
= 660 1
+ 659 1
= 662 630
all 663
spec 23 51 603
spec 664 1 665
spec 663 51 666
subst 661 620 612 628 667
s 395
= 1 660
+ 395 0
s 671
+ 659 0
s 673
= 674 170
add0 395
law 676
refl 672
law 678
subst 675 671 395 677 679
addS 395 0
law 681
subst 661 672 669 680 682
refl 658
law 684
subst 670 658 669 683 685
= 565 170
= 6 1
= 1 621
= 621 1
+ 1 0
s 691
+ 5 0
s 693
= 694 170
add0 1
law 696
refl 692
law 698
subst 695 691 1 697 699
addS 1 0
law 701
subst 690 692 170 700 702
refl 619
law 704
subst 689 619 170 703 705
subst 688 619 395 625 706
refl 602
law 708
subst 687 170 395 707 709
subst 608 669 658 686 710
subst 608 658 612 668 711
subst 608 612 601 657 712
mp 607 611 713
mp 570 606 714
+ 5 69
+ 716 1
= 717 344
imp 718 83
all 719
imp 720 83
= 560 716
imp 722 83
all 723
imp 724 83
* 106 17
+ 17 726
= 577 727
imp 728 83
all 729
imp 730 83
+ 727 1
= 732 5
imp 733 83
all 734
imp 735 83
imp 736 581
imp 731 737
+ 106 323
+ 739 1
= 740 17
imp 741 83
all 742
imp 743 83
= 740 5
imp 745 83
all 746
imp 747 83
imp 102 748
imp 744 749
all 750
+ 1 59
spec 119 601 603
spec 751 752 753
spec 738 58 754
= 324 69
imp 756 83
all 757
imp 758 83
= 25 17
imp 760 83
all 761
imp 762 83
= 324 5
imp 764 83
all 765
imp 766 83
= 577 18
imp 768 83
all 769
imp 770 83
imp 767 771
imp 763 772
= 107 106
imp 774 83
all 775
imp 776 83
+ 106 17
+ 778 1
= 779 129
imp 780 83
all 781
imp 782 83
imp 102 783
imp 777 784
all 785
spec 138 1 603
spec 137 1 787
spec 786 323 788
spec 773 59 789
spec 86 1 603
mp 86 790 791
= 25 69
imp 793 83
all 794
imp 795 83
= 324 17
imp 797 83
all 798
imp 799 83
= 324 106
imp 801 83
all 802
imp 803 83
imp 115 767
imp 804 805
imp 102 767
imp 800 807
all 808
spec 119 323 603
spec 809 5 810
spec 806 59 811
mp 800 812 603
* 17 51
+ 814 1
= 815 69
imp 816 83
all 817
imp 818 83
= 25 814
imp 820 83
all 821
imp 822 83
* 106 51
= 107 824
imp 825 83
all 826
imp 827 83
+ 824 1
= 829 5
imp 830 83
all 831
imp 832 83
imp 833 115
imp 828 834
= 122 17
imp 836 83
all 837
imp 838 83
= 122 5
imp 840 83
all 841
imp 842 83
imp 102 843
imp 839 844
all 845
* 5 51
spec 119 5 603
spec 846 847 848
spec 835 59 849
= 5 847
= 17 1
imp 852 115
spec 104 5 603
spec 853 847 854
= 1 814
spec 53 5 603
refl 847
law 858
subst 856 847 5 857 859
mp 851 855 860
mp 823 850 861
+ 69 1
= 863 69
imp 864 83
all 865
imp 866 83
= 829 726
imp 868 83
all 869
imp 870 83
+ 726 1
= 872 5
imp 873 83
all 874
imp 875 83
imp 876 833
imp 871 877
* 121 51
+ 879 1
= 880 17
imp 881 83
all 882
imp 883 83
= 880 5
imp 885 83
all 886
imp 887 83
imp 102 888
imp 884 889
all 890
spec 119 847 603
spec 891 59 892
spec 878 59 893
= 829 142
imp 895 83
all 896
imp 897 83
imp 514 898
imp 777 899
= 122 121
imp 901 83
all 902
imp 903 83
* 121 5
= 141 905
imp 906 83
all 907
imp 908 83
imp 102 909
imp 904 910
all 911
+ 207 1
= 913 106
imp 914 83
all 915
imp 916 83
* 207 17
+ 918 1
= 919 142
imp 920 83
all 921
imp 922 83
imp 102 923
imp 917 924
all 925
all 926
spec 151 5 603
spec 927 5 928
spec 912 51 929
spec 900 1 930
spec 86 5 603
mp 763 931 932
imp 495 514
spec 557 5 603
spec 934 1 935
mp 555 936 603
mp 514 933 937
mp 819 894 938
= 59 59
= 69 1
imp 941 876
spec 104 59 603
spec 942 59 943
refl 59
law 945
mp 940 944 946
mp 867 939 947
mp 819 862 948
mp 796 813 949
mp 759 792 950
mp 725 755 951
= 752 58
= 716 1
imp 954 736
spec 104 752 603
spec 955 58 956
+ 1 64
= 1 344
= 344 1
* 659 1
+ 51 17
* 962 5
= 963 1
+ 55 59
+ 325 69
= 966 1
= 716 8
* 1 17
= 70 969
spec 66 5 603
spec 970 1 971
refl 752
law 973
subst 968 59 64 972 974
+ 1 69
= 966 976
spec 56 1 603
refl 965
law 979
subst 977 55 1 978 980
subst 967 752 958 975 981
* 962 1
+ 55 70
= 983 984
= 961 965
all 986
spec 80 51 603
spec 987 5 988
spec 985 1 989
subst 964 965 958 982 990
= 344 64
= 153 1
= 25 42
spec 15 5 603
spec 994 51 995
+ 17 51
= 1 997
= 997 1
+ 17 0
s 1000
= 1001 170
add0 5
law 1003
refl 694
law 1005
subst 1002 693 5 1004 1006
addS 5 0
law 1008
subst 999 694 6 1007 1009
refl 621
law 1011
subst 998 621 6 1010 1012
subst 993 621 659 996 1013
refl 58
law 1015
subst 992 6 659 1014 1016
subst 960 961 958 991 1017
subst 959 58 958 1018 1016
subst 954 958 58 1019 975
mp 953 957 1020
mp 721 952 1021
mp 564 715 1022
intro 1023
intro 1024
gen 1025
gen 1026
intro 1027
imp 460 514
all 1029
imp 557 1030
all 1031
imp 391 514
all 1033
ind 557
= 1 5
spec 393 1 603
mp 391 1037 603
refl 1
law 1039
subst 1036 1 51 1038 1040
spec 399 0 603
subst 514 51 1 1041 1042
intro 1043
gen 1044
mp 1034 1035 1045
s 461
= 154 1047
imp 1048 83
all 1049
imp 1050 83
imp 1051 363
all 1052
all 1053
s 208
* 1055 5
s 1056
= 367 1057
imp 1058 83
all 1059
imp 1060 83
* 1 1057
+ 1062 106
= 17 1063
imp 1064 83
all 1065
imp 1066 83
imp 1067 83
imp 1061 1068
imp 1069 83
imp 1070 83
imp 1054 1071
imp 1072 83
imp 1073 83
imp 339 1074
imp 1075 83
imp 1076 83
all 1077
imp 1078 83
imp 1079 83
all 1080
imp 1081 83
v n8
= 154 1083
imp 1084 83
all 1085
imp 1086 83
imp 1087 363
all 1088
all 1089
* 425 5
s 1091
= 367 1092
imp 1093 83
all 1094
imp 1095 83
* 1 1092
+ 1097 106
= 17 1098
imp 1099 83
all 1100
imp 1101 83
imp 1102 83
imp 1096 1103
imp 1104 83
imp 1105 83
imp 1090 1106
imp 1107 83
imp 1108 83
imp 339 1109
imp 1110 83
imp 1111 83
all 1112
imp 1113 83
imp 1114 83
all 1115
imp 1116 83
= 5 233
imp 1118 83
imp 1117 1119
imp 1120 83
imp 1121 83
all 1122
imp 1123 83
imp 1082 1124
spec 505 5 603
spec 1125 1 1126
mp 460 1127 603
= 1 17
refl 5
law 1130
subst 1129 5 496 603 1131
= 395 228
imp 1133 83
all 1134
imp 1135 83
= 395 205
imp 1137 83
all 1138
imp 1139 83
= 395 213
imp 1141 83
all 1142
imp 1143 83
imp 514 1144
imp 1140 1145
spec 521 153 603
spec 1146 1 1147
spec 399 17 603
mp 1136 1148 1149
imp 1117 514
spec 1151 1 603
mp 495 1152 603
mp 514 1150 1153
subst 514 496 5 1132 1154
intro 1155
mp 497 603 603
intro 1157
intro 1158
mp 499 603 1159
intro 1160
dne 1161
mp 497 1156 1162
intro 1163
mp 495 603 603
intro 1165
intro 1166
mp 499 603 1167
intro 1168
dne 1169
mp 495 1164 1170
intro 1171
mp 500 1172 603
mp 510 603 1173
intro 1174
gen 1175
mp 502 1128 1176
intro 1177
dne 1178
intro 1179
gen 1180
intro 1181
gen 1182
mp 1032 1046 1183
mp 558 1028 1184
intro 1185
* 51 51
+ 1187 1
= 1188 69
imp 1189 83
all 1190
imp 1191 83
= 395 1187
imp 1193 83
all 1194
imp 1195 83
= 1188 5
imp 1197 83
all 1198
imp 1199 83
imp 1200 514
imp 1196 1201
imp 102 514
imp 510 1203
all 1204
spec 119 51 603
spec 1205 1187 1206
spec 1202 59 1207
= 51 1187
= 51 1
imp 1210 514
spec 104 51 603
spec 1211 1187 1212
= 1 1187
spec 56 51 603
refl 1187
law 1216
subst 1214 1187 51 1215 1217
mp 1209 1213 1218
mp 1196 1208 1219
= 395 106
imp 1221 83
all 1222
imp 1223 83
= 1188 142
imp 1225 83
all 1226
imp 1227 83
imp 514 1228
imp 1224 1229
= 395 121
imp 1231 83
all 1232
imp 1233 83
* 51 17
+ 1235 1
= 1236 905
imp 1237 83
all 1238
imp 1239 83
imp 102 1240
imp 1234 1241
all 1242
= 1236 142
imp 1244 83
all 1245
imp 1246 83
imp 102 1247
imp 1224 1248
all 1249
all 1250
spec 151 51 603
spec 1251 5 1252
spec 1243 51 1253
spec 1230 1 1254
mp 510 1255 603
mp 514 1256 603
mp 1192 1220 1257
intro 1258
intro 1259
gen 1260
gen 1261
mp 522 1186 1262
intro 1263
= 17 233
imp 1265 83
imp 1117 1266
imp 1267 83
imp 1268 83
all 1269
imp 1270 83
v n9
= 154 1272
imp 1273 83
all 1274
imp 1275 83
imp 1276 363
all 1277
all 1278
* 1047 5
s 1280
= 367 1281
imp 1282 83
all 1283
imp 1284 83
* 1 1281
+ 1286 106
= 17 1287
imp 1288 83
all 1289
imp 1290 83
imp 1291 83
imp 1285 1292
imp 1293 83
imp 1294 83
imp 1279 1295
imp 1296 83
imp 1297 83
imp 339 1298
imp 1299 83
imp 1300 83
all 1301
imp 1302 83
imp 1303 83
all 1304
imp 1305 83
= 106 216
imp 1307 83
imp 1306 1308
imp 1309 83
imp 1310 83
all 1311
imp 1312 83
* 208 17
s 1314
= 7 1315
imp 1316 83
all 1317
imp 1318 83
* 1 1315
+ 1320 5
= 106 1321
imp 1322 83
all 1323
imp 1324 83
imp 1325 83
imp 1319 1326
imp 1327 83
imp 1328 83
all 1329
= 207 267
imp 1331 83
all 1332
imp 1333 83
imp 1334 83
imp 265 1335
imp 1336 83
imp 1337 83
all 1338
imp 1339 83
all 1340
spec 422 5 603
spec 1341 1 1342
spec 420 106 1343
v n10
= 154 1345
imp 1346 83
all 1347
imp 1348 83
imp 1349 363
all 1350
all 1351
s 1083
* 1353 5
s 1354
= 367 1355
imp 1356 83
all 1357
imp 1358 83
* 1 1355
+ 1360 106
= 17 1361
imp 1362 83
all 1363
imp 1364 83
imp 1365 83
imp 1359 1366
imp 1367 83
imp 1368 83
imp 1352 1369
imp 1370 83
imp 1371 83
imp 339 1372
imp 1373 83
imp 1374 83
all 1375
imp 1376 83
imp 1377 83
all 1378
imp 1379 83
* 208 1
= 121 1381
imp 1382 83
imp 1380 1383
imp 1384 83
imp 1385 83
all 1386
imp 1387 83
spec 1386 1 603
= 121 332
imp 1390 83
all 1391
imp 1392 83
imp 1393 83
imp 330 1394
imp 1395 83
= 424 267
imp 1397 83
all 1398
imp 1399 83
imp 1400 83
imp 265 1401
imp 1402 83
= 424 355
imp 1404 83
all 1405
imp 1406 83
imp 1407 83
imp 353 1408
imp 1409 83
imp 1403 1410
imp 1087 1411
all 1412
all 1413
= 154 1092
imp 1415 83
all 1416
imp 1417 83
+ 1097 17
= 121 1419
imp 1420 83
all 1421
imp 1422 83
imp 1423 83
imp 1418 1424
imp 1425 83
imp 1426 83
imp 1414 1427
imp 1428 83
imp 1429 83
imp 1396 1430
imp 1431 83
imp 1432 83
all 1433
imp 1434 83
spec 1304 17 603
s 1235
= 324 1437
imp 1438 83
all 1439
imp 1440 83
* 1 1437
+ 1442 51
= 106 1443
imp 1444 83
all 1445
imp 1446 83
imp 1447 83
imp 1441 1448
imp 1449 83
* 153 121
s 1451
= 7 1452
imp 1453 83
all 1454
imp 1455 83
* 1 1452
+ 1457 5
= 207 1458
imp 1459 83
all 1460
imp 1461 83
imp 1462 83
imp 1456 1463
imp 1464 83
* 347 121
s 1466
= 346 1467
imp 1468 83
all 1469
imp 1470 83
* 1 1467
+ 1472 344
= 207 1473
imp 1474 83
all 1475
imp 1476 83
imp 1477 83
imp 1471 1478
imp 1479 83
imp 1465 1480
imp 465 1481
all 1482
all 1483
imp 1484 1329
imp 1485 83
imp 1486 83
imp 1450 1487
imp 1488 83
spec 1433 5 603
mp 1450 603 603
= 367 1353
imp 1492 83
all 1493
imp 1494 83
* 228 207
s 1496
= 7 1497
imp 1498 83
all 1499
imp 1500 83
* 1 1497
+ 1502 5
= 424 1503
imp 1504 83
all 1505
imp 1506 83
imp 1507 83
imp 1501 1508
imp 1509 83
* 228 5
s 1511
+ 1512 1
* 588 207
s 1514
= 1513 1515
imp 1516 83
all 1517
imp 1518 83
* 1 1515
+ 1520 1511
= 424 1521
imp 1522 83
all 1523
imp 1524 83
imp 1525 83
imp 1519 1526
imp 1527 83
imp 1510 1528
imp 1495 1529
s 1272
= 154 1531
imp 1532 83
all 1533
imp 1534 83
* 153 424
s 1536
= 7 1537
imp 1538 83
all 1539
imp 1540 83
* 1 1537
+ 1542 5
= 461 1543
imp 1544 83
all 1545
imp 1546 83
imp 1547 83
imp 1541 1548
imp 1549 83
* 347 424
s 1551
= 346 1552
imp 1553 83
all 1554
imp 1555 83
* 1 1552
+ 1557 344
= 461 1558
imp 1559 83
all 1560
imp 1561 83
imp 1562 83
imp 1556 1563
imp 1564 83
imp 1550 1565
imp 1535 1566
all 1567
spec 1568 5 603
spec 1530 1 1569
+ 461 1
= 1571 1047
imp 1572 83
all 1573
imp 1574 83
= 367 1083
imp 1576 83
all 1577
imp 1578 83
+ 1083 1
= 1580 5
imp 1581 83
all 1582
imp 1583 83
= 367 5
imp 1585 83
all 1586
imp 1587 83
imp 1584 1588
imp 1579 1589
= 206 17
imp 1591 83
all 1592
imp 1593 83
= 206 5
imp 1595 83
all 1596
imp 1597 83
imp 102 1598
imp 1594 1599
all 1600
spec 119 6 603
spec 1601 424 1602
spec 1590 425 1603
mp 465 1604 603
spec 96 424 603
mp 1575 1605 1606
mp 1051 1570 1607
mp 1465 1608 603
intro 1609
intro 1610
gen 1611
gen 1612
mp 1484 603 1613
mp 1328 1614 603
intro 1615
mp 1486 1491 1616
intro 1617
mp 1489 1490 1618
intro 1619
mp 1435 1436 1620
intro 1621
mp 1306 603 1622
+ 470 1
* 1055 17
s 1625
= 1624 1626
imp 1627 83
all 1628
imp 1629 83
* 1 1626
+ 1631 469
= 106 1632
imp 1633 83
all 1634
imp 1635 83
imp 1636 83
imp 1630 1637
imp 1638 83
= 206 1626
imp 1640 83
all 1641
imp 1642 83
+ 1631 121
= 106 1644
imp 1645 83
all 1646
imp 1647 83
imp 1648 83
imp 1643 1649
imp 1650 83
+ 208 1
s 425
* 1653 106
s 1654
= 1652 1655
imp 1656 83
all 1657
imp 1658 83
* 1 1655
+ 1660 207
= 121 1661
imp 1662 83
all 1663
imp 1664 83
imp 1665 83
imp 1659 1666
imp 1667 83
= 7 1655
imp 1669 83
all 1670
imp 1671 83
+ 1660 5
= 121 1673
imp 1674 83
all 1675
imp 1676 83
imp 1677 83
imp 1672 1678
imp 1679 83
= 121 1
imp 1680 1681
imp 1668 1682
s 1047
* 1684 121
s 1685
= 154 1686
imp 1687 83
all 1688
imp 1689 83
* 1 1686
+ 1691 17
= 207 1692
imp 1693 83
all 1694
imp 1695 83
imp 1696 83
imp 1690 1697
imp 1698 83
= 7 1686
imp 1700 83
all 1701
imp 1702 83
+ 1691 5
= 207 1704
imp 1705 83
all 1706
imp 1707 83
imp 1708 83
imp 1703 1709
imp 1710 83
imp 1711 98
imp 1699 1712
all 1713
= 154 1497
imp 1715 83
all 1716
imp 1717 83
+ 1502 17
= 424 1719
imp 1720 83
all 1721
imp 1722 83
imp 1723 83
imp 1718 1724
imp 1725 83
imp 1510 98
imp 1726 1727
all 1728
all 1729
= 461 296
imp 1731 83
all 1732
imp 1733 83
imp 1734 83
imp 294 1735
imp 1736 83
= 461 308
imp 1738 83
all 1739
imp 1740 83
imp 1741 83
imp 307 1742
imp 1743 83
imp 1744 98
imp 1737 1745
all 1746
all 1747
all 1748
spec 321 17 603
spec 1749 5 1750
spec 1730 205 1751
spec 1714 106 1752
spec 1683 216 1753
mp 1651 1754 603
= 1652 208
imp 1756 83
all 1757
imp 1758 83
+ 425 1
= 1760 425
imp 1761 83
all 1762
imp 1763 83
* 425 106
s 1765
= 7 1766
imp 1767 83
all 1768
imp 1769 83
* 1 1766
+ 1771 5
= 121 1772
imp 1773 83
all 1774
imp 1775 83
imp 1776 83
imp 1770 1777
imp 1778 83
+ 1092 1
= 1780 1655
imp 1781 83
all 1782
imp 1783 83
+ 1660 1091
= 121 1785
imp 1786 83
all 1787
imp 1788 83
imp 1789 83
imp 1784 1790
imp 1791 83
imp 1779 1792
imp 1764 1793
imp 1051 1481
all 1795
spec 1796 121 603
spec 1794 1 1797
spec 86 205 603
mp 1759 1798 1799
mp 1328 1800 603
mp 1639 1755 1801
mp 1307 1623 1802
intro 1803
mp 1310 1389 1804
intro 1805
mp 1388 603 1806
intro 1807
gen 1808
mp 1330 1344 1809
intro 1810
dne 1811
intro 1812
mp 448 603 603
intro 1814
intro 1815
mp 450 603 1816
intro 1817
dne 1818
mp 448 1813 1819
intro 1820
mp 432 603 603
intro 1822
intro 1823
mp 450 603 1824
intro 1825
dne 1826
mp 432 1821 1827
intro 1828
mp 451 603 603
intro 1830
intro 1831
mp 453 603 1832
intro 1833
dne 1834
mp 451 1829 1835
intro 1836
mp 339 603 603
intro 1838
intro 1839
mp 453 603 1840
intro 1841
dne 1842
mp 339 1837 1843
intro 1844
mp 454 1845 603
mp 1313 603 1846
intro 1847
gen 1848
mp 456 603 1849
intro 1850
dne 1851
mp 1271 603 1852
intro 1853
gen 1854
mp 459 603 1855
intro 1856
dne 1857
intro 1858
gen 1859
gen 1860
mp 506 1264 1861
intro 1862
imp 283 83
all 1864
* 290 1
+ 1866 5
= 1867 17
imp 1868 83
all 1869
imp 1870 83
imp 1871 83
imp 307 1872
imp 1873 83
imp 1874 83
all 1875
imp 1876 83
* 170 5
spec 411 1878 603
spec 1877 17 1879
imp 315 83
all 1881
imp 1882 83
spec 1881 1 603
= 1867 207
imp 1885 83
all 1886
imp 1887 83
imp 1888 83
imp 307 1889
imp 1890 83
imp 1891 315
* 153 207
s 1893
= 7 1894
imp 1895 83
all 1896
imp 1897 83
* 1894 1
+ 1899 5
= 1900 424
imp 1901 83
all 1902
imp 1903 83
imp 1904 83
imp 1898 1905
imp 1906 83
* 1 1894
+ 1908 5
= 424 1909
imp 1910 83
all 1911
imp 1912 83
imp 1913 83
imp 1898 1914
imp 1915 83
imp 1907 1916
all 1917
= 276 461
imp 1919 83
all 1920
imp 1921 83
imp 1922 83
imp 265 1923
imp 1924 83
= 461 267
imp 1926 83
all 1927
imp 1928 83
imp 1929 83
imp 265 1930
imp 1931 83
imp 1925 1932
all 1933
all 1934
spec 416 106 603
spec 1935 17 1936
spec 1918 5 1937
spec 1892 1 1938
mp 283 1939 603
mp 274 1884 1940
intro 1941
mp 1883 603 1942
intro 1943
gen 1944
mp 1865 1880 1945
intro 1946
dne 1947
gen 1948
gen 1949
gen 1950
mp 423 1863 1951
intro 1952
mp 265 603 603
intro 1954
intro 1955
mp 282 603 1956
intro 1957
dne 1958
mp 265 603 1959
mp 280 603 603
intro 1961
intro 1962
mp 282 603 1963
intro 1964
dne 1965
spec 298 1 603
= 207 1
* 290 5
+ 1969 17
= 1970 42
= 1866 295
spec 66 261 603
spec 1972 1 1973
refl 276
law 1975
subst 1971 275 266 1974 1976
= 1 1970
subst 1978 276 121 603 1976
subst 1968 276 267 1977 1979
mp 268 1967 1980
intro 1981
mp 300 603 1982
intro 1983
gen 1984
mp 279 1966 1985
intro 1986
dne 1987
mp 271 1960 1988
intro 1989
intro 1990
gen 1991
gen 1992
gen 1993
gen 1994
mp 417 1953 1995
intro 1996
= 246 153
imp 1998 83
all 1999
imp 2000 83
imp 2001 83
imp 245 2002
imp 2003 83
imp 2004 83
all 2005
imp 2006 83
imp 410 2007
all 2008
= 7 153
imp 2010 83
all 2011
imp 2012 83
+ 496 5
= 2014 0
imp 2015 83
all 2016
imp 2017 83
imp 2018 83
imp 2013 2019
imp 2020 83
imp 2021 83
all 2022
imp 2023 83
ind 410
+ 58 0
= 2026 0
imp 2027 83
all 2028
imp 2029 83
imp 2030 83
imp 399 2031
imp 2032 83
spec 2022 0 603
spec 399 1 603
mp 399 603 2035
* 170 0
+ 2037 0
= 2038 0
spec 2028 0 603
* 6 0
+ 2041 0
= 2042 1
mul0 170
law 2044
add0 2037
law 2046
subst 2043 2037 0 2045 2047
mp 2039 2040 2048
intro 2049
mp 2030 2036 2050
intro 2051
mp 2033 2034 2052
intro 2053
mp 2024 2025 2054
= 7 205
imp 2056 83
all 2057
imp 2058 83
+ 216 5
= 2060 228
imp 2061 83
all 2062
imp 2063 83
imp 2064 83
imp 2059 2065
imp 2066 83
imp 2067 83
all 2068
imp 2069 83
mp 404 603 603
intro 2071
intro 2072
mp 406 603 2073
intro 2074
dne 2075
= 7 208
imp 2077 83
all 2078
imp 2079 83
+ 1381 5
= 2081 205
imp 2082 83
all 2083
imp 2084 83
imp 2085 83
imp 2080 2086
imp 2087 83
imp 2088 83
all 2089
imp 2090 83
= 6 228
imp 2092 83
= 571 205
imp 2094 83
all 2095
imp 2096 83
+ 216 153
= 2098 228
imp 2099 83
all 2100
imp 2101 83
imp 2102 83
imp 2097 2103
imp 2104 83
spec 2089 6 603
= 154 205
imp 2107 83
all 2108
imp 2109 83
imp 993 83
imp 2111 597
imp 1588 2112
spec 192 6 603
spec 2113 228 2114
mp 2110 2115 603
mp 2093 2116 603
mp 2097 603 2117
+ 233 6
= 2119 153
spec 2100 1 603
+ 213 153
= 2122 1
s 246
+ 213 17
s 2125
= 2126 170
refl 2124
law 2128
subst 2127 246 17 603 2129
addS 233 5
law 2131
subst 2123 2124 153 2130 2132
mp 2120 2121 2133
intro 2134
mp 2102 2118 2135
intro 2136
mp 2105 2106 2137
intro 2138
mp 2091 603 2139
intro 2140
+ 216 0
= 2142 228
imp 2143 83
all 2144
imp 2145 83
imp 2146 83
imp 1140 2147
imp 2148 83
spec 2089 0 603
spec 399 106 603
mp 1140 603 2151
* 228 170
+ 2153 0
= 2154 153
spec 2144 170 603
* 205 6
+ 2157 0
= 2158 1
+ 233 228
+ 213 205
= 2161 1
+ 64 1
+ 64 153
= 2163 2164
= 1 205
= 1 153
refl 6
law 2168
subst 2167 6 228 603 2169
refl 228
law 2171
subst 2166 228 6 2170 2172
+ 58 6
refl 2174
law 2175
subst 2165 6 228 2173 2176
subst 2162 2119 153 2133 2177
mulS 228 1
law 2179
add0 2153
law 2181
subst 2159 2153 2160 2180 2182
subst 2159 2160 153 2178 2183
mp 2155 2156 2184
intro 2185
mp 2146 2152 2186
intro 2187
mp 2149 2150 2188
intro 2189
mp 2091 603 2190
intro 2191
mp 2093 2141 2192
intro 2193
dne 2194
mp 2091 603 2195
intro 2196
gen 2197
mp 403 2076 2198
intro 2199
dne 2200
intro 2201
mp 245 603 603
intro 2203
intro 2204
mp 406 603 2205
intro 2206
dne 2207
mp 245 2202 2208
mp 2070 603 2209
intro 2210
gen 2211
mp 409 603 2212
intro 2213
dne 2214
intro 2215
gen 2216
mp 2009 2055 2217
gen 2218
mp 412 1997 2219
intro 2220
imp 91 399
spec 160 0 603
spec 2222 1 2223
spec 91 1 603
mp 91 2224 2225
gen 2226
mp 400 2221 2227
intro 2228
= 5 51
= 17 51
= 206 1437
imp 2232 83
all 2233
imp 2234 83
+ 1442 121
= 106 2236
imp 2237 83
all 2238
imp 2239 83
imp 2240 83
imp 2235 2241
imp 2242 83
= 7 1437
imp 2244 83
all 2245
imp 2246 83
+ 1442 5
= 106 2248
imp 2249 83
all 2250
imp 2251 83
imp 2252 83
imp 2247 2253
imp 2254 83
= 106 1
imp 2255 2256
imp 2243 2257
* 51 106
s 2259
= 154 2260
imp 2261 83
all 2262
imp 2263 83
* 1 2260
+ 2265 17
= 121 2266
imp 2267 83
all 2268
imp 2269 83
imp 2270 83
imp 2264 2271
imp 2272 83
= 7 2260
imp 2274 83
all 2275
imp 2276 83
+ 2265 5
= 121 2278
imp 2279 83
all 2280
imp 2281 83
imp 2282 83
imp 2277 2283
imp 2284 83
imp 2285 98
imp 2273 2286
all 2287
= 424 296
imp 2289 83
all 2290
imp 2291 83
imp 2292 83
imp 294 2293
imp 2294 83
= 424 308
imp 2296 83
all 2297
imp 2298 83
imp 2299 83
imp 307 2300
imp 2301 83
imp 2302 98
imp 2295 2303
all 2304
all 2305
all 2306
spec 321 5 603
spec 2307 1 2308
spec 319 0 2309
spec 2288 17 2310
spec 2258 51 2311
mp 379 2312 603
mp 339 2313 603
intro 2314
mp 379 603 603
intro 2316
intro 2317
mp 381 603 2318
intro 2319
dne 2320
mp 379 2315 2321
intro 2322
mp 366 603 603
intro 2324
intro 2325
mp 381 603 2326
intro 2327
dne 2328
mp 366 2323 2329
intro 2330
mp 382 603 603
intro 2332
intro 2333
mp 384 603 2334
intro 2335
dne 2336
mp 382 2331 2337
intro 2338
mp 384 603 1840
intro 2340
dne 2341
mp 339 2339 2342
intro 2343
mp 385 2344 603
mp 2231 603 2345
intro 2346
gen 2347
mp 387 603 2348
intro 2349
dne 2350
mp 2230 603 2351
intro 2352
gen 2353
mp 390 603 2354
intro 2355
dne 2356
intro 2357
gen 2358
mp 394 2229 2359
intro 2360
+ 1866 17
= 2362 207
imp 2363 83
all 2364
imp 2365 83
imp 2366 83
imp 294 2367
imp 2368 83
* 205 207
s 2370
= 367 2371
imp 2372 83
all 2373
imp 2374 83
* 2371 1
+ 2376 106
= 2377 424
imp 2378 83
all 2379
imp 2380 83
imp 2381 83
imp 2375 2382
imp 2383 83
= 7 2371
imp 2385 83
all 2386
imp 2387 83
+ 2376 5
= 2389 424
imp 2390 83
all 2391
imp 2392 83
imp 2393 83
imp 2388 2394
imp 2395 83
imp 2396 852
imp 2384 2397
* 208 424
s 2399
= 154 2400
imp 2401 83
all 2402
imp 2403 83
* 2400 1
+ 2405 17
= 2406 461
imp 2407 83
all 2408
imp 2409 83
imp 2410 83
imp 2404 2411
imp 2412 83
= 7 2400
imp 2414 83
all 2415
imp 2416 83
+ 2405 5
= 2418 461
imp 2419 83
all 2420
imp 2421 83
imp 2422 83
imp 2417 2423
imp 2424 83
imp 2425 98
imp 2413 2426
all 2427
= 234 1083
imp 2429 83
all 2430
imp 2431 83
imp 2432 83
imp 232 2433
imp 2434 83
= 246 1083
imp 2436 83
all 2437
imp 2438 83
imp 2439 83
imp 245 2440
imp 2441 83
imp 2442 98
imp 2435 2443
all 2444
all 2445
spec 258 121 603
spec 2446 260 2447
spec 2428 5 2448
spec 2398 1 2449
* 1 2371
+ 2451 5
= 424 2452
imp 2453 83
all 2454
imp 2455 83
imp 2456 83
imp 2388 2457
imp 2458 83
imp 2459 2396
* 1537 1
+ 2461 5
= 2462 461
imp 2463 83
all 2464
imp 2465 83
imp 2466 83
imp 1541 2467
imp 2468 83
imp 1550 2469
all 2470
= 1083 267
imp 2472 83
all 2473
imp 2474 83
imp 2475 83
imp 265 2476
imp 2477 83
= 276 1083
imp 2479 83
all 2480
imp 2481 83
imp 2482 83
imp 265 2483
imp 2484 83
imp 2478 2485
all 2486
all 2487
spec 287 121 603
spec 2488 106 2489
spec 2471 17 2490
spec 2460 5 2491
mp 303 2492 603
mp 2369 2450 2493
spec 2460 1 2491
mp 315 2495 603
mp 1891 2494 2496
intro 2497
intro 2498
gen 2499
gen 2500
gen 2501
gen 2502
gen 2503
mp 322 2361 2504
intro 2505
mp 273 603 1956
intro 2507
dne 2508
mp 265 603 2509
mp 271 603 603
intro 2511
intro 2512
mp 273 603 2513
intro 2514
dne 2515
spec 2364 1 603
= 1970 1
= 1 207
refl 121
law 2520
subst 2519 121 267 603 2521
subst 2518 267 121 2522 1977
mp 277 2517 2523
intro 2524
mp 2366 603 2525
intro 2526
gen 2527
mp 270 2516 2528
intro 2529
dne 2530
mp 280 2510 2531
intro 2532
intro 2533
gen 2534
gen 2535
gen 2536
gen 2537
mp 288 2506 2538
intro 2539
imp 218 83
all 2541
= 106 17
= 214 2125
+ 1 121
+ 1 106
= 2545 2546
= 121 106
imp 2547 2548
+ 1 207
= 2550 13
= 207 5
imp 2551 2552
all 2553
spec 46 106 603
spec 2554 17 2555
spec 2549 213 2556
+ 1314 121
= 2558 1
= 424 1
+ 1381 106
+ 1314 106
= 2561 2562
= 8 106
imp 2564 83
all 2565
imp 2566 83
imp 2567 852
imp 115 2568
spec 196 5 603
spec 2569 1 2570
= 367 208
imp 2572 83
all 2573
imp 2574 83
= 206 425
imp 2576 83
all 2577
imp 2578 83
+ 469 106
= 2580 424
+ 1381 121
= 2582 424
imp 2583 181
imp 2581 2584
imp 2579 2585
= 1652 1047
imp 2587 83
all 2588
imp 2589 83
+ 1091 121
= 2591 461
* 425 1
+ 2593 207
= 2594 461
imp 2595 181
imp 2592 2596
imp 2590 2597
all 2598
= 1760 1353
imp 2600 83
all 2601
imp 2602 83
+ 1280 207
= 2604 1083
* 1047 1
+ 2606 17
= 2607 1083
imp 2608 181
imp 2605 2609
imp 2603 2610
all 2611
all 2612
= 206 1531
imp 2614 83
all 2615
imp 2616 83
+ 1354 106
= 2618 1272
* 1353 1
+ 2620 17
= 2621 1272
imp 2622 181
imp 2619 2623
imp 2617 2624
all 2625
all 2626
all 2627
= 214 1345
= 217 1345
imp 2630 181
imp 2629 2631
imp 212 2632
all 2633
all 2634
all 2635
all 2636
spec 226 207 603
spec 2637 121 2638
spec 2628 17 2639
spec 2613 106 2640
spec 2599 1 2641
spec 2586 5 2642
mp 2575 2643 603
mp 218 2644 603
mp 215 2645 603
mp 102 2571 2646
= 1652 425
imp 2648 83
all 2649
imp 2650 83
= 2558 424
= 2561 424
imp 2653 2567
imp 2652 2654
imp 2651 2655
= 1760 1047
imp 2657 83
all 2658
imp 2659 83
+ 1091 207
= 2661 461
+ 2593 121
= 2663 461
imp 2664 181
imp 2662 2665
imp 2660 2666
all 2667
+ 1047 1
= 2669 1353
imp 2670 83
all 2671
imp 2672 83
+ 1280 424
= 2674 1083
imp 2675 2609
imp 2673 2676
all 2677
all 2678
spec 2628 106 2639
spec 2679 17 2680
spec 2668 5 2681
spec 2656 1 2682
mp 212 2683 603
mp 215 2684 603
mp 218 2685 603
mp 181 2647 2686
subst 1129 5 1 2687 1131
subst 1036 1 5 2688 1040
refl 2125
law 2690
subst 2563 5 1 2689 2691
= 1 2580
refl 217
law 2694
subst 2693 217 207 603 2695
subst 2560 217 2125 2692 2696
subst 2559 207 2125 2697 603
mp 2544 2557 2698
mp 2543 603 2699
intro 2700
gen 2701
mp 2542 603 2702
intro 2703
dne 2704
mp 37 603 2705
intro 2706
gen 2707
mp 237 603 2708
intro 2709
dne 2710
intro 2711
mp 250 603 603
intro 2713
intro 2714
mp 252 603 2715
intro 2716
dne 2717
mp 250 2712 2718
intro 2719
mp 252 603 2205
intro 2721
dne 2722
mp 245 2720 2723
intro 2724
mp 253 2725 603
intro 2726
mp 238 603 603
intro 2728
intro 2729
mp 240 603 2730
intro 2731
dne 2732
mp 238 2727 2733
intro 2734
mp 232 603 603
intro 2736
intro 2737
mp 240 603 2738
intro 2739
dne 2740
mp 232 2735 2741
intro 2742
mp 241 2743 603
intro 2744
intro 2745
gen 2746
gen 2747
gen 2748
gen 2749
mp 259 2540 2750
intro 2751
s 2558
+ 2753 1
= 2754 2558
imp 2755 83
all 2756
imp 2757 83
spec 166 214 603
+ 2580 1
= 2760 2558
imp 2761 83
all 2762
imp 2763 83
= 2754 2580
imp 2765 83
all 2766
imp 2767 83
+ 1765 207
s 2769
+ 2770 1
* 425 17
+ 2772 121
= 2771 2773
imp 2774 83
all 2775
imp 2776 83
+ 2773 1
= 2778 5
imp 2779 83
all 2780
imp 2781 83
= 2771 5
imp 2783 83
all 2784
imp 2785 83
imp 2782 2786
imp 2777 2787
* 1047 121
+ 2789 424
s 2790
+ 2791 1
= 2792 17
imp 2793 83
all 2794
imp 2795 83
= 2792 5
imp 2797 83
all 2798
imp 2799 83
imp 102 2800
imp 2796 2801
all 2802
s 214
spec 119 2804 603
spec 2803 217 2805
spec 2788 214 2806
+ 1314 208
+ 2808 1
= 2809 2580
imp 2810 83
all 2811
imp 2812 83
= 2754 2808
imp 2814 83
all 2815
imp 2816 83
+ 1765 425
= 2771 2818
imp 2819 83
all 2820
imp 2821 83
+ 2818 1
= 2823 5
imp 2824 83
all 2825
imp 2826 83
imp 2827 2786
imp 2822 2828
spec 2803 2161 2805
spec 2829 217 2830
+ 1314 205
+ 2832 1
= 2833 2808
imp 2834 83
all 2835
imp 2836 83
= 2754 2832
imp 2838 83
all 2839
imp 2840 83
+ 1765 208
= 2771 2842
imp 2843 83
all 2844
imp 2845 83
+ 2842 1
= 2847 5
imp 2848 83
all 2849
imp 2850 83
imp 2851 2786
imp 2846 2852
+ 213 228
spec 2803 2854 2805
spec 2853 2161 2855
= 2804 2854
= 2753 1
imp 2858 2786
spec 104 2804 603
spec 2859 2854 2860
= 1 2832
addS 213 106
law 2863
refl 2854
law 2865
subst 2862 2854 2804 2864 2866
mp 2857 2861 2867
mp 2841 2856 2868
+ 1314 1
= 2870 1314
imp 2871 83
all 2872
imp 2873 83
+ 1765 1
= 2875 1765
imp 2876 83
all 2877
imp 2878 83
= 1652 5
imp 2880 83
all 2881
imp 2882 83
+ 1765 5
= 2847 2884
imp 2885 83
all 2886
imp 2887 83
imp 2883 2888
imp 2879 2889
+ 2789 1
= 2891 2789
imp 2892 83
all 2893
imp 2894 83
+ 2789 17
+ 2896 1
+ 2789 5
= 2897 2898
imp 2899 83
all 2900
imp 2901 83
imp 102 2902
imp 2895 2903
all 2904
* 1353 207
+ 2906 1
= 2907 106
imp 2908 83
all 2909
imp 2910 83
+ 2906 17
+ 2912 1
= 2913 129
imp 2914 83
all 2915
imp 2916 83
imp 102 2917
imp 2911 2918
all 2919
all 2920
spec 138 213 603
spec 2921 213 2922
spec 2905 228 2923
spec 2890 205 2924
spec 86 213 603
mp 2874 2925 2926
mp 212 2927 603
mp 2837 2869 2928
mp 2817 2831 2929
+ 469 1
= 2931 2580
imp 2932 83
all 2933
imp 2934 83
= 2809 469
imp 2936 83
all 2937
imp 2938 83
= 2823 2772
imp 2940 83
all 2941
imp 2942 83
+ 2772 1
= 2944 5
imp 2945 83
all 2946
imp 2947 83
imp 2948 2827
imp 2943 2949
+ 2789 1047
+ 2951 1
= 2952 17
imp 2953 83
all 2954
imp 2955 83
= 2952 5
imp 2957 83
all 2958
imp 2959 83
imp 102 2960
imp 2956 2961
all 2962
spec 119 2161 603
spec 2963 216 2964
spec 2950 217 2965
* 208 153
+ 2967 1
= 2968 469
imp 2969 83
all 2970
imp 2971 83
= 2809 2967
imp 2973 83
all 2974
imp 2975 83
* 425 228
= 2823 2977
imp 2978 83
all 2979
imp 2980 83
+ 2977 1
= 2982 5
imp 2983 83
all 2984
imp 2985 83
imp 2986 2827
imp 2981 2987
spec 2963 2157 2964
spec 2988 216 2989
= 2161 2157
= 2808 1
imp 2992 2827
spec 104 2161 603
spec 2993 2157 2994
= 1 2967
mulS 205 5
law 2997
refl 2157
law 2999
subst 2996 2157 2161 2998 3000
mp 2991 2995 3001
mp 2976 2990 3002
= 2982 1091
imp 3004 83
all 3005
imp 3006 83
imp 1588 3007
imp 1764 3008
= 2669 1047
imp 3010 83
all 3011
imp 3012 83
* 1047 17
+ 3014 1
= 3015 1280
imp 3016 83
all 3017
imp 3018 83
imp 102 3019
imp 3013 3020
all 3021
+ 1353 1
= 3023 106
imp 3024 83
all 3025
imp 3026 83
* 1353 17
+ 3028 1
= 3029 142
imp 3030 83
all 3031
imp 3032 83
imp 102 3033
imp 3027 3034
all 3035
all 3036
spec 151 205 603
spec 3037 205 3038
spec 3022 6 3039
spec 3009 1 3040
mp 1759 3041 1799
mp 189 3042 603
mp 2972 3003 3043
mp 2939 2966 3044
= 217 217
spec 2933 17 603
mp 3046 3047 2695
intro 3048
mp 2935 3045 3049
mp 2813 2930 3050
mp 2768 2807 3051
= 217 214
= 2580 1
imp 3054 2782
spec 104 217 603
spec 3055 214 3056
= 1 2558
refl 214
law 3059
subst 3058 214 207 603 3060
subst 3054 207 214 3061 603
mp 3053 3057 3062
mp 2764 3052 3063
mp 2758 2759 3064
intro 3065
imp 181 83
spec 203 1 603
spec 202 5 3068
mp 3067 3069 603
mp 189 3066 3070
intro 3071
dne 3072
intro 3073
intro 3074
intro 3075
gen 3076
gen 3077
gen 3078
gen 3079
gen 3080
gen 3081
mp 227 2752 3082
intro 3083
imp 1036 83
spec 192 1 603
spec 191 5 3086
imp 115 83
imp 3088 2567
spec 183 5 603
spec 3089 1 3090
mp 177 3091 603
mp 181 3087 3092
spec 853 1 854
subst 1036 1 5 603 1040
mp 98 3094 3095
mp 102 603 3096
intro 3097
mp 3085 3093 3098
intro 3099
gen 3100
gen 3101
mp 204 3084 3102
intro 3103
= 154 17
imp 3105 83
all 3106
imp 3107 83
spec 166 5 603
= 367 17
imp 3110 83
all 3111
imp 3112 83
imp 102 1588
imp 3113 3114
spec 1601 1 1602
spec 3115 5 3116
imp 852 83
imp 3118 1588
imp 115 3119
spec 192 5 603
spec 3120 1 3121
mp 102 3122 603
mp 185 3123 603
mp 189 3117 3124
mp 181 3125 603
mp 3108 3109 3126
intro 3127
dne 3128
intro 3129
intro 3130
gen 3131
gen 3132
mp 197 3104 3133
intro 3134
spec 175 1 603
mp 169 3136 603
= 206 106
imp 3138 83
all 3139
imp 3140 83
spec 3139 1 603
+ 205 5
= 3143 1
= 1 106
= 1 127
refl 129
law 3147
subst 3146 129 17 603 3148
refl 17
law 3150
subst 3145 17 129 3149 3151
= 3143 122
subst 1129 5 170 603 1131
+ 51 2546
+ 106 170
+ 121 6
= 1 3157
= 3157 1
+ 106 395
+ 121 659
= 3161 1
+ 51 107
+ 121 5
+ 51 3164
= 3165 395
= 122 2545
spec 15 106 603
spec 3167 1 3168
refl 3163
law 3170
subst 3166 107 2546 3169 3171
+ 121 395
+ 51 122
= 3173 3174
+ 207 8
+ 5 913
= 3176 3177
all 3178
spec 34 106 603
spec 3179 51 3180
spec 3175 1 3181
subst 3162 3163 3155 3172 3182
= 3157 122
refl 3156
law 3185
subst 3184 170 395 707 3186
subst 3159 3160 3155 3183 3187
subst 3158 3156 3155 3188 3186
+ 51 106
+ 3190 1
+ 51 121
+ 3192 5
= 3193 1
+ 3192 1
= 3195 3174
spec 664 106 665
spec 3196 1 3197
subst 3194 3163 3155 3172 3198
= 3143 13
= 205 1
+ 106 51
spec 3167 51 3168
+ 121 51
= 1 3204
= 3204 1
+ 106 0
s 3207
+ 121 0
s 3209
= 3210 170
add0 106
law 3212
refl 3208
law 3214
subst 3211 3207 106 3213 3215
addS 106 0
law 3217
subst 3206 3208 228 3216 3218
refl 3202
law 3220
subst 3205 3202 228 3219 3221
subst 3201 3202 3190 3203 3222
refl 367
law 3224
subst 3200 228 3190 3223 3225
subst 3144 3191 3155 3199 3226
subst 3144 3155 3156 3189 3227
subst 3153 170 5 3154 3228
subst 3144 129 17 3152 3229
mp 3110 3142 3230
intro 3231
mp 3141 603 3232
intro 3233
gen 3234
mp 173 3137 3235
intro 3236
dne 3237
mp 3113 603 3238
intro 3239
= 106 107
subst 1036 1 0 603 1040
= 1 3207
add0 17
law 3244
refl 1000
law 3246
subst 3243 1000 17 3245 3247
subst 3241 0 1 3242 3248
subst 2256 25 5 603 3249
mp 37 603 3250
intro 3251
dne 3252
mp 3113 603 3253
intro 3254
mp 169 3240 3255
intro 3256
dne 3257
mp 3113 603 3258
intro 3259
gen 3260
mp 101 603 3261
intro 3262
dne 3263
intro 3264
intro 3265
gen 3266
gen 3267
mp 193 3135 3268
intro 3269
imp 189 83
= 8 153
imp 3272 83
all 3273
imp 3274 83
imp 3271 3275
all 3276
imp 183 3277
all 3278
imp 91 83
= 8 0
imp 3281 83
all 3282
imp 3283 83
imp 3280 3284
all 3285
ind 183
mp 91 603 2225
intro 3288
dne 3289
intro 3290
gen 3291
mp 3286 3287 3292
= 25 228
imp 3294 83
all 3295
imp 3296 83
= 8 205
imp 3298 83
all 3299
imp 3300 83
spec 160 1 603
spec 159 17 3302
imp 843 83
= 8 121
imp 3305 83
all 3306
imp 3307 83
imp 3304 3308
spec 3309 1 603
= 206 6
imp 3311 83
all 3312
imp 3313 83
imp 843 3314
spec 160 17 603
spec 3315 1 3316
mp 115 3317 603
subst 1598 170 5 3154 3318
mp 3113 603 3319
intro 3320
mp 3088 3310 3321
mp 2567 3303 3322
subst 3301 170 5 3154 3323
mp 3297 603 3324
intro 3325
gen 3326
mp 173 3137 3327
intro 3328
dne 3329
mp 3275 603 3330
intro 3331
= 8 228
imp 3333 83
all 3334
imp 3335 83
spec 91 6 603
subst 3336 0 1 3242 3337
mp 3275 603 3338
intro 3339
mp 169 3332 3340
intro 3341
dne 3342
intro 3343
gen 3344
intro 3345
gen 3346
mp 3279 3293 3347
mp 184 3270 3348
intro 3349
= 170 0
imp 3351 83
= 6 170
imp 3353 83
all 3354
imp 3355 83
imp 3352 3356
imp 175 3357
all 3358
= 0 0
imp 3360 83
= 0 170
imp 3362 83
all 3363
imp 3364 83
imp 3361 3365
ind 175
refl 0
law 3368
mp 3360 603 3369
intro 3370
dne 3371
intro 3372
mp 3366 3367 3373
= 170 170
spec 3354 1 603
refl 170
law 3377
mp 3375 3376 3378
intro 3379
intro 3380
intro 3381
gen 3382
mp 3359 3374 3383
mp 176 3350 3384
intro 3385
nz 1
law 3387
+ 5 170
= 3389 693
+ 1 6
= 3391 691
= 6 0
imp 3392 3393
+ 1 153
= 3395 13
= 153 5
imp 3396 3397
all 3398
spec 46 170 603
spec 3399 0 3400
spec 3394 5 3401
+ 17 6
= 3403 1
+ 153 5
= 3405 1
= 1 1000
refl 693
law 3408
subst 3407 693 5 1004 3409
subst 3406 5 693 3410 603
+ 51 13
= 1 3405
+ 962 5
= 3414 1
+ 51 18
= 3416 395
spec 994 1 995
refl 630
law 3419
subst 3417 8 13 3418 3420
+ 962 1
+ 51 25
= 3422 3423
spec 664 5 665
spec 3424 1 3425
subst 3415 630 3412 3421 3426
= 3405 13
refl 7
law 3429
subst 3428 6 659 1014 3430
subst 3406 662 3412 3427 3431
subst 3413 7 3412 3432 3430
+ 17 659
= 3434 1
+ 17 395
= 3436 3423
+ 106 8
+ 5 107
= 3438 3439
all 3440
spec 34 5 603
spec 3441 51 3442
spec 3437 1 3443
subst 3435 630 3412 3421 3444
= 3403 25
refl 3389
law 3447
subst 3446 170 395 707 3448
subst 3404 629 3412 3445 3449
subst 3404 3412 7 3433 3450
subst 3404 7 693 3411 3451
mp 3390 3402 3452
mp 3351 3388 3453
mp 83 603 3454
intro 3455
gen 3456
mp 164 603 3457
intro 3458
dne 3459
intro 3460
gen 3461
mp 167 3386 3462
intro 3463
= 367 153
imp 3465 83
all 3466
imp 3467 83
spec 3466 1 603
+ 228 5
= 3470 170
= 1 129
refl 25
law 3473
subst 3472 25 5 603 3474
subst 1129 5 25 3475 1131
= 3470 1
+ 51 42
s 25
s 129
= 1 3480
= 3480 1
+ 42 51
+ 5 106
+ 3484 51
= 3485 1
+ 1 962
spec 631 17 633
+ 1 997
+ 5 3202
= 3490 8
= 107 2546
spec 15 17 603
spec 3492 51 3493
refl 3489
law 3495
subst 3491 997 962 3494 3496
+ 3484 1
= 3498 3439
spec 23 1 603
spec 22 17 3500
spec 3499 51 3501
subst 3486 3489 3487 3497 3502
subst 3486 3487 3478 3488 3503
s 42
= 1 3485
+ 42 0
s 3507
+ 3484 0
s 3509
= 3510 170
add0 42
law 3512
refl 3508
law 3514
subst 3511 3507 42 3513 3515
addS 42 0
law 3517
subst 3486 3508 3505 3516 3518
refl 3483
law 3520
subst 3506 3483 3505 3519 3521
= 3480 170
spec 3492 1 3493
refl 3479
law 3525
subst 3523 25 42 3524 3526
subst 3482 3505 3483 3522 3527
subst 3482 3483 3478 3504 3528
subst 3481 3479 3478 3529 3526
+ 3190 5
= 3531 1
+ 51 129
= 3533 395
refl 3423
law 3535
subst 3534 25 42 3524 3536
= 3191 3163
spec 664 17 665
spec 3538 1 3539
subst 3532 3423 3478 3537 3540
= 3470 13
= 228 1
= 1 3202
= 3202 1
= 3208 170
refl 1001
law 3547
subst 3546 1000 17 3245 3548
addS 17 0
law 3550
subst 3545 1001 153 3549 3551
refl 997
law 3553
subst 3544 997 153 3552 3554
subst 3543 997 962 3494 3555
refl 154
law 3557
subst 3542 153 962 3556 3558
subst 3477 3422 3478 3541 3559
subst 3477 3478 3479 3530 3560
subst 3471 25 5 3476 3561
mp 155 3469 3562
intro 3563
mp 3468 603 3564
intro 3565
gen 3566
mp 101 603 3567
intro 3568
dne 3569
intro 3570
gen 3571
gen 3572
mp 161 3464 3573
intro 3574
* 207 106
+ 3576 1
= 3577 140
imp 3578 83
all 3579
imp 3580 83
* 424 121
+ 3582 1
= 3583 3576
imp 3584 83
all 3585
imp 3586 83
* 5 106
* 121 1
+ 3588 3589
+ 3576 3590
= 3591 140
spec 3585 3590 603
* 17 121
+ 3594 64
+ 3582 3595
* 1 106
= 3596 3597
+ 207 5
+ 424 17
= 1 3600
refl 3599
law 3602
subst 3601 3599 121 603 3603
subst 2519 121 3599 3604 2521
* 3600 5
+ 3594 3606
+ 3582 3607
* 3600 1
= 3608 3609
= 1 3164
refl 107
law 3612
subst 3611 107 17 603 3613
subst 3145 17 107 3614 3151
= 3608 1
* 1 207
* 106 207
+ 3588 3618
+ 3617 3619
+ 64 3620
* 3599 107
* 3600 3164
= 1 3623
= 3623 1
+ 5 207
* 3626 2546
+ 17 424
+ 5 121
* 3628 3629
= 3630 1
+ 64 3588
+ 3617 3618
+ 3632 3633
* 5 17
+ 3635 3594
* 5 424
* 121 424
+ 3637 3638
+ 3636 3639
= 3640 1
+ 3588 3633
+ 64 3642
+ 3594 3639
+ 3635 3644
+ 3635 1
= 3645 3646
+ 3637 1
+ 3594 3648
+ 3594 1
+ 3637 3650
= 3649 3651
+ 3618 8
+ 3618 1
+ 5 3654
= 3653 3655
all 3656
spec 34 3588 603
spec 3657 3617 3658
spec 3652 3618 3659
refl 3643
law 3661
subst 3647 3642 3620 3660 3662
+ 3636 1
+ 3635 3650
= 3664 3665
* 17 106
+ 3667 5
+ 3668 1
+ 3667 8
= 3669 3670
all 3671
spec 23 64 603
spec 3672 3588 3673
spec 3666 3633 3674
subst 3641 3643 3621 3663 3675
* 5 2546
* 207 2546
+ 3677 3678
* 17 3629
* 424 3629
+ 3680 3681
= 3682 1
+ 3632 3678
+ 3636 3681
= 3685 3664
= 3681 1
* 207 1
+ 3688 3576
* 424 5
+ 3690 3582
= 3691 1
+ 3617 3576
+ 3637 3582
= 3694 3648
* 424 1
* 1 424
= 3696 3697
spec 66 207 603
spec 3698 106 3699
refl 3693
law 3701
subst 3695 3576 3618 3700 3702
+ 1 3582
= 3691 3704
spec 3698 1 3699
refl 3689
law 3707
subst 3705 3688 3617 3706 3708
subst 3692 3693 3633 3703 3709
* 424 8
+ 3690 3696
= 3711 3712
* 461 8
* 461 5
* 461 1
+ 3715 3716
= 3714 3717
all 3718
spec 74 207 603
spec 3719 1 3720
spec 3713 106 3721
subst 3687 3689 3633 3710 3722
refl 3684
law 3724
subst 3686 3678 3633 3723 3725
+ 1 3681
= 3682 3727
= 3680 1
+ 59 3588
+ 69 3594
+ 1 3594
= 3731 3732
refl 3730
law 3734
subst 3733 59 64 972 3735
* 106 8
* 106 1
+ 142 3738
= 3737 3739
all 3740
spec 74 5 603
spec 3741 1 3742
spec 72 106 3743
subst 3729 3730 3632 3736 3744
refl 3679
law 3746
subst 3728 3677 3632 3745 3747
subst 3683 3684 3634 3726 3748
* 3628 1
+ 70 3696
= 3750 3751
* 129 1
+ 3738 59
= 3753 3754
all 3755
spec 80 5 603
spec 3756 207 3757
spec 3752 2546 3758
subst 3631 3679 3634 3749 3759
subst 3631 3634 3621 3676 3760
* 3626 107
* 3628 3164
= 3763 3750
refl 3762
law 3765
subst 3764 107 2546 3169 3766
* 1 3164
= 3623 3768
+ 424 1
+ 1 424
= 3770 3771
spec 15 207 603
spec 3772 5 3773
refl 3622
law 3775
subst 3769 3599 3626 3774 3776
subst 3625 3762 3627 3767 3777
subst 3625 3627 3621 3761 3778
subst 3624 3622 3621 3779 3776
+ 3617 3588
+ 64 3781
+ 3618 3782
+ 3637 3594
+ 3635 3784
+ 3638 3785
= 3786 1
+ 3618 3781
+ 64 3788
+ 3638 3784
+ 3635 3790
= 3791 3646
= 3790 1
+ 3618 3588
+ 3617 3794
+ 3638 3594
+ 3637 3796
= 3797 3648
+ 3638 1
+ 1 3638
= 3799 3800
spec 15 3618 603
spec 3801 3588 3802
refl 3795
law 3804
subst 3798 3794 3619 3803 3805
+ 3638 3648
+ 3637 3799
= 3807 3808
* 207 461
+ 3810 8
+ 3810 1
+ 5 3812
= 3811 3813
all 3814
spec 34 3618 603
spec 3815 3617 3816
spec 3809 3588 3817
subst 3793 3795 3620 3806 3818
refl 3789
law 3820
subst 3792 3788 3620 3819 3821
+ 3638 3646
+ 3635 3799
= 3823 3824
spec 3815 64 3816
spec 3825 3781 3826
subst 3787 3789 3621 3822 3827
* 3599 1
+ 3588 3829
+ 3618 3830
+ 3638 3607
= 3832 3799
= 3607 1
+ 64 3617
+ 3588 3835
+ 3635 3637
+ 3594 3837
= 3838 1
+ 3588 3617
+ 64 3840
+ 3594 3637
+ 3635 3842
= 3843 3646
= 3650 3732
spec 15 3588 603
spec 3845 3617 3846
refl 3841
law 3848
subst 3844 3840 3781 3847 3849
+ 3594 3646
= 3851 3665
spec 3657 64 3658
spec 3852 3617 3853
subst 3839 3841 3782 3850 3854
= 3607 3650
= 3606 1
* 3626 1
* 3628 5
= 3859 1
+ 59 3688
+ 69 3690
= 3862 1
+ 64 3688
+ 3635 3690
= 3865 3646
refl 3864
law 3867
subst 3866 3688 3617 3706 3868
+ 1 3690
= 3862 3870
refl 3861
law 3872
subst 3871 59 64 972 3873
subst 3863 3864 3835 3869 3874
spec 3752 1 3758
subst 3860 3861 3835 3875 3876
= 3606 64
refl 3829
law 3879
subst 3878 3599 3626 3774 3880
subst 3857 3858 3835 3877 3881
refl 3830
law 3883
subst 3856 3829 3835 3882 3884
subst 3834 3836 3782 3855 3885
refl 3831
law 3887
subst 3833 3830 3782 3886 3888
+ 1 3607
= 3608 3890
+ 3576 3830
refl 3892
law 3893
subst 3891 3576 3618 3700 3894
subst 3616 3831 3783 3889 3895
subst 3616 3783 3621 3828 3896
subst 3616 3621 3622 3780 3897
subst 3610 107 17 3615 3898
subst 3598 3599 121 3605 3899
mp 3592 3593 3900
intro 3901
mp 3587 603 3902
intro 3903
gen 3904
mp 110 603 3905
intro 3906
dne 3907
mp 3581 603 3908
intro 3909
gen 3910
mp 125 603 3911
intro 3912
dne 3913
intro 3914
intro 3915
gen 3916
gen 3917
gen 3918
gen 3919
mp 152 3575 3920
intro 3921
+ 207 106
+ 3923 1
= 3924 127
imp 3925 83
all 3926
imp 3927 83
+ 424 121
+ 3929 1
= 3930 3923
imp 3931 83
all 3932
imp 3933 83
+ 3923 8
= 3935 127
spec 3932 8 603
+ 3929 18
= 3938 2546
+ 3600 1
= 3938 3940
= 3938 1
+ 106 207
+ 5 3943
+ 1 3944
+ 3599 107
+ 3600 3164
= 1 3947
= 3947 1
+ 3626 2546
+ 3628 3629
= 3951 1
+ 1 3943
+ 5 3953
spec 3441 1 3442
spec 32 3943 3955
+ 207 2546
+ 5 3957
+ 424 3629
+ 17 3959
= 3960 25
= 3959 1
+ 1 3923
+ 5 3929
= 3964 8
spec 3772 106 3773
refl 3963
law 3967
subst 3965 3923 3943 3966 3968
+ 424 8
+ 5 3770
= 3970 3971
+ 461 8
+ 5 1571
= 3973 3974
all 3975
spec 34 207 603
spec 3976 1 3977
spec 3972 106 3978
subst 3962 3963 3953 3969 3979
refl 3958
law 3981
subst 3961 3957 3953 3980 3982
+ 3628 1
+ 17 3770
= 3984 3985
+ 129 1
= 3987 3438
all 3988
spec 23 5 603
spec 3989 207 3990
spec 3986 2546 3991
subst 3952 3958 3954 3983 3992
subst 3952 3954 3945 3956 3993
+ 3626 107
+ 3628 3164
= 3996 3984
refl 3995
law 3998
subst 3997 107 2546 3169 3999
+ 1 3164
= 3947 4001
refl 3946
law 4003
subst 4002 3599 3626 3774 4004
subst 3949 3995 3950 4000 4005
subst 3949 3950 3945 3994 4006
subst 3948 3946 3945 4007 4004
+ 3943 13
+ 121 424
+ 5 17
+ 4010 4011
= 4012 1
+ 1 3626
+ 106 4014
+ 5 3628
+ 121 4016
= 4017 1
+ 106 3626
+ 1 4019
+ 121 3628
+ 5 4021
= 4022 8
+ 121 25
+ 17 122
= 4024 4025
spec 3179 5 3180
spec 4026 207 4027
refl 4020
law 4029
subst 4023 4019 3944 4028 4030
+ 121 8
+ 5 122
= 4032 4033
spec 3179 1 3180
spec 4034 3626 4035
subst 4018 4020 3945 4031 4036
+ 207 13
+ 106 4038
+ 424 4011
+ 121 4040
= 4041 122
= 4040 1
+ 1 3599
+ 5 3600
= 4045 8
refl 4044
law 4047
subst 4046 3599 3626 3774 4048
spec 3972 5 3978
subst 4043 4044 4014 4049 4050
refl 4039
law 4052
subst 4042 4038 4014 4051 4053
+ 4010 1
+ 121 3770
= 4055 4056
+ 3599 1
= 4058 3176
all 4059
spec 23 106 603
spec 4060 207 4061
spec 4057 13 4062
subst 4013 4039 4015 4054 4063
subst 4013 4015 3945 4037 4064
+ 3943 8
+ 4010 18
= 4067 4055
refl 4066
law 4069
subst 4068 8 13 3418 4070
+ 1 18
= 3938 4072
refl 3935
law 4074
subst 4073 3923 3943 3966 4075
subst 3942 4066 4009 4071 4076
subst 3942 4009 3945 4065 4077
subst 3942 3945 3946 4008 4078
subst 3941 107 17 3615 4079
subst 3939 3599 121 3605 4080
mp 3936 3937 4081
intro 4082
mp 3934 603 4083
intro 4084
gen 4085
mp 110 603 4086
intro 4087
dne 4088
mp 3928 603 4089
intro 4090
gen 4091
mp 125 603 4092
intro 4093
dne 4094
intro 4095
intro 4096
gen 4097
gen 4098
gen 4099
gen 4100
mp 139 3922 4101
intro 4102
= 4032 17
spec 915 8 603
+ 207 18
= 4106 1
= 4106 13
= 1 121
+ 207 17
= 1 4110
refl 3164
law 4112
subst 4111 3164 106 603 4113
refl 106
law 4115
subst 4109 106 3164 4114 4116
+ 1 3629
+ 3164 1
+ 4110 5
= 1 4120
= 4120 1
+ 3629 1
+ 17 207
+ 4124 5
= 4125 1
+ 5 2545
spec 32 121 3955
+ 17 3599
= 4129 25
= 913 2550
spec 15 121 603
spec 4131 1 4132
refl 4033
law 4134
subst 4130 122 2545 4133 4135
+ 4124 1
+ 17 913
= 4137 4138
spec 3989 121 3990
spec 4139 1 4140
subst 4126 4033 4127 4136 4141
subst 4126 4127 4118 4128 4142
= 4120 13
spec 4131 5 4132
refl 4119
law 4146
subst 4144 3164 3629 4145 4147
subst 4122 4123 4118 4143 4148
subst 4121 4119 4118 4149 4147
+ 121 13
+ 207 4011
= 4152 1
+ 5 4110
= 4154 8
refl 4001
law 4156
subst 4155 3164 3629 4145 4157
all 3972
spec 34 121 603
spec 4159 1 4160
spec 3178 5 4161
subst 4153 4001 4118 4158 4162
= 4106 913
refl 4032
law 4165
subst 4164 8 13 3418 4166
subst 4107 4151 4118 4163 4167
subst 4107 4118 4119 4150 4168
subst 4108 3164 106 4117 4169
subst 4107 107 17 3615 4170
mp 4104 4105 4171
intro 4172
mp 917 603 4173
intro 4174
gen 4175
mp 110 603 4176
intro 4177
dne 4178
mp 839 603 4179
intro 4180
gen 4181
mp 110 603 4182
intro 4183
dne 4184
intro 4185
intro 4186
gen 4187
gen 4188
gen 4189
mp 120 4103 4190
intro 4191
= 693 1
spec 100 0 603
= 1000 1
subst 4195 5 1 603 1004
mp 4193 4194 4196
intro 4197
intro 4198
gen 4199
gen 4200
mp 105 4192 4201
intro 4202
= 619 170
spec 94 51 603
= 1 6
subst 4206 170 395 707 3378
subst 690 395 170 4207 625
mp 4204 4205 4208
intro 4209
gen 4210
mp 97 4203 4211
intro 4212
spec 89 1 603
spec 3 1 603
mp 3 4214 4215
intro 4216
gen 4217
mp 92 4213 4218
intro 4219
= 691 1
spec 84 0 603
mp 4221 4222 697
intro 4223
gen 4224
mp 87 4220 4225
intro 4226
* 778 5
= 4228 1
* 1 18
* 5 778
= 4231 1
+ 969 64
+ 3588 3635
= 4234 1
+ 70 64
+ 142 3635
+ 142 1
= 4237 4238
spec 66 1 603
spec 65 5 4240
refl 4236
law 4242
subst 4239 64 59 4241 4243
+ 1 3635
= 4234 4245
spec 65 17 4240
refl 4233
law 4248
subst 4246 969 70 4247 4249
subst 4235 4236 77 4244 4250
* 5 107
+ 3588 59
= 4252 4253
spec 74 1 603
spec 73 17 4255
spec 4254 5 4256
subst 4232 4233 77 4251 4257
* 778 1
* 1 778
= 4259 4260
spec 66 18 603
spec 4261 1 4262
subst 4229 4230 77 4258 4263
gen 4264
gen 4265
gen 4266
mp 81 4227 4267
intro 4268
* 17 3389
* 17 170
+ 69 4271
= 4270 4272
imp 72 4273
all 4274
* 5 691
* 5 0
+ 59 4277
= 4276 4278
ind 72
* 17 693
= 4281 1
+ 59 0
+ 69 0
= 4284 863
* 17 0
= 1 4286
mul0 5
law 4288
refl 4277
law 4290
subst 4287 4277 0 4289 4291
refl 4283
law 4293
subst 4285 0 4277 4292 4294
= 1 4284
add0 59
law 4297
subst 4296 4283 59 4298 4294
subst 941 4283 4278 4295 4299
= 4281 70
refl 4276
law 4302
subst 4301 691 1 697 4303
subst 4282 59 4278 4300 4304
mp 4279 4280 4305
* 106 3403
= 4307 1
* 17 9
s 18
* 106 4310
= 4311 1
+ 68 17
* 106 18
+ 4314 106
= 4315 1
+ 71 17
+ 726 142
+ 4318 106
= 4319 1
+ 70 17
+ 69 4321
+ 142 106
+ 726 4323
= 4324 872
* 106 6
= 1 4326
mulS 17 1
law 4328
refl 4271
law 4330
subst 4327 4271 4321 4329 4331
refl 4322
law 4333
subst 4325 4321 4271 4332 4334
+ 4318 1
+ 726 4238
= 4336 4337
* 121 106
+ 4339 5
+ 4340 1
+ 4339 8
= 4341 4342
all 4343
spec 23 69 603
spec 4344 70 4345
spec 4338 17 4346
subst 4320 4322 4272 4335 4347
= 4315 2546
refl 4313
law 4350
subst 4349 68 71 603 4351
subst 4316 4317 4272 4348 4352
mulS 17 8
law 4354
subst 4312 4313 4272 4353 4355
= 4307 3738
addS 5 1
law 4358
refl 4270
law 4360
subst 4357 3389 9 4359 4361
subst 4308 4309 4272 4356 4362
intro 4363
gen 4364
mp 4275 4306 4365
gen 4366
gen 4367
mp 75 4269 4368
intro 4369
* 5 170
= 4371 1878
imp 65 4372
all 4373
* 1 0
= 4375 48
ind 65
= 4277 1
* 0 5
= 1 4379
spec 49 1 603
refl 48
law 4382
subst 4380 48 0 4381 4383
mul0 1
law 4385
subst 4378 0 48 4384 4386
mp 4376 4377 4387
* 17 6
= 4389 1
+ 59 5
+ 69 17
= 4392 1
+ 64 5
* 6 17
= 1 4395
spec 62 1 603
spec 61 5 4397
refl 1878
law 4399
subst 4396 1878 4394 4398 4400
= 4392 42
refl 4391
law 4403
subst 4402 59 64 603 4404
subst 4393 4394 1878 4401 4405
mulS 5 1
law 4407
subst 4390 4391 1878 4406 4408
intro 4409
gen 4410
mp 4374 4388 4411
gen 4412
mp 67 4370 4413
intro 4414
* 6 170
+ 4371 170
= 4416 4417
imp 61 4418
all 4419
+ 4375 0
= 2037 4421
ind 61
= 2041 1
= 0 1
+ 4277 0
= 1 4426
add0 4375
law 4428
refl 4421
law 4430
subst 4427 4421 4375 4429 4431
= 1 4277
refl 4375
law 4434
subst 4433 4375 0 4386 4435
subst 4425 4375 4421 4432 4436
subst 4424 0 4421 4437 2045
mp 4422 4423 4438
* 153 6
= 4440 1
+ 344 153
= 4442 1
+ 60 6
+ 69 5
+ 4445 153
= 4446 1
+ 60 5
s 4448
+ 4445 17
s 4450
= 4451 1
+ 4391 1
s 4453
+ 4392 5
s 4455
= 4456 1
+ 4391 170
+ 4392 6
= 4459 3391
= 1 4389
refl 4371
law 4462
subst 4461 4371 4391 4408 4463
refl 4458
law 4465
subst 4460 4391 4371 4464 4466
= 1 4459
addS 4391 1
law 4469
subst 4468 4458 4454 4470 4466
subst 4457 4458 4417 4467 4471
= 4451 170
+ 4445 1
+ 863 5
= 4474 4475
+ 726 5
+ 4477 1
+ 872 5
= 4478 4479
all 4480
spec 29 59 603
spec 4481 1 4482
spec 4476 5 4483
refl 4449
law 4485
subst 4473 4448 4453 4484 4486
subst 4452 4454 4417 4472 4487
addS 60 5
law 4489
subst 4447 4449 4417 4488 4490
= 4442 3395
subst 4492 58 60 603 2176
subst 4443 4444 4417 4491 4493
mulS 6 1
law 4495
subst 4441 2174 4417 4494 4496
intro 4497
gen 4498
mp 4420 4439 4499
gen 4500
mp 63 4415 4501
intro 4502
* 51 170
= 4504 170
imp 56 4505
all 4506
* 51 0
= 4508 0
ind 56
mul0 51
law 4511
mp 4509 4510 4512
* 51 6
= 4514 1
+ 55 51
+ 325 51
= 4517 1
+ 55 0
s 4519
+ 325 0
s 4521
= 4522 1
s 55
= 326 170
refl 4524
law 4526
subst 4525 55 1 603 4527
= 4522 170
add0 55
law 4530
refl 4520
law 4532
subst 4529 4519 55 4531 4533
subst 4523 4524 170 4528 4534
addS 55 0
law 4536
subst 4518 4520 170 4535 4537
mulS 51 1
law 4539
subst 4515 4516 170 4538 4540
intro 4541
gen 4542
mp 4507 4513 4543
mp 57 4503 4544
intro 4545
= 847 1
+ 4375 1
+ 4277 5
= 4549 1
= 4549 13
refl 4548
law 4552
subst 4551 4375 0 4386 4553
subst 4550 2 1 4215 4554
mulS 1 0
law 4556
subst 4547 4548 1 4555 4557
gen 4558
mp 54 4546 4559
intro 4560
* 0 170
= 4562 0
imp 49 4563
all 4564
* 0 0
= 4566 0
ind 49
mul0 0
law 4569
mp 4567 4568 4570
* 0 6
= 4572 1
+ 48 0
+ 4379 0
= 4575 1
add0 48
law 4577
subst 4576 48 0 603 4578
mulS 0 1
law 4580
subst 4573 4574 0 4579 4581
intro 4582
gen 4583
mp 4565 4571 4584
mp 50 4561 4585
intro 4586
= 107 25
imp 4588 2543
= 122 8
= 121 5
imp 4590 4591
all 4592
spec 40 17 603
spec 4593 5 4594
spec 4589 1 4595
= 129 1
= 3484 1
spec 14 5 624
subst 4598 13 8 4599 603
subst 4597 42 8 4600 3524
mp 36 4596 4601
intro 4602
gen 4603
gen 4604
gen 4605
mp 47 4587 4606
intro 4607
+ 17 170
= 4609 3389
imp 4610 37
imp 38 4611
all 4612
= 693 691
imp 4614 98
ind 38
subst 4195 691 1 697 603
subst 852 693 1 4617 3410
intro 4618
mp 4615 4616 4619
= 3479 9
inj 25 8
law 4622
+ 106 6
= 4624 1
subst 4625 3389 9 4359 603
= 1 4624
addS 17 1
law 4628
refl 4609
law 4630
subst 4627 4609 3479 4629 4631
subst 3482 4609 9 4626 4632
mp 4621 4623 4633
mp 36 603 4634
intro 4635
intro 4636
gen 4637
mp 4613 4620 4638
gen 4639
gen 4640
mp 41 4608 4641
intro 4642
+ 106 18
= 4644 1
+ 778 5
= 4646 1
+ 4011 1
+ 17 106
+ 4649 1
+ 17 107
= 4650 4651
spec 3989 17 3990
spec 4652 1 4653
= 4646 13
spec 3492 5 3493
refl 19
law 4657
subst 4655 18 4011 4656 4658
subst 4647 4648 31 4654 4659
= 1 4646
+ 106 25
= 779 4662
= 4119 4032
all 4664
spec 23 17 603
spec 4665 5 4666
spec 4663 1 4667
subst 4661 19 20 4668 4658
subst 4645 19 31 4660 4669
gen 4670
gen 4671
gen 4672
mp 35 4643 4673
intro 4674
+ 17 13
+ 129 17
= 1 4677
spec 4665 1 4666
spec 3988 5 4679
refl 26
law 4681
subst 4678 26 4676 4680 4682
= 4644 107
refl 20
law 4685
subst 4684 8 13 3418 4686
subst 4645 4676 26 4683 4687
subst 4647 20 26 4688 4668
gen 4689
gen 4690
gen 4691
mp 30 4675 4692
intro 4693
+ 18 170
+ 17 3389
= 4695 4696
imp 21 4697
all 4698
+ 8 0
+ 5 691
= 4700 4701
ind 21
+ 18 0
= 4704 1
= 18 25
= 1 693
refl 691
law 4708
subst 4707 691 1 697 4709
refl 8
law 4711
subst 4706 1 691 4710 4712
add0 8
law 4714
subst 4705 8 4701 4713 4715
mp 4702 4703 4716
+ 778 6
= 4718 1
s 19
s 4646
= 4721 1
s 20
s 4644
= 4724 1
+ 17 9
+ 106 4310
= 4727 107
= 1 3403
subst 4729 3389 9 4359 3448
refl 4726
law 4731
subst 4728 9 3389 4730 4732
= 1 4727
addS 17 8
law 4735
subst 4734 4726 4723 4736 4732
subst 4725 4726 4696 4733 4737
= 4721 170
refl 4720
law 4740
subst 4739 19 20 603 4741
subst 4722 4723 4696 4738 4742
addS 18 1
law 4744
subst 4719 4720 4696 4743 4745
intro 4746
gen 4747
mp 4699 4717 4748
gen 4749
gen 4750
mp 24 4694 4751
intro 4752
+ 170 5
= 3389 4754
imp 14 4755
all 4756
= 691 2
ind 14
+ 0 5
= 1 4760
refl 2
law 4762
subst 4761 2 1 4215 4763
subst 4193 1 2 4764 697
mp 4758 4759 4765
= 4310 1
s 13
+ 6 17
= 1 4769
spec 11 1 603
spec 10 5 4771
refl 4754
law 4773
subst 4770 4754 4768 4772 4774
= 4310 170
refl 9
law 4777
subst 4776 8 13 603 4778
subst 4767 4768 4754 4775 4779
subst 3404 9 4754 4780 4359
intro 4781
gen 4782
mp 4757 4766 4783
gen 4784
mp 16 4753 4785
intro 4786
+ 6 170
s 3389
= 4788 4789
imp 10 4790
all 4791
+ 170 0
= 4793 692
ind 10
+ 6 0
= 4796 1
subst 3353 1 691 4710 3378
add0 170
law 4799
subst 4797 170 692 4798 4800
mp 4794 4795 4801
+ 153 6
= 4803 1
s 7
s 3405
= 4806 1
s 9
s 4310
= 4809 170
refl 4808
law 4811
subst 4810 9 3389 4730 4812
= 4806 170
refl 4805
law 4815
subst 4814 7 9 603 4816
subst 4807 4808 4789 4813 4817
addS 6 1
law 4819
subst 4804 4805 4789 4818 4820
intro 4821
gen 4822
mp 4792 4802 4823
gen 4824
mp 12 4787 4825
intro 4826
+ 0 170
= 4828 170
imp 3 4829
all 4830
+ 0 0
= 4832 0
ind 3
add0 0
law 4835
mp 4833 4834 4836
+ 0 6
= 4838 1
s 2
s 4760
= 4841 170
refl 4840
law 4843
subst 4842 2 1 603 4844
addS 0 1
law 4846
subst 4839 4840 170 4845 4847
intro 4848
gen 4849
mp 4831 4837 4850
mp 4 4827 4851"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 6 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = ((Nat.succ n0) * n1)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = ((Nat.succ n0) * n1))))))) :=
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
