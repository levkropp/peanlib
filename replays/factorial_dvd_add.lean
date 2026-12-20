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
v n6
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
s 32
+ 72 3
s 39
* 74 5
s 75
= 73 76
imp 77 9
all 78
imp 79 9
* 3 76
+ 81 32
= 13 82
imp 83 9
all 84
imp 85 9
imp 86 9
imp 80 87
imp 88 9
imp 89 9
imp 71 90
imp 91 9
imp 92 9
imp 22 93
imp 94 9
imp 95 9
all 96
imp 97 9
imp 98 9
all 99
imp 100 9
v n8
+ 102 25
= 24 103
imp 104 9
all 105
imp 106 9
imp 107 68
all 108
all 109
+ 25 39
s 111
* 112 5
s 113
= 73 114
imp 115 9
all 116
imp 117 9
* 3 114
+ 119 32
= 13 120
imp 121 9
all 122
imp 123 9
imp 124 9
imp 118 125
imp 126 9
imp 127 9
imp 110 128
imp 129 9
imp 130 9
imp 22 131
imp 132 9
imp 133 9
all 134
imp 135 9
imp 136 9
all 137
imp 138 9
* 32 3
= 140 5
imp 141 9
all 142
imp 143 9
imp 139 144
all 145
all 146
imp 101 147
all 148
all 149"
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
s 17
+ 164 1
= 165 6
imp 166 89
all 167
imp 168 89
imp 113 169
all 170
all 171
= 7 5
imp 173 89
all 174
imp 175 89
imp 176 89
all 177
= 1 0
imp 179 89
s 1
= 5 181
imp 182 89
all 183
imp 184 89
imp 180 185
all 186
imp 113 89
= 8 17
imp 189 89
all 190
imp 191 89
imp 188 192
all 193
all 194
imp 109 89
= 165 5
imp 197 89
all 198
imp 199 89
imp 196 200
imp 113 201
all 202
all 203
imp 192 109
imp 113 205
all 206
all 207
= 70 5
imp 209 89
all 210
imp 211 89
imp 109 212
all 213
all 214
= 7 17
imp 216 89
all 217
imp 218 89
imp 188 219
all 220
all 221
s 132
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 117
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 192
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 117
= 165 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 132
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
= 264 132
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 109
imp 259 272
all 273
all 274
all 275
all 276
* 164 117
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 132 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 132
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
* 246 132
s 307
= 165 308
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
imp 333 109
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
= 165 0
imp 358 89
all 359
imp 360 89
* 164 5
s 362
+ 363 1
s 164
* 365 117
s 366
= 364 367
imp 368 89
all 369
imp 370 89
* 1 367
+ 372 362
= 132 373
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
+ 349 117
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
= 165 443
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
+ 458 117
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
= 165 479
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
+ 493 117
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
* 164 1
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
+ 493 132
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
imp 513 109
imp 548 549
all 550
all 551
all 552
* 117 1
= 554 17
imp 555 89
all 556
imp 557 89
= 554 69
imp 559 89
all 560
imp 561 89
imp 558 562
all 563
all 564
all 565
v n8
+ 567 442
= 165 568
imp 569 89
all 570
imp 571 89
imp 572 381
all 573
all 574
+ 442 132
s 576
* 577 5
s 578
= 385 579
imp 580 89
all 581
imp 582 89
* 1 579
+ 584 117
= 17 585
imp 586 89
all 587
imp 588 89
imp 589 89
imp 583 590
imp 591 89
imp 592 89
imp 575 593
imp 594 89
imp 595 89
imp 357 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 601 89
all 602
imp 603 89
= 554 5
imp 605 89
all 606
imp 607 89
imp 604 608
all 609
+ 567 443
= 165 611
imp 612 89
all 613
imp 614 89
imp 615 381
all 616
all 617
+ 442 223
s 619
* 620 5
s 621
= 385 622
imp 623 89
all 624
imp 625 89
* 1 622
+ 627 117
= 17 628
imp 629 89
all 630
imp 631 89
imp 632 89
imp 626 633
imp 634 89
imp 635 89
imp 618 636
imp 637 89
imp 638 89
imp 357 639
imp 640 89
imp 641 89
all 642
imp 643 89
imp 644 89
all 645
imp 646 89
imp 647 608
all 648
imp 610 649
all 650
+ 479 0
= 165 652
imp 653 89
all 654
imp 655 89
imp 656 381
all 657
all 658
+ 225 0
s 660
* 661 5
s 662
= 385 663
imp 664 89
all 665
imp 666 89
* 1 663
+ 668 117
= 17 669
imp 670 89
all 671
imp 672 89
imp 673 89
imp 667 674
imp 675 89
imp 676 89
imp 659 677
imp 678 89
imp 679 89
imp 357 680
imp 681 89
imp 682 89
all 683
imp 684 89
imp 685 89
all 686
imp 687 89
imp 688 212
all 689
ind 610
= 17 1
imp 692 608
hyp
spec 214 5 694
spec 693 1 695
= 165 567
imp 697 89
all 698
imp 699 89
imp 700 381
all 701
all 702
+ 226 1
* 443 5
s 705
= 704 706
imp 707 89
all 708
imp 709 89
* 1 706
+ 711 225
= 17 712
imp 713 89
all 714
imp 715 89
imp 716 89
imp 710 717
imp 718 89
imp 719 89
imp 703 720
imp 721 89
imp 722 89
imp 357 723
imp 724 89
imp 725 89
all 726
imp 727 89
imp 728 89
all 729
imp 730 89
= 385 706
imp 732 89
all 733
imp 734 89
+ 711 117
= 17 736
imp 737 89
all 738
imp 739 89
imp 740 89
imp 735 741
imp 742 89
imp 743 89
imp 703 744
imp 745 89
imp 746 89
imp 357 747
imp 748 89
imp 749 89
all 750
imp 751 89
imp 752 89
all 753
imp 754 89
imp 755 692
imp 731 756
v n9
= 165 758
imp 759 89
all 760
imp 761 89
imp 762 381
all 763
all 764
s 479
* 766 5
s 767
= 224 768
imp 769 89
all 770
imp 771 89
* 1 768
+ 773 132
= 17 774
imp 775 89
all 776
imp 777 89
imp 778 89
imp 772 779
imp 780 89
imp 781 89
imp 765 782
imp 783 89
imp 784 89
imp 357 785
imp 786 89
imp 787 89
all 788
imp 789 89
imp 790 89
all 791
imp 792 89
= 385 768
imp 794 89
all 795
imp 796 89
+ 773 117
= 17 798
imp 799 89
all 800
imp 801 89
imp 802 89
imp 797 803
imp 804 89
imp 805 89
imp 765 806
imp 807 89
imp 808 89
imp 357 809
imp 810 89
imp 811 89
all 812
imp 813 89
imp 814 89
all 815
imp 816 89
imp 817 109
imp 793 818
all 819
spec 552 17 694
spec 820 5 821
spec 757 1 822
mp 548 823 694
= 165 225
imp 825 89
all 826
imp 827 89
imp 828 381
all 829
all 830
* 246 5
s 832
= 224 833
imp 834 89
all 835
imp 836 89
* 1 833
+ 838 132
= 17 839
imp 840 89
all 841
imp 842 89
imp 843 89
imp 837 844
imp 845 89
imp 846 89
imp 831 847
imp 848 89
imp 849 89
imp 357 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
+ 17 0
add0 17
law 860
subst 858 859 17 861 694
mp 513 824 862
mp 109 696 863
intro 864
gen 865
mp 690 691 866
+ 758 479
= 165 868
imp 869 89
all 870
imp 871 89
imp 872 381
all 873
all 874
+ 479 225
s 876
* 877 5
s 878
= 385 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 117
= 17 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
imp 892 89
imp 875 893
imp 894 89
imp 895 89
imp 357 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
s 138
* 905 1
= 5 906
imp 907 89
imp 904 908
imp 909 89
imp 910 89
all 911
s 568
= 165 913
imp 914 89
all 915
imp 916 89
imp 917 381
all 918
all 919
s 577
* 921 5
s 922
= 385 923
imp 924 89
all 925
imp 926 89
* 1 923
+ 928 117
= 17 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 927 934
imp 935 89
imp 936 89
imp 920 937
imp 938 89
imp 939 89
imp 357 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 945 89
all 946
imp 947 89
s 868
= 165 949
imp 950 89
all 951
imp 952 89
imp 953 381
all 954
all 955
s 877
* 957 5
s 958
= 385 959
imp 960 89
all 961
imp 962 89
* 1 959
+ 964 117
= 17 965
imp 966 89
all 967
imp 968 89
imp 969 89
imp 963 970
imp 971 89
imp 972 89
imp 956 973
imp 974 89
imp 975 89
imp 357 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
v n10
+ 985 567
= 165 986
imp 987 89
all 988
imp 989 89
imp 990 381
all 991
all 992
* 913 5
s 994
= 385 995
imp 996 89
all 997
imp 998 89
* 1 995
+ 1000 117
= 17 1001
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
imp 999 1006
imp 1007 89
imp 1008 89
imp 993 1009
imp 1010 89
imp 1011 89
imp 357 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
+ 225 117
s 1021
* 1022 1
= 5 1023
imp 1024 89
imp 1020 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 984 1030
spec 523 140 694
spec 1031 1 1032
+ 117 6
s 140
+ 132 164
= 1036 1
+ 5 117
+ 51 1038
= 1 905
= 905 1
+ 1038 51
+ 17 132
+ 1043 51
= 1044 1
+ 51 117
+ 5 1046
+ 17 413
+ 51 25
= 1048 1049
+ 117 8
+ 5 118
= 1051 1052
all 1053
spec 34 5 694
spec 1054 51 1055
spec 1050 117 1056
+ 117 51
+ 5 1058
+ 132 51
+ 17 1060
= 1061 25
+ 1 132
= 133 1063
spec 15 117 694
spec 1064 51 1065
refl 1059
law 1067
subst 1062 1058 1046 1066 1068
+ 1043 1
+ 17 133
= 1070 1071
+ 140 1
= 1073 1051
all 1074
spec 23 5 694
spec 1075 117 1076
spec 1072 51 1077
subst 1045 1059 1047 1069 1078
subst 1045 1047 1039 1057 1079
s 1038
= 1 1044
+ 1038 0
s 1083
+ 1043 0
s 1085
= 1086 181
add0 1038
law 1088
refl 1084
law 1090
subst 1087 1083 1038 1089 1091
addS 1038 0
law 1093
subst 1045 1084 1081 1092 1094
refl 1042
law 1096
subst 1082 1042 1081 1095 1097
= 905 181
spec 1064 5 1065
refl 1035
law 1101
subst 1099 140 1038 1100 1102
subst 1041 1081 1042 1098 1103
subst 1041 1042 1039 1080 1104
subst 1040 1035 1039 1105 1102
+ 51 5
+ 117 1107
+ 51 17
+ 132 1109
= 1110 1
+ 51 140
+ 51 138
= 1113 413
refl 1112
law 1115
subst 1114 140 1038 1100 1116
+ 132 413
+ 51 133
= 1118 1119
+ 225 8
+ 225 1
+ 5 1122
= 1121 1123
all 1124
spec 34 117 694
spec 1125 51 1126
spec 1120 5 1127
subst 1111 1112 1039 1117 1128
= 1036 133
= 164 1
+ 5 51
= 25 42
spec 15 5 694
spec 1133 51 1134
+ 17 51
= 1 1136
= 1136 1
+ 5 0
s 1139
s 859
= 1141 181
add0 5
law 1143
refl 1140
law 1145
subst 1142 1139 5 1144 1146
addS 5 0
law 1148
subst 1138 1140 6 1147 1149
refl 1132
law 1151
subst 1137 1132 6 1150 1152
subst 1131 1132 1107 1135 1153
refl 1034
law 1155
subst 1130 6 1107 1154 1156
subst 1037 1108 1039 1129 1157
subst 1037 1039 1035 1106 1158
subst 858 1034 1035 1159 694
mp 948 1033 1160
* 132 1
= 1162 17
imp 1163 89
all 1164
imp 1165 89
* 225 1
= 1167 5
imp 1168 89
all 1169
imp 1170 89
= 1 17
refl 5
law 1173
subst 1172 5 906 694 1174
* 1 905
* 5 1022
= 1177 1
* 1 17
* 1 132
+ 1179 1180
+ 1 1181
* 1022 5
= 1 1183
= 1183 1
+ 51 1043
* 1186 1
+ 117 225
+ 51 1188
* 1189 5
= 1190 1
* 1043 1
+ 55 1192
* 1188 5
+ 343 1194
= 1195 1
+ 1 1192
+ 5 1194
= 1198 8
= 1194 1
+ 70 1162
* 225 5
+ 153 1202
= 1203 1
+ 1179 1162
* 5 117
+ 1206 1202
+ 1206 1
= 1207 1208
* 1 225
= 1167 1210
spec 66 132 694
spec 1211 1 1212
refl 1205
law 1214
subst 1209 1162 1180 1213 1215
+ 1 1202
= 1203 1217
* 1 117
= 554 1219
spec 66 17 694
spec 1220 1 1221
refl 1201
law 1223
subst 1218 70 1179 1222 1224
subst 1204 1205 1181 1216 1225
* 1188 1
+ 554 1167
= 1227 1228
+ 132 5
* 1230 1
+ 1162 59
= 1231 1232
all 1233
spec 80 17 694
spec 1234 132 1235
spec 1229 1 1236
subst 1200 1201 1181 1226 1237
refl 1197
law 1239
subst 1199 1192 1181 1238 1240
+ 1 1194
= 1195 1242
spec 56 1 694
refl 1193
law 1245
subst 1243 55 1 1244 1246
subst 1196 1197 1182 1241 1247
* 1189 1
+ 55 1227
= 1249 1250
* 1107 1
+ 55 59
= 1252 1253
all 1254
spec 80 51 694
spec 1255 1043 1256
spec 1251 1 1257
subst 1191 1193 1182 1248 1258
= 1183 64
= 1022 1
+ 1188 51
= 1262 1
+ 51 132
+ 17 1264
+ 117 413
+ 51 118
= 1266 1267
+ 132 8
+ 5 133
= 1269 1270
all 1271
spec 34 17 694
spec 1272 51 1273
spec 1268 132 1274
+ 225 51
+ 117 1276
= 1277 118
+ 1 225
= 1122 1279
spec 15 132 694
spec 1280 51 1281
refl 1061
law 1283
subst 1278 1060 1264 1282 1284
+ 1188 1
+ 117 1122
= 1286 1287
+ 1230 1
= 1289 1269
all 1290
spec 23 17 694
spec 1291 132 1292
spec 1288 51 1293
subst 1263 1061 1265 1285 1294
subst 1263 1265 1186 1275 1295
s 1043
= 1 1262
+ 1188 0
s 1299
= 1300 181
add0 1043
law 1302
refl 1086
law 1304
subst 1301 1085 1043 1303 1305
addS 1043 0
law 1307
subst 1263 1086 1297 1306 1308
refl 1044
law 1310
subst 1298 1044 1297 1309 1311
= 1022 181
spec 1280 17 1281
refl 905
law 1315
subst 1313 138 1043 1314 1316
subst 1261 1297 1044 1312 1317
subst 1261 1044 1186 1296 1318
refl 906
law 1320
subst 1260 905 1186 1319 1321
subst 1185 1187 1182 1259 1322
subst 1184 906 1182 1323 1321
* 1 1186
* 5 1189
= 1326 1
* 1 1043
+ 52 1328
* 5 51
* 5 1188
+ 1330 1331
= 1332 1
+ 1 1328
+ 5 1331
= 1335 8
* 5 118
+ 1206 59
= 1337 1338
spec 74 1 694
spec 73 17 1340
spec 1339 132 1341
refl 1334
law 1343
subst 1336 1328 1181 1342 1344
+ 1 1331
= 1332 1346
spec 53 1 694
refl 1329
law 1349
subst 1347 52 1 1348 1350
subst 1333 1334 1182 1345 1351
* 5 413
+ 1330 59
= 1353 1354
spec 73 51 1340
spec 1355 1043 1356
subst 1327 1329 1182 1352 1357
= 1177 59
refl 1176
law 1360
subst 1359 905 1186 1319 1361
subst 1178 1325 1182 1358 1362
subst 1178 1182 906 1324 1363
= 1162 5
imp 1365 89
all 1366
imp 1367 89
= 1167 17
imp 1369 89
all 1370
imp 1371 89
= 1167 69
imp 1373 89
all 1374
imp 1375 89
imp 1372 1376
* 442 1
= 1378 17
imp 1379 89
all 1380
imp 1381 89
= 1378 69
imp 1383 89
all 1384
imp 1385 89
imp 1382 1386
all 1387
spec 565 117 694
spec 1388 1 1389
spec 1377 905 1390
imp 1020 1171
spec 1392 1 694
mp 904 1393 694
mp 1368 1391 1394
subst 1171 1176 906 1364 1395
subst 1171 906 5 1175 1396
intro 1397
mp 907 694 694
intro 1399
intro 1400
mp 909 694 1401
intro 1402
dne 1403
mp 907 1398 1404
intro 1405
mp 904 694 694
intro 1407
intro 1408
mp 909 694 1409
intro 1410
dne 1411
mp 904 1406 1412
intro 1413
mp 910 1414 694
mp 1166 694 1415
intro 1416
gen 1417
mp 912 1161 1418
intro 1419
dne 1420
intro 1421
gen 1422
intro 1423
gen 1424
mp 651 867 1425
intro 1426
gen 1427
gen 1428
intro 1429
* 117 17
= 1162 1431
imp 1432 89
all 1433
imp 1434 89
* 117 64
= 1436 69
spec 1433 64 694
* 5 17
* 132 1439
= 1440 1
* 554 5
* 132 5
* 1443 17
= 1444 1179
refl 1442
law 1446
subst 1445 554 17 694 1447
= 1 1444
* 1443 1
* 132 59
= 1450 1451
* 1202 1
* 225 59
= 1453 1454
all 1455
spec 86 117 694
spec 1456 1 1457
spec 1452 5 1458
subst 1449 1442 1436 1459 1447
subst 1441 1442 69 1448 1460
mp 1437 1438 1461
intro 1462
mp 1435 694 1463
intro 1464
gen 1465
mp 557 694 1466
intro 1467
dne 1468
intro 1469
gen 1470
gen 1471
gen 1472
mp 566 1430 1473
intro 1474
= 165 766
imp 1476 89
all 1477
imp 1478 89
imp 1479 381
all 1480
all 1481
s 226
* 1483 5
s 1484
= 224 1485
imp 1486 89
all 1487
imp 1488 89
* 1 1485
+ 1490 132
= 17 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1489 1496
imp 1497 89
imp 1498 89
imp 1482 1499
imp 1500 89
imp 1501 89
imp 357 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
= 385 1485
imp 1511 89
all 1512
imp 1513 89
+ 1490 117
= 17 1515
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1514 1520
imp 1521 89
imp 1522 89
imp 1482 1523
imp 1524 89
imp 1525 89
imp 357 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 109
imp 1510 1535
all 1536
all 1537
imp 552 1538
all 1539
= 224 344
imp 1541 89
all 1542
imp 1543 89
+ 349 132
= 17 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1544 1550
imp 1551 89
imp 1552 89
imp 384 1553
imp 1554 89
imp 1555 89
imp 357 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 409 109
imp 1564 1565
all 1566
all 1567
ind 552
= 1 5
spec 411 1 694
mp 409 1571 694
refl 1
law 1573
subst 1570 1 51 1572 1574
spec 411 5 694
mp 1564 1576 694
subst 692 51 1 1575 1577
intro 1578
intro 1579
gen 1580
gen 1581
mp 1568 1569 1582
= 17 251
imp 1584 89
imp 755 1585
imp 1586 89
imp 1587 89
all 1588
s 567
= 165 1590
imp 1591 89
all 1592
imp 1593 89
imp 1594 381
all 1595
all 1596
s 443
* 1598 5
s 1599
= 385 1600
imp 1601 89
all 1602
imp 1603 89
* 1 1600
+ 1605 117
= 17 1606
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 1604 1611
imp 1612 89
imp 1613 89
imp 1597 1614
imp 1615 89
imp 1616 89
imp 357 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
= 5 234
imp 1626 89
imp 817 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1625 1632
spec 523 17 694
spec 1633 5 1634
mp 1510 1635 694
= 17 234
imp 1637 89
imp 817 1638
imp 1639 89
imp 1640 89
all 1641
= 224 1600
imp 1643 89
all 1644
imp 1645 89
+ 1605 132
= 17 1647
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 1646 1652
imp 1653 89
imp 1654 89
imp 1597 1655
imp 1656 89
imp 1657 89
imp 357 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
s 758
= 165 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 381
all 1672
all 1673
s 766
* 1675 5
s 1676
= 385 1677
imp 1678 89
all 1679
imp 1680 89
* 1 1677
+ 1682 117
= 17 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1681 1688
imp 1689 89
imp 1690 89
imp 1674 1691
imp 1692 89
imp 1693 89
imp 357 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
= 165 985
imp 1703 89
all 1704
imp 1705 89
imp 1706 381
all 1707
all 1708
* 1590 5
s 1710
= 385 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 117
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
imp 1724 89
imp 1709 1725
imp 1726 89
imp 1727 89
imp 357 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
* 226 1
= 5 1737
imp 1738 89
imp 1736 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1702 1744
spec 523 117 694
spec 1745 5 1746
mp 1666 1747 694
= 117 17
= 132 1
* 226 17
= 1751 1
= 1 117
mp 1637 694 694
intro 1754
intro 1755
mp 1639 694 1756
intro 1757
dne 1758
refl 17
law 1760
subst 1753 17 234 1759 1761
= 1751 1737
= 704 1711
imp 1764 89
all 1765
imp 1766 89
+ 1716 225
= 17 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1767 1773
imp 1774 89
imp 1775 89
imp 1709 1776
imp 1777 89
imp 1778 89
imp 357 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1736 692
imp 1787 1788
v n11
= 165 1790
imp 1791 89
all 1792
imp 1793 89
imp 1794 381
all 1795
all 1796
* 1667 5
s 1798
= 224 1799
imp 1800 89
all 1801
imp 1802 89
* 1 1799
+ 1804 132
= 17 1805
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 1803 1810
imp 1811 89
imp 1812 89
imp 1797 1813
imp 1814 89
imp 1815 89
imp 357 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
= 385 1799
imp 1825 89
all 1826
imp 1827 89
+ 1804 117
= 17 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1828 1834
imp 1835 89
imp 1836 89
imp 1797 1837
imp 1838 89
imp 1839 89
imp 357 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 109
imp 1824 1849
all 1850
spec 1851 5 694
spec 1789 1 1852
= 117 231
imp 1854 89
imp 793 1855
mp 793 694 694
intro 1857
intro 1858
mp 1856 694 1859
intro 1860
dne 1861
mp 793 1853 1862
mp 817 694 694
intro 1864
intro 1865
mp 1639 694 1866
intro 1867
dne 1868
mp 817 1863 1869
refl 231
law 1871
subst 1763 5 1 1870 1872
subst 1752 234 17 1762 1873
mp 1854 694 694
intro 1875
intro 1876
mp 1856 694 1877
intro 1878
dne 1879
subst 1750 231 17 1874 1880
mp 1749 694 1881
intro 1882
gen 1883
mp 1642 1748 1884
intro 1885
dne 1886
mp 37 694 1887
intro 1888
gen 1889
mp 1589 1636 1890
intro 1891
dne 1892
intro 1893
intro 1894
gen 1895
gen 1896
intro 1897
gen 1898
mp 1540 1583 1899
mp 553 1475 1900
intro 1901
imp 1589 89
= 117 234
imp 1904 89
imp 817 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
s 1751
= 7 1911
imp 1912 89
all 1913
imp 1914 89
* 1 1911
+ 1916 5
= 117 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1915 1922
imp 1923 89
imp 1924 89
all 1925
= 225 285
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 283 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
all 1936
spec 440 5 694
spec 1937 1 1938
spec 438 117 1939
= 132 1737
imp 1941 89
imp 1736 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
spec 1945 1 694
= 132 350
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 348 1953
imp 1954 89
= 442 285
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
imp 283 1960
imp 1961 89
= 442 373
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
imp 371 1967
imp 1968 89
imp 1962 1969
imp 700 1970
all 1971
all 1972
= 165 706
imp 1974 89
all 1975
imp 1976 89
+ 711 17
= 132 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1977 1983
imp 1984 89
imp 1985 89
imp 1973 1986
imp 1987 89
imp 1988 89
imp 1955 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
spec 815 17 694
* 51 17
s 1996
= 342 1997
imp 1998 89
all 1999
imp 2000 89
* 1 1997
+ 2002 51
= 117 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2001 2008
imp 2009 89
* 164 132
s 2011
= 7 2012
imp 2013 89
all 2014
imp 2015 89
* 1 2012
+ 2017 5
= 225 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 2016 2023
imp 2024 89
* 365 132
s 2026
= 364 2027
imp 2028 89
all 2029
imp 2030 89
* 1 2027
+ 2032 362
= 225 2033
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
imp 2031 2038
imp 2039 89
imp 2025 2040
imp 483 2041
all 2042
all 2043
imp 2044 1925
imp 2045 89
imp 2046 89
imp 2010 2047
imp 2048 89
spec 1992 5 694
mp 2010 694 694
= 385 1590
imp 2052 89
all 2053
imp 2054 89
* 246 225
s 2056
= 7 2057
imp 2058 89
all 2059
imp 2060 89
* 1 2057
+ 2062 5
= 442 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2061 2068
imp 2069 89
+ 833 1
s 246
* 2072 225
s 2073
= 2071 2074
imp 2075 89
all 2076
imp 2077 89
* 1 2074
+ 2079 832
= 442 2080
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
imp 2078 2085
imp 2086 89
imp 2070 2087
imp 2055 2088
* 164 442
s 2090
= 7 2091
imp 2092 89
all 2093
imp 2094 89
* 1 2091
+ 2096 5
= 479 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2095 2102
imp 2103 89
* 365 442
s 2105
= 364 2106
imp 2107 89
all 2108
imp 2109 89
* 1 2106
+ 2111 362
= 479 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2110 2117
imp 2118 89
imp 2104 2119
imp 1671 2120
all 2121
spec 2122 5 694
spec 2089 1 2123
+ 479 1
= 2125 766
imp 2126 89
all 2127
imp 2128 89
= 385 567
imp 2130 89
all 2131
imp 2132 89
+ 567 1
= 2134 5
imp 2135 89
all 2136
imp 2137 89
= 385 5
imp 2139 89
all 2140
imp 2141 89
imp 2138 2142
imp 2133 2143
= 224 17
imp 2145 89
all 2146
imp 2147 89
= 224 5
imp 2149 89
all 2150
imp 2151 89
imp 113 2152
imp 2148 2153
all 2154
spec 130 6 694
spec 2155 442 2156
spec 2144 443 2157
mp 483 2158 694
spec 107 442 694
mp 2129 2159 2160
mp 1479 2124 2161
mp 2025 2162 694
intro 2163
intro 2164
gen 2165
gen 2166
mp 2044 694 2167
mp 1924 2168 694
intro 2169
mp 2046 2051 2170
intro 2171
mp 2049 2050 2172
intro 2173
mp 1994 1995 2174
intro 2175
mp 817 694 2176
+ 488 1
* 1483 17
s 2179
= 2178 2180
imp 2181 89
all 2182
imp 2183 89
* 1 2180
+ 2185 487
= 117 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 2184 2191
imp 2192 89
= 224 2180
imp 2194 89
all 2195
imp 2196 89
+ 2185 132
= 117 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 2197 2203
imp 2204 89
* 1598 117
s 2206
= 704 2207
imp 2208 89
all 2209
imp 2210 89
* 1 2207
+ 2212 225
= 132 2213
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
imp 2211 2218
imp 2219 89
= 7 2207
imp 2221 89
all 2222
imp 2223 89
+ 2212 5
= 132 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2224 2230
imp 2231 89
imp 2232 1750
imp 2220 2233
* 1675 132
s 2235
= 165 2236
imp 2237 89
all 2238
imp 2239 89
* 1 2236
+ 2241 17
= 225 2242
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 2240 2247
imp 2248 89
= 7 2236
imp 2250 89
all 2251
imp 2252 89
+ 2241 5
= 225 2254
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
imp 2253 2259
imp 2260 89
imp 2261 109
imp 2249 2262
all 2263
= 165 2057
imp 2265 89
all 2266
imp 2267 89
+ 2062 17
= 442 2269
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 2268 2274
imp 2275 89
imp 2070 109
imp 2276 2277
all 2278
all 2279
= 479 314
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 312 2285
imp 2286 89
= 479 326
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 325 2292
imp 2293 89
imp 2294 109
imp 2287 2295
all 2296
all 2297
all 2298
spec 339 17 694
spec 2299 5 2300
spec 2280 223 2301
spec 2264 117 2302
spec 2234 234 2303
mp 2205 2304 694
= 704 226
imp 2306 89
all 2307
imp 2308 89
+ 443 1
= 2310 443
imp 2311 89
all 2312
imp 2313 89
* 443 117
s 2315
= 7 2316
imp 2317 89
all 2318
imp 2319 89
* 1 2316
+ 2321 5
= 132 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2320 2327
imp 2328 89
+ 706 1
= 2330 2207
imp 2331 89
all 2332
imp 2333 89
+ 2212 705
= 132 2335
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 2334 2340
imp 2341 89
imp 2329 2342
imp 2314 2343
imp 1479 2041
all 2345
spec 2346 132 694
spec 2344 1 2347
spec 97 223 694
mp 2309 2348 2349
mp 1924 2350 694
mp 2193 2305 2351
mp 1904 2177 2352
intro 2353
mp 1907 1948 2354
intro 2355
mp 1947 694 2356
intro 2357
gen 2358
mp 1926 1940 2359
intro 2360
dne 2361
intro 2362
mp 466 694 694
intro 2364
intro 2365
mp 468 694 2366
intro 2367
dne 2368
mp 466 2363 2369
intro 2370
mp 450 694 694
intro 2372
intro 2373
mp 468 694 2374
intro 2375
dne 2376
mp 450 2371 2377
intro 2378
mp 469 694 694
intro 2380
intro 2381
mp 471 694 2382
intro 2383
dne 2384
mp 469 2379 2385
intro 2386
mp 357 694 694
intro 2388
intro 2389
mp 471 694 2390
intro 2391
dne 2392
mp 357 2387 2393
intro 2394
mp 472 2395 694
mp 1910 694 2396
intro 2397
gen 2398
mp 474 694 2399
intro 2400
dne 2401
mp 1903 694 2402
intro 2403
gen 2404
mp 477 694 2405
intro 2406
dne 2407
intro 2408
gen 2409
gen 2410
mp 524 1902 2411
intro 2412
imp 301 89
all 2414
* 308 1
+ 2416 5
= 2417 17
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 325 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
* 181 5
spec 429 2428 694
spec 2427 17 2429
imp 333 89
all 2431
imp 2432 89
spec 2431 1 694
= 2417 225
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 325 2439
imp 2440 89
imp 2441 333
* 164 225
s 2443
= 7 2444
imp 2445 89
all 2446
imp 2447 89
* 2444 1
+ 2449 5
= 2450 442
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 2448 2455
imp 2456 89
* 1 2444
+ 2458 5
= 442 2459
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 2448 2464
imp 2465 89
imp 2457 2466
all 2467
= 294 479
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 283 2473
imp 2474 89
= 479 285
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 283 2480
imp 2481 89
imp 2475 2482
all 2483
all 2484
spec 434 117 694
spec 2485 17 2486
spec 2468 5 2487
spec 2442 1 2488
mp 301 2489 694
mp 292 2434 2490
intro 2491
mp 2433 694 2492
intro 2493
gen 2494
mp 2415 2430 2495
intro 2496
dne 2497
gen 2498
gen 2499
gen 2500
mp 441 2413 2501
intro 2502
mp 283 694 694
intro 2504
intro 2505
mp 300 694 2506
intro 2507
dne 2508
mp 283 694 2509
mp 298 694 694
intro 2511
intro 2512
mp 300 694 2513
intro 2514
dne 2515
spec 316 1 694
= 225 1
* 308 5
+ 2519 17
= 2520 42
= 2416 313
spec 66 279 694
spec 2522 1 2523
refl 294
law 2525
subst 2521 293 284 2524 2526
= 1 2520
subst 2528 294 132 694 2526
subst 2518 294 285 2527 2529
mp 286 2517 2530
intro 2531
mp 318 694 2532
intro 2533
gen 2534
mp 297 2516 2535
intro 2536
dne 2537
mp 289 2510 2538
intro 2539
intro 2540
gen 2541
gen 2542
gen 2543
gen 2544
mp 435 2503 2545
intro 2546
= 264 164
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
imp 263 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 428 2557
all 2558
= 7 164
imp 2560 89
all 2561
imp 2562 89
+ 514 5
= 2564 0
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
imp 2563 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
ind 428
+ 58 0
= 2576 0
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
imp 417 2581
imp 2582 89
spec 2572 0 694
spec 417 1 694
mp 417 694 2585
* 181 0
+ 2587 0
= 2588 0
spec 2578 0 694
* 6 0
+ 2591 0
= 2592 1
mul0 181
law 2594
add0 2587
law 2596
subst 2593 2587 0 2595 2597
mp 2589 2590 2598
intro 2599
mp 2580 2586 2600
intro 2601
mp 2583 2584 2602
intro 2603
mp 2574 2575 2604
= 7 223
imp 2606 89
all 2607
imp 2608 89
+ 234 5
= 2610 246
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
imp 2609 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
mp 422 694 694
intro 2621
intro 2622
mp 424 694 2623
intro 2624
dne 2625
= 7 226
imp 2627 89
all 2628
imp 2629 89
+ 1737 5
= 2631 223
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2630 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
= 6 246
imp 2642 89
+ 365 1
= 2644 223
imp 2645 89
all 2646
imp 2647 89
+ 234 164
= 2649 246
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
imp 2648 2654
imp 2655 89
spec 2639 6 694
= 165 223
imp 2658 89
all 2659
imp 2660 89
imp 1131 89
+ 2072 1
= 2663 5
imp 2664 89
all 2665
imp 2666 89
imp 2662 2667
imp 2142 2668
spec 203 6 694
spec 2669 246 2670
mp 2661 2671 694
mp 2643 2672 694
mp 2648 694 2673
+ 251 6
= 2675 164
spec 2651 1 694
+ 231 164
= 2678 1
s 264
+ 231 17
s 2681
= 2682 181
refl 2680
law 2684
subst 2683 264 17 694 2685
addS 251 5
law 2687
subst 2679 2680 164 2686 2688
mp 2676 2677 2689
intro 2690
mp 2653 2674 2691
intro 2692
mp 2656 2657 2693
intro 2694
mp 2641 694 2695
intro 2696
= 413 223
imp 2698 89
all 2699
imp 2700 89
+ 234 0
= 2702 246
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2701 2707
imp 2708 89
spec 2639 0 694
spec 417 117 694
mp 2701 694 2711
* 246 181
+ 2713 0
= 2714 164
spec 2704 181 694
* 223 6
+ 2717 0
= 2718 1
+ 251 246
+ 231 223
= 2721 1
+ 64 1
+ 64 164
= 2723 2724
= 1 223
= 1 164
refl 6
law 2728
subst 2727 6 246 694 2729
refl 246
law 2731
subst 2726 246 6 2730 2732
+ 58 6
refl 2734
law 2735
subst 2725 6 246 2733 2736
subst 2722 2675 164 2689 2737
mulS 246 1
law 2739
add0 2713
law 2741
subst 2719 2713 2720 2740 2742
subst 2719 2720 164 2738 2743
mp 2715 2716 2744
intro 2745
mp 2706 2712 2746
intro 2747
mp 2709 2710 2748
intro 2749
mp 2641 694 2750
intro 2751
mp 2643 2697 2752
intro 2753
dne 2754
mp 2641 694 2755
intro 2756
gen 2757
mp 421 2626 2758
intro 2759
dne 2760
intro 2761
mp 263 694 694
intro 2763
intro 2764
mp 424 694 2765
intro 2766
dne 2767
mp 263 2762 2768
mp 2620 694 2769
intro 2770
gen 2771
mp 427 694 2772
intro 2773
dne 2774
intro 2775
gen 2776
mp 2559 2605 2777
gen 2778
mp 430 2547 2779
intro 2780
imp 102 417
spec 171 0 694
spec 2782 1 2783
spec 102 1 694
mp 102 2784 2785
gen 2786
mp 418 2781 2787
intro 2788
= 5 51
= 17 51
= 224 1997
imp 2792 89
all 2793
imp 2794 89
+ 2002 132
= 117 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 2795 2801
imp 2802 89
= 7 1997
imp 2804 89
all 2805
imp 2806 89
+ 2002 5
= 117 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2807 2813
imp 2814 89
= 117 1
imp 2815 2816
imp 2803 2817
* 51 117
s 2819
= 165 2820
imp 2821 89
all 2822
imp 2823 89
* 1 2820
+ 2825 17
= 132 2826
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 2824 2831
imp 2832 89
= 7 2820
imp 2834 89
all 2835
imp 2836 89
+ 2825 5
= 132 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2837 2843
imp 2844 89
imp 2845 109
imp 2833 2846
all 2847
= 442 314
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
imp 312 2853
imp 2854 89
= 442 326
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 325 2860
imp 2861 89
imp 2862 109
imp 2855 2863
all 2864
all 2865
all 2866
spec 339 5 694
spec 2867 1 2868
spec 337 0 2869
spec 2848 17 2870
spec 2818 51 2871
mp 397 2872 694
mp 357 2873 694
intro 2874
mp 397 694 694
intro 2876
intro 2877
mp 399 694 2878
intro 2879
dne 2880
mp 397 2875 2881
intro 2882
mp 384 694 694
intro 2884
intro 2885
mp 399 694 2886
intro 2887
dne 2888
mp 384 2883 2889
intro 2890
mp 400 694 694
intro 2892
intro 2893
mp 402 694 2894
intro 2895
dne 2896
mp 400 2891 2897
intro 2898
mp 402 694 2390
intro 2900
dne 2901
mp 357 2899 2902
intro 2903
mp 403 2904 694
mp 2791 694 2905
intro 2906
gen 2907
mp 405 694 2908
intro 2909
dne 2910
mp 2790 694 2911
intro 2912
gen 2913
mp 408 694 2914
intro 2915
dne 2916
intro 2917
gen 2918
mp 412 2789 2919
intro 2920
+ 2416 17
= 2922 225
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 312 2927
imp 2928 89
* 223 225
s 2930
= 385 2931
imp 2932 89
all 2933
imp 2934 89
* 2931 1
+ 2936 117
= 2937 442
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2935 2942
imp 2943 89
= 7 2931
imp 2945 89
all 2946
imp 2947 89
+ 2936 5
= 2949 442
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
imp 2948 2954
imp 2955 89
imp 2956 692
imp 2944 2957
* 226 442
s 2959
= 165 2960
imp 2961 89
all 2962
imp 2963 89
* 2960 1
+ 2965 17
= 2966 479
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2964 2971
imp 2972 89
= 7 2960
imp 2974 89
all 2975
imp 2976 89
+ 2965 5
= 2978 479
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2977 2983
imp 2984 89
imp 2985 109
imp 2973 2986
all 2987
= 252 567
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 250 2993
imp 2994 89
= 264 567
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
imp 263 3000
imp 3001 89
imp 3002 109
imp 2995 3003
all 3004
all 3005
spec 276 132 694
spec 3006 278 3007
spec 2988 5 3008
spec 2958 1 3009
* 1 2931
+ 3011 5
= 442 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 2948 3017
imp 3018 89
imp 3019 2956
* 2091 1
+ 3021 5
= 3022 479
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 2095 3027
imp 3028 89
imp 2104 3029
all 3030
= 567 285
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 283 3036
imp 3037 89
= 294 567
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 283 3043
imp 3044 89
imp 3038 3045
all 3046
all 3047
spec 305 132 694
spec 3048 117 3049
spec 3031 17 3050
spec 3020 5 3051
mp 321 3052 694
mp 2929 3010 3053
spec 3020 1 3051
mp 333 3055 694
mp 2441 3054 3056
intro 3057
intro 3058
gen 3059
gen 3060
gen 3061
gen 3062
gen 3063
mp 340 2921 3064
intro 3065
mp 291 694 2506
intro 3067
dne 3068
mp 283 694 3069
mp 289 694 694
intro 3071
intro 3072
mp 291 694 3073
intro 3074
dne 3075
spec 2924 1 694
= 2520 1
= 1 225
refl 132
law 3080
subst 3079 132 285 694 3081
subst 3078 285 132 3082 2527
mp 295 3077 3083
intro 3084
mp 2926 694 3085
intro 3086
gen 3087
mp 288 3076 3088
intro 3089
dne 3090
mp 298 3070 3091
intro 3092
intro 3093
gen 3094
gen 3095
gen 3096
gen 3097
mp 306 3066 3098
intro 3099
imp 236 89
all 3101
= 232 2681
+ 1 117
= 1063 3104
= 132 117
imp 3105 3106
= 1279 13
= 225 5
imp 3108 3109
all 3110
spec 46 117 694
spec 3111 17 3112
spec 3107 231 3113
+ 1751 132
= 3115 1
= 442 1
+ 1737 117
+ 1751 117
= 3118 3119
= 8 117
imp 3121 89
all 3122
imp 3123 89
imp 3124 692
imp 126 3125
spec 207 5 694
spec 3126 1 3127
= 385 226
imp 3129 89
all 3130
imp 3131 89
= 224 443
imp 3133 89
all 3134
imp 3135 89
+ 487 117
= 3137 442
+ 1737 132
= 3139 442
imp 3140 192
imp 3138 3141
imp 3136 3142
= 704 766
imp 3144 89
all 3145
imp 3146 89
+ 705 132
= 3148 479
* 443 1
+ 3150 225
= 3151 479
imp 3152 192
imp 3149 3153
imp 3147 3154
all 3155
= 2310 1590
imp 3157 89
all 3158
imp 3159 89
+ 767 225
= 3161 567
* 766 1
+ 3163 17
= 3164 567
imp 3165 192
imp 3162 3166
imp 3160 3167
all 3168
all 3169
= 224 1667
imp 3171 89
all 3172
imp 3173 89
+ 1710 117
= 3175 758
* 1590 1
+ 3177 17
= 3178 758
imp 3179 192
imp 3176 3180
imp 3174 3181
all 3182
all 3183
all 3184
= 232 985
= 235 985
imp 3187 192
imp 3186 3188
imp 230 3189
all 3190
all 3191
all 3192
all 3193
spec 244 225 694
spec 3194 132 3195
spec 3185 17 3196
spec 3170 117 3197
spec 3156 1 3198
spec 3143 5 3199
mp 3132 3200 694
mp 236 3201 694
mp 233 3202 694
mp 113 3128 3203
= 704 443
imp 3205 89
all 3206
imp 3207 89
= 3115 442
= 3118 442
imp 3210 3124
imp 3209 3211
imp 3208 3212
= 2310 766
imp 3214 89
all 3215
imp 3216 89
+ 705 225
= 3218 479
+ 3150 132
= 3220 479
imp 3221 192
imp 3219 3222
imp 3217 3223
all 3224
+ 766 1
= 3226 1590
imp 3227 89
all 3228
imp 3229 89
+ 767 442
= 3231 567
imp 3232 3166
imp 3230 3233
all 3234
all 3235
spec 3185 117 3196
spec 3236 17 3237
spec 3225 5 3238
spec 3213 1 3239
mp 230 3240 694
mp 233 3241 694
mp 236 3242 694
mp 192 3204 3243
subst 1172 5 1 3244 1174
subst 1570 1 5 3245 1574
refl 2681
law 3247
subst 3120 5 1 3246 3248
= 1 3137
refl 235
law 3251
subst 3250 235 225 694 3252
subst 3117 235 2681 3249 3253
subst 3116 225 2681 3254 694
mp 3103 3114 3255
mp 1749 694 3256
intro 3257
gen 3258
mp 3102 694 3259
intro 3260
dne 3261
mp 37 694 3262
intro 3263
gen 3264
mp 255 694 3265
intro 3266
dne 3267
intro 3268
mp 268 694 694
intro 3270
intro 3271
mp 270 694 3272
intro 3273
dne 3274
mp 268 3269 3275
intro 3276
mp 270 694 2765
intro 3278
dne 3279
mp 263 3277 3280
intro 3281
mp 271 3282 694
intro 3283
mp 256 694 694
intro 3285
intro 3286
mp 258 694 3287
intro 3288
dne 3289
mp 256 3284 3290
intro 3291
mp 250 694 694
intro 3293
intro 3294
mp 258 694 3295
intro 3296
dne 3297
mp 250 3292 3298
intro 3299
mp 259 3300 694
intro 3301
intro 3302
gen 3303
gen 3304
gen 3305
gen 3306
mp 277 3100 3307
intro 3308
s 3115
+ 3310 1
= 3311 3115
imp 3312 89
all 3313
imp 3314 89
spec 177 232 694
+ 3137 1
= 3317 3115
imp 3318 89
all 3319
imp 3320 89
= 3311 3137
imp 3322 89
all 3323
imp 3324 89
+ 2315 225
s 3326
+ 3327 1
* 443 17
+ 3329 132
= 3328 3330
imp 3331 89
all 3332
imp 3333 89
+ 3330 1
= 3335 5
imp 3336 89
all 3337
imp 3338 89
= 3328 5
imp 3340 89
all 3341
imp 3342 89
imp 3339 3343
imp 3334 3344
* 766 132
+ 3346 442
s 3347
+ 3348 1
= 3349 17
imp 3350 89
all 3351
imp 3352 89
= 3349 5
imp 3354 89
all 3355
imp 3356 89
imp 113 3357
imp 3353 3358
all 3359
s 232
spec 130 3361 694
spec 3360 235 3362
spec 3345 232 3363
+ 1751 226
+ 3365 1
= 3366 3137
imp 3367 89
all 3368
imp 3369 89
= 3311 3365
imp 3371 89
all 3372
imp 3373 89
+ 2315 443
= 3328 3375
imp 3376 89
all 3377
imp 3378 89
+ 3375 1
= 3380 5
imp 3381 89
all 3382
imp 3383 89
imp 3384 3343
imp 3379 3385
spec 3360 2721 3362
spec 3386 235 3387
+ 1751 223
+ 3389 1
= 3390 3365
imp 3391 89
all 3392
imp 3393 89
= 3311 3389
imp 3395 89
all 3396
imp 3397 89
+ 2315 226
= 3328 3399
imp 3400 89
all 3401
imp 3402 89
+ 3399 1
= 3404 5
imp 3405 89
all 3406
imp 3407 89
imp 3408 3343
imp 3403 3409
+ 231 246
spec 3360 3411 3362
spec 3410 2721 3412
= 3361 3411
= 3310 1
imp 3415 3343
spec 115 3361 694
spec 3416 3411 3417
= 1 3389
addS 231 117
law 3420
refl 3411
law 3422
subst 3419 3411 3361 3421 3423
mp 3414 3418 3424
mp 3398 3413 3425
+ 1751 1
= 3427 1751
imp 3428 89
all 3429
imp 3430 89
+ 2315 1
= 3432 2315
imp 3433 89
all 3434
imp 3435 89
= 704 5
imp 3437 89
all 3438
imp 3439 89
+ 2315 5
= 3404 3441
imp 3442 89
all 3443
imp 3444 89
imp 3440 3445
imp 3436 3446
+ 3346 1
= 3448 3346
imp 3449 89
all 3450
imp 3451 89
+ 3346 17
+ 3453 1
+ 3346 5
= 3454 3455
imp 3456 89
all 3457
imp 3458 89
imp 113 3459
imp 3452 3460
all 3461
* 1590 225
+ 3463 1
= 3464 117
imp 3465 89
all 3466
imp 3467 89
+ 3463 17
+ 3469 1
= 3470 140
imp 3471 89
all 3472
imp 3473 89
imp 113 3474
imp 3468 3475
all 3476
all 3477
spec 149 231 694
spec 3478 231 3479
spec 3462 246 3480
spec 3447 223 3481
spec 97 231 694
mp 3431 3482 3483
mp 230 3484 694
mp 3394 3426 3485
mp 3374 3388 3486
+ 487 1
= 3488 3137
imp 3489 89
all 3490
imp 3491 89
= 3366 487
imp 3493 89
all 3494
imp 3495 89
= 3380 3329
imp 3497 89
all 3498
imp 3499 89
+ 3329 1
= 3501 5
imp 3502 89
all 3503
imp 3504 89
imp 3505 3384
imp 3500 3506
+ 3346 766
+ 3508 1
= 3509 17
imp 3510 89
all 3511
imp 3512 89
= 3509 5
imp 3514 89
all 3515
imp 3516 89
imp 113 3517
imp 3513 3518
all 3519
spec 130 2721 694
spec 3520 234 3521
spec 3507 235 3522
* 226 164
+ 3524 1
= 3525 487
imp 3526 89
all 3527
imp 3528 89
= 3366 3524
imp 3530 89
all 3531
imp 3532 89
* 443 246
= 3380 3534
imp 3535 89
all 3536
imp 3537 89
+ 3534 1
= 3539 5
imp 3540 89
all 3541
imp 3542 89
imp 3543 3384
imp 3538 3544
spec 3520 2717 3521
spec 3545 234 3546
= 2721 2717
= 3365 1
imp 3549 3384
spec 115 2721 694
spec 3550 2717 3551
= 1 3524
mulS 223 5
law 3554
refl 2717
law 3556
subst 3553 2717 2721 3555 3557
mp 3548 3552 3558
mp 3533 3547 3559
= 3539 705
imp 3561 89
all 3562
imp 3563 89
imp 2142 3564
imp 2314 3565
= 3226 766
imp 3567 89
all 3568
imp 3569 89
* 766 17
+ 3571 1
= 3572 767
imp 3573 89
all 3574
imp 3575 89
imp 113 3576
imp 3570 3577
all 3578
+ 1590 1
= 3580 117
imp 3581 89
all 3582
imp 3583 89
* 1590 17
+ 3585 1
= 3586 153
imp 3587 89
all 3588
imp 3589 89
imp 113 3590
imp 3584 3591
all 3592
all 3593
spec 162 223 694
spec 3594 223 3595
spec 3579 6 3596
spec 3566 1 3597
mp 2309 3598 2349
mp 200 3599 694
mp 3529 3560 3600
mp 3496 3523 3601
= 235 235
spec 3490 17 694
mp 3603 3604 3252
intro 3605
mp 3492 3602 3606
mp 3370 3487 3607
mp 3325 3364 3608
= 235 232
= 3137 1
imp 3611 3339
spec 115 235 694
spec 3612 232 3613
= 1 3115
refl 232
law 3616
subst 3615 232 225 694 3617
subst 3611 225 232 3618 694
mp 3610 3614 3619
mp 3321 3609 3620
mp 3315 3316 3621
intro 3622
imp 192 89
spec 221 1 694
spec 220 5 3625
mp 3624 3626 694
mp 200 3623 3627
intro 3628
dne 3629
intro 3630
intro 3631
intro 3632
gen 3633
gen 3634
gen 3635
gen 3636
gen 3637
gen 3638
mp 245 3309 3639
intro 3640
imp 1570 89
spec 203 1 694
spec 202 5 3643
imp 126 89
imp 3645 3124
spec 194 5 694
spec 3646 1 3647
mp 188 3648 694
mp 192 3644 3649
imp 692 126
spec 115 5 694
spec 3651 1 3652
subst 1570 1 5 694 1574
mp 109 3653 3654
mp 113 694 3655
intro 3656
mp 3642 3650 3657
intro 3658
gen 3659
gen 3660
mp 222 3641 3661
intro 3662
spec 92 5 694
subst 608 5 1 694 3664
intro 3665
gen 3666
gen 3667
mp 215 3663 3668
intro 3669
= 165 17
imp 3671 89
all 3672
imp 3673 89
spec 177 5 694
= 385 17
imp 3676 89
all 3677
imp 3678 89
imp 113 2142
imp 3679 3680
spec 2155 1 2156
spec 3681 5 3682
imp 692 89
imp 3684 2142
imp 126 3685
spec 203 5 694
spec 3686 1 3687
mp 113 3688 694
mp 196 3689 694
mp 200 3683 3690
mp 192 3691 694
mp 3674 3675 3692
intro 3693
dne 3694
intro 3695
intro 3696
gen 3697
gen 3698
mp 208 3670 3699
intro 3700
spec 186 1 694
mp 180 3702 694
= 224 117
imp 3704 89
all 3705
imp 3706 89
spec 3705 1 694
+ 223 5
= 3709 1
= 1 138
refl 140
law 3712
subst 3711 140 17 694 3713
subst 1753 17 140 3714 1761
= 3709 133
subst 1172 5 181 694 1174
+ 51 3104
+ 117 181
+ 132 6
= 1 3720
= 3720 1
+ 132 1107
= 3723 1
+ 51 1230
= 3725 413
spec 1064 1 1065
refl 1267
law 3728
subst 3726 118 3104 3727 3729
spec 1120 1 1127
subst 3724 1267 3718 3730 3731
= 3720 133
= 6 1
+ 1 51
spec 15 1 694
spec 14 51 3736
= 1 1132
= 1132 1
+ 1 0
s 3740
= 1140 181
add0 1
law 3743
refl 3741
law 3745
subst 3742 3740 1 3744 3746
addS 1 0
law 3748
subst 3739 3741 181 3747 3749
refl 3735
law 3751
subst 3738 3735 181 3750 3752
subst 3734 3735 413 3737 3753
refl 3719
law 3755
subst 3733 181 413 3754 3756
subst 3722 1266 3718 3732 3757
subst 3721 3719 3718 3758 3756
+ 1046 1
+ 1264 5
= 3761 1
+ 1264 1
= 3763 1119
+ 1107 1
+ 51 8
= 3765 3766
all 3767
spec 23 51 694
spec 3768 117 3769
spec 3764 1 3770
subst 3762 1267 3718 3730 3771
= 3709 13
= 223 1
= 1 1060
= 1060 1
+ 117 0
s 3777
+ 132 0
s 3779
= 3780 181
add0 117
law 3782
refl 3778
law 3784
subst 3781 3777 117 3783 3785
addS 117 0
law 3787
subst 3776 3778 246 3786 3788
refl 1058
law 3790
subst 3775 1058 246 3789 3791
subst 3774 1058 1046 1066 3792
refl 385
law 3794
subst 3773 246 1046 3793 3795
subst 3710 3760 3718 3772 3796
subst 3710 3718 3719 3759 3797
subst 3716 181 5 3717 3798
subst 3710 140 17 3715 3799
mp 3676 3708 3800
intro 3801
mp 3707 694 3802
intro 3803
gen 3804
mp 184 3703 3805
intro 3806
dne 3807
mp 3679 694 3808
intro 3809
= 117 118
subst 1570 1 0 694 1574
= 1 3777
refl 859
law 3814
subst 3813 859 17 861 3815
subst 3811 0 1 3812 3816
subst 2816 25 5 694 3817
mp 37 694 3818
intro 3819
dne 3820
mp 3679 694 3821
intro 3822
mp 180 3810 3823
intro 3824
dne 3825
mp 3679 694 3826
intro 3827
gen 3828
mp 112 694 3829
intro 3830
dne 3831
intro 3832
intro 3833
gen 3834
gen 3835
mp 204 3701 3836
intro 3837
imp 200 89
= 8 164
imp 3840 89
all 3841
imp 3842 89
imp 3839 3843
all 3844
imp 194 3845
all 3846
imp 102 89
= 8 0
imp 3849 89
all 3850
imp 3851 89
imp 3848 3852
all 3853
ind 194
mp 102 694 2785
intro 3856
dne 3857
intro 3858
gen 3859
mp 3854 3855 3860
= 25 246
imp 3862 89
all 3863
imp 3864 89
= 8 223
imp 3866 89
all 3867
imp 3868 89
spec 171 1 694
spec 170 17 3870
= 133 5
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
= 8 132
imp 3877 89
all 3878
imp 3879 89
imp 3876 3880
spec 3881 1 694
= 224 6
imp 3883 89
all 3884
imp 3885 89
imp 3875 3886
spec 171 17 694
spec 3887 1 3888
mp 126 3889 694
subst 2152 181 5 3717 3890
mp 3679 694 3891
intro 3892
mp 3645 3882 3893
mp 3124 3871 3894
subst 3869 181 5 3717 3895
mp 3865 694 3896
intro 3897
gen 3898
mp 184 3703 3899
intro 3900
dne 3901
mp 3843 694 3902
intro 3903
= 8 246
imp 3905 89
all 3906
imp 3907 89
spec 102 6 694
subst 3908 0 1 3812 3909
mp 3843 694 3910
intro 3911
mp 180 3904 3912
intro 3913
dne 3914
intro 3915
gen 3916
intro 3917
gen 3918
mp 3847 3861 3919
mp 195 3838 3920
intro 3921
= 181 0
imp 3923 89
= 6 181
imp 3925 89
all 3926
imp 3927 89
imp 3924 3928
imp 186 3929
all 3930
= 0 0
imp 3932 89
= 0 181
imp 3934 89
all 3935
imp 3936 89
imp 3933 3937
ind 186
refl 0
law 3940
mp 3932 694 3941
intro 3942
dne 3943
intro 3944
mp 3938 3939 3945
= 181 181
spec 3926 1 694
refl 181
law 3949
mp 3947 3948 3950
intro 3951
intro 3952
intro 3953
gen 3954
mp 3931 3946 3955
mp 187 3922 3956
intro 3957
nz 1
law 3959
+ 5 181
= 3961 1139
+ 1 6
= 3963 3740
= 6 0
imp 3964 3965
+ 1 164
= 3967 13
= 164 5
imp 3968 3969
all 3970
spec 46 181 694
spec 3971 0 3972
spec 3966 5 3973
+ 17 6
= 3975 1
+ 164 5
= 3977 1
= 1 859
refl 1139
law 3980
subst 3979 1139 5 1144 3981
subst 3978 5 1139 3982 694
+ 51 13
= 1 3977
+ 1109 5
= 3986 1
+ 51 18
= 3988 413
spec 1133 1 1134
refl 3766
law 3991
subst 3989 8 13 3990 3992
+ 1109 1
= 3994 1049
spec 3768 5 3769
spec 3995 1 3996
subst 3987 3766 3984 3993 3997
= 3977 13
refl 7
law 4000
subst 3999 6 1107 1154 4001
subst 3978 3765 3984 3998 4002
subst 3985 7 3984 4003 4001
+ 5 413
+ 17 1107
= 4006 1
spec 1050 1 1056
subst 4007 3766 3984 3993 4008
= 3975 25
refl 3961
law 4011
subst 4010 181 413 3754 4012
subst 3976 4005 3984 4009 4013
subst 3976 3984 7 4004 4014
subst 3976 7 1139 3983 4015
mp 3962 3974 4016
mp 3923 3960 4017
mp 89 694 4018
intro 4019
gen 4020
mp 175 694 4021
intro 4022
dne 4023
intro 4024
gen 4025
mp 178 3958 4026
intro 4027
= 385 164
imp 4029 89
all 4030
imp 4031 89
spec 4030 1 694
+ 246 5
= 4034 181
= 1 140
refl 25
law 4037
subst 4036 25 5 694 4038
subst 1172 5 25 4039 1174
= 4034 1
+ 51 42
s 25
= 1 1035
= 1035 1
+ 42 51
= 1042 1
+ 1 1109
= 4005 3766
spec 34 1 694
spec 33 51 4050
spec 4049 17 4051
+ 1 1136
= 1059 8
= 118 3104
spec 15 17 694
spec 4055 51 4056
refl 4053
law 4058
subst 4054 1136 1109 4057 4059
+ 1038 1
= 4061 1052
spec 23 1 694
spec 22 17 4063
spec 4062 51 4064
subst 4047 4053 4048 4060 4065
subst 4047 4048 4042 4052 4066
s 42
= 1 1042
+ 42 0
s 4070
= 1084 181
add0 42
law 4073
refl 4071
law 4075
subst 4072 4070 42 4074 4076
addS 42 0
law 4078
subst 4047 4071 4068 4077 4079
refl 4046
law 4081
subst 4069 4046 4068 4080 4082
= 1035 181
spec 4055 1 4056
refl 4043
law 4086
subst 4084 25 42 4085 4087
subst 4045 4068 4046 4083 4088
subst 4045 4046 4042 4067 4089
subst 4044 4043 4042 4090 4087
+ 1046 5
= 4092 1
= 1112 413
refl 1049
law 4095
subst 4094 25 42 4085 4096
= 3760 1267
spec 3768 17 3769
spec 4098 1 4099
subst 4093 1049 4042 4097 4100
= 4034 13
= 246 1
= 1 1058
= 1058 1
= 3778 181
refl 1141
law 4107
subst 4106 859 17 861 4108
addS 17 0
law 4110
subst 4105 1141 164 4109 4111
refl 1136
law 4113
subst 4104 1136 164 4112 4114
subst 4103 1136 1109 4057 4115
refl 165
law 4117
subst 4102 164 1109 4116 4118
subst 4041 3994 4042 4101 4119
subst 4041 4042 4043 4091 4120
subst 4035 25 5 4040 4121
mp 166 4033 4122
intro 4123
mp 4032 694 4124
intro 4125
gen 4126
mp 112 694 4127
intro 4128
dne 4129
intro 4130
gen 4131
gen 4132
mp 172 4028 4133
intro 4134
* 225 117
+ 4136 1
= 4137 151
imp 4138 89
all 4139
imp 4140 89
* 442 132
+ 4142 1
= 4143 4136
imp 4144 89
all 4145
imp 4146 89
+ 1206 1162
+ 4136 4148
= 4149 151
spec 4145 4148 694
* 17 132
+ 4152 64
+ 4142 4153
= 4154 1219
+ 225 5
+ 442 17
= 1 4157
refl 4156
law 4159
subst 4158 4156 132 694 4160
subst 3079 132 4156 4161 3081
* 4157 5
+ 4152 4163
+ 4142 4164
* 4157 1
= 4165 4166
= 1 1230
refl 118
law 4169
subst 4168 118 17 694 4170
subst 1753 17 118 4171 1761
= 4165 1
* 117 225
+ 1206 4174
+ 1210 4175
+ 64 4176
* 4156 118
* 4157 1230
= 1 4179
= 4179 1
+ 5 225
* 4182 3104
+ 17 442
+ 5 132
* 4184 4185
= 4186 1
+ 64 1206
+ 1210 4174
+ 4188 4189
+ 1439 4152
* 5 442
* 132 442
+ 4192 4193
+ 4191 4194
= 4195 1
+ 1206 4189
+ 64 4197
+ 4152 4194
+ 1439 4199
+ 1439 1
= 4200 4201
+ 4192 1
+ 4152 4203
+ 4152 1
+ 4192 4205
= 4204 4206
+ 4174 8
+ 4174 1
+ 5 4209
= 4208 4210
all 4211
spec 34 1206 694
spec 4212 1210 4213
spec 4207 4174 4214
refl 4198
law 4216
subst 4202 4197 4176 4215 4217
+ 4191 1
+ 1439 4205
= 4219 4220
* 17 117
+ 4222 5
+ 4223 1
+ 4222 8
= 4224 4225
all 4226
spec 23 64 694
spec 4227 1206 4228
spec 4221 4189 4229
subst 4196 4198 4177 4218 4230
* 5 3104
* 225 3104
+ 4232 4233
* 17 4185
* 442 4185
+ 4235 4236
= 4237 1
+ 4188 4233
+ 4191 4236
= 4240 4219
= 4236 1
+ 1167 4136
* 442 5
+ 4244 4142
= 4245 1
+ 1210 4136
+ 4192 4142
= 4248 4203
* 1 442
= 1378 4250
spec 66 225 694
spec 4251 117 4252
refl 4247
law 4254
subst 4249 4136 4174 4253 4255
+ 1 4142
= 4245 4257
spec 4251 1 4252
refl 4243
law 4260
subst 4258 1167 1210 4259 4261
subst 4246 4247 4189 4256 4262
* 442 8
+ 4244 1378
= 4264 4265
* 479 8
* 479 5
* 479 1
+ 4268 4269
= 4267 4270
all 4271
spec 74 225 694
spec 4272 1 4273
spec 4266 117 4274
subst 4242 4243 4189 4263 4275
refl 4239
law 4277
subst 4241 4233 4189 4276 4278
+ 1 4236
= 4237 4280
= 4235 1
+ 59 1206
+ 69 4152
+ 1 4152
= 4284 4285
= 70 1179
spec 66 5 694
spec 4287 1 4288
refl 4283
law 4290
subst 4286 59 64 4289 4291
* 117 8
+ 153 554
= 4293 4294
all 4295
spec 74 5 694
spec 4296 1 4297
spec 72 117 4298
subst 4282 4283 4188 4292 4299
refl 4234
law 4301
subst 4281 4232 4188 4300 4302
subst 4238 4239 4190 4279 4303
* 4184 1
+ 70 1378
= 4305 4306
* 140 1
+ 554 59
= 4308 4309
all 4310
spec 80 5 694
spec 4311 225 4312
spec 4307 3104 4313
subst 4187 4234 4190 4304 4314
subst 4187 4190 4177 4231 4315
* 4182 118
* 4184 1230
= 4318 4305
refl 4317
law 4320
subst 4319 118 3104 3727 4321
* 1 1230
= 4179 4323
+ 442 1
+ 1 442
= 4325 4326
spec 15 225 694
spec 4327 5 4328
refl 4178
law 4330
subst 4324 4156 4182 4329 4331
subst 4181 4317 4183 4322 4332
subst 4181 4183 4177 4316 4333
subst 4180 4178 4177 4334 4331
+ 1210 1206
+ 64 4336
+ 4174 4337
+ 4192 4152
+ 1439 4339
+ 4193 4340
= 4341 1
+ 4174 4336
+ 64 4343
+ 4193 4339
+ 1439 4345
= 4346 4201
= 4345 1
+ 4174 1206
+ 1210 4349
+ 4193 4152
+ 4192 4351
= 4352 4203
+ 4193 1
+ 1 4193
= 4354 4355
spec 15 4174 694
spec 4356 1206 4357
refl 4350
law 4359
subst 4353 4349 4175 4358 4360
+ 4193 4203
+ 4192 4354
= 4362 4363
* 225 479
+ 4365 8
+ 4365 1
+ 5 4367
= 4366 4368
all 4369
spec 34 4174 694
spec 4370 1210 4371
spec 4364 1206 4372
subst 4348 4350 4176 4361 4373
refl 4344
law 4375
subst 4347 4343 4176 4374 4376
+ 4193 4201
+ 1439 4354
= 4378 4379
spec 4370 64 4371
spec 4380 4336 4381
subst 4342 4344 4177 4377 4382
* 4156 1
+ 1206 4384
+ 4174 4385
+ 4193 4164
= 4387 4354
= 4164 1
+ 64 1210
+ 1206 4390
+ 1439 4192
+ 4152 4392
= 4393 1
+ 1206 1210
+ 64 4395
+ 4152 4192
+ 1439 4397
= 4398 4201
= 4205 4285
spec 15 1206 694
spec 4400 1210 4401
refl 4396
law 4403
subst 4399 4395 4336 4402 4404
+ 4152 4201
= 4406 4220
spec 4212 64 4213
spec 4407 1210 4408
subst 4394 4396 4337 4405 4409
= 4164 4205
= 4163 1
* 4182 1
* 4184 5
= 4414 1
+ 59 1167
+ 69 4244
= 4417 1
+ 64 1167
+ 1439 4244
= 4420 4201
refl 4419
law 4422
subst 4421 1167 1210 4259 4423
+ 1 4244
= 4417 4425
refl 4416
law 4427
subst 4426 59 64 4289 4428
subst 4418 4419 4390 4424 4429
spec 4307 1 4313
subst 4415 4416 4390 4430 4431
= 4163 64
refl 4384
law 4434
subst 4433 4156 4182 4329 4435
subst 4412 4413 4390 4432 4436
refl 4385
law 4438
subst 4411 4384 4390 4437 4439
subst 4389 4391 4337 4410 4440
refl 4386
law 4442
subst 4388 4385 4337 4441 4443
+ 1 4164
= 4165 4445
+ 4136 4385
refl 4447
law 4448
subst 4446 4136 4174 4253 4449
subst 4173 4386 4338 4444 4450
subst 4173 4338 4177 4383 4451
subst 4173 4177 4178 4335 4452
subst 4167 118 17 4172 4453
subst 4155 4156 132 4162 4454
mp 4150 4151 4455
intro 4456
mp 4147 694 4457
intro 4458
gen 4459
mp 121 694 4460
intro 4461
dne 4462
mp 4141 694 4463
intro 4464
gen 4465
mp 136 694 4466
intro 4467
dne 4468
intro 4469
intro 4470
gen 4471
gen 4472
gen 4473
gen 4474
mp 163 4135 4475
intro 4476
+ 1021 1
= 4478 138
imp 4479 89
all 4480
imp 4481 89
+ 576 1
= 4483 1021
imp 4484 89
all 4485
imp 4486 89
+ 1021 8
= 4488 138
spec 4485 8 694
+ 576 18
= 4491 3104
+ 4157 1
= 4491 4493
= 4491 1
+ 5 1188
+ 1 4496
+ 4156 118
+ 4157 1230
= 1 4499
= 4499 1
+ 4182 3104
+ 4184 4185
= 4503 1
+ 1 1188
+ 5 4505
spec 1054 1 1055
spec 32 1188 4507
+ 225 3104
+ 5 4509
+ 442 4185
+ 17 4511
= 4512 25
= 4511 1
+ 1 1021
+ 5 576
= 4516 8
spec 4327 117 4328
refl 4515
law 4519
subst 4517 1021 1188 4518 4520
+ 442 8
+ 5 4325
= 4522 4523
+ 479 8
+ 5 2125
= 4525 4526
all 4527
spec 34 225 694
spec 4528 1 4529
spec 4524 117 4530
subst 4514 4515 4505 4521 4531
refl 4510
law 4533
subst 4513 4509 4505 4532 4534
+ 4184 1
+ 17 4325
= 4536 4537
spec 1075 225 1076
spec 4538 3104 4539
subst 4504 4510 4506 4535 4540
subst 4504 4506 4497 4508 4541
+ 4182 118
+ 4184 1230
= 4544 4536
refl 4543
law 4546
subst 4545 118 3104 3727 4547
+ 1 1230
= 4499 4549
refl 4498
law 4551
subst 4550 4156 4182 4329 4552
subst 4501 4543 4502 4548 4553
subst 4501 4502 4497 4542 4554
subst 4500 4498 4497 4555 4552
+ 1188 13
+ 132 442
+ 5 17
+ 4558 4559
= 4560 1
+ 1 4182
+ 117 4562
+ 5 4184
+ 132 4564
= 4565 1
+ 117 4182
+ 1 4567
+ 132 4184
+ 5 4569
= 4570 8
+ 132 25
= 4572 1071
spec 1125 5 1126
spec 4573 225 4574
refl 4568
law 4576
subst 4571 4567 4496 4575 4577
spec 1125 1 1126
spec 1271 4182 4579
subst 4566 4568 4497 4578 4580
+ 225 13
+ 117 4582
+ 442 4559
+ 132 4584
= 4585 133
= 4584 1
+ 1 4156
+ 5 4157
= 4589 8
refl 4588
law 4591
subst 4590 4156 4182 4329 4592
spec 4524 5 4530
subst 4587 4588 4562 4593 4594
refl 4583
law 4596
subst 4586 4582 4562 4595 4597
+ 4558 1
+ 132 4325
= 4599 4600
+ 4156 1
= 4602 1121
all 4603
spec 23 117 694
spec 4604 225 4605
spec 4601 13 4606
subst 4561 4583 4563 4598 4607
subst 4561 4563 4497 4581 4608
+ 1188 8
+ 4558 18
= 4611 4599
refl 4610
law 4613
subst 4612 8 13 3990 4614
+ 1 18
= 4491 4616
refl 4488
law 4618
subst 4617 1021 1188 4518 4619
subst 4495 4610 4557 4615 4620
subst 4495 4557 4497 4609 4621
subst 4495 4497 4498 4556 4622
subst 4494 118 17 4172 4623
subst 4492 4156 132 4162 4624
mp 4489 4490 4625
intro 4626
mp 4487 694 4627
intro 4628
gen 4629
mp 121 694 4630
intro 4631
dne 4632
mp 4482 694 4633
intro 4634
gen 4635
mp 136 694 4636
intro 4637
dne 4638
intro 4639
intro 4640
gen 4641
gen 4642
gen 4643
gen 4644
mp 150 4477 4645
intro 4646
= 133 17
imp 4648 89
all 4649
imp 4650 89
= 1122 117
imp 4652 89
all 4653
imp 4654 89
= 1269 17
spec 4653 8 694
+ 225 18
= 4658 1
= 4658 13
= 1 132
+ 225 17
= 1 4662
refl 1230
law 4664
subst 4663 1230 117 694 4665
refl 117
law 4667
subst 4661 117 1230 4666 4668
+ 1 4185
+ 4662 5
= 1 4671
= 4671 1
+ 4185 1
+ 17 225
+ 4675 5
= 4676 1
+ 5 1063
spec 32 132 4507
+ 17 4156
= 4680 25
spec 1280 1 1281
refl 1270
law 4683
subst 4681 133 1063 4682 4684
+ 4675 1
+ 17 1122
= 4686 4687
spec 1075 132 1076
spec 4688 1 4689
subst 4677 1270 4678 4685 4690
subst 4677 4678 4670 4679 4691
= 4671 13
spec 1280 5 1281
refl 1289
law 4695
subst 4693 1230 4185 4694 4696
subst 4673 4674 4670 4692 4697
subst 4672 1289 4670 4698 4696
+ 132 13
+ 225 4559
= 4701 1
+ 5 4662
= 4703 8
refl 4549
law 4705
subst 4704 1230 4185 4694 4706
all 4524
spec 34 132 694
spec 4708 1 4709
spec 1124 5 4710
subst 4702 4549 4670 4707 4711
= 4658 1122
refl 1269
law 4714
subst 4713 8 13 3990 4715
subst 4659 4700 4670 4712 4716
subst 4659 4670 1289 4699 4717
subst 4660 1230 117 4669 4718
subst 4659 118 17 4172 4719
mp 4656 4657 4720
intro 4721
mp 4655 694 4722
intro 4723
gen 4724
mp 121 694 4725
intro 4726
dne 4727
mp 4651 694 4728
intro 4729
gen 4730
mp 121 694 4731
intro 4732
dne 4733
intro 4734
intro 4735
gen 4736
gen 4737
gen 4738
mp 131 4647 4739
intro 4740
= 1139 1
spec 111 0 694
= 859 1
subst 4744 5 1 694 1144
mp 4742 4743 4745
intro 4746
intro 4747
gen 4748
gen 4749
mp 116 4741 4750
intro 4751
= 3735 181
spec 105 51 694
= 1 6
subst 4755 181 413 3754 3950
subst 3739 413 181 4756 3737
mp 4753 4754 4757
intro 4758
gen 4759
mp 108 4752 4760
intro 4761
spec 100 1 694
spec 3 1 694
mp 3 4763 4764
intro 4765
gen 4766
mp 103 4762 4767
intro 4768
= 3740 1
spec 95 0 694
mp 4770 4771 3744
intro 4772
gen 4773
mp 98 4769 4774
intro 4775
spec 90 51 694
mp 53 4777 1348
intro 4778
gen 4779
mp 93 4776 4780
intro 4781
* 69 181
* 5 181
* 17 4784
= 4783 4785
imp 84 4786
all 4787
* 59 0
* 1 0
* 5 4790
= 4789 4791
ind 84
* 69 0
= 4794 1
= 0 1
* 5 0
* 17 0
= 4798 70
= 1 4797
mul0 1
law 4801
refl 4790
law 4803
subst 4800 4790 0 4802 4804
refl 4797
law 4806
subst 4799 0 4790 4805 4807
= 1 4798
mul0 5
law 4810
subst 4809 4797 0 4811 4807
subst 4796 4797 4791 4808 4812
mul0 59
law 4814
subst 4795 0 4791 4813 4815
mp 4792 4793 4816
* 1431 6
= 4818 1
+ 82 69
* 1431 5
+ 4821 1431
= 4822 1
+ 83 69
* 117 69
+ 4825 1431
= 4826 1
+ 59 5
* 17 4828
+ 69 17
* 117 4830
= 4831 554
* 17 6
= 1 4833
mulS 5 1
law 4835
refl 4784
law 4837
subst 4834 4784 4828 4836 4838
refl 4829
law 4840
subst 4832 4828 4784 4839 4841
= 1 4831
+ 69 1
* 117 4844
+ 4825 554
= 4845 4846
* 132 8
+ 1443 1162
= 4848 4849
all 4850
spec 74 17 694
spec 4851 59 4852
spec 4847 5 4853
subst 4843 4829 4824 4854 4841
subst 4827 4829 4785 4842 4855
+ 1 1431
= 4822 4857
refl 4820
law 4859
subst 4858 82 83 694 4860
subst 4823 4824 4785 4856 4861
mulS 69 1
law 4863
subst 4819 4820 4785 4862 4864
intro 4865
gen 4866
mp 4788 4817 4867
gen 4868
gen 4869
mp 87 4782 4870
intro 4871
+ 117 17
* 4873 5
= 4874 1
* 1 18
* 5 4873
= 4877 1
+ 1179 64
+ 1206 1439
= 4880 1
+ 70 64
+ 153 1439
+ 153 1
= 4883 4884
spec 66 1 694
spec 65 5 4886
refl 4882
law 4888
subst 4885 64 59 4887 4889
+ 1 1439
= 4880 4891
spec 65 17 4886
refl 4879
law 4894
subst 4892 1179 70 4893 4895
subst 4881 4882 77 4890 4896
spec 1339 5 1341
subst 4878 4879 77 4897 4898
* 4873 1
* 1 4873
= 4900 4901
spec 66 18 694
spec 4902 1 4903
subst 4875 4876 77 4899 4904
gen 4905
gen 4906
gen 4907
mp 81 4872 4908
intro 4909
* 17 3961
* 17 181
+ 69 4912
= 4911 4913
imp 72 4914
all 4915
* 5 3740
+ 59 4797
= 4917 4918
ind 72
* 17 1139
= 4921 1
= 69 1
+ 59 0
+ 69 0
= 4925 4844
refl 4924
law 4927
subst 4926 0 4797 4812 4928
= 1 4925
add0 59
law 4931
subst 4930 4924 59 4932 4928
subst 4923 4924 4918 4929 4933
= 4921 70
refl 4917
law 4936
subst 4935 3740 1 3744 4937
subst 4922 59 4918 4934 4938
mp 4919 4920 4939
* 117 3975
= 4941 1
* 17 9
s 18
* 117 4944
= 4945 1
+ 68 17
* 117 18
+ 4948 117
= 4949 1
+ 71 17
+ 1431 153
+ 4952 117
= 4953 1
+ 70 17
+ 69 4955
+ 153 117
+ 1431 4957
+ 1431 1
= 4958 4959
* 117 6
= 1 4961
mulS 17 1
law 4963
refl 4912
law 4965
subst 4962 4912 4955 4964 4966
refl 4956
law 4968
subst 4960 4955 4912 4967 4969
+ 4952 1
+ 1431 4884
= 4971 4972
* 132 117
+ 4974 5
+ 4975 1
+ 4974 8
= 4976 4977
all 4978
spec 23 69 694
spec 4979 70 4980
spec 4973 17 4981
subst 4954 4956 4913 4970 4982
= 4949 3104
refl 4947
law 4985
subst 4984 68 71 694 4986
subst 4950 4951 4913 4983 4987
mulS 17 8
law 4989
subst 4946 4947 4913 4988 4990
= 4941 554
addS 5 1
law 4993
refl 4911
law 4995
subst 4992 3961 9 4994 4996
subst 4942 4943 4913 4991 4997
intro 4998
gen 4999
mp 4916 4940 5000
gen 5001
gen 5002
mp 75 4910 5003
intro 5004
= 4784 2428
imp 65 5006
all 5007
= 4790 48
ind 65
= 4797 1
* 0 5
= 1 5012
spec 49 1 694
refl 48
law 5015
subst 5013 48 0 5014 5016
subst 5011 0 48 5017 4802
mp 5009 5010 5018
= 4833 1
= 4830 1
+ 64 5
* 6 17
= 1 5023
spec 62 1 694
spec 61 5 5025
refl 2428
law 5027
subst 5024 2428 5022 5026 5028
= 4830 42
refl 4828
law 5031
subst 5030 59 64 694 5032
subst 5021 5022 2428 5029 5033
subst 5020 4828 2428 5034 4836
intro 5035
gen 5036
mp 5008 5019 5037
gen 5038
mp 67 5005 5039
intro 5040
* 6 181
+ 4784 181
= 5042 5043
imp 61 5044
all 5045
+ 4790 0
= 2587 5047
ind 61
= 2591 1
+ 4797 0
= 1 5051
add0 4790
law 5053
refl 5047
law 5055
subst 5052 5047 4790 5054 5056
subst 4796 4790 5047 5057 4805
subst 5050 0 5047 5058 2595
mp 5048 5049 5059
* 164 6
= 5061 1
+ 362 164
= 5063 1
+ 60 6
+ 69 5
+ 5066 164
= 5067 1
+ 60 5
s 5069
+ 5066 17
s 5071
= 5072 1
+ 4828 1
s 5074
+ 4830 5
s 5076
= 5077 1
+ 4828 181
+ 4830 6
= 5080 3963
refl 5079
law 5082
subst 5081 4828 4784 4839 5083
= 1 5080
addS 4828 1
law 5086
subst 5085 5079 5075 5087 5083
subst 5078 5079 5043 5084 5088
= 5072 181
+ 5066 1
+ 4844 5
= 5091 5092
+ 1431 5
+ 5094 1
+ 4959 5
= 5095 5096
all 5097
spec 29 59 694
spec 5098 1 5099
spec 5093 5 5100
refl 5070
law 5102
subst 5090 5069 5074 5101 5103
subst 5073 5075 5043 5089 5104
addS 60 5
law 5106
subst 5068 5070 5043 5105 5107
= 5063 3967
subst 5109 58 60 694 2736
subst 5064 5065 5043 5108 5110
mulS 6 1
law 5112
subst 5062 2734 5043 5111 5113
intro 5114
gen 5115
mp 5046 5060 5116
gen 5117
mp 63 5041 5118
intro 5119
* 51 181
= 5121 181
imp 56 5122
all 5123
* 51 0
= 5125 0
ind 56
mul0 51
law 5128
mp 5126 5127 5129
* 51 6
= 5131 1
+ 55 51
+ 343 51
= 5134 1
+ 55 0
s 5136
+ 343 0
s 5138
= 5139 1
s 55
= 344 181
refl 5141
law 5143
subst 5142 55 1 694 5144
= 5139 181
add0 55
law 5147
refl 5137
law 5149
subst 5146 5136 55 5148 5150
subst 5140 5141 181 5145 5151
addS 55 0
law 5153
subst 5135 5137 181 5152 5154
mulS 51 1
law 5156
subst 5132 5133 181 5155 5157
intro 5158
gen 5159
mp 5124 5130 5160
mp 57 5120 5161
intro 5162
= 1330 1
+ 4790 1
+ 4797 5
= 5166 1
= 5166 13
refl 5165
law 5169
subst 5168 4790 0 4802 5170
subst 5167 2 1 4764 5171
mulS 1 0
law 5173
subst 5164 5165 1 5172 5174
gen 5175
mp 54 5163 5176
intro 5177
* 0 181
= 5179 0
imp 49 5180
all 5181
* 0 0
= 5183 0
ind 49
mul0 0
law 5186
mp 5184 5185 5187
* 0 6
= 5189 1
+ 48 0
+ 5012 0
= 5192 1
add0 48
law 5194
subst 5193 48 0 694 5195
mulS 0 1
law 5197
subst 5190 5191 0 5196 5198
intro 5199
gen 5200
mp 5182 5188 5201
mp 50 5178 5202
intro 5203
= 118 25
imp 5205 1749
= 133 8
= 132 5
imp 5207 5208
all 5209
spec 40 17 694
spec 5210 5 5211
spec 5206 1 5212
= 140 1
= 1038 1
spec 14 5 3736
subst 5215 13 8 5216 694
subst 5214 42 8 5217 4085
mp 36 5213 5218
intro 5219
gen 5220
gen 5221
gen 5222
mp 47 5204 5223
intro 5224
+ 17 181
= 5226 3961
imp 5227 37
imp 38 5228
all 5229
= 1139 3740
imp 5231 109
ind 38
subst 4744 3740 1 3744 694
subst 692 1139 1 5234 3982
intro 5235
mp 5232 5233 5236
= 4043 9
inj 25 8
law 5239
= 1034 1
subst 5241 3961 9 4994 694
= 1 1034
addS 17 1
law 5244
refl 5226
law 5246
subst 5243 5226 4043 5245 5247
subst 4045 5226 9 5242 5248
mp 5238 5240 5249
mp 36 694 5250
intro 5251
intro 5252
gen 5253
mp 5230 5237 5254
gen 5255
gen 5256
mp 41 5225 5257
intro 5258
+ 117 18
= 5260 1
+ 4873 5
= 5262 1
+ 4559 1
+ 17 117
+ 5265 1
+ 17 118
= 5266 5267
spec 1075 17 1076
spec 5268 1 5269
= 5262 13
spec 4055 5 4056
refl 19
law 5273
subst 5271 18 4559 5272 5274
subst 5263 5264 31 5270 5275
= 1 5262
+ 4873 1
+ 117 25
= 5278 5279
spec 1291 5 1292
spec 5280 1 5281
subst 5277 19 20 5282 5274
subst 5261 19 31 5276 5283
gen 5284
gen 5285
gen 5286
mp 35 5259 5287
intro 5288
+ 17 13
+ 140 17
= 1 5291
spec 1291 1 1292
spec 1074 5 5293
refl 26
law 5295
subst 5292 26 5290 5294 5296
= 5260 118
refl 20
law 5299
subst 5298 8 13 3990 5300
subst 5261 5290 26 5297 5301
subst 5263 20 26 5302 5282
gen 5303
gen 5304
gen 5305
mp 30 5289 5306
intro 5307
+ 18 181
+ 17 3961
= 5309 5310
imp 21 5311
all 5312
+ 8 0
+ 5 3740
= 5314 5315
ind 21
+ 18 0
= 5318 1
= 18 25
= 1 1139
refl 3740
law 5322
subst 5321 3740 1 3744 5323
refl 8
law 5325
subst 5320 1 3740 5324 5326
add0 8
law 5328
subst 5319 8 5315 5327 5329
mp 5316 5317 5330
+ 4873 6
= 5332 1
s 19
s 5262
= 5335 1
s 20
s 5260
= 5338 1
+ 17 9
+ 117 4944
= 5341 118
= 1 3975
subst 5343 3961 9 4994 4012
refl 5340
law 5345
subst 5342 9 3961 5344 5346
= 1 5341
addS 17 8
law 5349
subst 5348 5340 5337 5350 5346
subst 5339 5340 5310 5347 5351
= 5335 181
refl 5334
law 5354
subst 5353 19 20 694 5355
subst 5336 5337 5310 5352 5356
addS 18 1
law 5358
subst 5333 5334 5310 5357 5359
intro 5360
gen 5361
mp 5313 5331 5362
gen 5363
gen 5364
mp 24 5308 5365
intro 5366
+ 181 5
= 3961 5368
imp 14 5369
all 5370
= 3740 2
ind 14
+ 0 5
= 1 5374
refl 2
law 5376
subst 5375 2 1 4764 5377
subst 4742 1 2 5378 3744
mp 5372 5373 5379
= 4944 1
s 13
+ 6 17
= 1 5383
spec 11 1 694
spec 10 5 5385
refl 5368
law 5387
subst 5384 5368 5382 5386 5388
= 4944 181
refl 9
law 5391
subst 5390 8 13 694 5392
subst 5381 5382 5368 5389 5393
subst 3976 9 5368 5394 4994
intro 5395
gen 5396
mp 5371 5380 5397
gen 5398
mp 16 5367 5399
intro 5400
+ 6 181
s 3961
= 5402 5403
imp 10 5404
all 5405
+ 181 0
= 5407 3741
ind 10
+ 6 0
= 5410 1
subst 3925 1 3740 5324 3950
add0 181
law 5413
subst 5411 181 3741 5412 5414
mp 5408 5409 5415
+ 164 6
= 5417 1
s 7
s 3977
= 5420 1
s 9
s 4944
= 5423 181
refl 5422
law 5425
subst 5424 9 3961 5344 5426
= 5420 181
refl 5419
law 5429
subst 5428 7 9 694 5430
subst 5421 5422 5403 5427 5431
addS 6 1
law 5433
subst 5418 5419 5403 5432 5434
intro 5435
gen 5436
mp 5406 5416 5437
gen 5438
mp 12 5401 5439
intro 5440
+ 0 181
= 5442 181
imp 3 5443
all 5444
+ 0 0
= 5446 0
ind 3
add0 0
law 5449
mp 5447 5448 5450
+ 0 6
= 5452 1
s 2
s 5374
= 5455 181
refl 5454
law 5457
subst 5456 2 1 694 5458
addS 0 1
law 5460
subst 5453 5454 181 5459 5461
intro 5462
gen 5463
mp 5445 5451 5464
mp 4 5441 5465"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 6 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n0 + n2)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 + n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + n2)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n0 + n2))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 + n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + n2)) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n1 * n4) = n3)))))))) :=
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
