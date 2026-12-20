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
= 36 54
imp 107 6
all 108
imp 109 6
imp 106 110
imp 9 111
all 112
all 113"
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
s 118
+ 195 1
= 196 103
imp 197 80
all 198
imp 199 80
+ 51 1
= 201 17
imp 202 80
all 203
imp 204 80
s 137
+ 206 1
= 207 139
imp 208 80
all 209
imp 210 80
imp 99 211
imp 205 212
imp 200 213
all 214
all 215
all 216
all 217
= 7 17
imp 219 80
all 220
imp 221 80
imp 174 222
all 223
all 224
v n5
s 226
= 196 227
imp 228 80
all 229
imp 230 80
* 195 5
+ 232 103
= 233 226
* 195 1
+ 235 17
= 236 226
imp 237 178
imp 234 238
imp 231 239
all 240
all 241
all 242
all 243
all 244
all 245
s 103
= 151 247
imp 248 80
all 249
imp 250 80
* 247 1
+ 252 17
= 253 118
imp 254 80
all 255
imp 256 80
imp 257 80
imp 251 258
imp 259 80
= 7 247
imp 261 80
all 262
imp 263 80
+ 252 5
= 265 118
imp 266 80
all 267
imp 268 80
imp 269 80
imp 264 270
imp 271 80
imp 272 95
imp 260 273
all 274
all 275
all 276
all 277
* 150 103
s 279
= 7 280
imp 281 80
all 282
imp 283 80
* 1 280
+ 285 5
= 118 286
imp 287 80
all 288
imp 289 80
imp 290 80
imp 284 291
imp 292 80
* 280 1
+ 294 5
= 295 118
imp 296 80
all 297
imp 298 80
imp 299 80
imp 284 300
imp 301 80
imp 293 302
all 303
all 304
all 305
all 306
* 247 118
s 308
= 151 309
imp 310 80
all 311
imp 312 80
* 1 309
+ 314 17
= 226 315
imp 316 80
all 317
imp 318 80
imp 319 80
imp 313 320
imp 321 80
= 7 309
imp 323 80
all 324
imp 325 80
+ 314 5
= 226 327
imp 328 80
all 329
imp 330 80
imp 331 80
imp 326 332
imp 333 80
imp 334 95
imp 322 335
all 336
all 337
all 338
all 339
all 340
s 51
+ 342 1
* 51 5
s 344
= 343 345
imp 346 80
all 347
imp 348 80
* 1 345
+ 350 51
= 17 351
imp 352 80
all 353
imp 354 80
imp 355 80
imp 349 356
imp 357 80
= 151 0
imp 359 80
all 360
imp 361 80
* 150 5
s 363
+ 364 1
s 150
* 366 103
s 367
= 365 368
imp 369 80
all 370
imp 371 80
* 1 368
+ 373 363
= 118 374
imp 375 80
all 376
imp 377 80
imp 378 80
imp 372 379
imp 380 80
imp 293 381
imp 362 382
all 383
all 384
+ 247 1
= 386 345
imp 387 80
all 388
imp 389 80
+ 350 103
= 17 391
imp 392 80
all 393
imp 394 80
imp 395 80
imp 390 396
imp 397 80
imp 398 80
imp 385 399
imp 400 80
imp 401 80
imp 358 402
imp 403 80
imp 404 80
all 405
imp 406 80
imp 407 80
all 408
imp 409 80
= 1 51
imp 410 411
all 412
= 201 6
imp 414 80
all 415
imp 416 80
all 417
= 265 17
imp 419 80
all 420
imp 421 80
imp 422 80
imp 264 423
imp 424 80
imp 425 80
all 426
imp 427 80
all 428
all 429
imp 302 293
all 431
all 432
all 433
all 434
imp 293 80
all 436
imp 437 80
all 438
all 439
all 440
v n6
s 442
= 151 443
imp 444 80
all 445
imp 446 80
imp 447 382
all 448
all 449
s 195
* 451 5
s 452
= 386 453
imp 454 80
all 455
imp 456 80
* 1 453
+ 458 103
= 17 459
imp 460 80
all 461
imp 462 80
imp 463 80
imp 457 464
imp 465 80
imp 466 80
imp 450 467
imp 468 80
imp 469 80
imp 358 470
imp 471 80
imp 472 80
all 473
imp 474 80
imp 475 80
all 476
imp 477 80
v n7
= 151 479
imp 480 80
all 481
imp 482 80
imp 483 382
all 484
all 485
* 227 5
s 487
= 386 488
imp 489 80
all 490
imp 491 80
* 1 488
+ 493 103
= 17 494
imp 495 80
all 496
imp 497 80
imp 498 80
imp 492 499
imp 500 80
imp 501 80
imp 486 502
imp 503 80
imp 504 80
imp 358 505
imp 506 80
imp 507 80
all 508
imp 509 80
imp 510 80
all 511
imp 512 80
* 150 1
= 5 514
imp 515 80
imp 513 516
imp 517 80
imp 518 80
all 519
imp 520 80
imp 478 521
all 522
all 523
= 201 5
imp 525 80
all 526
imp 527 80
= 201 66
imp 529 80
all 530
imp 531 80
imp 528 532
imp 205 533
all 534
all 535
= 151 442
imp 537 80
all 538
imp 539 80
imp 540 382
all 541
all 542
s 232
= 386 544
imp 545 80
all 546
imp 547 80
* 1 544
+ 549 103
= 17 550
imp 551 80
all 552
imp 553 80
imp 554 80
imp 548 555
imp 556 80
imp 557 80
imp 543 558
imp 559 80
imp 560 80
imp 358 561
imp 562 80
imp 563 80
all 564
imp 565 80
imp 566 80
all 567
imp 568 80
imp 569 528
all 570
all 571
* 247 17
= 7 573
imp 574 80
all 575
imp 576 80
hyp
spec 53 1 578
= 343 150
imp 580 80
all 581
imp 582 80
= 343 247
imp 584 80
all 585
imp 586 80
* 51 17
s 588
+ 589 1
* 247 5
= 590 591
imp 592 80
all 593
imp 594 80
imp 99 595
imp 205 596
imp 587 597
= 343 195
imp 599 80
all 600
imp 601 80
= 590 232
imp 603 80
all 604
imp 605 80
imp 99 606
imp 205 607
imp 602 608
all 609
= 343 103
imp 611 80
all 612
imp 613 80
= 590 139
imp 615 80
all 616
imp 617 80
imp 99 618
imp 205 619
imp 614 620
all 621
all 622
spec 217 51 578
spec 623 6 624
spec 610 1 625
spec 598 1 626
= 343 6
imp 628 80
all 629
imp 630 80
imp 528 631
spec 157 51 578
spec 632 5 633
mp 205 634 578
mp 583 627 635
imp 513 528
spec 571 5 578
spec 637 1 638
mp 569 639 578
mp 528 636 640
spec 83 1 578
mp 83 641 642
subst 577 52 1 579 643
intro 644
intro 645
gen 646
gen 647
intro 648
imp 478 528
all 650
imp 571 651
all 652
imp 410 528
all 654
ind 571
= 1 5
spec 412 1 578
mp 410 658 578
refl 1
law 660
subst 657 1 51 659 661
spec 417 0 578
subst 528 51 1 662 663
intro 664
gen 665
mp 655 656 666
s 479
= 151 668
imp 669 80
all 670
imp 671 80
imp 672 382
all 673
all 674
s 227
* 676 5
s 677
= 386 678
imp 679 80
all 680
imp 681 80
* 1 678
+ 683 103
= 17 684
imp 685 80
all 686
imp 687 80
imp 688 80
imp 682 689
imp 690 80
imp 691 80
imp 675 692
imp 693 80
imp 694 80
imp 358 695
imp 696 80
imp 697 80
all 698
imp 699 80
imp 700 80
all 701
imp 702 80
v n8
= 151 704
imp 705 80
all 706
imp 707 80
imp 708 382
all 709
all 710
* 443 5
s 712
= 386 713
imp 714 80
all 715
imp 716 80
* 1 713
+ 718 103
= 17 719
imp 720 80
all 721
imp 722 80
imp 723 80
imp 717 724
imp 725 80
imp 726 80
imp 711 727
imp 728 80
imp 729 80
imp 358 730
imp 731 80
imp 732 80
all 733
imp 734 80
imp 735 80
all 736
imp 737 80
= 5 252
imp 739 80
imp 738 740
imp 741 80
imp 742 80
all 743
imp 744 80
imp 703 745
spec 523 5 578
spec 746 1 747
mp 478 748 578
= 1 17
refl 5
law 751
subst 750 5 514 578 752
= 201 247
imp 754 80
all 755
imp 756 80
= 201 195
imp 758 80
all 759
imp 760 80
= 201 232
imp 762 80
all 763
imp 764 80
imp 528 765
imp 761 766
spec 535 150 578
spec 767 1 768
spec 417 17 578
mp 757 769 770
imp 738 528
spec 772 1 578
mp 513 773 578
mp 528 771 774
subst 528 514 5 753 775
intro 776
mp 515 578 578
intro 778
intro 779
mp 517 578 780
intro 781
dne 782
mp 515 777 783
intro 784
mp 513 578 578
intro 786
intro 787
mp 517 578 788
intro 789
dne 790
mp 513 785 791
intro 792
mp 518 793 578
mp 205 578 794
intro 795
gen 796
mp 520 749 797
intro 798
dne 799
intro 800
gen 801
intro 802
gen 803
mp 653 667 804
mp 572 649 805
intro 806
* 51 51
+ 808 1
= 809 66
imp 810 80
all 811
imp 812 80
= 201 808
imp 814 80
all 815
imp 816 80
= 809 5
imp 818 80
all 819
imp 820 80
imp 821 528
imp 817 822
imp 99 528
imp 205 824
all 825
spec 116 51 578
spec 826 808 827
spec 823 56 828
= 51 808
= 51 1
imp 831 528
spec 101 51 578
spec 832 808 833
= 1 808
spec 53 51 578
refl 808
law 837
subst 835 808 51 836 838
mp 830 834 839
mp 817 829 840
= 201 103
imp 842 80
all 843
imp 844 80
= 809 139
imp 846 80
all 847
imp 848 80
imp 528 849
imp 845 850
= 201 118
imp 852 80
all 853
imp 854 80
+ 588 1
* 118 5
= 856 857
imp 858 80
all 859
imp 860 80
imp 99 861
imp 855 862
all 863
= 856 139
imp 865 80
all 866
imp 867 80
imp 99 868
imp 845 869
all 870
all 871
spec 148 51 578
spec 872 5 873
spec 864 51 874
spec 851 1 875
mp 205 876 578
mp 528 877 578
mp 813 841 878
intro 879
intro 880
gen 881
gen 882
mp 536 807 883
intro 884
= 17 252
imp 886 80
imp 738 887
imp 888 80
imp 889 80
all 890
imp 891 80
v n9
= 151 893
imp 894 80
all 895
imp 896 80
imp 897 382
all 898
all 899
* 668 5
s 901
= 386 902
imp 903 80
all 904
imp 905 80
* 1 902
+ 907 103
= 17 908
imp 909 80
all 910
imp 911 80
imp 912 80
imp 906 913
imp 914 80
imp 915 80
imp 900 916
imp 917 80
imp 918 80
imp 358 919
imp 920 80
imp 921 80
all 922
imp 923 80
imp 924 80
all 925
imp 926 80
= 103 235
imp 928 80
imp 927 929
imp 930 80
imp 931 80
all 932
imp 933 80
* 227 17
s 935
= 7 936
imp 937 80
all 938
imp 939 80
* 1 936
+ 941 5
= 103 942
imp 943 80
all 944
imp 945 80
imp 946 80
imp 940 947
imp 948 80
imp 949 80
all 950
= 226 286
imp 952 80
all 953
imp 954 80
imp 955 80
imp 284 956
imp 957 80
imp 958 80
all 959
imp 960 80
all 961
spec 440 5 578
spec 962 1 963
spec 438 103 964
v n10
= 151 966
imp 967 80
all 968
imp 969 80
imp 970 382
all 971
all 972
s 704
* 974 5
s 975
= 386 976
imp 977 80
all 978
imp 979 80
* 1 976
+ 981 103
= 17 982
imp 983 80
all 984
imp 985 80
imp 986 80
imp 980 987
imp 988 80
imp 989 80
imp 973 990
imp 991 80
imp 992 80
imp 358 993
imp 994 80
imp 995 80
all 996
imp 997 80
imp 998 80
all 999
imp 1000 80
* 227 1
= 118 1002
imp 1003 80
imp 1001 1004
imp 1005 80
imp 1006 80
all 1007
imp 1008 80
spec 1007 1 578
= 118 351
imp 1011 80
all 1012
imp 1013 80
imp 1014 80
imp 349 1015
imp 1016 80
= 442 286
imp 1018 80
all 1019
imp 1020 80
imp 1021 80
imp 284 1022
imp 1023 80
= 442 374
imp 1025 80
all 1026
imp 1027 80
imp 1028 80
imp 372 1029
imp 1030 80
imp 1024 1031
imp 708 1032
all 1033
all 1034
= 151 713
imp 1036 80
all 1037
imp 1038 80
+ 718 17
= 118 1040
imp 1041 80
all 1042
imp 1043 80
imp 1044 80
imp 1039 1045
imp 1046 80
imp 1047 80
imp 1035 1048
imp 1049 80
imp 1050 80
imp 1017 1051
imp 1052 80
imp 1053 80
all 1054
imp 1055 80
spec 925 17 578
= 343 589
imp 1058 80
all 1059
imp 1060 80
* 1 589
+ 1062 51
= 103 1063
imp 1064 80
all 1065
imp 1066 80
imp 1067 80
imp 1061 1068
imp 1069 80
* 150 118
s 1071
= 7 1072
imp 1073 80
all 1074
imp 1075 80
* 1 1072
+ 1077 5
= 226 1078
imp 1079 80
all 1080
imp 1081 80
imp 1082 80
imp 1076 1083
imp 1084 80
* 366 118
s 1086
= 365 1087
imp 1088 80
all 1089
imp 1090 80
* 1 1087
+ 1092 363
= 226 1093
imp 1094 80
all 1095
imp 1096 80
imp 1097 80
imp 1091 1098
imp 1099 80
imp 1085 1100
imp 483 1101
all 1102
all 1103
imp 1104 950
imp 1105 80
imp 1106 80
imp 1070 1107
imp 1108 80
spec 1054 5 578
mp 1070 578 578
= 386 974
imp 1112 80
all 1113
imp 1114 80
* 247 226
s 1116
= 7 1117
imp 1118 80
all 1119
imp 1120 80
* 1 1117
+ 1122 5
= 442 1123
imp 1124 80
all 1125
imp 1126 80
imp 1127 80
imp 1121 1128
imp 1129 80
s 591
+ 1131 1
s 247
* 1133 226
s 1134
= 1132 1135
imp 1136 80
all 1137
imp 1138 80
* 1 1135
+ 1140 591
= 442 1141
imp 1142 80
all 1143
imp 1144 80
imp 1145 80
imp 1139 1146
imp 1147 80
imp 1130 1148
imp 1115 1149
s 893
= 151 1151
imp 1152 80
all 1153
imp 1154 80
* 150 442
s 1156
= 7 1157
imp 1158 80
all 1159
imp 1160 80
* 1 1157
+ 1162 5
= 479 1163
imp 1164 80
all 1165
imp 1166 80
imp 1167 80
imp 1161 1168
imp 1169 80
* 366 442
s 1171
= 365 1172
imp 1173 80
all 1174
imp 1175 80
* 1 1172
+ 1177 363
= 479 1178
imp 1179 80
all 1180
imp 1181 80
imp 1182 80
imp 1176 1183
imp 1184 80
imp 1170 1185
imp 1155 1186
all 1187
spec 1188 5 578
spec 1150 1 1189
+ 479 1
= 1191 668
imp 1192 80
all 1193
imp 1194 80
= 386 704
imp 1196 80
all 1197
imp 1198 80
+ 704 1
= 1200 5
imp 1201 80
all 1202
imp 1203 80
= 386 5
imp 1205 80
all 1206
imp 1207 80
imp 1204 1208
imp 1199 1209
= 196 17
imp 1211 80
all 1212
imp 1213 80
= 196 5
imp 1215 80
all 1216
imp 1217 80
imp 99 1218
imp 1214 1219
all 1220
spec 116 6 578
spec 1221 442 1222
spec 1210 443 1223
mp 483 1224 578
spec 93 442 578
mp 1195 1225 1226
mp 672 1190 1227
mp 1085 1228 578
intro 1229
intro 1230
gen 1231
gen 1232
mp 1104 578 1233
mp 949 1234 578
intro 1235
mp 1106 1111 1236
intro 1237
mp 1109 1110 1238
intro 1239
mp 1056 1057 1240
intro 1241
mp 927 578 1242
+ 488 1
* 676 17
s 1245
= 1244 1246
imp 1247 80
all 1248
imp 1249 80
* 1 1246
+ 1251 487
= 103 1252
imp 1253 80
all 1254
imp 1255 80
imp 1256 80
imp 1250 1257
imp 1258 80
= 196 1246
imp 1260 80
all 1261
imp 1262 80
+ 1251 118
= 103 1264
imp 1265 80
all 1266
imp 1267 80
imp 1268 80
imp 1263 1269
imp 1270 80
+ 227 1
s 443
* 1273 103
s 1274
= 1272 1275
imp 1276 80
all 1277
imp 1278 80
* 1 1275
+ 1280 226
= 118 1281
imp 1282 80
all 1283
imp 1284 80
imp 1285 80
imp 1279 1286
imp 1287 80
= 7 1275
imp 1289 80
all 1290
imp 1291 80
+ 1280 5
= 118 1293
imp 1294 80
all 1295
imp 1296 80
imp 1297 80
imp 1292 1298
imp 1299 80
= 118 1
imp 1300 1301
imp 1288 1302
s 668
* 1304 118
s 1305
= 151 1306
imp 1307 80
all 1308
imp 1309 80
* 1 1306
+ 1311 17
= 226 1312
imp 1313 80
all 1314
imp 1315 80
imp 1316 80
imp 1310 1317
imp 1318 80
= 7 1306
imp 1320 80
all 1321
imp 1322 80
+ 1311 5
= 226 1324
imp 1325 80
all 1326
imp 1327 80
imp 1328 80
imp 1323 1329
imp 1330 80
imp 1331 95
imp 1319 1332
all 1333
= 151 1117
imp 1335 80
all 1336
imp 1337 80
+ 1122 17
= 442 1339
imp 1340 80
all 1341
imp 1342 80
imp 1343 80
imp 1338 1344
imp 1345 80
imp 1130 95
imp 1346 1347
all 1348
all 1349
= 479 315
imp 1351 80
all 1352
imp 1353 80
imp 1354 80
imp 313 1355
imp 1356 80
= 479 327
imp 1358 80
all 1359
imp 1360 80
imp 1361 80
imp 326 1362
imp 1363 80
imp 1364 95
imp 1357 1365
all 1366
all 1367
all 1368
spec 340 17 578
spec 1369 5 1370
spec 1350 195 1371
spec 1334 103 1372
spec 1303 235 1373
mp 1271 1374 578
= 1272 227
imp 1376 80
all 1377
imp 1378 80
+ 443 1
= 1380 443
imp 1381 80
all 1382
imp 1383 80
* 443 103
s 1385
= 7 1386
imp 1387 80
all 1388
imp 1389 80
* 1 1386
+ 1391 5
= 118 1392
imp 1393 80
all 1394
imp 1395 80
imp 1396 80
imp 1390 1397
imp 1398 80
+ 713 1
= 1400 1275
imp 1401 80
all 1402
imp 1403 80
+ 1280 712
= 118 1405
imp 1406 80
all 1407
imp 1408 80
imp 1409 80
imp 1404 1410
imp 1411 80
imp 1399 1412
imp 1384 1413
imp 672 1101
all 1415
spec 1416 118 578
spec 1414 1 1417
spec 83 195 578
mp 1379 1418 1419
mp 949 1420 578
mp 1259 1375 1421
mp 928 1243 1422
intro 1423
mp 931 1010 1424
intro 1425
mp 1009 578 1426
intro 1427
gen 1428
mp 951 965 1429
intro 1430
dne 1431
intro 1432
mp 466 578 578
intro 1434
intro 1435
mp 468 578 1436
intro 1437
dne 1438
mp 466 1433 1439
intro 1440
mp 450 578 578
intro 1442
intro 1443
mp 468 578 1444
intro 1445
dne 1446
mp 450 1441 1447
intro 1448
mp 469 578 578
intro 1450
intro 1451
mp 471 578 1452
intro 1453
dne 1454
mp 469 1449 1455
intro 1456
mp 358 578 578
intro 1458
intro 1459
mp 471 578 1460
intro 1461
dne 1462
mp 358 1457 1463
intro 1464
mp 472 1465 578
mp 934 578 1466
intro 1467
gen 1468
mp 474 578 1469
intro 1470
dne 1471
mp 892 578 1472
intro 1473
gen 1474
mp 477 578 1475
intro 1476
dne 1477
intro 1478
gen 1479
gen 1480
mp 524 885 1481
intro 1482
imp 302 80
all 1484
* 309 1
+ 1486 5
= 1487 17
imp 1488 80
all 1489
imp 1490 80
imp 1491 80
imp 326 1492
imp 1493 80
imp 1494 80
all 1495
imp 1496 80
* 167 5
spec 429 1498 578
spec 1497 17 1499
imp 334 80
all 1501
imp 1502 80
spec 1501 1 578
= 1487 226
imp 1505 80
all 1506
imp 1507 80
imp 1508 80
imp 326 1509
imp 1510 80
imp 1511 334
* 150 226
s 1513
= 7 1514
imp 1515 80
all 1516
imp 1517 80
* 1514 1
+ 1519 5
= 1520 442
imp 1521 80
all 1522
imp 1523 80
imp 1524 80
imp 1518 1525
imp 1526 80
* 1 1514
+ 1528 5
= 442 1529
imp 1530 80
all 1531
imp 1532 80
imp 1533 80
imp 1518 1534
imp 1535 80
imp 1527 1536
all 1537
= 295 479
imp 1539 80
all 1540
imp 1541 80
imp 1542 80
imp 284 1543
imp 1544 80
= 479 286
imp 1546 80
all 1547
imp 1548 80
imp 1549 80
imp 284 1550
imp 1551 80
imp 1545 1552
all 1553
all 1554
spec 434 103 578
spec 1555 17 1556
spec 1538 5 1557
spec 1512 1 1558
mp 302 1559 578
mp 293 1504 1560
intro 1561
mp 1503 578 1562
intro 1563
gen 1564
mp 1485 1500 1565
intro 1566
dne 1567
gen 1568
gen 1569
gen 1570
mp 441 1483 1571
intro 1572
mp 284 578 578
intro 1574
intro 1575
mp 301 578 1576
intro 1577
dne 1578
mp 284 578 1579
mp 299 578 578
intro 1581
intro 1582
mp 301 578 1583
intro 1584
dne 1585
spec 317 1 578
= 226 1
* 309 5
+ 1589 17
= 1590 42
= 1486 314
spec 63 280 578
spec 1592 1 1593
refl 295
law 1595
subst 1591 294 285 1594 1596
= 1 1590
subst 1598 295 118 578 1596
subst 1588 295 286 1597 1599
mp 287 1587 1600
intro 1601
mp 319 578 1602
intro 1603
gen 1604
mp 298 1586 1605
intro 1606
dne 1607
mp 290 1580 1608
intro 1609
intro 1610
gen 1611
gen 1612
gen 1613
gen 1614
mp 435 1573 1615
intro 1616
= 265 150
imp 1618 80
all 1619
imp 1620 80
imp 1621 80
imp 264 1622
imp 1623 80
imp 1624 80
all 1625
imp 1626 80
imp 428 1627
all 1628
= 7 150
imp 1630 80
all 1631
imp 1632 80
+ 514 5
= 1634 0
imp 1635 80
all 1636
imp 1637 80
imp 1638 80
imp 1633 1639
imp 1640 80
imp 1641 80
all 1642
imp 1643 80
ind 428
+ 55 0
= 1646 0
imp 1647 80
all 1648
imp 1649 80
imp 1650 80
imp 417 1651
imp 1652 80
spec 1642 0 578
spec 417 1 578
mp 417 578 1655
* 167 0
+ 1657 0
= 1658 0
spec 1648 0 578
* 6 0
+ 1661 0
= 1662 1
mul0 167
law 1664
add0 1657
law 1666
subst 1663 1657 0 1665 1667
mp 1659 1660 1668
intro 1669
mp 1650 1656 1670
intro 1671
mp 1653 1654 1672
intro 1673
mp 1644 1645 1674
= 7 195
imp 1676 80
all 1677
imp 1678 80
+ 235 5
= 1680 247
imp 1681 80
all 1682
imp 1683 80
imp 1684 80
imp 1679 1685
imp 1686 80
imp 1687 80
all 1688
imp 1689 80
mp 422 578 578
intro 1691
intro 1692
mp 424 578 1693
intro 1694
dne 1695
= 7 227
imp 1697 80
all 1698
imp 1699 80
+ 1002 5
= 1701 195
imp 1702 80
all 1703
imp 1704 80
imp 1705 80
imp 1700 1706
imp 1707 80
imp 1708 80
all 1709
imp 1710 80
= 6 247
imp 1712 80
+ 366 1
= 1714 195
imp 1715 80
all 1716
imp 1717 80
+ 235 150
= 1719 247
imp 1720 80
all 1721
imp 1722 80
imp 1723 80
imp 1718 1724
imp 1725 80
spec 1709 6 578
= 151 195
imp 1728 80
all 1729
imp 1730 80
= 150 1
imp 1732 80
+ 1133 1
= 1734 5
imp 1735 80
all 1736
imp 1737 80
imp 1733 1738
imp 1208 1739
spec 189 6 578
spec 1740 247 1741
mp 1731 1742 578
mp 1713 1743 578
mp 1718 578 1744
+ 252 6
= 1746 150
spec 1721 1 578
+ 232 150
= 1749 1
s 265
+ 232 17
s 1752
= 1753 167
refl 1751
law 1755
subst 1754 265 17 578 1756
addS 252 5
law 1758
subst 1750 1751 150 1757 1759
mp 1747 1748 1760
intro 1761
mp 1723 1745 1762
intro 1763
mp 1726 1727 1764
intro 1765
mp 1711 578 1766
intro 1767
+ 235 0
= 1769 247
imp 1770 80
all 1771
imp 1772 80
imp 1773 80
imp 761 1774
imp 1775 80
spec 1709 0 578
spec 417 103 578
mp 761 578 1778
* 247 167
+ 1780 0
= 1781 150
spec 1771 167 578
* 195 6
+ 1784 0
= 1785 1
+ 252 247
+ 232 195
= 1788 1
+ 61 1
+ 61 150
= 1790 1791
= 1 195
= 1 150
refl 6
law 1795
subst 1794 6 247 578 1796
refl 247
law 1798
subst 1793 247 6 1797 1799
+ 55 6
refl 1801
law 1802
subst 1792 6 247 1800 1803
subst 1789 1746 150 1760 1804
mulS 247 1
law 1806
add0 1780
law 1808
subst 1786 1780 1787 1807 1809
subst 1786 1787 150 1805 1810
mp 1782 1783 1811
intro 1812
mp 1773 1779 1813
intro 1814
mp 1776 1777 1815
intro 1816
mp 1711 578 1817
intro 1818
mp 1713 1768 1819
intro 1820
dne 1821
mp 1711 578 1822
intro 1823
gen 1824
mp 421 1696 1825
intro 1826
dne 1827
intro 1828
mp 264 578 578
intro 1830
intro 1831
mp 424 578 1832
intro 1833
dne 1834
mp 264 1829 1835
mp 1690 578 1836
intro 1837
gen 1838
mp 427 578 1839
intro 1840
dne 1841
intro 1842
gen 1843
mp 1629 1675 1844
gen 1845
mp 430 1617 1846
intro 1847
imp 88 417
spec 157 0 578
spec 1849 1 1850
spec 88 1 578
mp 88 1851 1852
gen 1853
mp 418 1848 1854
intro 1855
= 5 51
= 17 51
= 196 589
imp 1859 80
all 1860
imp 1861 80
+ 1062 118
= 103 1863
imp 1864 80
all 1865
imp 1866 80
imp 1867 80
imp 1862 1868
imp 1869 80
= 7 589
imp 1871 80
all 1872
imp 1873 80
+ 1062 5
= 103 1875
imp 1876 80
all 1877
imp 1878 80
imp 1879 80
imp 1874 1880
imp 1881 80
= 103 1
imp 1882 1883
imp 1870 1884
* 51 103
s 1886
= 151 1887
imp 1888 80
all 1889
imp 1890 80
* 1 1887
+ 1892 17
= 118 1893
imp 1894 80
all 1895
imp 1896 80
imp 1897 80
imp 1891 1898
imp 1899 80
= 7 1887
imp 1901 80
all 1902
imp 1903 80
+ 1892 5
= 118 1905
imp 1906 80
all 1907
imp 1908 80
imp 1909 80
imp 1904 1910
imp 1911 80
imp 1912 95
imp 1900 1913
all 1914
= 442 315
imp 1916 80
all 1917
imp 1918 80
imp 1919 80
imp 313 1920
imp 1921 80
= 442 327
imp 1923 80
all 1924
imp 1925 80
imp 1926 80
imp 326 1927
imp 1928 80
imp 1929 95
imp 1922 1930
all 1931
all 1932
all 1933
spec 340 5 578
spec 1934 1 1935
spec 338 0 1936
spec 1915 17 1937
spec 1885 51 1938
mp 398 1939 578
mp 358 1940 578
intro 1941
mp 398 578 578
intro 1943
intro 1944
mp 400 578 1945
intro 1946
dne 1947
mp 398 1942 1948
intro 1949
mp 385 578 578
intro 1951
intro 1952
mp 400 578 1953
intro 1954
dne 1955
mp 385 1950 1956
intro 1957
mp 401 578 578
intro 1959
intro 1960
mp 403 578 1961
intro 1962
dne 1963
mp 401 1958 1964
intro 1965
mp 403 578 1460
intro 1967
dne 1968
mp 358 1966 1969
intro 1970
mp 404 1971 578
mp 1858 578 1972
intro 1973
gen 1974
mp 406 578 1975
intro 1976
dne 1977
mp 1857 578 1978
intro 1979
gen 1980
mp 409 578 1981
intro 1982
dne 1983
intro 1984
gen 1985
mp 413 1856 1986
intro 1987
+ 1486 17
= 1989 226
imp 1990 80
all 1991
imp 1992 80
imp 1993 80
imp 313 1994
imp 1995 80
* 195 226
s 1997
= 386 1998
imp 1999 80
all 2000
imp 2001 80
* 1998 1
+ 2003 103
= 2004 442
imp 2005 80
all 2006
imp 2007 80
imp 2008 80
imp 2002 2009
imp 2010 80
= 7 1998
imp 2012 80
all 2013
imp 2014 80
+ 2003 5
= 2016 442
imp 2017 80
all 2018
imp 2019 80
imp 2020 80
imp 2015 2021
imp 2022 80
= 17 1
imp 2023 2024
imp 2011 2025
* 227 442
s 2027
= 151 2028
imp 2029 80
all 2030
imp 2031 80
* 2028 1
+ 2033 17
= 2034 479
imp 2035 80
all 2036
imp 2037 80
imp 2038 80
imp 2032 2039
imp 2040 80
= 7 2028
imp 2042 80
all 2043
imp 2044 80
+ 2033 5
= 2046 479
imp 2047 80
all 2048
imp 2049 80
imp 2050 80
imp 2045 2051
imp 2052 80
imp 2053 95
imp 2041 2054
all 2055
= 253 704
imp 2057 80
all 2058
imp 2059 80
imp 2060 80
imp 251 2061
imp 2062 80
= 265 704
imp 2064 80
all 2065
imp 2066 80
imp 2067 80
imp 264 2068
imp 2069 80
imp 2070 95
imp 2063 2071
all 2072
all 2073
spec 277 118 578
spec 2074 279 2075
spec 2056 5 2076
spec 2026 1 2077
* 1 1998
+ 2079 5
= 442 2080
imp 2081 80
all 2082
imp 2083 80
imp 2084 80
imp 2015 2085
imp 2086 80
imp 2087 2023
* 1157 1
+ 2089 5
= 2090 479
imp 2091 80
all 2092
imp 2093 80
imp 2094 80
imp 1161 2095
imp 2096 80
imp 1170 2097
all 2098
= 704 286
imp 2100 80
all 2101
imp 2102 80
imp 2103 80
imp 284 2104
imp 2105 80
= 295 704
imp 2107 80
all 2108
imp 2109 80
imp 2110 80
imp 284 2111
imp 2112 80
imp 2106 2113
all 2114
all 2115
spec 306 118 578
spec 2116 103 2117
spec 2099 17 2118
spec 2088 5 2119
mp 322 2120 578
mp 1996 2078 2121
spec 2088 1 2119
mp 334 2123 578
mp 1511 2122 2124
intro 2125
intro 2126
gen 2127
gen 2128
gen 2129
gen 2130
gen 2131
mp 341 1988 2132
intro 2133
mp 292 578 1576
intro 2135
dne 2136
mp 284 578 2137
mp 290 578 578
intro 2139
intro 2140
mp 292 578 2141
intro 2142
dne 2143
spec 1991 1 578
= 1590 1
= 1 226
refl 118
law 2148
subst 2147 118 286 578 2149
subst 2146 286 118 2150 1597
mp 296 2145 2151
intro 2152
mp 1993 578 2153
intro 2154
gen 2155
mp 289 2144 2156
intro 2157
dne 2158
mp 299 2138 2159
intro 2160
intro 2161
gen 2162
gen 2163
gen 2164
gen 2165
mp 307 2134 2166
intro 2167
imp 237 80
all 2169
= 103 17
= 233 1752
+ 1 118
+ 1 103
= 2173 2174
= 118 103
imp 2175 2176
+ 1 226
= 2178 13
= 226 5
imp 2179 2180
all 2181
spec 46 103 578
spec 2182 17 2183
spec 2177 232 2184
+ 935 118
= 2186 1
= 442 1
+ 1002 103
+ 935 103
= 2189 2190
= 8 103
imp 2192 80
all 2193
imp 2194 80
imp 2195 2024
imp 112 2196
spec 193 5 578
spec 2197 1 2198
= 386 227
imp 2200 80
all 2201
imp 2202 80
= 196 443
imp 2204 80
all 2205
imp 2206 80
+ 487 103
= 2208 442
+ 1002 118
= 2210 442
imp 2211 178
imp 2209 2212
imp 2207 2213
= 1272 668
imp 2215 80
all 2216
imp 2217 80
+ 712 118
= 2219 479
* 443 1
+ 2221 226
= 2222 479
imp 2223 178
imp 2220 2224
imp 2218 2225
all 2226
= 1380 974
imp 2228 80
all 2229
imp 2230 80
+ 901 226
= 2232 704
* 668 1
+ 2234 17
= 2235 704
imp 2236 178
imp 2233 2237
imp 2231 2238
all 2239
all 2240
= 196 1151
imp 2242 80
all 2243
imp 2244 80
+ 975 103
= 2246 893
* 974 1
+ 2248 17
= 2249 893
imp 2250 178
imp 2247 2251
imp 2245 2252
all 2253
all 2254
all 2255
= 233 966
= 236 966
imp 2258 178
imp 2257 2259
imp 231 2260
all 2261
all 2262
all 2263
all 2264
spec 245 226 578
spec 2265 118 2266
spec 2256 17 2267
spec 2241 103 2268
spec 2227 1 2269
spec 2214 5 2270
mp 2203 2271 578
mp 237 2272 578
mp 234 2273 578
mp 99 2199 2274
= 1272 443
imp 2276 80
all 2277
imp 2278 80
= 2186 442
= 2189 442
imp 2281 2195
imp 2280 2282
imp 2279 2283
= 1380 668
imp 2285 80
all 2286
imp 2287 80
+ 712 226
= 2289 479
+ 2221 118
= 2291 479
imp 2292 178
imp 2290 2293
imp 2288 2294
all 2295
+ 668 1
= 2297 974
imp 2298 80
all 2299
imp 2300 80
+ 901 442
= 2302 704
imp 2303 2237
imp 2301 2304
all 2305
all 2306
spec 2256 103 2267
spec 2307 17 2308
spec 2296 5 2309
spec 2284 1 2310
mp 231 2311 578
mp 234 2312 578
mp 237 2313 578
mp 178 2275 2314
subst 750 5 1 2315 752
subst 657 1 5 2316 661
refl 1752
law 2318
subst 2191 5 1 2317 2319
= 1 2208
refl 236
law 2322
subst 2321 236 226 578 2323
subst 2188 236 1752 2320 2324
subst 2187 226 1752 2325 578
mp 2172 2185 2326
mp 2171 578 2327
intro 2328
gen 2329
mp 2170 578 2330
intro 2331
dne 2332
mp 37 578 2333
intro 2334
gen 2335
mp 256 578 2336
intro 2337
dne 2338
intro 2339
mp 269 578 578
intro 2341
intro 2342
mp 271 578 2343
intro 2344
dne 2345
mp 269 2340 2346
intro 2347
mp 271 578 1832
intro 2349
dne 2350
mp 264 2348 2351
intro 2352
mp 272 2353 578
intro 2354
mp 257 578 578
intro 2356
intro 2357
mp 259 578 2358
intro 2359
dne 2360
mp 257 2355 2361
intro 2362
mp 251 578 578
intro 2364
intro 2365
mp 259 578 2366
intro 2367
dne 2368
mp 251 2363 2369
intro 2370
mp 260 2371 578
intro 2372
intro 2373
gen 2374
gen 2375
gen 2376
gen 2377
mp 278 2168 2378
intro 2379
s 2186
+ 2381 1
= 2382 2186
imp 2383 80
all 2384
imp 2385 80
spec 163 233 578
+ 2208 1
= 2388 2186
imp 2389 80
all 2390
imp 2391 80
= 2382 2208
imp 2393 80
all 2394
imp 2395 80
+ 1385 226
s 2397
+ 2398 1
* 443 17
+ 2400 118
= 2399 2401
imp 2402 80
all 2403
imp 2404 80
+ 2401 1
= 2406 5
imp 2407 80
all 2408
imp 2409 80
= 2399 5
imp 2411 80
all 2412
imp 2413 80
imp 2410 2414
imp 2405 2415
* 668 118
+ 2417 442
s 2418
+ 2419 1
= 2420 17
imp 2421 80
all 2422
imp 2423 80
= 2420 5
imp 2425 80
all 2426
imp 2427 80
imp 99 2428
imp 2424 2429
all 2430
s 233
spec 116 2432 578
spec 2431 236 2433
spec 2416 233 2434
+ 935 227
+ 2436 1
= 2437 2208
imp 2438 80
all 2439
imp 2440 80
= 2382 2436
imp 2442 80
all 2443
imp 2444 80
+ 1385 443
= 2399 2446
imp 2447 80
all 2448
imp 2449 80
+ 2446 1
= 2451 5
imp 2452 80
all 2453
imp 2454 80
imp 2455 2414
imp 2450 2456
spec 2431 1788 2433
spec 2457 236 2458
+ 935 195
+ 2460 1
= 2461 2436
imp 2462 80
all 2463
imp 2464 80
= 2382 2460
imp 2466 80
all 2467
imp 2468 80
+ 1385 227
= 2399 2470
imp 2471 80
all 2472
imp 2473 80
+ 2470 1
= 2475 5
imp 2476 80
all 2477
imp 2478 80
imp 2479 2414
imp 2474 2480
+ 232 247
spec 2431 2482 2433
spec 2481 1788 2483
= 2432 2482
= 2381 1
imp 2486 2414
spec 101 2432 578
spec 2487 2482 2488
= 1 2460
addS 232 103
law 2491
refl 2482
law 2493
subst 2490 2482 2432 2492 2494
mp 2485 2489 2495
mp 2469 2484 2496
+ 935 1
= 2498 935
imp 2499 80
all 2500
imp 2501 80
+ 1385 1
= 2503 1385
imp 2504 80
all 2505
imp 2506 80
= 1272 5
imp 2508 80
all 2509
imp 2510 80
+ 1385 5
= 2475 2512
imp 2513 80
all 2514
imp 2515 80
imp 2511 2516
imp 2507 2517
+ 2417 1
= 2519 2417
imp 2520 80
all 2521
imp 2522 80
+ 2417 17
+ 2524 1
+ 2417 5
= 2525 2526
imp 2527 80
all 2528
imp 2529 80
imp 99 2530
imp 2523 2531
all 2532
* 974 226
+ 2534 1
= 2535 103
imp 2536 80
all 2537
imp 2538 80
+ 2534 17
+ 2540 1
= 2541 126
imp 2542 80
all 2543
imp 2544 80
imp 99 2545
imp 2539 2546
all 2547
all 2548
spec 135 232 578
spec 2549 232 2550
spec 2533 247 2551
spec 2518 195 2552
spec 83 232 578
mp 2502 2553 2554
mp 231 2555 578
mp 2465 2497 2556
mp 2445 2459 2557
+ 487 1
= 2559 2208
imp 2560 80
all 2561
imp 2562 80
= 2437 487
imp 2564 80
all 2565
imp 2566 80
= 2451 2400
imp 2568 80
all 2569
imp 2570 80
+ 2400 1
= 2572 5
imp 2573 80
all 2574
imp 2575 80
imp 2576 2455
imp 2571 2577
+ 2417 668
+ 2579 1
= 2580 17
imp 2581 80
all 2582
imp 2583 80
= 2580 5
imp 2585 80
all 2586
imp 2587 80
imp 99 2588
imp 2584 2589
all 2590
spec 116 1788 578
spec 2591 235 2592
spec 2578 236 2593
* 227 150
+ 2595 1
= 2596 487
imp 2597 80
all 2598
imp 2599 80
= 2437 2595
imp 2601 80
all 2602
imp 2603 80
* 443 247
= 2451 2605
imp 2606 80
all 2607
imp 2608 80
+ 2605 1
= 2610 5
imp 2611 80
all 2612
imp 2613 80
imp 2614 2455
imp 2609 2615
spec 2591 1784 2592
spec 2616 235 2617
= 1788 1784
= 2436 1
imp 2620 2455
spec 101 1788 578
spec 2621 1784 2622
= 1 2595
mulS 195 5
law 2625
refl 1784
law 2627
subst 2624 1784 1788 2626 2628
mp 2619 2623 2629
mp 2604 2618 2630
= 2610 712
imp 2632 80
all 2633
imp 2634 80
imp 1208 2635
imp 1384 2636
= 2297 668
imp 2638 80
all 2639
imp 2640 80
* 668 17
+ 2642 1
= 2643 901
imp 2644 80
all 2645
imp 2646 80
imp 99 2647
imp 2641 2648
all 2649
+ 974 1
= 2651 103
imp 2652 80
all 2653
imp 2654 80
* 974 17
+ 2656 1
= 2657 139
imp 2658 80
all 2659
imp 2660 80
imp 99 2661
imp 2655 2662
all 2663
all 2664
spec 148 195 578
spec 2665 195 2666
spec 2650 6 2667
spec 2637 1 2668
mp 1379 2669 1419
mp 186 2670 578
mp 2600 2631 2671
mp 2567 2594 2672
= 236 236
spec 2561 17 578
mp 2674 2675 2323
intro 2676
mp 2563 2673 2677
mp 2441 2558 2678
mp 2396 2435 2679
= 236 233
= 2208 1
imp 2682 2410
spec 101 236 578
spec 2683 233 2684
= 1 2186
refl 233
law 2687
subst 2686 233 226 578 2688
subst 2682 226 233 2689 578
mp 2681 2685 2690
mp 2392 2680 2691
mp 2386 2387 2692
intro 2693
imp 178 80
spec 224 1 578
spec 223 5 2696
mp 2695 2697 578
mp 186 2694 2698
intro 2699
dne 2700
intro 2701
intro 2702
intro 2703
gen 2704
gen 2705
gen 2706
gen 2707
gen 2708
gen 2709
mp 246 2380 2710
intro 2711
imp 657 80
spec 189 1 578
spec 188 5 2714
imp 112 80
imp 2716 2195
spec 180 5 578
spec 2717 1 2718
mp 174 2719 578
mp 178 2715 2720
imp 2024 112
spec 101 5 578
spec 2722 1 2723
subst 657 1 5 578 661
mp 95 2724 2725
mp 99 578 2726
intro 2727
mp 2713 2721 2728
intro 2729
gen 2730
gen 2731
mp 225 2712 2732
intro 2733
* 195 17
+ 2735 1
= 2736 139
imp 2737 80
all 2738
imp 2739 80
= 207 2735
imp 2741 80
all 2742
imp 2743 80
* 226 103
s 2745
+ 2746 1
* 227 103
= 2747 2748
imp 2749 80
all 2750
imp 2751 80
+ 2748 1
= 2753 5
imp 2754 80
all 2755
imp 2756 80
= 2747 5
imp 2758 80
all 2759
imp 2760 80
imp 2757 2761
imp 2752 2762
* 442 118
s 2764
+ 2765 1
= 2766 17
imp 2767 80
all 2768
imp 2769 80
= 2766 5
imp 2771 80
all 2772
imp 2773 80
imp 99 2774
imp 2770 2775
all 2776
s 139
spec 116 2778 578
spec 2777 591 2779
spec 2763 67 2780
+ 137 51
+ 2782 1
= 2783 2735
imp 2784 80
all 2785
imp 2786 80
= 207 2782
imp 2788 80
all 2789
imp 2790 80
+ 2745 51
= 2747 2792
imp 2793 80
all 2794
imp 2795 80
+ 2792 1
= 2797 5
imp 2798 80
all 2799
imp 2800 80
imp 2801 2761
imp 2796 2802
+ 139 51
spec 2777 2804 2779
spec 2803 591 2805
= 2778 2804
= 206 1
imp 2808 2761
spec 101 2778 578
spec 2809 2804 2810
* 5 103
+ 51 2812
= 1 2782
= 2782 1
+ 2812 51
* 17 118
+ 2817 1
+ 1 2817
= 2818 2819
spec 15 2812 578
spec 2820 51 2821
+ 1 51
= 2782 2823
* 118 1
* 1 118
= 2825 2826
spec 63 103 578
spec 2827 5 2828
refl 2804
law 2830
subst 2824 139 2812 2829 2831
subst 2815 2816 2813 2822 2832
subst 2814 2804 2813 2833 2831
s 2812
+ 2817 51
= 1 2836
= 2836 1
+ 2812 0
s 2839
+ 2817 0
s 2841
= 2842 167
add0 2812
law 2844
refl 2840
law 2846
subst 2843 2839 2812 2845 2847
addS 2812 0
law 2849
subst 2838 2840 2835 2848 2850
refl 2816
law 2852
subst 2837 2816 2835 2851 2853
= 206 167
refl 2778
law 2856
subst 2855 139 2812 2829 2857
subst 2808 2835 2816 2854 2858
subst 2808 2816 2813 2822 2859
subst 2808 2813 2804 2834 2860
mp 2807 2811 2861
mp 2791 2806 2862
+ 137 17
+ 2864 1
= 2865 2735
imp 2866 80
all 2867
imp 2868 80
= 2783 2864
imp 2870 80
all 2871
imp 2872 80
+ 2745 103
= 2797 2874
imp 2875 80
all 2876
imp 2877 80
+ 2874 1
= 2879 5
imp 2880 80
all 2881
imp 2882 80
imp 2883 2801
imp 2878 2884
+ 2764 51
+ 2886 1
= 2887 17
imp 2888 80
all 2889
imp 2890 80
= 2887 5
imp 2892 80
all 2893
imp 2894 80
imp 99 2895
imp 2891 2896
all 2897
+ 139 5
spec 116 2804 578
spec 2898 2899 2900
spec 2885 591 2901
= 138 137
imp 2903 80
all 2904
imp 2905 80
+ 2745 1
= 2907 2745
imp 2908 80
all 2909
imp 2910 80
+ 2745 5
= 2797 2912
imp 2913 80
all 2914
imp 2915 80
imp 528 2916
imp 2911 2917
+ 2764 1
= 2919 2764
imp 2920 80
all 2921
imp 2922 80
+ 2764 17
+ 2924 1
+ 2764 5
= 2925 2926
imp 2927 80
all 2928
imp 2929 80
imp 99 2930
imp 2923 2931
all 2932
* 479 226
+ 2934 1
= 2935 103
imp 2936 80
all 2937
imp 2938 80
+ 2934 17
+ 2940 1
= 2941 126
imp 2942 80
all 2943
imp 2944 80
imp 99 2945
imp 2939 2946
all 2947
all 2948
spec 135 139 578
spec 2949 139 2950
spec 2933 51 2951
spec 2918 5 2952
spec 83 139 578
mp 2906 2953 2954
mp 205 2955 578
mp 2873 2902 2956
= 2899 591
= 2864 1
imp 2959 2883
spec 101 2899 578
spec 2960 591 2961
+ 5 2812
= 1 2735
= 2735 1
+ 51 103
* 2966 5
+ 51 118
* 2968 17
= 2969 1
+ 344 139
+ 588 137
= 2972 1
+ 5 139
+ 17 137
= 2975 25
refl 2974
law 2977
subst 2976 139 2812 2829 2978
+ 1 137
= 2972 2980
spec 53 5 578
refl 2971
law 2983
subst 2981 344 5 2982 2984
subst 2973 2974 2963 2979 2985
* 2968 1
+ 52 2825
= 2987 2988
+ 51 5
* 2990 1
+ 52 56
= 2991 2992
all 2993
spec 77 51 578
spec 2994 103 2995
spec 2989 5 2996
subst 2970 2971 2963 2986 2997
* 1 17
= 2735 2999
= 195 1
+ 103 51
= 119 2173
spec 15 103 578
spec 3003 51 3004
+ 118 51
= 1 3006
= 3006 1
+ 103 0
s 3009
+ 118 0
s 3011
= 3012 167
add0 103
law 3014
refl 3010
law 3016
subst 3013 3009 103 3015 3017
addS 103 0
law 3019
subst 3008 3010 247 3018 3020
refl 3002
law 3022
subst 3007 3002 247 3021 3023
subst 3001 3002 2966 3005 3024
refl 591
law 3026
subst 3000 247 2966 3025 3027
subst 2965 2967 2963 2998 3028
subst 2964 591 2963 3029 3027
+ 2812 5
spec 2820 5 2821
= 2864 42
refl 2899
law 3034
subst 3033 139 2812 2829 3035
subst 2959 3031 2963 3032 3036
subst 2959 2963 591 3030 3037
mp 2958 2962 3038
mp 2869 2957 3039
mp 2787 2863 3040
mp 2744 2781 3041
= 1272 118
imp 3043 80
all 3044
imp 3045 80
= 2753 857
imp 3047 80
all 3048
imp 3049 80
imp 112 3050
imp 3046 3051
= 1380 226
imp 3053 80
all 3054
imp 3055 80
* 226 5
= 2572 3057
imp 3058 80
all 3059
imp 3060 80
imp 99 3061
imp 3056 3062
all 3063
= 2297 103
imp 3065 80
all 3066
imp 3067 80
= 2643 139
imp 3069 80
all 3070
imp 3071 80
imp 99 3072
imp 3068 3073
all 3074
all 3075
spec 148 247 578
spec 3076 17 3077
spec 3064 5 3078
spec 3052 1 3079
mp 200 3080 578
mp 99 3081 578
mp 2740 3042 3082
intro 3083
intro 3084
intro 3085
gen 3086
gen 3087
gen 3088
gen 3089
mp 218 2734 3090
intro 3091
= 151 17
imp 3093 80
all 3094
imp 3095 80
spec 163 5 578
= 386 17
imp 3098 80
all 3099
imp 3100 80
imp 99 1208
imp 3101 3102
spec 1221 1 1222
spec 3103 5 3104
imp 2024 80
imp 3106 1208
imp 112 3107
spec 189 5 578
spec 3108 1 3109
mp 99 3110 578
mp 182 3111 578
mp 186 3105 3112
mp 178 3113 578
mp 3096 3097 3114
intro 3115
dne 3116
intro 3117
intro 3118
gen 3119
gen 3120
mp 194 3092 3121
intro 3122
spec 172 1 578
mp 166 3124 578
spec 198 1 578
+ 195 5
= 3127 1
= 1 103
= 1 124
refl 126
law 3131
subst 3130 126 17 578 3132
refl 17
law 3134
subst 3129 17 126 3133 3135
= 3127 119
subst 750 5 167 578 752
+ 51 2174
+ 103 167
+ 118 6
= 1 3141
= 3141 1
+ 103 201
+ 118 2990
= 3145 1
+ 51 104
+ 118 5
+ 51 3148
= 3149 201
spec 3003 1 3004
refl 3147
law 3152
subst 3150 104 2174 3151 3153
+ 118 201
+ 51 119
= 3155 3156
+ 226 8
+ 226 1
+ 5 3159
= 3158 3160
all 3161
spec 34 103 578
spec 3162 51 3163
spec 3157 1 3164
subst 3146 3147 3139 3154 3165
= 3141 119
= 6 1
spec 15 1 578
spec 14 51 3169
+ 5 51
= 1 3171
= 3171 1
+ 1 0
s 3174
+ 5 0
s 3176
= 3177 167
add0 1
law 3179
refl 3175
law 3181
subst 3178 3174 1 3180 3182
addS 1 0
law 3184
subst 3173 3175 167 3183 3185
refl 2823
law 3187
subst 3172 2823 167 3186 3188
subst 3168 2823 201 3170 3189
refl 3140
law 3191
subst 3167 167 201 3190 3192
subst 3143 3144 3139 3166 3193
subst 3142 3140 3139 3194 3192
+ 2966 1
+ 2968 5
= 3197 1
+ 2968 1
= 3199 3156
+ 2990 1
+ 51 8
= 3201 3202
all 3203
spec 23 51 578
spec 3204 103 3205
spec 3200 1 3206
subst 3198 3147 3139 3154 3207
= 3127 13
refl 386
law 3210
subst 3209 247 2966 3025 3211
subst 3128 3196 3139 3208 3212
subst 3128 3139 3140 3195 3213
subst 3137 167 5 3138 3214
subst 3128 126 17 3136 3215
mp 3098 3126 3216
intro 3217
mp 200 578 3218
intro 3219
gen 3220
mp 170 3125 3221
intro 3222
dne 3223
mp 3101 578 3224
intro 3225
= 103 104
subst 657 1 0 578 661
= 1 3009
+ 17 0
add0 17
law 3231
refl 3230
law 3233
subst 3229 3230 17 3232 3234
subst 3227 0 1 3228 3235
subst 1883 25 5 578 3236
mp 37 578 3237
intro 3238
dne 3239
mp 3101 578 3240
intro 3241
mp 166 3226 3242
intro 3243
dne 3244
mp 3101 578 3245
intro 3246
gen 3247
mp 98 578 3248
intro 3249
dne 3250
intro 3251
intro 3252
gen 3253
gen 3254
mp 190 3123 3255
intro 3256
imp 186 80
= 8 150
imp 3259 80
all 3260
imp 3261 80
imp 3258 3262
all 3263
imp 180 3264
all 3265
imp 88 80
= 8 0
imp 3268 80
all 3269
imp 3270 80
imp 3267 3271
all 3272
ind 180
mp 88 578 1852
intro 3275
dne 3276
intro 3277
gen 3278
mp 3273 3274 3279
= 25 247
imp 3281 80
all 3282
imp 3283 80
= 8 195
imp 3285 80
all 3286
imp 3287 80
spec 157 1 578
spec 156 17 3289
= 119 5
imp 3291 80
all 3292
imp 3293 80
imp 3294 80
= 8 118
imp 3296 80
all 3297
imp 3298 80
imp 3295 3299
spec 3300 1 578
= 196 6
imp 3302 80
all 3303
imp 3304 80
imp 3294 3305
spec 157 17 578
spec 3306 1 3307
mp 112 3308 578
subst 1218 167 5 3138 3309
mp 3101 578 3310
intro 3311
mp 2716 3301 3312
mp 2195 3290 3313
subst 3288 167 5 3138 3314
mp 3284 578 3315
intro 3316
gen 3317
mp 170 3125 3318
intro 3319
dne 3320
mp 3262 578 3321
intro 3322
= 8 247
imp 3324 80
all 3325
imp 3326 80
spec 88 6 578
subst 3327 0 1 3228 3328
mp 3262 578 3329
intro 3330
mp 166 3323 3331
intro 3332
dne 3333
intro 3334
gen 3335
intro 3336
gen 3337
mp 3266 3280 3338
mp 181 3257 3339
intro 3340
= 167 0
imp 3342 80
= 6 167
imp 3344 80
all 3345
imp 3346 80
imp 3343 3347
imp 172 3348
all 3349
= 0 0
imp 3351 80
= 0 167
imp 3353 80
all 3354
imp 3355 80
imp 3352 3356
ind 172
refl 0
law 3359
mp 3351 578 3360
intro 3361
dne 3362
intro 3363
mp 3357 3358 3364
= 167 167
spec 3345 1 578
refl 167
law 3368
mp 3366 3367 3369
intro 3370
intro 3371
intro 3372
gen 3373
mp 3350 3365 3374
mp 173 3341 3375
intro 3376
nz 1
law 3378
+ 5 167
= 3380 3176
+ 1 6
= 3382 3174
= 6 0
imp 3383 3384
+ 1 150
= 3386 13
= 150 5
imp 3387 3388
all 3389
spec 46 167 578
spec 3390 0 3391
spec 3385 5 3392
+ 17 6
= 3394 1
+ 150 5
= 3396 1
= 1 3230
add0 5
law 3399
refl 3176
law 3401
subst 3398 3176 5 3400 3402
subst 3397 5 3176 3403 578
+ 51 13
= 1 3396
+ 51 17
+ 3407 5
= 3408 1
+ 51 18
= 3410 201
= 25 42
spec 15 5 578
spec 3412 1 3413
refl 3202
law 3415
subst 3411 8 13 3414 3416
+ 3407 1
+ 51 25
= 3418 3419
spec 3204 5 3205
spec 3420 1 3421
subst 3409 3202 3405 3417 3422
= 3396 13
spec 3412 51 3413
+ 17 51
= 1 3426
= 3426 1
s 3230
= 3429 167
refl 3177
law 3431
subst 3430 3176 5 3400 3432
addS 5 0
law 3434
subst 3428 3177 6 3433 3435
refl 3171
law 3437
subst 3427 3171 6 3436 3438
subst 1732 3171 2990 3425 3439
refl 7
law 3441
subst 3424 6 2990 3440 3442
subst 3397 3201 3405 3423 3443
subst 3406 7 3405 3444 3442
+ 5 201
+ 17 2990
= 3447 1
+ 17 201
= 3449 3419
+ 103 8
+ 5 104
= 3451 3452
all 3453
spec 34 5 578
spec 3454 51 3455
spec 3450 1 3456
subst 3448 3202 3405 3417 3457
= 3394 25
refl 3380
law 3460
subst 3459 167 201 3190 3461
subst 3395 3446 3405 3458 3462
subst 3395 3405 7 3445 3463
subst 3395 7 3176 3404 3464
mp 3381 3393 3465
mp 3342 3379 3466
mp 80 578 3467
intro 3468
gen 3469
mp 161 578 3470
intro 3471
dne 3472
intro 3473
gen 3474
mp 164 3377 3475
intro 3476
= 386 150
imp 3478 80
all 3479
imp 3480 80
spec 3479 1 578
+ 247 5
= 3483 167
= 1 126
refl 25
law 3486
subst 3485 25 5 578 3487
subst 750 5 25 3488 752
= 3483 1
+ 51 42
s 25
s 126
= 1 3493
= 3493 1
+ 42 51
+ 5 103
+ 3497 51
= 3498 1
+ 1 3407
= 3446 3202
spec 34 1 578
spec 33 51 3502
spec 3501 17 3503
+ 1 3426
+ 5 3002
= 3506 8
= 104 2174
spec 15 17 578
spec 3508 51 3509
refl 3505
law 3511
subst 3507 3426 3407 3510 3512
+ 3497 1
= 3514 3452
spec 23 1 578
spec 22 17 3516
spec 3515 51 3517
subst 3499 3505 3500 3513 3518
subst 3499 3500 3491 3504 3519
s 42
= 1 3498
+ 42 0
s 3523
+ 3497 0
s 3525
= 3526 167
add0 42
law 3528
refl 3524
law 3530
subst 3527 3523 42 3529 3531
addS 42 0
law 3533
subst 3499 3524 3521 3532 3534
refl 3496
law 3536
subst 3522 3496 3521 3535 3537
= 3493 167
spec 3508 1 3509
refl 3492
law 3541
subst 3539 25 42 3540 3542
subst 3495 3521 3496 3538 3543
subst 3495 3496 3491 3520 3544
subst 3494 3492 3491 3545 3542
+ 2966 5
= 3547 1
+ 51 126
= 3549 201
refl 3419
law 3551
subst 3550 25 42 3540 3552
= 3196 3147
spec 3204 17 3205
spec 3554 1 3555
subst 3548 3419 3491 3553 3556
= 3483 13
= 247 1
= 1 3002
= 3002 1
= 3010 167
refl 3429
law 3563
subst 3562 3230 17 3232 3564
addS 17 0
law 3566
subst 3561 3429 150 3565 3567
refl 3426
law 3569
subst 3560 3426 150 3568 3570
subst 3559 3426 3407 3510 3571
refl 151
law 3573
subst 3558 150 3407 3572 3574
subst 3490 3418 3491 3557 3575
subst 3490 3491 3492 3546 3576
subst 3484 25 5 3489 3577
mp 152 3482 3578
intro 3579
mp 3481 578 3580
intro 3581
gen 3582
mp 98 578 3583
intro 3584
dne 3585
intro 3586
gen 3587
gen 3588
mp 158 3477 3589
intro 3590
= 2907 137
imp 3592 80
all 3593
imp 3594 80
= 2919 2745
imp 3596 80
all 3597
imp 3598 80
+ 2812 2825
+ 2745 3600
= 3601 137
spec 3597 3600 578
+ 2817 61
+ 2764 3604
* 1 103
= 3605 3606
+ 226 5
+ 442 17
= 1 3609
refl 3608
law 3611
subst 3610 3608 118 578 3612
subst 2147 118 3608 3613 2149
* 3609 5
+ 2817 3615
+ 2764 3616
* 3609 1
= 3617 3618
= 1 3148
refl 104
law 3621
subst 3620 104 17 578 3622
subst 3129 17 104 3623 3135
= 3617 1
* 1 226
* 103 226
+ 2812 3627
+ 3626 3628
+ 61 3629
* 3608 104
* 3609 3148
= 1 3632
= 3632 1
+ 5 226
* 3635 2174
+ 17 442
+ 5 118
* 3637 3638
= 3639 1
+ 61 2812
+ 3626 3627
+ 3641 3642
* 5 17
+ 3644 2817
* 5 442
* 118 442
+ 3646 3647
+ 3645 3648
= 3649 1
+ 2812 3642
+ 61 3651
+ 2817 3648
+ 3644 3653
+ 3644 1
= 3654 3655
+ 3646 1
+ 2817 3657
+ 3646 2818
= 3658 3659
+ 3627 8
+ 3627 1
+ 5 3662
= 3661 3663
all 3664
spec 34 2812 578
spec 3665 3626 3666
spec 3660 3627 3667
refl 3652
law 3669
subst 3656 3651 3629 3668 3670
+ 3645 1
+ 3644 2818
= 3672 3673
* 17 103
+ 3675 5
+ 3676 1
+ 3675 8
= 3677 3678
all 3679
spec 23 61 578
spec 3680 2812 3681
spec 3674 3642 3682
subst 3650 3652 3630 3671 3683
* 5 2174
* 226 2174
+ 3685 3686
* 17 3638
* 442 3638
+ 3688 3689
= 3690 1
+ 3641 3686
+ 3645 3689
= 3693 3672
= 3689 1
* 226 1
+ 3696 2745
* 442 5
+ 3698 2764
= 3699 1
+ 3626 2745
+ 3646 2764
= 3702 3657
* 442 1
* 1 442
= 3704 3705
spec 63 226 578
spec 3706 103 3707
refl 3701
law 3709
subst 3703 2745 3627 3708 3710
+ 1 2764
= 3699 3712
spec 3706 1 3707
refl 3697
law 3715
subst 3713 3696 3626 3714 3716
subst 3700 3701 3642 3711 3717
* 442 8
+ 3698 3704
= 3719 3720
* 479 8
* 479 5
* 479 1
+ 3723 3724
= 3722 3725
all 3726
spec 71 226 578
spec 3727 1 3728
spec 3721 103 3729
subst 3695 3697 3642 3718 3730
refl 3692
law 3732
subst 3694 3686 3642 3731 3733
+ 1 3689
= 3690 3735
= 3688 1
+ 56 2812
+ 66 2817
= 3739 2819
= 67 2999
spec 63 5 578
spec 3741 1 3742
refl 3738
law 3744
subst 3740 56 61 3743 3745
* 103 8
* 103 1
+ 139 3748
= 3747 3749
all 3750
spec 71 5 578
spec 3751 1 3752
spec 69 103 3753
subst 3737 3738 3641 3746 3754
refl 3687
law 3756
subst 3736 3685 3641 3755 3757
subst 3691 3692 3643 3734 3758
* 3637 1
+ 67 3704
= 3760 3761
* 126 1
+ 3748 56
= 3763 3764
all 3765
spec 77 5 578
spec 3766 226 3767
spec 3762 2174 3768
subst 3640 3687 3643 3759 3769
subst 3640 3643 3630 3684 3770
* 3635 104
* 3637 3148
= 3773 3760
refl 3772
law 3775
subst 3774 104 2174 3151 3776
* 1 3148
= 3632 3778
+ 442 1
+ 1 442
= 3780 3781
spec 15 226 578
spec 3782 5 3783
refl 3631
law 3785
subst 3779 3608 3635 3784 3786
subst 3634 3772 3636 3777 3787
subst 3634 3636 3630 3771 3788
subst 3633 3631 3630 3789 3786
+ 3626 2812
+ 61 3791
+ 3627 3792
+ 3646 2817
+ 3644 3794
+ 3647 3795
= 3796 1
+ 3627 3791
+ 61 3798
+ 3647 3794
+ 3644 3800
= 3801 3655
= 3800 1
+ 3627 2812
+ 3626 3804
+ 3647 2817
+ 3646 3806
= 3807 3657
+ 3647 1
+ 1 3647
= 3809 3810
spec 15 3627 578
spec 3811 2812 3812
refl 3805
law 3814
subst 3808 3804 3628 3813 3815
+ 3647 3657
+ 3646 3809
= 3817 3818
* 226 479
+ 3820 8
+ 3820 1
+ 5 3822
= 3821 3823
all 3824
spec 34 3627 578
spec 3825 3626 3826
spec 3819 2812 3827
subst 3803 3805 3629 3816 3828
refl 3799
law 3830
subst 3802 3798 3629 3829 3831
+ 3647 3655
+ 3644 3809
= 3833 3834
spec 3825 61 3826
spec 3835 3791 3836
subst 3797 3799 3630 3832 3837
* 3608 1
+ 2812 3839
+ 3627 3840
+ 3647 3616
= 3842 3809
= 3616 1
+ 61 3626
+ 2812 3845
+ 3644 3646
+ 2817 3847
= 3848 1
+ 2812 3626
+ 61 3850
+ 2817 3646
+ 3644 3852
= 3853 3655
spec 2820 3626 2821
refl 3851
law 3856
subst 3854 3850 3791 3855 3857
+ 2817 3655
= 3859 3673
spec 3665 61 3666
spec 3860 3626 3861
subst 3849 3851 3792 3858 3862
= 3616 2818
= 3615 1
* 3635 1
* 3637 5
= 3867 1
+ 56 3696
+ 66 3698
= 3870 1
+ 61 3696
+ 3644 3698
= 3873 3655
refl 3872
law 3875
subst 3874 3696 3626 3714 3876
+ 1 3698
= 3870 3878
refl 3869
law 3880
subst 3879 56 61 3743 3881
subst 3871 3872 3845 3877 3882
spec 3762 1 3768
subst 3868 3869 3845 3883 3884
= 3615 61
refl 3839
law 3887
subst 3886 3608 3635 3784 3888
subst 3865 3866 3845 3885 3889
refl 3840
law 3891
subst 3864 3839 3845 3890 3892
subst 3844 3846 3792 3863 3893
refl 3841
law 3895
subst 3843 3840 3792 3894 3896
+ 1 3616
= 3617 3898
+ 2745 3840
refl 3900
law 3901
subst 3899 2745 3627 3708 3902
subst 3625 3841 3793 3897 3903
subst 3625 3793 3630 3838 3904
subst 3625 3630 3631 3790 3905
subst 3619 104 17 3624 3906
subst 3607 3608 118 3614 3907
mp 3602 3603 3908
intro 3909
mp 3599 578 3910
intro 3911
gen 3912
mp 107 578 3913
intro 3914
dne 3915
mp 3595 578 3916
intro 3917
gen 3918
mp 122 578 3919
intro 3920
dne 3921
intro 3922
intro 3923
gen 3924
gen 3925
gen 3926
gen 3927
mp 149 3591 3928
intro 3929
+ 226 103
+ 3931 1
= 3932 124
imp 3933 80
all 3934
imp 3935 80
+ 442 118
+ 3937 1
= 3938 3931
imp 3939 80
all 3940
imp 3941 80
+ 3931 8
= 3943 124
spec 3940 8 578
+ 3937 18
= 3946 2174
+ 3609 1
= 3946 3948
= 3946 1
+ 103 226
+ 5 3951
+ 1 3952
+ 3608 104
+ 3609 3148
= 1 3955
= 3955 1
+ 3635 2174
+ 3637 3638
= 3959 1
+ 1 3951
+ 5 3961
spec 3454 1 3455
spec 32 3951 3963
+ 226 2174
+ 5 3965
+ 442 3638
+ 17 3967
= 3968 25
= 3967 1
+ 1 3931
+ 5 3937
= 3972 8
spec 3782 103 3783
refl 3971
law 3975
subst 3973 3931 3951 3974 3976
+ 442 8
+ 5 3780
= 3978 3979
+ 479 8
+ 5 1191
= 3981 3982
all 3983
spec 34 226 578
spec 3984 1 3985
spec 3980 103 3986
subst 3970 3971 3961 3977 3987
refl 3966
law 3989
subst 3969 3965 3961 3988 3990
+ 3637 1
+ 17 3780
= 3992 3993
+ 126 1
= 3995 3451
all 3996
spec 23 5 578
spec 3997 226 3998
spec 3994 2174 3999
subst 3960 3966 3962 3991 4000
subst 3960 3962 3953 3964 4001
+ 3635 104
+ 3637 3148
= 4004 3992
refl 4003
law 4006
subst 4005 104 2174 3151 4007
+ 1 3148
= 3955 4009
refl 3954
law 4011
subst 4010 3608 3635 3784 4012
subst 3957 4003 3958 4008 4013
subst 3957 3958 3953 4002 4014
subst 3956 3954 3953 4015 4012
+ 3951 13
+ 118 442
+ 5 17
+ 4018 4019
= 4020 1
+ 1 3635
+ 103 4022
+ 5 3637
+ 118 4024
= 4025 1
+ 103 3635
+ 1 4027
+ 118 3637
+ 5 4029
= 4030 8
+ 118 25
+ 17 119
= 4032 4033
spec 3162 5 3163
spec 4034 226 4035
refl 4028
law 4037
subst 4031 4027 3952 4036 4038
+ 118 8
+ 5 119
= 4040 4041
spec 3162 1 3163
spec 4042 3635 4043
subst 4026 4028 3953 4039 4044
+ 226 13
+ 103 4046
+ 442 4019
+ 118 4048
= 4049 119
= 4048 1
+ 1 3608
+ 5 3609
= 4053 8
refl 4052
law 4055
subst 4054 3608 3635 3784 4056
spec 3980 5 3986
subst 4051 4052 4022 4057 4058
refl 4047
law 4060
subst 4050 4046 4022 4059 4061
+ 4018 1
+ 118 3780
= 4063 4064
+ 3608 1
= 4066 3158
all 4067
spec 23 103 578
spec 4068 226 4069
spec 4065 13 4070
subst 4021 4047 4023 4062 4071
subst 4021 4023 3953 4045 4072
+ 3951 8
+ 4018 18
= 4075 4063
refl 4074
law 4077
subst 4076 8 13 3414 4078
+ 1 18
= 3946 4080
refl 3943
law 4082
subst 4081 3931 3951 3974 4083
subst 3950 4074 4017 4079 4084
subst 3950 4017 3953 4073 4085
subst 3950 3953 3954 4016 4086
subst 3949 104 17 3624 4087
subst 3947 3608 118 3614 4088
mp 3944 3945 4089
intro 4090
mp 3942 578 4091
intro 4092
gen 4093
mp 107 578 4094
intro 4095
dne 4096
mp 3936 578 4097
intro 4098
gen 4099
mp 122 578 4100
intro 4101
dne 4102
intro 4103
intro 4104
gen 4105
gen 4106
gen 4107
gen 4108
mp 136 3930 4109
intro 4110
= 119 17
imp 4112 80
all 4113
imp 4114 80
= 3159 103
imp 4116 80
all 4117
imp 4118 80
= 4040 17
spec 4117 8 578
+ 226 18
= 4122 1
= 4122 13
= 1 118
+ 226 17
= 1 4126
refl 3148
law 4128
subst 4127 3148 103 578 4129
refl 103
law 4131
subst 4125 103 3148 4130 4132
+ 1 3638
+ 3148 1
+ 4126 5
= 1 4136
= 4136 1
+ 3638 1
+ 17 226
+ 4140 5
= 4141 1
+ 5 2173
spec 32 118 3963
+ 17 3608
= 4145 25
= 3159 2178
spec 15 118 578
spec 4147 1 4148
refl 4041
law 4150
subst 4146 119 2173 4149 4151
+ 4140 1
+ 17 3159
= 4153 4154
spec 3997 118 3998
spec 4155 1 4156
subst 4142 4041 4143 4152 4157
subst 4142 4143 4134 4144 4158
= 4136 13
spec 4147 5 4148
refl 4135
law 4162
subst 4160 3148 3638 4161 4163
subst 4138 4139 4134 4159 4164
subst 4137 4135 4134 4165 4163
+ 118 13
+ 226 4019
= 4168 1
+ 5 4126
= 4170 8
refl 4009
law 4172
subst 4171 3148 3638 4161 4173
all 3980
spec 34 118 578
spec 4175 1 4176
spec 3161 5 4177
subst 4169 4009 4134 4174 4178
= 4122 3159
refl 4040
law 4181
subst 4180 8 13 3414 4182
subst 4123 4167 4134 4179 4183
subst 4123 4134 4135 4166 4184
subst 4124 3148 103 4133 4185
subst 4123 104 17 3624 4186
mp 4120 4121 4187
intro 4188
mp 4119 578 4189
intro 4190
gen 4191
mp 107 578 4192
intro 4193
dne 4194
mp 4115 578 4195
intro 4196
gen 4197
mp 107 578 4198
intro 4199
dne 4200
intro 4201
intro 4202
gen 4203
gen 4204
gen 4205
mp 117 4111 4206
intro 4207
= 3176 1
spec 97 0 578
= 3230 1
subst 4211 5 1 578 3400
mp 4209 4210 4212
intro 4213
intro 4214
gen 4215
gen 4216
mp 102 4208 4217
intro 4218
= 2823 167
spec 91 51 578
= 1 6
subst 4222 167 201 3190 3369
subst 3173 201 167 4223 3170
mp 4220 4221 4224
intro 4225
gen 4226
mp 94 4219 4227
intro 4228
spec 86 1 578
spec 3 1 578
mp 3 4230 4231
intro 4232
gen 4233
mp 89 4229 4234
intro 4235
= 3174 1
spec 81 0 578
mp 4237 4238 3180
intro 4239
gen 4240
mp 84 4236 4241
intro 4242
+ 103 17
* 4244 5
= 4245 1
* 1 18
* 5 4244
= 4248 1
+ 2999 61
+ 2812 3644
= 4251 1
+ 67 61
+ 139 3644
+ 139 1
= 4254 4255
spec 63 1 578
spec 62 5 4257
refl 4253
law 4259
subst 4256 61 56 4258 4260
+ 1 3644
= 4251 4262
spec 62 17 4257
refl 4250
law 4265
subst 4263 2999 67 4264 4266
subst 4252 4253 74 4261 4267
* 5 104
+ 2812 56
= 4269 4270
spec 71 1 578
spec 70 17 4272
spec 4271 5 4273
subst 4249 4250 74 4268 4274
* 4244 1
* 1 4244
= 4276 4277
spec 63 18 578
spec 4278 1 4279
subst 4246 4247 74 4275 4280
gen 4281
gen 4282
gen 4283
mp 78 4243 4284
intro 4285
* 17 3380
* 17 167
+ 66 4288
= 4287 4289
imp 69 4290
all 4291
* 5 3174
* 5 0
+ 56 4294
= 4293 4295
ind 69
* 17 3176
= 4298 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 4302 4303
* 17 0
= 1 4305
mul0 5
law 4307
refl 4294
law 4309
subst 4306 4294 0 4308 4310
refl 4301
law 4312
subst 4304 0 4294 4311 4313
= 1 4302
add0 56
law 4316
subst 4315 4301 56 4317 4313
subst 4300 4301 4295 4314 4318
= 4298 67
refl 4293
law 4321
subst 4320 3174 1 3180 4322
subst 4299 56 4295 4319 4323
mp 4296 4297 4324
* 103 3394
= 4326 1
* 17 9
s 18
* 103 4329
= 4330 1
+ 65 17
* 103 18
+ 4333 103
= 4334 1
+ 68 17
* 103 17
+ 4337 139
+ 4338 103
= 4339 1
+ 67 17
+ 66 4341
+ 139 103
+ 4337 4343
+ 4337 1
= 4344 4345
* 103 6
= 1 4347
mulS 17 1
law 4349
refl 4288
law 4351
subst 4348 4288 4341 4350 4352
refl 4342
law 4354
subst 4346 4341 4288 4353 4355
+ 4338 1
+ 4337 4255
= 4357 4358
* 118 103
+ 4360 5
+ 4361 1
+ 4360 8
= 4362 4363
all 4364
spec 23 66 578
spec 4365 67 4366
spec 4359 17 4367
subst 4340 4342 4289 4356 4368
= 4334 2174
refl 4332
law 4371
subst 4370 65 68 578 4372
subst 4335 4336 4289 4369 4373
mulS 17 8
law 4375
subst 4331 4332 4289 4374 4376
= 4326 3748
addS 5 1
law 4379
refl 4287
law 4381
subst 4378 3380 9 4380 4382
subst 4327 4328 4289 4377 4383
intro 4384
gen 4385
mp 4292 4325 4386
gen 4387
gen 4388
mp 72 4286 4389
intro 4390
* 5 167
= 4392 1498
imp 62 4393
all 4394
* 1 0
= 4396 48
ind 62
= 4294 1
* 0 5
= 1 4400
spec 49 1 578
refl 48
law 4403
subst 4401 48 0 4402 4404
mul0 1
law 4406
subst 4399 0 48 4405 4407
mp 4397 4398 4408
* 17 6
= 4410 1
+ 56 5
+ 66 17
= 4413 1
+ 61 5
* 6 17
= 1 4416
spec 59 1 578
spec 58 5 4418
refl 1498
law 4420
subst 4417 1498 4415 4419 4421
= 4413 42
refl 4412
law 4424
subst 4423 56 61 578 4425
subst 4414 4415 1498 4422 4426
mulS 5 1
law 4428
subst 4411 4412 1498 4427 4429
intro 4430
gen 4431
mp 4395 4409 4432
gen 4433
mp 64 4391 4434
intro 4435
* 6 167
+ 4392 167
= 4437 4438
imp 58 4439
all 4440
+ 4396 0
= 1657 4442
ind 58
= 1661 1
= 0 1
+ 4294 0
= 1 4447
add0 4396
law 4449
refl 4442
law 4451
subst 4448 4442 4396 4450 4452
= 1 4294
refl 4396
law 4455
subst 4454 4396 0 4407 4456
subst 4446 4396 4442 4453 4457
subst 4445 0 4442 4458 1665
mp 4443 4444 4459
* 150 6
= 4461 1
+ 363 150
= 4463 1
+ 57 6
+ 66 5
+ 4466 150
= 4467 1
+ 57 5
s 4469
+ 4466 17
s 4471
= 4472 1
+ 4412 1
s 4474
+ 4413 5
s 4476
= 4477 1
+ 4412 167
+ 4413 6
= 4480 3382
= 1 4410
refl 4392
law 4483
subst 4482 4392 4412 4429 4484
refl 4479
law 4486
subst 4481 4412 4392 4485 4487
= 1 4480
addS 4412 1
law 4490
subst 4489 4479 4475 4491 4487
subst 4478 4479 4438 4488 4492
= 4472 167
+ 4466 1
+ 4303 5
= 4495 4496
+ 4337 5
+ 4498 1
+ 4345 5
= 4499 4500
all 4501
spec 29 56 578
spec 4502 1 4503
spec 4497 5 4504
refl 4470
law 4506
subst 4494 4469 4474 4505 4507
subst 4473 4475 4438 4493 4508
addS 57 5
law 4510
subst 4468 4470 4438 4509 4511
= 4463 3386
subst 4513 55 57 578 1803
subst 4464 4465 4438 4512 4514
mulS 6 1
law 4516
subst 4462 1801 4438 4515 4517
intro 4518
gen 4519
mp 4441 4460 4520
gen 4521
mp 60 4436 4522
intro 4523
* 51 167
= 4525 167
imp 53 4526
all 4527
* 51 0
= 4529 0
ind 53
mul0 51
law 4532
mp 4530 4531 4533
* 51 6
= 4535 1
+ 52 51
+ 344 51
= 4538 1
+ 52 0
s 4540
+ 344 0
s 4542
= 4543 1
s 52
= 345 167
refl 4545
law 4547
subst 4546 52 1 578 4548
= 4543 167
add0 52
law 4551
refl 4541
law 4553
subst 4550 4540 52 4552 4554
subst 4544 4545 167 4549 4555
addS 52 0
law 4557
subst 4539 4541 167 4556 4558
mulS 51 1
law 4560
subst 4536 4537 167 4559 4561
intro 4562
gen 4563
mp 4528 4534 4564
mp 54 4524 4565
intro 4566
* 0 167
= 4568 0
imp 49 4569
all 4570
* 0 0
= 4572 0
ind 49
mul0 0
law 4575
mp 4573 4574 4576
* 0 6
= 4578 1
+ 48 0
+ 4400 0
= 4581 1
add0 48
law 4583
subst 4582 48 0 578 4584
mulS 0 1
law 4586
subst 4579 4580 0 4585 4587
intro 4588
gen 4589
mp 4571 4577 4590
mp 50 4567 4591
intro 4592
= 104 25
imp 4594 2171
= 119 8
= 118 5
imp 4596 4597
all 4598
spec 40 17 578
spec 4599 5 4600
spec 4595 1 4601
= 126 1
= 3497 1
spec 14 5 3169
subst 4604 13 8 4605 578
subst 4603 42 8 4606 3540
mp 36 4602 4607
intro 4608
gen 4609
gen 4610
gen 4611
mp 47 4593 4612
intro 4613
+ 17 167
= 4615 3380
imp 4616 37
imp 38 4617
all 4618
= 3176 3174
imp 4620 95
ind 38
subst 4211 3174 1 3180 578
subst 2024 3176 1 4623 3403
intro 4624
mp 4621 4622 4625
= 3492 9
inj 25 8
law 4628
+ 103 6
= 4630 1
subst 4631 3380 9 4380 578
= 1 4630
addS 17 1
law 4634
refl 4615
law 4636
subst 4633 4615 3492 4635 4637
subst 3495 4615 9 4632 4638
mp 4627 4629 4639
mp 36 578 4640
intro 4641
intro 4642
gen 4643
mp 4619 4626 4644
gen 4645
gen 4646
mp 41 4614 4647
intro 4648
+ 103 18
= 4650 1
+ 4244 5
= 4652 1
+ 4019 1
+ 17 103
+ 4655 1
+ 17 104
= 4656 4657
spec 3997 17 3998
spec 4658 1 4659
= 4652 13
spec 3508 5 3509
refl 19
law 4663
subst 4661 18 4019 4662 4664
subst 4653 4654 31 4660 4665
= 1 4652
+ 4244 1
+ 103 25
= 4668 4669
= 4135 4040
all 4671
spec 23 17 578
spec 4672 5 4673
spec 4670 1 4674
subst 4667 19 20 4675 4664
subst 4651 19 31 4666 4676
gen 4677
gen 4678
gen 4679
mp 35 4649 4680
intro 4681
+ 17 13
+ 126 17
= 1 4684
spec 4672 1 4673
spec 3996 5 4686
refl 26
law 4688
subst 4685 26 4683 4687 4689
= 4650 104
refl 20
law 4692
subst 4691 8 13 3414 4693
subst 4651 4683 26 4690 4694
subst 4653 20 26 4695 4675
gen 4696
gen 4697
gen 4698
mp 30 4682 4699
intro 4700
+ 18 167
+ 17 3380
= 4702 4703
imp 21 4704
all 4705
+ 8 0
+ 5 3174
= 4707 4708
ind 21
+ 18 0
= 4711 1
= 18 25
= 1 3176
refl 3174
law 4715
subst 4714 3174 1 3180 4716
refl 8
law 4718
subst 4713 1 3174 4717 4719
add0 8
law 4721
subst 4712 8 4708 4720 4722
mp 4709 4710 4723
+ 4244 6
= 4725 1
s 19
s 4652
= 4728 1
s 20
s 4650
= 4731 1
+ 17 9
+ 103 4329
= 4734 104
= 1 3394
subst 4736 3380 9 4380 3461
refl 4733
law 4738
subst 4735 9 3380 4737 4739
= 1 4734
addS 17 8
law 4742
subst 4741 4733 4730 4743 4739
subst 4732 4733 4703 4740 4744
= 4728 167
refl 4727
law 4747
subst 4746 19 20 578 4748
subst 4729 4730 4703 4745 4749
addS 18 1
law 4751
subst 4726 4727 4703 4750 4752
intro 4753
gen 4754
mp 4706 4724 4755
gen 4756
gen 4757
mp 24 4701 4758
intro 4759
+ 167 5
= 3380 4761
imp 14 4762
all 4763
= 3174 2
ind 14
+ 0 5
= 1 4767
refl 2
law 4769
subst 4768 2 1 4231 4770
subst 4209 1 2 4771 3180
mp 4765 4766 4772
= 4329 1
s 13
+ 6 17
= 1 4776
spec 11 1 578
spec 10 5 4778
refl 4761
law 4780
subst 4777 4761 4775 4779 4781
= 4329 167
refl 9
law 4784
subst 4783 8 13 578 4785
subst 4774 4775 4761 4782 4786
subst 3395 9 4761 4787 4380
intro 4788
gen 4789
mp 4764 4773 4790
gen 4791
mp 16 4760 4792
intro 4793
+ 6 167
s 3380
= 4795 4796
imp 10 4797
all 4798
+ 167 0
= 4800 3175
ind 10
+ 6 0
= 4803 1
subst 3344 1 3174 4717 3369
add0 167
law 4806
subst 4804 167 3175 4805 4807
mp 4801 4802 4808
+ 150 6
= 4810 1
s 7
s 3396
= 4813 1
s 9
s 4329
= 4816 167
refl 4815
law 4818
subst 4817 9 3380 4737 4819
= 4813 167
refl 4812
law 4822
subst 4821 7 9 578 4823
subst 4814 4815 4796 4820 4824
addS 6 1
law 4826
subst 4811 4812 4796 4825 4827
intro 4828
gen 4829
mp 4799 4809 4830
gen 4831
mp 12 4794 4832
intro 4833
+ 0 167
= 4835 167
imp 3 4836
all 4837
+ 0 0
= 4839 0
ind 3
add0 0
law 4842
mp 4840 4841 4843
+ 0 6
= 4845 1
s 2
s 4767
= 4848 167
refl 4847
law 4850
subst 4849 2 1 578 4851
addS 0 1
law 4853
subst 4846 4847 167 4852 4854
intro 4855
gen 4856
mp 4838 4844 4857
mp 4 4834 4858"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 9 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = ((Nat.succ n0) * n1)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = ((Nat.succ n0) * n1))))))) :=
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
