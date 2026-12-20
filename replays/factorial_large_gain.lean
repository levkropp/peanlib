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
+ 1 3
v n3
= 11 12
imp 13 7
all 14
imp 15 7
v n1
* 1 17
s 18
= 4 19
imp 20 7
all 21
imp 22 7
v n2
* 3 19
+ 25 1
= 24 26
imp 27 7
all 28
imp 29 7
imp 30 7
imp 23 31
imp 32 7
s 24
+ 34 3
v n7
= 35 36
imp 37 7
all 38
imp 39 7
s 17
+ 41 3
* 34 12
s 43
= 42 44
imp 45 7
all 46
imp 47 7
* 3 44
+ 49 17
= 5 50
imp 51 7
all 52
imp 53 7
imp 54 7
imp 48 55
imp 56 7
* 34 17
s 58
+ 59 3
s 34
* 61 12
s 62
= 60 63
imp 64 7
all 65
imp 66 7
* 3 63
+ 68 58
= 5 69
imp 70 7
all 71
imp 72 7
imp 73 7
imp 67 74
imp 75 7
imp 57 76
imp 40 77
all 78
all 79
s 5
+ 81 3
v n5
s 83
* 84 17
s 85
= 82 86
imp 87 7
all 88
imp 89 7
* 3 86
+ 91 5
= 24 92
imp 93 7
all 94
imp 95 7
imp 96 7
imp 90 97
imp 98 7
imp 99 7
imp 80 100
imp 101 7
imp 102 7
imp 33 103
imp 104 7
imp 105 7
all 106
imp 107 7
imp 108 7
all 109
imp 110 7
v n8
+ 112 36
= 35 113
imp 114 7
all 115
imp 116 7
imp 117 77
all 118
all 119
s 12
+ 121 3
v n6
+ 123 83
s 124
* 125 17
s 126
= 122 127
imp 128 7
all 129
imp 130 7
* 3 127
+ 132 12
= 24 133
imp 134 7
all 135
imp 136 7
imp 137 7
imp 131 138
imp 139 7
imp 140 7
imp 120 141
imp 142 7
imp 143 7
imp 33 144
imp 145 7
imp 146 7
all 147
imp 148 7
imp 149 7
all 150
imp 151 7
+ 5 24
s 153
+ 154 3
= 155 17
imp 156 7
all 157
imp 158 7
imp 152 159
imp 111 160
imp 16 161
imp 10 162
all 163
all 164
all 165
all 166"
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
+ 129 1
= 153 18
imp 154 83
all 155
imp 156 83
imp 157 111
all 158
all 159
all 160
s 17
+ 162 1
= 163 6
imp 164 83
all 165
imp 166 83
imp 102 167
all 168
all 169
= 7 5
imp 171 83
all 172
imp 173 83
imp 174 83
all 175
= 163 5
imp 177 83
all 178
imp 179 83
imp 98 83
imp 180 181
all 182
all 183
= 1 0
imp 185 83
s 1
= 5 187
imp 188 83
all 189
imp 190 83
imp 186 191
all 192
imp 102 83
= 8 17
imp 195 83
all 196
imp 197 83
imp 194 198
all 199
all 200
imp 181 180
imp 102 202
all 203
all 204
imp 198 98
imp 102 206
all 207
all 208
+ 51 1
= 210 5
imp 211 83
all 212
imp 213 83
imp 214 191
all 215
= 210 6
imp 217 83
all 218
imp 219 83
all 220
s 106
= 7 222
imp 223 83
all 224
imp 225 83
* 222 1
+ 227 5
= 228 17
imp 229 83
all 230
imp 231 83
imp 232 83
imp 226 233
imp 234 83
imp 235 83
all 236
imp 237 83
all 238
all 239
* 162 106
s 241
= 7 242
imp 243 83
all 244
imp 245 83
* 242 1
+ 247 5
= 248 121
imp 249 83
all 250
imp 251 83
imp 252 83
imp 246 253
imp 254 83
* 1 242
+ 256 5
= 121 257
imp 258 83
all 259
imp 260 83
imp 261 83
imp 246 262
imp 263 83
imp 255 264
all 265
all 266
all 267
all 268
imp 264 83
all 270
imp 271 83
all 272
all 273
all 274
= 7 17
imp 276 83
all 277
imp 278 83
imp 194 279
all 280
all 281
s 121
+ 283 1
v n5
s 285
= 284 286
imp 287 83
all 288
imp 289 83
* 283 5
+ 291 106
= 292 285
* 283 1
+ 294 17
= 295 285
imp 296 198
imp 293 297
imp 290 298
all 299
all 300
all 301
all 302
all 303
all 304
= 163 222
imp 306 83
all 307
imp 308 83
+ 227 17
= 310 121
imp 311 83
all 312
imp 313 83
imp 314 83
imp 309 315
imp 316 83
= 228 121
imp 318 83
all 319
imp 320 83
imp 321 83
imp 226 322
imp 323 83
imp 324 98
imp 317 325
all 326
all 327
all 328
all 329
imp 264 255
all 331
all 332
all 333
all 334
* 222 121
s 336
= 163 337
imp 338 83
all 339
imp 340 83
* 1 337
+ 342 17
= 285 343
imp 344 83
all 345
imp 346 83
imp 347 83
imp 341 348
imp 349 83
= 7 337
imp 351 83
all 352
imp 353 83
+ 342 5
= 285 355
imp 356 83
all 357
imp 358 83
imp 359 83
imp 354 360
imp 361 83
imp 362 98
imp 350 363
all 364
all 365
all 366
all 367
all 368
s 51
+ 370 1
* 51 5
s 372
= 371 373
imp 374 83
all 375
imp 376 83
* 1 373
+ 378 51
= 17 379
imp 380 83
all 381
imp 382 83
imp 383 83
imp 377 384
imp 385 83
v n6
s 387
= 163 388
imp 389 83
all 390
imp 391 83
* 162 5
s 393
+ 394 1
s 162
* 396 106
s 397
= 395 398
imp 399 83
all 400
imp 401 83
* 1 398
+ 403 393
= 121 404
imp 405 83
all 406
imp 407 83
imp 408 83
imp 402 409
imp 410 83
imp 264 411
imp 392 412
all 413
all 414
+ 222 1
s 283
* 417 5
s 418
= 416 419
imp 420 83
all 421
imp 422 83
* 1 419
+ 424 106
= 17 425
imp 426 83
all 427
imp 428 83
imp 429 83
imp 423 430
imp 431 83
imp 432 83
imp 415 433
imp 434 83
imp 435 83
imp 386 436
imp 437 83
imp 438 83
all 439
imp 440 83
imp 441 83
all 442
imp 443 83
v n7
= 163 445
imp 446 83
all 447
imp 448 83
imp 449 412
all 450
all 451
* 286 5
s 453
= 416 454
imp 455 83
all 456
imp 457 83
* 1 454
+ 459 106
= 17 460
imp 461 83
all 462
imp 463 83
imp 464 83
imp 458 465
imp 466 83
imp 467 83
imp 452 468
imp 469 83
imp 470 83
imp 386 471
imp 472 83
imp 473 83
all 474
imp 475 83
imp 476 83
all 477
imp 478 83
* 162 1
= 5 480
imp 481 83
imp 479 482
imp 483 83
imp 484 83
all 485
imp 486 83
imp 444 487
all 488
all 489
= 163 0
imp 491 83
all 492
imp 493 83
imp 494 412
all 495
all 496
= 416 373
imp 498 83
all 499
imp 500 83
+ 378 106
= 17 502
imp 503 83
all 504
imp 505 83
imp 506 83
imp 501 507
imp 508 83
imp 509 83
imp 497 510
imp 511 83
imp 512 83
imp 386 513
imp 514 83
imp 515 83
all 516
imp 517 83
imp 518 83
all 519
imp 520 83
= 1 51
imp 521 522
all 523
= 284 454
imp 525 83
all 526
imp 527 83
+ 459 121
= 17 529
imp 530 83
all 531
imp 532 83
imp 533 83
imp 528 534
imp 535 83
imp 536 83
imp 452 537
imp 538 83
imp 539 83
imp 386 540
imp 541 83
imp 542 83
all 543
imp 544 83
imp 545 83
all 546
imp 547 83
imp 479 98
imp 548 549
all 550
all 551
all 552
= 284 106
imp 554 83
all 555
imp 556 83
= 210 17
imp 558 83
all 559
imp 560 83
s 140
+ 562 1
= 563 142
imp 564 83
all 565
imp 566 83
imp 102 567
imp 561 568
imp 557 569
all 570
all 571
all 572
all 573
= 210 69
imp 575 83
all 576
imp 577 83
imp 214 578
imp 561 579
all 580
all 581
= 163 387
imp 583 83
all 584
imp 585 83
imp 586 412
all 587
all 588
s 291
= 416 590
imp 591 83
all 592
imp 593 83
* 1 590
+ 595 106
= 17 596
imp 597 83
all 598
imp 599 83
imp 600 83
imp 594 601
imp 602 83
imp 603 83
imp 589 604
imp 605 83
imp 606 83
imp 386 607
imp 608 83
imp 609 83
all 610
imp 611 83
imp 612 83
all 613
imp 614 83
imp 615 214
all 616
all 617
= 7 393
imp 619 83
all 620
imp 621 83
imp 615 622
imp 561 623
all 624
all 625
v n8
+ 387 627
= 163 628
imp 629 83
all 630
imp 631 83
imp 632 412
all 633
all 634
+ 121 387
s 636
* 637 5
s 638
= 416 639
imp 640 83
all 641
imp 642 83
* 1 639
+ 644 106
= 17 645
imp 646 83
all 647
imp 648 83
imp 649 83
imp 643 650
imp 651 83
imp 652 83
imp 635 653
imp 654 83
imp 655 83
imp 386 656
imp 657 83
imp 658 83
all 659
imp 660 83
imp 661 83
all 662
imp 663 83
+ 17 106
+ 665 1
= 666 5
imp 667 83
all 668
imp 669 83
imp 664 670
all 671
all 672
imp 615 673
imp 561 674
all 675
all 676
= 371 17
imp 678 83
all 679
imp 680 83
s 6
+ 682 1
= 683 393
imp 684 83
all 685
imp 686 83
imp 615 687
imp 681 688
all 689
all 690
imp 167 102
all 692
all 693
= 121 187
imp 695 83
all 696
= 210 121
imp 698 83
all 699
imp 700 83
hyp
spec 215 106 702
= 371 121
imp 704 83
all 705
imp 706 83
= 210 370
imp 708 83
all 709
imp 710 83
= 371 5
imp 712 83
all 713
imp 714 83
imp 715 214
imp 711 716
imp 102 214
imp 561 718
all 719
spec 119 51 702
spec 720 370 721
spec 717 106 722
+ 51 51
= 724 370
spec 709 51 702
= 1 370
= 1 724
= 724 1
+ 51 0
s 730
= 731 187
add0 51
law 733
refl 731
law 735
subst 732 730 51 734 736
addS 51 0
law 738
subst 729 731 370 737 739
refl 724
law 741
subst 728 724 370 740 742
refl 370
law 744
subst 727 370 724 743 745
mp 725 726 746
intro 747
mp 711 723 748
mp 707 749 702
mp 701 703 750
+ 285 106
s 752
+ 753 1
= 754 17
imp 755 83
all 756
imp 757 83
v n9
+ 387 759
= 163 760
imp 761 83
all 762
imp 763 83
imp 764 412
all 765
all 766
+ 121 445
s 768
* 769 5
s 770
= 416 771
imp 772 83
all 773
imp 774 83
* 1 771
+ 776 106
= 17 777
imp 778 83
all 779
imp 780 83
imp 781 83
imp 775 782
imp 783 83
imp 784 83
imp 767 785
imp 786 83
imp 787 83
imp 386 788
imp 789 83
imp 790 83
all 791
imp 792 83
imp 793 83
all 794
imp 795 83
+ 5 121
s 797
* 798 1
= 17 799
imp 800 83
imp 796 801
imp 802 83
imp 803 83
all 804
+ 285 627
s 806
= 163 807
imp 808 83
all 809
imp 810 83
imp 811 412
all 812
all 813
+ 106 387
s 815
s 816
* 817 5
s 818
= 284 819
imp 820 83
all 821
imp 822 83
* 1 819
+ 824 121
= 17 825
imp 826 83
all 827
imp 828 83
imp 829 83
imp 823 830
imp 831 83
imp 832 83
imp 814 833
imp 834 83
imp 835 83
imp 386 836
imp 837 83
imp 838 83
all 839
imp 840 83
imp 841 83
all 842
imp 843 83
s 760
= 163 845
imp 846 83
all 847
imp 848 83
imp 849 412
all 850
all 851
s 769
* 853 5
s 854
= 416 855
imp 856 83
all 857
imp 858 83
* 1 855
+ 860 106
= 17 861
imp 862 83
all 863
imp 864 83
imp 865 83
imp 859 866
imp 867 83
imp 868 83
imp 852 869
imp 870 83
imp 871 83
imp 386 872
imp 873 83
imp 874 83
all 875
imp 876 83
imp 877 83
all 878
imp 879 83
v n10
+ 445 881
= 163 882
imp 883 83
all 884
imp 885 83
imp 886 412
all 887
all 888
* 807 5
s 890
= 416 891
imp 892 83
all 893
imp 894 83
* 1 891
+ 896 106
= 17 897
imp 898 83
all 899
imp 900 83
imp 901 83
imp 895 902
imp 903 83
imp 904 83
imp 889 905
imp 906 83
imp 907 83
imp 386 908
imp 909 83
imp 910 83
all 911
imp 912 83
imp 913 83
all 914
imp 915 83
+ 17 285
s 917
* 918 1
= 5 919
imp 920 83
imp 916 921
imp 922 83
imp 923 83
all 924
imp 925 83
imp 880 926
+ 1 106
spec 489 928 702
spec 927 5 929
= 163 285
imp 931 83
all 932
imp 933 83
imp 934 412
all 935
all 936
+ 286 1
* 222 5
s 939
= 938 940
imp 941 83
all 942
imp 943 83
* 1 940
+ 945 285
= 17 946
imp 947 83
all 948
imp 949 83
imp 950 83
imp 944 951
imp 952 83
imp 953 83
imp 937 954
imp 955 83
imp 956 83
imp 386 957
imp 958 83
imp 959 83
all 960
imp 961 83
imp 962 83
all 963
imp 964 83
+ 121 106
s 928
+ 285 121
= 968 1
+ 187 106
+ 6 121
= 971 1
+ 51 928
= 1 798
= 798 1
+ 928 51
+ 797 51
= 977 1
+ 51 106
+ 1 979
+ 5 210
+ 51 8
= 981 982
spec 34 1 702
spec 33 51 984
spec 983 106 985
+ 106 51
+ 1 987
+ 121 51
+ 5 989
= 990 8
+ 1 121
= 122 992
spec 15 106 702
spec 993 51 994
refl 988
law 996
subst 991 987 979 995 997
+ 797 1
+ 5 122
= 999 1000
spec 23 1 702
spec 22 106 1002
spec 1001 51 1003
subst 978 988 980 998 1004
subst 978 980 973 986 1005
= 1 977
+ 928 0
s 1008
+ 797 0
s 1010
= 1011 187
add0 928
law 1013
refl 1009
law 1015
subst 1012 1008 928 1014 1016
addS 928 0
law 1018
subst 978 1009 967 1017 1019
refl 976
law 1021
subst 1007 976 967 1020 1022
subst 975 976 973 1006 1023
refl 967
law 1025
subst 974 967 973 1024 1026
+ 210 106
+ 51 5
+ 1029 1
= 1030 982
all 1031
spec 23 51 702
spec 1032 1 1033
spec 1031 106 1034
= 971 992
= 6 1
+ 1 51
spec 15 1 702
spec 14 51 1039
+ 5 51
= 1 1041
= 1041 1
+ 1 0
s 1044
+ 5 0
s 1046
= 1047 187
add0 1
law 1049
refl 1045
law 1051
subst 1048 1044 1 1050 1052
addS 1 0
law 1054
subst 1043 1045 187 1053 1055
refl 1038
law 1057
subst 1042 1038 187 1056 1058
subst 1037 1038 210 1040 1059
refl 970
law 1061
subst 1036 187 210 1060 1062
subst 972 1028 973 1035 1063
subst 972 973 967 1027 1064
= 968 992
refl 966
law 1067
subst 1066 121 187 702 1068
subst 969 970 967 1065 1069
subst 965 966 967 1070 702
mp 844 930 1071
+ 387 121
s 1073
+ 1074 1
= 1075 106
imp 1076 83
all 1077
imp 1078 83
= 7 121
imp 1080 83
all 1081
imp 1082 83
+ 5 106
s 1084
+ 17 121
s 1086
= 1087 1
+ 6 106
+ 162 121
= 1090 992
= 1 387
refl 285
law 1093
subst 1092 285 6 702 1094
refl 1089
law 1096
subst 1091 6 285 1095 1097
+ 51 1084
= 1 1090
= 1090 1
+ 1029 106
+ 51 17
+ 1103 1
+ 51 25
= 1104 1105
spec 1032 5 1033
spec 1106 106 1107
= 162 1
= 25 42
spec 15 5 702
spec 1110 51 1111
+ 17 51
= 1 1113
= 1113 1
+ 17 0
s 1116
= 1117 187
add0 5
law 1119
refl 1047
law 1121
subst 1118 1046 5 1120 1122
addS 5 0
law 1124
subst 1115 1047 6 1123 1125
refl 1041
law 1127
subst 1114 1041 6 1126 1128
subst 1109 1041 1029 1112 1129
subst 1091 6 1029 1130 1097
subst 1101 1102 1099 1108 1131
subst 1100 1089 1099 1132 1097
+ 1084 51
+ 1086 51
= 1135 1
+ 5 979
+ 17 210
= 1138 1105
+ 106 8
+ 5 107
= 1140 1141
all 1142
spec 34 5 702
spec 1143 51 1144
spec 1139 106 1145
+ 5 987
+ 17 989
= 1148 25
refl 1147
law 1150
subst 1149 987 979 995 1151
+ 1086 1
+ 17 122
= 1153 1154
= 153 1140
all 1156
spec 23 5 702
spec 1157 106 1158
spec 1155 51 1159
subst 1136 1147 1137 1152 1160
subst 1136 1137 1099 1146 1161
= 1 1135
+ 1084 0
s 1164
+ 1086 0
s 1166
= 1167 187
add0 1084
law 1169
refl 1165
law 1171
subst 1168 1164 1084 1170 1172
addS 1084 0
law 1174
subst 1136 1165 1085 1173 1175
refl 1134
law 1177
subst 1163 1134 1085 1176 1178
subst 1088 1134 1099 1162 1179
subst 1088 1099 1089 1133 1180
subst 1088 1089 752 1098 1181
+ 106 285
s 1183
s 1184
+ 1185 1
= 1186 5
imp 1187 83
all 1188
imp 1189 83
= 1 106
refl 17
law 1192
subst 1191 17 799 702 1193
* 918 5
= 683 1195
imp 1196 83
all 1197
imp 1198 83
s 1087
+ 1200 1
= 1201 682
imp 1202 83
all 1203
imp 1204 83
= 1186 396
imp 1206 83
all 1207
imp 1208 83
+ 396 1
= 1210 5
imp 1211 83
all 1212
imp 1213 83
imp 1214 1190
imp 1209 1215
s 637
+ 1217 1
= 1218 17
imp 1219 83
all 1220
imp 1221 83
= 1218 5
imp 1223 83
all 1224
imp 1225 83
imp 102 1226
imp 1222 1227
all 1228
s 187
s 1085
spec 119 1231 702
spec 1229 1230 1232
spec 1216 799 1233
+ 1087 1
= 1235 6
imp 1236 83
all 1237
imp 1238 83
+ 1184 1
= 1240 5
imp 1241 83
all 1242
imp 1243 83
= 1186 6
imp 1245 83
all 1246
imp 1247 83
imp 1244 1248
spec 169 1085 702
spec 1249 187 1250
= 1153 5
imp 1252 83
all 1253
imp 1254 83
+ 1183 1
= 1256 5
imp 1257 83
all 1258
imp 1259 83
= 1240 6
imp 1261 83
all 1262
imp 1263 83
imp 1260 1264
spec 169 1084 702
spec 1265 1 1266
imp 916 1260
v n11
+ 387 1269
= 163 1270
imp 1271 83
all 1272
imp 1273 83
imp 1274 412
all 1275
all 1276
+ 121 759
s 1278
* 1279 5
s 1280
= 416 1281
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
imp 1277 1295
imp 1296 83
imp 1297 83
imp 386 1298
imp 1299 83
imp 1300 83
all 1301
imp 1302 83
imp 1303 83
all 1304
imp 1305 83
+ 17 387
+ 1307 1
= 1308 5
imp 1309 83
all 1310
imp 1311 83
imp 1306 1312
all 1313
= 163 759
imp 1315 83
all 1316
imp 1317 83
imp 1318 412
all 1319
all 1320
+ 388 1
s 445
* 1323 5
s 1324
= 1322 1325
imp 1326 83
all 1327
imp 1328 83
* 1 1325
+ 1330 387
= 17 1331
imp 1332 83
all 1333
imp 1334 83
imp 1335 83
imp 1329 1336
imp 1337 83
imp 1338 83
imp 1321 1339
imp 1340 83
imp 1341 83
imp 386 1342
imp 1343 83
imp 1344 83
all 1345
imp 1346 83
imp 1347 83
all 1348
imp 1349 83
= 210 285
imp 1351 83
all 1352
imp 1353 83
= 210 387
imp 1355 83
all 1356
imp 1357 83
= 163 881
imp 1359 83
all 1360
imp 1361 83
imp 1362 412
all 1363
all 1364
s 627
* 1366 5
s 1367
= 416 1368
imp 1369 83
all 1370
imp 1371 83
* 1 1368
+ 1373 106
= 17 1374
imp 1375 83
all 1376
imp 1377 83
imp 1378 83
imp 1372 1379
imp 1380 83
imp 1381 83
imp 1365 1382
imp 1383 83
imp 1384 83
imp 386 1385
imp 1386 83
imp 1387 83
all 1388
imp 1389 83
imp 1390 83
all 1391
imp 1392 83
v n12
+ 387 1394
= 163 1395
imp 1396 83
all 1397
imp 1398 83
imp 1399 412
all 1400
all 1401
+ 121 881
s 1403
* 1404 5
s 1405
= 416 1406
imp 1407 83
all 1408
imp 1409 83
* 1 1406
+ 1411 106
= 17 1412
imp 1413 83
all 1414
imp 1415 83
imp 1416 83
imp 1410 1417
imp 1418 83
imp 1419 83
imp 1402 1420
imp 1421 83
imp 1422 83
imp 386 1423
imp 1424 83
imp 1425 83
all 1426
imp 1427 83
imp 1428 83
all 1429
imp 1430 83
imp 1431 670
all 1432
all 1433
imp 1393 1434
imp 1358 1435
spec 676 121 702
spec 1436 106 1437
mp 1354 1438 702
mp 1350 1439 702
spec 1314 5 1440
spec 1268 1 1441
mp 796 1442 702
mp 1255 1267 1443
mp 1239 1251 1444
mp 1205 1234 1445
= 371 917
imp 1447 83
all 1448
imp 1449 83
= 371 815
imp 1451 83
all 1452
imp 1453 83
* 816 5
= 683 1455
imp 1456 83
all 1457
imp 1458 83
imp 916 1459
imp 1454 1460
spec 690 797 702
spec 1461 1 1462
+ 724 1
= 1464 917
imp 1465 83
all 1466
imp 1467 83
= 371 724
imp 1469 83
all 1470
imp 1471 83
= 1464 5
imp 1473 83
all 1474
imp 1475 83
imp 1476 715
imp 1472 1477
imp 102 715
imp 681 1479
all 1480
spec 119 370 702
spec 1481 724 1482
spec 1478 797 1483
= 370 724
= 370 1
imp 1486 715
spec 104 370 702
spec 1487 724 1488
mp 1485 1489 743
mp 1472 1484 1490
+ 917 1
= 1492 917
imp 1493 83
all 1494
imp 1495 83
= 1464 815
imp 1497 83
all 1498
imp 1499 83
+ 815 1
= 1501 5
imp 1502 83
all 1503
imp 1504 83
imp 1505 1476
imp 1500 1506
= 1464 17
imp 1508 83
all 1509
imp 1510 83
imp 102 1476
imp 1511 1512
all 1513
spec 119 724 702
spec 1514 797 1515
spec 1507 797 1516
= 210 106
imp 1518 83
all 1519
imp 1520 83
= 1464 129
imp 1522 83
all 1523
imp 1524 83
imp 214 1525
imp 1521 1526
+ 121 5
= 1104 1528
imp 1529 83
all 1530
imp 1531 83
imp 102 1532
imp 701 1533
all 1534
= 1104 129
imp 1536 83
all 1537
imp 1538 83
imp 102 1539
imp 1521 1540
all 1541
all 1542
spec 138 51 702
spec 1543 5 1544
spec 1535 51 1545
spec 1527 121 1546
= 371 162
imp 1548 83
all 1549
imp 1550 83
= 371 6
imp 1552 83
all 1553
imp 1554 83
imp 1555 214
spec 693 51 702
spec 1556 5 1557
subst 715 285 6 702 702
mp 1551 1558 1559
mp 561 1547 1560
mp 1354 1561 702
mp 1468 1517 1562
= 797 797
= 917 1
imp 1565 1505
spec 104 797 702
spec 1566 797 1567
refl 797
law 1569
mp 1564 1568 1570
mp 1496 1563 1571
mp 1468 1491 1572
mp 1450 1463 1573
mp 796 1574 702
mp 1199 1446 1575
subst 1190 799 17 1194 1576
subst 1083 1085 752 1182 1577
intro 1578
mp 800 702 702
intro 1580
intro 1581
mp 802 702 1582
intro 1583
dne 1584
mp 800 1579 1585
intro 1586
mp 796 702 702
intro 1588
intro 1589
mp 802 702 1590
intro 1591
dne 1592
mp 796 1587 1593
intro 1594
mp 803 1595 702
mp 1079 702 1596
intro 1597
gen 1598
mp 805 1072 1599
intro 1600
dne 1601
mp 758 702 1602
intro 1603
gen 1604
mp 697 751 1605
intro 1606
dne 1607
intro 1608
intro 1609
intro 1610
intro 1611
gen 1612
gen 1613
gen 1614
gen 1615
intro 1616
+ 1113 1
= 1618 1041
imp 1619 83
all 1620
imp 1621 83
+ 1528 1
= 1623 18
imp 1624 83
all 1625
imp 1626 83
= 122 17
imp 1628 83
all 1629
imp 1630 83
imp 1627 1631
all 1632
spec 160 5 702
spec 1633 1 1634
spec 158 51 1635
= 163 1041
imp 1637 83
all 1638
imp 1639 83
= 1618 162
imp 1641 83
all 1642
imp 1643 83
+ 987 1
= 1645 222
imp 1646 83
all 1647
imp 1648 83
= 416 5
imp 1650 83
all 1651
imp 1652 83
= 1645 5
imp 1654 83
all 1655
imp 1656 83
imp 1653 1657
imp 1649 1658
+ 989 1
= 1660 17
imp 1661 83
all 1662
imp 1663 83
= 1660 5
imp 1665 83
all 1666
imp 1667 83
imp 102 1668
imp 1664 1669
all 1670
spec 119 1041 702
spec 1671 6 1672
spec 1659 1038 1673
= 1041 6
imp 1115 1657
spec 104 1041 702
spec 1676 6 1677
= 1 162
refl 6
law 1680
subst 1679 6 1029 1130 1681
subst 1115 1029 6 1682 1112
mp 1675 1678 1683
mp 1644 1674 1684
= 7 1041
imp 1686 83
all 1687
imp 1688 83
= 416 162
imp 1690 83
all 1691
imp 1692 83
imp 180 1653
imp 1693 1694
= 284 17
imp 1696 83
all 1697
imp 1698 83
= 284 5
imp 1700 83
all 1701
imp 1702 83
imp 102 1703
imp 1699 1704
all 1705
spec 119 6 702
spec 1706 187 1707
spec 1695 1038 1708
mp 167 1709 702
= 187 1038
imp 1037 180
spec 104 187 702
spec 1712 1038 1713
subst 1042 1038 210 1040 1058
subst 1037 210 1038 1715 1060
mp 1711 1714 1716
mp 1689 1710 1717
mp 1640 1685 1718
mp 1622 1636 1719
intro 1720
gen 1721
gen 1722
mp 694 1617 1723
intro 1724
+ 5 370
+ 1726 1
= 1727 393
imp 1728 83
all 1729
imp 1730 83
= 683 1726
imp 1732 83
all 1733
imp 1734 83
+ 17 370
= 1210 1736
imp 1737 83
all 1738
imp 1739 83
+ 1736 1
= 1741 5
imp 1742 83
all 1743
imp 1744 83
imp 1745 1214
imp 1740 1746
s 222
+ 1748 1
= 1749 17
imp 1750 83
all 1751
imp 1752 83
= 1749 5
imp 1754 83
all 1755
imp 1756 83
imp 102 1757
imp 1753 1758
all 1759
+ 1 370
spec 119 1230 702
spec 1760 1761 1762
spec 1747 58 1763
= 1230 1761
= 682 1
imp 1766 1214
spec 104 1230 702
spec 1767 1761 1768
+ 51 210
= 1 1726
= 1726 1
+ 1 724
+ 5 724
= 1774 1
+ 51 1038
+ 51 1041
= 1777 210
refl 1776
law 1779
subst 1778 1038 210 1040 1780
spec 983 51 985
subst 1775 1776 1770 1781 1782
= 1726 8
refl 1761
law 1785
subst 1784 370 724 743 1786
subst 1772 1773 1770 1783 1787
subst 1771 1761 1770 1788 1786
+ 210 51
+ 1029 51
= 1791 1
spec 1031 51 1034
subst 1792 1776 1770 1781 1793
s 210
= 1 1791
+ 210 0
s 1797
+ 1029 0
s 1799
= 1800 187
add0 210
law 1802
refl 1798
law 1804
subst 1801 1797 210 1803 1805
addS 210 0
law 1807
subst 1792 1798 1795 1806 1808
refl 1790
law 1810
subst 1796 1790 1795 1809 1811
= 682 187
refl 1230
law 1814
subst 1813 187 210 1060 1815
subst 1766 1795 1790 1812 1816
subst 1766 1790 1770 1794 1817
subst 1766 1770 1761 1789 1818
mp 1765 1769 1819
mp 1735 1764 1820
+ 5 69
+ 1822 1
= 1823 393
imp 1824 83
all 1825
imp 1826 83
= 1727 1822
imp 1828 83
all 1829
imp 1830 83
* 106 17
+ 17 1832
= 1741 1833
imp 1834 83
all 1835
imp 1836 83
+ 1833 1
= 1838 5
imp 1839 83
all 1840
imp 1841 83
imp 1842 1745
imp 1837 1843
+ 106 370
+ 1845 1
= 1846 17
imp 1847 83
all 1848
imp 1849 83
= 1846 5
imp 1851 83
all 1852
imp 1853 83
imp 102 1854
imp 1850 1855
all 1856
+ 1 59
spec 119 1761 702
spec 1857 1858 1859
spec 1844 58 1860
= 371 69
imp 1862 83
all 1863
imp 1864 83
= 25 17
imp 1866 83
all 1867
imp 1868 83
= 1741 18
imp 1870 83
all 1871
imp 1872 83
imp 715 1873
imp 1869 1874
= 107 106
imp 1876 83
all 1877
imp 1878 83
+ 106 17
+ 1880 1
= 1881 129
imp 1882 83
all 1883
imp 1884 83
imp 102 1885
imp 1879 1886
all 1887
spec 138 1 702
spec 137 1 1889
spec 1888 370 1890
spec 1875 59 1891
spec 86 1 702
mp 86 1892 1893
= 25 69
imp 1895 83
all 1896
imp 1897 83
= 371 106
imp 1899 83
all 1900
imp 1901 83
imp 115 715
imp 1902 1903
spec 1481 5 1482
spec 1904 59 1905
mp 681 1906 702
* 17 51
+ 1908 1
= 1909 69
imp 1910 83
all 1911
imp 1912 83
= 25 1908
imp 1914 83
all 1915
imp 1916 83
* 106 51
= 107 1918
imp 1919 83
all 1920
imp 1921 83
+ 1918 1
= 1923 5
imp 1924 83
all 1925
imp 1926 83
imp 1927 115
imp 1922 1928
= 122 5
imp 1930 83
all 1931
imp 1932 83
imp 102 1933
imp 1631 1934
all 1935
* 5 51
spec 119 5 702
spec 1936 1937 1938
spec 1929 59 1939
= 5 1937
= 17 1
imp 1942 115
spec 104 5 702
spec 1943 1937 1944
= 1 1908
spec 53 5 702
refl 1937
law 1948
subst 1946 1937 5 1947 1949
mp 1941 1945 1950
mp 1917 1940 1951
+ 69 1
= 1953 69
imp 1954 83
all 1955
imp 1956 83
= 1923 1832
imp 1958 83
all 1959
imp 1960 83
+ 1832 1
= 1962 5
imp 1963 83
all 1964
imp 1965 83
imp 1966 1927
imp 1961 1967
* 121 51
+ 1969 1
= 1970 17
imp 1971 83
all 1972
imp 1973 83
= 1970 5
imp 1975 83
all 1976
imp 1977 83
imp 102 1978
imp 1974 1979
all 1980
spec 119 1937 702
spec 1981 59 1982
spec 1968 59 1983
= 1923 142
imp 1985 83
all 1986
imp 1987 83
imp 214 1988
imp 1879 1989
= 122 121
imp 1991 83
all 1992
imp 1993 83
* 121 5
= 141 1995
imp 1996 83
all 1997
imp 1998 83
imp 102 1999
imp 1994 2000
all 2001
+ 285 1
= 2003 106
imp 2004 83
all 2005
imp 2006 83
* 285 17
+ 2008 1
= 2009 142
imp 2010 83
all 2011
imp 2012 83
imp 102 2013
imp 2007 2014
all 2015
all 2016
spec 151 5 702
spec 2017 5 2018
spec 2002 51 2019
spec 1990 1 2020
spec 86 5 702
mp 1869 2021 2022
imp 479 214
spec 617 5 702
spec 2024 1 2025
mp 615 2026 702
mp 214 2023 2027
mp 1913 1984 2028
= 59 59
= 69 1
imp 2031 1966
spec 104 59 702
spec 2032 59 2033
refl 59
law 2035
mp 2030 2034 2036
mp 1957 2029 2037
mp 1913 1952 2038
mp 1898 1907 2039
mp 1865 1894 2040
mp 1831 1861 2041
= 1858 58
= 1822 1
imp 2044 1842
spec 104 1858 702
spec 2045 58 2046
+ 1 64
= 1 393
= 393 1
* 1029 1
* 1103 5
= 2052 1
+ 55 59
+ 372 69
= 2055 1
= 1822 8
* 1 17
= 70 2058
spec 66 5 702
spec 2059 1 2060
refl 1858
law 2062
subst 2057 59 64 2061 2063
+ 1 69
= 2055 2065
spec 56 1 702
refl 2054
law 2068
subst 2066 55 1 2067 2069
subst 2056 1858 2048 2064 2070
* 1103 1
+ 55 70
= 2072 2073
= 2051 2054
all 2075
spec 80 51 702
spec 2076 5 2077
spec 2074 1 2078
subst 2053 2054 2048 2071 2079
= 393 64
refl 58
law 2082
subst 2081 6 1029 1130 2083
subst 2050 2051 2048 2080 2084
subst 2049 58 2048 2085 2083
subst 2044 2048 58 2086 2064
mp 2043 2047 2087
mp 1827 2042 2088
mp 1731 1821 2089
intro 2090
intro 2091
gen 2092
gen 2093
mp 691 1725 2094
intro 2095
+ 388 627
= 163 2097
imp 2098 83
all 2099
imp 2100 83
imp 2101 412
all 2102
all 2103
+ 283 387
s 2105
* 2106 5
s 2107
= 416 2108
imp 2109 83
all 2110
imp 2111 83
* 1 2108
+ 2113 106
= 17 2114
imp 2115 83
all 2116
imp 2117 83
imp 2118 83
imp 2112 2119
imp 2120 83
imp 2121 83
imp 2104 2122
imp 2123 83
imp 2124 83
imp 386 2125
imp 2126 83
imp 2127 83
all 2128
imp 2129 83
imp 2130 83
all 2131
imp 2132 83
+ 162 106
+ 2134 1
= 2135 5
imp 2136 83
all 2137
imp 2138 83
imp 2133 2139
all 2140
imp 672 2141
all 2142
+ 0 445
= 163 2144
imp 2145 83
all 2146
imp 2147 83
imp 2148 412
all 2149
all 2150
+ 0 285
s 2152
* 2153 5
s 2154
= 416 2155
imp 2156 83
all 2157
imp 2158 83
* 1 2155
+ 2160 106
= 17 2161
imp 2162 83
all 2163
imp 2164 83
imp 2165 83
imp 2159 2166
imp 2167 83
imp 2168 83
imp 2151 2169
imp 2170 83
imp 2171 83
imp 386 2172
imp 2173 83
imp 2174 83
all 2175
imp 2176 83
imp 2177 83
all 2178
imp 2179 83
+ 0 17
+ 2181 1
= 2182 5
imp 2183 83
all 2184
imp 2185 83
imp 2180 2186
all 2187
ind 672
+ 0 5
= 2190 1
= 2181 1
+ 0 106
+ 2193 1
= 2194 5
imp 2195 83
all 2196
imp 2197 83
imp 2192 2198
spec 104 2190 702
spec 2199 1 2200
= 163 627
imp 2202 83
all 2203
imp 2204 83
imp 2205 412
all 2206
all 2207
* 388 5
s 2209
= 938 2210
imp 2211 83
all 2212
imp 2213 83
* 1 2210
+ 2215 285
= 17 2216
imp 2217 83
all 2218
imp 2219 83
imp 2220 83
imp 2214 2221
imp 2222 83
imp 2223 83
imp 2208 2224
imp 2225 83
imp 2226 83
imp 386 2227
imp 2228 83
imp 2229 83
all 2230
imp 2231 83
imp 2232 83
all 2233
imp 2234 83
= 416 2210
imp 2236 83
all 2237
imp 2238 83
+ 2215 106
= 17 2240
imp 2241 83
all 2242
imp 2243 83
imp 2244 83
imp 2239 2245
imp 2246 83
imp 2247 83
imp 2208 2248
imp 2249 83
imp 2250 83
imp 386 2251
imp 2252 83
imp 2253 83
all 2254
imp 2255 83
imp 2256 83
all 2257
imp 2258 83
imp 2259 1942
imp 2235 2260
= 284 1325
imp 2262 83
all 2263
imp 2264 83
+ 1330 121
= 17 2266
imp 2267 83
all 2268
imp 2269 83
imp 2270 83
imp 2265 2271
imp 2272 83
imp 2273 83
imp 1321 2274
imp 2275 83
imp 2276 83
imp 386 2277
imp 2278 83
imp 2279 83
all 2280
imp 2281 83
imp 2282 83
all 2283
imp 2284 83
= 416 1325
imp 2286 83
all 2287
imp 2288 83
+ 1330 106
= 17 2290
imp 2291 83
all 2292
imp 2293 83
imp 2294 83
imp 2289 2295
imp 2296 83
imp 2297 83
imp 1321 2298
imp 2299 83
imp 2300 83
imp 386 2301
imp 2302 83
imp 2303 83
all 2304
imp 2305 83
imp 2306 83
all 2307
imp 2308 83
imp 2309 98
imp 2285 2310
all 2311
spec 552 17 702
spec 2312 5 2313
spec 2261 1 2314
mp 548 2315 702
= 284 940
imp 2317 83
all 2318
imp 2319 83
+ 945 121
= 17 2321
imp 2322 83
all 2323
imp 2324 83
imp 2325 83
imp 2320 2326
imp 2327 83
imp 2328 83
imp 937 2329
imp 2330 83
imp 2331 83
imp 386 2332
imp 2333 83
imp 2334 83
all 2335
imp 2336 83
imp 2337 83
all 2338
imp 2339 83
spec 3 17 702
subst 2340 2181 17 2341 702
mp 479 2316 2342
spec 3 5 702
subst 2192 5 1 2343 2344
mp 2191 2201 2345
intro 2346
gen 2347
mp 2188 2189 2348
+ 445 759
= 163 2350
imp 2351 83
all 2352
imp 2353 83
imp 2354 412
all 2355
all 2356
+ 285 445
s 2358
* 2359 5
s 2360
= 416 2361
imp 2362 83
all 2363
imp 2364 83
* 1 2361
+ 2366 106
= 17 2367
imp 2368 83
all 2369
imp 2370 83
imp 2371 83
imp 2365 2372
imp 2373 83
imp 2374 83
imp 2357 2375
imp 2376 83
imp 2377 83
imp 386 2378
imp 2379 83
imp 2380 83
all 2381
imp 2382 83
imp 2383 83
all 2384
imp 2385 83
* 1087 1
= 5 2387
imp 2388 83
imp 2386 2389
imp 2390 83
imp 2391 83
all 2392
s 628
= 163 2394
imp 2395 83
all 2396
imp 2397 83
imp 2398 412
all 2399
all 2400
* 1217 5
s 2402
= 416 2403
imp 2404 83
all 2405
imp 2406 83
* 1 2403
+ 2408 106
= 17 2409
imp 2410 83
all 2411
imp 2412 83
imp 2413 83
imp 2407 2414
imp 2415 83
imp 2416 83
imp 2401 2417
imp 2418 83
imp 2419 83
imp 386 2420
imp 2421 83
imp 2422 83
all 2423
imp 2424 83
imp 2425 83
all 2426
imp 2427 83
s 2350
= 163 2429
imp 2430 83
all 2431
imp 2432 83
imp 2433 412
all 2434
all 2435
s 2359
* 2437 5
s 2438
= 416 2439
imp 2440 83
all 2441
imp 2442 83
* 1 2439
+ 2444 106
= 17 2445
imp 2446 83
all 2447
imp 2448 83
imp 2449 83
imp 2443 2450
imp 2451 83
imp 2452 83
imp 2436 2453
imp 2454 83
imp 2455 83
imp 386 2456
imp 2457 83
imp 2458 83
all 2459
imp 2460 83
imp 2461 83
all 2462
imp 2463 83
+ 627 881
= 163 2465
imp 2466 83
all 2467
imp 2468 83
imp 2469 412
all 2470
all 2471
* 2394 5
s 2473
= 416 2474
imp 2475 83
all 2476
imp 2477 83
* 1 2474
+ 2479 106
= 17 2480
imp 2481 83
all 2482
imp 2483 83
imp 2484 83
imp 2478 2485
imp 2486 83
imp 2487 83
imp 2472 2488
imp 2489 83
imp 2490 83
imp 386 2491
imp 2492 83
imp 2493 83
all 2494
imp 2495 83
imp 2496 83
all 2497
imp 2498 83
* 1184 1
= 5 2500
imp 2501 83
imp 2499 2502
imp 2503 83
imp 2504 83
all 2505
imp 2506 83
imp 2464 2507
spec 489 1084 702
spec 2508 1 2509
= 1 1087
refl 1085
law 2512
subst 2511 1085 1099 1180 2513
subst 1101 1099 1085 2514 1132
subst 2340 1089 1085 2515 702
mp 2428 2510 2516
+ 222 121
+ 2518 1
= 2519 17
imp 2520 83
all 2521
imp 2522 83
+ 106 121
s 2524
+ 2525 1
= 2526 17
imp 2527 83
all 2528
imp 2529 83
= 2519 2525
imp 2531 83
all 2532
imp 2533 83
+ 283 285
+ 2535 1
+ 121 285
s 2537
= 2536 2538
imp 2539 83
all 2540
imp 2541 83
+ 2538 1
= 2543 5
imp 2544 83
all 2545
imp 2546 83
= 2536 5
imp 2548 83
all 2549
imp 2550 83
imp 2547 2551
imp 2542 2552
+ 286 387
+ 2554 1
= 2555 17
imp 2556 83
all 2557
imp 2558 83
= 2555 5
imp 2560 83
all 2561
imp 2562 83
imp 102 2563
imp 2559 2564
all 2565
s 665
spec 119 2134 702
spec 2566 2567 2568
spec 2553 5 2569
= 2134 2567
= 2518 1
imp 2572 2551
spec 104 2134 702
spec 2573 2567 2574
+ 51 665
= 1 2525
= 2525 1
+ 665 51
+ 2524 51
= 2580 1
+ 17 979
+ 106 210
+ 51 107
= 2583 2584
+ 121 8
= 2586 1000
all 2587
spec 34 17 702
spec 2588 51 2589
spec 2585 106 2590
+ 17 987
+ 106 989
= 2593 107
refl 2592
law 2595
subst 2594 987 979 995 2596
+ 2524 1
+ 106 122
= 2598 2599
= 1623 2586
all 2601
spec 23 17 702
spec 2602 106 2603
spec 2600 51 2604
subst 2581 2592 2582 2597 2605
subst 2581 2582 2576 2591 2606
= 1 2580
+ 665 0
s 2609
+ 2524 0
s 2611
= 2612 187
add0 665
law 2614
refl 2610
law 2616
subst 2613 2609 665 2615 2617
addS 665 0
law 2619
subst 2581 2610 2567 2618 2620
refl 2579
law 2622
subst 2608 2579 2567 2621 2623
subst 2578 2579 2576 2607 2624
refl 2567
law 2626
subst 2577 2567 2576 2625 2627
+ 1103 106
+ 979 1
= 2630 2584
spec 1032 17 1033
spec 2631 106 2632
= 2518 992
= 222 1
= 107 928
spec 15 17 702
spec 2636 51 2637
= 1 987
= 987 1
+ 106 0
s 2641
= 2642 187
add0 17
law 2644
refl 1117
law 2646
subst 2643 1116 17 2645 2647
addS 17 0
law 2649
subst 2640 1117 162 2648 2650
refl 1113
law 2652
subst 2639 1113 162 2651 2653
subst 2635 1113 1103 2638 2654
refl 2134
law 2656
subst 2634 162 1103 2655 2657
subst 2572 2629 2576 2633 2658
subst 2572 2576 2567 2628 2659
mp 2571 2575 2660
mp 2534 2570 2661
* 1184 5
+ 2663 1
= 2664 17
imp 2665 83
all 2666
imp 2667 83
= 2526 2663
imp 2669 83
all 2670
imp 2671 83
* 637 17
= 2543 2673
imp 2674 83
all 2675
imp 2676 83
+ 2673 1
= 2678 5
imp 2679 83
all 2680
imp 2681 83
imp 2682 2547
imp 2677 2683
+ 285 387
s 2685
+ 2686 1
= 2687 17
imp 2688 83
all 2689
imp 2690 83
= 2687 5
imp 2692 83
all 2693
imp 2694 83
imp 102 2695
imp 2691 2696
all 2697
spec 119 2567 702
spec 2698 2387 2699
spec 2684 5 2700
= 7 2663
imp 2702 83
all 2703
imp 2704 83
= 2526 6
imp 2706 83
all 2707
imp 2708 83
= 2543 162
imp 2710 83
all 2711
imp 2712 83
imp 180 2547
imp 2713 2714
spec 2698 187 2699
spec 2715 2387 2716
= 2598 5
imp 2718 83
all 2719
imp 2720 83
+ 2537 1
= 2722 5
imp 2723 83
all 2724
imp 2725 83
= 2543 6
imp 2727 83
all 2728
imp 2729 83
imp 2726 2730
spec 169 665 702
spec 2731 1 2732
imp 2499 2726
spec 2734 1 702
mp 2386 2735 702
mp 2721 2733 2736
mp 2709 2717 2737
= 210 1183
imp 2739 83
all 2740
imp 2741 83
= 210 636
imp 2743 83
all 2744
imp 2745 83
= 7 638
imp 2747 83
all 2748
imp 2749 83
imp 2499 2750
imp 2746 2751
spec 625 1086 702
spec 2752 1 2753
= 2003 1183
imp 2755 83
all 2756
imp 2757 83
+ 387 1
= 2759 5
imp 2760 83
all 2761
imp 2762 83
imp 2763 214
imp 1358 2764
spec 720 121 721
spec 2765 1086 2766
mp 1354 2767 702
= 127 1086
spec 2756 17 702
+ 1 285
= 2003 2771
spec 15 121 702
spec 2772 17 2773
mp 2769 2770 2774
intro 2775
mp 2758 2768 2776
mp 2742 2754 2777
mp 2386 2778 702
mp 2705 2738 2779
mp 2672 2701 2780
= 2387 5
= 2663 1
imp 2783 2682
spec 104 2387 702
spec 2784 5 2785
= 1 17
refl 5
law 2788
subst 2787 5 2387 702 2789
mp 2782 2786 2790
mp 2668 2781 2791
mp 2530 2662 2792
intro 2793
mp 2388 702 702
intro 2795
intro 2796
mp 2390 702 2797
intro 2798
dne 2799
mp 2388 2794 2800
intro 2801
mp 2386 702 702
intro 2803
intro 2804
mp 2390 702 2805
intro 2806
dne 2807
mp 2386 2802 2808
intro 2809
mp 2391 2810 702
mp 2523 702 2811
intro 2812
gen 2813
mp 2393 2517 2814
intro 2815
dne 2816
intro 2817
gen 2818
intro 2819
gen 2820
mp 2143 2349 2821
intro 2822
intro 2823
gen 2824
gen 2825
mp 677 2096 2826
intro 2827
* 222 17
= 7 2829
imp 2830 83
all 2831
imp 2832 83
= 371 222
imp 2834 83
all 2835
imp 2836 83
* 51 17
s 2838
+ 2839 1
= 2840 939
imp 2841 83
all 2842
imp 2843 83
imp 102 2844
imp 561 2845
imp 2837 2846
= 371 283
imp 2848 83
all 2849
imp 2850 83
= 2840 291
imp 2852 83
all 2853
imp 2854 83
imp 102 2855
imp 561 2856
imp 2851 2857
all 2858
= 2840 142
imp 2860 83
all 2861
imp 2862 83
imp 102 2863
imp 561 2864
imp 1902 2865
all 2866
all 2867
spec 573 51 702
spec 2868 6 2869
spec 2859 1 2870
spec 2847 1 2871
imp 214 1555
spec 169 51 702
spec 2873 5 2874
mp 561 2875 702
mp 1551 2872 2876
mp 214 2877 2027
mp 86 2878 1893
subst 2833 55 1 2067 2879
intro 2880
intro 2881
gen 2882
gen 2883
mp 626 2828 2884
intro 2885
imp 444 214
all 2887
imp 617 2888
all 2889
imp 521 214
all 2891
ind 617
= 1 5
spec 523 1 702
mp 521 2895 702
refl 1
law 2897
subst 2894 1 51 2896 2898
spec 220 0 702
subst 214 51 1 2899 2900
intro 2901
gen 2902
mp 2892 2893 2903
= 163 1323
imp 2905 83
all 2906
imp 2907 83
imp 2908 412
all 2909
all 2910
s 286
* 2912 5
s 2913
= 416 2914
imp 2915 83
all 2916
imp 2917 83
* 1 2914
+ 2919 106
= 17 2920
imp 2921 83
all 2922
imp 2923 83
imp 2924 83
imp 2918 2925
imp 2926 83
imp 2927 83
imp 2911 2928
imp 2929 83
imp 2930 83
imp 386 2931
imp 2932 83
imp 2933 83
all 2934
imp 2935 83
imp 2936 83
all 2937
imp 2938 83
= 5 227
imp 2940 83
imp 2259 2941
imp 2942 83
imp 2943 83
all 2944
imp 2945 83
imp 2939 2946
spec 489 5 702
spec 2947 1 2948
mp 444 2949 702
subst 2787 5 480 702 2789
= 210 222
imp 2952 83
all 2953
imp 2954 83
= 210 283
imp 2956 83
all 2957
imp 2958 83
= 210 291
imp 2960 83
all 2961
imp 2962 83
imp 214 2963
imp 2959 2964
spec 581 162 702
spec 2965 1 2966
spec 220 17 702
mp 2955 2967 2968
imp 2259 214
spec 2970 1 702
mp 479 2971 702
mp 214 2969 2972
subst 214 480 5 2951 2973
intro 2974
mp 481 702 702
intro 2976
intro 2977
mp 483 702 2978
intro 2979
dne 2980
mp 481 2975 2981
intro 2982
mp 479 702 702
intro 2984
intro 2985
mp 483 702 2986
intro 2987
dne 2988
mp 479 2983 2989
intro 2990
mp 484 2991 702
mp 561 702 2992
intro 2993
gen 2994
mp 486 2950 2995
intro 2996
dne 2997
intro 2998
gen 2999
intro 3000
gen 3001
mp 2890 2904 3002
mp 618 2886 3003
intro 3004
* 51 51
+ 3006 1
= 3007 69
imp 3008 83
all 3009
imp 3010 83
= 210 3006
imp 3012 83
all 3013
imp 3014 83
= 3007 5
imp 3016 83
all 3017
imp 3018 83
imp 3019 214
imp 3015 3020
spec 720 3006 721
spec 3021 59 3022
= 51 3006
= 51 1
imp 3025 214
spec 104 51 702
spec 3026 3006 3027
= 1 3006
spec 56 51 702
refl 3006
law 3031
subst 3029 3006 51 3030 3032
mp 3024 3028 3033
mp 3015 3023 3034
= 3007 142
imp 3036 83
all 3037
imp 3038 83
imp 214 3039
imp 1521 3040
+ 2838 1
= 3042 1995
imp 3043 83
all 3044
imp 3045 83
imp 102 3046
imp 701 3047
all 3048
= 3042 142
imp 3050 83
all 3051
imp 3052 83
imp 102 3053
imp 1521 3054
all 3055
all 3056
spec 151 51 702
spec 3057 5 3058
spec 3049 51 3059
spec 3041 1 3060
mp 561 3061 702
mp 214 3062 702
mp 3011 3035 3063
intro 3064
intro 3065
gen 3066
gen 3067
mp 582 3005 3068
intro 3069
* 283 17
+ 3071 1
= 3072 142
imp 3073 83
all 3074
imp 3075 83
= 563 3071
imp 3077 83
all 3078
imp 3079 83
* 285 106
s 3081
+ 3082 1
* 286 106
= 3083 3084
imp 3085 83
all 3086
imp 3087 83
+ 3084 1
= 3089 5
imp 3090 83
all 3091
imp 3092 83
= 3083 5
imp 3094 83
all 3095
imp 3096 83
imp 3093 3097
imp 3088 3098
* 387 121
s 3100
+ 3101 1
= 3102 17
imp 3103 83
all 3104
imp 3105 83
= 3102 5
imp 3107 83
all 3108
imp 3109 83
imp 102 3110
imp 3106 3111
all 3112
s 142
spec 119 3114 702
spec 3113 939 3115
spec 3099 70 3116
+ 140 51
+ 3118 1
= 3119 3071
imp 3120 83
all 3121
imp 3122 83
= 563 3118
imp 3124 83
all 3125
imp 3126 83
+ 3081 51
= 3083 3128
imp 3129 83
all 3130
imp 3131 83
+ 3128 1
= 3133 5
imp 3134 83
all 3135
imp 3136 83
imp 3137 3097
imp 3132 3138
+ 142 51
spec 3113 3140 3115
spec 3139 939 3141
= 3114 3140
= 562 1
imp 3144 3097
spec 104 3114 702
spec 3145 3140 3146
* 5 106
+ 51 3148
= 1 3118
= 3118 1
+ 3148 51
* 17 121
+ 3153 1
+ 1 3153
= 3154 3155
spec 15 3148 702
spec 3156 51 3157
= 3118 1038
* 121 1
* 1 121
= 3160 3161
spec 66 106 702
spec 3162 5 3163
refl 3140
law 3165
subst 3159 142 3148 3164 3166
subst 3151 3152 3149 3158 3167
subst 3150 3140 3149 3168 3166
s 3148
+ 3153 51
= 1 3171
= 3171 1
+ 3148 0
s 3174
+ 3153 0
s 3176
= 3177 187
add0 3148
law 3179
refl 3175
law 3181
subst 3178 3174 3148 3180 3182
addS 3148 0
law 3184
subst 3173 3175 3170 3183 3185
refl 3152
law 3187
subst 3172 3152 3170 3186 3188
= 562 187
refl 3114
law 3191
subst 3190 142 3148 3164 3192
subst 3144 3170 3152 3189 3193
subst 3144 3152 3149 3158 3194
subst 3144 3149 3140 3169 3195
mp 3143 3147 3196
mp 3127 3142 3197
+ 140 17
+ 3199 1
= 3200 3071
imp 3201 83
all 3202
imp 3203 83
= 3119 3199
imp 3205 83
all 3206
imp 3207 83
+ 3081 106
= 3133 3209
imp 3210 83
all 3211
imp 3212 83
+ 3209 1
= 3214 5
imp 3215 83
all 3216
imp 3217 83
imp 3218 3137
imp 3213 3219
+ 3100 51
+ 3221 1
= 3222 17
imp 3223 83
all 3224
imp 3225 83
= 3222 5
imp 3227 83
all 3228
imp 3229 83
imp 102 3230
imp 3226 3231
all 3232
+ 142 5
spec 119 3140 702
spec 3233 3234 3235
spec 3220 939 3236
= 141 140
imp 3238 83
all 3239
imp 3240 83
+ 3081 1
= 3242 3081
imp 3243 83
all 3244
imp 3245 83
+ 3081 5
= 3133 3247
imp 3248 83
all 3249
imp 3250 83
imp 214 3251
imp 3246 3252
+ 3100 1
= 3254 3100
imp 3255 83
all 3256
imp 3257 83
+ 3100 17
+ 3259 1
+ 3100 5
= 3260 3261
imp 3262 83
all 3263
imp 3264 83
imp 102 3265
imp 3258 3266
all 3267
* 445 285
+ 3269 1
= 3270 106
imp 3271 83
all 3272
imp 3273 83
+ 3269 17
+ 3275 1
= 3276 129
imp 3277 83
all 3278
imp 3279 83
imp 102 3280
imp 3274 3281
all 3282
all 3283
spec 138 142 702
spec 3284 142 3285
spec 3268 51 3286
spec 3253 5 3287
spec 86 142 702
mp 3241 3288 3289
mp 561 3290 702
mp 3208 3237 3291
= 3234 939
= 3199 1
imp 3294 3218
spec 104 3234 702
spec 3295 939 3296
+ 5 3148
= 1 3071
= 3071 1
* 979 5
+ 51 121
* 3302 17
= 3303 1
+ 372 142
+ 2838 140
= 3306 1
+ 5 142
+ 17 140
= 3309 25
refl 3308
law 3311
subst 3310 142 3148 3164 3312
+ 1 140
= 3306 3314
spec 56 5 702
refl 3305
law 3317
subst 3315 372 5 3316 3318
subst 3307 3308 3298 3313 3319
* 3302 1
+ 55 3160
= 3321 3322
spec 2076 106 2077
spec 3323 5 3324
subst 3304 3305 3298 3320 3325
= 3071 2058
= 283 1
= 1 989
= 989 1
+ 121 0
s 3331
= 3332 187
add0 106
law 3334
refl 2642
law 3336
subst 3333 2641 106 3335 3337
addS 106 0
law 3339
subst 3330 2642 222 3338 3340
refl 987
law 3342
subst 3329 987 222 3341 3343
subst 3328 987 979 995 3344
refl 939
law 3346
subst 3327 222 979 3345 3347
subst 3300 3301 3298 3326 3348
subst 3299 939 3298 3349 3347
+ 3148 5
spec 3156 5 3157
= 3199 42
refl 3234
law 3354
subst 3353 142 3148 3164 3355
subst 3294 3351 3298 3352 3356
subst 3294 3298 939 3350 3357
mp 3293 3297 3358
mp 3204 3292 3359
mp 3123 3198 3360
mp 3080 3117 3361
= 938 121
imp 3363 83
all 3364
imp 3365 83
= 3089 1995
imp 3367 83
all 3368
imp 3369 83
imp 115 3370
imp 3366 3371
= 1322 285
imp 3373 83
all 3374
imp 3375 83
* 388 17
+ 3377 1
* 285 5
= 3378 3379
imp 3380 83
all 3381
imp 3382 83
imp 102 3383
imp 3376 3384
all 3385
+ 1323 1
= 3387 106
imp 3388 83
all 3389
imp 3390 83
* 1323 17
+ 3392 1
= 3393 142
imp 3394 83
all 3395
imp 3396 83
imp 102 3397
imp 3391 3398
all 3399
all 3400
spec 151 222 702
spec 3401 17 3402
spec 3386 5 3403
spec 3372 1 3404
mp 557 3405 702
mp 102 3406 702
mp 3076 3362 3407
intro 3408
intro 3409
intro 3410
gen 3411
gen 3412
gen 3413
gen 3414
mp 574 3070 3415
intro 3416
= 284 2914
imp 3418 83
all 3419
imp 3420 83
+ 2919 121
= 17 3422
imp 3423 83
all 3424
imp 3425 83
imp 3426 83
imp 3421 3427
imp 3428 83
imp 3429 83
imp 2911 3430
imp 3431 83
imp 3432 83
imp 386 3433
imp 3434 83
imp 3435 83
all 3436
imp 3437 83
imp 3438 83
all 3439
imp 3440 83
imp 2939 98
imp 3441 3442
all 3443
all 3444
imp 552 3445
all 3446
= 284 373
imp 3448 83
all 3449
imp 3450 83
+ 378 121
= 17 3452
imp 3453 83
all 3454
imp 3455 83
imp 3456 83
imp 3451 3457
imp 3458 83
imp 3459 83
imp 497 3460
imp 3461 83
imp 3462 83
imp 386 3463
imp 3464 83
imp 3465 83
all 3466
imp 3467 83
imp 3468 83
all 3469
imp 3470 83
imp 521 98
imp 3471 3472
all 3473
all 3474
ind 552
spec 523 5 702
mp 3471 3477 702
subst 1942 51 1 2899 3478
intro 3479
intro 3480
gen 3481
gen 3482
mp 3475 3476 3483
= 17 227
imp 3485 83
imp 2259 3486
imp 3487 83
imp 3488 83
all 3489
= 163 1366
imp 3491 83
all 3492
imp 3493 83
imp 3494 412
all 3495
all 3496
s 388
* 3498 5
s 3499
= 416 3500
imp 3501 83
all 3502
imp 3503 83
* 1 3500
+ 3505 106
= 17 3506
imp 3507 83
all 3508
imp 3509 83
imp 3510 83
imp 3504 3511
imp 3512 83
imp 3513 83
imp 3497 3514
imp 3515 83
imp 3516 83
imp 386 3517
imp 3518 83
imp 3519 83
all 3520
imp 3521 83
imp 3522 83
all 3523
imp 3524 83
= 5 294
imp 3526 83
imp 2309 3527
imp 3528 83
imp 3529 83
all 3530
imp 3531 83
imp 3525 3532
spec 489 17 702
spec 3533 5 3534
mp 3441 3535 702
= 17 294
imp 3537 83
imp 2309 3538
imp 3539 83
imp 3540 83
all 3541
= 284 3500
imp 3543 83
all 3544
imp 3545 83
+ 3505 121
= 17 3547
imp 3548 83
all 3549
imp 3550 83
imp 3551 83
imp 3546 3552
imp 3553 83
imp 3554 83
imp 3497 3555
imp 3556 83
imp 3557 83
imp 386 3558
imp 3559 83
imp 3560 83
all 3561
imp 3562 83
imp 3563 83
all 3564
imp 3565 83
s 759
= 163 3567
imp 3568 83
all 3569
imp 3570 83
imp 3571 412
all 3572
all 3573
s 1323
* 3575 5
s 3576
= 416 3577
imp 3578 83
all 3579
imp 3580 83
* 1 3577
+ 3582 106
= 17 3583
imp 3584 83
all 3585
imp 3586 83
imp 3587 83
imp 3581 3588
imp 3589 83
imp 3590 83
imp 3574 3591
imp 3592 83
imp 3593 83
imp 386 3594
imp 3595 83
imp 3596 83
all 3597
imp 3598 83
imp 3599 83
all 3600
imp 3601 83
* 286 1
= 5 3603
imp 3604 83
imp 1393 3605
imp 3606 83
imp 3607 83
all 3608
imp 3609 83
imp 3602 3610
spec 489 106 702
spec 3611 5 3612
mp 3566 3613 702
= 106 17
= 121 1
* 286 17
= 3617 1
mp 3537 702 702
intro 3619
intro 3620
mp 3539 702 3621
intro 3622
dne 3623
subst 1191 17 294 3624 1193
= 3617 3603
= 938 1368
imp 3627 83
all 3628
imp 3629 83
+ 1373 285
= 17 3631
imp 3632 83
all 3633
imp 3634 83
imp 3635 83
imp 3630 3636
imp 3637 83
imp 3638 83
imp 1365 3639
imp 3640 83
imp 3641 83
imp 386 3642
imp 3643 83
imp 3644 83
all 3645
imp 3646 83
imp 3647 83
all 3648
imp 3649 83
imp 1393 1942
imp 3650 3651
= 163 1269
imp 3653 83
all 3654
imp 3655 83
imp 3656 412
all 3657
all 3658
* 3567 5
s 3660
= 284 3661
imp 3662 83
all 3663
imp 3664 83
* 1 3661
+ 3666 121
= 17 3667
imp 3668 83
all 3669
imp 3670 83
imp 3671 83
imp 3665 3672
imp 3673 83
imp 3674 83
imp 3659 3675
imp 3676 83
imp 3677 83
imp 386 3678
imp 3679 83
imp 3680 83
all 3681
imp 3682 83
imp 3683 83
all 3684
imp 3685 83
= 416 3661
imp 3687 83
all 3688
imp 3689 83
+ 3666 106
= 17 3691
imp 3692 83
all 3693
imp 3694 83
imp 3695 83
imp 3690 3696
imp 3697 83
imp 3698 83
imp 3659 3699
imp 3700 83
imp 3701 83
imp 386 3702
imp 3703 83
imp 3704 83
all 3705
imp 3706 83
imp 3707 83
all 3708
imp 3709 83
imp 3710 98
imp 3686 3711
all 3712
spec 3713 5 702
spec 3652 1 3714
= 106 291
imp 3716 83
imp 2285 3717
mp 2285 702 702
intro 3719
intro 3720
mp 3718 702 3721
intro 3722
dne 3723
mp 2285 3715 3724
mp 2309 702 702
intro 3726
intro 3727
mp 3539 702 3728
intro 3729
dne 3730
mp 2309 3725 3731
refl 291
law 3733
subst 3626 5 1 3732 3734
subst 3618 294 17 3625 3735
mp 3716 702 702
intro 3737
intro 3738
mp 3718 702 3739
intro 3740
dne 3741
subst 3616 291 17 3736 3742
mp 3615 702 3743
intro 3744
gen 3745
mp 3542 3614 3746
intro 3747
dne 3748
mp 37 702 3749
intro 3750
gen 3751
mp 3490 3536 3752
intro 3753
dne 3754
intro 3755
intro 3756
gen 3757
gen 3758
intro 3759
gen 3760
mp 3447 3484 3761
mp 553 3417 3762
intro 3763
= 5 51
= 17 51
= 284 2839
imp 3767 83
all 3768
imp 3769 83
* 1 2839
+ 3771 121
= 106 3772
imp 3773 83
all 3774
imp 3775 83
imp 3776 83
imp 3770 3777
imp 3778 83
= 7 2839
imp 3780 83
all 3781
imp 3782 83
+ 3771 5
= 106 3784
imp 3785 83
all 3786
imp 3787 83
imp 3788 83
imp 3783 3789
imp 3790 83
= 106 1
imp 3791 3792
imp 3779 3793
* 51 106
s 3795
= 163 3796
imp 3797 83
all 3798
imp 3799 83
* 1 3796
+ 3801 17
= 121 3802
imp 3803 83
all 3804
imp 3805 83
imp 3806 83
imp 3800 3807
imp 3808 83
= 7 3796
imp 3810 83
all 3811
imp 3812 83
+ 3801 5
= 121 3814
imp 3815 83
all 3816
imp 3817 83
imp 3818 83
imp 3813 3819
imp 3820 83
imp 3821 98
imp 3809 3822
all 3823
= 387 343
imp 3825 83
all 3826
imp 3827 83
imp 3828 83
imp 341 3829
imp 3830 83
= 387 355
imp 3832 83
all 3833
imp 3834 83
imp 3835 83
imp 354 3836
imp 3837 83
imp 3838 98
imp 3831 3839
all 3840
all 3841
all 3842
spec 368 5 702
spec 3843 1 3844
spec 366 0 3845
spec 3824 17 3846
spec 3794 51 3847
mp 509 3848 702
mp 386 3849 702
intro 3850
mp 509 702 702
intro 3852
intro 3853
mp 511 702 3854
intro 3855
dne 3856
mp 509 3851 3857
intro 3858
mp 497 702 702
intro 3860
intro 3861
mp 511 702 3862
intro 3863
dne 3864
mp 497 3859 3865
intro 3866
mp 512 702 702
intro 3868
intro 3869
mp 514 702 3870
intro 3871
dne 3872
mp 512 3867 3873
intro 3874
mp 386 702 702
intro 3876
intro 3877
mp 514 702 3878
intro 3879
dne 3880
mp 386 3875 3881
intro 3882
mp 515 3883 702
mp 3766 702 3884
intro 3885
gen 3886
mp 517 702 3887
intro 3888
dne 3889
mp 3765 702 3890
intro 3891
gen 3892
mp 520 702 3893
intro 3894
dne 3895
intro 3896
gen 3897
mp 524 3764 3898
intro 3899
imp 3490 83
= 106 294
imp 3902 83
imp 2309 3903
imp 3904 83
imp 3905 83
all 3906
imp 3907 83
s 3617
= 7 3909
imp 3910 83
all 3911
imp 3912 83
* 1 3909
+ 3914 5
= 106 3915
imp 3916 83
all 3917
imp 3918 83
imp 3919 83
imp 3913 3920
imp 3921 83
imp 3922 83
all 3923
= 285 257
imp 3925 83
all 3926
imp 3927 83
imp 3928 83
imp 246 3929
imp 3930 83
imp 3931 83
all 3932
imp 3933 83
all 3934
spec 274 5 702
spec 3935 1 3936
spec 272 106 3937
= 121 3603
imp 3939 83
imp 1393 3940
imp 3941 83
imp 3942 83
all 3943
imp 3944 83
spec 3943 1 702
= 121 379
imp 3947 83
all 3948
imp 3949 83
imp 3950 83
imp 377 3951
imp 3952 83
= 387 257
imp 3954 83
all 3955
imp 3956 83
imp 3957 83
imp 246 3958
imp 3959 83
= 387 404
imp 3961 83
all 3962
imp 3963 83
imp 3964 83
imp 402 3965
imp 3966 83
imp 3960 3967
imp 2205 3968
all 3969
all 3970
= 163 2210
imp 3972 83
all 3973
imp 3974 83
+ 2215 17
= 121 3976
imp 3977 83
all 3978
imp 3979 83
imp 3980 83
imp 3975 3981
imp 3982 83
imp 3983 83
imp 3971 3984
imp 3985 83
imp 3986 83
imp 3953 3987
imp 3988 83
imp 3989 83
all 3990
imp 3991 83
spec 2307 17 702
= 371 2839
imp 3994 83
all 3995
imp 3996 83
+ 3771 51
= 106 3998
imp 3999 83
all 4000
imp 4001 83
imp 4002 83
imp 3997 4003
imp 4004 83
* 162 121
s 4006
= 7 4007
imp 4008 83
all 4009
imp 4010 83
* 1 4007
+ 4012 5
= 285 4013
imp 4014 83
all 4015
imp 4016 83
imp 4017 83
imp 4011 4018
imp 4019 83
* 396 121
s 4021
= 395 4022
imp 4023 83
all 4024
imp 4025 83
* 1 4022
+ 4027 393
= 285 4028
imp 4029 83
all 4030
imp 4031 83
imp 4032 83
imp 4026 4033
imp 4034 83
imp 4020 4035
imp 449 4036
all 4037
all 4038
imp 4039 3923
imp 4040 83
imp 4041 83
imp 4005 4042
imp 4043 83
spec 3990 5 702
mp 4005 702 702
= 416 1366
imp 4047 83
all 4048
imp 4049 83
* 222 285
s 4051
= 7 4052
imp 4053 83
all 4054
imp 4055 83
* 1 4052
+ 4057 5
= 387 4058
imp 4059 83
all 4060
imp 4061 83
imp 4062 83
imp 4056 4063
imp 4064 83
+ 940 1
* 1748 285
s 4067
= 4066 4068
imp 4069 83
all 4070
imp 4071 83
* 1 4068
+ 4073 939
= 387 4074
imp 4075 83
all 4076
imp 4077 83
imp 4078 83
imp 4072 4079
imp 4080 83
imp 4065 4081
imp 4050 4082
* 162 387
s 4084
= 7 4085
imp 4086 83
all 4087
imp 4088 83
* 1 4085
+ 4090 5
= 445 4091
imp 4092 83
all 4093
imp 4094 83
imp 4095 83
imp 4089 4096
imp 4097 83
* 396 387
s 4099
= 395 4100
imp 4101 83
all 4102
imp 4103 83
* 1 4100
+ 4105 393
= 445 4106
imp 4107 83
all 4108
imp 4109 83
imp 4110 83
imp 4104 4111
imp 4112 83
imp 4098 4113
imp 3571 4114
all 4115
spec 4116 5 702
spec 4083 1 4117
+ 445 1
= 4119 1323
imp 4120 83
all 4121
imp 4122 83
= 416 627
imp 4124 83
all 4125
imp 4126 83
+ 627 1
= 4128 5
imp 4129 83
all 4130
imp 4131 83
imp 4132 1653
imp 4127 4133
spec 1706 387 1707
spec 4134 388 4135
mp 449 4136 702
spec 96 387 702
mp 4123 4137 4138
mp 2908 4118 4139
mp 4020 4140 702
intro 4141
intro 4142
gen 4143
gen 4144
mp 4039 702 4145
mp 3922 4146 702
intro 4147
mp 4041 4046 4148
intro 4149
mp 4044 4045 4150
intro 4151
mp 3992 3993 4152
intro 4153
mp 2309 702 4154
+ 454 1
* 2912 17
s 4157
= 4156 4158
imp 4159 83
all 4160
imp 4161 83
* 1 4158
+ 4163 453
= 106 4164
imp 4165 83
all 4166
imp 4167 83
imp 4168 83
imp 4162 4169
imp 4170 83
= 284 4158
imp 4172 83
all 4173
imp 4174 83
+ 4163 121
= 106 4176
imp 4177 83
all 4178
imp 4179 83
imp 4180 83
imp 4175 4181
imp 4182 83
* 3498 106
s 4184
= 938 4185
imp 4186 83
all 4187
imp 4188 83
* 1 4185
+ 4190 285
= 121 4191
imp 4192 83
all 4193
imp 4194 83
imp 4195 83
imp 4189 4196
imp 4197 83
= 7 4185
imp 4199 83
all 4200
imp 4201 83
+ 4190 5
= 121 4203
imp 4204 83
all 4205
imp 4206 83
imp 4207 83
imp 4202 4208
imp 4209 83
imp 4210 3616
imp 4198 4211
* 3575 121
s 4213
= 163 4214
imp 4215 83
all 4216
imp 4217 83
* 1 4214
+ 4219 17
= 285 4220
imp 4221 83
all 4222
imp 4223 83
imp 4224 83
imp 4218 4225
imp 4226 83
= 7 4214
imp 4228 83
all 4229
imp 4230 83
+ 4219 5
= 285 4232
imp 4233 83
all 4234
imp 4235 83
imp 4236 83
imp 4231 4237
imp 4238 83
imp 4239 98
imp 4227 4240
all 4241
= 163 4052
imp 4243 83
all 4244
imp 4245 83
+ 4057 17
= 387 4247
imp 4248 83
all 4249
imp 4250 83
imp 4251 83
imp 4246 4252
imp 4253 83
imp 4065 98
imp 4254 4255
all 4256
all 4257
= 445 343
imp 4259 83
all 4260
imp 4261 83
imp 4262 83
imp 341 4263
imp 4264 83
= 445 355
imp 4266 83
all 4267
imp 4268 83
imp 4269 83
imp 354 4270
imp 4271 83
imp 4272 98
imp 4265 4273
all 4274
all 4275
all 4276
spec 368 17 702
spec 4277 5 4278
spec 4258 283 4279
spec 4242 106 4280
spec 4212 294 4281
mp 4183 4282 702
= 938 286
imp 4284 83
all 4285
imp 4286 83
= 1322 388
imp 4288 83
all 4289
imp 4290 83
* 388 106
s 4292
= 7 4293
imp 4294 83
all 4295
imp 4296 83
* 1 4293
+ 4298 5
= 121 4299
imp 4300 83
all 4301
imp 4302 83
imp 4303 83
imp 4297 4304
imp 4305 83
+ 2210 1
= 4307 4185
imp 4308 83
all 4309
imp 4310 83
+ 4190 2209
= 121 4312
imp 4313 83
all 4314
imp 4315 83
imp 4316 83
imp 4311 4317
imp 4318 83
imp 4306 4319
imp 4291 4320
imp 2908 4036
all 4322
spec 4323 121 702
spec 4321 1 4324
spec 86 283 702
mp 4287 4325 4326
mp 3922 4327 702
mp 4171 4283 4328
mp 3902 4155 4329
intro 4330
mp 3905 3946 4331
intro 4332
mp 3945 702 4333
intro 4334
gen 4335
mp 3924 3938 4336
intro 4337
dne 4338
intro 4339
mp 432 702 702
intro 4341
intro 4342
mp 434 702 4343
intro 4344
dne 4345
mp 432 4340 4346
intro 4347
mp 415 702 702
intro 4349
intro 4350
mp 434 702 4351
intro 4352
dne 4353
mp 415 4348 4354
intro 4355
mp 435 702 702
intro 4357
intro 4358
mp 437 702 4359
intro 4360
dne 4361
mp 435 4356 4362
intro 4363
mp 437 702 3878
intro 4365
dne 4366
mp 386 4364 4367
intro 4368
mp 438 4369 702
mp 3908 702 4370
intro 4371
gen 4372
mp 440 702 4373
intro 4374
dne 4375
mp 3901 702 4376
intro 4377
gen 4378
mp 443 702 4379
intro 4380
dne 4381
intro 4382
gen 4383
gen 4384
mp 490 3900 4385
intro 4386
* 337 1
+ 4388 5
= 4389 285
imp 4390 83
all 4391
imp 4392 83
imp 4393 83
imp 354 4394
imp 4395 83
+ 4388 17
= 4397 285
imp 4398 83
all 4399
imp 4400 83
imp 4401 83
imp 341 4402
imp 4403 83
* 283 285
s 4405
= 416 4406
imp 4407 83
all 4408
imp 4409 83
* 4406 1
+ 4411 106
= 4412 387
imp 4413 83
all 4414
imp 4415 83
imp 4416 83
imp 4410 4417
imp 4418 83
= 7 4406
imp 4420 83
all 4421
imp 4422 83
+ 4411 5
= 4424 387
imp 4425 83
all 4426
imp 4427 83
imp 4428 83
imp 4423 4429
imp 4430 83
imp 4431 1942
imp 4419 4432
* 286 387
s 4434
= 163 4435
imp 4436 83
all 4437
imp 4438 83
* 4435 1
+ 4440 17
= 4441 445
imp 4442 83
all 4443
imp 4444 83
imp 4445 83
imp 4439 4446
imp 4447 83
= 7 4435
imp 4449 83
all 4450
imp 4451 83
+ 4440 5
= 4453 445
imp 4454 83
all 4455
imp 4456 83
imp 4457 83
imp 4452 4458
imp 4459 83
imp 4460 98
imp 4448 4461
all 4462
= 310 627
imp 4464 83
all 4465
imp 4466 83
imp 4467 83
imp 309 4468
imp 4469 83
= 228 627
imp 4471 83
all 4472
imp 4473 83
imp 4474 83
imp 226 4475
imp 4476 83
imp 4477 98
imp 4470 4478
all 4479
all 4480
spec 329 121 702
spec 4481 241 4482
spec 4463 5 4483
spec 4433 1 4484
* 1 4406
+ 4486 5
= 387 4487
imp 4488 83
all 4489
imp 4490 83
imp 4491 83
imp 4423 4492
imp 4493 83
imp 4494 4431
* 4085 1
+ 4496 5
= 4497 445
imp 4498 83
all 4499
imp 4500 83
imp 4501 83
imp 4089 4502
imp 4503 83
imp 4098 4504
all 4505
= 627 257
imp 4507 83
all 4508
imp 4509 83
imp 4510 83
imp 246 4511
imp 4512 83
= 248 627
imp 4514 83
all 4515
imp 4516 83
imp 4517 83
imp 246 4518
imp 4519 83
imp 4513 4520
all 4521
all 4522
spec 334 121 702
spec 4523 106 4524
spec 4506 17 4525
spec 4495 5 4526
mp 350 4527 702
mp 4404 4485 4528
spec 4495 1 4526
mp 362 4530 702
mp 4396 4529 4531
intro 4532
intro 4533
gen 4534
gen 4535
gen 4536
gen 4537
gen 4538
mp 369 4387 4539
intro 4540
mp 246 702 702
intro 4542
intro 4543
mp 263 702 4544
intro 4545
dne 4546
mp 246 702 4547
mp 261 702 702
intro 4549
intro 4550
mp 263 702 4551
intro 4552
dne 4553
spec 4399 1 702
* 337 5
+ 4556 17
= 4557 1
= 1 285
refl 121
law 4560
subst 4559 121 257 702 4561
= 4557 42
= 4388 342
spec 66 242 702
spec 4564 1 4565
refl 248
law 4567
subst 4563 247 256 4566 4568
subst 4558 257 121 4562 4569
mp 249 4555 4570
intro 4571
mp 4401 702 4572
intro 4573
gen 4574
mp 260 4554 4575
intro 4576
dne 4577
mp 252 4548 4578
intro 4579
intro 4580
gen 4581
gen 4582
gen 4583
gen 4584
mp 335 4541 4585
intro 4586
imp 296 83
all 4588
+ 291 17
= 292 4590
= 992 928
= 121 106
imp 4592 4593
= 2771 13
= 285 5
imp 4595 4596
all 4597
spec 46 106 702
spec 4598 17 4599
spec 4594 291 4600
+ 3617 121
= 4602 1
= 387 1
+ 3603 106
+ 3617 106
= 4605 4606
= 8 106
imp 4608 83
all 4609
imp 4610 83
imp 4611 1942
imp 115 4612
spec 208 5 702
spec 4613 1 4614
= 416 286
imp 4616 83
all 4617
imp 4618 83
= 284 388
imp 4620 83
all 4621
imp 4622 83
+ 453 106
= 4624 387
+ 3603 121
= 4626 387
imp 4627 198
imp 4625 4628
imp 4623 4629
= 938 1323
imp 4631 83
all 4632
imp 4633 83
+ 2209 121
= 4635 445
* 388 1
+ 4637 285
= 4638 445
imp 4639 198
imp 4636 4640
imp 4634 4641
all 4642
= 1322 1366
imp 4644 83
all 4645
imp 4646 83
+ 1324 285
= 4648 627
* 1323 1
+ 4650 17
= 4651 627
imp 4652 198
imp 4649 4653
imp 4647 4654
all 4655
all 4656
= 284 3567
imp 4658 83
all 4659
imp 4660 83
+ 1367 106
= 4662 759
* 1366 1
+ 4664 17
= 4665 759
imp 4666 198
imp 4663 4667
imp 4661 4668
all 4669
all 4670
all 4671
= 292 881
= 295 881
imp 4674 198
imp 4673 4675
imp 290 4676
all 4677
all 4678
all 4679
all 4680
spec 304 285 702
spec 4681 121 4682
spec 4672 17 4683
spec 4657 106 4684
spec 4643 1 4685
spec 4630 5 4686
mp 4619 4687 702
mp 296 4688 702
mp 293 4689 702
mp 102 4615 4690
= 938 388
imp 4692 83
all 4693
imp 4694 83
= 4602 387
= 4605 387
imp 4697 4611
imp 4696 4698
imp 4695 4699
= 1322 1323
imp 4701 83
all 4702
imp 4703 83
+ 2209 285
= 4705 445
+ 4637 121
= 4707 445
imp 4708 198
imp 4706 4709
imp 4704 4710
all 4711
= 3387 1366
imp 4713 83
all 4714
imp 4715 83
+ 1324 387
= 4717 627
imp 4718 4653
imp 4716 4719
all 4720
all 4721
spec 4672 106 4683
spec 4722 17 4723
spec 4712 5 4724
spec 4700 1 4725
mp 290 4726 702
mp 293 4727 702
mp 296 4728 702
mp 198 4691 4729
subst 2787 5 1 4730 2789
subst 2894 1 5 4731 2898
refl 4590
law 4733
subst 4607 5 1 4732 4734
= 1 4624
refl 295
law 4737
subst 4736 295 285 702 4738
subst 4604 295 4590 4735 4739
subst 4603 285 4590 4740 702
mp 4591 4601 4741
mp 3615 702 4742
intro 4743
gen 4744
mp 4589 702 4745
intro 4746
dne 4747
mp 37 702 4748
intro 4749
gen 4750
mp 313 702 4751
intro 4752
dne 4753
intro 4754
mp 321 702 702
intro 4756
intro 4757
mp 323 702 4758
intro 4759
dne 4760
mp 321 4755 4761
intro 4762
mp 226 702 702
intro 4764
intro 4765
mp 323 702 4766
intro 4767
dne 4768
mp 226 4763 4769
intro 4770
mp 324 4771 702
intro 4772
mp 314 702 702
intro 4774
intro 4775
mp 316 702 4776
intro 4777
dne 4778
mp 314 4773 4779
intro 4780
mp 309 702 702
intro 4782
intro 4783
mp 316 702 4784
intro 4785
dne 4786
mp 309 4781 4787
intro 4788
mp 317 4789 702
intro 4790
intro 4791
gen 4792
gen 4793
gen 4794
gen 4795
mp 330 4587 4796
intro 4797
s 4602
+ 4799 1
= 4800 4602
imp 4801 83
all 4802
imp 4803 83
spec 175 292 702
+ 4624 1
= 4806 4602
imp 4807 83
all 4808
imp 4809 83
= 4800 4624
imp 4811 83
all 4812
imp 4813 83
+ 4292 285
s 4815
+ 4816 1
+ 3377 121
= 4817 4818
imp 4819 83
all 4820
imp 4821 83
+ 4818 1
= 4823 5
imp 4824 83
all 4825
imp 4826 83
= 4817 5
imp 4828 83
all 4829
imp 4830 83
imp 4827 4831
imp 4822 4832
* 1323 121
+ 4834 387
s 4835
+ 4836 1
= 4837 17
imp 4838 83
all 4839
imp 4840 83
= 4837 5
imp 4842 83
all 4843
imp 4844 83
imp 102 4845
imp 4841 4846
all 4847
s 292
spec 119 4849 702
spec 4848 295 4850
spec 4833 292 4851
+ 3617 286
+ 4853 1
= 4854 4624
imp 4855 83
all 4856
imp 4857 83
= 4800 4853
imp 4859 83
all 4860
imp 4861 83
+ 4292 388
= 4817 4863
imp 4864 83
all 4865
imp 4866 83
+ 4863 1
= 4868 5
imp 4869 83
all 4870
imp 4871 83
imp 4872 4831
imp 4867 4873
+ 291 283
spec 4848 4875 4850
spec 4874 295 4876
+ 3617 283
+ 4878 1
= 4879 4853
imp 4880 83
all 4881
imp 4882 83
= 4800 4878
imp 4884 83
all 4885
imp 4886 83
+ 4292 286
= 4817 4888
imp 4889 83
all 4890
imp 4891 83
+ 4888 1
= 4893 5
imp 4894 83
all 4895
imp 4896 83
imp 4897 4831
imp 4892 4898
+ 291 222
spec 4848 4900 4850
spec 4899 4875 4901
= 4849 4900
= 4799 1
imp 4904 4831
spec 104 4849 702
spec 4905 4900 4906
= 1 4878
addS 291 106
law 4909
refl 4900
law 4911
subst 4908 4900 4849 4910 4912
mp 4903 4907 4913
mp 4887 4902 4914
+ 3617 1
= 4916 3617
imp 4917 83
all 4918
imp 4919 83
+ 4292 1
= 4921 4292
imp 4922 83
all 4923
imp 4924 83
= 938 5
imp 4926 83
all 4927
imp 4928 83
+ 4292 5
= 4893 4930
imp 4931 83
all 4932
imp 4933 83
imp 4929 4934
imp 4925 4935
+ 4834 1
= 4937 4834
imp 4938 83
all 4939
imp 4940 83
+ 4834 17
+ 4942 1
+ 4834 5
= 4943 4944
imp 4945 83
all 4946
imp 4947 83
imp 102 4948
imp 4941 4949
all 4950
* 1366 285
+ 4952 1
= 4953 106
imp 4954 83
all 4955
imp 4956 83
+ 4952 17
+ 4958 1
= 4959 129
imp 4960 83
all 4961
imp 4962 83
imp 102 4963
imp 4957 4964
all 4965
all 4966
spec 138 291 702
spec 4967 291 4968
spec 4951 222 4969
spec 4936 283 4970
spec 86 291 702
mp 4920 4971 4972
mp 290 4973 702
mp 4883 4915 4974
mp 4862 4877 4975
+ 453 1
= 4977 4624
imp 4978 83
all 4979
imp 4980 83
= 4854 453
imp 4982 83
all 4983
imp 4984 83
= 4868 3377
imp 4986 83
all 4987
imp 4988 83
= 3378 5
imp 4990 83
all 4991
imp 4992 83
imp 4993 4872
imp 4989 4994
+ 4834 1323
+ 4996 1
= 4997 17
imp 4998 83
all 4999
imp 5000 83
= 4997 5
imp 5002 83
all 5003
imp 5004 83
imp 102 5005
imp 5001 5006
all 5007
spec 119 4875 702
spec 5008 294 5009
spec 4995 295 5010
* 286 162
+ 5012 1
= 5013 453
imp 5014 83
all 5015
imp 5016 83
= 4854 5012
imp 5018 83
all 5019
imp 5020 83
* 388 222
= 4868 5022
imp 5023 83
all 5024
imp 5025 83
+ 5022 1
= 5027 5
imp 5028 83
all 5029
imp 5030 83
imp 5031 4872
imp 5026 5032
* 283 6
spec 5008 5034 5009
spec 5033 294 5035
= 4875 5034
= 4853 1
imp 5038 4872
spec 104 4875 702
spec 5039 5034 5040
= 1 5012
mulS 283 5
law 5043
refl 5034
law 5045
subst 5042 5034 4875 5044 5046
mp 5037 5041 5047
mp 5021 5036 5048
= 5027 2209
imp 5050 83
all 5051
imp 5052 83
imp 1653 5053
imp 4291 5054
= 3387 1323
imp 5056 83
all 5057
imp 5058 83
= 3393 1324
imp 5060 83
all 5061
imp 5062 83
imp 102 5063
imp 5059 5064
all 5065
+ 1366 1
= 5067 106
imp 5068 83
all 5069
imp 5070 83
* 1366 17
+ 5072 1
= 5073 142
imp 5074 83
all 5075
imp 5076 83
imp 102 5077
imp 5071 5078
all 5079
all 5080
spec 151 283 702
spec 5081 283 5082
spec 5066 6 5083
spec 5055 1 5084
mp 4287 5085 4326
mp 180 5086 702
mp 5017 5049 5087
mp 4985 5011 5088
= 295 295
spec 4979 17 702
mp 5090 5091 4738
intro 5092
mp 4981 5089 5093
mp 4858 4976 5094
mp 4814 4852 5095
= 295 292
= 4624 1
imp 5098 4827
spec 104 295 702
spec 5099 292 5100
= 1 4602
refl 292
law 5103
subst 5102 292 285 702 5104
subst 5098 285 292 5105 702
mp 5097 5101 5106
mp 4810 5096 5107
mp 4804 4805 5108
intro 5109
imp 198 83
spec 281 1 702
spec 280 5 5112
mp 5111 5113 702
mp 180 5110 5114
intro 5115
dne 5116
intro 5117
intro 5118
intro 5119
gen 5120
gen 5121
gen 5122
gen 5123
gen 5124
gen 5125
mp 305 4798 5126
intro 5127
imp 2894 83
spec 204 1 702
spec 203 5 5130
imp 115 83
imp 5132 4611
spec 200 5 702
spec 5133 1 5134
mp 194 5135 702
mp 198 5131 5136
spec 1943 1 1944
subst 2894 1 5 702 2898
mp 98 5138 5139
mp 102 702 5140
intro 5141
mp 5129 5137 5142
intro 5143
gen 5144
gen 5145
mp 282 5128 5146
intro 5147
imp 255 83
all 5149
= 4389 17
imp 5151 83
all 5152
imp 5153 83
imp 5154 83
imp 354 5155
imp 5156 83
imp 5157 83
all 5158
imp 5159 83
* 187 5
spec 239 5161 702
spec 5160 17 5162
imp 362 83
all 5164
imp 5165 83
spec 5164 1 702
imp 4396 362
* 162 285
s 5169
= 7 5170
imp 5171 83
all 5172
imp 5173 83
* 5170 1
+ 5175 5
= 5176 387
imp 5177 83
all 5178
imp 5179 83
imp 5180 83
imp 5174 5181
imp 5182 83
* 1 5170
+ 5184 5
= 387 5185
imp 5186 83
all 5187
imp 5188 83
imp 5189 83
imp 5174 5190
imp 5191 83
imp 5183 5192
all 5193
= 248 445
imp 5195 83
all 5196
imp 5197 83
imp 5198 83
imp 246 5199
imp 5200 83
= 445 257
imp 5202 83
all 5203
imp 5204 83
imp 5205 83
imp 246 5206
imp 5207 83
imp 5201 5208
all 5209
all 5210
spec 268 106 702
spec 5211 17 5212
spec 5194 5 5213
spec 5168 1 5214
mp 255 5215 702
mp 264 5167 5216
intro 5217
mp 5166 702 5218
intro 5219
gen 5220
mp 5150 5163 5221
intro 5222
dne 5223
gen 5224
gen 5225
gen 5226
mp 275 5148 5227
intro 5228
mp 254 702 4544
intro 5230
dne 5231
mp 246 702 5232
mp 252 702 702
intro 5234
intro 5235
mp 254 702 5236
intro 5237
dne 5238
spec 345 1 702
= 285 1
= 1 4557
subst 5242 248 121 702 4568
subst 5241 248 257 4569 5243
mp 258 5240 5244
intro 5245
mp 347 702 5246
intro 5247
gen 5248
mp 251 5239 5249
intro 5250
dne 5251
mp 261 5233 5252
intro 5253
intro 5254
gen 5255
gen 5256
gen 5257
gen 5258
mp 269 5229 5259
intro 5260
= 228 162
imp 5262 83
all 5263
imp 5264 83
imp 5265 83
imp 226 5266
imp 5267 83
imp 5268 83
all 5269
imp 5270 83
imp 238 5271
all 5272
= 7 162
imp 5274 83
all 5275
imp 5276 83
+ 480 5
= 5278 0
imp 5279 83
all 5280
imp 5281 83
imp 5282 83
imp 5277 5283
imp 5284 83
imp 5285 83
all 5286
imp 5287 83
ind 238
+ 58 0
= 5290 0
imp 5291 83
all 5292
imp 5293 83
imp 5294 83
imp 220 5295
imp 5296 83
spec 5286 0 702
spec 220 1 702
mp 220 702 5299
* 187 0
+ 5301 0
= 5302 0
spec 5292 0 702
* 6 0
+ 5305 0
= 5306 1
mul0 187
law 5308
add0 5301
law 5310
subst 5307 5301 0 5309 5311
mp 5303 5304 5312
intro 5313
mp 5294 5300 5314
intro 5315
mp 5297 5298 5316
intro 5317
mp 5288 5289 5318
= 7 283
imp 5320 83
all 5321
imp 5322 83
+ 294 5
= 5324 222
imp 5325 83
all 5326
imp 5327 83
imp 5328 83
imp 5323 5329
imp 5330 83
imp 5331 83
all 5332
imp 5333 83
mp 232 702 702
intro 5335
intro 5336
mp 234 702 5337
intro 5338
dne 5339
= 7 286
imp 5341 83
all 5342
imp 5343 83
+ 3603 5
= 5345 283
imp 5346 83
all 5347
imp 5348 83
imp 5349 83
imp 5344 5350
imp 5351 83
imp 5352 83
all 5353
imp 5354 83
= 6 222
imp 5356 83
= 1210 283
imp 5358 83
all 5359
imp 5360 83
+ 294 162
= 5362 222
imp 5363 83
all 5364
imp 5365 83
imp 5366 83
imp 5361 5367
imp 5368 83
spec 5353 6 702
= 163 283
imp 5371 83
all 5372
imp 5373 83
imp 1109 83
imp 5375 1757
imp 1653 5376
spec 204 6 702
spec 5377 222 5378
mp 5374 5379 702
mp 5357 5380 702
mp 5361 702 5381
+ 227 6
= 5383 162
spec 5364 1 702
+ 291 162
= 5386 1
s 228
s 4590
= 5389 187
refl 5388
law 5391
subst 5390 228 17 702 5392
addS 227 5
law 5394
subst 5387 5388 162 5393 5395
mp 5384 5385 5396
intro 5397
mp 5366 5382 5398
intro 5399
mp 5369 5370 5400
intro 5401
mp 5355 702 5402
intro 5403
+ 294 0
= 5405 222
imp 5406 83
all 5407
imp 5408 83
imp 5409 83
imp 2959 5410
imp 5411 83
spec 5353 0 702
spec 220 106 702
mp 2959 702 5414
* 222 187
+ 5416 0
= 5417 162
spec 5407 187 702
+ 5034 0
= 5420 1
+ 227 222
= 4875 1
+ 64 1
+ 64 162
= 5424 5425
= 1 283
subst 1679 6 222 702 1681
refl 222
law 5429
subst 5427 222 6 5428 5430
+ 58 6
refl 5432
law 5433
subst 5426 6 222 5431 5434
subst 5423 5383 162 5396 5435
mulS 222 1
law 5437
add0 5416
law 5439
subst 5421 5416 5422 5438 5440
subst 5421 5422 162 5436 5441
mp 5418 5419 5442
intro 5443
mp 5409 5415 5444
intro 5445
mp 5412 5413 5446
intro 5447
mp 5355 702 5448
intro 5449
mp 5357 5404 5450
intro 5451
dne 5452
mp 5355 702 5453
intro 5454
gen 5455
mp 231 5340 5456
intro 5457
dne 5458
intro 5459
mp 234 702 4766
intro 5461
dne 5462
mp 226 5460 5463
mp 5334 702 5464
intro 5465
gen 5466
mp 237 702 5467
intro 5468
dne 5469
intro 5470
gen 5471
mp 5273 5319 5472
gen 5473
mp 240 5261 5474
intro 5475
imp 91 220
spec 169 0 702
spec 5477 1 5478
spec 91 1 702
mp 91 5479 5480
gen 5481
mp 221 5476 5482
intro 5483
spec 192 1 702
= 0 1
imp 5486 83
imp 214 5487
spec 183 0 702
spec 5488 1 5489
mp 214 5490 702
subst 2894 1 0 702 2898
mp 5486 5491 5492
intro 5493
mp 186 5485 5494
intro 5495
gen 5496
mp 216 5484 5497
intro 5498
= 163 17
imp 5500 83
all 5501
imp 5502 83
spec 175 5 702
= 416 17
imp 5505 83
all 5506
imp 5507 83
imp 102 1653
imp 5508 5509
spec 1706 1 1707
spec 5510 5 5511
imp 1942 83
imp 5513 1653
imp 115 5514
spec 204 5 702
spec 5515 1 5516
mp 102 5517 702
mp 181 5518 702
mp 180 5512 5519
mp 198 5520 702
mp 5503 5504 5521
intro 5522
dne 5523
intro 5524
intro 5525
gen 5526
gen 5527
mp 209 5499 5528
intro 5529
mp 186 5485 702
spec 555 1 702
+ 283 5
= 5533 1
= 1 127
refl 129
law 5536
subst 5535 129 17 702 5537
subst 1191 17 129 5538 1193
= 5533 122
subst 2787 5 187 702 2789
+ 106 187
+ 121 6
= 1 5543
= 5543 1
+ 121 1029
= 5546 1
+ 51 1528
= 5548 210
spec 993 1 994
refl 2584
law 5551
subst 5549 107 928 5550 5552
+ 121 210
+ 51 122
= 5554 5555
+ 285 8
+ 5 2003
= 5557 5558
all 5559
spec 34 106 702
spec 5560 51 5561
spec 5556 1 5562
subst 5547 2584 973 5553 5563
= 5543 122
refl 5542
law 5566
subst 5565 187 210 1060 5567
subst 5545 2583 973 5564 5568
subst 5544 5542 973 5569 5567
+ 3302 5
= 5571 1
+ 3302 1
= 5573 5555
spec 1032 106 1033
spec 5574 1 5575
subst 5572 2584 973 5553 5576
= 5533 13
refl 416
law 5579
subst 5578 222 979 3345 5580
subst 5534 2630 973 5577 5581
subst 5534 973 5542 5570 5582
subst 5540 187 5 5541 5583
subst 5534 129 17 5539 5584
mp 5505 5532 5585
intro 5586
mp 557 702 5587
intro 5588
gen 5589
mp 190 5531 5590
intro 5591
dne 5592
mp 5508 702 5593
intro 5594
= 106 107
= 1 2641
refl 1116
law 5598
subst 5597 1116 17 2645 5599
subst 5596 0 1 5492 5600
subst 3792 25 5 702 5601
mp 37 702 5602
intro 5603
dne 5604
mp 5508 702 5605
intro 5606
mp 186 5595 5607
intro 5608
dne 5609
mp 5508 702 5610
intro 5611
gen 5612
mp 101 702 5613
intro 5614
dne 5615
intro 5616
intro 5617
gen 5618
gen 5619
mp 205 5530 5620
intro 5621
imp 180 83
= 8 162
imp 5624 83
all 5625
imp 5626 83
imp 5623 5627
all 5628
imp 200 5629
all 5630
imp 91 83
= 8 0
imp 5633 83
all 5634
imp 5635 83
imp 5632 5636
all 5637
ind 200
mp 91 702 5480
intro 5640
dne 5641
intro 5642
gen 5643
mp 5638 5639 5644
= 25 222
imp 5646 83
all 5647
imp 5648 83
= 8 283
imp 5650 83
all 5651
imp 5652 83
spec 169 1 702
spec 168 17 5654
imp 1933 83
= 8 121
imp 5657 83
all 5658
imp 5659 83
imp 5656 5660
spec 5661 1 702
= 284 6
imp 5663 83
all 5664
imp 5665 83
imp 1933 5666
spec 169 17 702
spec 5667 1 5668
mp 115 5669 702
subst 1703 187 5 5541 5670
mp 5508 702 5671
intro 5672
mp 5132 5662 5673
mp 4611 5655 5674
subst 5653 187 5 5541 5675
mp 5649 702 5676
intro 5677
gen 5678
mp 190 5531 5679
intro 5680
dne 5681
mp 5627 702 5682
intro 5683
= 8 222
imp 5685 83
all 5686
imp 5687 83
spec 91 6 702
subst 5688 0 1 5492 5689
mp 5627 702 5690
intro 5691
mp 186 5684 5692
intro 5693
dne 5694
intro 5695
gen 5696
intro 5697
gen 5698
mp 5631 5645 5699
mp 201 5622 5700
intro 5701
= 187 0
imp 5703 83
= 6 187
imp 5705 83
all 5706
imp 5707 83
imp 5704 5708
imp 192 5709
all 5710
= 0 0
imp 5712 83
= 0 187
imp 5714 83
all 5715
imp 5716 83
imp 5713 5717
ind 192
refl 0
law 5720
mp 5712 702 5721
intro 5722
dne 5723
intro 5724
mp 5718 5719 5725
= 187 187
spec 5706 1 702
refl 187
law 5729
mp 5727 5728 5730
intro 5731
intro 5732
intro 5733
gen 5734
mp 5711 5726 5735
mp 193 5702 5736
intro 5737
mp 180 5512 702
spec 104 1 702
spec 103 5 5740
subst 2787 5 1 702 2789
mp 2894 5741 5742
mp 198 5739 5743
mp 5503 5504 5744
intro 5745
intro 5746
gen 5747
gen 5748
mp 184 5738 5749
intro 5750
nz 1
law 5752
+ 5 187
= 5754 1046
+ 1 6
= 5756 1044
= 6 0
imp 5757 5758
+ 1 162
= 5760 13
= 162 5
imp 5761 5762
all 5763
spec 46 187 702
spec 5764 0 5765
spec 5759 5 5766
+ 17 6
= 5768 1
+ 162 5
= 5770 1
= 1 1116
refl 1046
law 5773
subst 5772 1046 5 1120 5774
subst 5771 5 1046 5775 702
+ 51 13
= 1 5770
+ 1103 5
= 5779 1
+ 51 18
= 5781 210
spec 1110 1 1111
refl 982
law 5784
subst 5782 8 13 5783 5785
spec 1106 1 1107
subst 5780 982 5777 5786 5787
= 5770 13
refl 7
law 5790
subst 5789 6 1029 1130 5791
subst 5771 1030 5777 5788 5792
subst 5778 7 5777 5793 5791
+ 17 1029
= 5795 1
spec 1139 1 1145
subst 5796 982 5777 5786 5797
= 5768 25
refl 5754
law 5800
subst 5799 187 210 1060 5801
subst 5769 981 5777 5798 5802
subst 5769 5777 7 5794 5803
subst 5769 7 1046 5776 5804
mp 5755 5767 5805
mp 5703 5753 5806
mp 83 702 5807
intro 5808
gen 5809
mp 173 702 5810
intro 5811
dne 5812
intro 5813
gen 5814
mp 176 5751 5815
intro 5816
spec 1691 1 702
+ 222 5
= 5819 187
= 1 129
refl 25
law 5822
subst 5821 25 5 702 5823
subst 2787 5 25 5824 2789
= 5819 1
+ 51 42
s 25
s 129
= 1 5829
= 5829 1
+ 42 51
= 1134 1
+ 1 1103
spec 983 17 985
+ 1 1113
= 1147 8
refl 5836
law 5838
subst 5837 1113 1103 2638 5839
+ 1084 1
= 5841 1141
spec 22 17 1002
spec 5842 51 5843
subst 5833 5836 5834 5840 5844
subst 5833 5834 5827 5835 5845
s 42
= 1 1134
+ 42 0
s 5849
= 1165 187
add0 42
law 5852
refl 5850
law 5854
subst 5851 5849 42 5853 5855
addS 42 0
law 5857
subst 5833 5850 5847 5856 5858
refl 5832
law 5860
subst 5848 5832 5847 5859 5861
= 5829 187
spec 2636 1 2637
refl 5828
law 5865
subst 5863 25 42 5864 5866
subst 5831 5847 5832 5862 5867
subst 5831 5832 5827 5846 5868
subst 5830 5828 5827 5869 5866
+ 979 5
= 5871 1
+ 51 129
= 5873 210
refl 1105
law 5875
subst 5874 25 42 5864 5876
spec 2631 1 2632
subst 5872 1105 5827 5877 5878
= 5819 13
refl 163
law 5881
subst 5880 162 1103 2655 5882
subst 5826 1104 5827 5879 5883
subst 5826 5827 5828 5870 5884
subst 5820 25 5 5825 5885
mp 164 5818 5886
intro 5887
mp 1693 702 5888
intro 5889
gen 5890
mp 101 702 5891
intro 5892
dne 5893
intro 5894
gen 5895
gen 5896
mp 170 5817 5897
intro 5898
spec 124 1 702
+ 107 5
= 5901 18
= 1623 107
= 1528 106
imp 5903 5904
+ 285 17
+ 5906 1
= 5907 8
= 5906 5
imp 5908 5909
all 5910
spec 40 107 702
spec 5911 17 5912
spec 5905 5 5913
+ 1528 17
= 5915 1
+ 1 1084
+ 127 5
= 1 5918
= 5918 1
+ 1086 5
= 5921 1
+ 5 928
spec 1143 1 1144
spec 32 106 5924
+ 17 1528
= 5926 25
refl 1141
law 5928
subst 5927 107 928 5550 5929
spec 1155 1 1159
subst 5922 1141 5923 5930 5931
subst 5922 5923 5917 5925 5932
= 5918 13
spec 993 5 994
refl 153
law 5936
subst 5934 129 1084 5935 5937
subst 5920 5841 5917 5933 5938
subst 5919 153 5917 5939 5937
+ 928 5
+ 797 17
= 5942 1
+ 1 129
+ 5 127
= 5945 8
refl 5944
law 5947
subst 5946 129 1084 5935 5948
spec 1001 5 1003
subst 5943 5944 5917 5949 5950
= 5915 42
refl 5901
law 5953
subst 5952 107 928 5550 5954
subst 5916 5941 5917 5951 5955
subst 5916 5917 153 5940 5956
subst 5916 153 18 702 5957
mp 5902 5914 5958
mp 108 5900 5959
intro 5960
mp 126 702 5961
intro 5962
gen 5963
mp 156 702 5964
intro 5965
dne 5966
intro 5967
gen 5968
gen 5969
gen 5970
mp 161 5899 5971
intro 5972
= 3242 140
imp 5974 83
all 5975
imp 5976 83
= 3254 3081
imp 5978 83
all 5979
imp 5980 83
+ 3148 3160
+ 3081 5982
= 5983 140
spec 5979 5982 702
+ 3153 64
+ 3100 5986
* 1 106
= 5987 5988
+ 285 5
+ 387 17
= 1 5991
refl 5990
law 5993
subst 5992 5990 121 702 5994
subst 4559 121 5990 5995 4561
* 5991 5
+ 3153 5997
+ 3100 5998
* 5991 1
= 5999 6000
= 1 1528
refl 107
law 6003
subst 6002 107 17 702 6004
subst 1191 17 107 6005 1193
= 5999 1
* 1 285
* 106 285
+ 3148 6009
+ 6008 6010
+ 64 6011
* 5990 107
* 5991 1528
= 1 6014
= 6014 1
+ 5 285
* 6017 928
* 1307 797
= 6019 1
+ 64 3148
+ 6008 6009
+ 6021 6022
* 5 17
+ 6024 3153
* 5 387
* 121 387
+ 6026 6027
+ 6025 6028
= 6029 1
+ 3148 6022
+ 64 6031
+ 3153 6028
+ 6024 6033
+ 6024 1
= 6034 6035
+ 6026 1
+ 3153 6037
+ 6026 3154
= 6038 6039
+ 6009 8
+ 6009 1
+ 5 6042
= 6041 6043
all 6044
spec 34 3148 702
spec 6045 6008 6046
spec 6040 6009 6047
refl 6032
law 6049
subst 6036 6031 6011 6048 6050
+ 6025 1
+ 6024 3154
= 6052 6053
* 17 106
+ 6055 5
+ 6056 1
+ 6055 8
= 6057 6058
all 6059
spec 23 64 702
spec 6060 3148 6061
spec 6054 6022 6062
subst 6030 6032 6012 6051 6063
* 5 928
* 285 928
+ 6065 6066
* 17 797
* 387 797
+ 6068 6069
= 6070 1
+ 6021 6066
+ 6025 6069
= 6073 6052
= 6069 1
* 285 1
+ 6076 3081
* 387 5
+ 6078 3100
= 6079 1
+ 6008 3081
+ 6026 3100
= 6082 6037
* 387 1
* 1 387
= 6084 6085
spec 66 285 702
spec 6086 106 6087
refl 6081
law 6089
subst 6083 3081 6009 6088 6090
+ 1 3100
= 6079 6092
spec 6086 1 6087
refl 6077
law 6095
subst 6093 6076 6008 6094 6096
subst 6080 6081 6022 6091 6097
* 387 8
+ 6078 6084
= 6099 6100
* 445 8
* 445 5
* 445 1
+ 6103 6104
= 6102 6105
all 6106
spec 74 285 702
spec 6107 1 6108
spec 6101 106 6109
subst 6075 6077 6022 6098 6110
refl 6072
law 6112
subst 6074 6066 6022 6111 6113
+ 1 6069
= 6070 6115
= 6068 1
+ 59 3148
+ 69 3153
= 6119 3155
refl 6118
law 6121
subst 6120 59 64 2061 6122
* 106 8
* 106 1
+ 142 6125
= 6124 6126
all 6127
spec 74 5 702
spec 6128 1 6129
spec 72 106 6130
subst 6117 6118 6021 6123 6131
refl 6067
law 6133
subst 6116 6065 6021 6132 6134
subst 6071 6072 6023 6114 6135
* 1307 1
+ 70 6084
= 6137 6138
* 129 1
+ 6125 59
= 6140 6141
all 6142
spec 80 5 702
spec 6143 285 6144
spec 6139 928 6145
subst 6020 6067 6023 6136 6146
subst 6020 6023 6012 6064 6147
* 6017 107
* 1307 1528
= 6150 6137
refl 6149
law 6152
subst 6151 107 928 5550 6153
* 1 1528
= 6014 6155
+ 1 387
= 2759 6157
spec 15 285 702
spec 6158 5 6159
refl 6013
law 6161
subst 6156 5990 6017 6160 6162
subst 6016 6149 6018 6154 6163
subst 6016 6018 6012 6148 6164
subst 6015 6013 6012 6165 6162
+ 6008 3148
+ 64 6167
+ 6009 6168
+ 6026 3153
+ 6024 6170
+ 6027 6171
= 6172 1
+ 6009 6167
+ 64 6174
+ 6027 6170
+ 6024 6176
= 6177 6035
= 6176 1
+ 6009 3148
+ 6008 6180
+ 6027 3153
+ 6026 6182
= 6183 6037
+ 6027 1
+ 1 6027
= 6185 6186
spec 15 6009 702
spec 6187 3148 6188
refl 6181
law 6190
subst 6184 6180 6010 6189 6191
+ 6027 6037
+ 6026 6185
= 6193 6194
* 285 445
+ 6196 8
+ 6196 1
+ 5 6198
= 6197 6199
all 6200
spec 34 6009 702
spec 6201 6008 6202
spec 6195 3148 6203
subst 6179 6181 6011 6192 6204
refl 6175
law 6206
subst 6178 6174 6011 6205 6207
+ 6027 6035
+ 6024 6185
= 6209 6210
spec 6201 64 6202
spec 6211 6167 6212
subst 6173 6175 6012 6208 6213
* 5990 1
+ 3148 6215
+ 6009 6216
+ 6027 5998
= 6218 6185
= 5998 1
+ 64 6008
+ 3148 6221
+ 6024 6026
+ 3153 6223
= 6224 1
+ 3148 6008
+ 64 6226
+ 3153 6026
+ 6024 6228
= 6229 6035
spec 3156 6008 3157
refl 6227
law 6232
subst 6230 6226 6167 6231 6233
+ 3153 6035
= 6235 6053
spec 6045 64 6046
spec 6236 6008 6237
subst 6225 6227 6168 6234 6238
= 5998 3154
= 5997 1
* 6017 1
* 1307 5
= 6243 1
+ 59 6076
+ 69 6078
= 6246 1
+ 64 6076
+ 6024 6078
= 6249 6035
refl 6248
law 6251
subst 6250 6076 6008 6094 6252
+ 1 6078
= 6246 6254
refl 6245
law 6256
subst 6255 59 64 2061 6257
subst 6247 6248 6221 6253 6258
spec 6139 1 6145
subst 6244 6245 6221 6259 6260
= 5997 64
refl 6215
law 6263
subst 6262 5990 6017 6160 6264
subst 6241 6242 6221 6261 6265
refl 6216
law 6267
subst 6240 6215 6221 6266 6268
subst 6220 6222 6168 6239 6269
refl 6217
law 6271
subst 6219 6216 6168 6270 6272
+ 1 5998
= 5999 6274
+ 3081 6216
refl 6276
law 6277
subst 6275 3081 6009 6088 6278
subst 6007 6217 6169 6273 6279
subst 6007 6169 6012 6214 6280
subst 6007 6012 6013 6166 6281
subst 6001 107 17 6006 6282
subst 5989 5990 121 5996 6283
mp 5984 5985 6284
intro 6285
mp 5981 702 6286
intro 6287
gen 6288
mp 110 702 6289
intro 6290
dne 6291
mp 5977 702 6292
intro 6293
gen 6294
mp 125 702 6295
intro 6296
dne 6297
intro 6298
intro 6299
gen 6300
gen 6301
gen 6302
gen 6303
mp 152 5973 6304
intro 6305
+ 752 1
= 6307 127
imp 6308 83
all 6309
imp 6310 83
+ 1073 1
= 6312 752
imp 6313 83
all 6314
imp 6315 83
+ 752 8
= 6317 127
spec 6314 8 702
+ 1073 18
= 6320 928
+ 5991 1
= 6320 6322
= 6320 1
+ 5 1183
+ 1 6325
+ 5990 107
+ 5991 1528
= 1 6328
= 6328 1
+ 6017 928
+ 1307 797
= 6332 1
+ 1 1183
+ 5 6334
spec 32 1183 5924
+ 285 928
+ 5 6337
+ 387 797
+ 17 6339
= 6340 25
= 6339 1
+ 1 752
+ 5 1073
= 6344 8
spec 6158 106 6159
refl 6343
law 6347
subst 6345 752 1183 6346 6348
+ 387 8
+ 5 2759
= 6350 6351
+ 445 8
+ 5 4119
= 6353 6354
all 6355
spec 34 285 702
spec 6356 1 6357
spec 6352 106 6358
subst 6342 6343 6334 6349 6359
refl 6338
law 6361
subst 6341 6337 6334 6360 6362
+ 17 2759
= 1308 6364
spec 1157 285 1158
spec 6365 928 6366
subst 6333 6338 6335 6363 6367
subst 6333 6335 6326 6336 6368
+ 6017 107
+ 1307 1528
= 6371 1308
refl 6370
law 6373
subst 6372 107 928 5550 6374
+ 1 1528
= 6328 6376
refl 6327
law 6378
subst 6377 5990 6017 6160 6379
subst 6330 6370 6331 6375 6380
subst 6330 6331 6326 6369 6381
subst 6329 6327 6326 6382 6379
+ 1183 13
+ 5 17
+ 636 6385
= 6386 1
+ 1 6017
+ 106 6388
+ 5 1307
+ 121 6390
= 6391 1
+ 106 6017
+ 1 6393
+ 121 1307
+ 5 6395
= 6396 8
+ 121 25
= 6398 1154
spec 5560 5 5561
spec 6399 285 6400
refl 6394
law 6402
subst 6397 6393 6325 6401 6403
spec 5560 1 5561
spec 2587 6017 6405
subst 6392 6394 6326 6404 6406
+ 285 13
+ 106 6408
+ 387 6385
+ 121 6410
= 6411 122
= 6410 1
+ 1 5990
+ 5 5991
= 6415 8
refl 6414
law 6417
subst 6416 5990 6017 6160 6418
spec 6352 5 6358
subst 6413 6414 6388 6419 6420
refl 6409
law 6422
subst 6412 6408 6388 6421 6423
+ 636 1
+ 121 2759
= 6425 6426
+ 5990 1
= 6428 5557
all 6429
spec 23 106 702
spec 6430 285 6431
spec 6427 13 6432
subst 6387 6409 6389 6424 6433
subst 6387 6389 6326 6407 6434
+ 1183 8
+ 636 18
= 6437 6425
refl 6436
law 6439
subst 6438 8 13 5783 6440
+ 1 18
= 6320 6442
refl 6317
law 6444
subst 6443 752 1183 6346 6445
subst 6324 6436 6384 6441 6446
subst 6324 6384 6326 6435 6447
subst 6324 6326 6327 6383 6448
subst 6323 107 17 6006 6449
subst 6321 5990 121 5996 6450
mp 6318 6319 6451
intro 6452
mp 6316 702 6453
intro 6454
gen 6455
mp 110 702 6456
intro 6457
dne 6458
mp 6311 702 6459
intro 6460
gen 6461
mp 125 702 6462
intro 6463
dne 6464
intro 6465
intro 6466
gen 6467
gen 6468
gen 6469
gen 6470
mp 139 6306 6471
intro 6472
= 2586 17
spec 2005 8 702
+ 285 18
= 6476 1
= 6476 13
= 1 121
= 1 5906
refl 1528
law 6481
subst 6480 1528 106 702 6482
refl 106
law 6484
subst 6479 106 1528 6483 6485
+ 1 797
+ 5906 5
= 1 6488
= 6488 1
+ 917 5
= 6491 1
+ 5 992
spec 32 121 5924
+ 17 5990
= 6495 25
spec 2772 1 2773
refl 1000
law 6498
subst 6496 122 992 6497 6499
+ 17 2003
= 1492 6501
spec 1157 121 1158
spec 6502 1 6503
subst 6492 1000 6493 6500 6504
subst 6492 6493 6487 6494 6505
= 6488 13
spec 2772 5 2773
refl 1623
law 6509
subst 6507 1528 797 6508 6510
subst 6490 999 6487 6506 6511
subst 6489 1623 6487 6512 6510
+ 121 13
+ 285 6385
= 6515 1
+ 5 5906
= 6517 8
refl 6376
law 6519
subst 6518 1528 797 6508 6520
all 6352
spec 34 121 702
spec 6522 1 6523
spec 5559 5 6524
subst 6516 6376 6487 6521 6525
= 6476 2003
refl 2586
law 6528
subst 6527 8 13 5783 6529
subst 6477 6514 6487 6526 6530
subst 6477 6487 1623 6513 6531
subst 6478 1528 106 6486 6532
subst 6477 107 17 6006 6533
mp 6474 6475 6534
intro 6535
mp 2007 702 6536
intro 6537
gen 6538
mp 110 702 6539
intro 6540
dne 6541
mp 1631 702 6542
intro 6543
gen 6544
mp 110 702 6545
intro 6546
dne 6547
intro 6548
intro 6549
gen 6550
gen 6551
gen 6552
mp 120 6473 6553
intro 6554
= 1046 1
spec 100 0 702
= 1116 1
subst 6558 5 1 702 1120
mp 6556 6557 6559
intro 6560
intro 6561
gen 6562
gen 6563
mp 105 6555 6564
intro 6565
= 1038 187
spec 94 51 702
= 1 6
subst 6569 187 210 1060 5730
subst 1043 210 187 6570 1040
mp 6567 6568 6571
intro 6572
gen 6573
mp 97 6566 6574
intro 6575
spec 89 1 702
spec 3 1 702
mp 3 6577 6578
intro 6579
gen 6580
mp 92 6576 6581
intro 6582
= 1044 1
spec 84 0 702
mp 6584 6585 1050
intro 6586
gen 6587
mp 87 6583 6588
intro 6589
* 1880 5
= 6591 1
* 1 18
* 5 1880
= 6594 1
+ 2058 64
+ 3148 6024
= 6597 1
+ 70 64
+ 142 6024
+ 142 1
= 6600 6601
spec 66 1 702
spec 65 5 6603
refl 6599
law 6605
subst 6602 64 59 6604 6606
+ 1 6024
= 6597 6608
spec 65 17 6603
refl 6596
law 6611
subst 6609 2058 70 6610 6612
subst 6598 6599 77 6607 6613
* 5 107
+ 3148 59
= 6615 6616
spec 74 1 702
spec 73 17 6618
spec 6617 5 6619
subst 6595 6596 77 6614 6620
* 1880 1
* 1 1880
= 6622 6623
spec 66 18 702
spec 6624 1 6625
subst 6592 6593 77 6621 6626
gen 6627
gen 6628
gen 6629
mp 81 6590 6630
intro 6631
* 17 5754
* 17 187
+ 69 6634
= 6633 6635
imp 72 6636
all 6637
* 5 1044
* 5 0
+ 59 6640
= 6639 6641
ind 72
* 17 1046
= 6644 1
+ 59 0
+ 69 0
= 6647 1953
* 17 0
= 1 6649
mul0 5
law 6651
refl 6640
law 6653
subst 6650 6640 0 6652 6654
refl 6646
law 6656
subst 6648 0 6640 6655 6657
= 1 6647
add0 59
law 6660
subst 6659 6646 59 6661 6657
subst 2031 6646 6641 6658 6662
= 6644 70
refl 6639
law 6665
subst 6664 1044 1 1050 6666
subst 6645 59 6641 6663 6667
mp 6642 6643 6668
* 106 5768
= 6670 1
* 17 9
s 18
* 106 6673
= 6674 1
+ 68 17
* 106 18
+ 6677 106
= 6678 1
+ 71 17
+ 1832 142
+ 6681 106
= 6682 1
+ 70 17
+ 69 6684
+ 142 106
+ 1832 6686
= 6687 1962
* 106 6
= 1 6689
mulS 17 1
law 6691
refl 6634
law 6693
subst 6690 6634 6684 6692 6694
refl 6685
law 6696
subst 6688 6684 6634 6695 6697
+ 6681 1
+ 1832 6601
= 6699 6700
* 121 106
+ 6702 5
+ 6703 1
+ 6702 8
= 6704 6705
all 6706
spec 23 69 702
spec 6707 70 6708
spec 6701 17 6709
subst 6683 6685 6635 6698 6710
= 6678 928
refl 6676
law 6713
subst 6712 68 71 702 6714
subst 6679 6680 6635 6711 6715
mulS 17 8
law 6717
subst 6675 6676 6635 6716 6718
= 6670 6125
addS 5 1
law 6721
refl 6633
law 6723
subst 6720 5754 9 6722 6724
subst 6671 6672 6635 6719 6725
intro 6726
gen 6727
mp 6638 6669 6728
gen 6729
gen 6730
mp 75 6632 6731
intro 6732
* 5 187
= 6734 5161
imp 65 6735
all 6736
* 1 0
= 6738 48
ind 65
= 6640 1
* 0 5
= 1 6742
spec 49 1 702
refl 48
law 6745
subst 6743 48 0 6744 6746
mul0 1
law 6748
subst 6741 0 48 6747 6749
mp 6739 6740 6750
* 17 6
= 6752 1
+ 59 5
+ 69 17
= 6755 1
+ 64 5
* 6 17
= 1 6758
spec 62 1 702
spec 61 5 6760
refl 5161
law 6762
subst 6759 5161 6757 6761 6763
= 6755 42
refl 6754
law 6766
subst 6765 59 64 702 6767
subst 6756 6757 5161 6764 6768
mulS 5 1
law 6770
subst 6753 6754 5161 6769 6771
intro 6772
gen 6773
mp 6737 6751 6774
gen 6775
mp 67 6733 6776
intro 6777
* 6 187
+ 6734 187
= 6779 6780
imp 61 6781
all 6782
+ 6738 0
= 5301 6784
ind 61
= 5305 1
+ 6640 0
= 1 6788
add0 6738
law 6790
refl 6784
law 6792
subst 6789 6784 6738 6791 6793
= 1 6640
refl 6738
law 6796
subst 6795 6738 0 6749 6797
subst 5486 6738 6784 6794 6798
subst 6787 0 6784 6799 5309
mp 6785 6786 6800
* 162 6
= 6802 1
+ 393 162
= 6804 1
+ 60 6
+ 69 5
+ 6807 162
= 6808 1
+ 60 5
s 6810
+ 6807 17
s 6812
= 6813 1
+ 6754 1
s 6815
+ 6755 5
s 6817
= 6818 1
+ 6754 187
+ 6755 6
= 6821 5756
= 1 6752
refl 6734
law 6824
subst 6823 6734 6754 6771 6825
refl 6820
law 6827
subst 6822 6754 6734 6826 6828
= 1 6821
addS 6754 1
law 6831
subst 6830 6820 6816 6832 6828
subst 6819 6820 6780 6829 6833
= 6813 187
+ 6807 1
+ 1953 5
= 6836 6837
+ 1832 5
+ 6839 1
+ 1962 5
= 6840 6841
all 6842
spec 29 59 702
spec 6843 1 6844
spec 6838 5 6845
refl 6811
law 6847
subst 6835 6810 6815 6846 6848
subst 6814 6816 6780 6834 6849
addS 60 5
law 6851
subst 6809 6811 6780 6850 6852
= 6804 5760
subst 6854 58 60 702 5434
subst 6805 6806 6780 6853 6855
mulS 6 1
law 6857
subst 6803 5432 6780 6856 6858
intro 6859
gen 6860
mp 6783 6801 6861
gen 6862
mp 63 6778 6863
intro 6864
* 51 187
= 6866 187
imp 56 6867
all 6868
* 51 0
= 6870 0
ind 56
mul0 51
law 6873
mp 6871 6872 6874
* 51 6
= 6876 1
+ 55 51
+ 372 51
= 6879 1
+ 55 0
s 6881
+ 372 0
s 6883
= 6884 1
s 55
= 373 187
refl 6886
law 6888
subst 6887 55 1 702 6889
= 6884 187
add0 55
law 6892
refl 6882
law 6894
subst 6891 6881 55 6893 6895
subst 6885 6886 187 6890 6896
addS 55 0
law 6898
subst 6880 6882 187 6897 6899
mulS 51 1
law 6901
subst 6877 6878 187 6900 6902
intro 6903
gen 6904
mp 6869 6875 6905
mp 57 6865 6906
intro 6907
= 1937 1
+ 6738 1
+ 6640 5
= 6911 1
= 6911 13
refl 6910
law 6914
subst 6913 6738 0 6749 6915
subst 6912 2 1 6578 6916
mulS 1 0
law 6918
subst 6909 6910 1 6917 6919
gen 6920
mp 54 6908 6921
intro 6922
* 0 187
= 6924 0
imp 49 6925
all 6926
* 0 0
= 6928 0
ind 49
mul0 0
law 6931
mp 6929 6930 6932
* 0 6
= 6934 1
+ 48 0
+ 6742 0
= 6937 1
add0 48
law 6939
subst 6938 48 0 702 6940
mulS 0 1
law 6942
subst 6935 6936 0 6941 6943
intro 6944
gen 6945
mp 6927 6933 6946
mp 50 6923 6947
intro 6948
= 107 25
imp 6950 3615
= 122 8
= 121 5
imp 6952 6953
all 6954
spec 40 17 702
spec 6955 5 6956
spec 6951 1 6957
= 129 1
= 1084 1
spec 14 5 1039
subst 6960 13 8 6961 702
subst 6959 42 8 6962 5864
mp 36 6958 6963
intro 6964
gen 6965
gen 6966
gen 6967
mp 47 6949 6968
intro 6969
+ 17 187
= 6971 5754
imp 6972 37
imp 38 6973
all 6974
= 1046 1044
imp 6976 98
ind 38
subst 6558 1044 1 1050 702
subst 1942 1046 1 6979 5775
intro 6980
mp 6977 6978 6981
= 5828 9
inj 25 8
law 6984
+ 106 6
= 6986 1
subst 6987 5754 9 6722 702
= 1 6986
addS 17 1
law 6990
refl 6971
law 6992
subst 6989 6971 5828 6991 6993
subst 5831 6971 9 6988 6994
mp 6983 6985 6995
mp 36 702 6996
intro 6997
intro 6998
gen 6999
mp 6975 6982 7000
gen 7001
gen 7002
mp 41 6970 7003
intro 7004
+ 106 18
= 7006 1
+ 1880 5
= 7008 1
+ 6385 1
+ 17 107
= 666 7011
spec 1157 17 1158
spec 7012 1 7013
= 7008 13
spec 2636 5 2637
refl 19
law 7017
subst 7015 18 6385 7016 7018
subst 7009 7010 31 7014 7019
= 1 7008
+ 106 25
= 1881 7022
spec 2602 5 2603
spec 7023 1 7024
subst 7021 19 20 7025 7018
subst 7007 19 31 7020 7026
gen 7027
gen 7028
gen 7029
mp 35 7005 7030
intro 7031
+ 17 13
+ 129 17
= 1 7034
spec 2602 1 2603
spec 1156 5 7036
refl 26
law 7038
subst 7035 26 7033 7037 7039
= 7006 107
refl 20
law 7042
subst 7041 8 13 5783 7043
subst 7007 7033 26 7040 7044
subst 7009 20 26 7045 7025
gen 7046
gen 7047
gen 7048
mp 30 7032 7049
intro 7050
+ 18 187
+ 17 5754
= 7052 7053
imp 21 7054
all 7055
+ 8 0
+ 5 1044
= 7057 7058
ind 21
+ 18 0
= 7061 1
= 18 25
= 1 1046
refl 1044
law 7065
subst 7064 1044 1 1050 7066
refl 8
law 7068
subst 7063 1 1044 7067 7069
add0 8
law 7071
subst 7062 8 7058 7070 7072
mp 7059 7060 7073
+ 1880 6
= 7075 1
s 19
s 7008
= 7078 1
s 20
s 7006
= 7081 1
+ 17 9
+ 106 6673
= 7084 107
= 1 5768
subst 7086 5754 9 6722 5801
refl 7083
law 7088
subst 7085 9 5754 7087 7089
= 1 7084
addS 17 8
law 7092
subst 7091 7083 7080 7093 7089
subst 7082 7083 7053 7090 7094
= 7078 187
refl 7077
law 7097
subst 7096 19 20 702 7098
subst 7079 7080 7053 7095 7099
addS 18 1
law 7101
subst 7076 7077 7053 7100 7102
intro 7103
gen 7104
mp 7056 7074 7105
gen 7106
gen 7107
mp 24 7051 7108
intro 7109
+ 187 5
= 5754 7111
imp 14 7112
all 7113
= 1044 2
ind 14
= 1 2190
refl 2
law 7118
subst 7117 2 1 6578 7119
subst 6556 1 2 7120 1050
mp 7115 7116 7121
= 6673 1
s 13
+ 6 17
= 1 7125
spec 11 1 702
spec 10 5 7127
refl 7111
law 7129
subst 7126 7111 7124 7128 7130
= 6673 187
refl 9
law 7133
subst 7132 8 13 702 7134
subst 7123 7124 7111 7131 7135
subst 5769 9 7111 7136 6722
intro 7137
gen 7138
mp 7114 7122 7139
gen 7140
mp 16 7110 7141
intro 7142
+ 6 187
s 5754
= 7144 7145
imp 10 7146
all 7147
+ 187 0
= 7149 1045
ind 10
+ 6 0
= 7152 1
subst 5705 1 1044 7067 5730
add0 187
law 7155
subst 7153 187 1045 7154 7156
mp 7150 7151 7157
+ 162 6
= 7159 1
s 7
s 5770
= 7162 1
s 9
s 6673
= 7165 187
refl 7164
law 7167
subst 7166 9 5754 7087 7168
= 7162 187
refl 7161
law 7171
subst 7170 7 9 702 7172
subst 7163 7164 7145 7169 7173
addS 6 1
law 7175
subst 7160 7161 7145 7174 7176
intro 7177
gen 7178
mp 7148 7158 7179
gen 7180
mp 12 7143 7181
intro 7182
+ 0 187
= 7184 187
imp 3 7185
all 7186
+ 0 0
= 7188 0
ind 3
add0 0
law 7191
mp 7189 7190 7192
+ 0 6
= 7194 1
s 2
s 2190
= 7197 187
refl 7196
law 7199
subst 7198 2 1 702 7200
addS 0 1
law 7202
subst 7195 7196 187 7201 7203
intro 7204
gen 7205
mp 7187 7193 7206
mp 4 7183 7207"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 3
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 3 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n0 + n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 + n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (n0 + n2)) + n4) = n3) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n0 + n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 + n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + n1)) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ (n0 + n2)) + n4) = n3)))))))))) :=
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
