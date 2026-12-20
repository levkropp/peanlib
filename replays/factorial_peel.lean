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
s 25
= 24 26
imp 27 9
all 28
imp 29 9
s 5
+ 31 3
v n3
* 23 33
s 34
= 32 35
imp 36 9
all 37
imp 38 9
v n4
* 3 35
+ 41 5
= 40 42
imp 43 9
all 44
imp 45 9
imp 46 9
imp 39 47
imp 48 9
* 23 5
s 50
+ 51 3
s 23
* 53 33
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 40 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 49 68
imp 30 69
all 70
all 71
s 33
+ 73 3
s 40
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 33
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 72 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
v n7
= 24 104
imp 105 9
all 106
imp 107 9
imp 108 69
all 109
all 110
v n5
s 112
* 113 5
s 114
= 74 115
imp 116 9
all 117
imp 118 9
* 3 115
+ 120 33
= 13 121
imp 122 9
all 123
imp 124 9
imp 125 9
imp 119 126
imp 127 9
imp 128 9
imp 111 129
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
* 23 3
= 5 141
imp 142 9
imp 140 143
imp 144 9
imp 145 9
all 146
imp 147 9
imp 103 148
all 149
all 150"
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
+ 51 1
= 204 6
imp 205 89
all 206
imp 207 89
all 208
s 112
= 7 210
imp 211 89
all 212
imp 213 89
* 210 1
+ 215 5
= 216 17
imp 217 89
all 218
imp 219 89
imp 220 89
imp 214 221
imp 222 89
imp 223 89
all 224
imp 225 89
all 226
all 227
* 159 112
s 229
= 7 230
imp 231 89
all 232
imp 233 89
* 230 1
+ 235 5
= 236 127
imp 237 89
all 238
imp 239 89
imp 240 89
imp 234 241
imp 242 89
* 1 230
+ 244 5
= 127 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 234 250
imp 251 89
imp 243 252
all 253
all 254
all 255
all 256
imp 252 89
all 258
imp 259 89
all 260
all 261
all 262
= 7 17
imp 264 89
all 265
imp 266 89
imp 183 267
all 268
all 269
s 127
+ 271 1
v n5
s 273
= 272 274
imp 275 89
all 276
imp 277 89
* 271 5
+ 279 112
= 280 273
* 271 1
+ 282 17
= 283 273
imp 284 187
imp 281 285
imp 278 286
all 287
all 288
all 289
all 290
all 291
all 292
= 160 210
imp 294 89
all 295
imp 296 89
+ 215 17
= 298 127
imp 299 89
all 300
imp 301 89
imp 302 89
imp 297 303
imp 304 89
= 216 127
imp 306 89
all 307
imp 308 89
imp 309 89
imp 214 310
imp 311 89
imp 312 104
imp 305 313
all 314
all 315
all 316
all 317
imp 252 243
all 319
all 320
all 321
all 322
* 210 127
s 324
= 160 325
imp 326 89
all 327
imp 328 89
* 1 325
+ 330 17
= 273 331
imp 332 89
all 333
imp 334 89
imp 335 89
imp 329 336
imp 337 89
= 7 325
imp 339 89
all 340
imp 341 89
+ 330 5
= 273 343
imp 344 89
all 345
imp 346 89
imp 347 89
imp 342 348
imp 349 89
imp 350 104
imp 338 351
all 352
all 353
all 354
all 355
all 356
s 51
+ 358 1
* 51 5
s 360
= 359 361
imp 362 89
all 363
imp 364 89
* 1 361
+ 366 51
= 17 367
imp 368 89
all 369
imp 370 89
imp 371 89
imp 365 372
imp 373 89
v n6
s 375
= 160 376
imp 377 89
all 378
imp 379 89
* 159 5
s 381
+ 382 1
s 159
* 384 112
s 385
= 383 386
imp 387 89
all 388
imp 389 89
* 1 386
+ 391 381
= 127 392
imp 393 89
all 394
imp 395 89
imp 396 89
imp 390 397
imp 398 89
imp 252 399
imp 380 400
all 401
all 402
+ 210 1
s 271
* 405 5
s 406
= 404 407
imp 408 89
all 409
imp 410 89
* 1 407
+ 412 112
= 17 413
imp 414 89
all 415
imp 416 89
imp 417 89
imp 411 418
imp 419 89
imp 420 89
imp 403 421
imp 422 89
imp 423 89
imp 374 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 429 89
all 430
hyp
v n8
= 160 433
imp 434 89
all 435
imp 436 89
imp 437 400
all 438
all 439
* 376 5
s 441
= 404 442
imp 443 89
all 444
imp 445 89
* 1 442
+ 447 112
= 17 448
imp 449 89
all 450
imp 451 89
imp 452 89
imp 446 453
imp 454 89
imp 455 89
imp 440 456
imp 457 89
imp 458 89
imp 374 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 464 89
all 465
imp 466 89
= 17 215
imp 468 89
imp 467 469
imp 470 89
imp 471 89
all 472
imp 473 89
v n9
= 160 475
imp 476 89
all 477
imp 478 89
imp 479 400
all 480
all 481
v n7
s 483
* 484 5
s 485
= 404 486
imp 487 89
all 488
imp 489 89
* 1 486
+ 491 112
= 17 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
imp 499 89
imp 482 500
imp 501 89
imp 502 89
imp 374 503
imp 504 89
imp 505 89
all 506
imp 507 89
imp 508 89
all 509
imp 510 89
= 112 282
imp 512 89
imp 511 513
imp 514 89
imp 515 89
all 516
imp 517 89
* 274 17
s 519
= 7 520
imp 521 89
all 522
imp 523 89
* 1 520
+ 525 5
= 112 526
imp 527 89
all 528
imp 529 89
imp 530 89
imp 524 531
imp 532 89
imp 533 89
all 534
= 273 245
imp 536 89
all 537
imp 538 89
imp 539 89
imp 234 540
imp 541 89
imp 542 89
all 543
imp 544 89
all 545
spec 262 5 432
spec 546 1 547
spec 260 112 548
v n10
= 160 550
imp 551 89
all 552
imp 553 89
imp 554 400
all 555
all 556
s 433
* 558 5
s 559
= 404 560
imp 561 89
all 562
imp 563 89
* 1 560
+ 565 112
= 17 566
imp 567 89
all 568
imp 569 89
imp 570 89
imp 564 571
imp 572 89
imp 573 89
imp 557 574
imp 575 89
imp 576 89
imp 374 577
imp 578 89
imp 579 89
all 580
imp 581 89
imp 582 89
all 583
imp 584 89
* 274 1
= 127 586
imp 587 89
imp 585 588
imp 589 89
imp 590 89
all 591
imp 592 89
spec 591 1 432
= 127 367
imp 595 89
all 596
imp 597 89
imp 598 89
imp 365 599
imp 600 89
= 375 245
imp 602 89
all 603
imp 604 89
imp 605 89
imp 234 606
imp 607 89
= 375 392
imp 609 89
all 610
imp 611 89
imp 612 89
imp 390 613
imp 614 89
imp 608 615
imp 437 616
all 617
all 618
= 160 442
imp 620 89
all 621
imp 622 89
+ 447 17
= 127 624
imp 625 89
all 626
imp 627 89
imp 628 89
imp 623 629
imp 630 89
imp 631 89
imp 619 632
imp 633 89
imp 634 89
imp 601 635
imp 636 89
imp 637 89
all 638
imp 639 89
spec 509 17 432
* 51 17
s 642
= 359 643
imp 644 89
all 645
imp 646 89
* 1 643
+ 648 51
= 112 649
imp 650 89
all 651
imp 652 89
imp 653 89
imp 647 654
imp 655 89
= 160 483
imp 657 89
all 658
imp 659 89
* 159 127
s 661
= 7 662
imp 663 89
all 664
imp 665 89
* 1 662
+ 667 5
= 273 668
imp 669 89
all 670
imp 671 89
imp 672 89
imp 666 673
imp 674 89
* 384 127
s 676
= 383 677
imp 678 89
all 679
imp 680 89
* 1 677
+ 682 381
= 273 683
imp 684 89
all 685
imp 686 89
imp 687 89
imp 681 688
imp 689 89
imp 675 690
imp 660 691
all 692
all 693
imp 694 534
imp 695 89
imp 696 89
imp 656 697
imp 698 89
spec 638 5 432
mp 656 432 432
= 160 484
imp 702 89
all 703
imp 704 89
= 404 558
imp 706 89
all 707
imp 708 89
* 210 273
s 710
= 7 711
imp 712 89
all 713
imp 714 89
* 1 711
+ 716 5
= 375 717
imp 718 89
all 719
imp 720 89
imp 721 89
imp 715 722
imp 723 89
* 210 5
s 725
+ 726 1
s 210
* 728 273
s 729
= 727 730
imp 731 89
all 732
imp 733 89
* 1 730
+ 735 725
= 375 736
imp 737 89
all 738
imp 739 89
imp 740 89
imp 734 741
imp 742 89
imp 724 743
imp 709 744
s 475
= 160 746
imp 747 89
all 748
imp 749 89
* 159 375
s 751
= 7 752
imp 753 89
all 754
imp 755 89
* 1 752
+ 757 5
= 483 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 756 763
imp 764 89
* 384 375
s 766
= 383 767
imp 768 89
all 769
imp 770 89
* 1 767
+ 772 381
= 483 773
imp 774 89
all 775
imp 776 89
imp 777 89
imp 771 778
imp 779 89
imp 765 780
imp 750 781
all 782
spec 783 5 432
spec 745 1 784
+ 483 1
= 786 484
imp 787 89
all 788
imp 789 89
= 404 433
imp 791 89
all 792
imp 793 89
+ 433 1
= 795 5
imp 796 89
all 797
imp 798 89
= 404 5
imp 800 89
all 801
imp 802 89
imp 799 803
imp 794 804
= 272 17
imp 806 89
all 807
imp 808 89
= 272 5
imp 810 89
all 811
imp 812 89
imp 108 813
imp 809 814
all 815
spec 125 6 432
spec 816 375 817
spec 805 376 818
mp 660 819 432
spec 102 375 432
mp 790 820 821
mp 705 785 822
mp 675 823 432
intro 824
intro 825
gen 826
gen 827
mp 694 432 828
mp 533 829 432
intro 830
mp 696 701 831
intro 832
mp 699 700 833
intro 834
mp 640 641 835
intro 836
mp 511 432 837
* 274 5
s 839
+ 840 1
s 274
* 842 17
s 843
= 841 844
imp 845 89
all 846
imp 847 89
* 1 844
+ 849 839
= 112 850
imp 851 89
all 852
imp 853 89
imp 854 89
imp 848 855
imp 856 89
= 272 844
imp 858 89
all 859
imp 860 89
+ 849 127
= 112 862
imp 863 89
all 864
imp 865 89
imp 866 89
imp 861 867
imp 868 89
+ 274 1
s 376
* 871 112
s 872
= 870 873
imp 874 89
all 875
imp 876 89
* 1 873
+ 878 273
= 127 879
imp 880 89
all 881
imp 882 89
imp 883 89
imp 877 884
imp 885 89
= 7 873
imp 887 89
all 888
imp 889 89
+ 878 5
= 127 891
imp 892 89
all 893
imp 894 89
imp 895 89
imp 890 896
imp 897 89
= 127 1
imp 898 899
imp 886 900
s 484
* 902 127
s 903
= 160 904
imp 905 89
all 906
imp 907 89
* 1 904
+ 909 17
= 273 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 908 915
imp 916 89
= 7 904
imp 918 89
all 919
imp 920 89
+ 909 5
= 273 922
imp 923 89
all 924
imp 925 89
imp 926 89
imp 921 927
imp 928 89
imp 929 104
imp 917 930
all 931
= 160 711
imp 933 89
all 934
imp 935 89
+ 716 17
= 375 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 936 942
imp 943 89
imp 724 104
imp 944 945
all 946
all 947
= 483 331
imp 949 89
all 950
imp 951 89
imp 952 89
imp 329 953
imp 954 89
= 483 343
imp 956 89
all 957
imp 958 89
imp 959 89
imp 342 960
imp 961 89
imp 962 104
imp 955 963
all 964
all 965
all 966
spec 356 17 432
spec 967 5 968
spec 948 271 969
spec 932 112 970
spec 901 282 971
mp 869 972 432
= 870 274
imp 974 89
all 975
imp 976 89
+ 376 1
= 978 376
imp 979 89
all 980
imp 981 89
* 376 112
s 983
= 7 984
imp 985 89
all 986
imp 987 89
* 1 984
+ 989 5
= 127 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 988 995
imp 996 89
+ 442 1
= 998 873
imp 999 89
all 1000
imp 1001 89
+ 878 441
= 127 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1002 1008
imp 1009 89
imp 997 1010
imp 982 1011
imp 705 691
all 1013
spec 1014 127 432
spec 1012 1 1015
spec 92 271 432
mp 977 1016 1017
mp 533 1018 432
mp 857 973 1019
mp 512 838 1020
intro 1021
mp 515 594 1022
intro 1023
mp 593 432 1024
intro 1025
gen 1026
mp 535 549 1027
intro 1028
dne 1029
intro 1030
mp 420 432 432
intro 1032
intro 1033
mp 422 432 1034
intro 1035
dne 1036
mp 420 1031 1037
intro 1038
mp 403 432 432
intro 1040
intro 1041
mp 422 432 1042
intro 1043
dne 1044
mp 403 1039 1045
intro 1046
mp 423 432 432
intro 1048
intro 1049
mp 425 432 1050
intro 1051
dne 1052
mp 423 1047 1053
intro 1054
mp 374 432 432
intro 1056
intro 1057
mp 425 432 1058
intro 1059
dne 1060
mp 374 1055 1061
intro 1062
mp 426 1063 432
mp 518 432 1064
intro 1065
gen 1066
mp 428 432 1067
intro 1068
dne 1069
mp 474 432 1070
intro 1071
gen 1072
mp 431 432 1073
intro 1074
dne 1075
intro 1076
gen 1077
gen 1078
intro 1079
* 325 1
+ 1081 5
= 1082 273
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 342 1087
imp 1088 89
+ 1081 17
= 1090 273
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 329 1095
imp 1096 89
* 271 273
s 1098
= 404 1099
imp 1100 89
all 1101
imp 1102 89
* 1099 1
+ 1104 112
= 1105 375
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1103 1110
imp 1111 89
= 7 1099
imp 1113 89
all 1114
imp 1115 89
+ 1104 5
= 1117 375
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1116 1122
imp 1123 89
= 17 1
imp 1124 1125
imp 1112 1126
* 274 375
s 1128
= 160 1129
imp 1130 89
all 1131
imp 1132 89
* 1129 1
+ 1134 17
= 1135 483
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1133 1140
imp 1141 89
= 7 1129
imp 1143 89
all 1144
imp 1145 89
+ 1134 5
= 1147 483
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
imp 1146 1152
imp 1153 89
imp 1154 104
imp 1142 1155
all 1156
= 298 433
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
imp 297 1162
imp 1163 89
= 216 433
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 214 1169
imp 1170 89
imp 1171 104
imp 1164 1172
all 1173
all 1174
spec 317 127 432
spec 1175 229 1176
spec 1157 5 1177
spec 1127 1 1178
* 1 1099
+ 1180 5
= 375 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1116 1186
imp 1187 89
imp 1188 1124
* 752 1
+ 1190 5
= 1191 483
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 756 1196
imp 1197 89
imp 765 1198
all 1199
= 433 245
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
imp 234 1205
imp 1206 89
= 236 433
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
imp 234 1212
imp 1213 89
imp 1207 1214
all 1215
all 1216
spec 322 127 432
spec 1217 112 1218
spec 1200 17 1219
spec 1189 5 1220
mp 338 1221 432
mp 1097 1179 1222
spec 1189 1 1220
mp 350 1224 432
mp 1089 1223 1225
intro 1226
intro 1227
gen 1228
gen 1229
gen 1230
gen 1231
gen 1232
mp 357 1080 1233
intro 1234
mp 234 432 432
intro 1236
intro 1237
mp 251 432 1238
intro 1239
dne 1240
mp 234 432 1241
mp 249 432 432
intro 1243
intro 1244
mp 251 432 1245
intro 1246
dne 1247
spec 1092 1 432
* 325 5
+ 1250 17
= 1251 1
= 1 273
refl 127
law 1254
subst 1253 127 245 432 1255
= 1251 42
= 1081 330
spec 66 230 432
spec 1258 1 1259
refl 236
law 1261
subst 1257 235 244 1260 1262
subst 1252 245 127 1256 1263
mp 237 1249 1264
intro 1265
mp 1094 432 1266
intro 1267
gen 1268
mp 248 1248 1269
intro 1270
dne 1271
mp 240 1242 1272
intro 1273
intro 1274
gen 1275
gen 1276
gen 1277
gen 1278
mp 323 1235 1279
intro 1280
imp 284 89
all 1282
= 112 17
+ 279 17
= 280 1285
+ 1 127
+ 1 112
= 1287 1288
= 127 112
imp 1289 1290
+ 1 273
= 1292 13
= 273 5
imp 1293 1294
all 1295
spec 46 112 432
spec 1296 17 1297
spec 1291 279 1298
+ 519 127
= 1300 1
= 375 1
+ 586 112
+ 519 112
= 1303 1304
= 1 5
= 1 17
= 8 112
imp 1308 89
all 1309
imp 1310 89
imp 1311 1125
imp 121 1312
spec 202 5 432
spec 1313 1 1314
= 404 274
imp 1316 89
all 1317
imp 1318 89
= 272 376
imp 1320 89
all 1321
imp 1322 89
+ 839 112
= 1324 375
+ 586 127
= 1326 375
imp 1327 187
imp 1325 1328
imp 1323 1329
= 870 484
imp 1331 89
all 1332
imp 1333 89
+ 441 127
= 1335 483
* 376 1
+ 1337 273
= 1338 483
imp 1339 187
imp 1336 1340
imp 1334 1341
all 1342
= 978 558
imp 1344 89
all 1345
imp 1346 89
+ 485 273
= 1348 433
* 484 1
+ 1350 17
= 1351 433
imp 1352 187
imp 1349 1353
imp 1347 1354
all 1355
all 1356
= 272 746
imp 1358 89
all 1359
imp 1360 89
+ 559 112
= 1362 475
* 558 1
+ 1364 17
= 1365 475
imp 1366 187
imp 1363 1367
imp 1361 1368
all 1369
all 1370
all 1371
= 280 550
= 283 550
imp 1374 187
imp 1373 1375
imp 278 1376
all 1377
all 1378
all 1379
all 1380
spec 292 273 432
spec 1381 127 1382
spec 1372 17 1383
spec 1357 112 1384
spec 1343 1 1385
spec 1330 5 1386
mp 1319 1387 432
mp 284 1388 432
mp 281 1389 432
mp 108 1315 1390
= 870 376
imp 1392 89
all 1393
imp 1394 89
= 1300 375
= 1303 375
imp 1397 1311
imp 1396 1398
imp 1395 1399
= 978 484
imp 1401 89
all 1402
imp 1403 89
+ 441 273
= 1405 483
+ 1337 127
= 1407 483
imp 1408 187
imp 1406 1409
imp 1404 1410
all 1411
+ 484 1
= 1413 558
imp 1414 89
all 1415
imp 1416 89
+ 485 375
= 1418 433
imp 1419 1353
imp 1417 1420
all 1421
all 1422
spec 1372 112 1383
spec 1423 17 1424
spec 1412 5 1425
spec 1400 1 1426
mp 278 1427 432
mp 281 1428 432
mp 284 1429 432
mp 187 1391 1430
refl 5
law 1432
subst 1307 5 1 1431 1433
refl 1
law 1435
subst 1306 1 5 1434 1436
refl 1285
law 1438
subst 1305 5 1 1437 1439
= 1 1324
refl 283
law 1442
subst 1441 283 273 432 1443
subst 1302 283 1285 1440 1444
subst 1301 273 1285 1445 432
mp 1286 1299 1446
mp 1284 432 1447
intro 1448
gen 1449
mp 1283 432 1450
intro 1451
dne 1452
mp 37 432 1453
intro 1454
gen 1455
mp 301 432 1456
intro 1457
dne 1458
intro 1459
mp 309 432 432
intro 1461
intro 1462
mp 311 432 1463
intro 1464
dne 1465
mp 309 1460 1466
intro 1467
mp 214 432 432
intro 1469
intro 1470
mp 311 432 1471
intro 1472
dne 1473
mp 214 1468 1474
intro 1475
mp 312 1476 432
intro 1477
mp 302 432 432
intro 1479
intro 1480
mp 304 432 1481
intro 1482
dne 1483
mp 302 1478 1484
intro 1485
mp 297 432 432
intro 1487
intro 1488
mp 304 432 1489
intro 1490
dne 1491
mp 297 1486 1492
intro 1493
mp 305 1494 432
intro 1495
intro 1496
gen 1497
gen 1498
gen 1499
gen 1500
mp 318 1281 1501
intro 1502
s 1300
+ 1504 1
= 1505 1300
imp 1506 89
all 1507
imp 1508 89
spec 172 280 432
+ 1324 1
= 1511 1300
imp 1512 89
all 1513
imp 1514 89
= 1505 1324
imp 1516 89
all 1517
imp 1518 89
+ 983 273
s 1520
+ 1521 1
* 376 17
+ 1523 127
= 1522 1524
imp 1525 89
all 1526
imp 1527 89
+ 1524 1
= 1529 5
imp 1530 89
all 1531
imp 1532 89
= 1522 5
imp 1534 89
all 1535
imp 1536 89
imp 1533 1537
imp 1528 1538
* 484 127
+ 1540 375
s 1541
+ 1542 1
= 1543 17
imp 1544 89
all 1545
imp 1546 89
= 1543 5
imp 1548 89
all 1549
imp 1550 89
imp 108 1551
imp 1547 1552
all 1553
s 280
spec 125 1555 432
spec 1554 283 1556
spec 1539 280 1557
+ 519 274
+ 1559 1
= 1560 1324
imp 1561 89
all 1562
imp 1563 89
= 1505 1559
imp 1565 89
all 1566
imp 1567 89
+ 983 376
= 1522 1569
imp 1570 89
all 1571
imp 1572 89
+ 1569 1
= 1574 5
imp 1575 89
all 1576
imp 1577 89
imp 1578 1537
imp 1573 1579
+ 279 271
spec 1554 1581 1556
spec 1580 283 1582
+ 519 271
+ 1584 1
= 1585 1559
imp 1586 89
all 1587
imp 1588 89
= 1505 1584
imp 1590 89
all 1591
imp 1592 89
+ 983 274
= 1522 1594
imp 1595 89
all 1596
imp 1597 89
+ 1594 1
= 1599 5
imp 1600 89
all 1601
imp 1602 89
imp 1603 1537
imp 1598 1604
+ 279 210
spec 1554 1606 1556
spec 1605 1581 1607
= 1555 1606
= 1504 1
imp 1610 1537
spec 110 1555 432
spec 1611 1606 1612
= 1 1584
addS 279 112
law 1615
refl 1606
law 1617
subst 1614 1606 1555 1616 1618
mp 1609 1613 1619
mp 1593 1608 1620
+ 519 1
= 1622 519
imp 1623 89
all 1624
imp 1625 89
+ 983 1
= 1627 983
imp 1628 89
all 1629
imp 1630 89
= 870 5
imp 1632 89
all 1633
imp 1634 89
+ 983 5
= 1599 1636
imp 1637 89
all 1638
imp 1639 89
imp 1635 1640
imp 1631 1641
+ 1540 1
= 1643 1540
imp 1644 89
all 1645
imp 1646 89
+ 1540 17
+ 1648 1
+ 1540 5
= 1649 1650
imp 1651 89
all 1652
imp 1653 89
imp 108 1654
imp 1647 1655
all 1656
* 558 273
+ 1658 1
= 1659 112
imp 1660 89
all 1661
imp 1662 89
+ 1658 17
+ 1664 1
= 1665 135
imp 1666 89
all 1667
imp 1668 89
imp 108 1669
imp 1663 1670
all 1671
all 1672
spec 144 279 432
spec 1673 279 1674
spec 1657 210 1675
spec 1642 271 1676
spec 92 279 432
mp 1626 1677 1678
mp 278 1679 432
mp 1589 1621 1680
mp 1568 1583 1681
+ 839 1
= 1683 1324
imp 1684 89
all 1685
imp 1686 89
= 1560 839
imp 1688 89
all 1689
imp 1690 89
= 1574 1523
imp 1692 89
all 1693
imp 1694 89
+ 1523 1
= 1696 5
imp 1697 89
all 1698
imp 1699 89
imp 1700 1578
imp 1695 1701
+ 1540 484
+ 1703 1
= 1704 17
imp 1705 89
all 1706
imp 1707 89
= 1704 5
imp 1709 89
all 1710
imp 1711 89
imp 108 1712
imp 1708 1713
all 1714
spec 125 1581 432
spec 1715 282 1716
spec 1702 283 1717
* 274 159
+ 1719 1
= 1720 839
imp 1721 89
all 1722
imp 1723 89
= 1560 1719
imp 1725 89
all 1726
imp 1727 89
* 376 210
= 1574 1729
imp 1730 89
all 1731
imp 1732 89
+ 1729 1
= 1734 5
imp 1735 89
all 1736
imp 1737 89
imp 1738 1578
imp 1733 1739
* 271 6
spec 1715 1741 1716
spec 1740 282 1742
= 1581 1741
= 1559 1
imp 1745 1578
spec 110 1581 432
spec 1746 1741 1747
= 1 1719
mulS 271 5
law 1750
refl 1741
law 1752
subst 1749 1741 1581 1751 1753
mp 1744 1748 1754
mp 1728 1743 1755
= 1734 441
imp 1757 89
all 1758
imp 1759 89
imp 803 1760
imp 982 1761
= 1413 484
imp 1763 89
all 1764
imp 1765 89
* 484 17
+ 1767 1
= 1768 485
imp 1769 89
all 1770
imp 1771 89
imp 108 1772
imp 1766 1773
all 1774
+ 558 1
= 1776 112
imp 1777 89
all 1778
imp 1779 89
* 558 17
+ 1781 1
= 1782 148
imp 1783 89
all 1784
imp 1785 89
imp 108 1786
imp 1780 1787
all 1788
all 1789
spec 157 271 432
spec 1790 271 1791
spec 1775 6 1792
spec 1762 1 1793
mp 977 1794 1017
mp 195 1795 432
mp 1724 1756 1796
mp 1691 1718 1797
= 283 283
spec 1685 17 432
mp 1799 1800 1443
intro 1801
mp 1687 1798 1802
mp 1564 1682 1803
mp 1519 1558 1804
= 283 280
= 1324 1
imp 1807 1533
spec 110 283 432
spec 1808 280 1809
= 1 1300
refl 280
law 1812
subst 1811 280 273 432 1813
subst 1807 273 280 1814 432
mp 1806 1810 1815
mp 1515 1805 1816
mp 1509 1510 1817
intro 1818
imp 187 89
spec 269 1 432
spec 268 5 1821
mp 1820 1822 432
mp 195 1819 1823
intro 1824
dne 1825
intro 1826
intro 1827
intro 1828
gen 1829
gen 1830
gen 1831
gen 1832
gen 1833
gen 1834
mp 293 1503 1835
intro 1836
imp 1306 89
spec 198 1 432
spec 197 5 1839
imp 121 89
imp 1841 1311
spec 189 5 432
spec 1842 1 1843
mp 183 1844 432
mp 187 1840 1845
imp 1125 121
spec 110 5 432
spec 1847 1 1848
subst 1306 1 5 432 1436
mp 104 1849 1850
mp 108 432 1851
intro 1852
mp 1838 1846 1853
intro 1854
gen 1855
gen 1856
mp 270 1837 1857
intro 1858
imp 243 89
all 1860
= 1082 17
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
imp 342 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
* 176 5
spec 227 1872 432
spec 1871 17 1873
imp 350 89
all 1875
imp 1876 89
spec 1875 1 432
imp 1089 350
* 159 273
s 1880
= 7 1881
imp 1882 89
all 1883
imp 1884 89
* 1881 1
+ 1886 5
= 1887 375
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1885 1892
imp 1893 89
* 1 1881
+ 1895 5
= 375 1896
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 1885 1901
imp 1902 89
imp 1894 1903
all 1904
= 236 483
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 234 1910
imp 1911 89
= 483 245
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
imp 234 1917
imp 1918 89
imp 1912 1919
all 1920
all 1921
spec 256 112 432
spec 1922 17 1923
spec 1905 5 1924
spec 1879 1 1925
mp 243 1926 432
mp 252 1878 1927
intro 1928
mp 1877 432 1929
intro 1930
gen 1931
mp 1861 1874 1932
intro 1933
dne 1934
gen 1935
gen 1936
gen 1937
mp 263 1859 1938
intro 1939
mp 242 432 1238
intro 1941
dne 1942
mp 234 432 1943
mp 240 432 432
intro 1945
intro 1946
mp 242 432 1947
intro 1948
dne 1949
spec 333 1 432
= 273 1
= 1 1251
subst 1953 236 127 432 1262
subst 1952 236 245 1263 1954
mp 246 1951 1955
intro 1956
mp 335 432 1957
intro 1958
gen 1959
mp 239 1950 1960
intro 1961
dne 1962
mp 249 1944 1963
intro 1964
intro 1965
gen 1966
gen 1967
gen 1968
gen 1969
mp 257 1940 1970
intro 1971
= 216 159
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 214 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 226 1982
all 1983
= 7 159
imp 1985 89
all 1986
imp 1987 89
* 159 1
+ 1989 5
= 1990 0
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
imp 1988 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
ind 226
+ 58 0
= 2002 0
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 208 2007
imp 2008 89
spec 1998 0 432
spec 208 1 432
mp 208 432 2011
* 176 0
+ 2013 0
= 2014 0
spec 2004 0 432
* 6 0
+ 2017 0
= 2018 1
mul0 176
law 2020
add0 2013
law 2022
subst 2019 2013 0 2021 2023
mp 2015 2016 2024
intro 2025
mp 2006 2012 2026
intro 2027
mp 2009 2010 2028
intro 2029
mp 2000 2001 2030
= 7 271
imp 2032 89
all 2033
imp 2034 89
+ 282 5
= 2036 210
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 2035 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
mp 220 432 432
intro 2047
intro 2048
mp 222 432 2049
intro 2050
dne 2051
= 7 274
imp 2053 89
all 2054
imp 2055 89
+ 586 5
= 2057 271
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 2056 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
= 6 210
imp 2068 89
+ 384 1
= 2070 271
imp 2071 89
all 2072
imp 2073 89
+ 282 159
= 2075 210
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2074 2080
imp 2081 89
spec 2065 6 432
= 160 271
imp 2084 89
all 2085
imp 2086 89
= 159 1
imp 2088 89
+ 728 1
= 2090 5
imp 2091 89
all 2092
imp 2093 89
imp 2089 2094
imp 803 2095
spec 198 6 432
spec 2096 210 2097
mp 2087 2098 432
mp 2069 2099 432
mp 2074 432 2100
+ 215 6
= 2102 159
spec 2077 1 432
+ 279 159
= 2105 1
s 216
s 1285
= 2108 176
refl 2107
law 2110
subst 2109 216 17 432 2111
addS 215 5
law 2113
subst 2106 2107 159 2112 2114
mp 2103 2104 2115
intro 2116
mp 2079 2101 2117
intro 2118
mp 2082 2083 2119
intro 2120
mp 2067 432 2121
intro 2122
= 204 271
imp 2124 89
all 2125
imp 2126 89
+ 282 0
= 2128 210
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 2127 2133
imp 2134 89
spec 2065 0 432
spec 208 112 432
mp 2127 432 2137
* 210 176
+ 2139 0
= 2140 159
spec 2130 176 432
+ 1741 0
= 2143 1
+ 215 210
= 1581 1
+ 64 1
+ 64 159
= 2147 2148
= 1 271
= 1 159
refl 6
law 2152
subst 2151 6 210 432 2153
refl 210
law 2155
subst 2150 210 6 2154 2156
+ 58 6
refl 2158
law 2159
subst 2149 6 210 2157 2160
subst 2146 2102 159 2115 2161
mulS 210 1
law 2163
add0 2139
law 2165
subst 2144 2139 2145 2164 2166
subst 2144 2145 159 2162 2167
mp 2141 2142 2168
intro 2169
mp 2132 2138 2170
intro 2171
mp 2135 2136 2172
intro 2173
mp 2067 432 2174
intro 2175
mp 2069 2123 2176
intro 2177
dne 2178
mp 2067 432 2179
intro 2180
gen 2181
mp 219 2052 2182
intro 2183
dne 2184
intro 2185
mp 222 432 1471
intro 2187
dne 2188
mp 214 2186 2189
mp 2046 432 2190
intro 2191
gen 2192
mp 225 432 2193
intro 2194
dne 2195
intro 2196
gen 2197
mp 1984 2031 2198
gen 2199
mp 228 1972 2200
intro 2201
imp 97 208
spec 166 0 432
spec 2203 1 2204
spec 97 1 432
mp 97 2205 2206
gen 2207
mp 209 2202 2208
intro 2209
= 160 17
imp 2211 89
all 2212
imp 2213 89
spec 172 5 432
= 404 17
imp 2216 89
all 2217
imp 2218 89
imp 108 803
imp 2219 2220
spec 816 1 817
spec 2221 5 2222
imp 1125 89
imp 2224 803
imp 121 2225
spec 198 5 432
spec 2226 1 2227
mp 108 2228 432
mp 191 2229 432
mp 195 2223 2230
mp 187 2231 432
mp 2214 2215 2232
intro 2233
dne 2234
intro 2235
intro 2236
gen 2237
gen 2238
mp 203 2210 2239
intro 2240
spec 181 1 432
mp 175 2242 432
= 272 112
imp 2244 89
all 2245
imp 2246 89
spec 2245 1 432
+ 271 5
= 2249 1
= 1 112
= 1 133
refl 135
law 2253
subst 2252 135 17 432 2254
refl 17
law 2256
subst 2251 17 135 2255 2257
= 2249 128
subst 1307 5 176 432 1433
+ 51 1288
+ 112 176
+ 127 6
= 1 2263
= 2263 1
+ 112 204
+ 51 5
+ 127 2267
= 2268 1
+ 51 113
+ 127 5
+ 51 2271
= 2272 204
= 128 1287
spec 15 112 432
spec 2274 1 2275
refl 2270
law 2277
subst 2273 113 1288 2276 2278
+ 127 204
+ 51 128
= 2280 2281
+ 273 8
+ 273 1
+ 5 2284
= 2283 2285
all 2286
spec 34 112 432
spec 2287 51 2288
spec 2282 1 2289
subst 2269 2270 2261 2279 2290
= 2263 128
= 6 1
+ 1 51
spec 15 1 432
spec 14 51 2295
+ 5 51
= 1 2297
= 2297 1
+ 1 0
s 2300
+ 5 0
s 2302
= 2303 176
add0 1
law 2305
refl 2301
law 2307
subst 2304 2300 1 2306 2308
addS 1 0
law 2310
subst 2299 2301 176 2309 2311
refl 2294
law 2313
subst 2298 2294 176 2312 2314
subst 2293 2294 204 2296 2315
refl 2262
law 2317
subst 2292 176 204 2316 2318
subst 2265 2266 2261 2291 2319
subst 2264 2262 2261 2320 2318
+ 51 112
+ 2322 1
+ 51 127
+ 2324 5
= 2325 1
+ 2324 1
= 2327 2281
+ 2267 1
+ 51 8
= 2329 2330
all 2331
spec 23 51 432
spec 2332 112 2333
spec 2328 1 2334
subst 2326 2270 2261 2279 2335
= 2249 13
= 271 1
+ 112 51
spec 2274 51 2275
+ 127 51
= 1 2341
= 2341 1
+ 112 0
s 2344
+ 127 0
s 2346
= 2347 176
add0 112
law 2349
refl 2345
law 2351
subst 2348 2344 112 2350 2352
addS 112 0
law 2354
subst 2343 2345 210 2353 2355
refl 2339
law 2357
subst 2342 2339 210 2356 2358
subst 2338 2339 2322 2340 2359
refl 404
law 2361
subst 2337 210 2322 2360 2362
subst 2250 2323 2261 2336 2363
subst 2250 2261 2262 2321 2364
subst 2259 176 5 2260 2365
subst 2250 135 17 2258 2366
mp 2216 2248 2367
intro 2368
mp 2247 432 2369
intro 2370
gen 2371
mp 179 2243 2372
intro 2373
dne 2374
mp 2219 432 2375
intro 2376
= 112 1
= 112 113
subst 1306 1 0 432 1436
= 1 2344
+ 17 0
add0 17
law 2383
refl 2382
law 2385
subst 2381 2382 17 2384 2386
subst 2379 0 1 2380 2387
subst 2378 25 5 432 2388
mp 37 432 2389
intro 2390
dne 2391
mp 2219 432 2392
intro 2393
mp 175 2377 2394
intro 2395
dne 2396
mp 2219 432 2397
intro 2398
gen 2399
mp 107 432 2400
intro 2401
dne 2402
intro 2403
intro 2404
gen 2405
gen 2406
mp 199 2241 2407
intro 2408
imp 195 89
= 8 159
imp 2411 89
all 2412
imp 2413 89
imp 2410 2414
all 2415
imp 189 2416
all 2417
imp 97 89
= 8 0
imp 2420 89
all 2421
imp 2422 89
imp 2419 2423
all 2424
ind 189
mp 97 432 2206
intro 2427
dne 2428
intro 2429
gen 2430
mp 2425 2426 2431
= 25 210
imp 2433 89
all 2434
imp 2435 89
= 8 271
imp 2437 89
all 2438
imp 2439 89
spec 166 1 432
spec 165 17 2441
= 128 5
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
= 8 127
imp 2448 89
all 2449
imp 2450 89
imp 2447 2451
spec 2452 1 432
= 272 6
imp 2454 89
all 2455
imp 2456 89
imp 2446 2457
spec 166 17 432
spec 2458 1 2459
mp 121 2460 432
subst 813 176 5 2260 2461
mp 2219 432 2462
intro 2463
mp 1841 2453 2464
mp 1311 2442 2465
subst 2440 176 5 2260 2466
mp 2436 432 2467
intro 2468
gen 2469
mp 179 2243 2470
intro 2471
dne 2472
mp 2414 432 2473
intro 2474
= 8 210
imp 2476 89
all 2477
imp 2478 89
spec 97 6 432
subst 2479 0 1 2380 2480
mp 2414 432 2481
intro 2482
mp 175 2475 2483
intro 2484
dne 2485
intro 2486
gen 2487
intro 2488
gen 2489
mp 2418 2432 2490
mp 190 2409 2491
intro 2492
= 176 0
imp 2494 89
= 6 176
imp 2496 89
all 2497
imp 2498 89
imp 2495 2499
imp 181 2500
all 2501
= 0 0
imp 2503 89
= 0 176
imp 2505 89
all 2506
imp 2507 89
imp 2504 2508
ind 181
refl 0
law 2511
mp 2503 432 2512
intro 2513
dne 2514
intro 2515
mp 2509 2510 2516
= 176 176
spec 2497 1 432
refl 176
law 2520
mp 2518 2519 2521
intro 2522
intro 2523
intro 2524
gen 2525
mp 2502 2517 2526
mp 182 2493 2527
intro 2528
nz 1
law 2530
+ 5 176
= 2532 2302
+ 1 6
= 2534 2300
= 6 0
imp 2535 2536
+ 1 159
= 2538 13
= 159 5
imp 2539 2540
all 2541
spec 46 176 432
spec 2542 0 2543
spec 2537 5 2544
+ 17 6
= 2546 1
+ 159 5
= 2548 1
= 1 2382
add0 5
law 2551
refl 2302
law 2553
subst 2550 2302 5 2552 2554
subst 2549 5 2302 2555 432
+ 51 13
= 1 2548
+ 51 17
+ 2559 5
= 2560 1
+ 51 18
= 2562 204
= 25 42
spec 15 5 432
spec 2564 1 2565
refl 2330
law 2567
subst 2563 8 13 2566 2568
+ 2559 1
+ 51 25
= 2570 2571
spec 2332 5 2333
spec 2572 1 2573
subst 2561 2330 2557 2569 2574
= 2548 13
spec 2564 51 2565
+ 17 51
= 1 2578
= 2578 1
s 2382
= 2581 176
refl 2303
law 2583
subst 2582 2302 5 2552 2584
addS 5 0
law 2586
subst 2580 2303 6 2585 2587
refl 2297
law 2589
subst 2579 2297 6 2588 2590
subst 2088 2297 2267 2577 2591
refl 7
law 2593
subst 2576 6 2267 2592 2594
subst 2549 2329 2557 2575 2595
subst 2558 7 2557 2596 2594
+ 5 204
+ 17 2267
= 2599 1
+ 17 204
= 2601 2571
+ 112 8
+ 5 113
= 2603 2604
all 2605
spec 34 5 432
spec 2606 51 2607
spec 2602 1 2608
subst 2600 2330 2557 2569 2609
= 2546 25
refl 2532
law 2612
subst 2611 176 204 2316 2613
subst 2547 2598 2557 2610 2614
subst 2547 2557 7 2597 2615
subst 2547 7 2302 2556 2616
mp 2533 2545 2617
mp 2494 2531 2618
mp 89 432 2619
intro 2620
gen 2621
mp 170 432 2622
intro 2623
dne 2624
intro 2625
gen 2626
mp 173 2529 2627
intro 2628
= 404 159
imp 2630 89
all 2631
imp 2632 89
spec 2631 1 432
+ 210 5
= 2635 176
= 1 135
refl 25
law 2638
subst 2637 25 5 432 2639
subst 1307 5 25 2640 1433
= 2635 1
+ 51 42
s 25
s 135
= 1 2645
= 2645 1
+ 42 51
+ 5 112
+ 2649 51
= 2650 1
+ 1 2559
= 2598 2330
spec 34 1 432
spec 33 51 2654
spec 2653 17 2655
+ 1 2578
+ 5 2339
= 2658 8
= 113 1288
spec 15 17 432
spec 2660 51 2661
refl 2657
law 2663
subst 2659 2578 2559 2662 2664
+ 2649 1
= 2666 2604
spec 23 1 432
spec 22 17 2668
spec 2667 51 2669
subst 2651 2657 2652 2665 2670
subst 2651 2652 2643 2656 2671
s 42
= 1 2650
+ 42 0
s 2675
+ 2649 0
s 2677
= 2678 176
add0 42
law 2680
refl 2676
law 2682
subst 2679 2675 42 2681 2683
addS 42 0
law 2685
subst 2651 2676 2673 2684 2686
refl 2648
law 2688
subst 2674 2648 2673 2687 2689
= 2645 176
spec 2660 1 2661
refl 2644
law 2693
subst 2691 25 42 2692 2694
subst 2647 2673 2648 2690 2695
subst 2647 2648 2643 2672 2696
subst 2646 2644 2643 2697 2694
+ 2322 5
= 2699 1
+ 51 135
= 2701 204
refl 2571
law 2703
subst 2702 25 42 2692 2704
= 2323 2270
spec 2332 17 2333
spec 2706 1 2707
subst 2700 2571 2643 2705 2708
= 2635 13
= 210 1
= 1 2339
= 2339 1
= 2345 176
refl 2581
law 2715
subst 2714 2382 17 2384 2716
addS 17 0
law 2718
subst 2713 2581 159 2717 2719
refl 2578
law 2721
subst 2712 2578 159 2720 2722
subst 2711 2578 2559 2662 2723
refl 160
law 2725
subst 2710 159 2559 2724 2726
subst 2642 2570 2643 2709 2727
subst 2642 2643 2644 2698 2728
subst 2636 25 5 2641 2729
mp 161 2634 2730
intro 2731
mp 2633 432 2732
intro 2733
gen 2734
mp 107 432 2735
intro 2736
dne 2737
intro 2738
gen 2739
gen 2740
mp 167 2629 2741
intro 2742
* 273 112
+ 2744 1
= 2745 146
imp 2746 89
all 2747
imp 2748 89
* 375 127
+ 2750 1
= 2751 2744
imp 2752 89
all 2753
imp 2754 89
* 5 112
* 127 1
+ 2756 2757
+ 2744 2758
= 2759 146
spec 2753 2758 432
* 17 127
+ 2762 64
+ 2750 2763
* 1 112
= 2764 2765
+ 273 5
+ 375 17
= 1 2768
refl 2767
law 2770
subst 2769 2767 127 432 2771
subst 1253 127 2767 2772 1255
* 2768 5
+ 2762 2774
+ 2750 2775
* 2768 1
= 2776 2777
= 1 2271
refl 113
law 2780
subst 2779 113 17 432 2781
subst 2251 17 113 2782 2257
= 2776 1
* 1 273
* 112 273
+ 2756 2786
+ 2785 2787
+ 64 2788
* 2767 113
* 2768 2271
= 1 2791
= 2791 1
+ 5 273
* 2794 1288
+ 17 375
+ 5 127
* 2796 2797
= 2798 1
+ 64 2756
+ 2785 2786
+ 2800 2801
* 5 17
+ 2803 2762
* 5 375
* 127 375
+ 2805 2806
+ 2804 2807
= 2808 1
+ 2756 2801
+ 64 2810
+ 2762 2807
+ 2803 2812
+ 2803 1
= 2813 2814
+ 2805 1
+ 2762 2816
+ 2762 1
+ 2805 2818
= 2817 2819
+ 2786 8
+ 2786 1
+ 5 2822
= 2821 2823
all 2824
spec 34 2756 432
spec 2825 2785 2826
spec 2820 2786 2827
refl 2811
law 2829
subst 2815 2810 2788 2828 2830
+ 2804 1
+ 2803 2818
= 2832 2833
* 17 112
+ 2835 5
+ 2836 1
+ 2835 8
= 2837 2838
all 2839
spec 23 64 432
spec 2840 2756 2841
spec 2834 2801 2842
subst 2809 2811 2789 2831 2843
* 5 1288
* 273 1288
+ 2845 2846
* 17 2797
* 375 2797
+ 2848 2849
= 2850 1
+ 2800 2846
+ 2804 2849
= 2853 2832
= 2849 1
* 273 1
+ 2856 2744
* 375 5
+ 2858 2750
= 2859 1
+ 2785 2744
+ 2805 2750
= 2862 2816
* 375 1
* 1 375
= 2864 2865
spec 66 273 432
spec 2866 112 2867
refl 2861
law 2869
subst 2863 2744 2786 2868 2870
+ 1 2750
= 2859 2872
spec 2866 1 2867
refl 2857
law 2875
subst 2873 2856 2785 2874 2876
subst 2860 2861 2801 2871 2877
* 375 8
+ 2858 2864
= 2879 2880
* 483 8
* 483 5
* 483 1
+ 2883 2884
= 2882 2885
all 2886
spec 74 273 432
spec 2887 1 2888
spec 2881 112 2889
subst 2855 2857 2801 2878 2890
refl 2852
law 2892
subst 2854 2846 2801 2891 2893
+ 1 2849
= 2850 2895
= 2848 1
+ 59 2756
+ 69 2762
+ 1 2762
= 2899 2900
* 1 17
= 70 2902
spec 66 5 432
spec 2903 1 2904
refl 2898
law 2906
subst 2901 59 64 2905 2907
* 112 8
* 112 1
+ 148 2910
= 2909 2911
all 2912
spec 74 5 432
spec 2913 1 2914
spec 72 112 2915
subst 2897 2898 2800 2908 2916
refl 2847
law 2918
subst 2896 2845 2800 2917 2919
subst 2851 2852 2802 2894 2920
* 2796 1
+ 70 2864
= 2922 2923
* 135 1
+ 2910 59
= 2925 2926
all 2927
spec 80 5 432
spec 2928 273 2929
spec 2924 1288 2930
subst 2799 2847 2802 2921 2931
subst 2799 2802 2789 2844 2932
* 2794 113
* 2796 2271
= 2935 2922
refl 2934
law 2937
subst 2936 113 1288 2276 2938
* 1 2271
= 2791 2940
+ 375 1
+ 1 375
= 2942 2943
spec 15 273 432
spec 2944 5 2945
refl 2790
law 2947
subst 2941 2767 2794 2946 2948
subst 2793 2934 2795 2939 2949
subst 2793 2795 2789 2933 2950
subst 2792 2790 2789 2951 2948
+ 2785 2756
+ 64 2953
+ 2786 2954
+ 2805 2762
+ 2803 2956
+ 2806 2957
= 2958 1
+ 2786 2953
+ 64 2960
+ 2806 2956
+ 2803 2962
= 2963 2814
= 2962 1
+ 2786 2756
+ 2785 2966
+ 2806 2762
+ 2805 2968
= 2969 2816
+ 2806 1
+ 1 2806
= 2971 2972
spec 15 2786 432
spec 2973 2756 2974
refl 2967
law 2976
subst 2970 2966 2787 2975 2977
+ 2806 2816
+ 2805 2971
= 2979 2980
* 273 483
+ 2982 8
+ 2982 1
+ 5 2984
= 2983 2985
all 2986
spec 34 2786 432
spec 2987 2785 2988
spec 2981 2756 2989
subst 2965 2967 2788 2978 2990
refl 2961
law 2992
subst 2964 2960 2788 2991 2993
+ 2806 2814
+ 2803 2971
= 2995 2996
spec 2987 64 2988
spec 2997 2953 2998
subst 2959 2961 2789 2994 2999
* 2767 1
+ 2756 3001
+ 2786 3002
+ 2806 2775
= 3004 2971
= 2775 1
+ 64 2785
+ 2756 3007
+ 2803 2805
+ 2762 3009
= 3010 1
+ 2756 2785
+ 64 3012
+ 2762 2805
+ 2803 3014
= 3015 2814
= 2818 2900
spec 15 2756 432
spec 3017 2785 3018
refl 3013
law 3020
subst 3016 3012 2953 3019 3021
+ 2762 2814
= 3023 2833
spec 2825 64 2826
spec 3024 2785 3025
subst 3011 3013 2954 3022 3026
= 2775 2818
= 2774 1
* 2794 1
* 2796 5
= 3031 1
+ 59 2856
+ 69 2858
= 3034 1
+ 64 2856
+ 2803 2858
= 3037 2814
refl 3036
law 3039
subst 3038 2856 2785 2874 3040
+ 1 2858
= 3034 3042
refl 3033
law 3044
subst 3043 59 64 2905 3045
subst 3035 3036 3007 3041 3046
spec 2924 1 2930
subst 3032 3033 3007 3047 3048
= 2774 64
refl 3001
law 3051
subst 3050 2767 2794 2946 3052
subst 3029 3030 3007 3049 3053
refl 3002
law 3055
subst 3028 3001 3007 3054 3056
subst 3006 3008 2954 3027 3057
refl 3003
law 3059
subst 3005 3002 2954 3058 3060
+ 1 2775
= 2776 3062
+ 2744 3002
refl 3064
law 3065
subst 3063 2744 2786 2868 3066
subst 2784 3003 2955 3061 3067
subst 2784 2955 2789 3000 3068
subst 2784 2789 2790 2952 3069
subst 2778 113 17 2783 3070
subst 2766 2767 127 2773 3071
mp 2760 2761 3072
intro 3073
mp 2755 432 3074
intro 3075
gen 3076
mp 116 432 3077
intro 3078
dne 3079
mp 2749 432 3080
intro 3081
gen 3082
mp 131 432 3083
intro 3084
dne 3085
intro 3086
intro 3087
gen 3088
gen 3089
gen 3090
gen 3091
mp 158 2743 3092
intro 3093
+ 273 112
+ 3095 1
= 3096 133
imp 3097 89
all 3098
imp 3099 89
+ 375 127
+ 3101 1
= 3102 3095
imp 3103 89
all 3104
imp 3105 89
+ 3095 8
= 3107 133
spec 3104 8 432
+ 3101 18
= 3110 1288
+ 2768 1
= 3110 3112
= 3110 1
+ 112 273
+ 5 3115
+ 1 3116
+ 2767 113
+ 2768 2271
= 1 3119
= 3119 1
+ 2794 1288
+ 2796 2797
= 3123 1
+ 1 3115
+ 5 3125
spec 2606 1 2607
spec 32 3115 3127
+ 273 1288
+ 5 3129
+ 375 2797
+ 17 3131
= 3132 25
= 3131 1
+ 1 3095
+ 5 3101
= 3136 8
spec 2944 112 2945
refl 3135
law 3139
subst 3137 3095 3115 3138 3140
+ 375 8
+ 5 2942
= 3142 3143
+ 483 8
+ 5 786
= 3145 3146
all 3147
spec 34 273 432
spec 3148 1 3149
spec 3144 112 3150
subst 3134 3135 3125 3141 3151
refl 3130
law 3153
subst 3133 3129 3125 3152 3154
+ 2796 1
+ 17 2942
= 3156 3157
+ 135 1
= 3159 2603
all 3160
spec 23 5 432
spec 3161 273 3162
spec 3158 1288 3163
subst 3124 3130 3126 3155 3164
subst 3124 3126 3117 3128 3165
+ 2794 113
+ 2796 2271
= 3168 3156
refl 3167
law 3170
subst 3169 113 1288 2276 3171
+ 1 2271
= 3119 3173
refl 3118
law 3175
subst 3174 2767 2794 2946 3176
subst 3121 3167 3122 3172 3177
subst 3121 3122 3117 3166 3178
subst 3120 3118 3117 3179 3176
+ 3115 13
+ 127 375
+ 5 17
+ 3182 3183
= 3184 1
+ 1 2794
+ 112 3186
+ 5 2796
+ 127 3188
= 3189 1
+ 112 2794
+ 1 3191
+ 127 2796
+ 5 3193
= 3194 8
+ 127 25
+ 17 128
= 3196 3197
spec 2287 5 2288
spec 3198 273 3199
refl 3192
law 3201
subst 3195 3191 3116 3200 3202
+ 127 8
+ 5 128
= 3204 3205
spec 2287 1 2288
spec 3206 2794 3207
subst 3190 3192 3117 3203 3208
+ 273 13
+ 112 3210
+ 375 3183
+ 127 3212
= 3213 128
= 3212 1
+ 1 2767
+ 5 2768
= 3217 8
refl 3216
law 3219
subst 3218 2767 2794 2946 3220
spec 3144 5 3150
subst 3215 3216 3186 3221 3222
refl 3211
law 3224
subst 3214 3210 3186 3223 3225
+ 3182 1
+ 127 2942
= 3227 3228
+ 2767 1
= 3230 2283
all 3231
spec 23 112 432
spec 3232 273 3233
spec 3229 13 3234
subst 3185 3211 3187 3226 3235
subst 3185 3187 3117 3209 3236
+ 3115 8
+ 3182 18
= 3239 3227
refl 3238
law 3241
subst 3240 8 13 2566 3242
+ 1 18
= 3110 3244
refl 3107
law 3246
subst 3245 3095 3115 3138 3247
subst 3114 3238 3181 3243 3248
subst 3114 3181 3117 3237 3249
subst 3114 3117 3118 3180 3250
subst 3113 113 17 2783 3251
subst 3111 2767 127 2773 3252
mp 3108 3109 3253
intro 3254
mp 3106 432 3255
intro 3256
gen 3257
mp 116 432 3258
intro 3259
dne 3260
mp 3100 432 3261
intro 3262
gen 3263
mp 131 432 3264
intro 3265
dne 3266
intro 3267
intro 3268
gen 3269
gen 3270
gen 3271
gen 3272
mp 145 3094 3273
intro 3274
= 128 17
imp 3276 89
all 3277
imp 3278 89
= 2284 112
imp 3280 89
all 3281
imp 3282 89
= 3204 17
spec 3281 8 432
+ 273 18
= 3286 1
= 3286 13
= 1 127
+ 273 17
= 1 3290
refl 2271
law 3292
subst 3291 2271 112 432 3293
refl 112
law 3295
subst 3289 112 2271 3294 3296
+ 1 2797
+ 2271 1
+ 3290 5
= 1 3300
= 3300 1
+ 2797 1
+ 17 273
+ 3304 5
= 3305 1
+ 5 1287
spec 32 127 3127
+ 17 2767
= 3309 25
= 2284 1292
spec 15 127 432
spec 3311 1 3312
refl 3205
law 3314
subst 3310 128 1287 3313 3315
+ 3304 1
+ 17 2284
= 3317 3318
spec 3161 127 3162
spec 3319 1 3320
subst 3306 3205 3307 3316 3321
subst 3306 3307 3298 3308 3322
= 3300 13
spec 3311 5 3312
refl 3299
law 3326
subst 3324 2271 2797 3325 3327
subst 3302 3303 3298 3323 3328
subst 3301 3299 3298 3329 3327
+ 127 13
+ 273 3183
= 3332 1
+ 5 3290
= 3334 8
refl 3173
law 3336
subst 3335 2271 2797 3325 3337
all 3144
spec 34 127 432
spec 3339 1 3340
spec 2286 5 3341
subst 3333 3173 3298 3338 3342
= 3286 2284
refl 3204
law 3345
subst 3344 8 13 2566 3346
subst 3287 3331 3298 3343 3347
subst 3287 3298 3299 3330 3348
subst 3288 2271 112 3297 3349
subst 3287 113 17 2783 3350
mp 3284 3285 3351
intro 3352
mp 3283 432 3353
intro 3354
gen 3355
mp 116 432 3356
intro 3357
dne 3358
mp 3279 432 3359
intro 3360
gen 3361
mp 116 432 3362
intro 3363
dne 3364
intro 3365
intro 3366
gen 3367
gen 3368
gen 3369
mp 126 3275 3370
intro 3371
= 2302 1
spec 106 0 432
= 2382 1
subst 3375 5 1 432 2552
mp 3373 3374 3376
intro 3377
intro 3378
gen 3379
gen 3380
mp 111 3372 3381
intro 3382
= 2294 176
spec 100 51 432
= 1 6
subst 3386 176 204 2316 2521
subst 2299 204 176 3387 2296
mp 3384 3385 3388
intro 3389
gen 3390
mp 103 3383 3391
intro 3392
spec 95 1 432
spec 3 1 432
mp 3 3394 3395
intro 3396
gen 3397
mp 98 3393 3398
intro 3399
= 2300 1
spec 90 0 432
mp 3401 3402 2306
intro 3403
gen 3404
mp 93 3400 3405
intro 3406
* 69 176
* 5 176
* 17 3409
= 3408 3410
imp 84 3411
all 3412
* 59 0
* 1 0
* 5 3415
= 3414 3416
ind 84
* 69 0
= 3419 1
= 0 1
* 5 0
* 17 0
= 3423 70
= 1 3422
mul0 1
law 3426
refl 3415
law 3428
subst 3425 3415 0 3427 3429
refl 3422
law 3431
subst 3424 0 3415 3430 3432
= 1 3423
mul0 5
law 3435
subst 3434 3422 0 3436 3432
subst 3421 3422 3416 3433 3437
mul0 59
law 3439
subst 3420 0 3416 3438 3440
mp 3417 3418 3441
* 112 17
* 3443 6
= 3444 1
+ 82 69
* 3443 5
+ 3447 3443
= 3448 1
+ 83 69
* 112 69
+ 3451 3443
= 3452 1
+ 59 5
* 17 3454
+ 69 17
* 112 3456
= 3457 2910
* 17 6
= 1 3459
mulS 5 1
law 3461
refl 3409
law 3463
subst 3460 3409 3454 3462 3464
refl 3455
law 3466
subst 3458 3454 3409 3465 3467
= 1 3457
+ 69 1
* 112 3470
+ 3451 2910
= 3471 3472
* 127 8
* 127 5
+ 3475 2757
= 3474 3476
all 3477
spec 74 17 432
spec 3478 59 3479
spec 3473 5 3480
subst 3469 3455 3450 3481 3467
subst 3453 3455 3410 3468 3482
+ 1 3443
= 3448 3484
refl 3446
law 3486
subst 3485 82 83 432 3487
subst 3449 3450 3410 3483 3488
mulS 69 1
law 3490
subst 3445 3446 3410 3489 3491
intro 3492
gen 3493
mp 3413 3442 3494
gen 3495
gen 3496
mp 87 3407 3497
intro 3498
+ 112 17
* 3500 5
= 3501 1
* 1 18
* 5 3500
= 3504 1
+ 2902 64
+ 2756 2803
= 3507 1
+ 70 64
+ 148 2803
+ 148 1
= 3510 3511
spec 66 1 432
spec 65 5 3513
refl 3509
law 3515
subst 3512 64 59 3514 3516
+ 1 2803
= 3507 3518
spec 65 17 3513
refl 3506
law 3521
subst 3519 2902 70 3520 3522
subst 3508 3509 77 3517 3523
* 5 113
+ 2756 59
= 3525 3526
spec 74 1 432
spec 73 17 3528
spec 3527 5 3529
subst 3505 3506 77 3524 3530
* 3500 1
* 1 3500
= 3532 3533
spec 66 18 432
spec 3534 1 3535
subst 3502 3503 77 3531 3536
gen 3537
gen 3538
gen 3539
mp 81 3499 3540
intro 3541
* 17 2532
* 17 176
+ 69 3544
= 3543 3545
imp 72 3546
all 3547
* 5 2300
+ 59 3422
= 3549 3550
ind 72
* 17 2302
= 3553 1
= 69 1
+ 59 0
+ 69 0
= 3557 3470
refl 3556
law 3559
subst 3558 0 3422 3437 3560
= 1 3557
add0 59
law 3563
subst 3562 3556 59 3564 3560
subst 3555 3556 3550 3561 3565
= 3553 70
refl 3549
law 3568
subst 3567 2300 1 2306 3569
subst 3554 59 3550 3566 3570
mp 3551 3552 3571
* 112 2546
= 3573 1
* 17 9
s 18
* 112 3576
= 3577 1
+ 68 17
* 112 18
+ 3580 112
= 3581 1
+ 71 17
+ 3443 148
+ 3584 112
= 3585 1
+ 70 17
+ 69 3587
+ 148 112
+ 3443 3589
+ 3443 1
= 3590 3591
* 112 6
= 1 3593
mulS 17 1
law 3595
refl 3544
law 3597
subst 3594 3544 3587 3596 3598
refl 3588
law 3600
subst 3592 3587 3544 3599 3601
+ 3584 1
+ 3443 3511
= 3603 3604
* 127 112
+ 3606 5
+ 3607 1
+ 3606 8
= 3608 3609
all 3610
spec 23 69 432
spec 3611 70 3612
spec 3605 17 3613
subst 3586 3588 3545 3602 3614
= 3581 1288
refl 3579
law 3617
subst 3616 68 71 432 3618
subst 3582 3583 3545 3615 3619
mulS 17 8
law 3621
subst 3578 3579 3545 3620 3622
= 3573 2910
addS 5 1
law 3625
refl 3543
law 3627
subst 3624 2532 9 3626 3628
subst 3574 3575 3545 3623 3629
intro 3630
gen 3631
mp 3548 3572 3632
gen 3633
gen 3634
mp 75 3542 3635
intro 3636
= 3409 1872
imp 65 3638
all 3639
= 3415 48
ind 65
= 3422 1
* 0 5
= 1 3644
spec 49 1 432
refl 48
law 3647
subst 3645 48 0 3646 3648
subst 3643 0 48 3649 3427
mp 3641 3642 3650
= 3459 1
= 3456 1
+ 64 5
* 6 17
= 1 3655
spec 62 1 432
spec 61 5 3657
refl 1872
law 3659
subst 3656 1872 3654 3658 3660
= 3456 42
refl 3454
law 3663
subst 3662 59 64 432 3664
subst 3653 3654 1872 3661 3665
subst 3652 3454 1872 3666 3462
intro 3667
gen 3668
mp 3640 3651 3669
gen 3670
mp 67 3637 3671
intro 3672
* 6 176
+ 3409 176
= 3674 3675
imp 61 3676
all 3677
+ 3415 0
= 2013 3679
ind 61
= 2017 1
+ 3422 0
= 1 3683
add0 3415
law 3685
refl 3679
law 3687
subst 3684 3679 3415 3686 3688
subst 3421 3415 3679 3689 3430
subst 3682 0 3679 3690 2021
mp 3680 3681 3691
* 159 6
= 3693 1
+ 381 159
= 3695 1
+ 60 6
+ 69 5
+ 3698 159
= 3699 1
+ 60 5
s 3701
+ 3698 17
s 3703
= 3704 1
+ 3454 1
s 3706
+ 3456 5
s 3708
= 3709 1
+ 3454 176
+ 3456 6
= 3712 2534
refl 3711
law 3714
subst 3713 3454 3409 3465 3715
= 1 3712
addS 3454 1
law 3718
subst 3717 3711 3707 3719 3715
subst 3710 3711 3675 3716 3720
= 3704 176
+ 3698 1
+ 3470 5
= 3723 3724
+ 3443 5
+ 3726 1
+ 3591 5
= 3727 3728
all 3729
spec 29 59 432
spec 3730 1 3731
spec 3725 5 3732
refl 3702
law 3734
subst 3722 3701 3706 3733 3735
subst 3705 3707 3675 3721 3736
addS 60 5
law 3738
subst 3700 3702 3675 3737 3739
= 3695 2538
subst 3741 58 60 432 2160
subst 3696 3697 3675 3740 3742
mulS 6 1
law 3744
subst 3694 2158 3675 3743 3745
intro 3746
gen 3747
mp 3678 3692 3748
gen 3749
mp 63 3673 3750
intro 3751
* 51 176
= 3753 176
imp 56 3754
all 3755
* 51 0
= 3757 0
ind 56
mul0 51
law 3760
mp 3758 3759 3761
* 51 6
= 3763 1
+ 55 51
+ 360 51
= 3766 1
+ 55 0
s 3768
+ 360 0
s 3770
= 3771 1
s 55
= 361 176
refl 3773
law 3775
subst 3774 55 1 432 3776
= 3771 176
add0 55
law 3779
refl 3769
law 3781
subst 3778 3768 55 3780 3782
subst 3772 3773 176 3777 3783
addS 55 0
law 3785
subst 3767 3769 176 3784 3786
mulS 51 1
law 3788
subst 3764 3765 176 3787 3789
intro 3790
gen 3791
mp 3756 3762 3792
mp 57 3752 3793
intro 3794
* 5 51
= 3796 1
+ 3415 1
+ 3422 5
= 3799 1
= 3799 13
refl 3798
law 3802
subst 3801 3415 0 3427 3803
subst 3800 2 1 3395 3804
mulS 1 0
law 3806
subst 3797 3798 1 3805 3807
gen 3808
mp 54 3795 3809
intro 3810
* 0 176
= 3812 0
imp 49 3813
all 3814
* 0 0
= 3816 0
ind 49
mul0 0
law 3819
mp 3817 3818 3820
* 0 6
= 3822 1
+ 48 0
+ 3644 0
= 3825 1
add0 48
law 3827
subst 3826 48 0 432 3828
mulS 0 1
law 3830
subst 3823 3824 0 3829 3831
intro 3832
gen 3833
mp 3815 3821 3834
mp 50 3811 3835
intro 3836
= 113 25
imp 3838 1284
= 128 8
= 127 5
imp 3840 3841
all 3842
spec 40 17 432
spec 3843 5 3844
spec 3839 1 3845
= 135 1
= 2649 1
spec 14 5 2295
subst 3848 13 8 3849 432
subst 3847 42 8 3850 2692
mp 36 3846 3851
intro 3852
gen 3853
gen 3854
gen 3855
mp 47 3837 3856
intro 3857
+ 17 176
= 3859 2532
imp 3860 37
imp 38 3861
all 3862
= 2302 2300
imp 3864 104
ind 38
subst 3375 2300 1 2306 432
subst 1125 2302 1 3867 2555
intro 3868
mp 3865 3866 3869
= 2644 9
inj 25 8
law 3872
+ 112 6
= 3874 1
subst 3875 2532 9 3626 432
= 1 3874
addS 17 1
law 3878
refl 3859
law 3880
subst 3877 3859 2644 3879 3881
subst 2647 3859 9 3876 3882
mp 3871 3873 3883
mp 36 432 3884
intro 3885
intro 3886
gen 3887
mp 3863 3870 3888
gen 3889
gen 3890
mp 41 3858 3891
intro 3892
+ 112 18
= 3894 1
+ 3500 5
= 3896 1
+ 3183 1
+ 17 112
+ 3899 1
+ 17 113
= 3900 3901
spec 3161 17 3162
spec 3902 1 3903
= 3896 13
spec 2660 5 2661
refl 19
law 3907
subst 3905 18 3183 3906 3908
subst 3897 3898 31 3904 3909
= 1 3896
+ 3500 1
+ 112 25
= 3912 3913
= 3299 3204
all 3915
spec 23 17 432
spec 3916 5 3917
spec 3914 1 3918
subst 3911 19 20 3919 3908
subst 3895 19 31 3910 3920
gen 3921
gen 3922
gen 3923
mp 35 3893 3924
intro 3925
+ 17 13
+ 135 17
= 1 3928
spec 3916 1 3917
spec 3160 5 3930
refl 26
law 3932
subst 3929 26 3927 3931 3933
= 3894 113
refl 20
law 3936
subst 3935 8 13 2566 3937
subst 3895 3927 26 3934 3938
subst 3897 20 26 3939 3919
gen 3940
gen 3941
gen 3942
mp 30 3926 3943
intro 3944
+ 18 176
+ 17 2532
= 3946 3947
imp 21 3948
all 3949
+ 8 0
+ 5 2300
= 3951 3952
ind 21
+ 18 0
= 3955 1
= 18 25
= 1 2302
refl 2300
law 3959
subst 3958 2300 1 2306 3960
refl 8
law 3962
subst 3957 1 2300 3961 3963
add0 8
law 3965
subst 3956 8 3952 3964 3966
mp 3953 3954 3967
+ 3500 6
= 3969 1
s 19
s 3896
= 3972 1
s 20
s 3894
= 3975 1
+ 17 9
+ 112 3576
= 3978 113
= 1 2546
subst 3980 2532 9 3626 2613
refl 3977
law 3982
subst 3979 9 2532 3981 3983
= 1 3978
addS 17 8
law 3986
subst 3985 3977 3974 3987 3983
subst 3976 3977 3947 3984 3988
= 3972 176
refl 3971
law 3991
subst 3990 19 20 432 3992
subst 3973 3974 3947 3989 3993
addS 18 1
law 3995
subst 3970 3971 3947 3994 3996
intro 3997
gen 3998
mp 3950 3968 3999
gen 4000
gen 4001
mp 24 3945 4002
intro 4003
+ 176 5
= 2532 4005
imp 14 4006
all 4007
= 2300 2
ind 14
+ 0 5
= 1 4011
refl 2
law 4013
subst 4012 2 1 3395 4014
subst 3373 1 2 4015 2306
mp 4009 4010 4016
= 3576 1
s 13
+ 6 17
= 1 4020
spec 11 1 432
spec 10 5 4022
refl 4005
law 4024
subst 4021 4005 4019 4023 4025
= 3576 176
refl 9
law 4028
subst 4027 8 13 432 4029
subst 4018 4019 4005 4026 4030
subst 2547 9 4005 4031 3626
intro 4032
gen 4033
mp 4008 4017 4034
gen 4035
mp 16 4004 4036
intro 4037
+ 6 176
s 2532
= 4039 4040
imp 10 4041
all 4042
+ 176 0
= 4044 2301
ind 10
+ 6 0
= 4047 1
subst 2496 1 2300 3961 2521
add0 176
law 4050
subst 4048 176 2301 4049 4051
mp 4045 4046 4052
+ 159 6
= 4054 1
s 7
s 2548
= 4057 1
s 9
s 3576
= 4060 176
refl 4059
law 4062
subst 4061 9 2532 3981 4063
= 4057 176
refl 4056
law 4066
subst 4065 7 9 432 4067
subst 4058 4059 4040 4064 4068
addS 6 1
law 4070
subst 4055 4056 4040 4069 4071
intro 4072
gen 4073
mp 4043 4053 4074
gen 4075
mp 12 4038 4076
intro 4077
+ 0 176
= 4079 176
imp 3 4080
all 4081
+ 0 0
= 4083 0
ind 3
add0 0
law 4086
mp 4084 4085 4087
+ 0 6
= 4089 1
s 2
s 4011
= 4092 176
refl 4091
law 4094
subst 4093 2 1 432 4095
addS 0 1
law 4097
subst 4090 4091 176 4096 4098
intro 4099
gen 4100
mp 4082 4088 4101
mp 4 4078 4102"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ n0)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n1 = ((Nat.succ n0) * n2)) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ n0))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)))))))) → (∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) ∧ (n1 = ((Nat.succ n0) * n2))))))) :=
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
