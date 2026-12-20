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
s 32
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
+ 82 32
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
v n9
* 5 103
s 104
+ 105 3
= 106 54
imp 107 9
all 108
imp 109 9
+ 59 104
= 39 111
imp 112 9
all 113
imp 114 9
imp 115 9
imp 110 116
imp 117 9
imp 48 118
imp 29 119
all 120
all 121
s 39
+ 123 3
= 124 77
imp 125 9
all 126
imp 127 9
+ 82 39
= 13 129
imp 130 9
all 131
imp 132 9
imp 133 9
imp 128 134
imp 135 9
imp 136 9
imp 122 137
imp 138 9
imp 139 9
imp 22 140
imp 141 9
imp 142 9
all 143
imp 144 9
imp 145 9
all 146
imp 147 9
v n10
+ 149 25
= 24 150
imp 151 9
all 152
imp 153 9
imp 154 68
all 155
all 156
v n8
+ 158 74
s 159
* 160 5
s 161
= 73 162
imp 163 9
all 164
imp 165 9
* 3 162
+ 167 32
= 13 168
imp 169 9
all 170
imp 171 9
imp 172 9
imp 166 173
imp 174 9
imp 175 9
imp 157 176
imp 177 9
imp 178 9
imp 22 179
imp 180 9
imp 181 9
all 182
imp 183 9
imp 184 9
all 185
imp 186 9
+ 74 3
v n6
s 189
= 188 190
imp 191 9
all 192
imp 193 9
* 39 13
+ 195 3
= 196 5
imp 197 9
all 198
imp 199 9
imp 194 200
imp 187 201
imp 148 202
all 203
all 204
all 205
imp 102 206
all 207
all 208
all 209"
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
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
s 51
+ 329 1
* 51 5
s 331
= 330 332
imp 333 89
all 334
imp 335 89
* 1 332
+ 337 51
= 17 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 336 343
imp 344 89
= 160 0
imp 346 89
all 347
imp 348 89
v n6
* 5 350
s 351
+ 352 1
s 159
* 354 112
s 355
= 353 356
imp 357 89
all 358
imp 359 89
* 1 356
+ 361 351
= 127 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 280 369
imp 349 370
all 371
all 372
+ 234 1
= 374 332
imp 375 89
all 376
imp 377 89
+ 337 112
= 17 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 378 384
imp 385 89
imp 386 89
imp 373 387
imp 388 89
imp 389 89
imp 345 390
imp 391 89
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
= 1 51
imp 398 399
all 400
all 401
* 159 5
s 403
+ 404 1
= 405 356
imp 406 89
all 407
imp 408 89
+ 361 403
= 127 410
imp 411 89
all 412
imp 413 89
imp 414 89
imp 409 415
imp 416 89
imp 280 417
imp 349 418
all 419
all 420
imp 421 387
imp 422 89
imp 423 89
imp 345 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 429 89
all 430
imp 431 89
imp 432 399
all 433
+ 51 1
= 435 6
imp 436 89
all 437
imp 438 89
all 439
= 252 17
imp 441 89
all 442
imp 443 89
imp 444 89
imp 251 445
imp 446 89
imp 447 89
all 448
imp 449 89
all 450
all 451
imp 289 280
all 453
all 454
all 455
all 456
imp 280 89
all 458
imp 459 89
all 460
all 461
all 462
s 350
= 160 464
imp 465 89
all 466
imp 467 89
imp 468 418
all 469
all 470
s 211
* 472 5
s 473
= 374 474
imp 475 89
all 476
imp 477 89
* 1 474
+ 479 112
= 17 480
imp 481 89
all 482
imp 483 89
imp 484 89
imp 478 485
imp 486 89
imp 487 89
imp 471 488
imp 489 89
imp 490 89
imp 345 491
imp 492 89
imp 493 89
all 494
imp 495 89
imp 496 89
all 497
imp 498 89
v n7
= 160 500
imp 501 89
all 502
imp 503 89
imp 504 418
all 505
all 506
* 214 5
s 508
= 374 509
imp 510 89
all 511
imp 512 89
* 1 509
+ 514 112
= 17 515
imp 516 89
all 517
imp 518 89
imp 519 89
imp 513 520
imp 521 89
imp 522 89
imp 507 523
imp 524 89
imp 525 89
imp 345 526
imp 527 89
imp 528 89
all 529
imp 530 89
imp 531 89
all 532
imp 533 89
* 159 1
= 5 535
imp 536 89
imp 534 537
imp 538 89
imp 539 89
all 540
imp 541 89
imp 499 542
all 543
all 544
= 212 509
imp 546 89
all 547
imp 548 89
+ 514 127
= 17 550
imp 551 89
all 552
imp 553 89
imp 554 89
imp 549 555
imp 556 89
imp 557 89
imp 507 558
imp 559 89
imp 560 89
imp 345 561
imp 562 89
imp 563 89
all 564
imp 565 89
imp 566 89
all 567
imp 568 89
imp 534 104
imp 569 570
all 571
all 572
all 573
* 5 500
s 575
+ 576 1
= 577 356
imp 578 89
all 579
imp 580 89
+ 361 575
= 127 582
imp 583 89
all 584
imp 585 89
imp 586 89
imp 581 587
imp 588 89
imp 280 589
imp 468 590
all 591
all 592
imp 593 488
imp 594 89
imp 595 89
imp 345 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 601 89
all 602
imp 603 89
v n8
* 5 605
s 606
+ 607 1
= 608 356
imp 609 89
all 610
imp 611 89
+ 361 606
= 127 613
imp 614 89
all 615
imp 616 89
imp 617 89
imp 612 618
imp 619 89
imp 280 620
imp 504 621
all 622
all 623
imp 624 523
imp 625 89
imp 626 89
imp 345 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 632 89
all 633
imp 634 89
* 1 112
= 5 636
imp 637 89
imp 635 638
imp 639 89
imp 640 89
all 641
imp 642 89
imp 604 643
all 644
all 645
all 646
v n9
* 5 648
s 649
+ 650 1
= 651 356
imp 652 89
all 653
imp 654 89
+ 361 649
= 127 656
imp 657 89
all 658
imp 659 89
imp 660 89
imp 655 661
imp 662 89
imp 280 663
imp 504 664
all 665
all 666
imp 667 558
imp 668 89
imp 669 89
imp 345 670
imp 671 89
imp 672 89
all 673
imp 674 89
imp 675 89
all 676
imp 677 89
v n10
+ 679 500
= 160 680
imp 681 89
all 682
imp 683 89
imp 684 418
all 685
all 686
+ 605 213
s 688
* 689 5
s 690
= 374 691
imp 692 89
all 693
imp 694 89
* 1 691
+ 696 112
= 17 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 695 702
imp 703 89
imp 704 89
imp 687 705
imp 706 89
imp 707 89
imp 345 708
imp 709 89
imp 710 89
all 711
imp 712 89
imp 713 89
all 714
imp 715 89
+ 213 1
= 717 464
imp 718 89
all 719
imp 720 89
= 147 5
imp 722 89
all 723
imp 724 89
imp 721 725
imp 716 726
imp 678 727
all 728
all 729
s 500
= 160 731
imp 732 89
all 733
imp 734 89
imp 735 664
all 736
all 737
s 214
* 739 5
s 740
= 212 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 127
= 17 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
imp 754 89
imp 738 755
imp 756 89
imp 757 89
imp 345 758
imp 759 89
imp 760 89
all 761
imp 762 89
imp 763 89
all 764
imp 765 89
+ 679 731
= 160 767
imp 768 89
all 769
imp 770 89
imp 771 418
all 772
all 773
+ 605 214
s 775
* 776 5
s 777
= 374 778
imp 779 89
all 780
imp 781 89
* 1 778
+ 783 112
= 17 784
imp 785 89
all 786
imp 787 89
imp 788 89
imp 782 789
imp 790 89
imp 791 89
imp 774 792
imp 793 89
imp 794 89
imp 345 795
imp 796 89
imp 797 89
all 798
imp 799 89
imp 800 89
all 801
imp 802 89
imp 803 726
imp 766 804
all 805
all 806
imp 730 807
all 808
imp 349 621
all 810
all 811
= 212 332
imp 813 89
all 814
imp 815 89
+ 337 127
= 17 817
imp 818 89
all 819
imp 820 89
imp 821 89
imp 816 822
imp 823 89
imp 824 89
imp 812 825
imp 826 89
imp 827 89
imp 345 828
imp 829 89
imp 830 89
all 831
imp 832 89
imp 833 89
all 834
imp 835 89
+ 648 0
= 160 837
imp 838 89
all 839
imp 840 89
imp 841 418
all 842
all 843
+ 500 0
s 845
* 846 5
s 847
= 374 848
imp 849 89
all 850
imp 851 89
* 1 848
+ 853 112
= 17 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
imp 861 89
imp 844 862
imp 863 89
imp 864 89
imp 345 865
imp 866 89
imp 867 89
all 868
imp 869 89
imp 870 89
all 871
imp 872 89
= 128 214
imp 874 89
all 875
imp 876 89
* 112 17
+ 878 1
= 879 5
imp 880 89
all 881
imp 882 89
imp 877 883
imp 873 884
imp 836 885
all 886
all 887
ind 730
= 69 1
= 878 1
* 127 112
+ 892 1
= 893 5
imp 894 89
all 895
imp 896 89
imp 891 897
hyp
spec 110 69 899
spec 898 1 900
* 17 51
* 112 51
= 903 1
= 160 648
imp 905 89
all 906
imp 907 89
imp 908 418
all 909
all 910
* 731 5
s 912
= 374 913
imp 914 89
all 915
imp 916 89
* 1 913
+ 918 112
= 17 919
imp 920 89
all 921
imp 922 89
imp 923 89
imp 917 924
imp 925 89
imp 926 89
imp 911 927
imp 928 89
imp 929 89
imp 345 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
+ 214 1
= 939 913
imp 940 89
all 941
imp 942 89
+ 918 213
= 17 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 943 949
imp 950 89
imp 951 89
imp 911 952
imp 953 89
imp 954 89
imp 345 955
imp 956 89
imp 957 89
all 958
imp 959 89
imp 960 89
all 961
imp 962 89
= 160 679
imp 964 89
all 965
imp 966 89
imp 967 418
all 968
all 969
+ 464 1
s 605
* 972 5
s 973
= 971 974
imp 975 89
all 976
imp 977 89
* 1 974
+ 979 350
= 17 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 978 985
imp 986 89
imp 987 89
imp 970 988
imp 989 89
imp 990 89
imp 345 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
= 374 974
imp 1000 89
all 1001
imp 1002 89
+ 979 112
= 17 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1003 1009
imp 1010 89
imp 1011 89
imp 970 1012
imp 1013 89
imp 1014 89
imp 345 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
= 112 1
imp 1023 1024
imp 999 1025
v n11
= 160 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 418
all 1032
all 1033
s 648
* 1035 5
s 1036
= 212 1037
imp 1038 89
all 1039
imp 1040 89
* 1 1037
+ 1042 127
= 17 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1041 1048
imp 1049 89
imp 1050 89
imp 1034 1051
imp 1052 89
imp 1053 89
imp 345 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
= 374 1037
imp 1063 89
all 1064
imp 1065 89
+ 1042 112
= 17 1067
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 1066 1072
imp 1073 89
imp 1074 89
imp 1034 1075
imp 1076 89
imp 1077 89
imp 345 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 104
imp 1062 1087
all 1088
spec 573 127 899
spec 1089 17 1090
spec 1026 1 1091
mp 963 1092 899
= 160 213
imp 1094 89
all 1095
imp 1096 89
imp 1097 418
all 1098
all 1099
* 234 5
s 1101
= 212 1102
imp 1103 89
all 1104
imp 1105 89
* 1 1102
+ 1107 127
= 17 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
imp 1106 1113
imp 1114 89
imp 1115 89
imp 1100 1116
imp 1117 89
imp 1118 89
imp 345 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
+ 127 0
add0 127
law 1129
subst 1127 1128 127 1130 899
mp 938 1093 1131
spec 53 17 899
subst 904 17 1 1132 1133
* 112 1
= 878 1135
imp 349 664
all 1137
all 1138
imp 1139 387
imp 1140 89
imp 1141 89
imp 345 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 1150 399
spec 401 112 899
spec 1151 5 1152
mp 836 1153 899
refl 69
law 1155
subst 1136 5 51 1154 1156
subst 891 902 1 1134 1157
mp 890 901 1158
intro 1159
intro 1160
intro 1161
gen 1162
gen 1163
mp 888 889 1164
= 160 605
imp 1166 89
all 1167
imp 1168 89
* 5 679
s 1170
+ 1171 1
= 1172 356
imp 1173 89
all 1174
imp 1175 89
+ 361 1170
= 127 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1176 1182
imp 1183 89
imp 280 1184
imp 1169 1185
all 1186
all 1187
* 464 5
s 1189
= 374 1190
imp 1191 89
all 1192
imp 1193 89
* 1 1190
+ 1195 112
= 17 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1194 1201
imp 1202 89
imp 1203 89
imp 1188 1204
imp 1205 89
imp 1206 89
imp 345 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
* 1 213
= 17 1216
imp 1217 89
imp 1215 1218
imp 1219 89
imp 1220 89
all 1221
= 160 972
imp 1223 89
all 1224
imp 1225 89
imp 1226 1185
all 1227
all 1228
s 464
* 1230 5
s 1231
= 374 1232
imp 1233 89
all 1234
imp 1235 89
* 1 1232
+ 1237 112
= 17 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1236 1243
imp 1244 89
imp 1245 89
imp 1229 1246
imp 1247 89
imp 1248 89
imp 345 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
* 5 1027
s 1258
+ 1259 1
= 1260 356
imp 1261 89
all 1262
imp 1263 89
+ 361 1258
= 127 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1264 1270
imp 1271 89
imp 280 1272
imp 908 1273
all 1274
all 1275
imp 1276 927
imp 1277 89
imp 1278 89
imp 345 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
* 1 350
= 5 1288
imp 1289 89
imp 1287 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1257 1295
imp 468 1273
all 1297
all 1298
imp 1299 488
imp 1300 89
imp 1301 89
imp 345 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
v n12
* 5 1311
s 1312
+ 1313 1
= 1314 356
imp 1315 89
all 1316
imp 1317 89
+ 361 1312
= 127 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 1318 1324
imp 1325 89
imp 280 1326
imp 504 1327
all 1328
all 1329
imp 1330 523
imp 1331 89
imp 1332 89
imp 345 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
* 1 500
= 5 1342
imp 1343 89
imp 1341 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1310 1349
all 1350
spec 646 127 899
spec 1351 17 1352
spec 1296 5 1353
mp 766 1354 899
* 213 112
+ 1356 1
= 1357 17
imp 1358 89
all 1359
imp 1360 89
+ 1311 648
= 160 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 418
all 1367
all 1368
s 680
* 1370 5
s 1371
= 374 1372
imp 1373 89
all 1374
imp 1375 89
* 1 1372
+ 1377 112
= 17 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
imp 1376 1383
imp 1384 89
imp 1385 89
imp 1369 1386
imp 1387 89
imp 1388 89
imp 345 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
+ 500 127
s 1398
* 1399 1
= 17 1400
imp 1401 89
imp 1397 1402
imp 1403 89
imp 1404 89
all 1405
+ 1027 605
s 1407
= 160 1408
imp 1409 89
all 1410
imp 1411 89
imp 1412 418
all 1413
all 1414
+ 648 350
s 1416
s 1417
* 1418 5
s 1419
= 212 1420
imp 1421 89
all 1422
imp 1423 89
* 1 1420
+ 1425 127
= 17 1426
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
imp 1424 1431
imp 1432 89
imp 1433 89
imp 1415 1434
imp 1435 89
imp 1436 89
imp 345 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
s 1362
= 160 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 418
all 1451
all 1452
s 1370
* 1454 5
s 1455
= 374 1456
imp 1457 89
all 1458
imp 1459 89
* 1 1456
+ 1461 112
= 17 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 1460 1467
imp 1468 89
imp 1469 89
imp 1453 1470
imp 1471 89
imp 1472 89
imp 345 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
v n13
+ 1482 679
= 160 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 418
all 1488
all 1489
* 1408 5
s 1491
= 374 1492
imp 1493 89
all 1494
imp 1495 89
* 1 1492
+ 1497 112
= 17 1498
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
imp 1496 1503
imp 1504 89
imp 1505 89
imp 1490 1506
imp 1507 89
imp 1508 89
imp 345 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
* 689 1
= 5 1518
imp 1519 89
imp 1517 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1481 1525
+ 350 112
spec 544 1527 899
spec 1526 5 1528
= 939 1102
imp 1530 89
all 1531
imp 1532 89
+ 1107 213
= 17 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1533 1539
imp 1540 89
imp 1541 89
imp 1100 1542
imp 1543 89
imp 1544 89
imp 345 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
+ 350 234
s 1527
+ 500 211
= 1556 1
+ 112 350
+ 51 1558
= 1 1399
= 1399 1
+ 1558 51
+ 127 500
+ 1563 51
= 1564 1
+ 51 350
+ 112 1566
+ 127 435
+ 51 128
= 1568 1569
+ 213 8
+ 5 717
= 1571 1572
all 1573
spec 34 112 899
spec 1574 51 1575
spec 1570 350 1576
+ 350 51
+ 112 1578
+ 500 51
+ 127 1580
= 1581 128
+ 500 1
+ 1 500
= 1583 1584
spec 15 350 899
spec 1585 51 1586
refl 1579
law 1588
subst 1582 1578 1566 1587 1589
+ 1563 1
+ 127 1583
= 1591 1592
+ 213 5
+ 1594 1
= 1595 1571
all 1596
spec 23 112 899
spec 1597 350 1598
spec 1593 51 1599
subst 1565 1579 1567 1590 1600
subst 1565 1567 1559 1577 1601
s 1558
= 1 1564
+ 1558 0
s 1605
+ 1563 0
s 1607
= 1608 176
add0 1558
law 1610
refl 1606
law 1612
subst 1609 1605 1558 1611 1613
addS 1558 0
law 1615
subst 1565 1606 1603 1614 1616
refl 1562
law 1618
subst 1604 1562 1603 1617 1619
= 1399 176
spec 1585 112 1586
refl 1555
law 1623
subst 1621 1527 1558 1622 1624
subst 1561 1603 1562 1620 1625
subst 1561 1562 1559 1602 1626
subst 1560 1555 1559 1627 1624
+ 51 112
+ 350 1629
+ 51 127
+ 500 1631
= 1632 1
+ 51 1527
+ 51 1398
= 1635 435
refl 1634
law 1637
subst 1636 1527 1558 1622 1638
+ 500 435
+ 51 1583
= 1640 1641
+ 605 8
+ 605 1
+ 5 1644
= 1643 1645
all 1646
spec 34 350 899
spec 1647 51 1648
spec 1642 112 1649
subst 1633 1634 1559 1639 1650
= 1556 1583
= 211 1
+ 112 51
+ 1 127
= 128 1655
spec 15 112 899
spec 1656 51 1657
+ 127 51
= 1 1659
= 1659 1
+ 112 0
s 1662
s 1128
= 1664 176
add0 112
law 1666
refl 1663
law 1668
subst 1665 1662 112 1667 1669
addS 112 0
law 1671
subst 1661 1663 234 1670 1672
refl 1654
law 1674
subst 1660 1654 234 1673 1675
subst 1653 1654 1629 1658 1676
refl 1554
law 1678
subst 1652 234 1629 1677 1679
subst 1557 1630 1559 1651 1680
subst 1557 1559 1555 1628 1681
subst 1553 1554 1555 1682 899
mp 1445 1529 1683
* 350 127
+ 1685 1
= 1686 112
imp 1687 89
all 1688
imp 1689 89
* 350 17
* 1691 500
+ 1692 1
= 1693 112
imp 1694 89
all 1695
imp 1696 89
= 1686 1692
imp 1698 89
all 1699
imp 1700 89
* 500 213
+ 1702 1
* 500 112
* 1704 605
= 1703 1705
imp 1706 89
all 1707
imp 1708 89
+ 1705 1
= 1710 5
imp 1711 89
all 1712
imp 1713 89
= 1703 5
imp 1715 89
all 1716
imp 1717 89
imp 1714 1718
imp 1709 1719
* 605 350
+ 1721 1
= 1722 17
imp 1723 89
all 1724
imp 1725 89
= 1722 5
imp 1727 89
all 1728
imp 1729 89
imp 108 1730
imp 1726 1731
all 1732
* 213 5
* 1734 350
spec 125 1356 899
spec 1733 1735 1736
spec 1720 17 1737
= 1356 1735
= 1685 1
imp 1740 1718
spec 110 1356 899
spec 1741 1735 1742
* 213 351
* 17 500
* 350 1745
= 1746 1
* 213 350
* 5 1748
= 1 1692
= 1692 1
* 5 213
* 1752 350
* 17 350
* 1754 1
* 350 1
* 17 1756
= 1755 1757
* 148 1
* 112 59
= 1759 1760
all 1761
spec 86 5 899
spec 1762 213 1763
spec 1758 350 1764
= 1692 1342
= 1756 1288
spec 66 213 899
spec 1767 5 1768
refl 1735
law 1770
subst 1766 1734 1752 1769 1771
subst 1751 1753 1749 1765 1772
subst 1750 1735 1749 1773 1771
* 1691 1
* 350 70
= 1775 1776
* 500 5
* 1778 1
* 500 59
= 1779 1780
all 1781
spec 86 213 899
spec 1782 5 1783
spec 1777 350 1784
subst 1750 1735 1744 1785 1771
subst 1747 1735 1753 1772 1786
subst 1747 1753 1749 1765 1787
subst 1747 1749 1735 1774 1788
= 1685 1756
refl 1356
law 1791
subst 1790 112 351 899 1792
subst 1740 1744 1735 1789 1793
mp 1739 1743 1794
mp 1701 1738 1795
* 5 689
+ 1797 1
= 1798 112
imp 1799 89
all 1800
imp 1801 89
= 1693 1797
imp 1803 89
all 1804
imp 1805 89
* 17 1417
= 1710 1807
imp 1808 89
all 1809
imp 1810 89
+ 1807 1
= 1812 5
imp 1813 89
all 1814
imp 1815 89
imp 1816 1714
imp 1811 1817
* 605 127
* 1819 648
+ 1820 1
= 1821 17
imp 1822 89
all 1823
imp 1824 89
= 1821 5
imp 1826 89
all 1827
imp 1828 89
imp 108 1829
imp 1825 1830
all 1831
* 1 1399
spec 125 1735 899
spec 1832 1833 1834
spec 1818 17 1835
= 1583 689
imp 1837 89
all 1838
imp 1839 89
+ 1691 1
= 1841 5
imp 1842 89
all 1843
imp 1844 89
+ 1704 1
= 1846 17
imp 1847 89
all 1848
imp 1849 89
= 1644 5
imp 1851 89
all 1852
imp 1853 89
= 1710 69
imp 1855 89
all 1856
imp 1857 89
imp 1854 1858
imp 1850 1859
+ 1819 1
= 1861 112
imp 1862 89
all 1863
imp 1864 89
* 1819 17
+ 1866 1
= 1867 148
imp 1868 89
all 1869
imp 1870 89
imp 108 1871
imp 1865 1872
all 1873
* 648 213
+ 1875 1
= 1876 112
imp 1877 89
all 1878
imp 1879 89
* 1875 17
+ 1881 1
= 1882 148
imp 1883 89
all 1884
imp 1885 89
imp 108 1886
imp 1880 1887
all 1888
all 1889
spec 157 1734 899
spec 1890 1 1891
spec 1874 350 1892
spec 1860 1399 1893
= 1583 972
imp 1895 89
all 1896
imp 1897 89
= 212 913
imp 1899 89
all 1900
imp 1901 89
+ 918 127
= 17 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1902 1908
imp 1909 89
imp 1910 89
imp 1276 1911
imp 1912 89
imp 1913 89
imp 345 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 967 1327
all 1923
all 1924
= 939 974
imp 1926 89
all 1927
imp 1928 89
+ 979 213
= 17 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 1929 1935
imp 1936 89
imp 1937 89
imp 1925 1938
imp 1939 89
imp 1940 89
imp 345 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
= 1644 1035
imp 1950 89
all 1951
imp 1952 89
= 1846 5
imp 1954 89
all 1955
imp 1956 89
imp 1953 1957
imp 1517 1958
imp 1949 1959
* 5 1482
s 1961
+ 1962 1
= 1963 356
imp 1964 89
all 1965
imp 1966 89
+ 361 1961
= 127 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1967 1973
imp 1974 89
imp 280 1975
imp 1031 1976
all 1977
all 1978
imp 1979 1051
imp 1980 89
imp 1981 89
imp 345 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
v n14
+ 1991 1027
= 160 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 418
all 1997
all 1998
* 1446 5
s 2000
= 374 2001
imp 2002 89
all 2003
imp 2004 89
* 1 2001
+ 2006 112
= 17 2007
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
imp 2005 2012
imp 2013 89
imp 2014 89
imp 1999 2015
imp 2016 89
imp 2017 89
imp 345 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
+ 648 1
s 679
= 2027 2028
imp 2029 89
all 2030
imp 2031 89
* 605 17
+ 2033 1
= 2034 5
imp 2035 89
all 2036
imp 2037 89
imp 2032 2038
imp 2026 2039
imp 1990 2040
all 2041
spec 2042 5 899
spec 1960 1 2043
mp 1922 2044 899
mp 1397 2045 899
mp 1898 2046 899
mp 1845 1894 2047
+ 972 1
= 2049 689
imp 2050 89
all 2051
imp 2052 89
+ 1035 1
= 2054 5
imp 2055 89
all 2056
imp 2057 89
imp 2058 1854
imp 1953 2059
= 2027 17
imp 2061 89
all 2062
imp 2063 89
= 2027 5
imp 2065 89
all 2066
imp 2067 89
imp 108 2068
imp 2064 2069
all 2070
spec 125 350 899
spec 2071 731 2072
spec 2060 1399 2073
mp 1898 2074 899
= 1644 688
imp 2076 89
all 2077
imp 2078 89
= 2054 6
imp 2080 89
all 2081
imp 2082 89
imp 2068 2083
spec 166 500 899
spec 2084 1398 2085
= 1398 1398
spec 2077 127 899
refl 1398
law 2089
mp 2087 2088 2090
intro 2091
mp 2079 2086 2092
mp 2053 2075 2093
mp 1840 2048 2094
mp 1806 1836 2095
= 1833 17
= 1797 1
imp 2098 1816
spec 110 1833 899
spec 2099 17 2100
= 1 112
= 690 1
* 1 127
+ 2104 1342
+ 1 2105
= 1 1797
+ 51 1563
* 1 2108
+ 213 605
+ 51 2110
* 5 2111
= 2112 1
* 1 1563
+ 52 2114
* 5 51
* 5 2110
+ 2116 2117
= 2118 1
+ 1 2114
+ 5 2117
= 2121 8
* 5 717
+ 1752 59
= 2123 2124
spec 74 1 899
spec 73 127 2126
spec 2125 500 2127
refl 2120
law 2129
subst 2122 2114 2105 2128 2130
+ 1 2117
= 2118 2132
spec 53 1 899
refl 2115
law 2135
subst 2133 52 1 2134 2136
subst 2119 2120 2106 2131 2137
* 5 435
+ 2116 59
= 2139 2140
spec 73 51 2126
spec 2141 1563 2142
subst 2113 2115 2106 2138 2143
= 1797 59
= 689 1
+ 2110 51
= 2147 1
+ 51 500
+ 127 2149
+ 213 435
+ 51 717
= 2151 2152
+ 350 8
+ 350 1
+ 5 2155
= 2154 2156
all 2157
spec 34 127 899
spec 2158 51 2159
spec 2153 500 2160
+ 605 51
+ 213 2162
= 2163 717
+ 1 605
= 1644 2165
spec 15 500 899
spec 2166 51 2167
refl 1581
law 2169
subst 2164 1580 2149 2168 2170
+ 2110 1
+ 213 1644
= 2172 2173
+ 350 5
+ 2175 1
= 2176 2154
all 2177
spec 23 127 899
spec 2178 500 2179
spec 2174 51 2180
subst 2148 1581 2150 2171 2181
subst 2148 2150 2108 2161 2182
s 1563
= 1 2147
+ 2110 0
s 2186
= 2187 176
add0 1563
law 2189
refl 1608
law 2191
subst 2188 1607 1563 2190 2192
addS 1563 0
law 2194
subst 2148 1608 2184 2193 2195
refl 1564
law 2197
subst 2185 1564 2184 2196 2198
= 689 176
spec 2166 127 2167
refl 1399
law 2202
subst 2200 1398 1563 2201 2203
subst 2146 2184 1564 2199 2204
subst 2146 1564 2108 2183 2205
refl 1833
law 2207
subst 2145 1399 2108 2206 2208
subst 2098 2109 2106 2144 2209
subst 2107 1833 2106 2210 2208
* 2108 1
* 2111 5
= 2213 1
* 1563 1
+ 55 2215
* 2110 5
+ 331 2217
= 2218 1
+ 1 2215
+ 5 2217
= 2221 8
= 2217 1
* 127 1
* 500 1
+ 2224 2225
* 605 5
+ 1734 2227
= 2228 1
+ 2104 2225
+ 1752 2227
+ 1752 1
= 2231 2232
* 605 1
* 1 605
= 2234 2235
spec 66 500 899
spec 2236 1 2237
refl 2230
law 2239
subst 2233 2225 1342 2238 2240
+ 1 2227
= 2228 2242
* 213 1
= 2244 1216
spec 66 127 899
spec 2245 1 2246
refl 2226
law 2248
subst 2243 2224 2104 2247 2249
subst 2229 2230 2105 2241 2250
* 2110 1
+ 2244 2234
= 2252 2253
* 2175 1
+ 1756 59
= 2255 2256
all 2257
spec 80 127 899
spec 2258 500 2259
spec 2254 1 2260
subst 2223 2226 2105 2251 2261
refl 2220
law 2263
subst 2222 2215 2105 2262 2264
+ 1 2217
= 2218 2266
spec 56 1 899
refl 2216
law 2269
subst 2267 55 1 2268 2270
subst 2219 2220 2106 2265 2271
* 2111 1
+ 55 2252
= 2273 2274
+ 51 5
* 2276 1
+ 55 59
= 2277 2278
all 2279
spec 80 51 899
spec 2280 1563 2281
spec 2275 1 2282
subst 2214 2216 2106 2272 2283
= 690 64
refl 1400
law 2286
subst 2285 1399 2108 2206 2287
subst 2103 2212 2106 2284 2288
subst 2103 2106 1833 2211 2289
subst 1024 1400 1833 2290 899
refl 17
law 2292
subst 2102 17 1833 2291 2293
mp 2097 2101 2294
mp 1802 2096 2295
mp 1697 1796 2296
intro 2297
mp 1401 899 899
intro 2299
intro 2300
mp 1403 899 2301
intro 2302
dne 2303
mp 1401 2298 2304
intro 2305
mp 1397 899 899
intro 2307
intro 2308
mp 1403 899 2309
intro 2310
dne 2311
mp 1397 2306 2312
intro 2313
mp 1404 2314 899
mp 1690 899 2315
intro 2316
gen 2317
mp 1406 1684 2318
intro 2319
dne 2320
intro 2321
mp 1217 899 899
intro 2323
intro 2324
mp 1219 899 2325
intro 2326
dne 2327
mp 1217 2322 2328
intro 2329
mp 1215 899 899
intro 2331
intro 2332
mp 1219 899 2333
intro 2334
dne 2335
mp 1215 2330 2336
intro 2337
mp 1220 2338 899
mp 1361 899 2339
intro 2340
gen 2341
mp 1222 1355 2342
intro 2343
dne 2344
intro 2345
intro 2346
intro 2347
gen 2348
gen 2349
intro 2350
gen 2351
mp 809 1165 2352
intro 2353
gen 2354
gen 2355
gen 2356
intro 2357
imp 1169 664
all 2359
all 2360
imp 2361 1204
imp 2362 89
imp 2363 89
imp 345 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
= 17 2104
imp 2373 89
imp 2372 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 908 1185
all 2380
all 2381
imp 2382 927
imp 2383 89
imp 2384 89
imp 345 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
= 112 1216
imp 2394 89
imp 2393 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
* 214 17
s 2401
= 7 2402
imp 2403 89
all 2404
imp 2405 89
* 1 2402
+ 2407 5
= 112 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
imp 2406 2413
imp 2414 89
imp 2415 89
all 2416
= 213 273
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 271 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
all 2427
spec 462 5 899
spec 2428 1 2429
spec 460 112 2430
imp 967 1273
all 2432
all 2433
imp 2434 1012
imp 2435 89
imp 2436 89
imp 345 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
= 127 1288
imp 2446 89
imp 2445 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
spec 2450 1 899
= 127 338
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 336 2458
imp 2459 89
= 350 273
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 271 2465
imp 2466 89
= 350 656
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
imp 655 2472
imp 2473 89
imp 2467 2474
imp 1169 2475
all 2476
all 2477
= 160 1190
imp 2479 89
all 2480
imp 2481 89
+ 1195 17
= 127 2483
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 2482 2488
imp 2489 89
imp 2490 89
imp 2478 2491
imp 2492 89
imp 2493 89
imp 2460 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
spec 2391 17 899
* 51 17
s 2501
= 330 2502
imp 2503 89
all 2504
imp 2505 89
* 1 2502
+ 2507 51
= 112 2508
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 2506 2513
imp 2514 89
* 159 127
s 2516
= 7 2517
imp 2518 89
all 2519
imp 2520 89
* 1 2517
+ 2522 5
= 213 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2521 2528
imp 2529 89
* 354 127
s 2531
= 608 2532
imp 2533 89
all 2534
imp 2535 89
* 1 2532
+ 2537 606
= 213 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2536 2543
imp 2544 89
imp 2530 2545
imp 504 2546
all 2547
all 2548
imp 2549 2416
imp 2550 89
imp 2551 89
imp 2515 2552
imp 2553 89
spec 2497 5 899
mp 2515 899 899
= 374 972
imp 2557 89
all 2558
imp 2559 89
* 234 213
s 2561
= 7 2562
imp 2563 89
all 2564
imp 2565 89
* 1 2562
+ 2567 5
= 350 2568
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 2566 2573
imp 2574 89
s 234
* 2576 213
s 2577
= 651 2578
imp 2579 89
all 2580
imp 2581 89
* 1 2578
+ 2583 649
= 350 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2582 2589
imp 2590 89
imp 2575 2591
imp 2560 2592
= 160 1035
imp 2594 89
all 2595
imp 2596 89
* 159 350
s 2598
= 7 2599
imp 2600 89
all 2601
imp 2602 89
* 1 2599
+ 2604 5
= 500 2605
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 2603 2610
imp 2611 89
* 354 350
s 2613
= 1172 2614
imp 2615 89
all 2616
imp 2617 89
* 1 2614
+ 2619 1170
= 500 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 2618 2625
imp 2626 89
imp 2612 2627
imp 2597 2628
all 2629
spec 2630 5 899
spec 2593 1 2631
= 1583 731
imp 2633 89
all 2634
imp 2635 89
= 374 605
imp 2637 89
all 2638
imp 2639 89
= 374 5
imp 2641 89
all 2642
imp 2643 89
imp 1854 2644
imp 2640 2645
= 212 17
imp 2647 89
all 2648
imp 2649 89
= 212 5
imp 2651 89
all 2652
imp 2653 89
imp 108 2654
imp 2650 2655
all 2656
spec 125 6 899
spec 2657 350 2658
spec 2646 464 2659
mp 504 2660 899
spec 102 350 899
mp 2636 2661 2662
mp 735 2632 2663
mp 2530 2664 899
intro 2665
intro 2666
gen 2667
gen 2668
mp 2549 899 2669
mp 2415 2670 899
intro 2671
mp 2551 2556 2672
intro 2673
mp 2554 2555 2674
intro 2675
mp 2499 2500 2676
intro 2677
mp 2393 899 2678
* 739 17
s 2680
= 353 2681
imp 2682 89
all 2683
imp 2684 89
* 1 2681
+ 2686 351
= 112 2687
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
imp 2685 2692
imp 2693 89
= 212 2681
imp 2695 89
all 2696
imp 2697 89
+ 2686 127
= 112 2699
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
imp 2698 2704
imp 2705 89
* 1230 112
s 2707
= 939 2708
imp 2709 89
all 2710
imp 2711 89
* 1 2708
+ 2713 213
= 127 2714
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
imp 2712 2719
imp 2720 89
= 7 2708
imp 2722 89
all 2723
imp 2724 89
+ 2713 5
= 127 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 2725 2731
imp 2732 89
= 127 1
imp 2733 2734
imp 2721 2735
s 731
* 2737 127
s 2738
= 160 2739
imp 2740 89
all 2741
imp 2742 89
* 1 2739
+ 2744 17
= 213 2745
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
imp 2743 2750
imp 2751 89
= 7 2739
imp 2753 89
all 2754
imp 2755 89
+ 2744 5
= 213 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2756 2762
imp 2763 89
imp 2764 104
imp 2752 2765
all 2766
= 160 2562
imp 2768 89
all 2769
imp 2770 89
+ 2567 17
= 350 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 2771 2777
imp 2778 89
imp 2575 104
imp 2779 2780
all 2781
all 2782
= 500 302
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 300 2788
imp 2789 89
= 500 314
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 313 2795
imp 2796 89
imp 2797 104
imp 2790 2798
all 2799
all 2800
all 2801
spec 327 17 899
spec 2802 5 2803
spec 2783 211 2804
spec 2767 112 2805
spec 2736 1216 2806
mp 2706 2807 899
= 939 214
imp 2809 89
all 2810
imp 2811 89
= 971 464
imp 2813 89
all 2814
imp 2815 89
* 464 112
s 2817
= 7 2818
imp 2819 89
all 2820
imp 2821 89
* 1 2818
+ 2823 5
= 127 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2822 2829
imp 2830 89
= 577 2708
imp 2832 89
all 2833
imp 2834 89
+ 2713 575
= 127 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 2835 2841
imp 2842 89
imp 2831 2843
imp 2816 2844
imp 735 2546
all 2846
spec 2847 127 899
spec 2845 1 2848
spec 92 211 899
mp 2812 2849 2850
mp 2415 2851 899
mp 2694 2808 2852
mp 2394 2679 2853
intro 2854
mp 2397 2453 2855
intro 2856
mp 2452 899 2857
intro 2858
gen 2859
mp 2417 2431 2860
intro 2861
dne 2862
intro 2863
mp 487 899 899
intro 2865
intro 2866
mp 594 899 2867
intro 2868
dne 2869
mp 487 2864 2870
intro 2871
mp 593 899 899
intro 2873
intro 2874
mp 594 899 2875
intro 2876
dne 2877
mp 593 2872 2878
intro 2879
mp 595 899 899
intro 2881
intro 2882
mp 597 899 2883
intro 2884
dne 2885
mp 595 2880 2886
intro 2887
mp 345 899 899
intro 2889
intro 2890
mp 597 899 2891
intro 2892
dne 2893
mp 345 2888 2894
intro 2895
mp 598 2896 899
mp 2400 899 2897
intro 2898
gen 2899
mp 600 899 2900
intro 2901
dne 2902
mp 2379 899 2903
intro 2904
gen 2905
mp 603 899 2906
intro 2907
dne 2908
intro 2909
gen 2910
gen 2911
gen 2912
mp 647 2358 2913
intro 2914
imp 735 418
all 2916
all 2917
imp 2918 755
imp 2919 89
imp 2920 89
imp 345 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
= 374 741
imp 2930 89
all 2931
imp 2932 89
+ 746 112
= 17 2934
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 2933 2939
imp 2940 89
imp 2941 89
imp 2918 2942
imp 2943 89
imp 2944 89
imp 345 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 104
imp 2929 2954
all 2955
all 2956
imp 573 2957
all 2958
imp 421 825
imp 2960 89
imp 2961 89
imp 345 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 432 104
imp 2970 2971
all 2972
all 2973
ind 573
= 17 1
= 1 5
spec 433 1 899
mp 432 2978 899
refl 1
law 2980
subst 2977 1 51 2979 2981
spec 433 5 899
mp 2970 2983 899
subst 2976 51 1 2982 2984
intro 2985
intro 2986
gen 2987
gen 2988
mp 2974 2975 2989
imp 1169 418
all 2991
all 2992
imp 2993 1204
imp 2994 89
imp 2995 89
imp 345 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
= 17 239
imp 3005 89
imp 3004 3006
imp 3007 89
imp 3008 89
all 3009
imp 1226 418
all 3011
all 3012
imp 3013 1246
imp 3014 89
imp 3015 89
imp 345 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
= 5 222
imp 3025 89
imp 938 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3024 3031
spec 544 17 899
spec 3032 5 3033
mp 2929 3034 899
= 17 222
imp 3036 89
imp 938 3037
imp 3038 89
imp 3039 89
all 3040
= 212 1232
imp 3042 89
all 3043
imp 3044 89
+ 1237 127
= 17 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3045 3051
imp 3052 89
imp 3053 89
imp 3013 3054
imp 3055 89
imp 3056 89
imp 345 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 2597 418
all 3066
all 3067
* 2737 5
s 3069
= 374 3070
imp 3071 89
all 3072
imp 3073 89
* 1 3070
+ 3075 112
= 17 3076
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
imp 3074 3081
imp 3082 89
imp 3083 89
imp 3068 3084
imp 3085 89
imp 3086 89
imp 345 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
* 214 1
= 5 3096
imp 3097 89
imp 1023 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3095 3103
spec 544 112 899
spec 3104 5 3105
mp 3065 3106 899
= 112 17
= 2401 1
mp 3036 899 899
intro 3110
intro 3111
mp 3038 899 3112
intro 3113
dne 3114
subst 2102 17 222 3115 2293
= 2401 3096
imp 911 1911
imp 3118 89
imp 3119 89
imp 345 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 970 1938
imp 3129 89
imp 3130 89
imp 345 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 1023 2976
imp 3139 3140
spec 1089 5 899
spec 3141 1 3142
= 112 219
imp 3144 89
imp 3128 3145
mp 3128 899 899
intro 3147
intro 3148
mp 3146 899 3149
intro 3150
dne 3151
mp 3128 3143 3152
mp 938 899 899
intro 3154
intro 3155
mp 3038 899 3156
intro 3157
dne 3158
mp 938 3153 3159
refl 219
law 3161
subst 3117 5 1 3160 3162
subst 3109 222 17 3116 3163
mp 3144 899 899
intro 3165
intro 3166
mp 3146 899 3167
intro 3168
dne 3169
subst 2734 219 17 3164 3170
mp 3108 899 3171
intro 3172
gen 3173
mp 3041 3107 3174
intro 3175
dne 3176
mp 37 899 3177
intro 3178
gen 3179
mp 3010 3035 3180
intro 3181
dne 3182
intro 3183
intro 3184
gen 3185
gen 3186
intro 3187
gen 3188
mp 2959 2990 3189
mp 574 2915 3190
intro 3191
imp 3010 89
= 112 222
imp 3194 89
imp 938 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
= 127 3096
imp 3201 89
imp 1023 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
spec 3205 1 899
= 350 410
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 409 3213
imp 3214 89
imp 2467 3215
imp 1169 3216
all 3217
all 3218
imp 3219 2491
imp 3220 89
imp 3221 89
imp 2460 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
spec 936 17 899
= 405 2532
imp 3229 89
all 3230
imp 3231 89
+ 2537 403
= 213 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 3232 3238
imp 3239 89
imp 2530 3240
imp 504 3241
all 3242
all 3243
imp 3244 2416
imp 3245 89
imp 3246 89
imp 2515 3247
imp 3248 89
spec 3225 5 899
+ 1102 1
= 3251 2578
imp 3252 89
all 3253
imp 3254 89
+ 2583 1101
= 350 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3255 3261
imp 3262 89
imp 2575 3263
imp 2560 3264
= 405 2614
imp 3266 89
all 3267
imp 3268 89
+ 2619 403
= 500 3270
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
imp 3269 3275
imp 3276 89
imp 2612 3277
imp 2597 3278
all 3279
spec 3280 5 899
spec 3265 1 3281
mp 735 3282 2663
mp 2530 3283 899
intro 3284
intro 3285
gen 3286
gen 3287
mp 3244 899 3288
mp 2415 3289 899
intro 3290
mp 3246 2556 3291
intro 3292
mp 3249 3250 3293
intro 3294
mp 3227 3228 3295
intro 3296
mp 938 899 3297
+ 509 1
= 3299 2681
imp 3300 89
all 3301
imp 3302 89
+ 2686 508
= 112 3304
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 3303 3309
imp 3310 89
spec 2736 222 2806
mp 2706 3312 899
+ 1190 1
= 3314 2708
imp 3315 89
all 3316
imp 3317 89
+ 2713 1189
= 127 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3318 3324
imp 3325 89
imp 2831 3326
imp 2816 3327
imp 735 3241
all 3329
spec 3330 127 899
spec 3328 1 3331
mp 2812 3332 2850
mp 2415 3333 899
mp 3311 3313 3334
mp 3194 3298 3335
intro 3336
mp 3197 3208 3337
intro 3338
mp 3207 899 3339
intro 3340
gen 3341
mp 2417 2431 3342
intro 3343
dne 3344
intro 3345
mp 489 899 2867
intro 3347
dne 3348
mp 487 3346 3349
intro 3350
mp 471 899 899
intro 3352
intro 3353
mp 489 899 3354
intro 3355
dne 3356
mp 471 3351 3357
intro 3358
mp 490 899 899
intro 3360
intro 3361
mp 492 899 3362
intro 3363
dne 3364
mp 490 3359 3365
intro 3366
mp 492 899 2891
intro 3368
dne 3369
mp 345 3367 3370
intro 3371
mp 493 3372 899
mp 3200 899 3373
intro 3374
gen 3375
mp 495 899 3376
intro 3377
dne 3378
mp 3193 899 3379
intro 3380
gen 3381
mp 498 899 3382
intro 3383
dne 3384
intro 3385
gen 3386
gen 3387
mp 545 3192 3388
intro 3389
imp 289 89
all 3391
* 296 1
+ 3393 5
= 3394 17
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 313 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
* 176 5
spec 451 3405 899
spec 3404 17 3406
imp 321 89
all 3408
imp 3409 89
spec 3408 1 899
= 3394 213
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 313 3416
imp 3417 89
imp 3418 321
* 159 213
s 3420
= 7 3421
imp 3422 89
all 3423
imp 3424 89
* 3421 1
+ 3426 5
= 3427 350
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3425 3432
imp 3433 89
* 1 3421
+ 3435 5
= 350 3436
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 3425 3441
imp 3442 89
imp 3434 3443
all 3444
= 282 500
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 271 3450
imp 3451 89
= 500 273
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 271 3457
imp 3458 89
imp 3452 3459
all 3460
all 3461
spec 456 112 899
spec 3462 17 3463
spec 3445 5 3464
spec 3419 1 3465
mp 289 3466 899
mp 280 3411 3467
intro 3468
mp 3410 899 3469
intro 3470
gen 3471
mp 3392 3407 3472
intro 3473
dne 3474
gen 3475
gen 3476
gen 3477
mp 463 3390 3478
intro 3479
mp 271 899 899
intro 3481
intro 3482
mp 288 899 3483
intro 3484
dne 3485
mp 271 899 3486
mp 286 899 899
intro 3488
intro 3489
mp 288 899 3490
intro 3491
dne 3492
spec 304 1 899
= 213 1
* 296 5
+ 3496 17
= 3497 42
= 3393 301
spec 66 267 899
spec 3499 1 3500
refl 282
law 3502
subst 3498 281 272 3501 3503
= 1 3497
subst 3505 282 127 899 3503
subst 3495 282 273 3504 3506
mp 274 3494 3507
intro 3508
mp 306 899 3509
intro 3510
gen 3511
mp 285 3493 3512
intro 3513
dne 3514
mp 277 3487 3515
intro 3516
intro 3517
gen 3518
gen 3519
gen 3520
gen 3521
mp 457 3480 3522
intro 3523
= 252 159
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
imp 251 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 450 3534
all 3535
= 7 159
imp 3537 89
all 3538
imp 3539 89
+ 535 5
= 3541 0
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3540 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
ind 450
+ 58 0
= 3553 0
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 439 3558
imp 3559 89
spec 3549 0 899
spec 439 1 899
mp 439 899 3562
* 176 0
+ 3564 0
= 3565 0
spec 3555 0 899
* 6 0
+ 3568 0
= 3569 1
mul0 176
law 3571
add0 3564
law 3573
subst 3570 3564 0 3572 3574
mp 3566 3567 3575
intro 3576
mp 3557 3563 3577
intro 3578
mp 3560 3561 3579
intro 3580
mp 3551 3552 3581
= 7 211
imp 3583 89
all 3584
imp 3585 89
+ 222 5
= 3587 234
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
imp 3586 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
mp 444 899 899
intro 3598
intro 3599
mp 446 899 3600
intro 3601
dne 3602
= 7 214
imp 3604 89
all 3605
imp 3606 89
+ 3096 5
= 3608 211
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
imp 3607 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
= 6 234
imp 3619 89
+ 354 1
= 3621 211
imp 3622 89
all 3623
imp 3624 89
+ 222 159
= 3626 234
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3625 3631
imp 3632 89
spec 3616 6 899
= 160 211
imp 3635 89
all 3636
imp 3637 89
= 159 1
imp 3639 89
+ 2576 1
= 3641 5
imp 3642 89
all 3643
imp 3644 89
imp 3640 3645
imp 2644 3646
spec 198 6 899
spec 3647 234 3648
mp 3638 3649 899
mp 3620 3650 899
mp 3625 899 3651
+ 239 6
= 3653 159
spec 3628 1 899
+ 219 159
= 3656 1
s 252
+ 219 17
s 3659
= 3660 176
refl 3658
law 3662
subst 3661 252 17 899 3663
addS 239 5
law 3665
subst 3657 3658 159 3664 3666
mp 3654 3655 3667
intro 3668
mp 3630 3652 3669
intro 3670
mp 3633 3634 3671
intro 3672
mp 3618 899 3673
intro 3674
= 435 211
imp 3676 89
all 3677
imp 3678 89
+ 222 0
= 3680 234
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 3679 3685
imp 3686 89
spec 3616 0 899
spec 439 112 899
mp 3679 899 3689
* 234 176
+ 3691 0
= 3692 159
spec 3682 176 899
* 211 6
+ 3695 0
= 3696 1
+ 239 234
+ 219 211
= 3699 1
+ 64 1
+ 64 159
= 3701 3702
= 1 211
= 1 159
refl 6
law 3706
subst 3705 6 234 899 3707
refl 234
law 3709
subst 3704 234 6 3708 3710
+ 58 6
refl 3712
law 3713
subst 3703 6 234 3711 3714
subst 3700 3653 159 3667 3715
mulS 234 1
law 3717
add0 3691
law 3719
subst 3697 3691 3698 3718 3720
subst 3697 3698 159 3716 3721
mp 3693 3694 3722
intro 3723
mp 3684 3690 3724
intro 3725
mp 3687 3688 3726
intro 3727
mp 3618 899 3728
intro 3729
mp 3620 3675 3730
intro 3731
dne 3732
mp 3618 899 3733
intro 3734
gen 3735
mp 443 3603 3736
intro 3737
dne 3738
intro 3739
mp 251 899 899
intro 3741
intro 3742
mp 446 899 3743
intro 3744
dne 3745
mp 251 3740 3746
mp 3597 899 3747
intro 3748
gen 3749
mp 449 899 3750
intro 3751
dne 3752
intro 3753
gen 3754
mp 3536 3582 3755
gen 3756
mp 452 3524 3757
intro 3758
imp 97 439
spec 166 0 899
spec 3760 1 3761
spec 97 1 899
mp 97 3762 3763
gen 3764
mp 440 3759 3765
intro 3766
= 5 51
= 17 51
= 212 2502
imp 3770 89
all 3771
imp 3772 89
+ 2507 127
= 112 3774
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 3773 3779
imp 3780 89
= 7 2502
imp 3782 89
all 3783
imp 3784 89
+ 2507 5
= 112 3786
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
imp 3785 3791
imp 3792 89
imp 3793 1024
imp 3781 3794
* 51 112
s 3796
= 160 3797
imp 3798 89
all 3799
imp 3800 89
* 1 3797
+ 3802 17
= 127 3803
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
imp 3801 3808
imp 3809 89
= 7 3797
imp 3811 89
all 3812
imp 3813 89
+ 3802 5
= 127 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3814 3820
imp 3821 89
imp 3822 104
imp 3810 3823
all 3824
= 350 302
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 300 3830
imp 3831 89
= 350 314
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
imp 313 3837
imp 3838 89
imp 3839 104
imp 3832 3840
all 3841
all 3842
all 3843
spec 327 5 899
spec 3844 1 3845
spec 325 0 3846
spec 3825 17 3847
spec 3795 51 3848
mp 386 3849 899
mp 345 3850 899
intro 3851
mp 386 899 899
intro 3853
intro 3854
mp 422 899 3855
intro 3856
dne 3857
mp 386 3852 3858
intro 3859
mp 421 899 899
intro 3861
intro 3862
mp 422 899 3863
intro 3864
dne 3865
mp 421 3860 3866
intro 3867
mp 423 899 899
intro 3869
intro 3870
mp 425 899 3871
intro 3872
dne 3873
mp 423 3868 3874
intro 3875
mp 425 899 2891
intro 3877
dne 3878
mp 345 3876 3879
intro 3880
mp 426 3881 899
mp 3769 899 3882
intro 3883
gen 3884
mp 428 899 3885
intro 3886
dne 3887
mp 3768 899 3888
intro 3889
gen 3890
mp 431 899 3891
intro 3892
dne 3893
intro 3894
gen 3895
mp 434 3767 3896
intro 3897
mp 388 899 3855
intro 3899
dne 3900
mp 386 3852 3901
intro 3902
mp 373 899 899
intro 3904
intro 3905
mp 388 899 3906
intro 3907
dne 3908
mp 373 3903 3909
intro 3910
mp 389 899 899
intro 3912
intro 3913
mp 391 899 3914
intro 3915
dne 3916
mp 389 3911 3917
intro 3918
mp 391 899 2891
intro 3920
dne 3921
mp 345 3919 3922
intro 3923
mp 392 3924 899
mp 3769 899 3925
intro 3926
gen 3927
mp 394 899 3928
intro 3929
dne 3930
mp 3768 899 3931
intro 3932
gen 3933
mp 397 899 3934
intro 3935
dne 3936
intro 3937
gen 3938
gen 3939
mp 402 3898 3940
intro 3941
+ 3393 17
= 3943 213
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 300 3948
imp 3949 89
* 211 213
s 3951
= 374 3952
imp 3953 89
all 3954
imp 3955 89
* 3952 1
+ 3957 112
= 3958 350
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
imp 3956 3963
imp 3964 89
= 7 3952
imp 3966 89
all 3967
imp 3968 89
+ 3957 5
= 3970 350
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
imp 3969 3975
imp 3976 89
imp 3977 2976
imp 3965 3978
* 214 350
s 3980
= 160 3981
imp 3982 89
all 3983
imp 3984 89
* 3981 1
+ 3986 17
= 3987 500
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
imp 3985 3992
imp 3993 89
= 7 3981
imp 3995 89
all 3996
imp 3997 89
+ 3986 5
= 3999 500
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
imp 3998 4004
imp 4005 89
imp 4006 104
imp 3994 4007
all 4008
= 240 605
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 238 4014
imp 4015 89
= 252 605
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 251 4021
imp 4022 89
imp 4023 104
imp 4016 4024
all 4025
all 4026
spec 264 127 899
spec 4027 266 4028
spec 4009 5 4029
spec 3979 1 4030
* 1 3952
+ 4032 5
= 350 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 3969 4038
imp 4039 89
imp 4040 3977
* 2599 1
+ 4042 5
= 4043 500
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 2603 4048
imp 4049 89
imp 2612 4050
all 4051
= 605 273
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 271 4057
imp 4058 89
= 282 605
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
imp 271 4064
imp 4065 89
imp 4059 4066
all 4067
all 4068
spec 293 127 899
spec 4069 112 4070
spec 4052 17 4071
spec 4041 5 4072
mp 309 4073 899
mp 3950 4031 4074
spec 4041 1 4072
mp 321 4076 899
mp 3418 4075 4077
intro 4078
intro 4079
gen 4080
gen 4081
gen 4082
gen 4083
gen 4084
mp 328 3942 4085
intro 4086
mp 279 899 3483
intro 4088
dne 4089
mp 271 899 4090
mp 277 899 899
intro 4092
intro 4093
mp 279 899 4094
intro 4095
dne 4096
spec 3945 1 899
= 3497 1
= 1 213
refl 127
law 4101
subst 4100 127 273 899 4102
subst 4099 273 127 4103 3504
mp 283 4098 4104
intro 4105
mp 3947 899 4106
intro 4107
gen 4108
mp 276 4097 4109
intro 4110
dne 4111
mp 286 4091 4112
intro 4113
intro 4114
gen 4115
gen 4116
gen 4117
gen 4118
mp 294 4087 4119
intro 4120
imp 224 89
all 4122
= 220 3659
+ 1 112
= 1655 4125
= 127 112
imp 4126 4127
+ 1 213
= 4129 13
= 213 5
imp 4130 4131
all 4132
spec 46 112 899
spec 4133 17 4134
spec 4128 219 4135
+ 2401 127
= 4137 1
= 350 1
+ 3096 112
+ 2401 112
= 4140 4141
= 1 17
= 8 112
imp 4144 89
all 4145
imp 4146 89
imp 4147 2976
imp 121 4148
spec 202 5 899
spec 4149 1 4150
= 374 214
imp 4152 89
all 4153
imp 4154 89
= 212 464
imp 4156 89
all 4157
imp 4158 89
+ 508 112
= 4160 350
+ 3096 127
= 4162 350
imp 4163 187
imp 4161 4164
imp 4159 4165
= 939 731
imp 4167 89
all 4168
imp 4169 89
+ 1189 127
= 4171 500
* 464 1
+ 4173 213
= 4174 500
imp 4175 187
imp 4172 4176
imp 4170 4177
all 4178
= 971 972
imp 4180 89
all 4181
imp 4182 89
+ 912 213
= 4184 605
* 731 1
+ 4186 17
= 4187 605
imp 4188 187
imp 4185 4189
imp 4183 4190
all 4191
all 4192
= 212 1035
imp 4194 89
all 4195
imp 4196 89
+ 973 112
= 4198 648
* 972 1
+ 4200 17
= 4201 648
imp 4202 187
imp 4199 4203
imp 4197 4204
all 4205
all 4206
all 4207
= 220 679
= 223 679
imp 4210 187
imp 4209 4211
imp 218 4212
all 4213
all 4214
all 4215
all 4216
spec 232 213 899
spec 4217 127 4218
spec 4208 17 4219
spec 4193 112 4220
spec 4179 1 4221
spec 4166 5 4222
mp 4155 4223 899
mp 224 4224 899
mp 221 4225 899
mp 108 4151 4226
= 939 464
imp 4228 89
all 4229
imp 4230 89
= 4137 350
= 4140 350
imp 4233 4147
imp 4232 4234
imp 4231 4235
= 971 731
imp 4237 89
all 4238
imp 4239 89
+ 1189 213
= 4241 500
+ 4173 127
= 4243 500
imp 4244 187
imp 4242 4245
imp 4240 4246
all 4247
+ 731 1
= 4249 972
imp 4250 89
all 4251
imp 4252 89
+ 912 350
= 4254 605
imp 4255 4189
imp 4253 4256
all 4257
all 4258
spec 4208 112 4219
spec 4259 17 4260
spec 4248 5 4261
spec 4236 1 4262
mp 218 4263 899
mp 221 4264 899
mp 224 4265 899
mp 187 4227 4266
refl 5
law 4268
subst 4143 5 1 4267 4269
subst 2977 1 5 4270 2981
refl 3659
law 4272
subst 4142 5 1 4271 4273
= 1 4160
refl 223
law 4276
subst 4275 223 213 899 4277
subst 4139 223 3659 4274 4278
subst 4138 213 3659 4279 899
mp 4124 4136 4280
mp 3108 899 4281
intro 4282
gen 4283
mp 4123 899 4284
intro 4285
dne 4286
mp 37 899 4287
intro 4288
gen 4289
mp 243 899 4290
intro 4291
dne 4292
intro 4293
mp 256 899 899
intro 4295
intro 4296
mp 258 899 4297
intro 4298
dne 4299
mp 256 4294 4300
intro 4301
mp 258 899 3743
intro 4303
dne 4304
mp 251 4302 4305
intro 4306
mp 259 4307 899
intro 4308
mp 244 899 899
intro 4310
intro 4311
mp 246 899 4312
intro 4313
dne 4314
mp 244 4309 4315
intro 4316
mp 238 899 899
intro 4318
intro 4319
mp 246 899 4320
intro 4321
dne 4322
mp 238 4317 4323
intro 4324
mp 247 4325 899
intro 4326
intro 4327
gen 4328
gen 4329
gen 4330
gen 4331
mp 265 4121 4332
intro 4333
s 4137
+ 4335 1
= 4336 4137
imp 4337 89
all 4338
imp 4339 89
spec 172 220 899
+ 4160 1
= 4342 4137
imp 4343 89
all 4344
imp 4345 89
= 4336 4160
imp 4347 89
all 4348
imp 4349 89
+ 2817 213
s 4351
+ 4352 1
* 464 17
+ 4354 127
= 4353 4355
imp 4356 89
all 4357
imp 4358 89
+ 4355 1
= 4360 5
imp 4361 89
all 4362
imp 4363 89
= 4353 5
imp 4365 89
all 4366
imp 4367 89
imp 4364 4368
imp 4359 4369
* 731 127
+ 4371 350
s 4372
+ 4373 1
= 4374 17
imp 4375 89
all 4376
imp 4377 89
= 4374 5
imp 4379 89
all 4380
imp 4381 89
imp 108 4382
imp 4378 4383
all 4384
s 220
spec 125 4386 899
spec 4385 223 4387
spec 4370 220 4388
+ 2401 214
+ 4390 1
= 4391 4160
imp 4392 89
all 4393
imp 4394 89
= 4336 4390
imp 4396 89
all 4397
imp 4398 89
+ 2817 464
= 4353 4400
imp 4401 89
all 4402
imp 4403 89
+ 4400 1
= 4405 5
imp 4406 89
all 4407
imp 4408 89
imp 4409 4368
imp 4404 4410
spec 4385 3699 4387
spec 4411 223 4412
+ 2401 211
+ 4414 1
= 4415 4390
imp 4416 89
all 4417
imp 4418 89
= 4336 4414
imp 4420 89
all 4421
imp 4422 89
+ 2817 214
= 4353 4424
imp 4425 89
all 4426
imp 4427 89
+ 4424 1
= 4429 5
imp 4430 89
all 4431
imp 4432 89
imp 4433 4368
imp 4428 4434
+ 219 234
spec 4385 4436 4387
spec 4435 3699 4437
= 4386 4436
= 4335 1
imp 4440 4368
spec 110 4386 899
spec 4441 4436 4442
= 1 4414
addS 219 112
law 4445
refl 4436
law 4447
subst 4444 4436 4386 4446 4448
mp 4439 4443 4449
mp 4423 4438 4450
+ 2401 1
= 4452 2401
imp 4453 89
all 4454
imp 4455 89
+ 2817 1
= 4457 2817
imp 4458 89
all 4459
imp 4460 89
= 939 5
imp 4462 89
all 4463
imp 4464 89
+ 2817 5
= 4429 4466
imp 4467 89
all 4468
imp 4469 89
imp 4465 4470
imp 4461 4471
+ 4371 1
= 4473 4371
imp 4474 89
all 4475
imp 4476 89
+ 4371 17
+ 4478 1
+ 4371 5
= 4479 4480
imp 4481 89
all 4482
imp 4483 89
imp 108 4484
imp 4477 4485
all 4486
* 972 213
+ 4488 1
= 4489 112
imp 4490 89
all 4491
imp 4492 89
+ 4488 17
+ 4494 1
= 4495 135
imp 4496 89
all 4497
imp 4498 89
imp 108 4499
imp 4493 4500
all 4501
all 4502
spec 144 219 899
spec 4503 219 4504
spec 4487 234 4505
spec 4472 211 4506
spec 92 219 899
mp 4456 4507 4508
mp 218 4509 899
mp 4419 4451 4510
mp 4399 4413 4511
+ 508 1
= 4513 4160
imp 4514 89
all 4515
imp 4516 89
= 4391 508
imp 4518 89
all 4519
imp 4520 89
= 4405 4354
imp 4522 89
all 4523
imp 4524 89
+ 4354 1
= 4526 5
imp 4527 89
all 4528
imp 4529 89
imp 4530 4409
imp 4525 4531
+ 4371 731
+ 4533 1
= 4534 17
imp 4535 89
all 4536
imp 4537 89
= 4534 5
imp 4539 89
all 4540
imp 4541 89
imp 108 4542
imp 4538 4543
all 4544
spec 125 3699 899
spec 4545 222 4546
spec 4532 223 4547
* 214 159
+ 4549 1
= 4550 508
imp 4551 89
all 4552
imp 4553 89
= 4391 4549
imp 4555 89
all 4556
imp 4557 89
* 464 234
= 4405 4559
imp 4560 89
all 4561
imp 4562 89
+ 4559 1
= 4564 5
imp 4565 89
all 4566
imp 4567 89
imp 4568 4409
imp 4563 4569
spec 4545 3695 4546
spec 4570 222 4571
= 3699 3695
= 4390 1
imp 4574 4409
spec 110 3699 899
spec 4575 3695 4576
= 1 4549
mulS 211 5
law 4579
refl 3695
law 4581
subst 4578 3695 3699 4580 4582
mp 4573 4577 4583
mp 4558 4572 4584
= 4564 1189
imp 4586 89
all 4587
imp 4588 89
imp 2644 4589
imp 2816 4590
= 4249 731
imp 4592 89
all 4593
imp 4594 89
* 731 17
+ 4596 1
= 4597 912
imp 4598 89
all 4599
imp 4600 89
imp 108 4601
imp 4595 4602
all 4603
= 2049 112
imp 4605 89
all 4606
imp 4607 89
* 972 17
+ 4609 1
= 4610 148
imp 4611 89
all 4612
imp 4613 89
imp 108 4614
imp 4608 4615
all 4616
all 4617
spec 157 211 899
spec 4618 211 4619
spec 4604 6 4620
spec 4591 1 4621
mp 2812 4622 2850
mp 195 4623 899
mp 4554 4585 4624
mp 4521 4548 4625
= 223 223
spec 4515 17 899
mp 4627 4628 4277
intro 4629
mp 4517 4626 4630
mp 4395 4512 4631
mp 4350 4389 4632
= 223 220
= 4160 1
imp 4635 4364
spec 110 223 899
spec 4636 220 4637
= 1 4137
refl 220
law 4640
subst 4639 220 213 899 4641
subst 4635 213 220 4642 899
mp 4634 4638 4643
mp 4346 4633 4644
mp 4340 4341 4645
intro 4646
imp 187 89
spec 209 1 899
spec 208 5 4649
mp 4648 4650 899
mp 195 4647 4651
intro 4652
dne 4653
intro 4654
intro 4655
intro 4656
gen 4657
gen 4658
gen 4659
gen 4660
gen 4661
gen 4662
mp 233 4334 4663
intro 4664
imp 2977 89
spec 198 1 899
spec 197 5 4667
imp 121 89
imp 4669 4147
spec 189 5 899
spec 4670 1 4671
mp 183 4672 899
mp 187 4668 4673
imp 2976 121
spec 110 5 899
spec 4675 1 4676
subst 2977 1 5 899 2981
mp 104 4677 4678
mp 108 899 4679
intro 4680
mp 4666 4674 4681
intro 4682
gen 4683
gen 4684
mp 210 4665 4685
intro 4686
= 160 17
imp 4688 89
all 4689
imp 4690 89
spec 172 5 899
= 374 17
imp 4693 89
all 4694
imp 4695 89
imp 108 2644
imp 4696 4697
spec 2657 1 2658
spec 4698 5 4699
imp 2976 89
imp 4701 2644
imp 121 4702
spec 198 5 899
spec 4703 1 4704
mp 108 4705 899
mp 191 4706 899
mp 195 4700 4707
mp 187 4708 899
mp 4691 4692 4709
intro 4710
dne 4711
intro 4712
intro 4713
gen 4714
gen 4715
mp 203 4687 4716
intro 4717
spec 181 1 899
mp 175 4719 899
= 212 112
imp 4721 89
all 4722
imp 4723 89
spec 4722 1 899
+ 211 5
= 4726 1
= 1 133
refl 135
law 4729
subst 4728 135 17 899 4730
subst 2102 17 135 4731 2293
= 4726 128
subst 4143 5 176 899 4269
+ 51 4125
+ 112 176
+ 127 6
= 1 4737
= 4737 1
+ 112 435
+ 127 2276
= 4741 1
+ 51 113
+ 127 5
+ 51 4744
= 4745 435
spec 1656 1 1657
refl 4743
law 4748
subst 4746 113 4125 4747 4749
spec 1570 1 1576
subst 4742 4743 4735 4750 4751
= 4737 128
= 6 1
+ 1 51
spec 15 1 899
spec 14 51 4756
+ 5 51
= 1 4758
= 4758 1
+ 1 0
s 4761
+ 5 0
s 4763
= 4764 176
add0 1
law 4766
refl 4762
law 4768
subst 4765 4761 1 4767 4769
addS 1 0
law 4771
subst 4760 4762 176 4770 4772
refl 4755
law 4774
subst 4759 4755 176 4773 4775
subst 4754 4755 435 4757 4776
refl 4736
law 4778
subst 4753 176 435 4777 4779
subst 4739 4740 4735 4752 4780
subst 4738 4736 4735 4781 4779
+ 1629 1
+ 1631 5
= 4784 1
+ 1631 1
= 4786 1569
+ 2276 1
+ 51 8
= 4788 4789
all 4790
spec 23 51 899
spec 4791 112 4792
spec 4787 1 4793
subst 4785 4743 4735 4750 4794
= 4726 13
refl 374
law 4797
subst 4796 234 1629 1677 4798
subst 4727 4783 4735 4795 4799
subst 4727 4735 4736 4782 4800
subst 4733 176 5 4734 4801
subst 4727 135 17 4732 4802
mp 4693 4725 4803
intro 4804
mp 4724 899 4805
intro 4806
gen 4807
mp 179 4720 4808
intro 4809
dne 4810
mp 4696 899 4811
intro 4812
= 112 113
subst 2977 1 0 899 2981
= 1 1662
+ 17 0
add0 17
law 4818
refl 4817
law 4820
subst 4816 4817 17 4819 4821
subst 4814 0 1 4815 4822
subst 1024 25 5 899 4823
mp 37 899 4824
intro 4825
dne 4826
mp 4696 899 4827
intro 4828
mp 175 4813 4829
intro 4830
dne 4831
mp 4696 899 4832
intro 4833
gen 4834
mp 107 899 4835
intro 4836
dne 4837
intro 4838
intro 4839
gen 4840
gen 4841
mp 199 4718 4842
intro 4843
imp 195 89
= 8 159
imp 4846 89
all 4847
imp 4848 89
imp 4845 4849
all 4850
imp 189 4851
all 4852
imp 97 89
= 8 0
imp 4855 89
all 4856
imp 4857 89
imp 4854 4858
all 4859
ind 189
mp 97 899 3763
intro 4862
dne 4863
intro 4864
gen 4865
mp 4860 4861 4866
= 25 234
imp 4868 89
all 4869
imp 4870 89
= 8 211
imp 4872 89
all 4873
imp 4874 89
spec 166 1 899
spec 165 17 4876
= 128 5
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
= 8 127
imp 4883 89
all 4884
imp 4885 89
imp 4882 4886
spec 4887 1 899
= 212 6
imp 4889 89
all 4890
imp 4891 89
imp 4881 4892
spec 166 17 899
spec 4893 1 4894
mp 121 4895 899
subst 2654 176 5 4734 4896
mp 4696 899 4897
intro 4898
mp 4669 4888 4899
mp 4147 4877 4900
subst 4875 176 5 4734 4901
mp 4871 899 4902
intro 4903
gen 4904
mp 179 4720 4905
intro 4906
dne 4907
mp 4849 899 4908
intro 4909
= 8 234
imp 4911 89
all 4912
imp 4913 89
spec 97 6 899
subst 4914 0 1 4815 4915
mp 4849 899 4916
intro 4917
mp 175 4910 4918
intro 4919
dne 4920
intro 4921
gen 4922
intro 4923
gen 4924
mp 4853 4867 4925
mp 190 4844 4926
intro 4927
= 176 0
imp 4929 89
= 6 176
imp 4931 89
all 4932
imp 4933 89
imp 4930 4934
imp 181 4935
all 4936
= 0 0
imp 4938 89
= 0 176
imp 4940 89
all 4941
imp 4942 89
imp 4939 4943
ind 181
refl 0
law 4946
mp 4938 899 4947
intro 4948
dne 4949
intro 4950
mp 4944 4945 4951
= 176 176
spec 4932 1 899
refl 176
law 4955
mp 4953 4954 4956
intro 4957
intro 4958
intro 4959
gen 4960
mp 4937 4952 4961
mp 182 4928 4962
intro 4963
nz 1
law 4965
+ 5 176
= 4967 4763
+ 1 6
= 4969 4761
= 6 0
imp 4970 4971
+ 1 159
= 4973 13
= 159 5
imp 4974 4975
all 4976
spec 46 176 899
spec 4977 0 4978
spec 4972 5 4979
+ 17 6
= 4981 1
+ 159 5
= 4983 1
= 1 4817
add0 5
law 4986
refl 4763
law 4988
subst 4985 4763 5 4987 4989
subst 4984 5 4763 4990 899
+ 51 13
= 1 4983
+ 51 17
+ 4994 5
= 4995 1
+ 51 18
= 4997 435
= 25 42
spec 15 5 899
spec 4999 1 5000
refl 4789
law 5002
subst 4998 8 13 5001 5003
+ 4994 1
+ 51 25
= 5005 5006
spec 4791 5 4792
spec 5007 1 5008
subst 4996 4789 4992 5004 5009
= 4983 13
spec 4999 51 5000
+ 17 51
= 1 5013
= 5013 1
s 4817
= 5016 176
refl 4764
law 5018
subst 5017 4763 5 4987 5019
addS 5 0
law 5021
subst 5015 4764 6 5020 5022
refl 4758
law 5024
subst 5014 4758 6 5023 5025
subst 3639 4758 2276 5012 5026
refl 7
law 5028
subst 5011 6 2276 5027 5029
subst 4984 4788 4992 5010 5030
subst 4993 7 4992 5031 5029
+ 5 435
+ 17 2276
= 5034 1
+ 17 435
= 5036 5006
+ 112 8
+ 5 113
= 5038 5039
all 5040
spec 34 5 899
spec 5041 51 5042
spec 5037 1 5043
subst 5035 4789 4992 5004 5044
= 4981 25
refl 4967
law 5047
subst 5046 176 435 4777 5048
subst 4982 5033 4992 5045 5049
subst 4982 4992 7 5032 5050
subst 4982 7 4763 4991 5051
mp 4968 4980 5052
mp 4929 4966 5053
mp 89 899 5054
intro 5055
gen 5056
mp 170 899 5057
intro 5058
dne 5059
intro 5060
gen 5061
mp 173 4964 5062
intro 5063
= 374 159
imp 5065 89
all 5066
imp 5067 89
spec 5066 1 899
+ 234 5
= 5070 176
= 1 135
refl 25
law 5073
subst 5072 25 5 899 5074
subst 4143 5 25 5075 4269
= 5070 1
+ 51 42
s 25
s 135
= 1 5080
= 5080 1
+ 42 51
+ 5 112
+ 5084 51
= 5085 1
+ 1 4994
= 5033 4789
spec 34 1 899
spec 33 51 5089
spec 5088 17 5090
+ 1 5013
+ 5 1654
= 5093 8
= 113 4125
spec 15 17 899
spec 5095 51 5096
refl 5092
law 5098
subst 5094 5013 4994 5097 5099
+ 5084 1
= 5101 5039
spec 23 1 899
spec 22 17 5103
spec 5102 51 5104
subst 5086 5092 5087 5100 5105
subst 5086 5087 5078 5091 5106
s 42
= 1 5085
+ 42 0
s 5110
+ 5084 0
s 5112
= 5113 176
add0 42
law 5115
refl 5111
law 5117
subst 5114 5110 42 5116 5118
addS 42 0
law 5120
subst 5086 5111 5108 5119 5121
refl 5083
law 5123
subst 5109 5083 5108 5122 5124
= 5080 176
spec 5095 1 5096
refl 5079
law 5128
subst 5126 25 42 5127 5129
subst 5082 5108 5083 5125 5130
subst 5082 5083 5078 5107 5131
subst 5081 5079 5078 5132 5129
+ 1629 5
= 5134 1
+ 51 135
= 5136 435
refl 5006
law 5138
subst 5137 25 42 5127 5139
= 4783 4743
spec 4791 17 4792
spec 5141 1 5142
subst 5135 5006 5078 5140 5143
= 5070 13
= 234 1
= 1 1654
= 1654 1
= 1663 176
refl 5016
law 5150
subst 5149 4817 17 4819 5151
addS 17 0
law 5153
subst 5148 5016 159 5152 5154
refl 5013
law 5156
subst 5147 5013 159 5155 5157
subst 5146 5013 4994 5097 5158
refl 160
law 5160
subst 5145 159 4994 5159 5161
subst 5077 5005 5078 5144 5162
subst 5077 5078 5079 5133 5163
subst 5071 25 5 5076 5164
mp 161 5069 5165
intro 5166
mp 5068 899 5167
intro 5168
gen 5169
mp 107 899 5170
intro 5171
dne 5172
intro 5173
gen 5174
gen 5175
mp 167 5064 5176
intro 5177
= 1357 146
imp 5179 89
all 5180
imp 5181 89
= 1686 1356
imp 5183 89
all 5184
imp 5185 89
* 5 112
+ 5187 2224
+ 1356 5188
= 5189 146
spec 5184 5188 899
* 17 127
+ 5192 64
+ 1685 5193
= 5194 636
+ 350 17
= 1 5196
refl 1594
law 5198
subst 5197 1594 127 899 5199
subst 4100 127 1594 5200 4102
* 5196 5
+ 5192 5202
+ 1685 5203
* 5196 1
= 5204 5205
= 1 4744
refl 113
law 5208
subst 5207 113 17 899 5209
subst 2102 17 113 5210 2293
= 5204 1
* 112 213
+ 5187 5213
+ 1216 5214
+ 64 5215
* 1594 113
* 5196 4744
= 1 5218
= 5218 1
+ 5 213
* 5221 4125
+ 17 350
+ 5 127
* 5223 5224
= 5225 1
+ 64 5187
+ 1216 5213
+ 5227 5228
* 5 17
+ 5230 5192
* 127 350
+ 351 5232
+ 5231 5233
= 5234 1
+ 5187 5228
+ 64 5236
+ 5192 5233
+ 5230 5238
+ 5230 1
= 5239 5240
+ 351 1
+ 5192 5242
+ 5192 1
+ 351 5244
= 5243 5245
+ 5213 8
+ 5213 1
+ 5 5248
= 5247 5249
all 5250
spec 34 5187 899
spec 5251 1216 5252
spec 5246 5213 5253
refl 5237
law 5255
subst 5241 5236 5215 5254 5256
+ 5231 1
+ 5230 5244
= 5258 5259
* 17 112
+ 5261 5
+ 5262 1
+ 5261 8
= 5263 5264
all 5265
spec 23 64 899
spec 5266 5187 5267
spec 5260 5228 5268
subst 5235 5237 5216 5257 5269
* 5 4125
* 213 4125
+ 5271 5272
* 17 5224
* 350 5224
+ 5274 5275
= 5276 1
+ 5227 5272
+ 5231 5275
= 5279 5258
= 5275 1
+ 2244 1356
* 350 5
+ 5283 1685
= 5284 1
+ 1216 1356
+ 351 1685
= 5287 5242
spec 1767 112 1768
refl 5286
law 5290
subst 5288 1356 5213 5289 5291
+ 1 1685
= 5284 5293
spec 1767 1 1768
refl 5282
law 5296
subst 5294 2244 1216 5295 5297
subst 5285 5286 5228 5292 5298
* 350 8
+ 5283 1756
= 5300 5301
* 500 8
+ 1778 2225
= 5303 5304
all 5305
spec 74 213 899
spec 5306 1 5307
spec 5302 112 5308
subst 5281 5282 5228 5299 5309
refl 5278
law 5311
subst 5280 5272 5228 5310 5312
+ 1 5275
= 5276 5314
= 5274 1
+ 59 5187
+ 69 5192
+ 1 5192
= 5318 5319
* 1 17
= 70 5321
spec 66 5 899
spec 5322 1 5323
refl 5317
law 5325
subst 5320 59 64 5324 5326
* 112 8
+ 148 1135
= 5328 5329
all 5330
spec 74 5 899
spec 5331 1 5332
spec 72 112 5333
subst 5316 5317 5227 5327 5334
refl 5273
law 5336
subst 5315 5271 5227 5335 5337
subst 5277 5278 5229 5313 5338
* 5223 1
+ 70 1756
= 5340 5341
* 135 1
+ 1135 59
= 5343 5344
all 5345
spec 80 5 899
spec 5346 213 5347
spec 5342 4125 5348
subst 5226 5273 5229 5339 5349
subst 5226 5229 5216 5270 5350
* 5221 113
* 5223 4744
= 5353 5340
refl 5352
law 5355
subst 5354 113 4125 4747 5356
* 1 4744
= 5218 5358
+ 1 350
= 2155 5360
spec 15 213 899
spec 5361 5 5362
refl 5217
law 5364
subst 5359 1594 5221 5363 5365
subst 5220 5352 5222 5357 5366
subst 5220 5222 5216 5351 5367
subst 5219 5217 5216 5368 5365
+ 1216 5187
+ 64 5370
+ 5213 5371
+ 351 5192
+ 5230 5373
+ 5232 5374
= 5375 1
+ 5213 5370
+ 64 5377
+ 5232 5373
+ 5230 5379
= 5380 5240
= 5379 1
+ 5213 5187
+ 1216 5383
+ 5232 5192
+ 351 5385
= 5386 5242
+ 5232 1
+ 1 5232
= 5388 5389
spec 15 5213 899
spec 5390 5187 5391
refl 5384
law 5393
subst 5387 5383 5214 5392 5394
+ 5232 5242
+ 351 5388
= 5396 5397
* 213 500
+ 5399 8
+ 5399 1
+ 5 5401
= 5400 5402
all 5403
spec 34 5213 899
spec 5404 1216 5405
spec 5398 5187 5406
subst 5382 5384 5215 5395 5407
refl 5378
law 5409
subst 5381 5377 5215 5408 5410
+ 5232 5240
+ 5230 5388
= 5412 5413
spec 5404 64 5405
spec 5414 5370 5415
subst 5376 5378 5216 5411 5416
* 1594 1
+ 5187 5418
+ 5213 5419
+ 5232 5203
= 5421 5388
= 5203 1
+ 64 1216
+ 5187 5424
+ 5230 351
+ 5192 5426
= 5427 1
+ 5187 1216
+ 64 5429
+ 5192 351
+ 5230 5431
= 5432 5240
= 5244 5319
spec 15 5187 899
spec 5434 1216 5435
refl 5430
law 5437
subst 5433 5429 5370 5436 5438
+ 5192 5240
= 5440 5259
spec 5251 64 5252
spec 5441 1216 5442
subst 5428 5430 5371 5439 5443
= 5203 5244
= 5202 1
* 5221 1
* 5223 5
= 5448 1
+ 59 2244
+ 69 5283
= 5451 1
+ 64 2244
+ 5230 5283
= 5454 5240
refl 5453
law 5456
subst 5455 2244 1216 5295 5457
+ 1 5283
= 5451 5459
refl 5450
law 5461
subst 5460 59 64 5324 5462
subst 5452 5453 5424 5458 5463
spec 5342 1 5348
subst 5449 5450 5424 5464 5465
= 5202 64
refl 5418
law 5468
subst 5467 1594 5221 5363 5469
subst 5446 5447 5424 5466 5470
refl 5419
law 5472
subst 5445 5418 5424 5471 5473
subst 5423 5425 5371 5444 5474
refl 5420
law 5476
subst 5422 5419 5371 5475 5477
+ 1 5203
= 5204 5479
+ 1356 5419
refl 5481
law 5482
subst 5480 1356 5213 5289 5483
subst 5212 5420 5372 5478 5484
subst 5212 5372 5216 5417 5485
subst 5212 5216 5217 5369 5486
subst 5206 113 17 5211 5487
subst 5195 1594 127 5201 5488
mp 5190 5191 5489
intro 5490
mp 5186 899 5491
intro 5492
gen 5493
mp 116 899 5494
intro 5495
dne 5496
mp 5182 899 5497
intro 5498
gen 5499
mp 131 899 5500
intro 5501
dne 5502
intro 5503
intro 5504
gen 5505
gen 5506
gen 5507
gen 5508
mp 158 5178 5509
intro 5510
+ 213 112
+ 5512 1
= 5513 133
imp 5514 89
all 5515
imp 5516 89
+ 350 127
+ 5518 1
= 5519 5512
imp 5520 89
all 5521
imp 5522 89
+ 5512 8
= 5524 133
spec 5521 8 899
+ 5518 18
= 5527 4125
+ 5196 1
= 5527 5529
= 5527 1
+ 112 213
+ 5 5532
+ 1 5533
+ 1594 113
+ 5196 4744
= 1 5536
= 5536 1
+ 5221 4125
+ 5223 5224
= 5540 1
+ 1 5532
+ 5 5542
spec 5041 1 5042
spec 32 5532 5544
+ 213 4125
+ 5 5546
+ 350 5224
+ 17 5548
= 5549 25
= 5548 1
+ 1 5512
+ 5 5518
= 5553 8
spec 5361 112 5362
refl 5552
law 5556
subst 5554 5512 5532 5555 5557
+ 500 8
+ 5 1583
= 5559 5560
all 5561
spec 34 213 899
spec 5562 1 5563
spec 2157 112 5564
subst 5551 5552 5542 5558 5565
refl 5547
law 5567
subst 5550 5546 5542 5566 5568
+ 5223 1
+ 17 2155
= 5570 5571
+ 135 1
= 5573 5038
all 5574
spec 23 5 899
spec 5575 213 5576
spec 5572 4125 5577
subst 5541 5547 5543 5569 5578
subst 5541 5543 5534 5545 5579
+ 5221 113
+ 5223 4744
= 5582 5570
refl 5581
law 5584
subst 5583 113 4125 4747 5585
+ 1 4744
= 5536 5587
refl 5535
law 5589
subst 5588 1594 5221 5363 5590
subst 5538 5581 5539 5586 5591
subst 5538 5539 5534 5580 5592
subst 5537 5535 5534 5593 5590
+ 5532 13
+ 127 350
+ 5 17
+ 5596 5597
= 5598 1
+ 1 5221
+ 112 5600
+ 5 5223
+ 127 5602
= 5603 1
+ 112 5221
+ 1 5605
+ 127 5223
+ 5 5607
= 5608 8
+ 127 25
+ 17 128
= 5610 5611
spec 1574 5 1575
spec 5612 213 5613
refl 5606
law 5615
subst 5609 5605 5533 5614 5616
+ 127 8
+ 5 128
= 5618 5619
spec 1574 1 1575
spec 5620 5221 5621
subst 5604 5606 5534 5617 5622
+ 213 13
+ 112 5624
+ 350 5597
+ 127 5626
= 5627 128
= 5626 1
+ 1 1594
+ 5 5196
= 5631 8
refl 5630
law 5633
subst 5632 1594 5221 5363 5634
spec 2157 5 5564
subst 5629 5630 5600 5635 5636
refl 5625
law 5638
subst 5628 5624 5600 5637 5639
+ 5596 1
+ 127 2155
= 5641 5642
spec 1597 213 1598
spec 5643 13 5644
subst 5599 5625 5601 5640 5645
subst 5599 5601 5534 5623 5646
+ 5532 8
+ 5596 18
= 5649 5641
refl 5648
law 5651
subst 5650 8 13 5001 5652
+ 1 18
= 5527 5654
refl 5524
law 5656
subst 5655 5512 5532 5555 5657
subst 5531 5648 5595 5653 5658
subst 5531 5595 5534 5647 5659
subst 5531 5534 5535 5594 5660
subst 5530 113 17 5211 5661
subst 5528 1594 127 5201 5662
mp 5525 5526 5663
intro 5664
mp 5523 899 5665
intro 5666
gen 5667
mp 116 899 5668
intro 5669
dne 5670
mp 5517 899 5671
intro 5672
gen 5673
mp 131 899 5674
intro 5675
dne 5676
intro 5677
intro 5678
gen 5679
gen 5680
gen 5681
gen 5682
mp 145 5511 5683
intro 5684
= 128 17
imp 5686 89
all 5687
imp 5688 89
= 717 112
imp 5690 89
all 5691
imp 5692 89
= 5618 17
spec 5691 8 899
+ 213 18
= 5696 1
= 5696 13
= 1 127
+ 213 17
= 1 5700
refl 4744
law 5702
subst 5701 4744 112 899 5703
refl 112
law 5705
subst 5699 112 4744 5704 5706
+ 1 5224
+ 4744 1
+ 5700 5
= 1 5710
= 5710 1
+ 5224 1
+ 17 213
+ 5714 5
= 5715 1
+ 5 1655
spec 32 127 5544
+ 17 1594
= 5719 25
= 717 4129
spec 15 127 899
spec 5721 1 5722
refl 5619
law 5724
subst 5720 128 1655 5723 5725
+ 5714 1
+ 17 717
= 5727 5728
spec 5575 127 5576
spec 5729 1 5730
subst 5716 5619 5717 5726 5731
subst 5716 5717 5708 5718 5732
= 5710 13
spec 5721 5 5722
refl 5709
law 5736
subst 5734 4744 5224 5735 5737
subst 5712 5713 5708 5733 5738
subst 5711 5709 5708 5739 5737
+ 127 13
+ 213 5597
= 5742 1
+ 5 5700
= 5744 8
refl 5587
law 5746
subst 5745 4744 5224 5735 5747
spec 2158 1 2159
spec 1573 5 5749
subst 5743 5587 5708 5748 5750
= 5696 717
refl 5618
law 5753
subst 5752 8 13 5001 5754
subst 5697 5741 5708 5751 5755
subst 5697 5708 5709 5740 5756
subst 5698 4744 112 5707 5757
subst 5697 113 17 5211 5758
mp 5694 5695 5759
intro 5760
mp 5693 899 5761
intro 5762
gen 5763
mp 116 899 5764
intro 5765
dne 5766
mp 5689 899 5767
intro 5768
gen 5769
mp 116 899 5770
intro 5771
dne 5772
intro 5773
intro 5774
gen 5775
gen 5776
gen 5777
mp 126 5685 5778
intro 5779
= 4763 1
spec 106 0 899
= 4817 1
subst 5783 5 1 899 4987
mp 5781 5782 5784
intro 5785
intro 5786
gen 5787
gen 5788
mp 111 5780 5789
intro 5790
= 4755 176
spec 100 51 899
= 1 6
subst 5794 176 435 4777 4956
subst 4760 435 176 5795 4757
mp 5792 5793 5796
intro 5797
gen 5798
mp 103 5791 5799
intro 5800
spec 95 1 899
spec 3 1 899
mp 3 5802 5803
intro 5804
gen 5805
mp 98 5801 5806
intro 5807
= 4761 1
spec 90 0 899
mp 5809 5810 4767
intro 5811
gen 5812
mp 93 5808 5813
intro 5814
* 69 176
* 5 176
* 17 5817
= 5816 5818
imp 84 5819
all 5820
* 59 0
* 1 0
* 5 5823
= 5822 5824
ind 84
* 69 0
= 5827 1
= 0 1
* 5 0
* 17 0
= 5831 70
= 1 5830
mul0 1
law 5834
refl 5823
law 5836
subst 5833 5823 0 5835 5837
refl 5830
law 5839
subst 5832 0 5823 5838 5840
= 1 5831
mul0 5
law 5843
subst 5842 5830 0 5844 5840
subst 5829 5830 5824 5841 5845
mul0 59
law 5847
subst 5828 0 5824 5846 5848
mp 5825 5826 5849
* 878 6
= 5851 1
+ 82 69
* 878 5
+ 5854 878
= 5855 1
+ 83 69
* 112 69
+ 5858 878
= 5859 1
+ 59 5
* 17 5861
+ 69 17
* 112 5863
= 5864 1135
* 17 6
= 1 5866
mulS 5 1
law 5868
refl 5817
law 5870
subst 5867 5817 5861 5869 5871
refl 5862
law 5873
subst 5865 5861 5817 5872 5874
= 1 5864
+ 69 1
* 112 5877
+ 5858 1135
= 5878 5879
* 127 8
* 127 5
+ 5882 2224
= 5881 5883
all 5884
spec 74 17 899
spec 5885 59 5886
spec 5880 5 5887
subst 5876 5862 5857 5888 5874
subst 5860 5862 5818 5875 5889
+ 1 878
= 5855 5891
refl 5853
law 5893
subst 5892 82 83 899 5894
subst 5856 5857 5818 5890 5895
mulS 69 1
law 5897
subst 5852 5853 5818 5896 5898
intro 5899
gen 5900
mp 5821 5850 5901
gen 5902
gen 5903
mp 87 5815 5904
intro 5905
+ 112 17
* 5907 5
= 5908 1
* 1 18
* 5 5907
= 5911 1
+ 5321 64
+ 5187 5230
= 5914 1
+ 70 64
+ 148 5230
+ 148 1
= 5917 5918
spec 66 1 899
spec 65 5 5920
refl 5916
law 5922
subst 5919 64 59 5921 5923
+ 1 5230
= 5914 5925
spec 65 17 5920
refl 5913
law 5928
subst 5926 5321 70 5927 5929
subst 5915 5916 77 5924 5930
* 5 113
+ 5187 59
= 5932 5933
spec 73 17 2126
spec 5934 5 5935
subst 5912 5913 77 5931 5936
* 5907 1
* 1 5907
= 5938 5939
spec 66 18 899
spec 5940 1 5941
subst 5909 5910 77 5937 5942
gen 5943
gen 5944
gen 5945
mp 81 5906 5946
intro 5947
* 17 4967
* 17 176
+ 69 5950
= 5949 5951
imp 72 5952
all 5953
* 5 4761
+ 59 5830
= 5955 5956
ind 72
* 17 4763
= 5959 1
+ 59 0
+ 69 0
= 5962 5877
refl 5961
law 5964
subst 5963 0 5830 5845 5965
= 1 5962
add0 59
law 5968
subst 5967 5961 59 5969 5965
subst 890 5961 5956 5966 5970
= 5959 70
refl 5955
law 5973
subst 5972 4761 1 4767 5974
subst 5960 59 5956 5971 5975
mp 5957 5958 5976
* 112 4981
= 5978 1
* 17 9
s 18
* 112 5981
= 5982 1
+ 68 17
* 112 18
+ 5985 112
= 5986 1
+ 71 17
+ 878 148
+ 5989 112
= 5990 1
+ 70 17
+ 69 5992
+ 148 112
+ 878 5994
= 5995 879
* 112 6
= 1 5997
mulS 17 1
law 5999
refl 5950
law 6001
subst 5998 5950 5992 6000 6002
refl 5993
law 6004
subst 5996 5992 5950 6003 6005
+ 5989 1
+ 878 5918
= 6007 6008
+ 892 5
+ 6010 1
+ 892 8
= 6011 6012
all 6013
spec 23 69 899
spec 6014 70 6015
spec 6009 17 6016
subst 5991 5993 5951 6006 6017
= 5986 4125
refl 5984
law 6020
subst 6019 68 71 899 6021
subst 5987 5988 5951 6018 6022
mulS 17 8
law 6024
subst 5983 5984 5951 6023 6025
= 5978 1135
addS 5 1
law 6028
refl 5949
law 6030
subst 6027 4967 9 6029 6031
subst 5979 5980 5951 6026 6032
intro 6033
gen 6034
mp 5954 5977 6035
gen 6036
gen 6037
mp 75 5948 6038
intro 6039
= 5817 3405
imp 65 6041
all 6042
= 5823 48
ind 65
= 5830 1
* 0 5
= 1 6047
spec 49 1 899
refl 48
law 6050
subst 6048 48 0 6049 6051
subst 6046 0 48 6052 5835
mp 6044 6045 6053
= 5866 1
= 5863 1
+ 64 5
* 6 17
= 1 6058
spec 62 1 899
spec 61 5 6060
refl 3405
law 6062
subst 6059 3405 6057 6061 6063
= 5863 42
refl 5861
law 6066
subst 6065 59 64 899 6067
subst 6056 6057 3405 6064 6068
subst 6055 5861 3405 6069 5869
intro 6070
gen 6071
mp 6043 6054 6072
gen 6073
mp 67 6040 6074
intro 6075
* 6 176
+ 5817 176
= 6077 6078
imp 61 6079
all 6080
+ 5823 0
= 3564 6082
ind 61
= 3568 1
+ 5830 0
= 1 6086
add0 5823
law 6088
refl 6082
law 6090
subst 6087 6082 5823 6089 6091
subst 5829 5823 6082 6092 5838
subst 6085 0 6082 6093 3572
mp 6083 6084 6094
* 159 6
= 6096 1
+ 403 159
= 6098 1
+ 60 6
+ 69 5
+ 6101 159
= 6102 1
+ 60 5
s 6104
+ 6101 17
s 6106
= 6107 1
+ 5861 1
s 6109
+ 5863 5
s 6111
= 6112 1
+ 5861 176
+ 5863 6
= 6115 4969
refl 6114
law 6117
subst 6116 5861 5817 5872 6118
= 1 6115
addS 5861 1
law 6121
subst 6120 6114 6110 6122 6118
subst 6113 6114 6078 6119 6123
= 6107 176
+ 6101 1
+ 5877 5
= 6126 6127
+ 878 5
+ 6129 1
+ 879 5
= 6130 6131
all 6132
spec 29 59 899
spec 6133 1 6134
spec 6128 5 6135
refl 6105
law 6137
subst 6125 6104 6109 6136 6138
subst 6108 6110 6078 6124 6139
addS 60 5
law 6141
subst 6103 6105 6078 6140 6142
= 6098 4973
subst 6144 58 60 899 3714
subst 6099 6100 6078 6143 6145
mulS 6 1
law 6147
subst 6097 3712 6078 6146 6148
intro 6149
gen 6150
mp 6081 6095 6151
gen 6152
mp 63 6076 6153
intro 6154
* 51 176
= 6156 176
imp 56 6157
all 6158
* 51 0
= 6160 0
ind 56
mul0 51
law 6163
mp 6161 6162 6164
* 51 6
= 6166 1
+ 55 51
+ 331 51
= 6169 1
+ 55 0
s 6171
+ 331 0
s 6173
= 6174 1
s 55
= 332 176
refl 6176
law 6178
subst 6177 55 1 899 6179
= 6174 176
add0 55
law 6182
refl 6172
law 6184
subst 6181 6171 55 6183 6185
subst 6175 6176 176 6180 6186
addS 55 0
law 6188
subst 6170 6172 176 6187 6189
mulS 51 1
law 6191
subst 6167 6168 176 6190 6192
intro 6193
gen 6194
mp 6159 6165 6195
mp 57 6155 6196
intro 6197
= 2116 1
+ 5823 1
+ 5830 5
= 6201 1
= 6201 13
refl 6200
law 6204
subst 6203 5823 0 5835 6205
subst 6202 2 1 5803 6206
mulS 1 0
law 6208
subst 6199 6200 1 6207 6209
gen 6210
mp 54 6198 6211
intro 6212
* 0 176
= 6214 0
imp 49 6215
all 6216
* 0 0
= 6218 0
ind 49
mul0 0
law 6221
mp 6219 6220 6222
* 0 6
= 6224 1
+ 48 0
+ 6047 0
= 6227 1
add0 48
law 6229
subst 6228 48 0 899 6230
mulS 0 1
law 6232
subst 6225 6226 0 6231 6233
intro 6234
gen 6235
mp 6217 6223 6236
mp 50 6213 6237
intro 6238
= 113 25
imp 6240 3108
= 128 8
= 127 5
imp 6242 6243
all 6244
spec 40 17 899
spec 6245 5 6246
spec 6241 1 6247
= 135 1
= 5084 1
spec 14 5 4756
subst 6250 13 8 6251 899
subst 6249 42 8 6252 5127
mp 36 6248 6253
intro 6254
gen 6255
gen 6256
gen 6257
mp 47 6239 6258
intro 6259
+ 17 176
= 6261 4967
imp 6262 37
imp 38 6263
all 6264
= 4763 4761
imp 6266 104
ind 38
subst 5783 4761 1 4767 899
subst 2976 4763 1 6269 4990
intro 6270
mp 6267 6268 6271
= 5079 9
inj 25 8
law 6274
+ 112 6
= 6276 1
subst 6277 4967 9 6029 899
= 1 6276
addS 17 1
law 6280
refl 6261
law 6282
subst 6279 6261 5079 6281 6283
subst 5082 6261 9 6278 6284
mp 6273 6275 6285
mp 36 899 6286
intro 6287
intro 6288
gen 6289
mp 6265 6272 6290
gen 6291
gen 6292
mp 41 6260 6293
intro 6294
+ 112 18
= 6296 1
+ 5907 5
= 6298 1
+ 5597 1
+ 17 112
+ 6301 1
+ 17 113
= 6302 6303
spec 5575 17 5576
spec 6304 1 6305
= 6298 13
spec 5095 5 5096
refl 19
law 6309
subst 6307 18 5597 6308 6310
subst 6299 6300 31 6306 6311
= 1 6298
+ 5907 1
+ 112 25
= 6314 6315
= 5709 5618
all 6317
spec 23 17 899
spec 6318 5 6319
spec 6316 1 6320
subst 6313 19 20 6321 6310
subst 6297 19 31 6312 6322
gen 6323
gen 6324
gen 6325
mp 35 6295 6326
intro 6327
+ 17 13
+ 135 17
= 1 6330
spec 6318 1 6319
spec 5574 5 6332
refl 26
law 6334
subst 6331 26 6329 6333 6335
= 6296 113
refl 20
law 6338
subst 6337 8 13 5001 6339
subst 6297 6329 26 6336 6340
subst 6299 20 26 6341 6321
gen 6342
gen 6343
gen 6344
mp 30 6328 6345
intro 6346
+ 18 176
+ 17 4967
= 6348 6349
imp 21 6350
all 6351
+ 8 0
+ 5 4761
= 6353 6354
ind 21
+ 18 0
= 6357 1
= 18 25
= 1 4763
refl 4761
law 6361
subst 6360 4761 1 4767 6362
refl 8
law 6364
subst 6359 1 4761 6363 6365
add0 8
law 6367
subst 6358 8 6354 6366 6368
mp 6355 6356 6369
+ 5907 6
= 6371 1
s 19
s 6298
= 6374 1
s 20
s 6296
= 6377 1
+ 17 9
+ 112 5981
= 6380 113
= 1 4981
subst 6382 4967 9 6029 5048
refl 6379
law 6384
subst 6381 9 4967 6383 6385
= 1 6380
addS 17 8
law 6388
subst 6387 6379 6376 6389 6385
subst 6378 6379 6349 6386 6390
= 6374 176
refl 6373
law 6393
subst 6392 19 20 899 6394
subst 6375 6376 6349 6391 6395
addS 18 1
law 6397
subst 6372 6373 6349 6396 6398
intro 6399
gen 6400
mp 6352 6370 6401
gen 6402
gen 6403
mp 24 6347 6404
intro 6405
+ 176 5
= 4967 6407
imp 14 6408
all 6409
= 4761 2
ind 14
+ 0 5
= 1 6413
refl 2
law 6415
subst 6414 2 1 5803 6416
subst 5781 1 2 6417 4767
mp 6411 6412 6418
= 5981 1
s 13
+ 6 17
= 1 6422
spec 11 1 899
spec 10 5 6424
refl 6407
law 6426
subst 6423 6407 6421 6425 6427
= 5981 176
refl 9
law 6430
subst 6429 8 13 899 6431
subst 6420 6421 6407 6428 6432
subst 4982 9 6407 6433 6029
intro 6434
gen 6435
mp 6410 6419 6436
gen 6437
mp 16 6406 6438
intro 6439
+ 6 176
s 4967
= 6441 6442
imp 10 6443
all 6444
+ 176 0
= 6446 4762
ind 10
+ 6 0
= 6449 1
subst 4931 1 4761 6363 4956
add0 176
law 6452
subst 6450 176 4762 6451 6453
mp 6447 6448 6454
+ 159 6
= 6456 1
s 7
s 4983
= 6459 1
s 9
s 5981
= 6462 176
refl 6461
law 6464
subst 6463 9 4967 6383 6465
= 6459 176
refl 6458
law 6468
subst 6467 7 9 899 6469
subst 6460 6461 6442 6466 6470
addS 6 1
law 6472
subst 6457 6458 6442 6471 6473
intro 6474
gen 6475
mp 6445 6455 6476
gen 6477
mp 12 6440 6478
intro 6479
+ 0 176
= 6481 176
imp 3 6482
all 6483
+ 0 0
= 6485 0
ind 3
add0 0
law 6488
mp 6486 6487 6489
+ 0 6
= 6491 1
s 2
s 6413
= 6494 176
refl 6493
law 6496
subst 6495 2 1 899 6497
addS 0 1
law 6499
subst 6492 6493 176 6498 6500
intro 6501
gen 6502
mp 6484 6490 6503
mp 4 6480 6504"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 8 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n0 + n3)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n0 + n3)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n0 + n3)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (Nat.succ n0)) → False)) → False) → ((∀ n6 : Nat, ((((n2 * n4) + n6) = n5) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n0 + n3))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n0 + n3)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n0 + n3)) * n7))) + n5)))))))) → ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ n0))) → (∃ n6 : Nat, (((n2 * n4) + n6) = n5)))))))))))) :=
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
