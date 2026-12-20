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
v n6
+ 188 32
+ 189 3
= 190 74
imp 191 9
all 192
imp 193 9
+ 5 3
* 39 13
= 195 196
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
+ 350 112
+ 717 1
= 718 213
imp 719 89
all 720
imp 721 89
= 8 146
imp 723 89
all 724
imp 725 89
imp 722 726
imp 716 727
imp 678 728
all 729
all 730
s 500
= 160 732
imp 733 89
all 734
imp 735 89
imp 736 664
all 737
all 738
s 214
* 740 5
s 741
= 212 742
imp 743 89
all 744
imp 745 89
* 1 742
+ 747 127
= 17 748
imp 749 89
all 750
imp 751 89
imp 752 89
imp 746 753
imp 754 89
imp 755 89
imp 739 756
imp 757 89
imp 758 89
imp 345 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 764 89
all 765
imp 766 89
+ 679 732
= 160 768
imp 769 89
all 770
imp 771 89
imp 772 418
all 773
all 774
+ 605 214
s 776
* 777 5
s 778
= 374 779
imp 780 89
all 781
imp 782 89
* 1 779
+ 784 112
= 17 785
imp 786 89
all 787
imp 788 89
imp 789 89
imp 783 790
imp 791 89
imp 792 89
imp 775 793
imp 794 89
imp 795 89
imp 345 796
imp 797 89
imp 798 89
all 799
imp 800 89
imp 801 89
all 802
imp 803 89
+ 350 234
+ 805 1
= 806 213
imp 807 89
all 808
imp 809 89
imp 810 726
imp 804 811
imp 767 812
all 813
all 814
imp 731 815
all 816
imp 349 621
all 818
all 819
= 212 332
imp 821 89
all 822
imp 823 89
+ 337 127
= 17 825
imp 826 89
all 827
imp 828 89
imp 829 89
imp 824 830
imp 831 89
imp 832 89
imp 820 833
imp 834 89
imp 835 89
imp 345 836
imp 837 89
imp 838 89
all 839
imp 840 89
imp 841 89
all 842
imp 843 89
+ 648 0
= 160 845
imp 846 89
all 847
imp 848 89
imp 849 418
all 850
all 851
+ 500 0
s 853
* 854 5
s 855
= 374 856
imp 857 89
all 858
imp 859 89
* 1 856
+ 861 112
= 17 862
imp 863 89
all 864
imp 865 89
imp 866 89
imp 860 867
imp 868 89
imp 869 89
imp 852 870
imp 871 89
imp 872 89
imp 345 873
imp 874 89
imp 875 89
all 876
imp 877 89
imp 878 89
all 879
imp 880 89
+ 213 0
+ 882 1
= 883 127
imp 884 89
all 885
imp 886 89
* 112 17
= 8 888
imp 889 89
all 890
imp 891 89
imp 887 892
imp 881 893
imp 844 894
all 895
all 896
ind 731
= 1 69
hyp
spec 110 1 900
spec 109 69 901
= 1 888
= 888 1
* 17 51
* 112 51
= 906 1
= 160 648
imp 908 89
all 909
imp 910 89
imp 911 418
all 912
all 913
* 732 5
s 915
= 374 916
imp 917 89
all 918
imp 919 89
* 1 916
+ 921 112
= 17 922
imp 923 89
all 924
imp 925 89
imp 926 89
imp 920 927
imp 928 89
imp 929 89
imp 914 930
imp 931 89
imp 932 89
imp 345 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 938 89
all 939
imp 940 89
+ 214 1
= 942 916
imp 943 89
all 944
imp 945 89
+ 921 213
= 17 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 946 952
imp 953 89
imp 954 89
imp 914 955
imp 956 89
imp 957 89
imp 345 958
imp 959 89
imp 960 89
all 961
imp 962 89
imp 963 89
all 964
imp 965 89
= 160 679
imp 967 89
all 968
imp 969 89
imp 970 418
all 971
all 972
+ 464 1
s 605
* 975 5
s 976
= 974 977
imp 978 89
all 979
imp 980 89
* 1 977
+ 982 350
= 17 983
imp 984 89
all 985
imp 986 89
imp 987 89
imp 981 988
imp 989 89
imp 990 89
imp 973 991
imp 992 89
imp 993 89
imp 345 994
imp 995 89
imp 996 89
all 997
imp 998 89
imp 999 89
all 1000
imp 1001 89
= 374 977
imp 1003 89
all 1004
imp 1005 89
+ 982 112
= 17 1007
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 1006 1012
imp 1013 89
imp 1014 89
imp 973 1015
imp 1016 89
imp 1017 89
imp 345 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
= 112 1
imp 1026 1027
imp 1002 1028
v n11
= 160 1030
imp 1031 89
all 1032
imp 1033 89
imp 1034 418
all 1035
all 1036
s 648
* 1038 5
s 1039
= 212 1040
imp 1041 89
all 1042
imp 1043 89
* 1 1040
+ 1045 127
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1044 1051
imp 1052 89
imp 1053 89
imp 1037 1054
imp 1055 89
imp 1056 89
imp 345 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
= 374 1040
imp 1066 89
all 1067
imp 1068 89
+ 1045 112
= 17 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1069 1075
imp 1076 89
imp 1077 89
imp 1037 1078
imp 1079 89
imp 1080 89
imp 345 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 104
imp 1065 1090
all 1091
spec 573 127 900
spec 1092 17 1093
spec 1029 1 1094
mp 966 1095 900
= 160 213
imp 1097 89
all 1098
imp 1099 89
imp 1100 418
all 1101
all 1102
* 234 5
s 1104
= 212 1105
imp 1106 89
all 1107
imp 1108 89
* 1 1105
+ 1110 127
= 17 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 1109 1116
imp 1117 89
imp 1118 89
imp 1103 1119
imp 1120 89
imp 1121 89
imp 345 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
+ 127 0
add0 127
law 1132
subst 1130 1131 127 1133 900
mp 941 1096 1134
spec 53 17 900
subst 907 17 1 1135 1136
* 112 1
= 888 1138
imp 349 664
all 1140
all 1141
imp 1142 387
imp 1143 89
imp 1144 89
imp 345 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 399
spec 401 112 900
spec 1154 5 1155
mp 844 1156 900
refl 69
law 1158
subst 1139 5 51 1157 1159
subst 904 905 1 1137 1160
subst 903 69 1 1161 1159
mp 899 902 1162
intro 1163
intro 1164
intro 1165
gen 1166
gen 1167
mp 897 898 1168
= 160 605
imp 1170 89
all 1171
imp 1172 89
* 5 679
s 1174
+ 1175 1
= 1176 356
imp 1177 89
all 1178
imp 1179 89
+ 361 1174
= 127 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1180 1186
imp 1187 89
imp 280 1188
imp 1173 1189
all 1190
all 1191
* 464 5
s 1193
= 374 1194
imp 1195 89
all 1196
imp 1197 89
* 1 1194
+ 1199 112
= 17 1200
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
imp 1198 1205
imp 1206 89
imp 1207 89
imp 1192 1208
imp 1209 89
imp 1210 89
imp 345 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
* 1 213
= 17 1220
imp 1221 89
imp 1219 1222
imp 1223 89
imp 1224 89
all 1225
= 160 975
imp 1227 89
all 1228
imp 1229 89
imp 1230 1189
all 1231
all 1232
s 464
* 1234 5
s 1235
= 374 1236
imp 1237 89
all 1238
imp 1239 89
* 1 1236
+ 1241 112
= 17 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1240 1247
imp 1248 89
imp 1249 89
imp 1233 1250
imp 1251 89
imp 1252 89
imp 345 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
* 5 1030
s 1262
+ 1263 1
= 1264 356
imp 1265 89
all 1266
imp 1267 89
+ 361 1262
= 127 1269
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
imp 1268 1274
imp 1275 89
imp 280 1276
imp 911 1277
all 1278
all 1279
imp 1280 930
imp 1281 89
imp 1282 89
imp 345 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
* 1 350
= 5 1292
imp 1293 89
imp 1291 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1261 1299
imp 468 1277
all 1301
all 1302
imp 1303 488
imp 1304 89
imp 1305 89
imp 345 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
v n12
* 5 1315
s 1316
+ 1317 1
= 1318 356
imp 1319 89
all 1320
imp 1321 89
+ 361 1316
= 127 1323
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
imp 1322 1328
imp 1329 89
imp 280 1330
imp 504 1331
all 1332
all 1333
imp 1334 523
imp 1335 89
imp 1336 89
imp 345 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
* 1 500
= 5 1346
imp 1347 89
imp 1345 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1314 1353
all 1354
spec 646 127 900
spec 1355 17 1356
spec 1300 5 1357
mp 767 1358 900
* 213 112
= 25 1360
imp 1361 89
all 1362
imp 1363 89
+ 1315 648
= 160 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 418
all 1370
all 1371
s 680
* 1373 5
s 1374
= 374 1375
imp 1376 89
all 1377
imp 1378 89
* 1 1375
+ 1380 112
= 17 1381
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 1379 1386
imp 1387 89
imp 1388 89
imp 1372 1389
imp 1390 89
imp 1391 89
imp 345 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
+ 500 127
s 1401
* 1402 1
= 17 1403
imp 1404 89
imp 1400 1405
imp 1406 89
imp 1407 89
all 1408
+ 1030 605
s 1410
= 160 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 418
all 1416
all 1417
+ 648 350
s 1419
s 1420
* 1421 5
s 1422
= 212 1423
imp 1424 89
all 1425
imp 1426 89
* 1 1423
+ 1428 127
= 17 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
imp 1427 1434
imp 1435 89
imp 1436 89
imp 1418 1437
imp 1438 89
imp 1439 89
imp 345 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
s 1365
= 160 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 418
all 1454
all 1455
s 1373
* 1457 5
s 1458
= 374 1459
imp 1460 89
all 1461
imp 1462 89
* 1 1459
+ 1464 112
= 17 1465
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 1463 1470
imp 1471 89
imp 1472 89
imp 1456 1473
imp 1474 89
imp 1475 89
imp 345 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
v n13
+ 1485 679
= 160 1486
imp 1487 89
all 1488
imp 1489 89
imp 1490 418
all 1491
all 1492
* 1411 5
s 1494
= 374 1495
imp 1496 89
all 1497
imp 1498 89
* 1 1495
+ 1500 112
= 17 1501
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1499 1506
imp 1507 89
imp 1508 89
imp 1493 1509
imp 1510 89
imp 1511 89
imp 345 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
* 689 1
= 5 1521
imp 1522 89
imp 1520 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1484 1528
spec 544 717 900
spec 1529 5 1530
= 942 1105
imp 1532 89
all 1533
imp 1534 89
+ 1110 213
= 17 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
imp 1535 1541
imp 1542 89
imp 1543 89
imp 1103 1544
imp 1545 89
imp 1546 89
imp 345 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
s 717
+ 500 211
= 1557 1
+ 112 350
+ 51 1559
= 1 1402
= 1402 1
+ 1559 51
+ 127 500
+ 1564 51
= 1565 1
+ 51 350
+ 112 1567
+ 127 435
+ 51 128
= 1569 1570
+ 213 8
+ 213 1
+ 5 1573
= 1572 1574
all 1575
spec 34 112 900
spec 1576 51 1577
spec 1571 350 1578
+ 350 51
+ 112 1580
+ 500 51
+ 127 1582
= 1583 128
+ 500 1
+ 1 500
= 1585 1586
spec 15 350 900
spec 1587 51 1588
refl 1581
law 1590
subst 1584 1580 1567 1589 1591
+ 1564 1
+ 127 1585
= 1593 1594
+ 213 5
+ 1596 1
= 1597 1572
all 1598
spec 23 112 900
spec 1599 350 1600
spec 1595 51 1601
subst 1566 1581 1568 1592 1602
subst 1566 1568 1560 1579 1603
s 1559
= 1 1565
+ 1559 0
s 1607
+ 1564 0
s 1609
= 1610 176
add0 1559
law 1612
refl 1608
law 1614
subst 1611 1607 1559 1613 1615
addS 1559 0
law 1617
subst 1566 1608 1605 1616 1618
refl 1563
law 1620
subst 1606 1563 1605 1619 1621
= 1402 176
spec 1587 112 1588
refl 1556
law 1625
subst 1623 717 1559 1624 1626
subst 1562 1605 1563 1622 1627
subst 1562 1563 1560 1604 1628
subst 1561 1556 1560 1629 1626
+ 51 112
+ 350 1631
+ 51 127
+ 500 1633
= 1634 1
+ 51 717
+ 51 1401
= 1637 435
refl 1636
law 1639
subst 1638 717 1559 1624 1640
+ 500 435
+ 51 1585
= 1642 1643
+ 605 8
+ 605 1
+ 5 1646
= 1645 1647
all 1648
spec 34 350 900
spec 1649 51 1650
spec 1644 112 1651
subst 1635 1636 1560 1641 1652
= 1557 1585
= 211 1
+ 112 51
+ 1 127
= 128 1657
spec 15 112 900
spec 1658 51 1659
+ 127 51
= 1 1661
= 1661 1
+ 112 0
s 1664
s 1131
= 1666 176
add0 112
law 1668
refl 1665
law 1670
subst 1667 1664 112 1669 1671
addS 112 0
law 1673
subst 1663 1665 234 1672 1674
refl 1656
law 1676
subst 1662 1656 234 1675 1677
subst 1655 1656 1631 1660 1678
refl 805
law 1680
subst 1654 234 1631 1679 1681
subst 1558 1632 1560 1653 1682
subst 1558 1560 1556 1630 1683
subst 1555 805 1556 1684 900
mp 1448 1531 1685
* 350 127
= 113 1687
imp 1688 89
all 1689
imp 1690 89
* 5 689
+ 1692 1
= 1693 1687
imp 1694 89
all 1695
imp 1696 89
= 113 1692
imp 1698 89
all 1699
imp 1700 89
* 17 1420
= 128 1702
imp 1703 89
all 1704
imp 1705 89
+ 1702 1
= 1707 5
imp 1708 89
all 1709
imp 1710 89
= 128 5
imp 1712 89
all 1713
imp 1714 89
imp 1711 1715
imp 1706 1716
= 1573 17
imp 1718 89
all 1719
imp 1720 89
= 1573 5
imp 1722 89
all 1723
imp 1724 89
imp 108 1725
imp 1721 1726
all 1727
* 1 1402
spec 125 17 900
spec 1728 1729 1730
spec 1717 1360 1731
= 17 1729
imp 1027 1715
spec 110 17 900
spec 1734 1729 1735
= 690 1
* 1 127
+ 1738 1346
+ 1 1739
= 1 1692
= 1692 1
+ 51 1564
* 1 1743
+ 213 605
+ 51 1745
* 5 1746
= 1747 1
* 1 1564
+ 52 1749
* 5 51
* 5 1745
+ 1751 1752
= 1753 1
+ 1 1749
+ 5 1752
= 1756 8
* 5 1573
* 5 213
+ 1759 59
= 1758 1760
spec 74 1 900
spec 73 127 1762
spec 1761 500 1763
refl 1755
law 1765
subst 1757 1749 1739 1764 1766
+ 1 1752
= 1753 1768
spec 53 1 900
refl 1750
law 1771
subst 1769 52 1 1770 1772
subst 1754 1755 1740 1767 1773
* 5 435
+ 1751 59
= 1775 1776
spec 73 51 1762
spec 1777 1564 1778
subst 1748 1750 1740 1774 1779
= 1692 59
= 689 1
+ 1745 51
= 1783 1
+ 51 500
+ 127 1785
+ 213 435
+ 51 1573
= 1787 1788
+ 350 8
+ 350 1
+ 5 1791
= 1790 1792
all 1793
spec 34 127 900
spec 1794 51 1795
spec 1789 500 1796
+ 605 51
+ 213 1798
= 1799 1573
+ 1 605
= 1646 1801
spec 15 500 900
spec 1802 51 1803
refl 1583
law 1805
subst 1800 1582 1785 1804 1806
+ 1745 1
+ 213 1646
= 1808 1809
+ 350 5
+ 1811 1
= 1812 1790
all 1813
spec 23 127 900
spec 1814 500 1815
spec 1810 51 1816
subst 1784 1583 1786 1807 1817
subst 1784 1786 1743 1797 1818
s 1564
= 1 1783
+ 1745 0
s 1822
= 1823 176
add0 1564
law 1825
refl 1610
law 1827
subst 1824 1609 1564 1826 1828
addS 1564 0
law 1830
subst 1784 1610 1820 1829 1831
refl 1565
law 1833
subst 1821 1565 1820 1832 1834
= 689 176
spec 1802 127 1803
refl 1402
law 1838
subst 1836 1401 1564 1837 1839
subst 1782 1820 1565 1835 1840
subst 1782 1565 1743 1819 1841
refl 1729
law 1843
subst 1781 1402 1743 1842 1844
subst 1742 1744 1740 1780 1845
subst 1741 1729 1740 1846 1844
* 1743 1
* 1746 5
= 1849 1
* 1564 1
+ 55 1851
* 1745 5
+ 331 1853
= 1854 1
+ 1 1851
+ 5 1853
= 1857 8
= 1853 1
* 127 1
* 500 1
+ 1860 1861
* 213 5
* 605 5
+ 1863 1864
= 1865 1
+ 1738 1861
+ 1759 1864
+ 1759 1
= 1868 1869
* 605 1
* 1 605
= 1871 1872
spec 66 500 900
spec 1873 1 1874
refl 1867
law 1876
subst 1870 1861 1346 1875 1877
+ 1 1864
= 1865 1879
* 213 1
= 1881 1220
spec 66 127 900
spec 1882 1 1883
refl 1862
law 1885
subst 1880 1860 1738 1884 1886
subst 1866 1867 1739 1878 1887
* 1745 1
+ 1881 1871
= 1889 1890
* 1811 1
* 350 1
+ 1893 59
= 1892 1894
all 1895
spec 80 127 900
spec 1896 500 1897
spec 1891 1 1898
subst 1859 1862 1739 1888 1899
refl 1856
law 1901
subst 1858 1851 1739 1900 1902
+ 1 1853
= 1854 1904
spec 56 1 900
refl 1852
law 1907
subst 1905 55 1 1906 1908
subst 1855 1856 1740 1903 1909
* 1746 1
+ 55 1889
= 1911 1912
+ 51 5
* 1914 1
+ 55 59
= 1915 1916
all 1917
spec 80 51 900
spec 1918 1564 1919
spec 1913 1 1920
subst 1850 1852 1740 1910 1921
= 690 64
refl 1403
law 1924
subst 1923 1402 1743 1842 1925
subst 1737 1848 1740 1922 1926
subst 1737 1740 1729 1847 1927
subst 1027 1403 1729 1928 900
mp 1733 1736 1929
mp 1701 1732 1930
* 350 17
* 1932 500
+ 1933 1
= 1934 1687
imp 1935 89
all 1936
imp 1937 89
= 1693 1933
imp 1939 89
all 1940
imp 1941 89
* 500 112
* 1943 605
= 1707 1944
imp 1945 89
all 1946
imp 1947 89
+ 1944 1
= 1949 5
imp 1950 89
all 1951
imp 1952 89
imp 1953 1711
imp 1948 1954
* 112 1373
+ 1956 1
= 1957 17
imp 1958 89
all 1959
imp 1960 89
= 1957 5
imp 1962 89
all 1963
imp 1964 89
imp 108 1965
imp 1961 1966
all 1967
* 1863 350
spec 125 1729 900
spec 1968 1969 1970
spec 1955 1360 1971
+ 689 1
= 1973 500
imp 1974 89
all 1975
imp 1976 89
= 8 1932
imp 1978 89
all 1979
imp 1980 89
= 25 1943
imp 1982 89
all 1983
imp 1984 89
+ 1420 1
= 1986 5
imp 1987 89
all 1988
imp 1989 89
* 1943 5
= 1707 1991
imp 1992 89
all 1993
imp 1994 89
imp 1990 1995
imp 1985 1996
* 605 127
= 113 1998
imp 1999 89
all 2000
imp 2001 89
+ 888 1
* 1998 5
= 2003 2004
imp 2005 89
all 2006
imp 2007 89
imp 108 2008
imp 2002 2009
all 2010
spec 157 1 900
spec 156 1863 2012
spec 2011 1402 2013
spec 1997 350 2014
+ 688 1
= 2016 500
imp 2017 89
all 2018
imp 2019 89
= 212 916
imp 2021 89
all 2022
imp 2023 89
+ 921 127
= 17 2025
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 2024 2030
imp 2031 89
imp 2032 89
imp 1280 2033
imp 2034 89
imp 2035 89
imp 345 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 970 1331
all 2045
all 2046
= 942 977
imp 2048 89
all 2049
imp 2050 89
+ 982 213
= 17 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 2051 2057
imp 2058 89
imp 2059 89
imp 2047 2060
imp 2061 89
imp 2062 89
imp 345 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
+ 1419 1
= 2072 605
imp 2073 89
all 2074
imp 2075 89
= 8 1943
imp 2077 89
all 2078
imp 2079 89
imp 2076 2080
imp 1520 2081
imp 2071 2082
* 5 1485
s 2084
+ 2085 1
= 2086 356
imp 2087 89
all 2088
imp 2089 89
+ 361 2084
= 127 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 2090 2096
imp 2097 89
imp 280 2098
imp 1034 2099
all 2100
all 2101
imp 2102 1054
imp 2103 89
imp 2104 89
imp 345 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
v n14
+ 2114 1030
= 160 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 418
all 2120
all 2121
* 1449 5
s 2123
= 374 2124
imp 2125 89
all 2126
imp 2127 89
* 1 2124
+ 2129 112
= 17 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2128 2135
imp 2136 89
imp 2137 89
imp 2122 2138
imp 2139 89
imp 2140 89
imp 345 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
+ 680 1
= 2150 648
imp 2151 89
all 2152
imp 2153 89
* 605 17
= 8 2155
imp 2156 89
all 2157
imp 2158 89
imp 2154 2159
imp 2149 2160
imp 2113 2161
all 2162
spec 2163 5 900
spec 2083 1 2164
mp 2044 2165 900
mp 1400 2166 900
= 2016 689
imp 2168 89
all 2169
imp 2170 89
= 2072 1420
imp 2172 89
all 2173
imp 2174 89
= 2072 5
imp 2176 89
all 2177
imp 2178 89
imp 1990 2179
imp 2175 2180
= 2150 17
imp 2182 89
all 2183
imp 2184 89
= 2150 5
imp 2186 89
all 2187
imp 2188 89
imp 108 2189
imp 2185 2190
all 2191
spec 125 1401 900
spec 2192 1402 2193
spec 2181 350 2194
spec 102 1401 900
mp 2171 2195 2196
+ 776 1
= 2198 500
imp 2199 89
all 2200
imp 2201 89
= 1973 776
imp 2203 89
all 2204
imp 2205 89
+ 648 464
= 1986 2207
imp 2208 89
all 2209
imp 2210 89
+ 2207 1
= 2212 5
imp 2213 89
all 2214
imp 2215 89
imp 2216 1990
imp 2211 2217
+ 1373 1
= 2219 17
imp 2220 89
all 2221
imp 2222 89
= 2219 5
imp 2224 89
all 2225
imp 2226 89
imp 108 2227
imp 2223 2228
all 2229
spec 125 1402 900
spec 2230 1557 2231
spec 2218 350 2232
= 1402 1557
imp 1782 1990
spec 110 1402 900
spec 2235 1557 2236
= 1 776
= 776 1
+ 51 213
+ 605 2240
= 2241 1
+ 51 688
= 2243 435
refl 1637
law 2245
subst 2244 1401 1564 1837 2246
+ 605 435
+ 51 1646
= 2248 2249
+ 648 8
+ 648 1
+ 5 2252
= 2251 2253
all 2254
spec 34 500 900
spec 2255 51 2256
spec 2250 127 2257
subst 2242 1637 1743 2247 2258
= 776 1646
= 214 1
+ 1 213
= 1573 2262
spec 15 127 900
spec 2263 51 2264
+ 213 51
= 1 2266
= 2266 1
s 882
= 2269 176
refl 1666
law 2271
subst 2270 1131 127 1133 2272
addS 127 0
law 2274
subst 2268 1666 211 2273 2275
refl 1661
law 2277
subst 2267 1661 211 2276 2278
subst 2261 1661 1633 2265 2279
refl 1557
law 2281
subst 2260 211 1633 2280 2282
subst 2239 1634 1743 2259 2283
subst 2238 1557 1743 2284 2282
subst 1782 1743 1557 2285 1842
mp 2234 2237 2286
mp 2206 2233 2287
= 1585 500
imp 2289 89
all 2290
imp 2291 89
= 2212 605
imp 2293 89
all 2294
imp 2295 89
= 1646 5
imp 2297 89
all 2298
imp 2299 89
imp 2300 2216
imp 2296 2301
+ 768 1
= 2303 17
imp 2304 89
all 2305
imp 2306 89
= 2303 5
imp 2308 89
all 2309
imp 2310 89
imp 108 2311
imp 2307 2312
all 2313
spec 125 1557 900
spec 2314 350 2315
spec 2302 350 2316
mp 2202 2317 900
= 350 350
= 500 1
imp 2320 2300
spec 110 350 900
spec 2321 350 2322
refl 350
law 2324
mp 2319 2323 2325
mp 2292 2318 2326
mp 2202 2288 2327
mp 1977 2197 2328
mp 2020 2167 2329
mp 1981 2015 2330
mp 1977 2331 2328
mp 1942 1972 2332
= 1969 1360
= 1933 1
imp 2335 1953
spec 110 1969 900
spec 2336 1360 2337
= 1 1687
= 1687 1
* 213 351
* 17 500
* 350 2342
= 2343 1
* 213 350
* 5 2345
= 1 1933
* 1759 350
* 17 350
* 2349 1
* 17 1893
= 2350 2351
* 148 1
* 112 59
= 2353 2354
all 2355
spec 86 5 900
spec 2356 213 2357
spec 2352 350 2358
= 1933 1346
= 1893 1292
spec 66 213 900
spec 2361 5 2362
refl 1969
law 2364
subst 2360 1863 1759 2363 2365
subst 2335 2348 2346 2359 2366
subst 2347 1969 2346 2367 2365
* 1932 1
* 350 70
= 2369 2370
* 500 5
* 2372 1
* 500 59
= 2373 2374
all 2375
spec 86 213 900
spec 2376 5 2377
spec 2371 350 2378
subst 2347 1969 2341 2379 2365
subst 2344 1969 2348 2366 2380
subst 2344 2348 2346 2359 2381
subst 2344 2346 1969 2368 2382
= 1687 1893
refl 1360
law 2385
subst 2384 112 351 900 2386
subst 2340 2341 1969 2383 2387
subst 2339 1360 1969 2388 2386
mp 2334 2338 2389
mp 1938 2333 2390
mp 1697 1931 2391
intro 2392
mp 1404 900 900
intro 2394
intro 2395
mp 1406 900 2396
intro 2397
dne 2398
mp 1404 2393 2399
intro 2400
mp 1400 900 900
intro 2402
intro 2403
mp 1406 900 2404
intro 2405
dne 2406
mp 1400 2401 2407
intro 2408
mp 1407 2409 900
mp 1691 900 2410
intro 2411
gen 2412
mp 1409 1686 2413
intro 2414
dne 2415
intro 2416
mp 1221 900 900
intro 2418
intro 2419
mp 1223 900 2420
intro 2421
dne 2422
mp 1221 2417 2423
intro 2424
mp 1219 900 900
intro 2426
intro 2427
mp 1223 900 2428
intro 2429
dne 2430
mp 1219 2425 2431
intro 2432
mp 1224 2433 900
mp 1364 900 2434
intro 2435
gen 2436
mp 1226 1359 2437
intro 2438
dne 2439
intro 2440
intro 2441
intro 2442
gen 2443
gen 2444
intro 2445
gen 2446
mp 817 1169 2447
intro 2448
gen 2449
gen 2450
gen 2451
intro 2452
imp 1173 664
all 2454
all 2455
imp 2456 1208
imp 2457 89
imp 2458 89
imp 345 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
= 17 1738
imp 2468 89
imp 2467 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 911 1189
all 2475
all 2476
imp 2477 930
imp 2478 89
imp 2479 89
imp 345 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
= 112 1220
imp 2489 89
imp 2488 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
* 214 17
s 2496
= 7 2497
imp 2498 89
all 2499
imp 2500 89
* 1 2497
+ 2502 5
= 112 2503
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 2501 2508
imp 2509 89
imp 2510 89
all 2511
= 213 273
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 271 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
all 2522
spec 462 5 900
spec 2523 1 2524
spec 460 112 2525
imp 970 1277
all 2527
all 2528
imp 2529 1015
imp 2530 89
imp 2531 89
imp 345 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
= 127 1292
imp 2541 89
imp 2540 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
spec 2545 1 900
= 127 338
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 336 2553
imp 2554 89
= 350 273
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 271 2560
imp 2561 89
= 350 656
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 655 2567
imp 2568 89
imp 2562 2569
imp 1173 2570
all 2571
all 2572
= 160 1194
imp 2574 89
all 2575
imp 2576 89
+ 1199 17
= 127 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 2577 2583
imp 2584 89
imp 2585 89
imp 2573 2586
imp 2587 89
imp 2588 89
imp 2555 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
spec 2486 17 900
* 51 17
s 2596
= 330 2597
imp 2598 89
all 2599
imp 2600 89
* 1 2597
+ 2602 51
= 112 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2601 2608
imp 2609 89
* 159 127
s 2611
= 7 2612
imp 2613 89
all 2614
imp 2615 89
* 1 2612
+ 2617 5
= 213 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2616 2623
imp 2624 89
* 354 127
s 2626
= 608 2627
imp 2628 89
all 2629
imp 2630 89
* 1 2627
+ 2632 606
= 213 2633
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
imp 2631 2638
imp 2639 89
imp 2625 2640
imp 504 2641
all 2642
all 2643
imp 2644 2511
imp 2645 89
imp 2646 89
imp 2610 2647
imp 2648 89
spec 2592 5 900
mp 2610 900 900
= 374 975
imp 2652 89
all 2653
imp 2654 89
* 234 213
s 2656
= 7 2657
imp 2658 89
all 2659
imp 2660 89
* 1 2657
+ 2662 5
= 350 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 2661 2668
imp 2669 89
s 234
* 2671 213
s 2672
= 651 2673
imp 2674 89
all 2675
imp 2676 89
* 1 2673
+ 2678 649
= 350 2679
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 2677 2684
imp 2685 89
imp 2670 2686
imp 2655 2687
= 160 1038
imp 2689 89
all 2690
imp 2691 89
* 159 350
s 2693
= 7 2694
imp 2695 89
all 2696
imp 2697 89
* 1 2694
+ 2699 5
= 500 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 2698 2705
imp 2706 89
* 354 350
s 2708
= 1176 2709
imp 2710 89
all 2711
imp 2712 89
* 1 2709
+ 2714 1174
= 500 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2713 2720
imp 2721 89
imp 2707 2722
imp 2692 2723
all 2724
spec 2725 5 900
spec 2688 1 2726
= 1585 732
imp 2728 89
all 2729
imp 2730 89
= 374 605
imp 2732 89
all 2733
imp 2734 89
= 374 5
imp 2736 89
all 2737
imp 2738 89
imp 2300 2739
imp 2735 2740
= 212 17
imp 2742 89
all 2743
imp 2744 89
= 212 5
imp 2746 89
all 2747
imp 2748 89
imp 108 2749
imp 2745 2750
all 2751
spec 125 6 900
spec 2752 350 2753
spec 2741 464 2754
mp 504 2755 900
spec 102 350 900
mp 2731 2756 2757
mp 736 2727 2758
mp 2625 2759 900
intro 2760
intro 2761
gen 2762
gen 2763
mp 2644 900 2764
mp 2510 2765 900
intro 2766
mp 2646 2651 2767
intro 2768
mp 2649 2650 2769
intro 2770
mp 2594 2595 2771
intro 2772
mp 2488 900 2773
* 740 17
s 2775
= 353 2776
imp 2777 89
all 2778
imp 2779 89
* 1 2776
+ 2781 351
= 112 2782
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 2780 2787
imp 2788 89
= 212 2776
imp 2790 89
all 2791
imp 2792 89
+ 2781 127
= 112 2794
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
imp 2793 2799
imp 2800 89
* 1234 112
s 2802
= 942 2803
imp 2804 89
all 2805
imp 2806 89
* 1 2803
+ 2808 213
= 127 2809
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
imp 2807 2814
imp 2815 89
= 7 2803
imp 2817 89
all 2818
imp 2819 89
+ 2808 5
= 127 2821
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 2820 2826
imp 2827 89
= 127 1
imp 2828 2829
imp 2816 2830
s 732
* 2832 127
s 2833
= 160 2834
imp 2835 89
all 2836
imp 2837 89
* 1 2834
+ 2839 17
= 213 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2838 2845
imp 2846 89
= 7 2834
imp 2848 89
all 2849
imp 2850 89
+ 2839 5
= 213 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 2851 2857
imp 2858 89
imp 2859 104
imp 2847 2860
all 2861
= 160 2657
imp 2863 89
all 2864
imp 2865 89
+ 2662 17
= 350 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2866 2872
imp 2873 89
imp 2670 104
imp 2874 2875
all 2876
all 2877
= 500 302
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 300 2883
imp 2884 89
= 500 314
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 313 2890
imp 2891 89
imp 2892 104
imp 2885 2893
all 2894
all 2895
all 2896
spec 327 17 900
spec 2897 5 2898
spec 2878 211 2899
spec 2862 112 2900
spec 2831 1220 2901
mp 2801 2902 900
= 942 214
imp 2904 89
all 2905
imp 2906 89
= 974 464
imp 2908 89
all 2909
imp 2910 89
* 464 112
s 2912
= 7 2913
imp 2914 89
all 2915
imp 2916 89
* 1 2913
+ 2918 5
= 127 2919
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
imp 2917 2924
imp 2925 89
= 577 2803
imp 2927 89
all 2928
imp 2929 89
+ 2808 575
= 127 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 2930 2936
imp 2937 89
imp 2926 2938
imp 2911 2939
imp 736 2641
all 2941
spec 2942 127 900
spec 2940 1 2943
spec 92 211 900
mp 2907 2944 2945
mp 2510 2946 900
mp 2789 2903 2947
mp 2489 2774 2948
intro 2949
mp 2492 2548 2950
intro 2951
mp 2547 900 2952
intro 2953
gen 2954
mp 2512 2526 2955
intro 2956
dne 2957
intro 2958
mp 487 900 900
intro 2960
intro 2961
mp 594 900 2962
intro 2963
dne 2964
mp 487 2959 2965
intro 2966
mp 593 900 900
intro 2968
intro 2969
mp 594 900 2970
intro 2971
dne 2972
mp 593 2967 2973
intro 2974
mp 595 900 900
intro 2976
intro 2977
mp 597 900 2978
intro 2979
dne 2980
mp 595 2975 2981
intro 2982
mp 345 900 900
intro 2984
intro 2985
mp 597 900 2986
intro 2987
dne 2988
mp 345 2983 2989
intro 2990
mp 598 2991 900
mp 2495 900 2992
intro 2993
gen 2994
mp 600 900 2995
intro 2996
dne 2997
mp 2474 900 2998
intro 2999
gen 3000
mp 603 900 3001
intro 3002
dne 3003
intro 3004
gen 3005
gen 3006
gen 3007
mp 647 2453 3008
intro 3009
imp 736 418
all 3011
all 3012
imp 3013 756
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
= 374 742
imp 3025 89
all 3026
imp 3027 89
+ 747 112
= 17 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3028 3034
imp 3035 89
imp 3036 89
imp 3013 3037
imp 3038 89
imp 3039 89
imp 345 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 104
imp 3024 3049
all 3050
all 3051
imp 573 3052
all 3053
imp 421 833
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
imp 432 104
imp 3065 3066
all 3067
all 3068
ind 573
= 17 1
= 1 5
spec 433 1 900
mp 432 3073 900
refl 1
law 3075
subst 3072 1 51 3074 3076
spec 433 5 900
mp 3065 3078 900
subst 3071 51 1 3077 3079
intro 3080
intro 3081
gen 3082
gen 3083
mp 3069 3070 3084
imp 1173 418
all 3086
all 3087
imp 3088 1208
imp 3089 89
imp 3090 89
imp 345 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
= 17 239
imp 3100 89
imp 3099 3101
imp 3102 89
imp 3103 89
all 3104
imp 1230 418
all 3106
all 3107
imp 3108 1250
imp 3109 89
imp 3110 89
imp 345 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
= 5 222
imp 3120 89
imp 941 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3119 3126
spec 544 17 900
spec 3127 5 3128
mp 3024 3129 900
= 17 222
imp 3131 89
imp 941 3132
imp 3133 89
imp 3134 89
all 3135
= 212 1236
imp 3137 89
all 3138
imp 3139 89
+ 1241 127
= 17 3141
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
imp 3140 3146
imp 3147 89
imp 3148 89
imp 3108 3149
imp 3150 89
imp 3151 89
imp 345 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 2692 418
all 3161
all 3162
* 2832 5
s 3164
= 374 3165
imp 3166 89
all 3167
imp 3168 89
* 1 3165
+ 3170 112
= 17 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3169 3176
imp 3177 89
imp 3178 89
imp 3163 3179
imp 3180 89
imp 3181 89
imp 345 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
* 214 1
= 5 3191
imp 3192 89
imp 1026 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3190 3198
spec 544 112 900
spec 3199 5 3200
mp 3160 3201 900
= 112 17
= 2496 1
= 1 112
mp 3131 900 900
intro 3206
intro 3207
mp 3133 900 3208
intro 3209
dne 3210
refl 17
law 3212
subst 3205 17 222 3211 3213
= 2496 3191
imp 914 2033
imp 3216 89
imp 3217 89
imp 345 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 973 2060
imp 3227 89
imp 3228 89
imp 345 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 1026 3071
imp 3237 3238
spec 1092 5 900
spec 3239 1 3240
= 112 219
imp 3242 89
imp 3226 3243
mp 3226 900 900
intro 3245
intro 3246
mp 3244 900 3247
intro 3248
dne 3249
mp 3226 3241 3250
mp 941 900 900
intro 3252
intro 3253
mp 3133 900 3254
intro 3255
dne 3256
mp 941 3251 3257
refl 219
law 3259
subst 3215 5 1 3258 3260
subst 3204 222 17 3214 3261
mp 3242 900 900
intro 3263
intro 3264
mp 3244 900 3265
intro 3266
dne 3267
subst 2829 219 17 3262 3268
mp 3203 900 3269
intro 3270
gen 3271
mp 3136 3202 3272
intro 3273
dne 3274
mp 37 900 3275
intro 3276
gen 3277
mp 3105 3130 3278
intro 3279
dne 3280
intro 3281
intro 3282
gen 3283
gen 3284
intro 3285
gen 3286
mp 3054 3085 3287
mp 574 3010 3288
intro 3289
imp 3105 89
= 112 222
imp 3292 89
imp 941 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
= 127 3191
imp 3299 89
imp 1026 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
spec 3303 1 900
= 350 410
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 409 3311
imp 3312 89
imp 2562 3313
imp 1173 3314
all 3315
all 3316
imp 3317 2586
imp 3318 89
imp 3319 89
imp 2555 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
spec 939 17 900
= 405 2627
imp 3327 89
all 3328
imp 3329 89
+ 2632 403
= 213 3331
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
imp 3330 3336
imp 3337 89
imp 2625 3338
imp 504 3339
all 3340
all 3341
imp 3342 2511
imp 3343 89
imp 3344 89
imp 2610 3345
imp 3346 89
spec 3323 5 900
+ 1105 1
= 3349 2673
imp 3350 89
all 3351
imp 3352 89
+ 2678 1104
= 350 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 3353 3359
imp 3360 89
imp 2670 3361
imp 2655 3362
= 405 2709
imp 3364 89
all 3365
imp 3366 89
+ 2714 403
= 500 3368
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 3367 3373
imp 3374 89
imp 2707 3375
imp 2692 3376
all 3377
spec 3378 5 900
spec 3363 1 3379
mp 736 3380 2758
mp 2625 3381 900
intro 3382
intro 3383
gen 3384
gen 3385
mp 3342 900 3386
mp 2510 3387 900
intro 3388
mp 3344 2651 3389
intro 3390
mp 3347 3348 3391
intro 3392
mp 3325 3326 3393
intro 3394
mp 941 900 3395
+ 509 1
= 3397 2776
imp 3398 89
all 3399
imp 3400 89
+ 2781 508
= 112 3402
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
imp 3401 3407
imp 3408 89
spec 2831 222 2901
mp 2801 3410 900
+ 1194 1
= 3412 2803
imp 3413 89
all 3414
imp 3415 89
+ 2808 1193
= 127 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 3416 3422
imp 3423 89
imp 2926 3424
imp 2911 3425
imp 736 3339
all 3427
spec 3428 127 900
spec 3426 1 3429
mp 2907 3430 2945
mp 2510 3431 900
mp 3409 3411 3432
mp 3292 3396 3433
intro 3434
mp 3295 3306 3435
intro 3436
mp 3305 900 3437
intro 3438
gen 3439
mp 2512 2526 3440
intro 3441
dne 3442
intro 3443
mp 489 900 2962
intro 3445
dne 3446
mp 487 3444 3447
intro 3448
mp 471 900 900
intro 3450
intro 3451
mp 489 900 3452
intro 3453
dne 3454
mp 471 3449 3455
intro 3456
mp 490 900 900
intro 3458
intro 3459
mp 492 900 3460
intro 3461
dne 3462
mp 490 3457 3463
intro 3464
mp 492 900 2986
intro 3466
dne 3467
mp 345 3465 3468
intro 3469
mp 493 3470 900
mp 3298 900 3471
intro 3472
gen 3473
mp 495 900 3474
intro 3475
dne 3476
mp 3291 900 3477
intro 3478
gen 3479
mp 498 900 3480
intro 3481
dne 3482
intro 3483
gen 3484
gen 3485
mp 545 3290 3486
intro 3487
imp 289 89
all 3489
* 296 1
+ 3491 5
= 3492 17
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 313 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
* 176 5
spec 451 3503 900
spec 3502 17 3504
imp 321 89
all 3506
imp 3507 89
spec 3506 1 900
= 3492 213
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
imp 313 3514
imp 3515 89
imp 3516 321
* 159 213
s 3518
= 7 3519
imp 3520 89
all 3521
imp 3522 89
* 3519 1
+ 3524 5
= 3525 350
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 3523 3530
imp 3531 89
* 1 3519
+ 3533 5
= 350 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 3523 3539
imp 3540 89
imp 3532 3541
all 3542
= 282 500
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 271 3548
imp 3549 89
= 500 273
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 271 3555
imp 3556 89
imp 3550 3557
all 3558
all 3559
spec 456 112 900
spec 3560 17 3561
spec 3543 5 3562
spec 3517 1 3563
mp 289 3564 900
mp 280 3509 3565
intro 3566
mp 3508 900 3567
intro 3568
gen 3569
mp 3490 3505 3570
intro 3571
dne 3572
gen 3573
gen 3574
gen 3575
mp 463 3488 3576
intro 3577
mp 271 900 900
intro 3579
intro 3580
mp 288 900 3581
intro 3582
dne 3583
mp 271 900 3584
mp 286 900 900
intro 3586
intro 3587
mp 288 900 3588
intro 3589
dne 3590
spec 304 1 900
= 213 1
* 296 5
+ 3594 17
= 3595 42
= 3491 301
spec 66 267 900
spec 3597 1 3598
refl 282
law 3600
subst 3596 281 272 3599 3601
= 1 3595
subst 3603 282 127 900 3601
subst 3593 282 273 3602 3604
mp 274 3592 3605
intro 3606
mp 306 900 3607
intro 3608
gen 3609
mp 285 3591 3610
intro 3611
dne 3612
mp 277 3585 3613
intro 3614
intro 3615
gen 3616
gen 3617
gen 3618
gen 3619
mp 457 3578 3620
intro 3621
= 252 159
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 251 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 450 3632
all 3633
= 7 159
imp 3635 89
all 3636
imp 3637 89
+ 535 5
= 3639 0
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
imp 3638 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
ind 450
+ 58 0
= 3651 0
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 439 3656
imp 3657 89
spec 3647 0 900
spec 439 1 900
mp 439 900 3660
* 176 0
+ 3662 0
= 3663 0
spec 3653 0 900
* 6 0
+ 3666 0
= 3667 1
mul0 176
law 3669
add0 3662
law 3671
subst 3668 3662 0 3670 3672
mp 3664 3665 3673
intro 3674
mp 3655 3661 3675
intro 3676
mp 3658 3659 3677
intro 3678
mp 3649 3650 3679
= 7 211
imp 3681 89
all 3682
imp 3683 89
+ 222 5
= 3685 234
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
imp 3684 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
mp 444 900 900
intro 3696
intro 3697
mp 446 900 3698
intro 3699
dne 3700
= 7 214
imp 3702 89
all 3703
imp 3704 89
+ 3191 5
= 3706 211
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
imp 3705 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
= 6 234
imp 3717 89
+ 354 1
= 3719 211
imp 3720 89
all 3721
imp 3722 89
+ 222 159
= 3724 234
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
imp 3723 3729
imp 3730 89
spec 3714 6 900
= 160 211
imp 3733 89
all 3734
imp 3735 89
= 159 1
imp 3737 89
+ 2671 1
= 3739 5
imp 3740 89
all 3741
imp 3742 89
imp 3738 3743
imp 2739 3744
spec 198 6 900
spec 3745 234 3746
mp 3736 3747 900
mp 3718 3748 900
mp 3723 900 3749
+ 239 6
= 3751 159
spec 3726 1 900
+ 219 159
= 3754 1
s 252
+ 219 17
s 3757
= 3758 176
refl 3756
law 3760
subst 3759 252 17 900 3761
addS 239 5
law 3763
subst 3755 3756 159 3762 3764
mp 3752 3753 3765
intro 3766
mp 3728 3750 3767
intro 3768
mp 3731 3732 3769
intro 3770
mp 3716 900 3771
intro 3772
= 435 211
imp 3774 89
all 3775
imp 3776 89
+ 222 0
= 3778 234
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3777 3783
imp 3784 89
spec 3714 0 900
spec 439 112 900
mp 3777 900 3787
* 234 176
+ 3789 0
= 3790 159
spec 3780 176 900
* 211 6
+ 3793 0
= 3794 1
+ 239 234
+ 219 211
= 3797 1
+ 64 1
+ 64 159
= 3799 3800
= 1 211
= 1 159
refl 6
law 3804
subst 3803 6 234 900 3805
refl 234
law 3807
subst 3802 234 6 3806 3808
+ 58 6
refl 3810
law 3811
subst 3801 6 234 3809 3812
subst 3798 3751 159 3765 3813
mulS 234 1
law 3815
add0 3789
law 3817
subst 3795 3789 3796 3816 3818
subst 3795 3796 159 3814 3819
mp 3791 3792 3820
intro 3821
mp 3782 3788 3822
intro 3823
mp 3785 3786 3824
intro 3825
mp 3716 900 3826
intro 3827
mp 3718 3773 3828
intro 3829
dne 3830
mp 3716 900 3831
intro 3832
gen 3833
mp 443 3701 3834
intro 3835
dne 3836
intro 3837
mp 251 900 900
intro 3839
intro 3840
mp 446 900 3841
intro 3842
dne 3843
mp 251 3838 3844
mp 3695 900 3845
intro 3846
gen 3847
mp 449 900 3848
intro 3849
dne 3850
intro 3851
gen 3852
mp 3634 3680 3853
gen 3854
mp 452 3622 3855
intro 3856
imp 97 439
spec 166 0 900
spec 3858 1 3859
spec 97 1 900
mp 97 3860 3861
gen 3862
mp 440 3857 3863
intro 3864
= 5 51
= 17 51
= 212 2597
imp 3868 89
all 3869
imp 3870 89
+ 2602 127
= 112 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
imp 3871 3877
imp 3878 89
= 7 2597
imp 3880 89
all 3881
imp 3882 89
+ 2602 5
= 112 3884
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 3883 3889
imp 3890 89
imp 3891 1027
imp 3879 3892
* 51 112
s 3894
= 160 3895
imp 3896 89
all 3897
imp 3898 89
* 1 3895
+ 3900 17
= 127 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3899 3906
imp 3907 89
= 7 3895
imp 3909 89
all 3910
imp 3911 89
+ 3900 5
= 127 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 3912 3918
imp 3919 89
imp 3920 104
imp 3908 3921
all 3922
= 350 302
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
imp 300 3928
imp 3929 89
= 350 314
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
imp 313 3935
imp 3936 89
imp 3937 104
imp 3930 3938
all 3939
all 3940
all 3941
spec 327 5 900
spec 3942 1 3943
spec 325 0 3944
spec 3923 17 3945
spec 3893 51 3946
mp 386 3947 900
mp 345 3948 900
intro 3949
mp 386 900 900
intro 3951
intro 3952
mp 422 900 3953
intro 3954
dne 3955
mp 386 3950 3956
intro 3957
mp 421 900 900
intro 3959
intro 3960
mp 422 900 3961
intro 3962
dne 3963
mp 421 3958 3964
intro 3965
mp 423 900 900
intro 3967
intro 3968
mp 425 900 3969
intro 3970
dne 3971
mp 423 3966 3972
intro 3973
mp 425 900 2986
intro 3975
dne 3976
mp 345 3974 3977
intro 3978
mp 426 3979 900
mp 3867 900 3980
intro 3981
gen 3982
mp 428 900 3983
intro 3984
dne 3985
mp 3866 900 3986
intro 3987
gen 3988
mp 431 900 3989
intro 3990
dne 3991
intro 3992
gen 3993
mp 434 3865 3994
intro 3995
mp 388 900 3953
intro 3997
dne 3998
mp 386 3950 3999
intro 4000
mp 373 900 900
intro 4002
intro 4003
mp 388 900 4004
intro 4005
dne 4006
mp 373 4001 4007
intro 4008
mp 389 900 900
intro 4010
intro 4011
mp 391 900 4012
intro 4013
dne 4014
mp 389 4009 4015
intro 4016
mp 391 900 2986
intro 4018
dne 4019
mp 345 4017 4020
intro 4021
mp 392 4022 900
mp 3867 900 4023
intro 4024
gen 4025
mp 394 900 4026
intro 4027
dne 4028
mp 3866 900 4029
intro 4030
gen 4031
mp 397 900 4032
intro 4033
dne 4034
intro 4035
gen 4036
gen 4037
mp 402 3996 4038
intro 4039
+ 3491 17
= 4041 213
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 300 4046
imp 4047 89
* 211 213
s 4049
= 374 4050
imp 4051 89
all 4052
imp 4053 89
* 4050 1
+ 4055 112
= 4056 350
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 4054 4061
imp 4062 89
= 7 4050
imp 4064 89
all 4065
imp 4066 89
+ 4055 5
= 4068 350
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
imp 4067 4073
imp 4074 89
imp 4075 3071
imp 4063 4076
* 214 350
s 4078
= 160 4079
imp 4080 89
all 4081
imp 4082 89
* 4079 1
+ 4084 17
= 4085 500
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
imp 4083 4090
imp 4091 89
= 7 4079
imp 4093 89
all 4094
imp 4095 89
+ 4084 5
= 4097 500
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 4096 4102
imp 4103 89
imp 4104 104
imp 4092 4105
all 4106
= 240 605
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
imp 238 4112
imp 4113 89
= 252 605
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 251 4119
imp 4120 89
imp 4121 104
imp 4114 4122
all 4123
all 4124
spec 264 127 900
spec 4125 266 4126
spec 4107 5 4127
spec 4077 1 4128
* 1 4050
+ 4130 5
= 350 4131
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 4067 4136
imp 4137 89
imp 4138 4075
* 2694 1
+ 4140 5
= 4141 500
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 2698 4146
imp 4147 89
imp 2707 4148
all 4149
= 605 273
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 271 4155
imp 4156 89
= 282 605
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 271 4162
imp 4163 89
imp 4157 4164
all 4165
all 4166
spec 293 127 900
spec 4167 112 4168
spec 4150 17 4169
spec 4139 5 4170
mp 309 4171 900
mp 4048 4129 4172
spec 4139 1 4170
mp 321 4174 900
mp 3516 4173 4175
intro 4176
intro 4177
gen 4178
gen 4179
gen 4180
gen 4181
gen 4182
mp 328 4040 4183
intro 4184
mp 279 900 3581
intro 4186
dne 4187
mp 271 900 4188
mp 277 900 900
intro 4190
intro 4191
mp 279 900 4192
intro 4193
dne 4194
spec 4043 1 900
= 3595 1
= 1 213
refl 127
law 4199
subst 4198 127 273 900 4200
subst 4197 273 127 4201 3602
mp 283 4196 4202
intro 4203
mp 4045 900 4204
intro 4205
gen 4206
mp 276 4195 4207
intro 4208
dne 4209
mp 286 4189 4210
intro 4211
intro 4212
gen 4213
gen 4214
gen 4215
gen 4216
mp 294 4185 4217
intro 4218
imp 224 89
all 4220
= 220 3757
+ 1 112
= 1657 4223
= 127 112
imp 4224 4225
= 2262 13
= 213 5
imp 4227 4228
all 4229
spec 46 112 900
spec 4230 17 4231
spec 4226 219 4232
+ 2496 127
= 4234 1
= 350 1
+ 3191 112
+ 2496 112
= 4237 4238
= 1 17
= 8 112
imp 4241 89
all 4242
imp 4243 89
imp 4244 3071
imp 121 4245
spec 202 5 900
spec 4246 1 4247
= 374 214
imp 4249 89
all 4250
imp 4251 89
= 212 464
imp 4253 89
all 4254
imp 4255 89
+ 508 112
= 4257 350
+ 3191 127
= 4259 350
imp 4260 187
imp 4258 4261
imp 4256 4262
= 942 732
imp 4264 89
all 4265
imp 4266 89
+ 1193 127
= 4268 500
* 464 1
+ 4270 213
= 4271 500
imp 4272 187
imp 4269 4273
imp 4267 4274
all 4275
= 974 975
imp 4277 89
all 4278
imp 4279 89
+ 915 213
= 4281 605
* 732 1
+ 4283 17
= 4284 605
imp 4285 187
imp 4282 4286
imp 4280 4287
all 4288
all 4289
= 212 1038
imp 4291 89
all 4292
imp 4293 89
+ 976 112
= 4295 648
* 975 1
+ 4297 17
= 4298 648
imp 4299 187
imp 4296 4300
imp 4294 4301
all 4302
all 4303
all 4304
= 220 679
= 223 679
imp 4307 187
imp 4306 4308
imp 218 4309
all 4310
all 4311
all 4312
all 4313
spec 232 213 900
spec 4314 127 4315
spec 4305 17 4316
spec 4290 112 4317
spec 4276 1 4318
spec 4263 5 4319
mp 4252 4320 900
mp 224 4321 900
mp 221 4322 900
mp 108 4248 4323
= 942 464
imp 4325 89
all 4326
imp 4327 89
= 4234 350
= 4237 350
imp 4330 4244
imp 4329 4331
imp 4328 4332
= 974 732
imp 4334 89
all 4335
imp 4336 89
+ 1193 213
= 4338 500
+ 4270 127
= 4340 500
imp 4341 187
imp 4339 4342
imp 4337 4343
all 4344
+ 732 1
= 4346 975
imp 4347 89
all 4348
imp 4349 89
+ 915 350
= 4351 605
imp 4352 4286
imp 4350 4353
all 4354
all 4355
spec 4305 112 4316
spec 4356 17 4357
spec 4345 5 4358
spec 4333 1 4359
mp 218 4360 900
mp 221 4361 900
mp 224 4362 900
mp 187 4324 4363
refl 5
law 4365
subst 4240 5 1 4364 4366
subst 3072 1 5 4367 3076
refl 3757
law 4369
subst 4239 5 1 4368 4370
= 1 4257
refl 223
law 4373
subst 4372 223 213 900 4374
subst 4236 223 3757 4371 4375
subst 4235 213 3757 4376 900
mp 4222 4233 4377
mp 3203 900 4378
intro 4379
gen 4380
mp 4221 900 4381
intro 4382
dne 4383
mp 37 900 4384
intro 4385
gen 4386
mp 243 900 4387
intro 4388
dne 4389
intro 4390
mp 256 900 900
intro 4392
intro 4393
mp 258 900 4394
intro 4395
dne 4396
mp 256 4391 4397
intro 4398
mp 258 900 3841
intro 4400
dne 4401
mp 251 4399 4402
intro 4403
mp 259 4404 900
intro 4405
mp 244 900 900
intro 4407
intro 4408
mp 246 900 4409
intro 4410
dne 4411
mp 244 4406 4412
intro 4413
mp 238 900 900
intro 4415
intro 4416
mp 246 900 4417
intro 4418
dne 4419
mp 238 4414 4420
intro 4421
mp 247 4422 900
intro 4423
intro 4424
gen 4425
gen 4426
gen 4427
gen 4428
mp 265 4219 4429
intro 4430
s 4234
+ 4432 1
= 4433 4234
imp 4434 89
all 4435
imp 4436 89
spec 172 220 900
+ 4257 1
= 4439 4234
imp 4440 89
all 4441
imp 4442 89
= 4433 4257
imp 4444 89
all 4445
imp 4446 89
+ 2912 213
s 4448
+ 4449 1
* 464 17
+ 4451 127
= 4450 4452
imp 4453 89
all 4454
imp 4455 89
+ 4452 1
= 4457 5
imp 4458 89
all 4459
imp 4460 89
= 4450 5
imp 4462 89
all 4463
imp 4464 89
imp 4461 4465
imp 4456 4466
* 732 127
+ 4468 350
s 4469
+ 4470 1
= 4471 17
imp 4472 89
all 4473
imp 4474 89
= 4471 5
imp 4476 89
all 4477
imp 4478 89
imp 108 4479
imp 4475 4480
all 4481
s 220
spec 125 4483 900
spec 4482 223 4484
spec 4467 220 4485
+ 2496 214
+ 4487 1
= 4488 4257
imp 4489 89
all 4490
imp 4491 89
= 4433 4487
imp 4493 89
all 4494
imp 4495 89
+ 2912 464
= 4450 4497
imp 4498 89
all 4499
imp 4500 89
+ 4497 1
= 4502 5
imp 4503 89
all 4504
imp 4505 89
imp 4506 4465
imp 4501 4507
spec 4482 3797 4484
spec 4508 223 4509
+ 2496 211
+ 4511 1
= 4512 4487
imp 4513 89
all 4514
imp 4515 89
= 4433 4511
imp 4517 89
all 4518
imp 4519 89
+ 2912 214
= 4450 4521
imp 4522 89
all 4523
imp 4524 89
+ 4521 1
= 4526 5
imp 4527 89
all 4528
imp 4529 89
imp 4530 4465
imp 4525 4531
+ 219 234
spec 4482 4533 4484
spec 4532 3797 4534
= 4483 4533
= 4432 1
imp 4537 4465
spec 110 4483 900
spec 4538 4533 4539
= 1 4511
addS 219 112
law 4542
refl 4533
law 4544
subst 4541 4533 4483 4543 4545
mp 4536 4540 4546
mp 4520 4535 4547
+ 2496 1
= 4549 2496
imp 4550 89
all 4551
imp 4552 89
+ 2912 1
= 4554 2912
imp 4555 89
all 4556
imp 4557 89
= 942 5
imp 4559 89
all 4560
imp 4561 89
+ 2912 5
= 4526 4563
imp 4564 89
all 4565
imp 4566 89
imp 4562 4567
imp 4558 4568
+ 4468 1
= 4570 4468
imp 4571 89
all 4572
imp 4573 89
+ 4468 17
+ 4575 1
+ 4468 5
= 4576 4577
imp 4578 89
all 4579
imp 4580 89
imp 108 4581
imp 4574 4582
all 4583
* 975 213
+ 4585 1
= 4586 112
imp 4587 89
all 4588
imp 4589 89
+ 4585 17
+ 4591 1
= 4592 135
imp 4593 89
all 4594
imp 4595 89
imp 108 4596
imp 4590 4597
all 4598
all 4599
spec 144 219 900
spec 4600 219 4601
spec 4584 234 4602
spec 4569 211 4603
spec 92 219 900
mp 4553 4604 4605
mp 218 4606 900
mp 4516 4548 4607
mp 4496 4510 4608
+ 508 1
= 4610 4257
imp 4611 89
all 4612
imp 4613 89
= 4488 508
imp 4615 89
all 4616
imp 4617 89
= 4502 4451
imp 4619 89
all 4620
imp 4621 89
+ 4451 1
= 4623 5
imp 4624 89
all 4625
imp 4626 89
imp 4627 4506
imp 4622 4628
+ 4468 732
+ 4630 1
= 4631 17
imp 4632 89
all 4633
imp 4634 89
= 4631 5
imp 4636 89
all 4637
imp 4638 89
imp 108 4639
imp 4635 4640
all 4641
spec 125 3797 900
spec 4642 222 4643
spec 4629 223 4644
* 214 159
+ 4646 1
= 4647 508
imp 4648 89
all 4649
imp 4650 89
= 4488 4646
imp 4652 89
all 4653
imp 4654 89
* 464 234
= 4502 4656
imp 4657 89
all 4658
imp 4659 89
+ 4656 1
= 4661 5
imp 4662 89
all 4663
imp 4664 89
imp 4665 4506
imp 4660 4666
spec 4642 3793 4643
spec 4667 222 4668
= 3797 3793
= 4487 1
imp 4671 4506
spec 110 3797 900
spec 4672 3793 4673
= 1 4646
mulS 211 5
law 4676
refl 3793
law 4678
subst 4675 3793 3797 4677 4679
mp 4670 4674 4680
mp 4655 4669 4681
= 4661 1193
imp 4683 89
all 4684
imp 4685 89
imp 2739 4686
imp 2911 4687
= 4346 732
imp 4689 89
all 4690
imp 4691 89
* 732 17
+ 4693 1
= 4694 915
imp 4695 89
all 4696
imp 4697 89
imp 108 4698
imp 4692 4699
all 4700
+ 975 1
= 4702 112
imp 4703 89
all 4704
imp 4705 89
* 975 17
+ 4707 1
= 4708 148
imp 4709 89
all 4710
imp 4711 89
imp 108 4712
imp 4706 4713
all 4714
all 4715
spec 157 211 900
spec 4716 211 4717
spec 4701 6 4718
spec 4688 1 4719
mp 2907 4720 2945
mp 195 4721 900
mp 4651 4682 4722
mp 4618 4645 4723
= 223 223
spec 4612 17 900
mp 4725 4726 4374
intro 4727
mp 4614 4724 4728
mp 4492 4609 4729
mp 4447 4486 4730
= 223 220
= 4257 1
imp 4733 4461
spec 110 223 900
spec 4734 220 4735
= 1 4234
refl 220
law 4738
subst 4737 220 213 900 4739
subst 4733 213 220 4740 900
mp 4732 4736 4741
mp 4443 4731 4742
mp 4437 4438 4743
intro 4744
imp 187 89
spec 209 1 900
spec 208 5 4747
mp 4746 4748 900
mp 195 4745 4749
intro 4750
dne 4751
intro 4752
intro 4753
intro 4754
gen 4755
gen 4756
gen 4757
gen 4758
gen 4759
gen 4760
mp 233 4431 4761
intro 4762
imp 3072 89
spec 198 1 900
spec 197 5 4765
imp 121 89
imp 4767 4244
spec 189 5 900
spec 4768 1 4769
mp 183 4770 900
mp 187 4766 4771
imp 3071 121
spec 110 5 900
spec 4773 1 4774
subst 3072 1 5 900 3076
mp 104 4775 4776
mp 108 900 4777
intro 4778
mp 4764 4772 4779
intro 4780
gen 4781
gen 4782
mp 210 4763 4783
intro 4784
= 160 17
imp 4786 89
all 4787
imp 4788 89
spec 172 5 900
= 374 17
imp 4791 89
all 4792
imp 4793 89
imp 108 2739
imp 4794 4795
spec 2752 1 2753
spec 4796 5 4797
imp 3071 89
imp 4799 2739
imp 121 4800
spec 198 5 900
spec 4801 1 4802
mp 108 4803 900
mp 191 4804 900
mp 195 4798 4805
mp 187 4806 900
mp 4789 4790 4807
intro 4808
dne 4809
intro 4810
intro 4811
gen 4812
gen 4813
mp 203 4785 4814
intro 4815
spec 181 1 900
mp 175 4817 900
= 212 112
imp 4819 89
all 4820
imp 4821 89
spec 4820 1 900
+ 211 5
= 4824 1
= 1 133
refl 135
law 4827
subst 4826 135 17 900 4828
subst 3205 17 135 4829 3213
= 4824 128
subst 4240 5 176 900 4366
+ 51 4223
+ 112 176
+ 127 6
= 1 4835
= 4835 1
+ 112 435
+ 127 1914
= 4839 1
+ 51 113
+ 127 5
+ 51 4842
= 4843 435
spec 1658 1 1659
refl 4841
law 4846
subst 4844 113 4223 4845 4847
spec 1571 1 1578
subst 4840 4841 4833 4848 4849
= 4835 128
= 6 1
+ 1 51
spec 15 1 900
spec 14 51 4854
+ 5 51
= 1 4856
= 4856 1
+ 1 0
s 4859
+ 5 0
s 4861
= 4862 176
add0 1
law 4864
refl 4860
law 4866
subst 4863 4859 1 4865 4867
addS 1 0
law 4869
subst 4858 4860 176 4868 4870
refl 4853
law 4872
subst 4857 4853 176 4871 4873
subst 4852 4853 435 4855 4874
refl 4834
law 4876
subst 4851 176 435 4875 4877
subst 4837 4838 4833 4850 4878
subst 4836 4834 4833 4879 4877
+ 1631 1
+ 1633 5
= 4882 1
+ 1633 1
= 4884 1570
+ 1914 1
+ 51 8
= 4886 4887
all 4888
spec 23 51 900
spec 4889 112 4890
spec 4885 1 4891
subst 4883 4841 4833 4848 4892
= 4824 13
refl 374
law 4895
subst 4894 234 1631 1679 4896
subst 4825 4881 4833 4893 4897
subst 4825 4833 4834 4880 4898
subst 4831 176 5 4832 4899
subst 4825 135 17 4830 4900
mp 4791 4823 4901
intro 4902
mp 4822 900 4903
intro 4904
gen 4905
mp 179 4818 4906
intro 4907
dne 4908
mp 4794 900 4909
intro 4910
= 112 113
subst 3072 1 0 900 3076
= 1 1664
+ 17 0
add0 17
law 4916
refl 4915
law 4918
subst 4914 4915 17 4917 4919
subst 4912 0 1 4913 4920
subst 1027 25 5 900 4921
mp 37 900 4922
intro 4923
dne 4924
mp 4794 900 4925
intro 4926
mp 175 4911 4927
intro 4928
dne 4929
mp 4794 900 4930
intro 4931
gen 4932
mp 107 900 4933
intro 4934
dne 4935
intro 4936
intro 4937
gen 4938
gen 4939
mp 199 4816 4940
intro 4941
imp 195 89
= 8 159
imp 4944 89
all 4945
imp 4946 89
imp 4943 4947
all 4948
imp 189 4949
all 4950
imp 97 89
= 8 0
imp 4953 89
all 4954
imp 4955 89
imp 4952 4956
all 4957
ind 189
mp 97 900 3861
intro 4960
dne 4961
intro 4962
gen 4963
mp 4958 4959 4964
= 25 234
imp 4966 89
all 4967
imp 4968 89
= 8 211
imp 4970 89
all 4971
imp 4972 89
spec 166 1 900
spec 165 17 4974
imp 1715 89
= 8 127
imp 4977 89
all 4978
imp 4979 89
imp 4976 4980
spec 4981 1 900
= 212 6
imp 4983 89
all 4984
imp 4985 89
imp 1715 4986
spec 166 17 900
spec 4987 1 4988
mp 121 4989 900
subst 2749 176 5 4832 4990
mp 4794 900 4991
intro 4992
mp 4767 4982 4993
mp 4244 4975 4994
subst 4973 176 5 4832 4995
mp 4969 900 4996
intro 4997
gen 4998
mp 179 4818 4999
intro 5000
dne 5001
mp 4947 900 5002
intro 5003
= 8 234
imp 5005 89
all 5006
imp 5007 89
spec 97 6 900
subst 5008 0 1 4913 5009
mp 4947 900 5010
intro 5011
mp 175 5004 5012
intro 5013
dne 5014
intro 5015
gen 5016
intro 5017
gen 5018
mp 4951 4965 5019
mp 190 4942 5020
intro 5021
= 176 0
imp 5023 89
= 6 176
imp 5025 89
all 5026
imp 5027 89
imp 5024 5028
imp 181 5029
all 5030
= 0 0
imp 5032 89
= 0 176
imp 5034 89
all 5035
imp 5036 89
imp 5033 5037
ind 181
refl 0
law 5040
mp 5032 900 5041
intro 5042
dne 5043
intro 5044
mp 5038 5039 5045
= 176 176
spec 5026 1 900
refl 176
law 5049
mp 5047 5048 5050
intro 5051
intro 5052
intro 5053
gen 5054
mp 5031 5046 5055
mp 182 5022 5056
intro 5057
nz 1
law 5059
+ 5 176
= 5061 4861
+ 1 6
= 5063 4859
= 6 0
imp 5064 5065
+ 1 159
= 5067 13
= 159 5
imp 5068 5069
all 5070
spec 46 176 900
spec 5071 0 5072
spec 5066 5 5073
+ 17 6
= 5075 1
+ 159 5
= 5077 1
= 1 4915
add0 5
law 5080
refl 4861
law 5082
subst 5079 4861 5 5081 5083
subst 5078 5 4861 5084 900
+ 51 13
= 1 5077
+ 51 17
+ 5088 5
= 5089 1
+ 51 18
= 5091 435
= 25 42
spec 15 5 900
spec 5093 1 5094
refl 4887
law 5096
subst 5092 8 13 5095 5097
+ 5088 1
+ 51 25
= 5099 5100
spec 4889 5 4890
spec 5101 1 5102
subst 5090 4887 5086 5098 5103
= 5077 13
spec 5093 51 5094
+ 17 51
= 1 5107
= 5107 1
s 4915
= 5110 176
refl 4862
law 5112
subst 5111 4861 5 5081 5113
addS 5 0
law 5115
subst 5109 4862 6 5114 5116
refl 4856
law 5118
subst 5108 4856 6 5117 5119
subst 3737 4856 1914 5106 5120
refl 7
law 5122
subst 5105 6 1914 5121 5123
subst 5078 4886 5086 5104 5124
subst 5087 7 5086 5125 5123
+ 5 435
+ 17 1914
= 5128 1
+ 17 435
= 5130 5100
+ 112 8
+ 5 113
= 5132 5133
all 5134
spec 34 5 900
spec 5135 51 5136
spec 5131 1 5137
subst 5129 4887 5086 5098 5138
= 5075 25
refl 5061
law 5141
subst 5140 176 435 4875 5142
subst 5076 5127 5086 5139 5143
subst 5076 5086 7 5126 5144
subst 5076 7 4861 5085 5145
mp 5062 5074 5146
mp 5023 5060 5147
mp 89 900 5148
intro 5149
gen 5150
mp 170 900 5151
intro 5152
dne 5153
intro 5154
gen 5155
mp 173 5058 5156
intro 5157
= 374 159
imp 5159 89
all 5160
imp 5161 89
spec 5160 1 900
+ 234 5
= 5164 176
= 1 135
refl 25
law 5167
subst 5166 25 5 900 5168
subst 4240 5 25 5169 4366
= 5164 1
+ 51 42
s 25
s 135
= 1 5174
= 5174 1
+ 42 51
+ 5 112
+ 5178 51
= 5179 1
+ 1 5088
= 5127 4887
spec 34 1 900
spec 33 51 5183
spec 5182 17 5184
+ 1 5107
+ 5 1656
= 5187 8
= 113 4223
spec 15 17 900
spec 5189 51 5190
refl 5186
law 5192
subst 5188 5107 5088 5191 5193
+ 5178 1
= 5195 5133
spec 23 1 900
spec 22 17 5197
spec 5196 51 5198
subst 5180 5186 5181 5194 5199
subst 5180 5181 5172 5185 5200
s 42
= 1 5179
+ 42 0
s 5204
+ 5178 0
s 5206
= 5207 176
add0 42
law 5209
refl 5205
law 5211
subst 5208 5204 42 5210 5212
addS 42 0
law 5214
subst 5180 5205 5202 5213 5215
refl 5177
law 5217
subst 5203 5177 5202 5216 5218
= 5174 176
spec 5189 1 5190
refl 5173
law 5222
subst 5220 25 42 5221 5223
subst 5176 5202 5177 5219 5224
subst 5176 5177 5172 5201 5225
subst 5175 5173 5172 5226 5223
+ 1631 5
= 5228 1
+ 51 135
= 5230 435
refl 5100
law 5232
subst 5231 25 42 5221 5233
= 4881 4841
spec 4889 17 4890
spec 5235 1 5236
subst 5229 5100 5172 5234 5237
= 5164 13
= 234 1
= 1 1656
= 1656 1
= 1665 176
refl 5110
law 5244
subst 5243 4915 17 4917 5245
addS 17 0
law 5247
subst 5242 5110 159 5246 5248
refl 5107
law 5250
subst 5241 5107 159 5249 5251
subst 5240 5107 5088 5191 5252
refl 160
law 5254
subst 5239 159 5088 5253 5255
subst 5171 5099 5172 5238 5256
subst 5171 5172 5173 5227 5257
subst 5165 25 5 5170 5258
mp 161 5163 5259
intro 5260
mp 5162 900 5261
intro 5262
gen 5263
mp 107 900 5264
intro 5265
dne 5266
intro 5267
gen 5268
gen 5269
mp 167 5158 5270
intro 5271
+ 1360 1
= 5273 146
imp 5274 89
all 5275
imp 5276 89
+ 1687 1
= 5278 1360
imp 5279 89
all 5280
imp 5281 89
* 5 112
+ 5283 1860
+ 1360 5284
= 5285 146
spec 5280 5284 900
* 17 127
+ 5288 64
+ 1687 5289
= 5290 636
+ 350 17
= 1 5292
refl 1596
law 5294
subst 5293 1596 127 900 5295
subst 4198 127 1596 5296 4200
* 5292 5
+ 5288 5298
+ 1687 5299
* 5292 1
= 5300 5301
= 1 4842
refl 113
law 5304
subst 5303 113 17 900 5305
subst 3205 17 113 5306 3213
= 5300 1
* 112 213
+ 5283 5309
+ 1220 5310
+ 64 5311
* 1596 113
* 5292 4842
= 1 5314
= 5314 1
+ 5 213
* 5317 4223
+ 17 350
+ 5 127
* 5319 5320
= 5321 1
+ 64 5283
+ 1220 5309
+ 5323 5324
* 5 17
+ 5326 5288
* 127 350
+ 351 5328
+ 5327 5329
= 5330 1
+ 5283 5324
+ 64 5332
+ 5288 5329
+ 5326 5334
+ 5326 1
= 5335 5336
+ 351 1
+ 5288 5338
+ 5288 1
+ 351 5340
= 5339 5341
+ 5309 8
+ 5309 1
+ 5 5344
= 5343 5345
all 5346
spec 34 5283 900
spec 5347 1220 5348
spec 5342 5309 5349
refl 5333
law 5351
subst 5337 5332 5311 5350 5352
+ 5327 1
+ 5326 5340
= 5354 5355
* 17 112
+ 5357 5
+ 5358 1
+ 5357 8
= 5359 5360
all 5361
spec 23 64 900
spec 5362 5283 5363
spec 5356 5324 5364
subst 5331 5333 5312 5353 5365
* 5 4223
* 213 4223
+ 5367 5368
* 17 5320
* 350 5320
+ 5370 5371
= 5372 1
+ 5323 5368
+ 5327 5371
= 5375 5354
= 5371 1
+ 1881 1360
* 350 5
+ 5379 1687
= 5380 1
+ 1220 1360
+ 351 1687
= 5383 5338
spec 2361 112 2362
refl 5382
law 5386
subst 5384 1360 5309 5385 5387
+ 1 1687
= 5380 5389
spec 2361 1 2362
refl 5378
law 5392
subst 5390 1881 1220 5391 5393
subst 5381 5382 5324 5388 5394
* 350 8
+ 5379 1893
= 5396 5397
* 500 8
+ 2372 1861
= 5399 5400
all 5401
spec 74 213 900
spec 5402 1 5403
spec 5398 112 5404
subst 5377 5378 5324 5395 5405
refl 5374
law 5407
subst 5376 5368 5324 5406 5408
+ 1 5371
= 5372 5410
= 5370 1
+ 59 5283
+ 69 5288
+ 1 5288
= 5414 5415
* 1 17
= 70 5417
spec 66 5 900
spec 5418 1 5419
refl 5413
law 5421
subst 5416 59 64 5420 5422
* 112 8
+ 148 1138
= 5424 5425
all 5426
spec 74 5 900
spec 5427 1 5428
spec 72 112 5429
subst 5412 5413 5323 5423 5430
refl 5369
law 5432
subst 5411 5367 5323 5431 5433
subst 5373 5374 5325 5409 5434
* 5319 1
+ 70 1893
= 5436 5437
* 135 1
+ 1138 59
= 5439 5440
all 5441
spec 80 5 900
spec 5442 213 5443
spec 5438 4223 5444
subst 5322 5369 5325 5435 5445
subst 5322 5325 5312 5366 5446
* 5317 113
* 5319 4842
= 5449 5436
refl 5448
law 5451
subst 5450 113 4223 4845 5452
* 1 4842
= 5314 5454
+ 1 350
= 1791 5456
spec 15 213 900
spec 5457 5 5458
refl 5313
law 5460
subst 5455 1596 5317 5459 5461
subst 5316 5448 5318 5453 5462
subst 5316 5318 5312 5447 5463
subst 5315 5313 5312 5464 5461
+ 1220 5283
+ 64 5466
+ 5309 5467
+ 351 5288
+ 5326 5469
+ 5328 5470
= 5471 1
+ 5309 5466
+ 64 5473
+ 5328 5469
+ 5326 5475
= 5476 5336
= 5475 1
+ 5309 5283
+ 1220 5479
+ 5328 5288
+ 351 5481
= 5482 5338
+ 5328 1
+ 1 5328
= 5484 5485
spec 15 5309 900
spec 5486 5283 5487
refl 5480
law 5489
subst 5483 5479 5310 5488 5490
+ 5328 5338
+ 351 5484
= 5492 5493
* 213 500
+ 5495 8
+ 5495 1
+ 5 5497
= 5496 5498
all 5499
spec 34 5309 900
spec 5500 1220 5501
spec 5494 5283 5502
subst 5478 5480 5311 5491 5503
refl 5474
law 5505
subst 5477 5473 5311 5504 5506
+ 5328 5336
+ 5326 5484
= 5508 5509
spec 5500 64 5501
spec 5510 5466 5511
subst 5472 5474 5312 5507 5512
* 1596 1
+ 5283 5514
+ 5309 5515
+ 5328 5299
= 5517 5484
= 5299 1
+ 64 1220
+ 5283 5520
+ 5326 351
+ 5288 5522
= 5523 1
+ 5283 1220
+ 64 5525
+ 5288 351
+ 5326 5527
= 5528 5336
= 5340 5415
spec 15 5283 900
spec 5530 1220 5531
refl 5526
law 5533
subst 5529 5525 5466 5532 5534
+ 5288 5336
= 5536 5355
spec 5347 64 5348
spec 5537 1220 5538
subst 5524 5526 5467 5535 5539
= 5299 5340
= 5298 1
* 5317 1
* 5319 5
= 5544 1
+ 59 1881
+ 69 5379
= 5547 1
+ 64 1881
+ 5326 5379
= 5550 5336
refl 5549
law 5552
subst 5551 1881 1220 5391 5553
+ 1 5379
= 5547 5555
refl 5546
law 5557
subst 5556 59 64 5420 5558
subst 5548 5549 5520 5554 5559
spec 5438 1 5444
subst 5545 5546 5520 5560 5561
= 5298 64
refl 5514
law 5564
subst 5563 1596 5317 5459 5565
subst 5542 5543 5520 5562 5566
refl 5515
law 5568
subst 5541 5514 5520 5567 5569
subst 5519 5521 5467 5540 5570
refl 5516
law 5572
subst 5518 5515 5467 5571 5573
+ 1 5299
= 5300 5575
+ 1360 5515
refl 5577
law 5578
subst 5576 1360 5309 5385 5579
subst 5308 5516 5468 5574 5580
subst 5308 5468 5312 5513 5581
subst 5308 5312 5313 5465 5582
subst 5302 113 17 5307 5583
subst 5291 1596 127 5297 5584
mp 5286 5287 5585
intro 5586
mp 5282 900 5587
intro 5588
gen 5589
mp 116 900 5590
intro 5591
dne 5592
mp 5277 900 5593
intro 5594
gen 5595
mp 131 900 5596
intro 5597
dne 5598
intro 5599
intro 5600
gen 5601
gen 5602
gen 5603
gen 5604
mp 158 5272 5605
intro 5606
+ 213 112
+ 5608 1
= 5609 133
imp 5610 89
all 5611
imp 5612 89
+ 350 127
+ 5614 1
= 5615 5608
imp 5616 89
all 5617
imp 5618 89
+ 5608 8
= 5620 133
spec 5617 8 900
+ 5614 18
= 5623 4223
+ 5292 1
= 5623 5625
= 5623 1
+ 112 213
+ 5 5628
+ 1 5629
+ 1596 113
+ 5292 4842
= 1 5632
= 5632 1
+ 5317 4223
+ 5319 5320
= 5636 1
+ 1 5628
+ 5 5638
spec 5135 1 5136
spec 32 5628 5640
+ 213 4223
+ 5 5642
+ 350 5320
+ 17 5644
= 5645 25
= 5644 1
+ 1 5608
+ 5 5614
= 5649 8
spec 5457 112 5458
refl 5648
law 5652
subst 5650 5608 5628 5651 5653
+ 500 8
+ 5 1585
= 5655 5656
all 5657
spec 34 213 900
spec 5658 1 5659
spec 1793 112 5660
subst 5647 5648 5638 5654 5661
refl 5643
law 5663
subst 5646 5642 5638 5662 5664
+ 5319 1
+ 17 1791
= 5666 5667
+ 135 1
= 5669 5132
all 5670
spec 23 5 900
spec 5671 213 5672
spec 5668 4223 5673
subst 5637 5643 5639 5665 5674
subst 5637 5639 5630 5641 5675
+ 5317 113
+ 5319 4842
= 5678 5666
refl 5677
law 5680
subst 5679 113 4223 4845 5681
+ 1 4842
= 5632 5683
refl 5631
law 5685
subst 5684 1596 5317 5459 5686
subst 5634 5677 5635 5682 5687
subst 5634 5635 5630 5676 5688
subst 5633 5631 5630 5689 5686
+ 5628 13
+ 127 350
+ 5 17
+ 5692 5693
= 5694 1
+ 1 5317
+ 112 5696
+ 5 5319
+ 127 5698
= 5699 1
+ 112 5317
+ 1 5701
+ 127 5319
+ 5 5703
= 5704 8
+ 127 25
+ 17 128
= 5706 5707
spec 1576 5 1577
spec 5708 213 5709
refl 5702
law 5711
subst 5705 5701 5629 5710 5712
+ 127 8
+ 5 128
= 5714 5715
spec 1576 1 1577
spec 5716 5317 5717
subst 5700 5702 5630 5713 5718
+ 213 13
+ 112 5720
+ 350 5693
+ 127 5722
= 5723 128
= 5722 1
+ 1 1596
+ 5 5292
= 5727 8
refl 5726
law 5729
subst 5728 1596 5317 5459 5730
spec 1793 5 5660
subst 5725 5726 5696 5731 5732
refl 5721
law 5734
subst 5724 5720 5696 5733 5735
+ 5692 1
+ 127 1791
= 5737 5738
spec 1599 213 1600
spec 5739 13 5740
subst 5695 5721 5697 5736 5741
subst 5695 5697 5630 5719 5742
+ 5628 8
+ 5692 18
= 5745 5737
refl 5744
law 5747
subst 5746 8 13 5095 5748
+ 1 18
= 5623 5750
refl 5620
law 5752
subst 5751 5608 5628 5651 5753
subst 5627 5744 5691 5749 5754
subst 5627 5691 5630 5743 5755
subst 5627 5630 5631 5690 5756
subst 5626 113 17 5307 5757
subst 5624 1596 127 5297 5758
mp 5621 5622 5759
intro 5760
mp 5619 900 5761
intro 5762
gen 5763
mp 116 900 5764
intro 5765
dne 5766
mp 5613 900 5767
intro 5768
gen 5769
mp 131 900 5770
intro 5771
dne 5772
intro 5773
intro 5774
gen 5775
gen 5776
gen 5777
gen 5778
mp 145 5607 5779
intro 5780
= 128 17
imp 5782 89
all 5783
imp 5784 89
= 1573 112
imp 5786 89
all 5787
imp 5788 89
= 5714 17
spec 5787 8 900
+ 213 18
= 5792 1
= 5792 13
= 1 127
+ 213 17
= 1 5796
refl 4842
law 5798
subst 5797 4842 112 900 5799
refl 112
law 5801
subst 5795 112 4842 5800 5802
+ 1 5320
+ 4842 1
+ 5796 5
= 1 5806
= 5806 1
+ 5320 1
+ 17 213
+ 5810 5
= 5811 1
+ 5 1657
spec 32 127 5640
+ 17 1596
= 5815 25
spec 2263 1 2264
refl 5715
law 5818
subst 5816 128 1657 5817 5819
+ 5810 1
+ 17 1573
= 5821 5822
spec 5671 127 5672
spec 5823 1 5824
subst 5812 5715 5813 5820 5825
subst 5812 5813 5804 5814 5826
= 5806 13
spec 2263 5 2264
refl 5805
law 5830
subst 5828 4842 5320 5829 5831
subst 5808 5809 5804 5827 5832
subst 5807 5805 5804 5833 5831
+ 127 13
+ 213 5693
= 5836 1
+ 5 5796
= 5838 8
refl 5683
law 5840
subst 5839 4842 5320 5829 5841
spec 1794 1 1795
spec 1575 5 5843
subst 5837 5683 5804 5842 5844
= 5792 1573
refl 5714
law 5847
subst 5846 8 13 5095 5848
subst 5793 5835 5804 5845 5849
subst 5793 5804 5805 5834 5850
subst 5794 4842 112 5803 5851
subst 5793 113 17 5307 5852
mp 5790 5791 5853
intro 5854
mp 5789 900 5855
intro 5856
gen 5857
mp 116 900 5858
intro 5859
dne 5860
mp 5785 900 5861
intro 5862
gen 5863
mp 116 900 5864
intro 5865
dne 5866
intro 5867
intro 5868
gen 5869
gen 5870
gen 5871
mp 126 5781 5872
intro 5873
= 4861 1
spec 106 0 900
= 4915 1
subst 5877 5 1 900 5081
mp 5875 5876 5878
intro 5879
intro 5880
gen 5881
gen 5882
mp 111 5874 5883
intro 5884
= 4853 176
spec 100 51 900
= 1 6
subst 5888 176 435 4875 5050
subst 4858 435 176 5889 4855
mp 5886 5887 5890
intro 5891
gen 5892
mp 103 5885 5893
intro 5894
spec 95 1 900
spec 3 1 900
mp 3 5896 5897
intro 5898
gen 5899
mp 98 5895 5900
intro 5901
= 4859 1
spec 90 0 900
mp 5903 5904 4865
intro 5905
gen 5906
mp 93 5902 5907
intro 5908
* 69 176
* 5 176
* 17 5911
= 5910 5912
imp 84 5913
all 5914
* 59 0
* 1 0
* 5 5917
= 5916 5918
ind 84
* 69 0
= 5921 1
= 0 1
* 5 0
* 17 0
= 5925 70
= 1 5924
mul0 1
law 5928
refl 5917
law 5930
subst 5927 5917 0 5929 5931
refl 5924
law 5933
subst 5926 0 5917 5932 5934
= 1 5925
mul0 5
law 5937
subst 5936 5924 0 5938 5934
subst 5923 5924 5918 5935 5939
mul0 59
law 5941
subst 5922 0 5918 5940 5942
mp 5919 5920 5943
* 888 6
= 5945 1
+ 82 69
* 888 5
+ 5948 888
= 5949 1
+ 83 69
* 112 69
+ 5952 888
= 5953 1
+ 59 5
* 17 5955
+ 69 17
* 112 5957
= 5958 1138
* 17 6
= 1 5960
mulS 5 1
law 5962
refl 5911
law 5964
subst 5961 5911 5955 5963 5965
refl 5956
law 5967
subst 5959 5955 5911 5966 5968
= 1 5958
+ 69 1
* 112 5971
+ 5952 1138
= 5972 5973
* 127 8
* 127 5
+ 5976 1860
= 5975 5977
all 5978
spec 74 17 900
spec 5979 59 5980
spec 5974 5 5981
subst 5970 5956 5951 5982 5968
subst 5954 5956 5912 5969 5983
+ 1 888
= 5949 5985
refl 5947
law 5987
subst 5986 82 83 900 5988
subst 5950 5951 5912 5984 5989
mulS 69 1
law 5991
subst 5946 5947 5912 5990 5992
intro 5993
gen 5994
mp 5915 5944 5995
gen 5996
gen 5997
mp 87 5909 5998
intro 5999
+ 112 17
* 6001 5
= 6002 1
* 1 18
* 5 6001
= 6005 1
+ 5417 64
+ 5283 5326
= 6008 1
+ 70 64
+ 148 5326
+ 148 1
= 6011 6012
spec 66 1 900
spec 65 5 6014
refl 6010
law 6016
subst 6013 64 59 6015 6017
+ 1 5326
= 6008 6019
spec 65 17 6014
refl 6007
law 6022
subst 6020 5417 70 6021 6023
subst 6009 6010 77 6018 6024
* 5 113
+ 5283 59
= 6026 6027
spec 73 17 1762
spec 6028 5 6029
subst 6006 6007 77 6025 6030
* 6001 1
* 1 6001
= 6032 6033
spec 66 18 900
spec 6034 1 6035
subst 6003 6004 77 6031 6036
gen 6037
gen 6038
gen 6039
mp 81 6000 6040
intro 6041
* 17 5061
* 17 176
+ 69 6044
= 6043 6045
imp 72 6046
all 6047
* 5 4859
+ 59 5924
= 6049 6050
ind 72
* 17 4861
= 6053 1
= 69 1
+ 59 0
+ 69 0
= 6057 5971
refl 6056
law 6059
subst 6058 0 5924 5939 6060
= 1 6057
add0 59
law 6063
subst 6062 6056 59 6064 6060
subst 6055 6056 6050 6061 6065
= 6053 70
refl 6049
law 6068
subst 6067 4859 1 4865 6069
subst 6054 59 6050 6066 6070
mp 6051 6052 6071
* 112 5075
= 6073 1
* 17 9
s 18
* 112 6076
= 6077 1
+ 68 17
* 112 18
+ 6080 112
= 6081 1
+ 71 17
+ 888 148
+ 6084 112
= 6085 1
+ 70 17
+ 69 6087
+ 148 112
+ 888 6089
= 6090 2003
* 112 6
= 1 6092
mulS 17 1
law 6094
refl 6044
law 6096
subst 6093 6044 6087 6095 6097
refl 6088
law 6099
subst 6091 6087 6044 6098 6100
+ 6084 1
+ 888 6012
= 6102 6103
* 127 112
+ 6105 5
+ 6106 1
+ 6105 8
= 6107 6108
all 6109
spec 23 69 900
spec 6110 70 6111
spec 6104 17 6112
subst 6086 6088 6045 6101 6113
= 6081 4223
refl 6079
law 6116
subst 6115 68 71 900 6117
subst 6082 6083 6045 6114 6118
mulS 17 8
law 6120
subst 6078 6079 6045 6119 6121
= 6073 1138
addS 5 1
law 6124
refl 6043
law 6126
subst 6123 5061 9 6125 6127
subst 6074 6075 6045 6122 6128
intro 6129
gen 6130
mp 6048 6072 6131
gen 6132
gen 6133
mp 75 6042 6134
intro 6135
= 5911 3503
imp 65 6137
all 6138
= 5917 48
ind 65
= 5924 1
* 0 5
= 1 6143
spec 49 1 900
refl 48
law 6146
subst 6144 48 0 6145 6147
subst 6142 0 48 6148 5929
mp 6140 6141 6149
= 5960 1
= 5957 1
+ 64 5
* 6 17
= 1 6154
spec 62 1 900
spec 61 5 6156
refl 3503
law 6158
subst 6155 3503 6153 6157 6159
= 5957 42
refl 5955
law 6162
subst 6161 59 64 900 6163
subst 6152 6153 3503 6160 6164
subst 6151 5955 3503 6165 5963
intro 6166
gen 6167
mp 6139 6150 6168
gen 6169
mp 67 6136 6170
intro 6171
* 6 176
+ 5911 176
= 6173 6174
imp 61 6175
all 6176
+ 5917 0
= 3662 6178
ind 61
= 3666 1
+ 5924 0
= 1 6182
add0 5917
law 6184
refl 6178
law 6186
subst 6183 6178 5917 6185 6187
subst 5923 5917 6178 6188 5932
subst 6181 0 6178 6189 3670
mp 6179 6180 6190
* 159 6
= 6192 1
+ 403 159
= 6194 1
+ 60 6
+ 69 5
+ 6197 159
= 6198 1
+ 60 5
s 6200
+ 6197 17
s 6202
= 6203 1
+ 5955 1
s 6205
+ 5957 5
s 6207
= 6208 1
+ 5955 176
+ 5957 6
= 6211 5063
refl 6210
law 6213
subst 6212 5955 5911 5966 6214
= 1 6211
addS 5955 1
law 6217
subst 6216 6210 6206 6218 6214
subst 6209 6210 6174 6215 6219
= 6203 176
+ 6197 1
+ 5971 5
= 6222 6223
+ 888 5
+ 6225 1
+ 2003 5
= 6226 6227
all 6228
spec 29 59 900
spec 6229 1 6230
spec 6224 5 6231
refl 6201
law 6233
subst 6221 6200 6205 6232 6234
subst 6204 6206 6174 6220 6235
addS 60 5
law 6237
subst 6199 6201 6174 6236 6238
= 6194 5067
subst 6240 58 60 900 3812
subst 6195 6196 6174 6239 6241
mulS 6 1
law 6243
subst 6193 3810 6174 6242 6244
intro 6245
gen 6246
mp 6177 6191 6247
gen 6248
mp 63 6172 6249
intro 6250
* 51 176
= 6252 176
imp 56 6253
all 6254
* 51 0
= 6256 0
ind 56
mul0 51
law 6259
mp 6257 6258 6260
* 51 6
= 6262 1
+ 55 51
+ 331 51
= 6265 1
+ 55 0
s 6267
+ 331 0
s 6269
= 6270 1
s 55
= 332 176
refl 6272
law 6274
subst 6273 55 1 900 6275
= 6270 176
add0 55
law 6278
refl 6268
law 6280
subst 6277 6267 55 6279 6281
subst 6271 6272 176 6276 6282
addS 55 0
law 6284
subst 6266 6268 176 6283 6285
mulS 51 1
law 6287
subst 6263 6264 176 6286 6288
intro 6289
gen 6290
mp 6255 6261 6291
mp 57 6251 6292
intro 6293
= 1751 1
+ 5917 1
+ 5924 5
= 6297 1
= 6297 13
refl 6296
law 6300
subst 6299 5917 0 5929 6301
subst 6298 2 1 5897 6302
mulS 1 0
law 6304
subst 6295 6296 1 6303 6305
gen 6306
mp 54 6294 6307
intro 6308
* 0 176
= 6310 0
imp 49 6311
all 6312
* 0 0
= 6314 0
ind 49
mul0 0
law 6317
mp 6315 6316 6318
* 0 6
= 6320 1
+ 48 0
+ 6143 0
= 6323 1
add0 48
law 6325
subst 6324 48 0 900 6326
mulS 0 1
law 6328
subst 6321 6322 0 6327 6329
intro 6330
gen 6331
mp 6313 6319 6332
mp 50 6309 6333
intro 6334
= 113 25
imp 6336 3203
= 128 8
= 127 5
imp 6338 6339
all 6340
spec 40 17 900
spec 6341 5 6342
spec 6337 1 6343
= 135 1
= 5178 1
spec 14 5 4854
subst 6346 13 8 6347 900
subst 6345 42 8 6348 5221
mp 36 6344 6349
intro 6350
gen 6351
gen 6352
gen 6353
mp 47 6335 6354
intro 6355
+ 17 176
= 6357 5061
imp 6358 37
imp 38 6359
all 6360
= 4861 4859
imp 6362 104
ind 38
subst 5877 4859 1 4865 900
subst 3071 4861 1 6365 5084
intro 6366
mp 6363 6364 6367
= 5173 9
inj 25 8
law 6370
+ 112 6
= 6372 1
subst 6373 5061 9 6125 900
= 1 6372
addS 17 1
law 6376
refl 6357
law 6378
subst 6375 6357 5173 6377 6379
subst 5176 6357 9 6374 6380
mp 6369 6371 6381
mp 36 900 6382
intro 6383
intro 6384
gen 6385
mp 6361 6368 6386
gen 6387
gen 6388
mp 41 6356 6389
intro 6390
+ 112 18
= 6392 1
+ 6001 5
= 6394 1
+ 5693 1
+ 17 112
+ 6397 1
+ 17 113
= 6398 6399
spec 5671 17 5672
spec 6400 1 6401
= 6394 13
spec 5189 5 5190
refl 19
law 6405
subst 6403 18 5693 6404 6406
subst 6395 6396 31 6402 6407
= 1 6394
+ 6001 1
+ 112 25
= 6410 6411
= 5805 5714
all 6413
spec 23 17 900
spec 6414 5 6415
spec 6412 1 6416
subst 6409 19 20 6417 6406
subst 6393 19 31 6408 6418
gen 6419
gen 6420
gen 6421
mp 35 6391 6422
intro 6423
+ 17 13
+ 135 17
= 1 6426
spec 6414 1 6415
spec 5670 5 6428
refl 26
law 6430
subst 6427 26 6425 6429 6431
= 6392 113
refl 20
law 6434
subst 6433 8 13 5095 6435
subst 6393 6425 26 6432 6436
subst 6395 20 26 6437 6417
gen 6438
gen 6439
gen 6440
mp 30 6424 6441
intro 6442
+ 18 176
+ 17 5061
= 6444 6445
imp 21 6446
all 6447
+ 8 0
+ 5 4859
= 6449 6450
ind 21
+ 18 0
= 6453 1
= 18 25
= 1 4861
refl 4859
law 6457
subst 6456 4859 1 4865 6458
refl 8
law 6460
subst 6455 1 4859 6459 6461
add0 8
law 6463
subst 6454 8 6450 6462 6464
mp 6451 6452 6465
+ 6001 6
= 6467 1
s 19
s 6394
= 6470 1
s 20
s 6392
= 6473 1
+ 17 9
+ 112 6076
= 6476 113
= 1 5075
subst 6478 5061 9 6125 5142
refl 6475
law 6480
subst 6477 9 5061 6479 6481
= 1 6476
addS 17 8
law 6484
subst 6483 6475 6472 6485 6481
subst 6474 6475 6445 6482 6486
= 6470 176
refl 6469
law 6489
subst 6488 19 20 900 6490
subst 6471 6472 6445 6487 6491
addS 18 1
law 6493
subst 6468 6469 6445 6492 6494
intro 6495
gen 6496
mp 6448 6466 6497
gen 6498
gen 6499
mp 24 6443 6500
intro 6501
+ 176 5
= 5061 6503
imp 14 6504
all 6505
= 4859 2
ind 14
+ 0 5
= 1 6509
refl 2
law 6511
subst 6510 2 1 5897 6512
subst 5875 1 2 6513 4865
mp 6507 6508 6514
= 6076 1
s 13
+ 6 17
= 1 6518
spec 11 1 900
spec 10 5 6520
refl 6503
law 6522
subst 6519 6503 6517 6521 6523
= 6076 176
refl 9
law 6526
subst 6525 8 13 900 6527
subst 6516 6517 6503 6524 6528
subst 5076 9 6503 6529 6125
intro 6530
gen 6531
mp 6506 6515 6532
gen 6533
mp 16 6502 6534
intro 6535
+ 6 176
s 5061
= 6537 6538
imp 10 6539
all 6540
+ 176 0
= 6542 4860
ind 10
+ 6 0
= 6545 1
subst 5025 1 4859 6459 5050
add0 176
law 6548
subst 6546 176 4860 6547 6549
mp 6543 6544 6550
+ 159 6
= 6552 1
s 7
s 5077
= 6555 1
s 9
s 6076
= 6558 176
refl 6557
law 6560
subst 6559 9 5061 6479 6561
= 6555 176
refl 6554
law 6564
subst 6563 7 9 900 6565
subst 6556 6557 6538 6562 6566
addS 6 1
law 6568
subst 6553 6554 6538 6567 6569
intro 6570
gen 6571
mp 6541 6551 6572
gen 6573
mp 12 6536 6574
intro 6575
+ 0 176
= 6577 176
imp 3 6578
all 6579
+ 0 0
= 6581 0
ind 3
add0 0
law 6584
mp 6582 6583 6585
+ 0 6
= 6587 1
s 2
s 6509
= 6590 176
refl 6589
law 6592
subst 6591 2 1 900 6593
addS 0 1
law 6595
subst 6588 6589 176 6594 6596
intro 6597
gen 6598
mp 6580 6586 6599
mp 4 6576 6600"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n0 + n3)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n0 + n3)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n0 + n3)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((n0 + n3) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 + n6) = (n2 * n4)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n0 + n3))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n0 + n3)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n0 + n3)) * n7))) + n5)))))))) → ((∃ n6 : Nat, (((n0 + n3) + n6) = n1)) → (∃ n6 : Nat, ((n5 + n6) = (n2 * n4))))))))))))) :=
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
