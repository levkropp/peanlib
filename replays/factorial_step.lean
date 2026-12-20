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
s 25
= 24 102
imp 103 9
all 104
imp 105 9
imp 106 68
all 107
all 108
* 74 32
s 110
+ 111 3
s 74
* 113 5
s 114
= 112 115
imp 116 9
all 117
imp 118 9
* 3 115
+ 120 110
= 13 121
imp 122 9
all 123
imp 124 9
imp 125 9
imp 119 126
imp 127 9
imp 128 9
imp 109 129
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
imp 101 140
all 141
all 142"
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
hyp
s 519
= 169 810
imp 811 89
all 812
imp 813 89
imp 814 794
all 815
all 816
* 563 127
s 818
+ 819 1
s 563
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
s 690
= 169 849
imp 850 89
all 851
imp 852 89
imp 853 794
all 854
all 855
s 512
* 857 364
s 858
+ 859 1
s 857
* 861 5
s 862
= 860 863
imp 864 89
all 865
imp 866 89
* 1 863
+ 868 858
= 17 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 867 874
imp 875 89
imp 876 89
imp 856 877
imp 878 89
imp 879 89
imp 774 880
imp 881 89
imp 882 89
all 883
imp 884 89
imp 885 89
all 886
imp 887 89
= 7 381
imp 889 89
all 890
imp 891 89
* 1 381
+ 893 5
= 512 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 892 899
imp 900 89
imp 901 325
imp 853 902
all 903
all 904
imp 905 89
imp 876 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
s 810
* 914 5
s 915
= 665 916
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
s 723
= 169 930
imp 931 89
all 932
imp 933 89
imp 528 325
imp 934 935
all 936
all 937
imp 938 89
imp 929 939
imp 940 89
imp 941 89
all 942
imp 943 89
imp 944 89
all 945
imp 946 89
* 283 17
= 723 692
imp 949 89
all 950
imp 951 89
imp 952 89
imp 689 953
imp 954 89
imp 955 325
imp 683 956
all 957
all 958
imp 959 89
imp 679 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 965 89
all 966
imp 967 89
all 968
all 969
spec 715 5 809
spec 970 1 971
spec 713 283 972
spec 947 948 973
imp 934 794
all 975
all 976
* 810 512
s 978
+ 979 1
= 980 916
imp 981 89
all 982
imp 983 89
+ 921 978
= 17 985
imp 986 89
all 987
imp 988 89
imp 989 89
imp 984 990
imp 991 89
imp 992 89
imp 977 993
imp 994 89
imp 995 89
imp 774 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
v n10
s 1005
= 169 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 794
all 1011
all 1012
* 849 519
s 1014
+ 1015 1
s 849
* 1017 5
s 1018
= 1016 1019
imp 1020 89
all 1021
imp 1022 89
* 1 1019
+ 1024 1014
= 17 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1023 1030
imp 1031 89
imp 1032 89
imp 1013 1033
imp 1034 89
imp 1035 89
imp 774 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
= 112 767
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
imp 765 1049
imp 1050 89
= 364 318
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 307 1056
imp 1057 89
= 364 786
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 784 1063
imp 1064 89
imp 1058 1065
imp 934 1066
all 1067
all 1068
= 112 985
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 984 1074
imp 1075 89
imp 1076 89
imp 1069 1077
imp 1078 89
imp 1079 89
imp 1051 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
spec 1042 5 809
spec 1083 1 809
* 51 112
s 1088
= 759 1089
imp 1090 89
all 1091
imp 1092 89
* 1 1089
+ 1094 51
= 127 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1093 1100
imp 1101 89
= 216 857
imp 1103 89
all 1104
imp 1105 89
= 216 810
imp 1107 89
all 1108
imp 1109 89
* 51 127
s 1111
= 7 1112
imp 1113 89
all 1114
imp 1115 89
* 1 1112
+ 1117 5
= 364 1118
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 1116 1123
imp 1124 89
* 51 17
s 1126
= 7 1127
imp 1128 89
all 1129
imp 1130 89
* 1 1127
+ 1132 5
= 112 1133
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
imp 1131 1138
imp 1139 89
imp 1125 1140
imp 1110 1141
spec 904 0 809
spec 1142 51 1143
spec 220 364 809
mp 1106 1144 1145
mp 1102 1146 809
mp 774 809 1147
= 5 519
imp 1149 89
= 169 690
imp 1151 89
all 1152
imp 1153 89
* 778 364
s 1155
= 777 1156
imp 1157 89
all 1158
imp 1159 89
* 1 1156
+ 1161 775
= 512 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1160 1167
imp 1168 89
+ 778 1
= 1170 849
imp 1171 89
all 1172
imp 1173 89
s 283
+ 1175 1
= 1176 930
imp 1177 89
all 1178
imp 1179 89
* 1175 512
s 1181
= 7 1182
imp 1183 89
all 1184
imp 1185 89
* 1 1182
+ 1187 5
= 519 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1186 1193
imp 1194 89
* 1175 127
s 1196
= 7 1197
imp 1198 89
all 1199
imp 1200 89
* 1 1197
+ 1202 5
= 364 1203
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
imp 1201 1208
imp 1209 89
imp 1195 1210
imp 1180 1211
imp 699 901
imp 1010 1213
all 1214
spec 1215 6 809
spec 1212 58 1216
= 665 5
imp 1218 89
all 1219
imp 1220 89
= 1176 6
imp 1222 89
all 1223
imp 1224 89
imp 1221 1225
spec 175 6 809
spec 1226 519 1227
mp 1154 1228 809
mp 1174 1217 1229
= 665 723
imp 1231 89
all 1232
imp 1233 89
* 283 512
s 1235
= 7 1236
imp 1237 89
all 1238
imp 1239 89
* 1 1236
+ 1241 5
= 519 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1240 1247
imp 1248 89
* 283 5
s 1250
+ 1251 1
= 1252 1182
imp 1253 89
all 1254
imp 1255 89
+ 1187 1250
= 519 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1256 1262
imp 1263 89
imp 1249 1264
imp 1234 1265
= 169 1005
imp 1267 89
all 1268
imp 1269 89
* 778 519
s 1271
= 777 1272
imp 1273 89
all 1274
imp 1275 89
* 1 1272
+ 1277 775
= 690 1278
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 1276 1283
imp 1284 89
imp 699 1285
imp 1270 1286
all 1287
spec 1288 5 809
spec 1266 1 1289
mp 1154 1290 809
all 1215
v n11
s 1293
= 169 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 733
all 1299
all 1300
= 665 930
imp 1302 89
all 1303
imp 1304 89
imp 624 1249
imp 1305 1306
imp 1301 1307
v n12
s 1309
= 169 1310
imp 1311 89
all 1312
imp 1313 89
* 168 723
s 1315
= 7 1316
imp 1317 89
all 1318
imp 1319 89
* 1 1316
+ 1321 5
= 1005 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1320 1327
imp 1328 89
imp 1329 699
imp 1314 1330
all 1331
all 1332
imp 901 699
imp 1010 1334
imp 1333 1335
all 1336
* 168 1005
s 1338
= 7 1339
imp 1340 89
all 1341
imp 1342 89
* 1 1339
+ 1344 5
= 1293 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 1343 1350
imp 1351 89
imp 1352 732
imp 511 1353
all 1354
all 1355
imp 528 732
imp 740 1357
imp 1356 1358
all 1359
all 1360
* 168 1293
s 1362
= 7 1363
imp 1364 89
all 1365
imp 1366 89
* 1 1363
+ 1368 5
= 1309 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1367 1374
imp 1375 89
= 1005 521
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 518 1381
imp 1382 89
imp 1376 1383
imp 511 1384
all 1385
all 1386
= 690 643
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 641 1392
imp 1393 89
imp 1394 1329
imp 740 1395
imp 1387 1396
all 1397
all 1398
all 1399
* 168 1309
s 1401
= 7 1402
imp 1403 89
all 1404
imp 1405 89
v n13
* 1 1402
+ 1408 5
= 1407 1409
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
imp 1406 1414
imp 1415 89
imp 1416 528
imp 511 1417
all 1418
all 1419
imp 747 1352
imp 740 1421
imp 1420 1422
all 1423
all 1424
all 1425
all 1426
v n14
= 1428 725
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 722 1433
imp 1434 89
imp 1435 528
imp 511 1436
all 1437
all 1438
= 1309 521
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
imp 518 1444
imp 1445 89
imp 747 1446
imp 740 1447
imp 1439 1448
all 1449
all 1450
all 1451
all 1452
all 1453
spec 756 364 809
spec 1454 127 1455
spec 1427 112 1456
spec 1400 17 1457
spec 1361 810 1458
spec 1337 5 1459
spec 1308 1 1460
mp 1292 1461 809
mp 853 1462 809
mp 325 1463 809
mp 901 1291 1464
mp 1169 1230 1465
intro 1466
= 25 690
imp 1468 89
all 1469
imp 1470 89
= 17 1
imp 1472 89
imp 1473 1221
imp 121 1474
spec 210 5 809
spec 1475 519 1476
= 665 6
imp 1478 89
all 1479
imp 1480 89
imp 1481 121
spec 252 5 809
spec 1482 519 1483
mp 853 1484 809
mp 1471 1477 1485
mp 1150 1486 809
mp 1154 1467 1487
mp 793 809 1488
intro 1489
* 6 17
s 1491
+ 1492 1
s 6
* 1494 127
s 1495
= 1493 1496
imp 1497 89
all 1498
imp 1499 89
* 1 1496
+ 1501 1491
= 364 1502
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
imp 1500 1507
imp 1508 89
= 1 17
refl 5
law 1511
subst 1510 5 519 809 1512
* 930 5
s 1514
+ 1515 1
s 930
* 1517 127
s 1518
= 1516 1519
imp 1520 89
all 1521
imp 1522 89
* 1 1519
+ 1524 1514
= 364 1525
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
imp 1523 1530
imp 1531 89
* 849 112
s 1533
= 7 1534
imp 1535 89
all 1536
imp 1537 89
* 1 1534
+ 1539 5
= 127 1540
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
imp 1538 1545
imp 1546 89
+ 810 1
= 1548 1534
imp 1549 89
all 1550
imp 1551 89
+ 1539 519
= 127 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1552 1558
imp 1559 89
+ 849 1
* 930 127
s 1562
= 1561 1563
imp 1564 89
all 1565
imp 1566 89
* 1 1563
+ 1568 690
= 364 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1567 1574
imp 1575 89
= 7 1563
imp 1577 89
all 1578
imp 1579 89
+ 1568 5
= 364 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
imp 1580 1586
imp 1587 89
= 519 1
imp 1588 1589
imp 1576 1590
* 1006 364
s 1592
= 169 1593
imp 1594 89
all 1595
imp 1596 89
* 1 1593
+ 1598 17
= 512 1599
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 1597 1604
imp 1605 89
= 7 1593
imp 1607 89
all 1608
imp 1609 89
+ 1598 5
= 512 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1610 1616
imp 1617 89
imp 1618 104
imp 1606 1619
all 1620
= 169 1236
imp 1622 89
all 1623
imp 1624 89
+ 1241 17
= 519 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1625 1631
imp 1632 89
imp 1249 104
imp 1633 1634
all 1635
all 1636
= 690 462
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 460 1642
imp 1643 89
= 690 617
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
imp 616 1649
imp 1650 89
imp 1651 104
imp 1644 1652
all 1653
all 1654
all 1655
spec 630 112 809
spec 1656 17 1657
spec 1637 519 1658
spec 1621 512 1659
spec 1591 1 1660
* 849 364
s 1662
= 1548 1663
imp 1664 89
all 1665
imp 1666 89
* 1 1663
+ 1668 519
= 512 1669
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 1667 1674
imp 1675 89
= 1561 849
imp 1677 89
all 1678
imp 1679 89
+ 930 1
= 1681 930
imp 1682 89
all 1683
imp 1684 89
* 930 512
s 1686
= 7 1687
imp 1688 89
all 1689
imp 1690 89
* 1 1687
+ 1692 5
= 519 1693
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1691 1698
imp 1699 89
imp 1700 1588
imp 1685 1701
spec 1215 519 809
spec 1702 512 1703
spec 92 810 809
mp 1680 1704 1705
mp 1676 1706 809
mp 1560 1661 1707
= 169 425
imp 1709 89
all 1710
imp 1711 89
* 1 425
+ 1713 17
= 364 1714
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1712 1719
imp 1720 89
subst 1721 5 519 809 809
mp 1547 1708 1722
subst 1532 512 1 1723 809
subst 1509 519 5 1513 1724
mp 793 809 1725
intro 1726
mp 1150 1490 1727
intro 1728
dne 1729
intro 1730
intro 1731
gen 1732
gen 1733
mp 856 809 1734
mp 876 1735 809
intro 1736
mp 879 1148 1737
intro 1738
mp 882 1087 1739
intro 1740
mp 1085 1086 1741
intro 1742
intro 1743
mp 905 809 809
intro 1745
intro 1746
mp 907 809 1747
intro 1748
dne 1749
mp 905 1744 1750
intro 1751
mp 876 809 809
intro 1753
intro 1754
mp 907 809 1755
intro 1756
dne 1757
mp 876 1752 1758
intro 1759
mp 908 1760 809
mp 1044 809 1761
intro 1762
gen 1763
mp 910 809 1764
intro 1765
dne 1766
mp 1004 809 1767
intro 1768
gen 1769
mp 913 974 1770
intro 1771
dne 1772
intro 1773
mp 679 809 809
intro 1775
intro 1776
mp 799 809 1777
intro 1778
dne 1779
mp 679 1774 1780
intro 1781
mp 797 809 809
intro 1783
intro 1784
mp 799 809 1785
intro 1786
dne 1787
mp 797 1782 1788
intro 1789
mp 800 809 809
intro 1791
intro 1792
mp 802 809 1793
intro 1794
dne 1795
mp 800 1790 1796
intro 1797
mp 774 809 809
intro 1799
intro 1800
mp 802 809 1801
intro 1802
dne 1803
mp 774 1798 1804
intro 1805
mp 803 1806 809
mp 888 809 1807
intro 1808
gen 1809
mp 805 809 1810
intro 1811
dne 1812
mp 848 809 1813
intro 1814
gen 1815
mp 808 809 1816
intro 1817
dne 1818
intro 1819
gen 1820
gen 1821
intro 1822
* 283 519
s 1824
= 7 1825
imp 1826 89
all 1827
imp 1828 89
* 1 1825
+ 1830 5
= 690 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
imp 1829 1836
imp 1837 89
imp 1838 89
all 1839
imp 732 89
all 1841
imp 1842 89
= 1005 318
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 307 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
all 1853
spec 335 512 809
spec 1854 364 1855
spec 1843 5 1856
= 169 1825
imp 1858 89
all 1859
imp 1860 89
+ 1830 17
= 690 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1861 1867
imp 1868 89
* 561 690
s 1870
= 7 1871
imp 1872 89
all 1873
imp 1874 89
* 1 1871
+ 1876 5
= 723 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1875 1882
imp 1883 89
= 169 384
imp 1885 89
all 1886
imp 1887 89
* 1 384
+ 1889 17
= 512 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 1888 1895
imp 1896 89
= 7 384
imp 1898 89
all 1899
imp 1900 89
+ 1889 5
= 512 1902
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
imp 1901 1907
imp 1908 89
* 561 512
s 1910
= 169 1911
imp 1912 89
all 1913
imp 1914 89
* 1 1911
+ 1916 17
= 519 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1915 1922
imp 1923 89
= 7 1911
imp 1925 89
all 1926
imp 1927 89
+ 1916 5
= 519 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1928 1934
imp 1935 89
imp 1936 104
imp 1924 1937
* 563 519
s 1939
= 169 1940
imp 1941 89
all 1942
imp 1943 89
* 1 1940
+ 1945 17
= 690 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1944 1951
imp 1952 89
= 7 1940
imp 1954 89
all 1955
imp 1956 89
+ 1945 5
= 690 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1957 1963
imp 1964 89
imp 1965 104
imp 1953 1966
all 1967
* 283 690
s 1969
= 169 1970
imp 1971 89
all 1972
imp 1973 89
* 1 1970
+ 1975 17
= 723 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1974 1981
imp 1982 89
= 7 1970
imp 1984 89
all 1985
imp 1986 89
+ 1975 5
= 723 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 104
imp 1983 1996
all 1997
all 1998
= 1005 462
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
imp 460 2004
imp 2005 89
= 1005 617
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 616 2011
imp 2012 89
imp 2013 104
imp 2006 2014
all 2015
all 2016
all 2017
spec 630 364 809
spec 2018 127 2019
spec 1999 17 2020
spec 1968 1 2021
spec 1938 5 2022
= 665 127
imp 2024 89
all 2025
imp 2026 89
= 562 364
imp 2028 89
all 2029
imp 2030 89
imp 1884 1936
imp 2031 2032
imp 683 1330
all 2034
spec 2035 17 809
spec 2033 1 2036
mp 2027 2037 809
mp 1838 2038 809
mp 1909 2023 2039
mp 1897 2040 809
subst 1884 1 5 2041 809
mp 1869 809 2042
intro 2043
gen 2044
mp 1840 1857 2045
intro 2046
dne 2047
intro 2048
intro 2049
intro 2050
gen 2051
gen 2052
gen 2053
gen 2054
gen 2055
gen 2056
gen 2057
mp 757 1823 2058
intro 2059
imp 363 268
imp 229 2061
all 2062
+ 364 17
+ 2064 1
= 2065 5
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 2063 2070
imp 2071 89
imp 2072 89
imp 229 2073
imp 2074 89
imp 2075 89
all 2076
+ 512 112
+ 2078 1
= 2079 5
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 271 2084
imp 2085 89
imp 2086 89
imp 229 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
spec 281 113 809
spec 2092 5 2093
* 563 5
s 2095
= 562 2096
imp 2097 89
all 2098
imp 2099 89
* 1 2096
+ 2101 127
= 17 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 2100 2107
imp 2108 89
= 169 519
imp 2110 89
all 2111
imp 2112 89
imp 732 325
imp 2113 2114
all 2115
all 2116
imp 2117 89
imp 2109 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 699 650
imp 683 2127
all 2128
all 2129
imp 2130 89
all 2131
+ 364 1
= 2133 5
imp 2134 89
all 2135
imp 2136 89
= 8 364
imp 2138 89
all 2139
imp 2140 89
imp 2141 268
imp 229 2142
all 2143
+ 512 1
= 2145 5
imp 2146 89
all 2147
imp 2148 89
imp 732 650
imp 2113 2150
all 2151
all 2152
imp 2153 89
all 2154
imp 2155 89
imp 2149 2156
imp 2144 2157
imp 229 2158
+ 519 1
= 2160 5
imp 2161 89
all 2162
imp 2163 89
imp 1329 650
imp 511 2165
all 2166
all 2167
imp 2168 89
all 2169
imp 2170 89
imp 2164 2171
imp 271 2172
imp 229 2173
all 2174
+ 690 1
= 2176 5
imp 2177 89
all 2178
imp 2179 89
= 1293 521
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 518 2185
imp 2186 89
imp 2187 650
imp 511 2188
all 2189
all 2190
imp 2191 89
all 2192
imp 2193 89
imp 2180 2194
imp 271 2195
imp 229 2196
all 2197
all 2198
spec 663 127 809
spec 2199 112 2200
spec 2175 17 2201
spec 2159 1 2202
mp 229 2203 809
mp 2063 2204 809
= 2133 2064
imp 2206 89
all 2207
imp 2208 89
= 2145 2078
imp 2210 89
all 2211
imp 2212 89
imp 2083 2149
imp 2213 2214
= 2160 17
imp 2216 89
all 2217
imp 2218 89
imp 108 2164
imp 2219 2220
all 2221
+ 127 5
spec 125 127 809
spec 2222 2223 2224
spec 2215 1 2225
= 2223 2223
spec 2207 5 809
refl 2223
law 2229
mp 2227 2228 2230
intro 2231
mp 2209 2226 2232
mp 2069 2233 809
mp 2137 2205 2234
+ 563 1
* 857 5
s 2237
= 2236 2238
imp 2239 89
all 2240
imp 2241 89
* 1 2238
+ 2243 364
= 17 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2242 2249
imp 2250 89
imp 1329 325
imp 1154 2252
all 2253
all 2254
imp 2255 89
imp 2251 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
* 563 112
s 2265
= 562 2266
imp 2267 89
all 2268
imp 2269 89
* 1 2266
+ 2271 127
= 5 2272
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
imp 2270 2277
imp 2278 89
= 127 894
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 892 2284
imp 2285 89
= 112 894
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 892 2291
imp 2292 89
imp 2286 2293
imp 2113 2294
all 2295
all 2296
imp 2297 89
imp 2279 2298
imp 2299 89
imp 2300 89
all 2301
imp 2141 416
imp 229 2303
all 2304
= 8 512
imp 2306 89
all 2307
imp 2308 89
imp 2309 497
imp 229 2310
all 2311
* 857 127
s 2313
= 169 2314
imp 2315 89
all 2316
imp 2317 89
* 1 2314
+ 2319 17
= 5 2320
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 2318 2325
imp 2326 89
= 364 521
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 518 2332
imp 2333 89
imp 2334 535
imp 1154 2335
all 2336
all 2337
imp 2338 89
imp 2327 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 264 2344
imp 2312 2345
imp 493 2346
imp 264 368
imp 229 2348
all 2349
= 5 1890
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 1888 2355
imp 2356 89
= 512 692
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 689 2362
imp 2363 89
= 112 692
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 689 2369
imp 2370 89
imp 2364 2371
imp 511 2372
all 2373
all 2374
imp 2375 89
imp 2357 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 363 2381
imp 2350 2382
imp 359 2383
all 2384
spec 551 1 809
spec 550 5 2386
spec 2385 112 2387
spec 2347 17 2388
mp 225 2389 809
mp 2305 2390 809
= 2079 17
imp 2392 89
all 2393
imp 2394 89
= 113 2078
imp 2396 89
all 2397
imp 2398 89
+ 519 127
= 128 2400
imp 2401 89
all 2402
imp 2403 89
+ 2400 1
= 2405 5
imp 2406 89
all 2407
imp 2408 89
imp 2409 635
imp 2404 2410
= 2133 17
imp 2412 89
all 2413
imp 2414 89
imp 108 2137
imp 2415 2416
all 2417
spec 125 17 809
spec 2418 2064 2419
spec 2411 5 2420
+ 17 364
= 2422 2064
spec 2397 364 809
+ 1 112
= 113 2425
spec 15 17 809
spec 2426 364 2427
mp 2423 2424 2428
intro 2429
mp 2399 2421 2430
mp 2395 2431 809
mp 117 2391 2432
+ 857 1
* 810 5
s 2435
= 2434 2436
imp 2437 89
all 2438
imp 2439 89
* 1 2436
+ 2441 512
= 17 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2440 2447
imp 2448 89
= 169 723
imp 2450 89
all 2451
imp 2452 89
imp 1352 325
imp 2453 2454
all 2455
all 2456
imp 2457 89
imp 2449 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
spec 2464 1 809
imp 732 2293
imp 2113 2468
all 2469
all 2470
imp 2471 89
imp 2279 2472
imp 2473 89
spec 2259 17 809
mp 2279 809 809
= 665 690
imp 2477 89
all 2478
imp 2479 89
= 364 1242
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
imp 1240 2485
imp 2486 89
= 127 1242
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 1240 2492
imp 2493 89
imp 2487 2494
imp 2480 2495
= 364 692
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 689 2501
imp 2502 89
imp 2364 2503
imp 2453 2504
all 2505
spec 2506 5 809
spec 2496 1 2507
mp 2113 2508 809
* 283 723
s 2510
= 7 2511
imp 2512 89
all 2513
imp 2514 89
* 1 2511
+ 2516 5
= 1005 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 2515 2522
imp 2523 89
imp 2524 2487
imp 2480 2525
imp 1352 2364
imp 2453 2527
all 2528
spec 2529 5 809
spec 2526 1 2530
mp 2113 2531 809
mp 732 2532 809
mp 2286 2509 2533
intro 2534
intro 2535
gen 2536
gen 2537
mp 2471 2476 2538
intro 2539
mp 2474 2475 2540
intro 2541
mp 2261 2467 2542
intro 2543
intro 2544
mp 2297 809 809
intro 2546
intro 2547
mp 2299 809 2548
intro 2549
dne 2550
mp 2297 2545 2551
intro 2552
intro 2476
intro 2554
mp 2299 809 2555
intro 2556
dne 2557
mp 2279 2553 2558
intro 2559
mp 2300 2560 809
mp 2466 809 2561
intro 2562
gen 2563
mp 2302 2433 2564
intro 2565
dne 2566
mp 2264 809 2567
intro 2568
gen 2569
mp 2132 2235 2570
intro 2571
dne 2572
intro 2573
mp 2069 809 809
intro 2575
intro 2576
mp 2071 809 2577
intro 2578
dne 2579
mp 2069 2574 2580
intro 2581
mp 2063 809 809
intro 2583
intro 2584
mp 2071 809 2585
intro 2586
dne 2587
mp 2063 2582 2588
intro 2589
mp 2072 809 809
intro 2591
intro 2592
mp 2074 809 2593
intro 2594
dne 2595
mp 2072 2590 2596
intro 2597
mp 229 809 809
intro 2599
intro 2600
mp 2074 809 2601
intro 2602
dne 2603
mp 229 2598 2604
intro 2605
mp 2075 2606 809
mp 2126 809 2607
intro 2608
gen 2609
mp 2077 2094 2610
intro 2611
dne 2612
gen 2613
gen 2614
gen 2615
gen 2616
mp 716 2060 2617
intro 2618
= 169 127
imp 2620 89
all 2621
imp 2622 89
imp 699 2293
imp 2623 2624
all 2625
all 2626
imp 2627 89
all 2628
imp 2629 89
imp 264 2630
all 2631
= 25 17
imp 2633 89
all 2634
imp 2635 89
spec 2631 5 809
spec 92 5 809
mp 2636 2637 2638
intro 2639
= 169 561
imp 2641 89
all 2642
imp 2643 89
imp 2644 2624
all 2645
all 2646
imp 2647 89
all 2648
imp 2649 89
imp 423 2650
imp 2631 2651
all 2652
= 2 17
imp 2654 89
all 2655
imp 2656 89
= 169 0
imp 2658 89
all 2659
imp 2660 89
imp 2661 651
all 2662
all 2663
imp 2664 89
all 2665
imp 2666 89
imp 2657 2667
ind 2631
= 0 318
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 307 2674
imp 2675 89
imp 901 2676
imp 2661 2677
all 2678
all 2679
spec 2665 0 809
= 169 17
imp 2682 89
all 2683
imp 2684 89
spec 181 5 809
= 665 0
imp 2687 89
all 2688
imp 2689 89
imp 97 1221
imp 2690 2691
= 562 17
imp 2693 89
all 2694
imp 2695 89
= 562 5
imp 2697 89
all 2698
imp 2699 89
imp 108 2700
imp 2696 2701
all 2702
spec 125 6 809
spec 2703 0 2704
spec 2692 5 2705
mp 2661 2706 809
spec 97 5 809
mp 2657 2707 2708
mp 2685 2686 2709
intro 2710
dne 2711
intro 2712
intro 2713
gen 2714
gen 2715
mp 2680 2681 2716
intro 2717
intro 2718
mp 2668 2669 2719
mp 264 809 809
= 169 563
imp 2722 89
all 2723
imp 2724 89
imp 732 535
imp 2725 2726
all 2727
all 2728
imp 2729 89
all 2730
imp 2731 89
imp 1249 89
all 2733
imp 699 89
all 2735
imp 2736 89
= 723 318
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 307 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
all 2747
spec 335 364 809
spec 2748 127 2749
spec 2737 5 2750
= 169 857
imp 2752 89
all 2753
imp 2754 89
imp 1329 2371
imp 2755 2756
all 2757
all 2758
imp 2759 89
all 2760
imp 2761 89
* 561 364
s 2763
= 169 2764
imp 2765 89
all 2766
imp 2767 89
* 1 2764
+ 2769 17
= 5 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
imp 2768 2775
imp 2776 89
imp 2503 2371
imp 683 2778
all 2779
all 2780
imp 2781 89
imp 2777 2782
imp 2783 89
imp 2784 89
all 2785
= 216 364
imp 2787 89
all 2788
imp 2789 89
= 59 512
imp 2791 89
all 2792
imp 2793 89
imp 2141 2794
imp 229 2795
all 2796
* 563 512
s 2798
= 169 2799
imp 2800 89
all 2801
imp 2802 89
* 1 2799
+ 2804 17
= 5 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2803 2810
imp 2811 89
= 512 725
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 722 2817
imp 2818 89
= 112 725
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 722 2824
imp 2825 89
imp 2819 2826
imp 2113 2827
all 2828
all 2829
imp 2830 89
imp 2812 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2141 2836
imp 2797 2837
imp 2790 2838
= 216 512
imp 2840 89
all 2841
imp 2842 89
= 59 519
imp 2844 89
all 2845
imp 2846 89
imp 264 2847
imp 229 2848
all 2849
= 5 1862
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 1861 2855
imp 2856 89
= 519 1322
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 1320 2862
imp 2863 89
= 112 1322
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 1320 2869
imp 2870 89
imp 2864 2871
imp 511 2872
all 2873
all 2874
imp 2875 89
imp 2857 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2309 2881
imp 2850 2882
imp 2843 2883
all 2884
= 690 521
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 518 2890
imp 2891 89
imp 2892 535
imp 511 2893
all 2894
all 2895
imp 2896 89
imp 507 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 264 2902
imp 500 2903
imp 493 2904
all 2905
all 2906
spec 551 5 809
spec 2907 112 2908
spec 2885 17 2909
spec 2839 1 2910
mp 359 2911 809
= 8 519
imp 2913 89
all 2914
imp 2915 89
imp 2916 2794
imp 229 2917
spec 2918 1 809
mp 229 2919 809
= 128 512
imp 2921 89
all 2922
imp 2923 89
= 25 364
imp 2925 89
all 2926
imp 2927 89
imp 2137 108
imp 2928 2929
spec 125 1 809
spec 124 112 2931
spec 2930 364 2932
mp 363 2933 809
mp 2924 2934 809
mp 2309 2920 2935
intro 2936
intro 2937
gen 2938
mp 371 2912 2939
= 2160 127
imp 2941 89
all 2942
imp 2943 89
imp 2180 108
imp 1471 2945
spec 124 512 2931
spec 2946 112 2947
* 561 519
s 2949
= 7 2950
imp 2951 89
all 2952
imp 2953 89
* 1 2950
+ 2955 5
= 690 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
imp 2954 2961
imp 2962 89
= 8 690
imp 2964 89
all 2965
imp 2966 89
imp 2963 2967
= 8 723
imp 2969 89
all 2970
imp 2971 89
imp 732 2972
all 2973
= 8 1005
imp 2975 89
all 2976
imp 2977 89
imp 1850 2978
all 2979
all 2980
spec 556 512 809
spec 2981 364 2982
spec 2974 17 2983
spec 2968 1 2984
mp 1249 2985 809
mp 2916 2948 2986
mp 2944 2987 809
mp 363 2940 2988
imp 1352 2826
imp 814 2990
all 2991
all 2992
imp 2993 89
all 2994
imp 2995 89
spec 2994 1 809
= 5 364
imp 2998 89
= 665 519
imp 3000 89
all 3001
imp 3002 89
= 512 1988
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 1987 3008
imp 3009 89
= 127 1988
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 1987 3015
imp 3016 89
imp 3010 3017
imp 3003 3018
= 364 1322
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 1320 3024
imp 3025 89
imp 2864 3026
imp 1154 3027
all 3028
spec 3029 5 809
spec 3019 1 3030
mp 683 3031 809
* 283 1005
s 3033
= 7 3034
imp 3035 89
all 3036
imp 3037 89
* 1 3034
+ 3039 5
= 1293 3040
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
imp 3038 3045
imp 3046 89
imp 3047 3010
imp 3003 3048
imp 1376 2864
imp 1154 3050
all 3051
spec 3052 5 809
spec 3049 1 3053
mp 683 3054 809
mp 1329 3055 809
mp 2503 3032 3056
intro 3057
= 25 512
imp 3059 89
all 3060
imp 3061 89
spec 1475 364 1476
spec 1482 364 1483
mp 2755 3064 809
mp 3062 3063 3065
mp 2999 3066 809
mp 683 3058 3067
mp 2371 809 3068
intro 3069
* 6 690
s 3071
= 169 3072
imp 3073 89
all 3074
imp 3075 89
* 1 3072
+ 3077 17
= 127 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3076 3083
imp 3084 89
subst 1510 5 364 809 1512
* 857 723
s 3087
= 7 3088
imp 3089 89
all 3090
imp 3091 89
* 1 3088
+ 3093 5
= 1005 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 3092 3099
imp 3100 89
* 810 690
s 3102
= 7 3103
imp 3104 89
all 3105
imp 3106 89
* 1 3103
+ 3108 5
= 127 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 3107 3114
imp 3115 89
= 562 3088
imp 3117 89
all 3118
imp 3119 89
+ 3093 127
= 1005 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 3120 3126
imp 3127 89
* 810 1005
s 3129
= 2236 3130
imp 3131 89
all 3132
imp 3133 89
* 1 3130
+ 3135 364
= 1293 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 3134 3141
imp 3142 89
= 7 3130
imp 3144 89
all 3145
imp 3146 89
+ 3135 5
= 1293 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3147 3153
imp 3154 89
= 127 1
imp 3155 3156
imp 3143 3157
* 849 1293
s 3159
= 169 3160
imp 3161 89
all 3162
imp 3163 89
* 1 3160
+ 3165 17
= 1309 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3164 3171
imp 3172 89
= 7 3160
imp 3174 89
all 3175
imp 3176 89
+ 3165 5
= 1309 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3177 3183
imp 3184 89
imp 3185 104
imp 3173 3186
all 3187
* 283 1309
s 3189
= 169 3190
imp 3191 89
all 3192
imp 3193 89
* 1 3190
+ 3195 17
= 1407 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3194 3201
imp 3202 89
= 7 3190
imp 3204 89
all 3205
imp 3206 89
+ 3195 5
= 1407 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 3207 3213
imp 3214 89
imp 3215 104
imp 3203 3216
all 3217
all 3218
= 1428 462
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 460 3224
imp 3225 89
= 1428 617
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 616 3231
imp 3232 89
imp 3233 104
imp 3226 3234
all 3235
all 3236
all 3237
spec 630 723 809
spec 3238 690 3239
spec 3219 364 3240
spec 3188 112 3241
spec 3158 1 3242
mp 3128 3243 809
mp 3101 3244 809
subst 3116 112 1 3245 809
intro 3246
* 6 1005
s 3248
= 169 3249
imp 3250 89
all 3251
imp 3252 89
* 1 3249
+ 3254 17
= 1293 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3253 3260
imp 3261 89
= 1 512
refl 364
law 3264
subst 3263 364 5 3086 3265
subst 3262 5 364 3266 809
mp 3101 3247 3267
subst 3085 364 5 3086 3268
mp 2371 809 3269
intro 3270
mp 2999 3070 3271
intro 3272
dne 3273
intro 3274
intro 3275
gen 3276
gen 3277
mp 2759 2997 3278
intro 3279
intro 3280
mp 2781 809 809
intro 3282
intro 3283
mp 2783 809 3284
intro 3285
dne 3286
mp 2781 3281 3287
intro 3288
mp 2777 809 809
intro 3290
intro 3291
mp 2783 809 3292
intro 3293
dne 3294
mp 2777 3289 3295
intro 3296
mp 2784 3297 809
mp 2996 809 3298
intro 3299
gen 3300
mp 2786 2989 3301
intro 3302
dne 3303
mp 2762 809 3304
intro 3305
gen 3306
mp 2734 2751 3307
intro 3308
dne 3309
mp 2732 809 3310
intro 3311
gen 3312
mp 2629 2721 3313
intro 3314
dne 3315
intro 3316
= 25 168
imp 3318 89
all 3319
imp 3320 89
imp 186 108
imp 3321 3322
spec 124 193 2931
spec 3323 17 3324
spec 102 1 809
mp 102 3325 3326
mp 423 3327 809
mp 264 3317 3328
intro 3329
intro 3330
gen 3331
mp 2653 2720 3332
mp 2632 2640 3333
intro 3334
intro 3335
intro 3336
gen 3337
gen 3338
gen 3339
gen 3340
mp 664 2619 3341
intro 3342
+ 470 5
= 3344 364
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
imp 616 3349
imp 3350 89
+ 470 17
= 3352 364
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 460 3357
imp 3358 89
= 665 2764
imp 3360 89
all 3361
imp 3362 89
* 2764 1
+ 3364 112
= 3365 512
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 3363 3370
imp 3371 89
= 7 2764
imp 3373 89
all 3374
imp 3375 89
+ 3364 5
= 3377 512
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
imp 3376 3382
imp 3383 89
imp 3384 1472
imp 3372 3385
* 2799 1
+ 3387 17
= 3388 519
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 2803 3393
imp 3394 89
= 7 2799
imp 3396 89
all 3397
imp 3398 89
+ 3387 5
= 3400 519
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 3399 3405
imp 3406 89
imp 3407 104
imp 3395 3408
all 3409
= 587 690
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 586 3415
imp 3416 89
= 289 690
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 287 3422
imp 3423 89
imp 3424 104
imp 3417 3425
all 3426
all 3427
spec 606 127 809
spec 3428 302 3429
spec 3410 5 3430
spec 3386 1 3431
+ 2769 5
= 512 3433
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
imp 3376 3438
imp 3439 89
imp 3440 3384
* 514 1
+ 3442 5
= 3443 519
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
imp 518 3448
imp 3449 89
imp 528 3450
all 3451
= 690 318
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 307 3457
imp 3458 89
= 309 690
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 307 3464
imp 3465 89
imp 3459 3466
all 3467
all 3468
spec 611 127 809
spec 3469 112 3470
spec 3452 17 3471
spec 3441 5 3472
mp 469 3473 809
mp 3359 3432 3474
spec 3441 1 3472
mp 624 3476 809
mp 3351 3475 3477
intro 3478
intro 3479
gen 3480
gen 3481
gen 3482
gen 3483
gen 3484
mp 631 3343 3485
intro 3486
mp 307 809 809
intro 3488
intro 3489
mp 324 809 3490
intro 3491
dne 3492
mp 307 809 3493
mp 322 809 809
intro 3495
intro 3496
mp 324 809 3497
intro 3498
dne 3499
spec 3354 1 809
* 428 5
+ 3502 17
= 3503 1
= 1 364
refl 127
law 3506
subst 3505 127 318 809 3507
= 3503 42
= 470 461
spec 66 303 809
spec 3510 1 3511
refl 309
law 3513
subst 3509 308 317 3512 3514
subst 3504 318 127 3508 3515
mp 310 3501 3516
intro 3517
mp 3356 809 3518
intro 3519
gen 3520
mp 321 3500 3521
intro 3522
dne 3523
mp 313 3494 3524
intro 3525
intro 3526
gen 3527
gen 3528
gen 3529
gen 3530
mp 612 3487 3531
intro 3532
imp 573 89
all 3534
= 112 17
+ 568 17
= 569 3537
+ 1 127
= 3539 2425
= 127 112
imp 3540 3541
+ 1 364
= 3543 13
= 364 5
imp 3544 3545
all 3546
spec 46 112 809
spec 3547 17 3548
spec 3542 568 3549
* 563 17
+ 3551 127
= 3552 1
= 512 1
* 563 1
+ 3555 112
+ 3551 112
= 3556 3557
= 1 5
imp 264 1472
imp 121 3560
spec 214 5 809
spec 3561 1 3562
= 665 563
imp 3564 89
all 3565
imp 3566 89
= 562 857
imp 3568 89
all 3569
imp 3570 89
+ 2095 112
= 3572 512
+ 3555 127
= 3574 512
imp 3575 204
imp 3573 3576
imp 3571 3577
= 2236 810
imp 3579 89
all 3580
imp 3581 89
+ 2237 127
= 3583 519
* 857 1
+ 3585 364
= 3586 519
imp 3587 204
imp 3584 3588
imp 3582 3589
all 3590
= 2434 849
imp 3592 89
all 3593
imp 3594 89
+ 2435 364
= 3596 690
* 810 1
+ 3598 17
= 3599 690
imp 3600 204
imp 3597 3601
imp 3595 3602
all 3603
all 3604
= 562 930
imp 3606 89
all 3607
imp 3608 89
* 849 5
+ 3610 112
= 3611 723
* 849 1
+ 3613 17
= 3614 723
imp 3615 204
imp 3612 3616
imp 3609 3617
all 3618
all 3619
all 3620
= 569 1005
= 572 1005
imp 3623 204
imp 3622 3624
imp 567 3625
all 3626
all 3627
all 3628
all 3629
spec 581 364 809
spec 3630 127 3631
spec 3621 17 3632
spec 3605 112 3633
spec 3591 1 3634
spec 3578 5 3635
mp 3567 3636 809
mp 573 3637 809
mp 570 3638 809
mp 108 3563 3639
= 2236 857
imp 3641 89
all 3642
imp 3643 89
= 3552 512
= 3556 512
imp 3646 264
imp 3645 3647
imp 3644 3648
= 2434 810
imp 3650 89
all 3651
imp 3652 89
+ 2237 364
= 3654 519
+ 3585 127
= 3656 519
imp 3657 204
imp 3655 3658
imp 3653 3659
all 3660
= 1548 849
imp 3662 89
all 3663
imp 3664 89
+ 2435 512
= 3666 690
imp 3667 3601
imp 3665 3668
all 3669
all 3670
spec 3621 112 3632
spec 3671 17 3672
spec 3661 5 3673
spec 3649 1 3674
mp 567 3675 809
mp 570 3676 809
mp 573 3677 809
mp 204 3640 3678
subst 1510 5 1 3679 1512
refl 1
law 3681
subst 3559 1 5 3680 3682
refl 3537
law 3684
subst 3558 5 1 3683 3685
= 1 3572
refl 572
law 3688
subst 3687 572 364 809 3689
subst 3554 572 3537 3686 3690
subst 3553 364 3537 3691 809
mp 3538 3550 3692
mp 3536 809 3693
intro 3694
gen 3695
mp 3535 809 3696
intro 3697
dne 3698
mp 37 809 3699
intro 3700
gen 3701
mp 590 809 3702
intro 3703
dne 3704
intro 3705
mp 598 809 809
intro 3707
intro 3708
mp 600 809 3709
intro 3710
dne 3711
mp 598 3706 3712
intro 3713
mp 287 809 809
intro 3715
intro 3716
mp 600 809 3717
intro 3718
dne 3719
mp 287 3714 3720
intro 3721
mp 601 3722 809
intro 3723
mp 591 809 809
intro 3725
intro 3726
mp 593 809 3727
intro 3728
dne 3729
mp 591 3724 3730
intro 3731
mp 586 809 809
intro 3733
intro 3734
mp 593 809 3735
intro 3736
dne 3737
mp 586 3732 3738
intro 3739
mp 594 3740 809
intro 3741
intro 3742
gen 3743
gen 3744
gen 3745
gen 3746
mp 607 3533 3747
intro 3748
s 3552
+ 3750 1
= 3751 3552
imp 3752 89
all 3753
imp 3754 89
spec 181 569 809
+ 3572 1
= 3757 3552
imp 3758 89
all 3759
imp 3760 89
= 3751 3572
imp 3762 89
all 3763
imp 3764 89
* 857 112
+ 3766 364
s 3767
+ 3768 1
* 857 17
+ 3770 127
= 3769 3771
imp 3772 89
all 3773
imp 3774 89
+ 3771 1
= 3776 5
imp 3777 89
all 3778
imp 3779 89
= 3769 5
imp 3781 89
all 3782
imp 3783 89
imp 3780 3784
imp 3775 3785
* 810 127
+ 3787 512
s 3788
+ 3789 1
= 3790 17
imp 3791 89
all 3792
imp 3793 89
= 3790 5
imp 3795 89
all 3796
imp 3797 89
imp 108 3798
imp 3794 3799
all 3800
s 569
spec 125 3802 809
spec 3801 572 3803
spec 3786 569 3804
+ 3551 563
+ 3806 1
= 3807 3572
imp 3808 89
all 3809
imp 3810 89
= 3751 3806
imp 3812 89
all 3813
imp 3814 89
+ 3766 857
= 3769 3816
imp 3817 89
all 3818
imp 3819 89
+ 3816 1
= 3821 5
imp 3822 89
all 3823
imp 3824 89
imp 3825 3784
imp 3820 3826
+ 568 561
spec 3801 3828 3803
spec 3827 572 3829
+ 3551 561
+ 3831 1
= 3832 3806
imp 3833 89
all 3834
imp 3835 89
= 3751 3831
imp 3837 89
all 3838
imp 3839 89
+ 3766 563
= 3769 3841
imp 3842 89
all 3843
imp 3844 89
+ 3841 1
= 3846 5
imp 3847 89
all 3848
imp 3849 89
imp 3850 3784
imp 3845 3851
+ 568 283
spec 3801 3853 3803
spec 3852 3828 3854
= 3802 3853
= 3750 1
imp 3857 3784
spec 110 3802 809
spec 3858 3853 3859
= 1 3831
addS 568 112
law 3862
refl 3853
law 3864
subst 3861 3853 3802 3863 3865
mp 3856 3860 3866
mp 3840 3855 3867
+ 3551 1
= 3869 3551
imp 3870 89
all 3871
imp 3872 89
+ 3766 1
= 3874 3766
imp 3875 89
all 3876
imp 3877 89
= 2236 5
imp 3879 89
all 3880
imp 3881 89
+ 3766 5
= 3846 3883
imp 3884 89
all 3885
imp 3886 89
imp 3882 3887
imp 3878 3888
+ 3787 1
= 3890 3787
imp 3891 89
all 3892
imp 3893 89
+ 3787 17
+ 3895 1
+ 3787 5
= 3896 3897
imp 3898 89
all 3899
imp 3900 89
imp 108 3901
imp 3894 3902
all 3903
+ 1662 1
= 3905 112
imp 3906 89
all 3907
imp 3908 89
+ 1662 17
+ 3910 1
= 3911 135
imp 3912 89
all 3913
imp 3914 89
imp 108 3915
imp 3909 3916
all 3917
all 3918
spec 144 568 809
spec 3919 568 3920
spec 3904 283 3921
spec 3889 561 3922
spec 92 568 809
mp 3873 3923 3924
mp 567 3925 809
mp 3836 3868 3926
mp 3815 3830 3927
+ 2095 1
= 3929 3572
imp 3930 89
all 3931
imp 3932 89
= 3807 2095
imp 3934 89
all 3935
imp 3936 89
= 3821 3770
imp 3938 89
all 3939
imp 3940 89
+ 3770 1
= 3942 5
imp 3943 89
all 3944
imp 3945 89
imp 3946 3825
imp 3941 3947
+ 3787 810
+ 3949 1
= 3950 17
imp 3951 89
all 3952
imp 3953 89
= 3950 5
imp 3955 89
all 3956
imp 3957 89
imp 108 3958
imp 3954 3959
all 3960
spec 125 3828 809
spec 3961 571 3962
spec 3948 572 3963
* 563 168
+ 3965 1
= 3966 2095
imp 3967 89
all 3968
imp 3969 89
= 3807 3965
imp 3971 89
all 3972
imp 3973 89
* 857 283
= 3821 3975
imp 3976 89
all 3977
imp 3978 89
+ 3975 1
= 3980 5
imp 3981 89
all 3982
imp 3983 89
imp 3984 3825
imp 3979 3985
* 561 6
spec 3961 3987 3962
spec 3986 571 3988
= 3828 3987
= 3806 1
imp 3991 3825
spec 110 3828 809
spec 3992 3987 3993
= 1 3965
mulS 561 5
law 3996
refl 3987
law 3998
subst 3995 3987 3828 3997 3999
mp 3990 3994 4000
mp 3974 3989 4001
= 2236 563
imp 4003 89
all 4004
imp 4005 89
= 2434 857
imp 4007 89
all 4008
imp 4009 89
= 3980 2237
imp 4011 89
all 4012
imp 4013 89
imp 1221 4014
imp 4010 4015
= 1548 810
imp 4017 89
all 4018
imp 4019 89
* 810 17
+ 4021 1
= 4022 2435
imp 4023 89
all 4024
imp 4025 89
imp 108 4026
imp 4020 4027
all 4028
= 1561 112
imp 4030 89
all 4031
imp 4032 89
* 849 17
+ 4034 1
= 4035 148
imp 4036 89
all 4037
imp 4038 89
imp 108 4039
imp 4033 4040
all 4041
all 4042
spec 157 561 809
spec 4043 561 4044
spec 4029 6 4045
spec 4016 1 4046
spec 92 561 809
mp 4006 4047 4048
mp 186 4049 809
mp 3970 4002 4050
mp 3937 3964 4051
= 572 572
spec 3931 17 809
mp 4053 4054 3689
intro 4055
mp 3933 4052 4056
mp 3811 3928 4057
mp 3765 3805 4058
= 572 569
= 3572 1
imp 4061 3780
spec 110 572 809
spec 4062 569 4063
= 1 3552
refl 569
law 4066
subst 4065 569 364 809 4067
subst 4061 364 569 4068 809
mp 4060 4064 4069
mp 3761 4059 4070
mp 3755 3756 4071
intro 4072
imp 204 89
spec 559 1 809
spec 558 5 4075
mp 4074 4076 809
mp 186 4073 4077
intro 4078
dne 4079
intro 4080
intro 4081
intro 4082
gen 4083
gen 4084
gen 4085
gen 4086
gen 4087
gen 4088
mp 582 3749 4089
intro 4090
imp 3559 89
spec 210 1 809
spec 209 5 4093
imp 272 264
spec 206 5 809
spec 4095 1 4096
mp 200 4097 809
mp 204 4094 4098
imp 1472 121
spec 110 5 809
spec 4100 1 4101
subst 3559 1 5 809 3682
mp 104 4102 4103
mp 108 809 4104
intro 4105
mp 4092 4099 4106
intro 4107
gen 4108
gen 4109
mp 560 4091 4110
intro 4111
+ 5 317
= 4113 127
spec 2926 317 809
* 5 428
+ 17 4116
= 4117 1
= 25 42
spec 15 5 809
spec 4119 317 4120
subst 4118 318 127 3508 4121
mp 4114 4115 4122
intro 4123
mp 2928 809 4124
intro 4125
gen 4126
mp 321 3500 4127
intro 4128
dne 4129
intro 4130
gen 4131
gen 4132
gen 4133
gen 4134
mp 557 4112 4135
intro 4136
= 7 127
imp 4138 89
all 4139
imp 4140 89
* 6 364
s 4142
* 4143 1
* 2764 17
s 4145
= 4144 4146
imp 4147 89
all 4148
imp 4149 89
imp 4141 4150
all 4151
imp 4152 89
all 4153
imp 204 368
imp 229 4155
all 4156
* 6 512
s 4158
* 4159 1
* 1236 17
s 4161
= 4160 4162
imp 4163 89
all 4164
imp 4165 89
imp 423 4166
all 4167
imp 4168 89
all 4169
imp 4170 89
imp 4157 4171
imp 359 4172
spec 442 17 809
spec 4173 5 4174
mp 493 4175 809
mp 500 4176 809
+ 2769 112
= 5 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 3363 4183
imp 4184 89
imp 699 2371
imp 683 4186
all 4187
all 4188
imp 4189 89
imp 4185 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
s 3502
* 427 364
+ 4197 17
* 4196 4198
+ 364 4199
= 4200 462
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 460 4205
imp 4206 89
* 2799 112
s 4208
* 2798 519
+ 4210 127
* 4209 4211
+ 519 4212
= 4213 521
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 518 4218
imp 4219 89
imp 528 4220
imp 511 4221
all 4222
all 4223
imp 4224 89
imp 4207 4225
imp 4226 89
s 308
* 302 127
+ 4229 5
* 4228 4230
+ 127 4231
spec 4193 4232 809
= 25 427
imp 4234 89
all 4235
imp 4236 89
imp 121 1481
spec 175 5 809
spec 4238 302 4239
= 128 427
imp 4241 89
all 4242
imp 4243 89
= 25 127
imp 4245 89
all 4246
imp 4247 89
= 113 364
imp 4249 89
all 4250
imp 4251 89
imp 2137 121
imp 4252 4253
= 128 17
imp 4255 89
all 4256
imp 4257 89
imp 108 635
imp 4258 4259
all 4260
spec 125 5 809
spec 4261 112 4262
spec 4254 302 4263
mp 4248 4264 809
+ 1111 1
= 4266 427
imp 4267 89
all 4268
imp 4269 89
= 128 1111
imp 4271 89
all 4272
imp 4273 89
* 51 364
= 2133 4275
imp 4276 89
all 4277
imp 4278 89
+ 4275 1
= 4280 5
imp 4281 89
all 4282
imp 4283 89
imp 4284 2137
imp 4279 4285
= 2145 17
imp 4287 89
all 4288
imp 4289 89
imp 108 2149
imp 4290 4291
all 4292
spec 125 112 809
spec 4293 1088 4294
spec 4286 302 4295
= 112 1088
imp 3156 2137
spec 110 112 809
spec 4298 1088 4299
= 1 1111
spec 56 112 809
refl 1088
law 4303
subst 4301 1088 112 4302 4304
mp 4297 4300 4305
mp 4274 4296 4306
= 128 127
imp 4308 89
all 4309
imp 4310 89
= 216 283
imp 4312 89
all 4313
imp 4314 89
= 216 561
imp 4316 89
all 4317
imp 4318 89
= 4280 568
imp 4320 89
all 4321
imp 4322 89
imp 2137 4323
imp 4319 4324
= 216 563
imp 4326 89
all 4327
imp 4328 89
+ 1126 1
= 4330 2095
imp 4331 89
all 4332
imp 4333 89
imp 108 4334
imp 4329 4335
all 4336
= 4330 148
imp 4338 89
all 4339
imp 4340 89
imp 108 4341
imp 493 4342
all 4343
all 4344
spec 157 51 809
spec 4345 168 4346
spec 4337 112 4347
spec 4325 112 4348
spec 220 17 809
mp 4315 4349 4350
spec 92 112 809
mp 4311 4351 4352
mp 4270 4307 4353
mp 4244 4265 4354
mp 4237 4240 4355
mp 460 809 4356
* 1 4230
+ 4358 127
* 4359 303
+ 4360 5
= 4232 4361
spec 4202 4359 809
s 470
* 4364 4198
+ 364 4365
* 1 4198
+ 4367 364
* 4368 428
+ 4369 17
= 4366 4370
s 3364
* 2763 512
+ 4373 5
* 4372 4374
+ 512 4375
* 1 4374
+ 4377 512
* 4378 2764
+ 4379 5
= 4376 4380
all 4381
s 3387
* 2798 17
+ 4384 5
* 4383 4385
+ 17 4386
* 1 4385
+ 4388 17
* 4389 2799
+ 4390 5
= 4387 4391
all 4392
all 4393
spec 455 302 809
spec 4394 127 4395
spec 4382 5 4396
spec 4371 1 4397
mp 4362 4363 4398
intro 4399
mp 4204 4357 4400
intro 4401
mp 4207 809 4402
= 3442 4212
imp 4404 89
all 4405
imp 4406 89
* 1825 1
= 4408 5
imp 4409 89
all 4410
imp 4411 89
+ 690 5
= 4413 1862
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 1861 4418
imp 4419 89
imp 4412 4420
imp 1869 4421
+ 4373 112
* 4146 4423
= 169 1871
imp 4425 89
all 4426
imp 4427 89
+ 1876 17
= 723 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
imp 4428 4434
imp 4435 89
* 1871 1
= 4437 5
imp 4438 89
all 4439
imp 4440 89
+ 723 5
= 4442 4429
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
imp 4428 4447
imp 4448 89
imp 4441 4449
imp 4436 4450
all 4451
= 169 2511
imp 4453 89
all 4454
imp 4455 89
+ 2516 17
= 1005 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4456 4462
imp 4463 89
* 2511 1
= 4465 5
imp 4466 89
all 4467
imp 4468 89
+ 1005 5
= 4470 4457
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
imp 4456 4475
imp 4476 89
imp 4469 4477
imp 4464 4478
all 4479
all 4480
= 1293 462
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 460 4486
imp 4487 89
+ 1293 5
= 4489 462
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 460 4494
imp 4495 89
imp 474 4496
imp 4488 4497
all 4498
all 4499
all 4500
spec 488 512 809
spec 4501 364 4502
spec 4481 5 4503
spec 4452 1 4504
spec 4422 4424 4505
mp 528 4506 809
= 3442 4209
imp 4508 89
all 4509
imp 4510 89
* 857 519
s 4512
* 4513 127
s 4514
= 4408 4515
imp 4516 89
all 4517
imp 4518 89
* 4515 5
= 4408 4520
imp 4521 89
all 4522
imp 4523 89
imp 4519 4524
= 4437 17
imp 4526 89
all 4527
imp 4528 89
= 4437 69
imp 4530 89
all 4531
imp 4532 89
imp 4529 4533
all 4534
spec 249 4143 809
spec 4535 4146 4536
spec 4525 4423 4537
= 7 512
imp 4539 89
all 4540
imp 4541 89
* 6 519
s 4543
* 4544 1
= 4545 4515
imp 4546 89
all 4547
imp 4548 89
imp 4542 4549
spec 4550 5 809
mp 511 4551 809
mp 4511 4538 4552
mp 4407 4507 4553
intro 4554
intro 4555
gen 4556
gen 4557
mp 4224 4403 4558
intro 4559
mp 4227 4233 4560
intro 4561
mp 4195 809 4562
intro 4563
gen 4564
mp 4154 4177 4565
intro 4566
dne 4567
intro 4568
intro 4569
intro 4570
gen 4571
gen 4572
gen 4573
gen 4574
mp 552 4137 4575
intro 4576
mp 460 809 809
intro 4578
intro 4579
mp 468 809 4580
intro 4581
dne 4582
mp 460 809 4583
mp 466 809 809
intro 4585
intro 4586
mp 468 809 4587
intro 4588
dne 4589
+ 512 17
= 4591 4178
imp 4592 89
all 4593
imp 4594 89
= 3364 17
imp 4596 89
all 4597
+ 519 112
+ 2804 127
= 4599 4600
imp 4601 89
all 4602
imp 4603 89
* 8 2764
+ 4605 112
= 4591 4606
spec 4602 8 809
* 18 2799
+ 4609 127
= 2425 4610
* 5 2764
+ 4612 112
= 1 519
refl 512
law 4615
subst 4614 512 4613 809 4616
* 17 2799
+ 4618 127
+ 4619 1
= 4620 4610
= 1 112
* 2799 5
= 1 4623
refl 3364
law 4625
subst 4624 3364 17 809 4626
refl 17
law 4628
subst 4622 17 3364 4627 4629
+ 4619 4623
= 4631 1
* 127 364
* 1 4633
* 1 364
* 5 4633
* 5 364
+ 4637 112
+ 4636 4638
+ 5 4639
+ 4635 4640
+ 4634 4641
+ 1 4642
= 1 4610
= 4610 1
+ 4636 4637
+ 5 4646
+ 4635 4647
+ 4634 4648
+ 1 4649
+ 4650 112
* 364 512
* 5 4652
* 5 512
* 17 4652
* 17 512
+ 4655 4656
+ 17 4657
+ 4654 4658
+ 4653 4659
+ 5 4660
+ 4661 127
= 4662 1
+ 4649 112
+ 1 4664
+ 4660 127
+ 5 4666
= 4667 8
= 4666 1
+ 4648 112
+ 4634 4670
+ 4659 127
+ 4653 4672
+ 4653 1
= 4673 4674
= 4672 1
+ 4647 112
+ 4635 4677
+ 4658 127
+ 4654 4679
+ 4654 1
= 4680 4681
= 4679 1
+ 4646 112
+ 5 4684
+ 4657 127
+ 17 4686
= 4687 25
+ 4657 1
+ 4656 1
+ 4655 4690
= 4689 4691
* 512 519
* 112 4693
+ 4694 5
+ 4695 1
+ 4694 8
= 4696 4697
all 4698
spec 23 4636 809
spec 4699 4637 4700
spec 4692 112 4701
refl 4685
law 4703
subst 4688 4684 4639 4702 4704
+ 4658 1
+ 17 4689
= 4706 4707
+ 112 8
= 159 4709
all 4710
spec 23 5 809
spec 4711 4646 4712
spec 4708 112 4713
subst 4683 4685 4640 4705 4714
refl 4678
law 4716
subst 4682 4677 4640 4715 4717
+ 4659 1
+ 4654 4706
= 4719 4720
* 17 519
+ 4722 5
+ 4723 1
+ 4722 8
= 4724 4725
all 4726
spec 23 4635 809
spec 4727 4647 4728
spec 4721 112 4729
subst 4676 4678 4641 4718 4730
refl 4671
law 4732
subst 4675 4670 4641 4731 4733
+ 4660 1
+ 4653 4719
= 4735 4736
* 17 4693
+ 4738 5
+ 4739 1
+ 4738 8
= 4740 4741
all 4742
spec 23 4634 809
spec 4743 4648 4744
spec 4737 112 4745
subst 4669 4671 4642 4734 4746
refl 4665
law 4748
subst 4668 4664 4642 4747 4749
+ 4661 1
+ 5 4735
= 4751 4752
spec 23 1 809
spec 22 4649 4754
spec 4753 112 4755
subst 4663 4665 4643 4750 4756
= 4610 3539
= 4609 1
+ 4633 364
+ 51 4760
* 13 4761
+ 5 17
+ 4652 512
+ 51 4764
* 4763 4765
= 4766 1
+ 4634 4635
+ 1 4768
+ 4769 4647
+ 4653 4654
+ 5 4771
+ 4772 4658
= 4773 1
+ 4768 4647
+ 1 4775
+ 4771 4658
+ 5 4777
= 4778 8
+ 4771 1
+ 4653 4681
= 4780 4781
spec 4743 4635 4744
spec 4782 4647 4783
refl 4776
law 4785
subst 4779 4775 4649 4784 4786
+ 4772 1
+ 5 4780
= 4788 4789
spec 22 4768 4754
spec 4790 4647 4791
subst 4774 4776 4650 4787 4792
* 1 4761
* 5 4761
+ 4794 4795
* 5 4765
* 17 4765
+ 4797 4798
= 4799 1
+ 4769 4795
+ 4772 4798
= 4802 4788
= 4798 1
* 5 51
* 5 4760
+ 4805 4806
* 17 51
* 17 4764
+ 4808 4809
= 4810 1
+ 5 4806
+ 17 4809
= 4813 25
+ 4652 1
* 17 4815
+ 4655 70
= 4816 4817
* 112 8
+ 148 238
= 4819 4820
all 4821
spec 74 5 809
spec 4822 4633 4823
spec 4818 364 4824
refl 4812
law 4826
subst 4814 4806 4646 4825 4827
+ 1 4809
= 4810 4829
spec 53 5 809
refl 4807
law 4832
subst 4830 4805 5 4831 4833
subst 4811 4812 4647 4828 4834
* 17 216
+ 4808 70
= 4836 4837
spec 4822 51 4823
spec 4838 4760 4839
subst 4804 4807 4647 4835 4840
refl 4801
law 4842
subst 4803 4795 4647 4841 4843
+ 1 4798
= 4799 4845
= 4797 1
* 1 4760
+ 52 4848
* 5 4764
+ 4805 4850
= 4851 1
+ 1 4848
+ 5 4850
= 4854 8
* 5 4815
+ 4653 59
= 4856 4857
spec 74 1 809
spec 73 4633 4859
spec 4858 364 4860
refl 4853
law 4862
subst 4855 4848 4768 4861 4863
+ 1 4850
= 4851 4865
spec 53 1 809
refl 4849
law 4868
subst 4866 52 1 4867 4869
subst 4852 4853 4769 4864 4870
* 5 216
+ 4805 59
= 4872 4873
spec 73 51 4859
spec 4874 4760 4875
subst 4847 4849 4769 4871 4876
refl 4796
law 4878
subst 4846 4794 4769 4877 4879
subst 4800 4801 4770 4844 4880
* 4763 1
+ 59 70
= 4882 4883
spec 80 1 809
spec 79 5 4885
spec 4884 4761 4886
subst 4767 4796 4770 4881 4887
subst 4767 4770 4650 4793 4888
* 13 2764
* 4763 2799
= 4891 4882
= 2799 1
+ 4760 51
+ 4764 51
= 4895 1
+ 51 364
+ 4633 4897
+ 4652 216
+ 51 4815
= 4899 4900
+ 4693 8
+ 4693 1
+ 5 4903
= 4902 4904
all 4905
spec 34 4633 809
spec 4906 51 4907
spec 4901 364 4908
+ 364 51
+ 4633 4910
+ 512 51
+ 4652 4912
= 4913 4815
+ 1 512
= 2145 4915
spec 15 364 809
spec 4916 51 4917
refl 4911
law 4919
subst 4914 4910 4897 4918 4920
+ 4764 1
+ 4652 2145
= 4922 4923
+ 4693 5
+ 4925 1
= 4926 4902
all 4927
spec 23 4633 809
spec 4928 364 4929
spec 4924 51 4930
subst 4896 4911 4898 4921 4931
subst 4896 4898 4761 4909 4932
s 4760
= 1 4895
+ 4760 0
s 4936
+ 4764 0
s 4938
= 4939 193
add0 4760
law 4941
refl 4937
law 4943
subst 4940 4936 4760 4942 4944
addS 4760 0
law 4946
subst 4896 4937 4934 4945 4947
refl 4894
law 4949
subst 4935 4894 4934 4948 4950
= 2799 193
= 2798 1
+ 51 127
* 4954 364
* 4897 512
= 4956 1
+ 364 4633
spec 4916 4633 4917
+ 4275 4633
* 51 512
+ 4961 4652
+ 1 4652
= 4962 4963
spec 56 364 809
refl 4960
law 4966
subst 4964 4275 364 4965 4967
* 4897 1
* 364 1
+ 55 4970
= 4969 4971
+ 51 5
* 4973 1
+ 55 59
= 4974 4975
all 4976
spec 80 51 809
spec 4977 127 4978
spec 4972 364 4979
subst 4957 4960 4958 4968 4980
subst 4957 4958 4760 4959 4981
* 1 512
= 2798 4983
= 563 1
+ 127 51
= 2133 3543
spec 15 127 809
spec 4987 51 4988
= 1 4910
= 4910 1
+ 127 0
s 4992
+ 364 0
s 4994
= 4995 193
add0 127
law 4997
refl 4993
law 4999
subst 4996 4992 127 4998 5000
addS 127 0
law 5002
subst 4991 4993 561 5001 5003
refl 4986
law 5005
subst 4990 4986 561 5004 5006
subst 4985 4986 4954 4989 5007
refl 2763
law 5009
subst 4984 561 4954 5008 5010
subst 4953 4955 4760 4982 5011
refl 2764
law 5013
subst 4952 2763 4760 5012 5014
subst 4893 4934 4894 4951 5015
subst 4893 4894 4761 4933 5016
refl 4890
law 5018
subst 4892 2764 4761 5017 5019
= 4609 2804
spec 4119 1 4120
refl 4605
law 5023
subst 5021 8 13 5022 5024
subst 4759 4890 4762 5020 5025
subst 4759 4762 4650 4889 5026
refl 4606
law 5028
subst 4758 4605 4650 5027 5029
subst 4645 4651 4643 4757 5030
subst 4644 4606 4643 5031 5029
+ 4640 4769
+ 4656 127
+ 4655 5034
+ 17 5035
+ 5036 4772
= 5037 1
+ 4635 4639
+ 4634 5039
+ 1 5040
+ 5 5041
+ 4654 5035
+ 4653 5043
+ 5 5044
+ 17 5045
= 5046 1
+ 5 5040
+ 1 5048
+ 17 5044
+ 5 5050
= 5051 8
= 5050 1
+ 5 5039
+ 4634 5054
+ 17 5043
+ 4653 5056
= 5057 4674
+ 17 4681
+ 4654 25
= 5059 5060
+ 5 113
= 4709 5062
all 5063
spec 34 5 809
spec 5064 4635 5065
spec 5061 4639 5066
refl 5055
law 5068
subst 5058 5054 4641 5067 5069
+ 17 4674
+ 4653 25
= 5071 5072
spec 5064 4634 5065
spec 5073 5039 5074
subst 5053 5055 4642 5070 5075
refl 5049
law 5077
subst 5052 5048 4642 5076 5078
spec 5064 1 5065
spec 32 5040 5080
subst 5047 5049 4643 5079 5081
+ 4639 4769
+ 5 5083
+ 5035 4772
+ 17 5085
= 5086 25
= 5085 1
+ 4635 4638
+ 4634 5089
+ 1 5090
+ 4636 5091
+ 4654 5034
+ 4653 5093
+ 5 5094
+ 4655 5095
= 5096 1
+ 4636 5090
+ 1 5098
+ 4655 5094
+ 5 5100
= 5101 8
= 5100 1
+ 4636 5089
+ 4634 5104
+ 4655 5093
+ 4653 5106
= 5107 4674
+ 4655 4681
+ 4655 1
+ 4654 5110
= 5109 5111
+ 4694 1
+ 5 5113
= 4697 5114
all 5115
spec 34 4636 809
spec 5116 4635 5117
spec 5112 4638 5118
refl 5105
law 5120
subst 5108 5104 5039 5119 5121
+ 4655 4674
+ 4653 5110
= 5123 5124
spec 5116 4634 5117
spec 5125 5089 5126
subst 5103 5105 5040 5122 5127
refl 5099
law 5129
subst 5102 5098 5040 5128 5130
+ 4655 8
+ 5 5110
= 5132 5133
spec 5116 1 5117
spec 5134 5090 5135
subst 5097 5099 5041 5131 5136
+ 4638 4769
+ 4636 5138
+ 5034 4772
+ 4655 5140
= 5141 5110
= 5140 1
+ 4635 112
+ 4634 5144
+ 1 5145
+ 4637 5146
+ 4654 127
+ 4653 5148
+ 5 5149
+ 4656 5150
= 5151 1
+ 4637 5145
+ 1 5153
+ 4656 5149
+ 5 5155
= 5156 8
= 5155 1
+ 4637 5144
+ 4634 5159
+ 4656 5148
+ 4653 5161
= 5162 4674
+ 4656 4681
+ 4654 4690
= 5164 5165
* 112 519
+ 5167 8
+ 5167 1
+ 5 5169
= 5168 5170
all 5171
spec 34 4637 809
spec 5172 4635 5173
spec 5166 112 5174
refl 5160
law 5176
subst 5163 5159 5089 5175 5177
+ 4656 4674
+ 4653 4690
= 5179 5180
spec 5172 4634 5173
spec 5181 5144 5182
subst 5158 5160 5090 5178 5183
refl 5154
law 5185
subst 5157 5153 5090 5184 5186
+ 4656 8
+ 5 4690
= 5188 5189
spec 5172 1 5173
spec 5190 5145 5191
subst 5152 5154 5091 5187 5192
+ 112 4769
+ 4637 5194
+ 127 4772
+ 4656 5196
= 5197 4690
= 5196 1
+ 112 4768
+ 1 5200
+ 127 4771
+ 5 5202
= 5203 8
= 5202 1
+ 112 4635
+ 4634 5206
+ 127 4654
+ 4653 5208
= 5209 4674
= 128 3539
spec 15 112 809
spec 5211 4635 5212
refl 5207
law 5214
subst 5210 5206 5144 5213 5215
+ 127 4674
+ 4653 128
= 5217 5218
+ 364 8
+ 5 2133
= 5220 5221
all 5222
spec 34 112 809
spec 5223 4634 5224
spec 5219 4635 5225
subst 5205 5207 5145 5216 5226
refl 5201
law 5228
subst 5204 5200 5145 5227 5229
+ 127 8
+ 5 128
= 5231 5232
spec 5223 1 5224
spec 5233 4768 5234
subst 5199 5201 5146 5230 5235
refl 5195
law 5237
subst 5198 5194 5146 5236 5238
+ 5034 1
+ 4656 128
= 5240 5241
+ 5167 5
+ 5243 1
= 5244 5168
all 5245
spec 23 4637 809
spec 5246 112 5247
spec 5242 4769 5248
subst 5143 5195 5147 5239 5249
subst 5143 5147 5091 5193 5250
refl 5139
law 5252
subst 5142 5138 5091 5251 5253
+ 5035 1
+ 4655 5240
= 5255 5256
spec 4699 4638 4700
spec 5257 4769 5258
subst 5088 5139 5092 5254 5259
subst 5088 5092 5041 5137 5260
refl 5084
law 5262
subst 5087 5083 5041 5261 5263
+ 5036 1
+ 17 5255
= 5265 5266
spec 4711 4639 4712
spec 5267 4769 5268
subst 5038 5084 5042 5264 5269
subst 5038 5042 4643 5082 5270
+ 4640 3364
+ 5036 4623
= 5273 5265
= 4623 1
* 4761 1
* 4765 5
= 5277 1
* 4760 1
+ 55 5279
* 4764 5
+ 760 5281
= 5282 1
+ 1 5279
+ 5 5281
= 5285 8
= 5281 1
* 4633 1
+ 5288 4970
* 4652 5
* 512 5
+ 5290 5291
= 5292 1
+ 4634 4970
+ 4653 5291
= 5295 4674
* 512 1
= 5297 4983
spec 66 364 809
spec 5298 1 5299
refl 5294
law 5301
subst 5296 4970 4635 5300 5302
+ 1 5291
= 5292 5304
= 5290 1
* 127 4635
* 364 4654
= 5308 1
* 1 127
* 5310 364
* 4637 1
* 5 4970
= 5312 5313
spec 86 1 809
spec 85 127 5315
spec 5314 364 5316
* 127 1
* 5318 364
* 364 5
* 5320 512
= 5321 4983
= 4970 4635
spec 66 127 809
spec 5323 1 5324
refl 5319
law 5326
subst 5322 5318 5310 5325 5327
= 1 5321
* 5320 1
* 364 59
= 5330 5331
* 5291 1
* 512 59
= 5333 5334
all 5335
spec 86 127 809
spec 5336 1 5337
spec 5332 364 5338
subst 5329 5319 5307 5339 5327
subst 5309 5319 5311 5328 5340
subst 5309 5311 4634 5317 5341
* 127 4970
* 364 5291
= 5344 4970
refl 5343
law 5346
subst 5345 4970 4635 5300 5347
* 4652 1
* 364 5297
= 5349 5350
spec 5336 364 5337
spec 5351 1 5352
subst 5306 5343 5307 5348 5353
subst 5306 5307 4634 5342 5354
refl 5289
law 5356
subst 5305 5288 4634 5355 5357
subst 5293 5294 4768 5303 5358
* 4764 1
+ 5349 5297
= 5360 5361
* 4925 1
* 4693 1
+ 5364 59
= 5363 5365
all 5366
spec 80 4633 809
spec 5367 364 5368
spec 5362 1 5369
subst 5287 5289 4768 5359 5370
refl 5284
law 5372
subst 5286 5279 4768 5371 5373
+ 1 5281
= 5282 5375
spec 56 1 809
refl 5280
law 5378
subst 5376 55 1 5377 5379
subst 5283 5284 4769 5374 5380
* 4765 1
+ 55 5360
= 5382 5383
spec 4977 4760 4978
spec 5384 1 5385
subst 5278 5280 4769 5381 5386
= 4623 64
subst 5388 2764 4761 5017 4626
subst 5275 5276 4769 5387 5389
refl 5272
law 5391
subst 5274 3364 4769 5390 5392
+ 1 4623
= 4631 5394
= 4619 1
= 4619 3539
= 4618 1
= 4618 70
refl 4612
law 5400
subst 5399 2764 4761 5017 5401
subst 5398 4795 4647 4841 5402
refl 4613
law 5404
subst 5397 4612 4647 5403 5405
subst 5396 4677 4640 4715 5406
+ 4613 3364
refl 5408
law 5409
subst 5395 4613 4640 5407 5410
subst 4632 5272 5033 5393 5411
subst 4632 5033 4643 5271 5412
subst 4632 4643 4606 5032 5413
subst 4621 3364 17 4630 5414
subst 4611 4613 512 4617 5415
mp 4607 4608 5416
intro 5417
mp 4604 809 5418
intro 5419
gen 5420
mp 4598 809 5421
intro 5422
dne 5423
mp 4595 809 5424
intro 5425
gen 5426
mp 465 4590 5427
intro 5428
dne 5429
mp 479 4584 5430
intro 5431
intro 5432
intro 5433
gen 5434
gen 5435
gen 5436
gen 5437
gen 5438
mp 489 4577 5439
intro 5440
* 127 112
+ 5442 17
* 666 5443
+ 112 5444
= 5445 1
* 5 112
* 1 5447
* 17 112
* 1 5449
* 112 112
* 17 5451
* 1 5452
+ 17 5449
+ 5 5454
+ 5453 5455
+ 5450 5456
+ 5448 5457
+ 64 5458
* 5 5443
+ 5460 112
* 5461 561
+ 5462 17
= 1 5463
= 5463 1
+ 5453 5454
+ 5450 5466
+ 5448 5467
+ 64 5468
+ 5469 5
* 5 17
* 17 127
* 5 5472
* 112 127
* 5 5474
* 127 127
* 112 5476
* 5 5477
+ 112 5474
+ 5478 5479
+ 5475 5480
+ 5473 5481
+ 5471 5482
+ 5483 17
= 5484 1
+ 5468 5
+ 64 5486
+ 5482 17
+ 5471 5488
+ 5471 1
= 5489 5490
= 5488 1
+ 5467 5
+ 5448 5493
+ 5481 17
+ 5473 5495
+ 5473 1
= 5496 5497
= 5495 1
+ 5466 5
+ 5450 5500
+ 5480 17
+ 5475 5502
+ 5475 1
= 5503 5504
= 5502 1
+ 5454 5
+ 5453 5507
+ 5479 17
+ 5478 5509
+ 5478 1
= 5510 5511
= 5509 1
+ 5 5449
+ 17 5514
+ 112 25
+ 17 113
= 5516 5517
all 5233
spec 34 17 809
spec 5519 5 5520
spec 5518 5449 5521
+ 5449 5
+ 17 5523
+ 5474 17
+ 112 5525
= 5526 113
+ 5474 1
+ 1 5474
= 5528 5529
spec 15 5449 809
spec 5530 5 5531
refl 5524
law 5533
subst 5527 5523 5514 5532 5534
+ 5479 1
+ 112 5528
= 5536 5537
+ 2223 1
= 5539 5231
all 5540
spec 23 17 809
spec 5541 5449 5542
spec 5538 5 5543
subst 5513 5524 5515 5535 5544
subst 5513 5515 5455 5522 5545
refl 5508
law 5547
subst 5512 5507 5455 5546 5548
+ 5480 1
+ 5478 5536
= 5550 5551
* 364 364
* 127 5553
* 17 5554
+ 5555 5
+ 5556 1
+ 5555 8
= 5557 5558
all 5559
spec 23 5453 809
spec 5560 5454 5561
spec 5552 5 5562
subst 5506 5508 5456 5549 5563
refl 5501
law 5565
subst 5505 5500 5456 5564 5566
+ 5481 1
+ 5475 5550
= 5568 5569
* 17 4633
+ 5571 5
+ 5572 1
+ 5571 8
= 5573 5574
all 5575
spec 23 5450 809
spec 5576 5466 5577
spec 5570 5 5578
subst 5499 5501 5457 5567 5579
refl 5494
law 5581
subst 5498 5493 5457 5580 5582
+ 5482 1
+ 5473 5568
= 5584 5585
* 112 364
* 17 5587
+ 5588 5
+ 5589 1
+ 5588 8
= 5590 5591
all 5592
spec 23 5448 809
spec 5593 5467 5594
spec 5586 5 5595
subst 5492 5494 5458 5583 5596
refl 5487
law 5598
subst 5491 5486 5458 5597 5599
+ 5483 1
+ 5471 5584
= 5601 5602
+ 5523 1
+ 5449 8
= 5604 5605
all 5606
spec 23 64 809
spec 5607 5468 5608
spec 5603 5 5609
subst 5485 5487 5459 5600 5610
= 5463 42
= 5462 1
+ 5450 17
+ 64 5614
+ 51 112
* 5615 5616
+ 5475 112
+ 5471 5618
* 5619 4954
= 5620 1
+ 64 5448
+ 5622 5467
+ 5471 5473
+ 5624 1
+ 5471 5497
= 5625 5626
spec 5607 5448 5608
spec 5627 5467 5628
* 64 5616
* 5614 5616
+ 5630 5631
* 5471 4954
* 5618 4954
+ 5633 5634
= 5635 1
+ 5622 5631
+ 5624 5634
= 5638 5625
= 5634 1
+ 5450 5453
+ 5641 5454
+ 5475 5478
+ 5643 1
+ 5475 5511
= 5644 5645
spec 5576 5453 5577
spec 5646 5454 5647
* 5450 5616
* 17 5616
+ 5649 5650
* 5475 4954
* 112 4954
+ 5652 5653
= 5654 1
+ 5641 5650
+ 5643 5653
= 5657 5644
= 5653 1
+ 4808 5449
* 112 51
+ 5661 5474
= 5662 5529
spec 53 17 809
refl 5660
law 5665
subst 5663 4808 17 5664 5666
* 112 216
+ 5661 238
= 5668 5669
* 127 8
* 127 5
+ 5672 5318
= 5671 5673
all 5674
spec 74 17 809
spec 5675 51 5676
spec 5670 112 5677
subst 5659 5660 5454 5667 5678
refl 5656
law 5680
subst 5658 5650 5454 5679 5681
+ 1 5653
= 5654 5683
= 5652 1
* 5450 51
* 5450 112
+ 5686 5687
* 5475 51
* 5475 127
+ 5689 5690
= 5691 1
+ 5450 5687
+ 5475 5690
= 5694 5504
= 5690 1
* 5449 112
* 1 5697
* 5474 127
* 5 5699
= 5700 59
* 5474 1
* 112 5318
= 5702 5703
* 5672 1
* 127 59
= 5705 5706
all 5707
spec 86 17 809
spec 5708 112 5709
spec 5704 112 5710
refl 5698
law 5712
subst 5701 5697 5452 5711 5713
* 5475 1
* 5 5702
= 5715 5716
spec 85 5449 5315
spec 5717 112 5718
subst 5696 5698 5453 5714 5719
refl 5693
law 5721
subst 5695 5687 5453 5720 5722
+ 1 5690
= 5691 5724
spec 53 5450 809
refl 5688
law 5727
subst 5725 5686 5450 5726 5728
subst 5692 5693 5641 5723 5729
* 5475 216
+ 5689 5715
= 5731 5732
* 5571 8
* 5571 5
* 5571 1
+ 5735 5736
= 5734 5737
all 5738
spec 74 5450 809
spec 5739 51 5740
spec 5733 112 5741
subst 5685 5688 5641 5730 5742
refl 5651
law 5744
subst 5684 5649 5641 5743 5745
subst 5655 5656 5642 5682 5746
* 5618 1
+ 5715 238
= 5748 5749
* 5572 1
+ 5736 59
= 5751 5752
all 5753
spec 80 5450 809
spec 5754 17 5755
spec 5750 5616 5756
subst 5640 5651 5642 5747 5757
subst 5640 5642 5467 5648 5758
refl 5637
law 5760
subst 5639 5631 5467 5759 5761
+ 1 5634
= 5635 5763
= 5633 1
* 64 51
* 64 112
+ 5766 5767
* 5471 51
* 5471 127
+ 5769 5770
= 5771 1
+ 64 5767
+ 5471 5770
= 5774 5490
* 5471 1
* 5 70
= 5776 5777
spec 85 5 5315
spec 5778 112 5779
refl 5773
law 5781
subst 5775 5767 5448 5780 5782
+ 1 5770
= 5771 5784
spec 53 64 809
refl 5768
law 5787
subst 5785 5766 64 5786 5788
subst 5772 5773 5622 5783 5789
* 5471 216
+ 5769 5776
= 5791 5792
* 5449 8
* 5449 5
* 5449 1
+ 5795 5796
= 5794 5797
all 5798
spec 74 64 809
spec 5799 51 5800
spec 5793 112 5801
subst 5765 5768 5622 5790 5802
refl 5632
law 5804
subst 5764 5630 5622 5803 5805
subst 5636 5637 5623 5762 5806
* 5619 1
+ 5776 5748
= 5808 5809
* 5523 1
+ 5796 59
= 5811 5812
all 5813
spec 80 64 809
spec 5814 5614 5815
spec 5810 5616 5816
subst 5621 5632 5623 5807 5817
subst 5621 5623 5469 5629 5818
* 5615 283
* 5619 561
= 5821 5808
= 561 1
+ 112 51
spec 5211 51 5212
= 1 4986
= 4986 1
+ 112 0
s 5828
= 4993 193
add0 112
law 5831
refl 5829
law 5833
subst 5830 5828 112 5832 5834
addS 112 0
law 5836
subst 5827 5829 283 5835 5837
refl 5824
law 5839
subst 5826 5824 283 5838 5840
subst 5823 5824 5616 5825 5841
refl 5820
law 5843
subst 5822 283 5616 5842 5844
* 1 561
= 5462 5846
= 5461 1
+ 64 5450
+ 5849 17
+ 5471 5475
+ 5851 1
+ 5471 5504
= 5852 5853
spec 5607 5450 5608
spec 5854 17 5855
= 5461 2425
= 5460 1
* 1 5514
* 5 25
+ 5471 59
= 5860 5861
spec 73 5 4859
spec 5862 5449 5863
= 5460 59
= 5443 1
= 5443 42
= 5318 5310
spec 66 112 809
spec 5868 17 5869
refl 445
law 5871
subst 5867 348 5449 5870 5872
subst 5866 5523 5514 5532 5873
refl 448
law 5875
subst 5865 445 5514 5874 5876
subst 5858 5859 5849 5864 5877
refl 449
law 5879
subst 5857 448 5849 5878 5880
subst 5848 5850 5615 5856 5881
refl 450
law 5883
subst 5847 449 5615 5882 5884
subst 5613 5820 5617 5845 5885
subst 5613 5617 5469 5819 5886
refl 451
law 5888
subst 5612 450 5469 5887 5889
subst 5465 5470 5459 5611 5890
subst 5464 451 5459 5891 5889
+ 5453 5514
+ 5450 5893
+ 5448 5894
+ 64 5895
+ 17 5896
+ 17 5474
+ 5478 5898
+ 5475 5899
+ 5473 5900
+ 5471 5901
+ 112 5902
= 5903 1
+ 17 5895
+ 64 5905
+ 112 5901
+ 5471 5907
= 5908 5490
= 5907 1
+ 17 5894
+ 5448 5911
+ 112 5900
+ 5473 5913
= 5914 5497
= 5913 1
+ 17 5893
+ 5450 5917
+ 112 5899
+ 5475 5919
= 5920 5504
= 5919 1
+ 5453 5515
+ 112 5898
+ 5478 5924
= 5925 5511
refl 5923
law 5927
subst 5926 5515 5455 5522 5928
+ 112 5511
+ 5478 113
= 5930 5931
spec 5519 5453 5520
spec 5932 5514 5933
subst 5922 5923 5456 5929 5934
refl 5918
law 5936
subst 5921 5917 5456 5935 5937
+ 112 5504
+ 5475 113
= 5939 5940
spec 5519 5450 5520
spec 5941 5893 5942
subst 5916 5918 5457 5938 5943
refl 5912
law 5945
subst 5915 5911 5457 5944 5946
+ 112 5497
+ 5473 113
= 5948 5949
spec 5519 5448 5520
spec 5950 5894 5951
subst 5910 5912 5458 5947 5952
refl 5906
law 5954
subst 5909 5905 5458 5953 5955
+ 112 5490
+ 5471 113
= 5957 5958
spec 5519 64 5520
spec 5959 5895 5960
subst 5904 5906 5459 5956 5961
= 5445 113
= 5444 1
* 1 112
+ 1 5965
+ 51 5966
* 5967 5514
* 5 127
+ 5 5969
+ 51 5970
* 5971 5898
= 5972 1
+ 5448 5641
+ 64 5974
+ 5514 5975
+ 5473 5643
+ 5471 5977
+ 5898 5978
= 5979 1
+ 5453 5449
+ 5450 5981
+ 5448 5982
+ 64 5983
+ 5 5984
+ 5478 5474
+ 5475 5986
+ 5473 5987
+ 5471 5988
+ 17 5989
= 5990 1
+ 5 5983
+ 64 5992
+ 17 5988
+ 5471 5994
= 5995 5490
= 5994 1
+ 5 5982
+ 5448 5998
+ 17 5987
+ 5473 6000
= 6001 5497
= 6000 1
+ 5 5981
+ 5450 6004
+ 17 5986
+ 5475 6006
= 6007 5504
+ 17 5511
+ 5478 25
= 6009 6010
spec 5064 5453 5065
spec 6011 5449 6012
refl 6005
law 6014
subst 6008 6004 5893 6013 6015
+ 17 5504
+ 5475 25
= 6017 6018
spec 5064 5450 5065
spec 6019 5981 6020
subst 6003 6005 5894 6016 6021
refl 5999
law 6023
subst 6002 5998 5894 6022 6024
+ 17 5497
+ 5473 25
= 6026 6027
spec 5064 5448 5065
spec 6028 5982 6029
subst 5997 5999 5895 6025 6030
refl 5993
law 6032
subst 5996 5992 5895 6031 6033
+ 17 5490
+ 5471 25
= 6035 6036
spec 5064 64 5065
spec 6037 5983 6038
subst 5991 5993 5896 6034 6039
+ 5449 5975
+ 5 6041
+ 5474 5978
+ 17 6043
= 6044 25
= 6043 1
+ 5449 5974
+ 64 6047
+ 5474 5977
+ 5471 6049
= 6050 5490
= 6049 1
+ 5449 5641
+ 5448 6053
+ 5474 5643
+ 5473 6055
= 6056 5497
= 6055 1
+ 5449 5453
+ 5450 6059
+ 5474 5478
+ 5475 6061
= 6062 5504
spec 5530 5453 5531
refl 6060
law 6065
subst 6063 6059 5981 6064 6066
+ 5474 5504
+ 5475 5528
= 6068 6069
+ 4633 8
+ 4633 1
+ 5 6072
= 6071 6073
all 6074
spec 34 5449 809
spec 6075 5450 6076
spec 6070 5453 6077
subst 6058 6060 5982 6067 6078
refl 6054
law 6080
subst 6057 6053 5982 6079 6081
+ 5474 5497
+ 5473 5528
= 6083 6084
spec 6075 5448 6076
spec 6085 5641 6086
subst 6052 6054 5983 6082 6087
refl 6048
law 6089
subst 6051 6047 5983 6088 6090
+ 5474 5490
+ 5471 5528
= 6092 6093
spec 6075 64 6076
spec 6094 5974 6095
subst 6046 6048 5984 6091 6096
refl 6042
law 6098
subst 6045 6041 5984 6097 6099
+ 5898 1
+ 17 5528
= 6101 6102
spec 4711 5449 4712
spec 6103 5975 6104
subst 5980 6042 5985 6100 6105
subst 5980 5985 5896 6040 6106
* 51 5514
* 5966 5514
+ 6108 6109
* 51 5898
* 5970 5898
+ 6111 6112
= 6113 1
+ 5514 6109
+ 5898 6112
= 6116 6101
= 6112 1
+ 5448 5453
+ 5849 6119
+ 5473 5478
+ 5851 6121
= 6122 1
+ 5450 6119
+ 64 6124
+ 5475 6121
+ 5471 6126
= 6127 5490
+ 5475 5497
+ 5473 5504
= 6129 6130
+ 5571 1
+ 5 6132
= 5574 6133
all 6134
spec 34 5450 809
spec 6135 5448 6136
spec 6131 5453 6137
refl 6125
law 6139
subst 6128 6124 5974 6138 6140
spec 5854 6119 5855
subst 6123 6125 5975 6141 6142
* 5965 5514
+ 5859 6144
* 5 5898
* 5969 5898
+ 6146 6147
= 6148 1
+ 5849 6144
+ 5851 6147
= 6151 5852
= 6147 1
* 5965 5
* 5965 5449
+ 6154 6155
* 5969 17
* 5969 5474
+ 6157 6158
= 6159 1
+ 5448 6155
+ 5473 6158
= 6162 5497
= 6158 1
* 112 5449
* 1 6165
* 127 5474
* 5 6167
= 6168 59
= 6167 1
* 348 112
* 5442 127
= 6172 5310
refl 6171
law 6174
subst 6173 348 5449 5870 6175
= 1 6172
* 5442 1
* 127 238
= 6178 6179
all 5332
spec 86 112 809
spec 6181 17 6182
spec 6180 112 6183
subst 6177 6171 6165 6184 6175
subst 6170 6171 5697 6176 6185
subst 6170 5697 5452 5711 6186
refl 6166
law 6188
subst 6169 6165 5452 6187 6189
* 5969 1
* 5 5318
= 6191 6192
spec 85 112 5315
spec 6193 5449 6194
subst 6164 6166 5453 6190 6195
refl 6161
law 6197
subst 6163 6155 5453 6196 6198
+ 1 6158
= 6159 6200
= 6157 1
* 1 148
* 5 146
= 6204 59
spec 5868 5 5869
refl 6203
law 6207
subst 6205 148 5447 6206 6208
spec 6193 5 6194
subst 6202 6203 5448 6209 6210
refl 6156
law 6212
subst 6201 6154 5448 6211 6213
subst 6160 6161 6119 6199 6214
* 5969 25
+ 6157 6191
= 6216 6217
* 17 364
* 6219 8
* 6219 5
* 6219 1
+ 6221 6222
= 6220 6223
all 6224
spec 74 5965 809
spec 6225 5 6226
spec 6218 5449 6227
subst 6153 6156 6119 6215 6228
refl 6150
law 6230
subst 6152 6144 6119 6229 6231
+ 1 6147
= 6148 6233
refl 6145
law 6235
subst 6234 5859 5849 5864 6236
subst 6149 6150 6120 6232 6237
* 5970 1
+ 59 6191
= 6239 6240
spec 79 5965 4885
spec 6241 5514 6242
subst 6118 6145 6120 6238 6243
subst 6118 6120 5975 6143 6244
refl 6115
law 6246
subst 6117 6109 5975 6245 6247
+ 1 6112
= 6113 6249
= 6111 1
* 51 5449
+ 760 6252
* 51 5474
+ 1126 6254
= 6255 1
+ 5 6252
+ 17 6254
= 6258 25
spec 56 5449 809
refl 6257
law 6261
subst 6259 6252 5449 6260 6262
+ 1 6254
= 6255 6264
spec 56 5 809
refl 6253
law 6267
subst 6265 760 5 6266 6268
subst 6256 6257 5514 6263 6269
* 51 25
+ 1126 55
= 6271 6272
* 51 8
+ 760 55
= 6274 6275
all 6276
spec 74 51 809
spec 6277 5 6278
spec 6273 5449 6279
subst 6251 6253 5514 6270 6280
refl 6110
law 6282
subst 6250 6108 5514 6281 6283
subst 6114 6115 5976 6248 6284
* 5971 1
+ 55 6239
= 6286 6287
spec 4977 5966 4978
spec 6288 5514 6289
subst 5973 6110 5976 6285 6290
subst 5973 5976 5896 6107 6291
* 5967 445
* 5971 5443
= 6294 6286
refl 6293
law 6296
subst 6295 445 5514 5874 6297
* 1 5443
= 5444 6299
= 666 1
+ 5966 51
+ 5970 51
= 6303 1
+ 51 5965
+ 1 6305
+ 5 216
+ 51 8
= 6307 6308
spec 34 1 809
spec 33 51 6310
spec 6309 5965 6311
+ 5965 51
+ 1 6313
+ 5969 51
+ 5 6315
= 6316 8
+ 5969 1
+ 1 5969
= 6318 6319
spec 15 5965 809
spec 6320 51 6321
refl 6314
law 6323
subst 6317 6313 6305 6322 6324
+ 5970 1
+ 5 6318
= 6326 6327
spec 22 5965 4754
spec 6328 51 6329
subst 6304 6314 6306 6325 6330
subst 6304 6306 5967 6312 6331
s 5966
= 1 6303
+ 5966 0
s 6335
+ 5970 0
s 6337
= 6338 193
add0 5966
law 6340
refl 6336
law 6342
subst 6339 6335 5966 6341 6343
addS 5966 0
law 6345
subst 6304 6336 6333 6344 6346
refl 6302
law 6348
subst 6334 6302 6333 6347 6349
= 666 193
= 568 1
* 5616 1
* 4954 5
= 6354 1
+ 55 238
+ 760 5672
= 6357 1
+ 1 238
+ 5 5672
= 6360 8
spec 5868 1 5869
refl 6359
law 6363
subst 6361 238 5965 6362 6364
+ 1 5672
= 6357 6366
refl 6356
law 6368
subst 6367 55 1 5377 6369
subst 6358 6359 5966 6365 6370
* 4954 1
+ 55 5318
= 6372 6373
spec 4977 112 4978
spec 6374 1 6375
subst 6355 6356 5966 6371 6376
= 568 64
refl 288
law 6379
subst 6378 283 5616 5842 6380
subst 6352 6353 5966 6377 6381
refl 444
law 6383
subst 6351 288 5966 6382 6384
subst 6301 6333 6302 6350 6385
subst 6301 6302 5967 6332 6386
refl 446
law 6388
subst 6300 444 5967 6387 6389
subst 5964 6293 5968 6298 6390
subst 5964 5968 5896 6292 6391
refl 447
law 6393
subst 5963 446 5896 6392 6394
subst 5446 5897 5459 5962 6395
subst 5446 5459 451 5892 6396
gen 6397
gen 6398
gen 6399
gen 6400
mp 456 5441 6401
intro 6402
imp 423 4150
all 6404
imp 6405 89
all 6406
imp 6407 89
imp 204 6408
all 6409
spec 6409 1 809
spec 92 1 809
mp 92 6411 6412
intro 6413
imp 287 4150
all 6415
imp 6416 89
all 6417
imp 6418 89
imp 379 6419
imp 6409 6420
all 6421
= 7 0
imp 6423 89
all 6424
imp 6425 89
imp 6426 434
all 6427
imp 6428 89
all 6429
imp 6430 89
imp 97 6431
ind 6409
* 6 112
s 6434
* 6435 1
* 303 0
s 6437
= 6436 6438
imp 6439 89
all 6440
imp 6441 89
imp 6426 6442
all 6443
spec 6429 0 809
spec 181 1 809
imp 97 186
imp 2661 6447
= 665 17
imp 6449 89
all 6450
imp 6451 89
imp 108 1221
imp 6452 6453
all 6454
spec 125 193 809
spec 6455 0 6456
spec 6448 1 6457
mp 6426 6458 809
spec 97 1 809
mp 97 6459 6460
mp 180 6446 6461
intro 6462
dne 6463
intro 6464
gen 6465
mp 6444 6445 6466
intro 6467
intro 6468
mp 6432 6433 6469
spec 3323 5 3324
mp 102 6471 3326
mp 379 6472 809
mp 204 809 6473
= 7 561
imp 6475 89
all 6476
imp 6477 89
* 2799 17
s 6479
= 4160 6480
imp 6481 89
all 6482
imp 6483 89
imp 6478 6484
all 6485
imp 6486 89
all 6487
imp 6488 89
* 384 5
= 6490 4372
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
= 113 112
imp 6497 89
all 6498
imp 6499 89
* 514 5
= 6501 4383
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 4141 6508
imp 4311 6509
imp 2797 6510
imp 2790 6511
imp 2309 2847
imp 229 6513
all 6514
* 685 5
s 4408
= 6516 6517
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 379 6524
imp 2928 6525
imp 6515 6526
imp 2843 6527
all 6528
= 216 519
imp 6530 89
all 6531
imp 6532 89
= 59 690
imp 6534 89
all 6535
imp 6536 89
imp 363 6537
imp 229 6538
all 6539
* 718 5
* 1970 1
s 6542
= 6541 6543
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 379 6550
imp 375 6551
imp 6540 6552
imp 6533 6553
all 6554
all 6555
spec 400 112 809
spec 6556 17 6557
spec 6529 17 6558
spec 6512 5 6559
mp 359 6560 809
mp 371 6561 809
spec 92 17 809
mp 6500 6562 6563
mp 740 6564 809
= 7 563
imp 6566 89
all 6567
imp 6568 89
* 4513 17
s 6570
= 4545 6571
imp 6572 89
all 6573
imp 6574 89
imp 6569 6575
all 6576
imp 6577 89
all 6578
imp 6579 89
= 7 857
imp 6581 89
all 6582
imp 6583 89
* 3072 1
* 3103 17
s 6586
= 6585 6587
imp 6588 89
all 6589
imp 6590 89
imp 6584 6591
all 6592
imp 6593 89
all 6594
imp 6595 89
* 127 6571
+ 6597 17
* 4513 6598
s 6599
= 4545 6600
imp 6601 89
all 6602
imp 6603 89
imp 6569 6604
all 6605
* 17 4372
+ 6607 1
spec 6594 6608 809
* 718 1
= 6610 5
imp 6611 89
all 6612
imp 6613 89
s 4623
* 4209 6615
* 112 6615
+ 6617 5
* 2799 6618
s 6619
= 1 6600
* 4513 1
s 6622
* 127 6623
+ 6624 1
* 4513 6625
s 6626
* 4515 6623
= 6627 6628
* 3103 1
s 6630
* 5 6631
+ 6632 1
* 3103 6633
s 6634
* 3103 5
s 6636
* 6637 6631
= 6635 6638
all 6639
spec 411 2799 809
spec 6640 112 6641
spec 6629 5 6642
refl 6620
law 6644
subst 6621 6620 6616 6643 6645
= 1 127
imp 6647 89
* 4515 6571
= 4545 6649
imp 6650 89
all 6651
imp 6652 89
* 3103 364
s 6654
= 6610 6655
imp 6656 89
all 6657
imp 6658 89
* 6655 5
= 6610 6660
imp 6661 89
all 6662
imp 6663 89
imp 6659 6664
= 4465 17
imp 6666 89
all 6667
imp 6668 89
= 4465 69
imp 6670 89
all 6671
imp 6672 89
imp 6669 6673
all 6674
* 193 512
s 6676
spec 249 6677 809
spec 6675 4209 6678
spec 6665 6615 6679
= 7 364
imp 6681 89
all 6682
imp 6683 89
= 6585 6655
imp 6685 89
all 6686
imp 6687 89
imp 4542 6688
spec 6689 1 809
spec 209 127 4093
spec 252 1 809
spec 251 127 6692
mp 6569 6693 809
mp 2141 6691 6694
mp 6648 6695 809
mp 6684 6690 6696
mp 4549 6680 6697
mp 6653 809 6698
intro 6699
* 3103 112
s 6701
* 6655 6702
= 6585 6703
imp 6704 89
all 6705
imp 6706 89
subst 3559 1 127 809 3682
* 857 690
s 6709
* 6710 1
= 6711 5
imp 6712 89
all 6713
imp 6714 89
* 6615 4209
= 1 6649
* 4515 1
* 1 4515
= 6718 6719
spec 66 4209 809
spec 6720 6615 6721
refl 6616
law 6723
subst 6717 6616 6716 6722 6724
* 1940 1
= 6726 6571
imp 6727 89
all 6728
imp 6729 89
= 6711 6702
imp 6731 89
all 6732
imp 6733 89
* 6702 5
= 6711 6735
imp 6736 89
all 6737
imp 6738 89
imp 6734 6739
* 810 723
s 6741
* 6742 1
= 6743 17
imp 6744 89
all 6745
imp 6746 89
= 6743 69
imp 6748 89
all 6749
imp 6750 89
imp 6747 6751
all 6752
spec 249 1911 809
spec 6753 6615 6754
spec 6740 4209 6755
* 1911 17
= 6757 6615
spec 6728 17 809
mp 6758 6759 809
intro 6760
mp 6730 6756 6761
subst 6715 6716 6616 6725 6762
subst 6707 127 1 6708 6763
mp 6653 809 6764
intro 6765
mp 6648 6700 6766
intro 6767
dne 6768
subst 6614 6616 6620 6646 6769
intro 6770
gen 6771
mp 6606 6609 6772
intro 6773
mp 6596 809 6774
intro 6775
gen 6776
mp 6493 809 6777
intro 6778
dne 6779
mp 6580 809 6780
intro 6781
gen 6782
mp 6496 6565 6783
intro 6784
dne 6785
mp 6489 809 6786
intro 6787
gen 6788
mp 6407 6474 6789
intro 6790
dne 6791
intro 6792
intro 6793
gen 6794
mp 6422 6470 6795
mp 6410 6414 6796
intro 6797
intro 6798
gen 6799
gen 6800
mp 443 6403 6801
intro 6802
s 148
* 17 6804
+ 6805 5
* 112 6806
s 6807
= 6808 1
* 17 17
* 5 6810
* 1 6811
* 1 17
+ 6813 5471
+ 6812 6814
+ 51 6815
s 348
* 6817 6804
= 1 6818
= 6818 1
+ 51 5471
+ 51 6813
* 6821 6822
+ 51 5449
+ 51 5447
* 6824 6825
= 6826 1
+ 6812 5471
+ 6822 6828
* 5 5452
+ 6830 5449
+ 6825 6831
= 6832 1
+ 6813 6828
+ 51 6834
+ 5447 6831
+ 51 6836
= 6837 216
+ 6830 1
+ 5447 6839
+ 5447 1
+ 6830 6841
= 6840 6842
+ 5472 8
+ 5472 1
+ 5 6845
= 6844 6846
all 6847
spec 34 6813 809
spec 6848 6812 6849
spec 6843 5471 6850
refl 6835
law 6852
subst 6838 6834 6815 6851 6853
+ 6825 1
+ 51 6841
= 6855 6856
+ 4973 1
= 6858 6308
all 6859
spec 23 51 809
spec 6860 6813 6861
spec 6857 6828 6862
subst 6833 6835 6816 6854 6863
* 51 6822
* 5471 6822
+ 6865 6866
* 51 6825
* 5449 6825
+ 6868 6869
= 6870 1
+ 6822 6866
+ 6825 6869
= 6873 6855
= 6869 1
+ 5471 6812
+ 5449 1
+ 1 5449
= 6877 6878
spec 15 5471 809
spec 6879 6812 6880
* 5471 6813
+ 5769 6882
* 5449 51
* 5449 5447
+ 6884 6885
= 6886 1
+ 5471 6882
+ 5449 6885
= 6889 6877
= 6885 1
* 1 6810
* 5 6892
* 5 5451
* 17 6894
= 6895 1
* 64 6810
spec 5778 6810 5779
* 59 6810
* 69 5451
* 1 5451
= 6900 6901
= 70 6813
spec 66 5 809
spec 6903 1 6904
refl 6899
law 6906
subst 6902 59 64 6905 6907
= 1 6900
* 148 1
* 112 59
= 6910 6911
all 6912
spec 86 5 809
spec 6913 1 6914
spec 84 6810 6915
subst 6909 6899 6893 6916 6907
subst 6896 6899 6897 6908 6917
subst 6896 6897 6812 6898 6918
* 17 6813
* 5 6920
* 112 5447
* 17 6922
= 6923 70
= 6922 1
* 6813 17
* 5447 1
* 5 238
= 6927 6928
spec 85 17 5315
spec 6929 17 6930
* 70 17
* 148 112
= 6933 5965
= 238 5965
spec 66 17 809
spec 6935 1 6936
refl 6932
law 6938
subst 6934 70 6813 6937 6939
= 1 6933
spec 5708 1 5709
spec 6912 17 6942
subst 6941 6932 6920 6943 6939
subst 6925 6932 6926 6940 6944
subst 6925 6926 6892 6931 6945
refl 6921
law 6947
subst 6924 6920 6892 6946 6948
* 17 238
= 5796 6950
spec 6913 17 6914
spec 6951 6813 6952
subst 6891 6921 6893 6949 6953
subst 6891 6893 6812 6919 6954
refl 6888
law 6956
subst 6890 6882 6812 6955 6957
+ 1 6885
= 6886 6959
spec 53 5471 809
refl 6883
law 6962
subst 6960 5769 5471 6961 6963
subst 6887 6888 6876 6958 6964
* 5449 216
+ 6884 5796
= 6966 6967
* 5474 8
* 5474 5
+ 6970 5702
= 6969 6971
all 6972
spec 74 5471 809
spec 6973 51 6974
spec 6968 6813 6975
subst 6875 6883 6876 6965 6976
subst 6875 6876 6828 6881 6977
refl 6872
law 6979
subst 6874 6866 6828 6978 6980
+ 1 6869
= 6870 6982
= 6868 1
* 51 51
* 51 6813
+ 6985 6986
* 51 5447
+ 6985 6988
= 6989 1
+ 51 6986
+ 51 6988
= 6992 216
spec 56 6813 809
refl 6991
law 6995
subst 6993 6986 6813 6994 6996
+ 1 6988
= 6989 6998
spec 56 51 809
refl 6987
law 7001
subst 6999 6985 51 7000 7002
subst 6990 6991 6822 6997 7003
* 51 216
+ 6985 55
= 7005 7006
spec 6277 51 6278
spec 7007 6813 7008
subst 6984 6987 6822 7004 7009
refl 6867
law 7011
subst 6983 6865 6822 7010 7012
subst 6871 6872 6829 6981 7013
* 6824 1
+ 55 5796
= 7015 7016
spec 4977 5471 4978
spec 7017 6822 7018
subst 6827 6867 6829 7014 7019
subst 6827 6829 6816 6864 7020
* 6821 402
* 6824 6804
= 7023 7015
= 6804 1
+ 6813 51
+ 1 5447
= 6841 7027
spec 15 6813 809
spec 7028 51 7029
s 6813
+ 5447 51
= 1 7032
= 7032 1
+ 6813 0
s 7035
+ 5447 0
s 7037
= 7038 193
add0 6813
law 7040
refl 7036
law 7042
subst 7039 7035 6813 7041 7043
addS 6813 0
law 7045
subst 7034 7036 7031 7044 7046
refl 7026
law 7048
subst 7033 7026 7031 7047 7049
= 6804 193
refl 402
law 7052
subst 7051 70 6813 6937 7053
subst 7025 7031 7026 7050 7054
subst 7025 7026 6822 7030 7055
refl 7022
law 7057
subst 7024 402 6822 7056 7058
* 1 6804
= 6818 7060
= 6817 1
+ 5471 51
spec 6879 51 6880
s 5471
+ 5449 51
= 1 7066
= 7066 1
+ 5471 0
s 7069
+ 5449 0
s 7071
= 7072 193
add0 5471
law 7074
refl 7070
law 7076
subst 7073 7069 5471 7075 7077
addS 5471 0
law 7079
subst 7068 7070 7065 7078 7080
refl 7063
law 7082
subst 7067 7063 7065 7081 7083
= 6817 193
spec 6935 5 6936
refl 407
law 7087
subst 7085 69 5471 7086 7088
subst 7062 7065 7063 7084 7089
subst 7062 7063 6821 7064 7090
refl 408
law 7092
subst 7061 407 6821 7091 7093
subst 6820 7022 6823 7059 7094
subst 6820 6823 6816 7021 7095
subst 6819 408 6816 7096 7093
+ 6815 51
+ 5447 5449
+ 6830 7099
+ 7100 51
= 7101 1
+ 51 6814
+ 6812 7103
+ 6830 216
+ 51 6839
= 7105 7106
* 17 5477
+ 7108 8
+ 7108 1
+ 5 7110
= 7109 7111
all 7112
spec 34 6812 809
spec 7113 51 7114
spec 7107 6814 7115
+ 6814 51
+ 6812 7117
+ 7099 51
+ 6830 7119
= 7120 6839
= 7119 1
+ 6813 6821
+ 5447 216
= 7124 6856
spec 6848 51 6849
spec 7125 5471 7126
+ 6813 7063
+ 5447 7066
= 7129 6841
refl 7128
law 7131
subst 7130 7063 6821 7064 7132
+ 7099 1
+ 5447 6877
= 7134 7135
+ 5472 5
+ 7137 1
= 7138 6844
all 7139
spec 23 6813 809
spec 7140 5471 7141
spec 7136 51 7142
subst 7122 7128 7123 7133 7143
subst 7122 7123 7103 7127 7144
refl 7118
law 7146
subst 7121 7117 7103 7145 7147
+ 7100 1
+ 6830 7134
= 7149 7150
+ 7108 5
+ 7152 1
= 7153 7109
all 7154
spec 23 6812 809
spec 7155 6814 7156
spec 7151 51 7157
subst 7102 7118 7104 7148 7158
subst 7102 7104 6816 7116 7159
s 6815
= 1 7101
+ 6815 0
s 7163
+ 7100 0
s 7165
= 7166 193
add0 6815
law 7168
refl 7164
law 7170
subst 7167 7163 6815 7169 7171
addS 6815 0
law 7173
subst 7102 7164 7161 7172 7174
refl 7098
law 7176
subst 7162 7098 7161 7175 7177
= 6808 193
= 6807 1
* 1 5471
+ 7181 5
+ 1 7182
* 17 7183
* 5 5449
+ 7185 17
+ 5 7186
* 112 7187
= 7188 1
* 17 7182
+ 70 7190
* 112 7186
+ 148 7192
= 7193 1
+ 6813 7190
+ 5447 7192
= 7196 6841
= 7192 1
* 17 7181
+ 7199 69
* 112 7185
+ 7201 348
= 7202 1
+ 6812 69
+ 6830 348
= 7205 6839
refl 7204
law 7207
subst 7206 69 5471 7086 7208
+ 1 348
= 7202 7210
= 7201 1
* 17 5471
* 1 7213
* 5 6165
= 7215 59
= 6165 1
* 5471 17
spec 6951 17 6952
* 69 17
= 6171 5965
refl 7220
law 7222
subst 7221 69 5471 7086 7223
= 1 6171
* 348 1
* 112 70
= 7226 7227
spec 5708 5 5709
spec 7228 17 7229
subst 7225 7220 7213 7230 7223
subst 7217 7220 7218 7224 7231
subst 7217 7218 6811 7219 7232
refl 7214
law 7234
subst 7216 7213 6811 7233 7235
* 6813 5471
spec 6929 5471 6930
* 70 5471
* 148 5449
= 7240 5450
refl 7239
law 7242
subst 7241 70 6813 6937 7243
= 1 7240
spec 6912 5471 6942
subst 7245 7239 7199 7246 7243
subst 7212 7239 7237 7244 7247
subst 7212 7237 7214 7238 7248
subst 7212 7214 6812 7236 7249
refl 7200
law 7251
subst 7211 7199 6812 7250 7252
subst 7203 7204 6828 7209 7253
+ 7185 1
* 112 7255
+ 7201 238
= 7256 7257
spec 5675 7181 5676
spec 7258 5 7259
subst 7198 7200 6828 7254 7260
refl 7195
law 7262
subst 7197 7190 6828 7261 7263
+ 1 7192
= 7193 7265
refl 7191
law 7267
subst 7266 70 6813 6937 7268
subst 7194 7195 6834 7264 7269
spec 5675 1 5676
spec 4821 7182 7271
subst 7189 7191 6834 7270 7272
subst 7189 6834 6815 6851 7273
= 6807 238
= 6806 1
+ 7182 1
+ 7186 5
= 7278 1
+ 7181 13
+ 7185 8
+ 5 7255
= 7281 7282
* 17 5474
+ 7284 8
+ 7284 1
+ 5 7286
= 7285 7287
all 7288
spec 34 7181 809
spec 7289 1 7290
spec 7283 5 7291
+ 7181 8
+ 7185 18
= 7294 7255
refl 7293
law 7296
subst 7295 8 13 5022 7297
+ 7186 1
+ 7185 25
= 7299 7300
+ 7284 5
+ 7302 1
= 7303 7285
all 7304
spec 23 7181 809
spec 7305 5 7306
spec 7301 1 7307
subst 7279 7293 7280 7298 7308
subst 7279 7280 7183 7292 7309
= 6806 13
= 6805 1
* 5 6822
* 17 6825
= 7314 1
+ 5 7181
spec 4119 7181 4120
* 5 6813
+ 4805 7318
* 17 5447
+ 4808 7320
= 7321 1
+ 5 7318
+ 17 7320
= 7324 25
= 7320 1
* 64 17
spec 5778 17 5779
* 59 17
* 69 112
= 7330 5965
refl 7329
law 7332
subst 7331 59 64 6905 7333
= 1 7330
spec 84 17 6915
subst 7335 7329 7318 7336 7333
subst 7326 7329 7327 7334 7337
subst 7326 7327 7181 7328 7338
refl 7323
law 7340
subst 7325 7318 7181 7339 7341
+ 1 7320
= 7321 7343
refl 7319
law 7345
subst 7344 4805 5 4831 7346
subst 7322 7323 7316 7342 7347
spec 4838 6813 4839
subst 7315 7319 7316 7348 7349
subst 7315 7316 7182 7317 7350
= 6805 70
refl 403
law 7353
subst 7352 402 6822 7056 7354
subst 7312 7313 7182 7351 7355
refl 404
law 7357
subst 7311 403 7182 7356 7358
subst 7276 7277 7183 7310 7359
refl 405
law 7361
subst 7275 404 7183 7360 7362
subst 7180 7184 6815 7274 7363
refl 406
law 7365
subst 7179 405 6815 7364 7366
subst 6809 7161 7098 7178 7367
subst 6809 7098 6816 7160 7368
subst 6809 6816 408 7097 7369
gen 7370
gen 7371
gen 7372
mp 412 6803 7373
intro 7374
* 1236 5
* 1911 1
s 7377
= 7376 7378
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
= 58 364
imp 7386 89
all 7387
spec 2796 193 809
spec 220 1 809
mp 220 7389 7390
= 113 127
imp 7392 89
all 7393
imp 7394 89
imp 635 186
imp 2623 7396
spec 6455 17 6456
spec 7397 112 7398
+ 193 5
= 7400 17
spec 421 5 809
+ 6 17
= 7403 1
+ 51 13
+ 168 5
= 1 7406
= 7406 1
+ 51 17
+ 7409 5
= 7410 1
+ 51 18
= 7412 216
refl 6308
law 7414
subst 7413 8 13 5022 7415
+ 7409 1
+ 51 25
= 7417 7418
spec 6860 5 6861
spec 7419 1 7420
subst 7411 6308 7405 7416 7421
= 7406 13
= 168 1
+ 5 51
spec 4119 51 4120
+ 17 51
= 1 7427
= 7427 1
+ 5 0
s 7430
+ 17 0
s 7432
= 7433 193
add0 5
law 7435
refl 7431
law 7437
subst 7434 7430 5 7436 7438
addS 5 0
law 7440
subst 7429 7431 6 7439 7441
refl 7425
law 7443
subst 7428 7425 6 7442 7444
subst 7424 7425 4973 7426 7445
refl 7
law 7447
subst 7423 6 4973 7446 7448
subst 7408 6858 7405 7422 7449
subst 7407 7 7405 7450 7448
+ 216 5
spec 6860 1 6861
spec 6859 5 7453
= 7403 42
= 6 1
+ 1 51
spec 15 1 809
spec 14 51 7458
= 1 7425
= 7425 1
+ 1 0
s 7462
= 7431 193
add0 1
law 7465
refl 7463
law 7467
subst 7464 7462 1 7466 7468
addS 1 0
law 7470
subst 7461 7463 193 7469 7471
refl 7457
law 7473
subst 7460 7457 193 7472 7474
subst 7456 7457 216 7459 7475
refl 7400
law 7477
subst 7455 193 216 7476 7478
subst 7404 7452 7405 7454 7479
subst 7404 7405 7 7451 7480
subst 7404 7 17 809 7481
mp 7401 7402 7482
intro 7483
mp 423 7399 7484
mp 7395 7485 809
mp 4141 7391 7486
* 2950 5
s 6726
= 7488 7489
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
* 1236 1
* 1235 1235
* 1235 7498
s 7499
= 7497 7500
imp 7501 89
all 7502
= 216 1235
imp 7504 89
all 7505
imp 7506 89
spec 346 380 809
= 216 568
imp 7509 89
all 7510
imp 7511 89
imp 229 7512
imp 4319 7513
spec 236 168 809
spec 7514 364 7515
mp 4315 7516 4350
mp 2843 7517 809
mp 7507 7508 7518
* 563 690
s 7520
* 7521 5
s 6711
= 7522 7523
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
* 561 17
* 561 2949
* 7531 7532
+ 7533 5
* 2950 7534
= 7535 7489
imp 7536 89
all 7537
imp 7538 89
* 283 1235
* 1250 7540
+ 7541 1
spec 7528 7542 809
* 1236 7542
* 1911 7541
s 7545
= 7544 7546
spec 7537 7541 809
= 7535 1
* 1236 7541
+ 7550 7497
* 2950 7533
+ 7552 7488
= 7553 1
+ 7550 7500
* 2949 2949
* 2949 7556
s 7557
+ 7552 7558
= 7559 1
* 513 7541
s 7561
+ 7550 7562
* 1824 7533
s 7564
+ 7552 7565
= 7566 1
+ 1236 513
* 7568 7541
s 7569
+ 2950 1824
* 7571 7533
s 7572
* 1 7533
s 7574
= 7573 7575
= 1 1940
= 1940 1
+ 283 168
* 7579 512
s 7580
+ 561 283
* 7582 519
s 7583
= 7584 1
+ 1235 513
s 7586
= 1 7571
+ 2950 1
+ 2949 1
s 7590
= 7589 7591
spec 11 1235 809
spec 7592 513 7593
refl 7568
law 7595
subst 7588 7568 7587 7594 7596
= 7584 193
* 7582 1
+ 571 288
= 7599 7600
+ 563 5
* 7602 1
+ 3555 59
= 7603 7604
all 7605
spec 80 283 809
spec 7606 168 7607
spec 7601 512 7608
refl 7581
law 7610
subst 7598 7580 7586 7609 7611
subst 7585 7587 7568 7597 7612
* 1 519
s 7614
= 1940 7615
+ 283 17
s 7617
= 1 7582
addS 283 17
law 7620
refl 7579
law 7622
subst 7619 7579 7618 7621 7623
= 563 193
+ 561 112
= 1 7626
refl 7617
law 7628
subst 7627 7617 127 809 7629
refl 561
law 7631
subst 7625 127 7617 7630 7632
subst 4985 7618 7579 7624 7633
refl 1911
law 7635
subst 7616 561 7579 7634 7636
subst 7578 7581 7568 7613 7637
subst 7577 1911 7568 7638 7636
refl 7570
law 7640
subst 7576 7568 1911 7639 7641
+ 7550 7561
s 7643
+ 7552 7564
s 7645
= 7646 193
= 1 7572
* 7571 1
* 2950 1
* 1824 1
+ 7650 7651
= 7649 7652
+ 7521 5
* 7654 1
* 7521 1
+ 7656 59
= 7655 7657
all 7658
spec 80 1236 809
spec 7659 513 7660
spec 7653 7541 7661
refl 7569
law 7663
subst 7648 7569 7643 7662 7664
refl 7644
law 7666
subst 7647 7643 7569 7665 7667
addS 7550 7561
law 7669
subst 7567 7644 7570 7668 7670
subst 7567 7570 7546 7642 7671
+ 7552 193
= 7559 7673
= 1 7564
= 7564 1
* 168 1250
* 512 7540
* 7677 7678
* 519 7532
* 1 7680
= 7681 7557
* 283 7531
= 1 7683
= 7683 1
* 283 775
* 561 948
= 7687 571
refl 7686
law 7689
subst 7688 775 512 809 7690
+ 7185 5447
+ 5471 7692
+ 5 7693
= 1 7687
= 7687 1
+ 5 5471
* 5616 7697
* 4954 5454
= 7699 1
+ 7697 7692
+ 5454 1
+ 17 6877
= 7702 7703
spec 4711 5471 4712
spec 7704 7692 7705
* 51 7697
* 112 7697
+ 7707 7708
* 51 5454
* 127 5454
+ 7710 7711
= 7712 1
+ 7697 7708
+ 5454 7711
= 7715 7702
= 7711 1
+ 5447 7185
+ 1 5472
= 6845 7719
spec 15 5447 809
spec 7720 7185 7721
* 112 5471
+ 148 7723
* 127 5449
+ 146 7725
= 7726 1
+ 5447 7723
+ 5472 7725
= 7729 6845
= 7725 1
* 5 348
* 17 5442
= 7733 70
refl 7732
law 7735
subst 7734 348 5449 5870 7736
* 5447 17
* 5472 1
* 17 5318
= 7739 7740
spec 6913 112 6914
spec 7741 17 7742
* 148 17
* 146 112
= 7745 5965
refl 7744
law 7747
subst 7746 148 5447 6206 7748
= 1 7745
* 146 1
* 127 70
= 7751 7752
spec 6181 5 6182
spec 7753 17 7754
subst 7750 7744 7723 7755 7748
subst 7731 7744 7738 7749 7756
subst 7731 7738 7732 7743 7757
subst 7731 7732 7185 7737 7758
refl 7728
law 7760
subst 7730 7723 7185 7759 7761
+ 1 7725
= 7726 7763
refl 7724
law 7765
subst 7764 148 5447 6206 7766
subst 7727 7728 7718 7762 7767
* 127 25
+ 146 5318
= 7769 7770
* 364 8
+ 5320 4970
= 7772 7773
all 7774
spec 74 112 809
spec 7775 5 7776
spec 7771 5471 7777
subst 7717 7724 7718 7768 7778
subst 7717 7718 7692 7722 7779
refl 7714
law 7781
subst 7716 7708 7692 7780 7782
+ 1 7711
= 7712 7784
= 7710 1
* 51 5471
+ 760 7787
+ 1126 6252
= 7789 1
+ 5 7787
+ 17 6252
= 7792 25
spec 56 5471 809
refl 7791
law 7795
subst 7793 7787 5471 7794 7796
+ 1 6252
= 7789 7798
refl 7788
law 7800
subst 7799 760 5 6266 7801
subst 7790 7791 7697 7797 7802
spec 6273 5471 6279
subst 7786 7788 7697 7803 7804
refl 7709
law 7806
subst 7785 7707 7697 7805 7807
subst 7713 7714 7701 7783 7808
spec 6374 7697 6375
subst 7700 7709 7701 7809 7810
subst 7700 7701 7694 7706 7811
* 5616 775
* 4954 948
= 7814 6372
= 948 1
* 7409 5
* 5616 17
= 7818 1
+ 760 69
+ 1126 348
= 7821 1
+ 5 69
+ 17 348
= 7824 25
refl 7823
law 7826
subst 7825 69 5471 7086 7827
= 7821 7210
refl 7820
law 7830
subst 7829 760 5 6266 7831
subst 7822 7823 7697 7828 7832
= 6353 6356
spec 4977 17 4978
spec 7834 5 7835
subst 7819 7820 7697 7833 7836
= 948 6813
= 283 1
spec 2426 51 2427
= 1 5824
= 5824 1
= 5829 193
add0 17
law 7844
refl 7433
law 7846
subst 7843 7432 17 7845 7847
addS 17 0
law 7849
subst 7842 7433 168 7848 7850
refl 7427
law 7852
subst 7841 7427 168 7851 7853
subst 7839 7427 7409 7840 7854
refl 775
law 7856
subst 7838 168 7409 7855 7857
subst 7816 7817 7697 7837 7858
refl 7813
law 7860
subst 7815 775 7697 7859 7861
* 1 948
= 7687 7863
subst 7864 283 5616 5842 7690
subst 7696 7813 7698 7862 7865
subst 7696 7698 7694 7812 7866
subst 7695 7686 7694 7867 7690
+ 5 5447
* 7409 7869
+ 17 5472
* 5616 7871
= 7872 1
+ 5471 7185
+ 7869 7874
+ 5449 7284
+ 7871 7876
= 7877 1
+ 5447 7874
+ 5 7879
+ 5472 7876
+ 17 7881
= 7882 25
= 7881 1
+ 5471 7718
+ 5472 7284
+ 5449 7886
= 7887 6877
refl 7885
law 7889
subst 7888 7718 7692 7722 7890
+ 5472 6877
+ 5449 6845
= 7892 7893
+ 5587 8
+ 5587 1
+ 5 7896
= 7895 7897
all 7898
spec 34 5447 809
spec 7899 5471 7900
spec 7894 7185 7901
subst 7884 7885 7693 7891 7902
refl 7880
law 7904
subst 7883 7879 7693 7903 7905
+ 7871 1
+ 17 6845
= 7907 7908
spec 4711 5447 4712
spec 7909 7874 7910
subst 7878 7880 7694 7906 7911
* 51 7869
* 17 7869
+ 7913 7914
* 51 7871
* 112 7871
+ 7916 7917
= 7918 1
+ 7869 7914
+ 7871 7917
= 7921 7907
= 7917 1
+ 69 7320
* 112 5472
+ 348 7925
= 7926 1
+ 5471 7320
+ 5449 7925
= 7929 6877
= 7925 1
* 5471 112
spec 6951 112 6952
* 348 127
= 7934 5310
refl 7330
law 7936
subst 7935 69 5471 7086 7937
= 1 7934
spec 7228 112 7229
subst 7939 7330 7320 7940 7937
subst 7931 7330 7932 7938 7941
subst 7931 7932 7185 7933 7942
refl 7928
law 7944
subst 7930 7320 7185 7943 7945
+ 1 7925
= 7926 7947
refl 7924
law 7949
subst 7948 69 5471 7086 7950
subst 7927 7928 7874 7946 7951
* 112 25
+ 348 238
= 7953 7954
spec 5675 5 5676
spec 7955 5447 7956
subst 7923 7924 7874 7952 7957
refl 7920
law 7959
subst 7922 7914 7874 7958 7960
+ 1 7917
= 7918 7962
= 7916 1
+ 760 6988
* 51 5472
+ 1126 7966
= 7967 1
+ 5 6988
+ 17 7966
= 7970 25
spec 56 5447 809
refl 7969
law 7973
subst 7971 6988 5447 7972 7974
+ 1 7966
= 7967 7976
refl 7965
law 7978
subst 7977 760 5 6266 7979
subst 7968 7969 7869 7975 7980
spec 6273 5447 6279
subst 7964 7965 7869 7981 7982
refl 7915
law 7984
subst 7963 7913 7869 7983 7985
subst 7919 7920 7875 7961 7986
spec 7834 7869 7835
subst 7873 7915 7875 7987 7988
subst 7873 7875 7694 7912 7989
* 7409 1250
* 5616 7531
= 7992 6353
= 7531 1
* 5616 5
* 4954 17
= 7996 1
+ 760 148
+ 1126 146
= 7999 1
+ 5 148
+ 17 146
= 8002 25
refl 8001
law 8004
subst 8003 148 5447 6206 8005
+ 1 146
= 7999 8007
refl 7998
law 8009
subst 8008 760 5 6266 8010
subst 8000 8001 7869 8006 8011
spec 6374 5 6375
subst 7997 7998 7869 8012 8013
= 7531 6813
refl 1250
law 8016
subst 8015 283 5616 5842 8017
subst 7994 7995 7869 8014 8018
refl 7991
law 8020
subst 7993 1250 7869 8019 8021
* 1 7531
= 7683 8023
refl 7677
law 8025
subst 8024 168 7409 7855 8026
subst 7685 7991 7870 8022 8027
subst 7685 7870 7694 7990 8028
subst 7685 7694 7686 7868 8029
subst 7685 7686 1235 7691 8030
subst 7684 7677 1235 8031 8026
* 2949 1
= 8033 7557
= 1 7680
= 7680 1
* 512 283
* 8037 1235
* 519 561
* 8039 2949
* 1 2949
= 8040 8041
* 519 1
= 8043 7614
spec 66 512 809
spec 8044 283 8045
refl 8038
law 8047
subst 8042 8037 1235 8046 8048
= 1 8040
* 8039 1
* 519 571
= 8051 8052
* 690 5
* 8054 1
* 690 59
= 8055 8056
all 8057
spec 86 512 809
spec 8058 283 8059
spec 8053 1235 8060
subst 8050 8038 7678 8061 8048
subst 8036 8038 7498 8049 8062
refl 7678
law 8064
subst 8035 7678 7498 8063 8065
refl 7499
law 8067
subst 8034 7498 7678 8066 8068
subst 7682 1235 7677 8032 8069
* 7531 1
* 1824 8071
* 7683 8043
= 8072 8073
* 1870 59
* 690 1
* 568 8076
= 8075 8077
all 8078
* 3551 59
* 2095 70
= 8080 8081
all 8082
all 8083
spec 354 168 809
spec 8084 512 8085
spec 8079 1250 8086
spec 8074 7540 8087
subst 7676 7679 7499 8070 8088
refl 7561
law 8090
subst 7675 7561 7499 8089 8091
refl 7555
law 8093
subst 7674 7499 7561 8092 8094
subst 7560 7563 7546 7672 8095
+ 7552 1
= 7553 8097
refl 7551
law 8099
subst 8098 7497 7500 809 8100
subst 7554 7555 7546 8096 8101
+ 7533 1
* 2950 8103
+ 7552 7650
= 8104 8105
* 7521 8
+ 7522 7656
= 8107 8108
all 8109
spec 74 1236 809
spec 8110 7541 8111
spec 8106 1 8112
subst 7549 7551 7546 8102 8113
mp 7547 7548 8114
intro 8115
mp 7539 7543 8116
intro 8117
mp 7530 809 8118
intro 8119
gen 8120
mp 7503 7519 8121
intro 8122
dne 8123
mp 7496 809 8124
intro 8125
gen 8126
mp 7388 7487 8127
intro 8128
dne 8129
mp 7385 809 8130
intro 8131
gen 8132
mp 378 809 8133
intro 8134
dne 8135
intro 8136
intro 8137
intro 8138
intro 8139
gen 8140
gen 8141
gen 8142
gen 8143
mp 401 7375 8144
intro 8145
* 5442 69
= 8147 1
* 112 83
* 112 69
* 127 8150
= 8151 1
* 112 5777
* 146 148
= 1 8154
spec 7753 70 7754
refl 350
law 8157
subst 8155 350 8153 8156 8158
= 8151 5318
= 8150 1
* 17 148
= 1 8162
= 8162 1
= 8162 70
refl 5777
law 8166
subst 8165 70 6813 6937 8167
subst 8164 7318 7181 7339 8168
subst 8163 5777 7181 8169 8167
* 17 64
= 7723 1
* 1 69
= 7732 59
refl 8173
law 8175
subst 8174 69 5471 7086 8176
* 6813 5
spec 6929 5 6930
* 70 5
= 7744 6813
refl 8180
law 8182
subst 8181 70 6813 6937 8183
= 1 7744
spec 6912 5 6942
subst 8185 8180 8171 8186 8183
subst 8172 8180 8178 8184 8187
subst 8172 8178 8173 8179 8188
subst 8172 8173 7181 8177 8189
= 8150 238
refl 83
law 8192
subst 8191 59 64 6905 8193
subst 8161 8171 7181 8190 8194
subst 8161 7181 5777 8170 8195
refl 8149
law 8197
subst 8160 83 5777 8196 8198
subst 8152 8153 350 8159 8199
spec 6180 59 6183
subst 8148 8149 350 8200 8201
gen 8202
gen 8203
gen 8204
gen 8205
mp 355 8146 8206
intro 8207
spec 337 1 809
mp 229 8209 809
* 168 1
* 17 6810
s 8212
= 8211 8213
imp 8214 89
all 8215
imp 8216 89
s 59
* 6 8218
= 8219 341
spec 8215 8218 809
s 64
* 193 8222
* 1 1
* 1 8224
s 8225
= 8223 8226
subst 1510 5 193 809 1512
* 6 5
s 8229
* 1494 8230
= 8231 1
+ 8224 8225
+ 8224 8233
+ 8224 8234
+ 1 8235
+ 1 8236
+ 1 8237
+ 51 8238
+ 51 8239
* 193 193
* 193 8241
s 8242
* 6 6
* 6 8244
s 8245
= 1 8246
= 8246 1
+ 8239 51
+ 339 340
+ 339 8250
+ 339 8251
+ 5 8252
+ 5 8253
+ 5 8254
+ 51 8255
+ 8256 51
= 8257 1
+ 8238 51
+ 51 8259
+ 8255 51
+ 51 8261
= 8262 216
= 8261 1
+ 51 8237
+ 1 8265
spec 6309 8237 6311
+ 8237 51
+ 1 8268
+ 8254 51
+ 5 8270
= 8271 8
= 8270 1
+ 51 8236
+ 1 8274
spec 6309 8236 6311
+ 8236 51
+ 1 8277
+ 8253 51
+ 5 8279
= 8280 8
= 8279 1
+ 51 8235
+ 1 8283
spec 6309 8235 6311
+ 8235 51
+ 1 8286
+ 8252 51
+ 5 8288
= 8289 8
= 8288 1
+ 51 8234
+ 8224 8292
+ 339 216
+ 339 1
+ 51 8295
= 8294 8296
+ 6810 8
+ 6810 1
+ 5 8299
= 8298 8300
all 8301
spec 34 8224 809
spec 8302 51 8303
spec 8297 8234 8304
+ 8234 51
+ 8224 8306
+ 8251 51
+ 339 8308
= 8309 8295
= 8308 1
+ 51 8233
+ 8224 8312
spec 8297 8233 8304
+ 8233 51
+ 8224 8315
+ 8250 51
+ 339 8317
= 8318 8295
= 8317 1
+ 51 8225
+ 8224 8321
spec 8297 8225 8304
+ 8225 51
+ 8224 8324
+ 340 51
+ 339 8326
= 8327 8295
+ 340 1
+ 1 340
= 8329 8330
spec 15 8225 809
spec 8331 51 8332
refl 8325
law 8334
subst 8328 8324 8321 8333 8335
+ 8250 1
+ 339 8329
= 8337 8338
+ 6810 5
+ 8340 1
= 8341 8298
all 8342
spec 23 8224 809
spec 8343 8225 8344
spec 8339 51 8345
subst 8320 8325 8322 8336 8346
subst 8320 8322 8312 8323 8347
refl 8316
law 8349
subst 8319 8315 8312 8348 8350
+ 8251 1
+ 339 8337
= 8352 8353
spec 8343 8233 8344
spec 8354 51 8355
subst 8311 8316 8313 8351 8356
subst 8311 8313 8292 8314 8357
refl 8307
law 8359
subst 8310 8306 8292 8358 8360
+ 8252 1
+ 339 8352
= 8362 8363
spec 8343 8234 8344
spec 8364 51 8365
subst 8291 8307 8293 8361 8366
subst 8291 8293 8283 8305 8367
refl 8287
law 8369
subst 8290 8286 8283 8368 8370
+ 8253 1
+ 5 8362
= 8372 8373
spec 22 8235 4754
spec 8374 51 8375
subst 8282 8287 8284 8371 8376
subst 8282 8284 8274 8285 8377
refl 8278
law 8379
subst 8281 8277 8274 8378 8380
+ 8254 1
+ 5 8372
= 8382 8383
spec 22 8236 4754
spec 8384 51 8385
subst 8273 8278 8275 8381 8386
subst 8273 8275 8265 8276 8387
refl 8269
law 8389
subst 8272 8268 8265 8388 8390
+ 8255 1
+ 5 8382
= 8392 8393
spec 22 8237 4754
spec 8394 51 8395
subst 8264 8269 8266 8391 8396
subst 8264 8266 8239 8267 8397
refl 8260
law 8399
subst 8263 8259 8239 8398 8400
+ 8256 1
+ 51 8392
= 8402 8403
spec 6860 8238 6861
spec 8404 51 8405
subst 8258 8260 8240 8401 8406
s 8239
= 1 8257
+ 8239 0
s 8410
+ 8256 0
s 8412
= 8413 193
add0 8239
law 8415
refl 8411
law 8417
subst 8414 8410 8239 8416 8418
addS 8239 0
law 8420
subst 8258 8411 8408 8419 8421
refl 8249
law 8423
subst 8409 8249 8408 8422 8424
= 8246 193
= 8245 1
+ 1 8224
+ 1 8428
+ 51 8429
* 216 8430
+ 5 339
+ 5 8432
+ 51 8433
* 4973 8434
= 8435 1
+ 1 8234
+ 8430 8437
+ 5 8251
+ 8434 8439
= 8440 1
+ 8429 8437
+ 51 8442
+ 8433 8439
+ 51 8444
= 8445 216
= 8444 1
+ 8428 8437
+ 1 8448
+ 8432 8439
+ 5 8450
= 8451 8
= 8450 1
+ 8224 8437
+ 1 8454
+ 339 8439
+ 5 8456
= 8457 8
+ 339 8
+ 5 8295
= 8459 8460
spec 8302 1 8303
spec 8461 8234 8462
refl 8455
law 8464
subst 8458 8454 8236 8463 8465
+ 8432 1
= 8467 8460
spec 22 8224 4754
spec 8468 8437 8469
subst 8453 8455 8237 8466 8470
refl 8449
law 8472
subst 8452 8448 8237 8471 8473
+ 8433 1
+ 5 8467
= 8475 8476
spec 22 8428 4754
spec 8477 8437 8478
subst 8447 8449 8238 8474 8479
refl 8443
law 8481
subst 8446 8442 8238 8480 8482
+ 8434 1
+ 51 8475
= 8484 8485
spec 6860 8429 6861
spec 8486 8437 8487
subst 8441 8443 8239 8483 8488
* 51 8430
* 1 8430
+ 8490 8491
* 51 8434
* 5 8434
+ 8493 8494
= 8495 1
+ 8430 8491
+ 8434 8494
= 8498 8484
= 8494 1
* 1 8429
+ 52 8501
* 5 8433
+ 4805 8503
= 8504 1
+ 1 8501
+ 5 8503
= 8507 8
= 8503 1
* 1 8428
+ 8224 8510
* 5 8432
+ 339 8512
= 8513 8295
* 5 8
+ 339 59
= 8515 8516
spec 73 1 4859
spec 8517 8224 8518
refl 8511
law 8520
subst 8514 8510 8233 8519 8521
spec 8517 8428 8518
subst 8509 8511 8234 8522 8523
refl 8506
law 8525
subst 8508 8501 8234 8524 8526
+ 1 8503
= 8504 8528
refl 8502
law 8530
subst 8529 52 1 4867 8531
subst 8505 8506 8437 8527 8532
spec 4874 8429 4875
subst 8500 8502 8437 8533 8534
refl 8497
law 8536
subst 8499 8491 8437 8535 8537
+ 1 8494
= 8495 8539
= 8493 1
* 51 8429
+ 6985 8542
* 51 8433
+ 6985 8544
= 8545 1
+ 51 8542
+ 51 8544
= 8548 216
= 8544 1
* 51 8428
+ 55 8551
* 51 8432
+ 760 8553
= 8554 1
+ 1 8551
+ 5 8553
= 8557 8
= 8553 1
* 51 8224
+ 55 8560
* 51 339
+ 760 8562
= 8563 1
+ 1 8560
+ 5 8562
= 8566 8
spec 56 8224 809
refl 8565
law 8569
subst 8567 8560 8224 8568 8570
+ 1 8562
= 8563 8572
refl 8561
law 8574
subst 8573 55 1 5377 8575
subst 8564 8565 8428 8571 8576
spec 6277 1 6278
spec 6276 8224 8578
subst 8559 8561 8428 8577 8579
refl 8556
law 8581
subst 8558 8551 8428 8580 8582
+ 1 8553
= 8554 8584
refl 8552
law 8586
subst 8585 55 1 5377 8587
subst 8555 8556 8429 8583 8588
spec 6276 8428 8578
subst 8550 8552 8429 8589 8590
refl 8547
law 8592
subst 8549 8542 8429 8591 8593
+ 1 8544
= 8545 8595
refl 8543
law 8597
subst 8596 6985 51 7000 8598
subst 8546 8547 8430 8594 8599
spec 7007 8429 7008
subst 8541 8543 8430 8600 8601
refl 8492
law 8603
subst 8540 8490 8430 8602 8604
subst 8496 8497 8438 8538 8605
spec 4977 1 4978
spec 4976 8430 8607
subst 8436 8492 8438 8606 8608
subst 8436 8438 8239 8489 8609
* 216 8241
* 4973 8244
= 8612 4974
= 8244 1
* 216 216
* 4973 4973
= 8616 1
+ 216 8428
spec 6859 8428 7453
* 1 216
+ 7005 8620
* 51 4973
* 5 4973
+ 8622 8623
= 8624 1
+ 216 8620
+ 4973 8623
= 8627 6858
= 8623 1
+ 52 8224
+ 4805 339
+ 1 339
= 8631 8632
refl 8630
law 8634
subst 8633 52 1 4867 8635
spec 4874 1 4875
subst 8629 8630 8428 8636 8637
refl 8626
law 8639
subst 8628 8620 8428 8638 8640
+ 1 8623
= 8624 8642
= 8622 1
+ 6985 760
= 8645 1
+ 51 55
+ 51 760
= 8648 216
refl 8647
law 8650
subst 8649 55 1 5377 8651
+ 1 760
= 8645 8653
refl 7006
law 8655
subst 8654 6985 51 7000 8656
subst 8646 8647 216 8652 8657
spec 7007 1 7008
subst 8644 7006 216 8658 8659
refl 8621
law 8661
subst 8643 7005 216 8660 8662
subst 8625 8626 8618 8641 8663
spec 4976 216 8607
subst 8617 8621 8618 8664 8665
subst 8617 8618 8430 8619 8666
* 216 193
* 4973 6
= 8669 4974
refl 8668
law 8671
subst 8670 193 216 7476 8672
* 1 6
= 8244 8674
refl 8241
law 8676
subst 8675 193 216 7476 8677
subst 8614 8668 8615 8673 8678
subst 8614 8615 8430 8667 8679
refl 8611
law 8681
subst 8613 8241 8430 8680 8682
* 1 8244
= 8245 8684
refl 8242
law 8686
subst 8685 193 216 7476 8687
subst 8427 8611 8431 8683 8688
subst 8427 8431 8239 8610 8689
refl 8243
law 8691
subst 8426 8242 8239 8690 8692
subst 8248 8408 8249 8425 8693
subst 8248 8249 8240 8407 8694
subst 8247 8243 8240 8695 8692
+ 51 216
+ 51 8428
* 8697 8698
+ 51 4973
+ 51 8432
* 8700 8701
= 8702 1
+ 1 8437
+ 51 8704
+ 8698 8705
+ 5 8439
+ 51 8707
+ 8701 8708
= 8709 1
+ 8428 8705
+ 51 8711
+ 8432 8708
+ 51 8713
= 8714 216
= 8713 1
+ 8224 8705
+ 1 8717
+ 339 8708
+ 5 8719
= 8720 8
= 8719 1
+ 8224 8704
+ 51 8723
+ 339 8707
+ 51 8725
= 8726 216
= 8725 1
spec 8461 8437 8462
subst 8728 8455 8237 8466 8729
refl 8724
law 8731
subst 8727 8723 8237 8730 8732
spec 8297 8704 8304
subst 8722 8724 8265 8733 8734
refl 8718
law 8736
subst 8721 8717 8265 8735 8737
spec 8468 8705 8469
subst 8716 8718 8266 8738 8739
subst 8716 8266 8239 8267 8740
refl 8712
law 8742
subst 8715 8711 8239 8741 8743
+ 8701 1
+ 51 8467
= 8745 8746
spec 6860 8428 6861
spec 8747 8705 8748
subst 8710 8712 8240 8744 8749
* 51 8698
* 216 8698
+ 8751 8752
* 51 8701
* 4973 8701
+ 8754 8755
= 8756 1
+ 8698 8752
+ 8701 8755
= 8759 8745
= 8755 1
+ 1 8233
+ 8698 8762
+ 5 8250
+ 8701 8764
= 8765 1
+ 8428 8762
+ 51 8767
+ 8432 8764
+ 51 8769
= 8770 216
= 8769 1
+ 8224 8762
+ 1 8773
+ 339 8764
+ 5 8775
= 8776 8
spec 8461 8233 8462
refl 8774
law 8779
subst 8777 8773 8437 8778 8780
spec 8468 8762 8469
subst 8772 8774 8704 8781 8782
refl 8768
law 8784
subst 8771 8767 8704 8783 8785
spec 8747 8762 8748
subst 8766 8768 8705 8786 8787
* 1 8698
+ 8751 8789
* 5 8701
+ 8754 8791
= 8792 1
+ 8698 8789
+ 8701 8791
= 8795 8745
= 8791 1
+ 52 8510
+ 4805 8512
= 8799 1
+ 1 8510
+ 5 8512
= 8802 8
refl 8801
law 8804
subst 8803 8510 8233 8519 8805
+ 1 8512
= 8799 8807
refl 8798
law 8809
subst 8808 52 1 4867 8810
subst 8800 8801 8762 8806 8811
spec 4874 8428 4875
subst 8797 8798 8762 8812 8813
refl 8794
law 8815
subst 8796 8789 8762 8814 8816
+ 1 8791
= 8792 8818
= 8754 1
+ 6985 8551
+ 6985 8553
= 8822 1
+ 51 8551
+ 51 8553
= 8825 216
refl 8824
law 8827
subst 8826 8551 8428 8580 8828
= 8822 8584
refl 8821
law 8831
subst 8830 6985 51 7000 8832
subst 8823 8824 8698 8829 8833
spec 7007 8428 7008
subst 8820 8821 8698 8834 8835
refl 8790
law 8837
subst 8819 8751 8698 8836 8838
subst 8793 8794 8763 8817 8839
spec 4976 8698 8607
subst 8761 8790 8763 8840 8841
subst 8761 8763 8705 8788 8842
refl 8758
law 8844
subst 8760 8752 8705 8843 8845
+ 1 8755
= 8756 8847
refl 8753
law 8849
subst 8848 8751 8698 8836 8850
subst 8757 8758 8706 8846 8851
* 8700 1
+ 55 4974
= 8853 8854
spec 4977 216 4978
spec 8855 8698 8856
subst 8703 8753 8706 8852 8857
subst 8703 8706 8240 8750 8858
* 193 1
s 8860
* 8697 8861
* 8700 8230
= 8863 8853
= 8230 1
+ 8428 51
+ 8432 51
= 8867 1
+ 51 8224
+ 1 8869
spec 6309 8224 6311
+ 8224 51
+ 1 8872
+ 339 51
+ 5 8874
= 8875 8
= 8295 8632
spec 15 8224 809
spec 8877 51 8878
refl 8873
law 8880
subst 8876 8872 8869 8879 8881
spec 8468 51 8469
subst 8868 8873 8870 8882 8883
subst 8868 8870 8698 8871 8884
s 8428
= 1 8867
+ 8428 0
s 8888
+ 8432 0
s 8890
= 8891 193
add0 8428
law 8893
refl 8889
law 8895
subst 8892 8888 8428 8894 8896
addS 8428 0
law 8898
subst 8868 8889 8886 8897 8899
refl 8866
law 8901
subst 8887 8866 8886 8900 8902
= 8230 193
= 8229 1
* 216 1
* 4973 5
= 8907 1
+ 55 8224
+ 760 339
= 8910 8632
refl 8909
law 8912
subst 8911 55 1 5377 8913
spec 4976 1 8607
subst 8908 8909 8428 8914 8915
= 8229 64
refl 8860
law 8918
subst 8917 193 216 7476 8919
subst 8905 8906 8428 8916 8920
refl 8861
law 8922
subst 8904 8860 8428 8921 8923
subst 8865 8886 8866 8903 8924
subst 8865 8866 8698 8885 8925
refl 8862
law 8927
subst 8864 8861 8698 8926 8928
* 1 8230
= 8231 8930
s 193
= 1494 1
+ 216 51
+ 4973 51
= 8935 1
+ 51 7457
+ 51 7425
= 8938 216
refl 8937
law 8940
subst 8939 7457 216 7459 8941
spec 6859 51 7453
subst 8936 8937 8697 8942 8943
s 216
= 1 8935
+ 216 0
s 8947
+ 4973 0
s 8949
= 8950 193
add0 216
law 8952
refl 8948
law 8954
subst 8951 8947 216 8953 8955
addS 216 0
law 8957
subst 8936 8948 8945 8956 8958
refl 8934
law 8960
subst 8946 8934 8945 8959 8961
= 1494 193
refl 8932
law 8964
subst 8963 193 216 7476 8965
subst 8933 8945 8934 8962 8966
subst 8933 8934 8697 8944 8967
* 8932 8861
refl 8969
law 8970
subst 8931 8932 8697 8968 8971
subst 8232 8862 8699 8929 8972
subst 8232 8699 8240 8859 8973
subst 8232 8240 8243 8696 8974
subst 8227 193 5 8228 8975
mp 8220 8221 8976
intro 8977
mp 8217 809 8978
intro 8979
gen 8980
mp 196 8210 8981
intro 8982
dne 8983
intro 8984
gen 8985
mp 347 8208 8986
intro 8987
spec 198 1 809
= 0 1
imp 8990 89
imp 229 8991
spec 189 0 809
spec 8992 1 8993
mp 229 8994 809
subst 3559 1 0 809 3682
mp 8990 8995 8996
intro 8997
mp 192 8989 8998
intro 8999
gen 9000
mp 338 8988 9001
intro 9002
imp 316 89
all 9004
= 3344 17
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
imp 616 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
* 193 5
spec 300 9016 809
spec 9015 17 9017
imp 624 89
all 9019
imp 9020 89
spec 9019 1 809
imp 3351 624
* 381 1
+ 9024 5
= 9025 512
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 892 9030
imp 9031 89
imp 9032 901
all 9033
= 309 519
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
imp 307 9039
imp 9040 89
= 519 318
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
imp 307 9046
imp 9047 89
imp 9041 9048
all 9049
all 9050
spec 329 112 809
spec 9051 17 9052
spec 9034 5 9053
spec 9023 1 9054
mp 316 9055 809
mp 325 9022 9056
intro 9057
mp 9021 809 9058
intro 9059
gen 9060
mp 9005 9018 9061
intro 9062
dne 9063
gen 9064
gen 9065
gen 9066
mp 336 9003 9067
intro 9068
mp 315 809 3490
intro 9070
dne 9071
mp 307 809 9072
mp 313 809 809
intro 9074
intro 9075
mp 315 809 9076
intro 9077
dne 9078
spec 464 1 809
= 364 1
= 1 3503
subst 9082 309 127 809 3514
subst 9081 309 318 3515 9083
mp 319 9080 9084
intro 9085
mp 466 809 9086
intro 9087
gen 9088
mp 312 9079 9089
intro 9090
dne 9091
mp 322 9073 9092
intro 9093
intro 9094
gen 9095
gen 9096
gen 9097
gen 9098
mp 330 9069 9099
intro 9100
= 289 168
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
imp 287 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
imp 299 9111
all 9112
= 7 168
imp 9114 89
all 9115
imp 9116 89
+ 8211 5
= 9118 0
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
imp 9117 9123
imp 9124 89
imp 9125 89
all 9126
imp 9127 89
ind 299
+ 58 0
= 9130 0
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
imp 220 9135
imp 9136 89
spec 9126 0 809
mp 220 809 7390
* 193 0
+ 9140 0
= 9141 0
spec 9132 0 809
* 6 0
+ 9144 0
= 9145 1
mul0 193
law 9147
add0 9140
law 9149
subst 9146 9140 0 9148 9150
mp 9142 9143 9151
intro 9152
mp 9134 9139 9153
intro 9154
mp 9137 9138 9155
intro 9156
mp 9128 9129 9157
+ 571 5
= 9159 283
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
imp 6478 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
mp 293 809 809
intro 9170
intro 9171
mp 295 809 9172
intro 9173
dne 9174
+ 3555 5
= 9176 561
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
imp 6569 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
= 6 283
imp 9187 89
= 1170 561
imp 9189 89
all 9190
imp 9191 89
+ 571 168
= 9193 283
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
imp 9192 9198
imp 9199 89
spec 9184 6 809
imp 7424 89
= 1176 5
imp 9203 89
all 9204
imp 9205 89
imp 9202 9206
imp 1221 9207
spec 210 6 809
spec 9208 283 9209
mp 2644 9210 809
mp 9188 9211 809
mp 9192 809 9212
+ 288 6
= 9214 168
spec 9195 1 809
+ 568 168
= 9217 1
s 289
s 3537
= 9220 193
refl 9219
law 9222
subst 9221 289 17 809 9223
addS 288 5
law 9225
subst 9218 9219 168 9224 9226
mp 9215 9216 9227
intro 9228
mp 9197 9213 9229
intro 9230
mp 9200 9201 9231
intro 9232
mp 9186 809 9233
intro 9234
+ 571 0
= 9236 283
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
imp 4319 9241
imp 9242 89
spec 9184 0 809
spec 220 112 809
mp 4319 809 9245
* 283 193
+ 9247 0
= 9248 168
spec 9238 193 809
+ 3987 0
= 9251 1
+ 288 283
= 3828 1
+ 64 1
+ 64 168
= 9255 9256
= 1 561
= 1 168
refl 6
law 9260
subst 9259 6 283 809 9261
refl 283
law 9263
subst 9258 283 6 9262 9264
+ 58 6
refl 9266
law 9267
subst 9257 6 283 9265 9268
subst 9254 9214 168 9227 9269
mulS 283 1
law 9271
add0 9247
law 9273
subst 9252 9247 9253 9272 9274
subst 9252 9253 168 9270 9275
mp 9249 9250 9276
intro 9277
mp 9240 9246 9278
intro 9279
mp 9243 9244 9280
intro 9281
mp 9186 809 9282
intro 9283
mp 9188 9235 9284
intro 9285
dne 9286
mp 9186 809 9287
intro 9288
gen 9289
mp 292 9175 9290
intro 9291
dne 9292
intro 9293
mp 295 809 3717
intro 9295
dne 9296
mp 287 9294 9297
mp 9169 809 9298
intro 9299
gen 9300
mp 298 809 9301
intro 9302
dne 9303
intro 9304
gen 9305
mp 9113 9158 9306
gen 9307
mp 301 9101 9308
intro 9309
= 8 283
imp 9311 89
all 9312
imp 9313 89
imp 9314 268
imp 229 9315
all 9316
imp 9317 272
imp 9318 89
imp 9319 89
imp 229 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 280 9325
all 9326
= 8 0
imp 9328 89
all 9329
imp 9330 89
imp 9331 268
imp 229 9332
all 9333
imp 9334 200
imp 9335 89
imp 9336 89
imp 229 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
ind 280
= 59 168
imp 9344 89
all 9345
imp 9346 89
imp 9331 9347
imp 229 9348
all 9349
imp 102 89
imp 9350 9351
imp 9352 89
imp 9353 89
imp 220 9354
imp 9355 89
spec 9340 193 809
= 216 0
imp 9358 89
all 9359
imp 9360 89
spec 181 0 809
imp 108 229
imp 225 9363
all 9364
spec 125 51 809
spec 9365 1 9366
spec 9364 0 9367
mp 229 9368 809
mp 9331 9369 809
mp 9361 9362 9370
intro 9371
dne 9372
intro 9373
intro 9374
gen 9375
mp 9350 809 9376
mp 102 9377 3326
intro 9378
mp 9353 9139 9379
intro 9380
mp 9356 9357 9381
intro 9382
mp 9342 9343 9383
= 8 561
imp 9385 89
all 9386
imp 9387 89
imp 9388 268
imp 229 9389
all 9390
imp 635 89
imp 9391 9392
imp 9393 89
imp 9394 89
imp 229 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
* 5 168
= 216 9401
imp 9402 89
all 9403
imp 9404 89
* 17 283
= 59 9406
imp 9407 89
all 9408
imp 9409 89
imp 9314 9410
imp 229 9411
all 9412
= 113 9401
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
imp 9413 9418
imp 9419 89
imp 9420 89
imp 9405 9421
imp 9422 89
spec 9398 8674 809
= 216 168
imp 9425 89
all 9426
imp 9427 89
spec 236 1 809
spec 235 6 9429
mp 229 9430 809
spec 220 5 809
mp 9428 9431 9432
mp 9405 809 9433
imp 9259 89
= 70 112
imp 9436 89
all 9437
imp 9438 89
= 70 148
imp 9440 89
all 9441
imp 9442 89
imp 9439 9443
spec 249 1 809
spec 248 5 9445
spec 9444 168 9446
imp 363 416
imp 229 9448
spec 9449 1 809
mp 229 9450 809
spec 251 17 6692
spec 209 168 4093
mp 9314 9453 809
mp 9435 9454 809
mp 287 9452 9455
mp 264 9451 9456
mp 268 9447 9457
mp 9410 809 9458
intro 9459
= 64 9401
spec 9408 5 809
= 6813 9406
subst 3559 1 168 809 3682
* 1 283
= 288 9465
spec 66 168 809
spec 9466 5 9467
subst 9463 168 1 9464 9468
mp 9461 9462 9469
intro 9470
mp 9410 809 9471
intro 9472
mp 9435 9460 9473
intro 9474
dne 9475
intro 9476
intro 9477
gen 9478
mp 9413 809 9479
= 8 9401
imp 9481 89
all 9482
imp 9483 89
spec 2418 1 2419
spec 4260 8674 9485
mp 121 9486 809
spec 259 1 809
spec 258 6 9488
mp 9428 9489 9432
mp 9484 9487 9490
mp 9417 9480 9491
intro 9492
mp 9420 9434 9493
intro 9494
mp 9423 9424 9495
intro 9496
intro 9497
mp 121 809 809
intro 9499
intro 9500
mp 273 809 9501
intro 9502
dne 9503
mp 121 9498 9504
intro 9505
mp 271 809 809
intro 9507
intro 9508
mp 273 809 9509
intro 9510
dne 9511
mp 271 9506 9512
intro 9513
mp 274 809 809
intro 9515
intro 9516
mp 276 809 9517
intro 9518
dne 9519
mp 274 9514 9520
intro 9521
mp 276 809 2601
intro 9523
dne 9524
mp 229 9522 9525
intro 9526
mp 277 9527 809
mp 9400 809 9528
intro 9529
gen 9530
mp 279 809 9531
intro 9532
dne 9533
intro 9534
gen 9535
mp 9327 9384 9536
gen 9537
mp 282 9310 9538
intro 9539
+ 4808 1
= 9541 69
imp 9542 89
all 9543
imp 9544 89
= 25 4808
imp 9546 89
all 9547
imp 9548 89
= 113 5661
imp 9550 89
all 9551
imp 9552 89
+ 5661 1
= 9554 5
imp 9555 89
all 9556
imp 9557 89
imp 9558 121
imp 9553 9559
spec 4261 4805 4262
spec 9560 59 9561
= 5 4805
spec 4100 4805 4101
= 1 4808
refl 4805
law 9566
subst 9565 4805 5 4831 9567
mp 9563 9564 9568
mp 9549 9562 9569
= 9554 148
imp 9571 89
all 9572
imp 9573 89
imp 229 9574
imp 6500 9575
= 147 5672
imp 9577 89
all 9578
imp 9579 89
imp 108 9580
imp 4311 9581
all 9582
= 2133 112
imp 9584 89
all 9585
imp 9586 89
* 364 17
+ 9588 1
= 9589 148
imp 9590 89
all 9591
imp 9592 89
imp 108 9593
imp 9587 9594
all 9595
all 9596
spec 157 5 809
spec 9597 5 9598
spec 9583 51 9599
spec 9576 1 9600
mp 2636 9601 2638
mp 229 9602 809
mp 9545 9570 9603
intro 9604
gen 9605
gen 9606
mp 260 9540 9607
intro 9608
+ 7427 1
= 9610 7425
imp 9611 89
all 9612
imp 9613 89
= 5539 18
imp 9615 89
all 9616
imp 9617 89
imp 9618 4258
all 9619
spec 166 5 809
spec 9620 1 9621
spec 164 51 9622
= 169 7425
imp 9624 89
all 9625
imp 9626 89
= 9610 168
imp 9628 89
all 9629
imp 9630 89
+ 5824 1
= 9632 283
imp 9633 89
all 9634
imp 9635 89
= 9632 5
imp 9637 89
all 9638
imp 9639 89
imp 1221 9640
imp 9636 9641
+ 4986 1
= 9643 17
imp 9644 89
all 9645
imp 9646 89
= 9643 5
imp 9648 89
all 9649
imp 9650 89
imp 108 9651
imp 9647 9652
all 9653
spec 125 7425 809
spec 9654 6 9655
spec 9642 7457 9656
= 7425 6
imp 7429 9640
spec 110 7425 809
spec 9659 6 9660
subst 9259 6 4973 7446 9261
subst 7429 4973 6 9662 7426
mp 9658 9661 9663
mp 9631 9657 9664
= 7 7425
imp 9666 89
all 9667
imp 9668 89
= 665 168
imp 9670 89
all 9671
imp 9672 89
imp 186 1221
imp 9673 9674
spec 2703 193 2704
spec 9675 7457 9676
mp 173 9677 809
= 193 7457
imp 7456 186
spec 110 193 809
spec 9680 7457 9681
subst 7460 7457 216 7459 7474
subst 7456 216 7457 9683 7476
mp 9679 9682 9684
mp 9669 9678 9685
mp 9627 9665 9686
mp 9614 9623 9687
intro 9688
gen 9689
gen 9690
mp 253 9609 9691
intro 9692
= 5318 348
imp 9694 89
all 9695
imp 9696 89
* 112 64
= 9698 69
spec 9695 64 809
* 127 5471
= 9701 1
* 238 5
* 5672 17
= 9704 6813
refl 9703
law 9706
subst 9705 238 17 809 9707
= 1 9704
spec 6181 1 6182
spec 5707 5 9710
subst 9709 9703 9698 9711 9707
subst 9702 9703 69 9708 9712
mp 9699 9700 9713
intro 9714
mp 9697 809 9715
intro 9716
gen 9717
mp 241 809 9718
intro 9719
dne 9720
intro 9721
gen 9722
gen 9723
gen 9724
mp 250 9693 9725
intro 9726
+ 6985 1
= 9728 69
imp 9729 89
all 9730
imp 9731 89
= 216 6985
imp 9733 89
all 9734
imp 9735 89
= 9728 5
imp 9737 89
all 9738
imp 9739 89
imp 9740 229
imp 9736 9741
spec 9365 6985 9366
spec 9742 59 9743
= 51 6985
= 51 1
imp 9746 229
spec 110 51 809
spec 9747 6985 9748
= 1 6985
refl 6985
law 9751
subst 9750 6985 51 7000 9752
mp 9745 9749 9753
mp 9736 9744 9754
= 9728 148
imp 9756 89
all 9757
imp 9758 89
imp 229 9759
imp 493 9760
= 4330 5672
imp 9762 89
all 9763
imp 9764 89
imp 108 9765
imp 359 9766
all 9767
spec 4345 5 4346
spec 9768 51 9769
spec 9761 1 9770
mp 225 9771 809
mp 229 9772 809
mp 9732 9755 9773
intro 9774
intro 9775
gen 9776
gen 9777
mp 237 9727 9778
intro 9779
imp 97 220
spec 175 0 809
spec 9781 1 9782
mp 97 9783 6460
gen 9784
mp 221 9780 9785
intro 9786
spec 2703 1 2704
spec 6454 5 9788
spec 1475 1 1476
mp 108 9790 809
mp 187 9791 809
mp 186 9789 9792
mp 204 9793 809
mp 2685 2686 9794
intro 9795
dne 9796
intro 9797
intro 9798
gen 9799
gen 9800
mp 215 9787 9801
intro 9802
mp 192 8989 809
= 562 112
imp 9805 89
all 9806
imp 9807 89
spec 9806 1 809
+ 561 5
= 9810 1
= 1 133
refl 135
law 9813
subst 9812 135 17 809 9814
subst 4622 17 135 9815 4629
= 9810 128
+ 51 2425
+ 112 193
+ 127 6
= 1 9820
= 9820 1
+ 112 216
+ 127 4973
= 9824 1
+ 51 113
+ 51 2223
= 9827 216
spec 5211 1 5212
refl 9826
law 9830
subst 9828 113 2425 9829 9831
+ 127 216
+ 51 128
= 9833 9834
spec 5223 51 5224
spec 9835 1 9836
subst 9825 9826 9818 9832 9837
= 9820 128
refl 9819
law 9840
subst 9839 193 216 7476 9841
subst 9822 9823 9818 9838 9842
subst 9821 9819 9818 9843 9841
+ 5616 1
+ 4954 5
= 9846 1
+ 4954 1
= 9848 9834
spec 6860 112 6861
spec 9849 1 9850
subst 9847 9826 9818 9832 9851
= 9810 13
refl 665
law 9854
subst 9853 283 5616 5842 9855
subst 9811 9845 9818 9852 9856
subst 9811 9818 9819 9844 9857
subst 9817 193 5 8228 9858
subst 9811 135 17 9816 9859
mp 6449 9809 9860
intro 9861
mp 9808 809 9862
intro 9863
gen 9864
mp 196 9804 9865
intro 9866
dne 9867
mp 6452 809 9868
intro 9869
= 112 1
= 112 113
= 1 5828
refl 7432
law 9874
subst 9873 7432 17 7845 9875
subst 9872 0 1 8996 9876
subst 9871 25 5 809 9877
mp 37 809 9878
intro 9879
dne 9880
mp 6452 809 9881
intro 9882
mp 192 9870 9883
intro 9884
dne 9885
mp 6452 809 9886
intro 9887
gen 9888
mp 107 809 9889
intro 9890
dne 9891
intro 9892
intro 9893
gen 9894
gen 9895
mp 211 9803 9896
intro 9897
imp 186 89
= 8 168
imp 9900 89
all 9901
imp 9902 89
imp 9899 9903
all 9904
imp 206 9905
all 9906
imp 97 89
imp 9908 9331
all 9909
ind 206
mp 97 809 6460
intro 9912
dne 9913
intro 9914
gen 9915
mp 9910 9911 9916
= 25 283
imp 9918 89
all 9919
imp 9920 89
spec 175 1 809
spec 174 17 9922
imp 9392 363
spec 9924 1 809
= 562 6
imp 9926 89
all 9927
imp 9928 89
imp 635 9929
spec 175 17 809
spec 9930 1 9931
mp 121 9932 809
subst 2700 193 5 8228 9933
mp 6452 809 9934
intro 9935
mp 272 9925 9936
mp 264 9923 9937
subst 9388 193 5 8228 9938
mp 9921 809 9939
intro 9940
gen 9941
mp 196 9804 9942
intro 9943
dne 9944
mp 9903 809 9945
intro 9946
spec 97 6 809
subst 9314 0 1 8996 9948
mp 9903 809 9949
intro 9950
mp 192 9947 9951
intro 9952
dne 9953
intro 9954
gen 9955
intro 9956
gen 9957
mp 9907 9917 9958
mp 207 9898 9959
intro 9960
= 193 0
imp 9962 89
= 6 193
imp 9964 89
all 9965
imp 9966 89
imp 9963 9967
imp 198 9968
all 9969
= 0 0
imp 9971 89
= 0 193
imp 9973 89
all 9974
imp 9975 89
imp 9972 9976
ind 198
refl 0
law 9979
mp 9971 809 9980
intro 9981
dne 9982
intro 9983
mp 9977 9978 9984
= 193 193
spec 9965 1 809
refl 193
law 9988
mp 9986 9987 9989
intro 9990
intro 9991
intro 9992
gen 9993
mp 9970 9985 9994
mp 199 9961 9995
intro 9996
mp 186 9789 809
spec 110 1 809
spec 109 5 9999
subst 1510 5 1 809 1512
mp 3559 10000 10001
mp 204 9998 10002
mp 2685 2686 10003
intro 10004
intro 10005
gen 10006
gen 10007
mp 190 9997 10008
intro 10009
nz 1
law 10011
+ 5 193
= 10013 7430
+ 1 6
= 10015 7462
= 6 0
imp 10016 10017
+ 1 168
= 10019 13
= 168 5
imp 10020 10021
all 10022
spec 46 193 809
spec 10023 0 10024
spec 10018 5 10025
+ 17 6
= 10027 1
= 1 7432
refl 7430
law 10030
subst 10029 7430 5 7436 10031
subst 7408 5 7430 10032 809
+ 17 4973
= 10034 1
+ 17 216
= 10036 7418
spec 5064 51 5065
spec 10037 1 10038
subst 10035 6308 7405 7416 10039
= 10027 25
refl 10013
law 10042
subst 10041 193 216 7476 10043
subst 10028 6307 7405 10040 10044
subst 10028 7405 7 7451 10045
subst 10028 7 7430 10033 10046
mp 10014 10026 10047
mp 9962 10012 10048
mp 89 809 10049
intro 10050
gen 10051
mp 179 809 10052
intro 10053
dne 10054
intro 10055
gen 10056
mp 182 10010 10057
intro 10058
spec 9671 1 809
+ 283 5
= 10061 193
= 1 135
refl 25
law 10064
subst 10063 25 5 809 10065
subst 1510 5 25 10066 1512
= 10061 1
+ 51 42
s 25
s 135
= 1 10071
= 10071 1
+ 42 51
+ 5 112
+ 10075 51
= 10076 1
+ 1 7409
spec 6309 17 6311
+ 1 7427
+ 5 5824
= 10081 8
refl 10080
law 10083
subst 10082 7427 7409 7840 10084
+ 10075 1
= 10086 5062
spec 22 17 4754
spec 10087 51 10088
subst 10077 10080 10078 10085 10089
subst 10077 10078 10069 10079 10090
s 42
= 1 10076
+ 42 0
s 10094
+ 10075 0
s 10096
= 10097 193
add0 42
law 10099
refl 10095
law 10101
subst 10098 10094 42 10100 10102
addS 42 0
law 10104
subst 10077 10095 10092 10103 10105
refl 10074
law 10107
subst 10093 10074 10092 10106 10108
= 10071 193
spec 2426 1 2427
refl 10070
law 10112
subst 10110 25 42 10111 10113
subst 10073 10092 10074 10109 10114
subst 10073 10074 10069 10091 10115
subst 10072 10070 10069 10116 10113
+ 5616 5
= 10118 1
+ 51 135
= 10120 216
refl 7418
law 10122
subst 10121 25 42 10111 10123
= 9845 9826
spec 6860 17 6861
spec 10125 1 10126
subst 10119 7418 10069 10124 10127
= 10061 13
refl 169
law 10130
subst 10129 168 7409 7855 10131
subst 10068 7417 10069 10128 10132
subst 10068 10069 10070 10117 10133
subst 10062 25 5 10067 10134
mp 170 10060 10135
intro 10136
mp 9673 809 10137
intro 10138
gen 10139
mp 107 809 10140
intro 10141
dne 10142
intro 10143
gen 10144
gen 10145
mp 176 10059 10146
intro 10147
spec 130 1 809
+ 113 5
= 10150 18
= 5539 113
= 2223 112
imp 10152 10153
= 2065 8
= 2064 5
imp 10155 10156
all 10157
spec 40 113 809
spec 10158 17 10159
spec 10154 5 10160
+ 2223 17
= 10162 1
+ 1 10075
+ 133 5
= 1 10165
= 10165 1
+ 17 127
+ 10168 5
= 10169 1
+ 5 2425
spec 32 112 5080
+ 17 2223
= 10173 25
refl 5062
law 10175
subst 10174 113 2425 9829 10176
+ 10168 1
+ 17 128
= 10178 10179
spec 4711 112 4712
spec 10180 1 10181
subst 10170 5062 10171 10177 10182
subst 10170 10171 10164 10172 10183
= 10165 13
spec 5211 5 5212
refl 159
law 10187
subst 10185 135 10075 10186 10188
subst 10167 10086 10164 10184 10189
subst 10166 159 10164 10190 10188
+ 2425 5
+ 5 127
+ 10193 17
= 10194 1
+ 1 135
+ 5 133
= 10197 8
refl 10196
law 10199
subst 10198 135 10075 10186 10200
+ 10193 1
= 10202 5232
spec 22 112 4754
spec 10203 5 10204
subst 10195 10196 10164 10201 10205
= 10162 42
refl 10150
law 10208
subst 10207 113 2425 9829 10209
subst 10163 10192 10164 10206 10210
subst 10163 10164 159 10191 10211
subst 10163 159 18 809 10212
mp 10151 10161 10213
mp 114 10149 10214
intro 10215
mp 132 809 10216
intro 10217
gen 10218
mp 162 809 10219
intro 10220
dne 10221
intro 10222
gen 10223
gen 10224
gen 10225
mp 167 10148 10226
intro 10227
* 364 112
+ 10229 1
= 10230 146
imp 10231 89
all 10232
imp 10233 89
* 512 127
+ 10235 1
= 10236 10229
imp 10237 89
all 10238
imp 10239 89
+ 5447 5318
+ 10229 10241
= 10242 146
spec 10238 10241 809
+ 5472 64
+ 10235 10245
= 10246 5965
= 1 4591
refl 475
law 10249
subst 10248 475 127 809 10250
subst 3505 127 475 10251 3507
* 4591 5
+ 5472 10253
+ 10235 10254
* 4591 1
= 10255 10256
= 1 2223
refl 113
law 10259
subst 10258 113 17 809 10260
subst 4622 17 113 10261 4629
= 10255 1
+ 5447 5587
+ 4635 10264
+ 64 10265
* 475 113
* 4591 2223
= 1 10268
= 10268 1
+ 5 364
* 10271 2425
+ 17 512
* 10273 10193
= 10274 1
+ 64 5447
+ 4635 5587
+ 10276 10277
+ 5471 5472
* 127 512
+ 4654 10280
+ 10279 10281
= 10282 1
+ 5447 10277
+ 64 10284
+ 5472 10281
+ 5471 10286
= 10287 5490
+ 5472 4681
+ 4654 6845
= 10289 10290
spec 7899 4635 7900
spec 10291 5587 10292
refl 10285
law 10294
subst 10288 10284 10265 10293 10295
+ 10279 1
+ 5471 6845
= 10297 10298
spec 5607 5447 5608
spec 10299 10277 10300
subst 10283 10285 10266 10296 10301
* 5 2425
* 364 2425
+ 10303 10304
* 17 10193
* 512 10193
+ 10306 10307
= 10308 1
+ 10276 10304
+ 10279 10307
= 10311 10297
= 10307 1
+ 4970 10229
+ 5291 10235
= 10315 1
+ 4635 10229
+ 4654 10235
= 10318 4681
spec 5298 112 5299
refl 10317
law 10321
subst 10319 10229 5587 10320 10322
+ 1 10235
= 10315 10324
refl 10314
law 10326
subst 10325 4970 4635 5300 10327
subst 10316 10317 10277 10323 10328
* 512 8
+ 5291 5297
= 10330 10331
* 519 8
* 519 5
+ 10334 8043
= 10333 10335
all 10336
spec 74 364 809
spec 10337 1 10338
spec 10332 112 10339
subst 10313 10314 10277 10329 10340
refl 10310
law 10342
subst 10312 10304 10277 10341 10343
+ 1 10307
= 10308 10345
= 10306 1
+ 59 5447
+ 69 5472
= 10349 7719
refl 10348
law 10351
subst 10350 59 64 6905 10352
spec 4822 1 4823
spec 72 112 10354
subst 10347 10348 10276 10353 10355
refl 10305
law 10357
subst 10346 10303 10276 10356 10358
subst 10309 10310 10278 10344 10359
* 10273 1
+ 70 5297
= 10361 10362
* 135 1
+ 238 59
= 10364 10365
all 10366
spec 80 5 809
spec 10367 364 10368
spec 10363 2425 10369
subst 10275 10305 10278 10360 10370
subst 10275 10278 10266 10302 10371
* 10271 113
* 10273 2223
= 10374 10361
refl 10373
law 10376
subst 10375 113 2425 9829 10377
* 1 2223
= 10268 10379
spec 4916 5 4917
refl 10267
law 10382
subst 10380 475 10271 10381 10383
subst 10270 10373 10272 10378 10384
subst 10270 10272 10266 10372 10385
subst 10269 10267 10266 10386 10383
+ 4635 5447
+ 64 10388
+ 5587 10389
+ 4654 5472
+ 5471 10391
+ 10280 10392
= 10393 1
+ 5587 10388
+ 64 10395
+ 10280 10391
+ 5471 10397
= 10398 5490
= 10397 1
+ 5587 5447
+ 4635 10401
+ 10280 5472
+ 4654 10403
= 10404 4681
+ 10280 1
+ 1 10280
= 10406 10407
spec 15 5587 809
spec 10408 5447 10409
refl 10402
law 10411
subst 10405 10401 10264 10410 10412
+ 10280 4681
+ 4654 10406
= 10414 10415
* 364 519
+ 10417 8
+ 10417 1
+ 5 10419
= 10418 10420
all 10421
spec 34 5587 809
spec 10422 4635 10423
spec 10416 5447 10424
subst 10400 10402 10265 10413 10425
refl 10396
law 10427
subst 10399 10395 10265 10426 10428
+ 10280 5490
+ 5471 10406
= 10430 10431
spec 10422 64 10423
spec 10432 10388 10433
subst 10394 10396 10266 10429 10434
* 475 1
+ 5447 10436
+ 5587 10437
+ 10280 10254
= 10439 10406
= 10254 1
+ 64 4635
+ 5447 10442
+ 5471 4654
+ 5472 10444
= 10445 1
+ 5447 4635
+ 64 10447
+ 5472 4654
+ 5471 10449
= 10450 5490
spec 7720 4635 7721
refl 10448
law 10453
subst 10451 10447 10388 10452 10454
+ 5472 5490
= 10456 10298
spec 7899 64 7900
spec 10457 4635 10458
subst 10446 10448 10389 10455 10459
= 10254 6845
= 10253 1
* 10271 1
* 10273 5
= 10464 1
+ 59 4970
+ 69 5291
= 10467 1
+ 64 4970
+ 5471 5291
= 10470 5490
refl 10469
law 10472
subst 10471 4970 4635 5300 10473
= 10467 5304
refl 10466
law 10476
subst 10475 59 64 6905 10477
subst 10468 10469 10442 10474 10478
spec 10363 1 10369
subst 10465 10466 10442 10479 10480
= 10253 64
refl 10436
law 10483
subst 10482 475 10271 10381 10484
subst 10462 10463 10442 10481 10485
refl 10437
law 10487
subst 10461 10436 10442 10486 10488
subst 10441 10443 10389 10460 10489
refl 10438
law 10491
subst 10440 10437 10389 10490 10492
+ 1 10254
= 10255 10494
+ 10229 10437
refl 10496
law 10497
subst 10495 10229 5587 10320 10498
subst 10263 10438 10390 10493 10499
subst 10263 10390 10266 10435 10500
subst 10263 10266 10267 10387 10501
subst 10257 113 17 10262 10502
subst 10247 475 127 10252 10503
mp 10243 10244 10504
intro 10505
mp 10240 809 10506
intro 10507
gen 10508
mp 116 809 10509
intro 10510
dne 10511
mp 10234 809 10512
intro 10513
gen 10514
mp 131 809 10515
intro 10516
dne 10517
intro 10518
intro 10519
gen 10520
gen 10521
gen 10522
gen 10523
mp 158 10228 10524
intro 10525
+ 364 112
+ 10527 1
= 10528 133
imp 10529 89
all 10530
imp 10531 89
+ 512 127
+ 10533 1
= 10534 10527
imp 10535 89
all 10536
imp 10537 89
+ 10527 8
= 10539 133
spec 10536 8 809
+ 10533 18
= 10542 2425
+ 4591 1
= 10542 10544
= 10542 1
+ 112 364
+ 5 10547
+ 1 10548
+ 475 113
+ 4591 2223
= 1 10551
= 10551 1
+ 10271 2425
+ 10273 10193
= 10555 1
+ 1 10547
+ 5 10557
spec 32 10547 5080
+ 364 2425
+ 5 10560
+ 512 10193
+ 17 10562
= 10563 25
= 10562 1
+ 1 10527
+ 5 10533
= 10567 8
spec 4916 112 4917
refl 10566
law 10570
subst 10568 10527 10547 10569 10571
+ 512 8
+ 5 2145
= 10573 10574
+ 519 8
+ 5 2160
= 10576 10577
all 10578
spec 34 364 809
spec 10579 1 10580
spec 10575 112 10581
subst 10565 10566 10557 10572 10582
refl 10561
law 10584
subst 10564 10560 10557 10583 10585
+ 10273 1
+ 17 2145
= 10587 10588
spec 4711 364 4712
spec 10589 2425 10590
subst 10556 10561 10558 10586 10591
subst 10556 10558 10549 10559 10592
+ 10271 113
+ 10273 2223
= 10595 10587
refl 10594
law 10597
subst 10596 113 2425 9829 10598
+ 1 2223
= 10551 10600
refl 10550
law 10602
subst 10601 475 10271 10381 10603
subst 10553 10594 10554 10599 10604
subst 10553 10554 10549 10593 10605
subst 10552 10550 10549 10606 10603
+ 10547 13
+ 127 512
+ 10609 4763
= 10610 1
+ 1 10271
+ 112 10612
+ 5 10273
+ 127 10614
= 10615 1
+ 112 10271
+ 1 10617
+ 127 10273
+ 5 10619
= 10620 8
+ 127 25
= 10622 10179
spec 5223 5 5224
spec 10623 364 10624
refl 10618
law 10626
subst 10621 10617 10548 10625 10627
spec 5233 10271 5234
subst 10616 10618 10549 10628 10629
+ 364 13
+ 112 10631
+ 512 4763
+ 127 10633
= 10634 128
= 10633 1
+ 1 475
+ 5 4591
= 10638 8
refl 10637
law 10640
subst 10639 475 10271 10381 10641
spec 10575 5 10581
subst 10636 10637 10612 10642 10643
refl 10632
law 10645
subst 10635 10631 10612 10644 10646
+ 10609 1
+ 127 2145
= 10648 10649
+ 475 1
= 10651 5220
all 10652
spec 23 112 809
spec 10653 364 10654
spec 10650 13 10655
subst 10611 10632 10613 10647 10656
subst 10611 10613 10549 10630 10657
+ 10547 8
+ 10609 18
= 10660 10648
refl 10659
law 10662
subst 10661 8 13 5022 10663
+ 1 18
= 10542 10665
refl 10539
law 10667
subst 10666 10527 10547 10569 10668
subst 10546 10659 10608 10664 10669
subst 10546 10608 10549 10658 10670
subst 10546 10549 10550 10607 10671
subst 10545 113 17 10262 10672
subst 10543 475 127 10252 10673
mp 10540 10541 10674
intro 10675
mp 10538 809 10676
intro 10677
gen 10678
mp 116 809 10679
intro 10680
dne 10681
mp 10532 809 10682
intro 10683
gen 10684
mp 131 809 10685
intro 10686
dne 10687
intro 10688
intro 10689
gen 10690
gen 10691
gen 10692
gen 10693
mp 145 10526 10694
intro 10695
= 5231 17
spec 9585 8 809
+ 364 18
= 10699 1
= 10699 13
= 1 2064
subst 10702 2223 112 809 2230
refl 112
law 10704
subst 6647 112 2223 10703 10705
+ 1 10193
+ 2064 5
= 1 10708
= 10708 1
+ 2422 5
= 10711 1
+ 5 3539
spec 32 127 5080
+ 17 475
= 10715 25
spec 4987 1 4988
refl 5232
law 10718
subst 10716 128 3539 10717 10719
+ 2422 1
+ 17 2133
= 10721 10722
spec 4711 127 4712
spec 10723 1 10724
subst 10712 5232 10713 10720 10725
subst 10712 10713 10707 10714 10726
= 10708 13
spec 4987 5 4988
refl 5539
law 10730
subst 10728 2223 10193 10729 10731
subst 10710 10202 10707 10727 10732
subst 10709 5539 10707 10733 10731
+ 127 13
+ 364 4763
= 10736 1
+ 5 2064
= 10738 8
refl 10600
law 10740
subst 10739 2223 10193 10729 10741
all 10575
spec 34 127 809
spec 10743 1 10744
spec 5222 5 10745
subst 10737 10600 10707 10742 10746
= 10699 2133
refl 5231
law 10749
subst 10748 8 13 5022 10750
subst 10700 10735 10707 10747 10751
subst 10700 10707 5539 10734 10752
subst 10701 2223 112 10706 10753
subst 10700 113 17 10262 10754
mp 10697 10698 10755
intro 10756
mp 9587 809 10757
intro 10758
gen 10759
mp 116 809 10760
intro 10761
dne 10762
mp 4258 809 10763
intro 10764
gen 10765
mp 116 809 10766
intro 10767
dne 10768
intro 10769
intro 10770
gen 10771
gen 10772
gen 10773
mp 126 10696 10774
intro 10775
= 7430 1
spec 106 0 809
= 7432 1
subst 10779 5 1 809 7436
mp 10777 10778 10780
intro 10781
intro 10782
gen 10783
gen 10784
mp 111 10776 10785
intro 10786
= 7457 193
spec 100 51 809
= 1 6
subst 10790 193 216 7476 9989
subst 7461 216 193 10791 7459
mp 10788 10789 10792
intro 10793
gen 10794
mp 103 10787 10795
intro 10796
spec 95 1 809
spec 3 1 809
mp 3 10798 10799
intro 10800
gen 10801
mp 98 10797 10802
intro 10803
= 7462 1
spec 90 0 809
mp 10805 10806 7466
intro 10807
gen 10808
mp 93 10804 10809
intro 10810
* 69 193
* 5 193
* 17 10813
= 10812 10814
imp 84 10815
all 10816
* 59 0
* 1 0
* 5 10819
= 10818 10820
ind 84
* 69 0
= 10823 1
* 5 0
* 17 0
= 10826 70
= 1 10825
mul0 1
law 10829
refl 10819
law 10831
subst 10828 10819 0 10830 10832
refl 10825
law 10834
subst 10827 0 10819 10833 10835
= 1 10826
mul0 5
law 10838
subst 10837 10825 0 10839 10835
subst 8990 10825 10820 10836 10840
mul0 59
law 10842
subst 10824 0 10820 10841 10843
mp 10821 10822 10844
* 348 6
= 10846 1
+ 82 69
* 348 5
+ 10849 348
= 10850 1
+ 83 69
+ 8150 348
= 10853 1
+ 59 5
* 17 10855
+ 69 17
* 112 10857
= 10858 238
* 17 6
= 1 10860
mulS 5 1
law 10862
refl 10813
law 10864
subst 10861 10813 10855 10863 10865
refl 10856
law 10867
subst 10859 10855 10813 10866 10868
= 1 10858
+ 69 1
* 112 10871
+ 8150 238
= 10872 10873
spec 5675 59 5676
spec 10874 5 10875
subst 10870 10856 10852 10876 10868
subst 10854 10856 10814 10869 10877
= 10850 7210
refl 10848
law 10880
subst 10879 82 83 809 10881
subst 10851 10852 10814 10878 10882
mulS 69 1
law 10884
subst 10847 10848 10814 10883 10885
intro 10886
gen 10887
mp 10817 10845 10888
gen 10889
gen 10890
mp 87 10811 10891
intro 10892
+ 112 17
* 10894 5
= 10895 1
* 1 18
* 5 10894
= 10898 1
+ 6813 64
+ 5447 5471
= 10901 1
+ 70 64
+ 148 5471
+ 148 1
= 10904 10905
spec 66 1 809
spec 65 5 10907
refl 10903
law 10909
subst 10906 64 59 10908 10910
+ 1 5471
= 10901 10912
spec 65 17 10907
refl 10900
law 10915
subst 10913 6813 70 10914 10916
subst 10902 10903 77 10911 10917
* 5 113
+ 5447 59
= 10919 10920
spec 73 17 4859
spec 10921 5 10922
subst 10899 10900 77 10918 10923
* 10894 1
* 1 10894
= 10925 10926
spec 66 18 809
spec 10927 1 10928
subst 10896 10897 77 10924 10929
gen 10930
gen 10931
gen 10932
mp 81 10893 10933
intro 10934
* 17 10013
* 17 193
+ 69 10937
= 10936 10938
imp 72 10939
all 10940
* 5 7462
+ 59 10825
= 10942 10943
ind 72
* 17 7430
= 10946 1
= 69 1
+ 59 0
+ 69 0
= 10950 10871
refl 10949
law 10952
subst 10951 0 10825 10840 10953
= 1 10950
add0 59
law 10956
subst 10955 10949 59 10957 10953
subst 10948 10949 10943 10954 10958
= 10946 70
refl 10942
law 10961
subst 10960 7462 1 7466 10962
subst 10947 59 10943 10959 10963
mp 10944 10945 10964
* 112 10027
= 10966 1
* 17 9
s 18
* 112 10969
= 10970 1
+ 68 17
* 112 18
+ 10973 112
= 10974 1
+ 71 17
+ 348 148
+ 10977 112
= 10978 1
+ 70 17
+ 69 10980
+ 148 112
+ 348 10982
+ 348 1
= 10983 10984
* 112 6
= 1 10986
mulS 17 1
law 10988
refl 10937
law 10990
subst 10987 10937 10980 10989 10991
refl 10981
law 10993
subst 10985 10980 10937 10992 10994
+ 10977 1
+ 348 10905
= 10996 10997
+ 5442 5
+ 10999 1
+ 5442 8
= 11000 11001
all 11002
spec 23 69 809
spec 11003 70 11004
spec 10998 17 11005
subst 10979 10981 10938 10995 11006
= 10974 2425
refl 10972
law 11009
subst 11008 68 71 809 11010
subst 10975 10976 10938 11007 11011
mulS 17 8
law 11013
subst 10971 10972 10938 11012 11014
= 10966 238
addS 5 1
law 11017
refl 10936
law 11019
subst 11016 10013 9 11018 11020
subst 10967 10968 10938 11015 11021
intro 11022
gen 11023
mp 10941 10965 11024
gen 11025
gen 11026
mp 75 10935 11027
intro 11028
= 10813 9016
imp 65 11030
all 11031
= 10819 48
ind 65
= 10825 1
* 0 5
= 1 11036
spec 49 1 809
refl 48
law 11039
subst 11037 48 0 11038 11040
subst 11035 0 48 11041 10830
mp 11033 11034 11042
= 10860 1
= 10857 1
+ 64 5
= 1 1491
spec 62 1 809
spec 61 5 11048
refl 9016
law 11050
subst 11047 9016 11046 11049 11051
= 10857 42
refl 10855
law 11054
subst 11053 59 64 809 11055
subst 11045 11046 9016 11052 11056
subst 11044 10855 9016 11057 10863
intro 11058
gen 11059
mp 11032 11043 11060
gen 11061
mp 67 11029 11062
intro 11063
* 6 193
+ 10813 193
= 11065 11066
imp 61 11067
all 11068
+ 10819 0
= 9140 11070
ind 61
= 9144 1
+ 10825 0
= 1 11074
add0 10819
law 11076
refl 11070
law 11078
subst 11075 11070 10819 11077 11079
subst 8990 10819 11070 11080 10833
subst 11073 0 11070 11081 9148
mp 11071 11072 11082
* 168 6
= 11084 1
+ 775 168
= 11086 1
+ 60 6
+ 69 5
+ 11089 168
= 11090 1
+ 60 5
s 11092
+ 11089 17
s 11094
= 11095 1
+ 10855 1
s 11097
+ 10857 5
s 11099
= 11100 1
+ 10855 193
+ 10857 6
= 11103 10015
refl 11102
law 11105
subst 11104 10855 10813 10866 11106
= 1 11103
addS 10855 1
law 11109
subst 11108 11102 11098 11110 11106
subst 11101 11102 11066 11107 11111
= 11095 193
+ 11089 1
+ 10871 5
= 11114 11115
+ 445 1
+ 10984 5
= 11117 11118
all 11119
spec 29 59 809
spec 11120 1 11121
spec 11116 5 11122
refl 11093
law 11124
subst 11113 11092 11097 11123 11125
subst 11096 11098 11066 11112 11126
addS 60 5
law 11128
subst 11091 11093 11066 11127 11129
= 11086 10019
subst 11131 58 60 809 9268
subst 11087 11088 11066 11130 11132
mulS 6 1
law 11134
subst 11085 9266 11066 11133 11135
intro 11136
gen 11137
mp 11069 11083 11138
gen 11139
mp 63 11064 11140
intro 11141
* 51 193
= 11143 193
imp 56 11144
all 11145
* 51 0
= 11147 0
ind 56
mul0 51
law 11150
mp 11148 11149 11151
* 51 6
= 11153 1
+ 55 51
+ 760 51
= 11156 1
+ 55 0
s 11158
+ 760 0
s 11160
= 11161 1
s 55
= 761 193
refl 11163
law 11165
subst 11164 55 1 809 11166
= 11161 193
add0 55
law 11169
refl 11159
law 11171
subst 11168 11158 55 11170 11172
subst 11162 11163 193 11167 11173
addS 55 0
law 11175
subst 11157 11159 193 11174 11176
mulS 51 1
law 11178
subst 11154 11155 193 11177 11179
intro 11180
gen 11181
mp 11146 11152 11182
mp 57 11142 11183
intro 11184
= 4805 1
+ 10819 1
+ 10825 5
= 11188 1
= 11188 13
refl 11187
law 11191
subst 11190 10819 0 10830 11192
subst 11189 2 1 10799 11193
mulS 1 0
law 11195
subst 11186 11187 1 11194 11196
gen 11197
mp 54 11185 11198
intro 11199
* 0 193
= 11201 0
imp 49 11202
all 11203
* 0 0
= 11205 0
ind 49
mul0 0
law 11208
mp 11206 11207 11209
* 0 6
= 11211 1
+ 48 0
+ 11036 0
= 11214 1
add0 48
law 11216
subst 11215 48 0 809 11217
mulS 0 1
law 11219
subst 11212 11213 0 11218 11220
intro 11221
gen 11222
mp 11204 11210 11223
mp 50 11200 11224
intro 11225
= 113 25
imp 11227 3536
= 128 8
= 127 5
imp 11229 11230
all 11231
spec 40 17 809
spec 11232 5 11233
spec 11228 1 11234
= 135 1
= 10075 1
spec 14 5 7458
subst 11237 13 8 11238 809
subst 11236 42 8 11239 10111
mp 36 11235 11240
intro 11241
gen 11242
gen 11243
gen 11244
mp 47 11226 11245
intro 11246
+ 17 193
= 11248 10013
imp 11249 37
imp 38 11250
all 11251
= 7430 7462
imp 11253 104
ind 38
subst 10779 7462 1 7466 809
subst 1472 7430 1 11256 10032
intro 11257
mp 11254 11255 11258
= 10070 9
inj 25 8
law 11261
+ 112 6
= 11263 1
subst 11264 10013 9 11018 809
= 1 11263
addS 17 1
law 11267
refl 11248
law 11269
subst 11266 11248 10070 11268 11270
subst 10073 11248 9 11265 11271
mp 11260 11262 11272
mp 36 809 11273
intro 11274
intro 11275
gen 11276
mp 11252 11259 11277
gen 11278
gen 11279
mp 41 11247 11280
intro 11281
+ 112 18
= 11283 1
+ 10894 5
= 11285 1
+ 4763 1
+ 17 112
+ 11288 1
= 11289 5517
spec 4711 17 4712
spec 11290 1 11291
= 11285 13
spec 2426 5 2427
refl 19
law 11295
subst 11293 18 4763 11294 11296
subst 11286 11287 31 11292 11297
= 1 11285
+ 10894 1
= 11300 5516
spec 5541 5 5542
spec 11301 1 11302
subst 11299 19 20 11303 11296
subst 11284 19 31 11298 11304
gen 11305
gen 11306
gen 11307
mp 35 11282 11308
intro 11309
+ 17 13
+ 135 17
= 1 11312
spec 5541 1 5542
spec 4710 5 11314
refl 26
law 11316
subst 11313 26 11311 11315 11317
= 11283 113
refl 20
law 11320
subst 11319 8 13 5022 11321
subst 11284 11311 26 11318 11322
subst 11286 20 26 11323 11303
gen 11324
gen 11325
gen 11326
mp 30 11310 11327
intro 11328
+ 18 193
+ 17 10013
= 11330 11331
imp 21 11332
all 11333
+ 8 0
+ 5 7462
= 11335 11336
ind 21
+ 18 0
= 11339 1
= 18 25
= 1 7430
refl 7462
law 11343
subst 11342 7462 1 7466 11344
refl 8
law 11346
subst 11341 1 7462 11345 11347
add0 8
law 11349
subst 11340 8 11336 11348 11350
mp 11337 11338 11351
+ 10894 6
= 11353 1
s 19
s 11285
= 11356 1
s 20
s 11283
= 11359 1
+ 17 9
+ 112 10969
= 11362 113
= 1 10027
subst 11364 10013 9 11018 10043
refl 11361
law 11366
subst 11363 9 10013 11365 11367
= 1 11362
addS 17 8
law 11370
subst 11369 11361 11358 11371 11367
subst 11360 11361 11331 11368 11372
= 11356 193
refl 11355
law 11375
subst 11374 19 20 809 11376
subst 11357 11358 11331 11373 11377
addS 18 1
law 11379
subst 11354 11355 11331 11378 11380
intro 11381
gen 11382
mp 11334 11352 11383
gen 11384
gen 11385
mp 24 11329 11386
intro 11387
= 10013 7400
imp 14 11389
all 11390
= 7462 2
ind 14
+ 0 5
= 1 11394
refl 2
law 11396
subst 11395 2 1 10799 11397
subst 10777 1 2 11398 7466
mp 11392 11393 11399
= 10969 1
s 13
= 1 7403
spec 11 1 809
spec 10 5 11404
subst 11403 7400 11402 11405 7478
= 10969 193
refl 9
law 11408
subst 11407 8 13 809 11409
subst 11401 11402 7400 11406 11410
subst 10028 9 7400 11411 11018
intro 11412
gen 11413
mp 11391 11400 11414
gen 11415
mp 16 11388 11416
intro 11417
+ 6 193
s 10013
= 11419 11420
imp 10 11421
all 11422
+ 193 0
= 11424 7463
ind 10
+ 6 0
= 11427 1
subst 9964 1 7462 11345 9989
add0 193
law 11430
subst 11428 193 7463 11429 11431
mp 11425 11426 11432
+ 168 6
= 11434 1
s 7
s 7406
= 11437 1
s 9
s 10969
= 11440 193
refl 11439
law 11442
subst 11441 9 10013 11365 11443
= 11437 193
refl 11436
law 11446
subst 11445 7 9 809 11447
subst 11438 11439 11420 11444 11448
addS 6 1
law 11450
subst 11435 11436 11420 11449 11451
intro 11452
gen 11453
mp 11423 11433 11454
gen 11455
mp 12 11418 11456
intro 11457
+ 0 193
= 11459 193
imp 3 11460
all 11461
+ 0 0
= 11463 0
ind 3
add0 0
law 11466
mp 11464 11465 11467
+ 0 6
= 11469 1
s 2
s 11394
= 11472 193
refl 11471
law 11474
subst 11473 2 1 809 11475
addS 0 1
law 11477
subst 11470 11471 193 11476 11478
intro 11479
gen 11480
mp 11462 11468 11481
mp 4 11458 11482"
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
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ n0)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ ((Nat.succ n0) * n1)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + ((Nat.succ n0) * n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ n0))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ ((Nat.succ n0) * n1)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + ((Nat.succ n0) * n1)))))))))))) :=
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
