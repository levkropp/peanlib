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
s 39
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
+ 82 39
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
s 32
+ 103 3
= 104 77
imp 105 9
all 106
imp 107 9
+ 82 32
= 13 109
imp 110 9
all 111
imp 112 9
imp 113 9
imp 108 114
imp 115 9
imp 116 9
imp 71 117
imp 118 9
imp 119 9
imp 22 120
imp 121 9
imp 122 9
all 123
imp 124 9
imp 125 9
all 126
imp 127 9
= 5 3
imp 128 129
imp 102 130
all 131
all 132
all 133"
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
* 159 5
s 350
+ 351 1
s 159
* 353 112
s 354
= 352 355
imp 356 89
all 357
imp 358 89
* 1 355
+ 360 350
= 127 361
imp 362 89
all 363
imp 364 89
imp 365 89
imp 359 366
imp 367 89
imp 280 368
imp 349 369
all 370
all 371
+ 234 1
= 373 332
imp 374 89
all 375
imp 376 89
+ 337 112
= 17 378
imp 379 89
all 380
imp 381 89
imp 382 89
imp 377 383
imp 384 89
imp 385 89
imp 372 386
imp 387 89
imp 388 89
imp 345 389
imp 390 89
imp 391 89
all 392
imp 393 89
imp 394 89
all 395
imp 396 89
= 1 51
imp 397 398
all 399
+ 51 1
= 401 6
imp 402 89
all 403
imp 404 89
all 405
= 252 17
imp 407 89
all 408
imp 409 89
imp 410 89
imp 251 411
imp 412 89
imp 413 89
all 414
imp 415 89
all 416
all 417
imp 289 280
all 419
all 420
all 421
all 422
imp 280 89
all 424
imp 425 89
all 426
all 427
all 428
v n6
s 430
= 160 431
imp 432 89
all 433
imp 434 89
imp 435 369
all 436
all 437
s 211
* 439 5
s 440
= 373 441
imp 442 89
all 443
imp 444 89
* 1 441
+ 446 112
= 17 447
imp 448 89
all 449
imp 450 89
imp 451 89
imp 445 452
imp 453 89
imp 454 89
imp 438 455
imp 456 89
imp 457 89
imp 345 458
imp 459 89
imp 460 89
all 461
imp 462 89
imp 463 89
all 464
imp 465 89
v n7
= 160 467
imp 468 89
all 469
imp 470 89
imp 471 369
all 472
all 473
* 214 5
s 475
= 373 476
imp 477 89
all 478
imp 479 89
* 1 476
+ 481 112
= 17 482
imp 483 89
all 484
imp 485 89
imp 486 89
imp 480 487
imp 488 89
imp 489 89
imp 474 490
imp 491 89
imp 492 89
imp 345 493
imp 494 89
imp 495 89
all 496
imp 497 89
imp 498 89
all 499
imp 500 89
* 159 1
= 5 502
imp 503 89
imp 501 504
imp 505 89
imp 506 89
all 507
imp 508 89
imp 466 509
all 510
all 511
= 212 476
imp 513 89
all 514
imp 515 89
+ 481 127
= 17 517
imp 518 89
all 519
imp 520 89
imp 521 89
imp 516 522
imp 523 89
imp 524 89
imp 474 525
imp 526 89
imp 527 89
imp 345 528
imp 529 89
imp 530 89
all 531
imp 532 89
imp 533 89
all 534
imp 535 89
imp 501 104
imp 536 537
all 538
all 539
s 467
= 160 541
imp 542 89
all 543
imp 544 89
imp 545 369
all 546
all 547
s 214
* 549 5
s 550
= 212 551
imp 552 89
all 553
imp 554 89
* 1 551
+ 556 127
= 17 557
imp 558 89
all 559
imp 560 89
imp 561 89
imp 555 562
imp 563 89
imp 564 89
imp 548 565
imp 566 89
imp 567 89
imp 345 568
imp 569 89
imp 570 89
all 571
imp 572 89
imp 573 89
all 574
imp 575 89
= 373 551
imp 577 89
all 578
imp 579 89
+ 556 112
= 17 581
imp 582 89
all 583
imp 584 89
imp 585 89
imp 580 586
imp 587 89
imp 588 89
imp 548 589
imp 590 89
imp 591 89
imp 345 592
imp 593 89
imp 594 89
all 595
imp 596 89
imp 597 89
all 598
imp 599 89
imp 600 104
imp 576 601
all 602
all 603
imp 540 604
all 605
= 212 332
imp 607 89
all 608
imp 609 89
+ 337 127
= 17 611
imp 612 89
all 613
imp 614 89
imp 615 89
imp 610 616
imp 617 89
imp 618 89
imp 372 619
imp 620 89
imp 621 89
imp 345 622
imp 623 89
imp 624 89
all 625
imp 626 89
imp 627 89
all 628
imp 629 89
imp 397 104
imp 630 631
all 632
all 633
ind 540
= 17 1
= 1 5
hyp
spec 399 1 638
mp 397 639 638
refl 1
law 641
subst 637 1 51 640 642
spec 399 5 638
mp 630 644 638
subst 636 51 1 643 645
intro 646
intro 647
gen 648
gen 649
mp 634 635 650
v n8
= 160 652
imp 653 89
all 654
imp 655 89
imp 656 369
all 657
all 658
* 431 5
s 660
= 373 661
imp 662 89
all 663
imp 664 89
* 1 661
+ 666 112
= 17 667
imp 668 89
all 669
imp 670 89
imp 671 89
imp 665 672
imp 673 89
imp 674 89
imp 659 675
imp 676 89
imp 677 89
imp 345 678
imp 679 89
imp 680 89
all 681
imp 682 89
imp 683 89
all 684
imp 685 89
= 17 239
imp 687 89
imp 686 688
imp 689 89
imp 690 89
all 691
s 652
= 160 693
imp 694 89
all 695
imp 696 89
imp 697 369
all 698
all 699
s 431
* 701 5
s 702
= 373 703
imp 704 89
all 705
imp 706 89
* 1 703
+ 708 112
= 17 709
imp 710 89
all 711
imp 712 89
imp 713 89
imp 707 714
imp 715 89
imp 716 89
imp 700 717
imp 718 89
imp 719 89
imp 345 720
imp 721 89
imp 722 89
all 723
imp 724 89
imp 725 89
all 726
imp 727 89
v n9
= 160 729
imp 730 89
all 731
imp 732 89
imp 733 369
all 734
all 735
* 541 5
s 737
= 373 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
imp 751 89
imp 736 752
imp 753 89
imp 754 89
imp 345 755
imp 756 89
imp 757 89
all 758
imp 759 89
imp 760 89
all 761
imp 762 89
= 5 222
imp 764 89
imp 763 765
imp 766 89
imp 767 89
all 768
imp 769 89
imp 728 770
spec 511 17 638
spec 771 5 772
mp 576 773 638
= 17 222
imp 775 89
imp 763 776
imp 777 89
imp 778 89
all 779
= 212 703
imp 781 89
all 782
imp 783 89
+ 708 127
= 17 785
imp 786 89
all 787
imp 788 89
imp 789 89
imp 784 790
imp 791 89
imp 792 89
imp 700 793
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
s 729
= 160 805
imp 806 89
all 807
imp 808 89
imp 809 369
all 810
all 811
s 541
* 813 5
s 814
= 373 815
imp 816 89
all 817
imp 818 89
* 1 815
+ 820 112
= 17 821
imp 822 89
all 823
imp 824 89
imp 825 89
imp 819 826
imp 827 89
imp 828 89
imp 812 829
imp 830 89
imp 831 89
imp 345 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 837 89
all 838
imp 839 89
v n10
= 160 841
imp 842 89
all 843
imp 844 89
imp 845 369
all 846
all 847
* 693 5
s 849
= 373 850
imp 851 89
all 852
imp 853 89
* 1 850
+ 855 112
= 17 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 854 861
imp 862 89
imp 863 89
imp 848 864
imp 865 89
imp 866 89
imp 345 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
* 214 1
= 5 876
imp 877 89
imp 875 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 840 883
spec 511 112 638
spec 884 5 885
mp 804 886 638
= 112 17
= 127 1
* 214 17
= 890 1
= 1 112
mp 775 638 638
intro 893
intro 894
mp 777 638 895
intro 896
dne 897
refl 17
law 899
subst 892 17 222 898 900
= 890 876
= 212 738
imp 903 89
all 904
imp 905 89
+ 743 127
= 17 907
imp 908 89
all 909
imp 910 89
imp 911 89
imp 906 912
imp 913 89
imp 914 89
imp 736 915
imp 916 89
imp 917 89
imp 345 918
imp 919 89
imp 920 89
all 921
imp 922 89
imp 923 89
all 924
imp 925 89
+ 214 1
= 927 850
imp 928 89
all 929
imp 930 89
+ 855 213
= 17 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 931 937
imp 938 89
imp 939 89
imp 848 940
imp 941 89
imp 942 89
imp 345 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
imp 875 636
imp 951 952
v n11
= 160 954
imp 955 89
all 956
imp 957 89
imp 958 369
all 959
all 960
* 805 5
s 962
= 212 963
imp 964 89
all 965
imp 966 89
* 1 963
+ 968 127
= 17 969
imp 970 89
all 971
imp 972 89
imp 973 89
imp 967 974
imp 975 89
imp 976 89
imp 961 977
imp 978 89
imp 979 89
imp 345 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
= 373 963
imp 989 89
all 990
imp 991 89
+ 968 112
= 17 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 992 998
imp 999 89
imp 1000 89
imp 961 1001
imp 1002 89
imp 1003 89
imp 345 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 104
imp 988 1013
all 1014
spec 1015 5 638
spec 953 1 1016
= 112 219
imp 1018 89
imp 926 1019
mp 926 638 638
intro 1021
intro 1022
mp 1020 638 1023
intro 1024
dne 1025
mp 926 1017 1026
mp 763 638 638
intro 1028
intro 1029
mp 777 638 1030
intro 1031
dne 1032
mp 763 1027 1033
refl 219
law 1035
subst 902 5 1 1034 1036
subst 891 222 17 901 1037
mp 1018 638 638
intro 1039
intro 1040
mp 1020 638 1041
intro 1042
dne 1043
subst 889 219 17 1038 1044
mp 888 638 1045
intro 1046
gen 1047
mp 780 887 1048
intro 1049
dne 1050
mp 37 638 1051
intro 1052
gen 1053
mp 692 774 1054
intro 1055
dne 1056
intro 1057
intro 1058
gen 1059
gen 1060
intro 1061
gen 1062
mp 606 651 1063
intro 1064
imp 692 89
= 112 222
imp 1067 89
imp 763 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
s 890
= 7 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 5
= 112 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
imp 1087 89
all 1088
= 213 273
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 271 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
all 1099
spec 428 5 638
spec 1100 1 1101
spec 426 112 1102
= 127 876
imp 1104 89
imp 875 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
spec 1108 1 638
= 127 338
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 336 1116
imp 1117 89
= 430 273
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 271 1123
imp 1124 89
= 430 361
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 359 1130
imp 1131 89
imp 1125 1132
imp 656 1133
all 1134
all 1135
= 160 661
imp 1137 89
all 1138
imp 1139 89
+ 666 17
= 127 1141
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
imp 1140 1146
imp 1147 89
imp 1148 89
imp 1136 1149
imp 1150 89
imp 1151 89
imp 1118 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
spec 761 17 638
* 51 17
s 1159
= 330 1160
imp 1161 89
all 1162
imp 1163 89
* 1 1160
+ 1165 51
= 112 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1164 1171
imp 1172 89
* 159 127
s 1174
= 7 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 5
= 213 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
* 353 127
s 1189
= 352 1190
imp 1191 89
all 1192
imp 1193 89
* 1 1190
+ 1195 350
= 213 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1194 1201
imp 1202 89
imp 1188 1203
imp 471 1204
all 1205
all 1206
imp 1207 1088
imp 1208 89
imp 1209 89
imp 1173 1210
imp 1211 89
spec 1155 5 638
mp 1173 638 638
= 373 693
imp 1215 89
all 1216
imp 1217 89
* 234 213
s 1219
= 7 1220
imp 1221 89
all 1222
imp 1223 89
* 1 1220
+ 1225 5
= 430 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1224 1231
imp 1232 89
* 234 5
s 1234
+ 1235 1
s 234
* 1237 213
s 1238
= 1236 1239
imp 1240 89
all 1241
imp 1242 89
* 1 1239
+ 1244 1234
= 430 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 1243 1250
imp 1251 89
imp 1233 1252
imp 1218 1253
* 159 430
s 1255
= 7 1256
imp 1257 89
all 1258
imp 1259 89
* 1 1256
+ 1261 5
= 467 1262
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
imp 1260 1267
imp 1268 89
* 353 430
s 1270
= 352 1271
imp 1272 89
all 1273
imp 1274 89
* 1 1271
+ 1276 350
= 467 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
imp 1275 1282
imp 1283 89
imp 1269 1284
imp 809 1285
all 1286
spec 1287 5 638
spec 1254 1 1288
+ 467 1
= 1290 541
imp 1291 89
all 1292
imp 1293 89
= 373 652
imp 1295 89
all 1296
imp 1297 89
+ 652 1
= 1299 5
imp 1300 89
all 1301
imp 1302 89
= 373 5
imp 1304 89
all 1305
imp 1306 89
imp 1303 1307
imp 1298 1308
= 212 17
imp 1310 89
all 1311
imp 1312 89
= 212 5
imp 1314 89
all 1315
imp 1316 89
imp 108 1317
imp 1313 1318
all 1319
spec 125 6 638
spec 1320 430 1321
spec 1309 431 1322
mp 471 1323 638
spec 102 430 638
mp 1294 1324 1325
mp 545 1289 1326
mp 1188 1327 638
intro 1328
intro 1329
gen 1330
gen 1331
mp 1207 638 1332
mp 1087 1333 638
intro 1334
mp 1209 1214 1335
intro 1336
mp 1212 1213 1337
intro 1338
mp 1157 1158 1339
intro 1340
mp 763 638 1341
+ 476 1
* 549 17
s 1344
= 1343 1345
imp 1346 89
all 1347
imp 1348 89
* 1 1345
+ 1350 475
= 112 1351
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
imp 1349 1356
imp 1357 89
= 212 1345
imp 1359 89
all 1360
imp 1361 89
+ 1350 127
= 112 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1362 1368
imp 1369 89
* 701 112
s 1371
= 927 1372
imp 1373 89
all 1374
imp 1375 89
* 1 1372
+ 1377 213
= 127 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
imp 1376 1383
imp 1384 89
= 7 1372
imp 1386 89
all 1387
imp 1388 89
+ 1377 5
= 127 1390
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 1389 1395
imp 1396 89
imp 1397 889
imp 1385 1398
* 813 127
s 1400
= 160 1401
imp 1402 89
all 1403
imp 1404 89
* 1 1401
+ 1406 17
= 213 1407
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1405 1412
imp 1413 89
= 7 1401
imp 1415 89
all 1416
imp 1417 89
+ 1406 5
= 213 1419
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 1418 1424
imp 1425 89
imp 1426 104
imp 1414 1427
all 1428
= 160 1220
imp 1430 89
all 1431
imp 1432 89
+ 1225 17
= 430 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1433 1439
imp 1440 89
imp 1233 104
imp 1441 1442
all 1443
all 1444
= 467 302
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 300 1450
imp 1451 89
= 467 314
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 313 1457
imp 1458 89
imp 1459 104
imp 1452 1460
all 1461
all 1462
all 1463
spec 327 17 638
spec 1464 5 1465
spec 1445 211 1466
spec 1429 112 1467
spec 1399 222 1468
mp 1370 1469 638
= 927 214
imp 1471 89
all 1472
imp 1473 89
+ 431 1
= 1475 431
imp 1476 89
all 1477
imp 1478 89
* 431 112
s 1480
= 7 1481
imp 1482 89
all 1483
imp 1484 89
* 1 1481
+ 1486 5
= 127 1487
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
imp 1485 1492
imp 1493 89
+ 661 1
= 1495 1372
imp 1496 89
all 1497
imp 1498 89
+ 1377 660
= 127 1500
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1499 1505
imp 1506 89
imp 1494 1507
imp 1479 1508
imp 545 1204
all 1510
spec 1511 127 638
spec 1509 1 1512
spec 92 211 638
mp 1474 1513 1514
mp 1087 1515 638
mp 1358 1470 1516
mp 1067 1342 1517
intro 1518
mp 1070 1111 1519
intro 1520
mp 1110 638 1521
intro 1522
gen 1523
mp 1089 1103 1524
intro 1525
dne 1526
intro 1527
mp 454 638 638
intro 1529
intro 1530
mp 456 638 1531
intro 1532
dne 1533
mp 454 1528 1534
intro 1535
mp 438 638 638
intro 1537
intro 1538
mp 456 638 1539
intro 1540
dne 1541
mp 438 1536 1542
intro 1543
mp 457 638 638
intro 1545
intro 1546
mp 459 638 1547
intro 1548
dne 1549
mp 457 1544 1550
intro 1551
mp 345 638 638
intro 1553
intro 1554
mp 459 638 1555
intro 1556
dne 1557
mp 345 1552 1558
intro 1559
mp 460 1560 638
mp 1073 638 1561
intro 1562
gen 1563
mp 462 638 1564
intro 1565
dne 1566
mp 1066 638 1567
intro 1568
gen 1569
mp 465 638 1570
intro 1571
dne 1572
intro 1573
gen 1574
gen 1575
mp 512 1065 1576
intro 1577
imp 289 89
all 1579
* 296 1
+ 1581 5
= 1582 17
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 313 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
* 176 5
spec 417 1593 638
spec 1592 17 1594
imp 321 89
all 1596
imp 1597 89
spec 1596 1 638
= 1582 213
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 313 1604
imp 1605 89
imp 1606 321
* 159 213
s 1608
= 7 1609
imp 1610 89
all 1611
imp 1612 89
* 1609 1
+ 1614 5
= 1615 430
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1613 1620
imp 1621 89
* 1 1609
+ 1623 5
= 430 1624
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
imp 1613 1629
imp 1630 89
imp 1622 1631
all 1632
= 282 467
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 271 1638
imp 1639 89
= 467 273
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 271 1645
imp 1646 89
imp 1640 1647
all 1648
all 1649
spec 422 112 638
spec 1650 17 1651
spec 1633 5 1652
spec 1607 1 1653
mp 289 1654 638
mp 280 1599 1655
intro 1656
mp 1598 638 1657
intro 1658
gen 1659
mp 1580 1595 1660
intro 1661
dne 1662
gen 1663
gen 1664
gen 1665
mp 429 1578 1666
intro 1667
mp 271 638 638
intro 1669
intro 1670
mp 288 638 1671
intro 1672
dne 1673
mp 271 638 1674
mp 286 638 638
intro 1676
intro 1677
mp 288 638 1678
intro 1679
dne 1680
spec 304 1 638
= 213 1
* 296 5
+ 1684 17
= 1685 42
= 1581 301
spec 66 267 638
spec 1687 1 1688
refl 282
law 1690
subst 1686 281 272 1689 1691
= 1 1685
subst 1693 282 127 638 1691
subst 1683 282 273 1692 1694
mp 274 1682 1695
intro 1696
mp 306 638 1697
intro 1698
gen 1699
mp 285 1681 1700
intro 1701
dne 1702
mp 277 1675 1703
intro 1704
intro 1705
gen 1706
gen 1707
gen 1708
gen 1709
mp 423 1668 1710
intro 1711
= 252 159
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 251 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 416 1722
all 1723
= 7 159
imp 1725 89
all 1726
imp 1727 89
+ 502 5
= 1729 0
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1728 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
ind 416
+ 58 0
= 1741 0
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
imp 405 1746
imp 1747 89
spec 1737 0 638
spec 405 1 638
mp 405 638 1750
* 176 0
+ 1752 0
= 1753 0
spec 1743 0 638
* 6 0
+ 1756 0
= 1757 1
mul0 176
law 1759
add0 1752
law 1761
subst 1758 1752 0 1760 1762
mp 1754 1755 1763
intro 1764
mp 1745 1751 1765
intro 1766
mp 1748 1749 1767
intro 1768
mp 1739 1740 1769
= 7 211
imp 1771 89
all 1772
imp 1773 89
+ 222 5
= 1775 234
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1774 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
mp 410 638 638
intro 1786
intro 1787
mp 412 638 1788
intro 1789
dne 1790
= 7 214
imp 1792 89
all 1793
imp 1794 89
+ 876 5
= 1796 211
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1795 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
= 6 234
imp 1807 89
+ 353 1
= 1809 211
imp 1810 89
all 1811
imp 1812 89
+ 222 159
= 1814 234
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1813 1819
imp 1820 89
spec 1804 6 638
= 160 211
imp 1823 89
all 1824
imp 1825 89
= 159 1
imp 1827 89
+ 1237 1
= 1829 5
imp 1830 89
all 1831
imp 1832 89
imp 1828 1833
imp 1307 1834
spec 198 6 638
spec 1835 234 1836
mp 1826 1837 638
mp 1808 1838 638
mp 1813 638 1839
+ 239 6
= 1841 159
spec 1816 1 638
+ 219 159
= 1844 1
s 252
+ 219 17
s 1847
= 1848 176
refl 1846
law 1850
subst 1849 252 17 638 1851
addS 239 5
law 1853
subst 1845 1846 159 1852 1854
mp 1842 1843 1855
intro 1856
mp 1818 1840 1857
intro 1858
mp 1821 1822 1859
intro 1860
mp 1806 638 1861
intro 1862
= 401 211
imp 1864 89
all 1865
imp 1866 89
+ 222 0
= 1868 234
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
imp 1867 1873
imp 1874 89
spec 1804 0 638
spec 405 112 638
mp 1867 638 1877
* 234 176
+ 1879 0
= 1880 159
spec 1870 176 638
* 211 6
+ 1883 0
= 1884 1
+ 239 234
+ 219 211
= 1887 1
+ 64 1
+ 64 159
= 1889 1890
= 1 211
= 1 159
refl 6
law 1894
subst 1893 6 234 638 1895
refl 234
law 1897
subst 1892 234 6 1896 1898
+ 58 6
refl 1900
law 1901
subst 1891 6 234 1899 1902
subst 1888 1841 159 1855 1903
mulS 234 1
law 1905
add0 1879
law 1907
subst 1885 1879 1886 1906 1908
subst 1885 1886 159 1904 1909
mp 1881 1882 1910
intro 1911
mp 1872 1878 1912
intro 1913
mp 1875 1876 1914
intro 1915
mp 1806 638 1916
intro 1917
mp 1808 1863 1918
intro 1919
dne 1920
mp 1806 638 1921
intro 1922
gen 1923
mp 409 1791 1924
intro 1925
dne 1926
intro 1927
mp 251 638 638
intro 1929
intro 1930
mp 412 638 1931
intro 1932
dne 1933
mp 251 1928 1934
mp 1785 638 1935
intro 1936
gen 1937
mp 415 638 1938
intro 1939
dne 1940
intro 1941
gen 1942
mp 1724 1770 1943
gen 1944
mp 418 1712 1945
intro 1946
imp 97 405
spec 166 0 638
spec 1948 1 1949
spec 97 1 638
mp 97 1950 1951
gen 1952
mp 406 1947 1953
intro 1954
= 5 51
= 17 51
= 212 1160
imp 1958 89
all 1959
imp 1960 89
+ 1165 127
= 112 1962
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
imp 1961 1967
imp 1968 89
= 7 1160
imp 1970 89
all 1971
imp 1972 89
+ 1165 5
= 112 1974
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
imp 1973 1979
imp 1980 89
= 112 1
imp 1981 1982
imp 1969 1983
* 51 112
s 1985
= 160 1986
imp 1987 89
all 1988
imp 1989 89
* 1 1986
+ 1991 17
= 127 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 1990 1997
imp 1998 89
= 7 1986
imp 2000 89
all 2001
imp 2002 89
+ 1991 5
= 127 2004
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
imp 2003 2009
imp 2010 89
imp 2011 104
imp 1999 2012
all 2013
= 430 302
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 300 2019
imp 2020 89
= 430 314
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 313 2026
imp 2027 89
imp 2028 104
imp 2021 2029
all 2030
all 2031
all 2032
spec 327 5 638
spec 2033 1 2034
spec 325 0 2035
spec 2014 17 2036
spec 1984 51 2037
mp 385 2038 638
mp 345 2039 638
intro 2040
mp 385 638 638
intro 2042
intro 2043
mp 387 638 2044
intro 2045
dne 2046
mp 385 2041 2047
intro 2048
mp 372 638 638
intro 2050
intro 2051
mp 387 638 2052
intro 2053
dne 2054
mp 372 2049 2055
intro 2056
mp 388 638 638
intro 2058
intro 2059
mp 390 638 2060
intro 2061
dne 2062
mp 388 2057 2063
intro 2064
mp 390 638 1555
intro 2066
dne 2067
mp 345 2065 2068
intro 2069
mp 391 2070 638
mp 1957 638 2071
intro 2072
gen 2073
mp 393 638 2074
intro 2075
dne 2076
mp 1956 638 2077
intro 2078
gen 2079
mp 396 638 2080
intro 2081
dne 2082
intro 2083
gen 2084
mp 400 1955 2085
intro 2086
+ 1581 17
= 2088 213
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 300 2093
imp 2094 89
* 211 213
s 2096
= 373 2097
imp 2098 89
all 2099
imp 2100 89
* 2097 1
+ 2102 112
= 2103 430
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 2101 2108
imp 2109 89
= 7 2097
imp 2111 89
all 2112
imp 2113 89
+ 2102 5
= 2115 430
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2114 2120
imp 2121 89
imp 2122 636
imp 2110 2123
* 214 430
s 2125
= 160 2126
imp 2127 89
all 2128
imp 2129 89
* 2126 1
+ 2131 17
= 2132 467
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2130 2137
imp 2138 89
= 7 2126
imp 2140 89
all 2141
imp 2142 89
+ 2131 5
= 2144 467
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2143 2149
imp 2150 89
imp 2151 104
imp 2139 2152
all 2153
= 240 652
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 238 2159
imp 2160 89
= 252 652
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 251 2166
imp 2167 89
imp 2168 104
imp 2161 2169
all 2170
all 2171
spec 264 127 638
spec 2172 266 2173
spec 2154 5 2174
spec 2124 1 2175
* 1 2097
+ 2177 5
= 430 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 2114 2183
imp 2184 89
imp 2185 2122
* 1256 1
+ 2187 5
= 2188 467
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
imp 1260 2193
imp 2194 89
imp 1269 2195
all 2196
= 652 273
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 271 2202
imp 2203 89
= 282 652
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 271 2209
imp 2210 89
imp 2204 2211
all 2212
all 2213
spec 293 127 638
spec 2214 112 2215
spec 2197 17 2216
spec 2186 5 2217
mp 309 2218 638
mp 2095 2176 2219
spec 2186 1 2217
mp 321 2221 638
mp 1606 2220 2222
intro 2223
intro 2224
gen 2225
gen 2226
gen 2227
gen 2228
gen 2229
mp 328 2087 2230
intro 2231
mp 279 638 1671
intro 2233
dne 2234
mp 271 638 2235
mp 277 638 638
intro 2237
intro 2238
mp 279 638 2239
intro 2240
dne 2241
spec 2090 1 638
= 1685 1
= 1 213
refl 127
law 2246
subst 2245 127 273 638 2247
subst 2244 273 127 2248 1692
mp 283 2243 2249
intro 2250
mp 2092 638 2251
intro 2252
gen 2253
mp 276 2242 2254
intro 2255
dne 2256
mp 286 2236 2257
intro 2258
intro 2259
gen 2260
gen 2261
gen 2262
gen 2263
mp 294 2232 2264
intro 2265
imp 224 89
all 2267
= 220 1847
+ 1 127
+ 1 112
= 2270 2271
= 127 112
imp 2272 2273
+ 1 213
= 2275 13
= 213 5
imp 2276 2277
all 2278
spec 46 112 638
spec 2279 17 2280
spec 2274 219 2281
+ 890 127
= 2283 1
= 430 1
+ 876 112
+ 890 112
= 2286 2287
= 1 17
= 8 112
imp 2290 89
all 2291
imp 2292 89
imp 2293 636
imp 121 2294
spec 202 5 638
spec 2295 1 2296
= 373 214
imp 2298 89
all 2299
imp 2300 89
= 212 431
imp 2302 89
all 2303
imp 2304 89
+ 475 112
= 2306 430
+ 876 127
= 2308 430
imp 2309 187
imp 2307 2310
imp 2305 2311
= 927 541
imp 2313 89
all 2314
imp 2315 89
+ 660 127
= 2317 467
* 431 1
+ 2319 213
= 2320 467
imp 2321 187
imp 2318 2322
imp 2316 2323
all 2324
= 1475 693
imp 2326 89
all 2327
imp 2328 89
+ 737 213
= 2330 652
* 541 1
+ 2332 17
= 2333 652
imp 2334 187
imp 2331 2335
imp 2329 2336
all 2337
all 2338
= 212 805
imp 2340 89
all 2341
imp 2342 89
+ 849 112
= 2344 729
* 693 1
+ 2346 17
= 2347 729
imp 2348 187
imp 2345 2349
imp 2343 2350
all 2351
all 2352
all 2353
= 220 841
= 223 841
imp 2356 187
imp 2355 2357
imp 218 2358
all 2359
all 2360
all 2361
all 2362
spec 232 213 638
spec 2363 127 2364
spec 2354 17 2365
spec 2339 112 2366
spec 2325 1 2367
spec 2312 5 2368
mp 2301 2369 638
mp 224 2370 638
mp 221 2371 638
mp 108 2297 2372
= 927 431
imp 2374 89
all 2375
imp 2376 89
= 2283 430
= 2286 430
imp 2379 2293
imp 2378 2380
imp 2377 2381
= 1475 541
imp 2383 89
all 2384
imp 2385 89
+ 660 213
= 2387 467
+ 2319 127
= 2389 467
imp 2390 187
imp 2388 2391
imp 2386 2392
all 2393
+ 541 1
= 2395 693
imp 2396 89
all 2397
imp 2398 89
+ 737 430
= 2400 652
imp 2401 2335
imp 2399 2402
all 2403
all 2404
spec 2354 112 2365
spec 2405 17 2406
spec 2394 5 2407
spec 2382 1 2408
mp 218 2409 638
mp 221 2410 638
mp 224 2411 638
mp 187 2373 2412
refl 5
law 2414
subst 2289 5 1 2413 2415
subst 637 1 5 2416 642
refl 1847
law 2418
subst 2288 5 1 2417 2419
= 1 2306
refl 223
law 2422
subst 2421 223 213 638 2423
subst 2285 223 1847 2420 2424
subst 2284 213 1847 2425 638
mp 2269 2282 2426
mp 888 638 2427
intro 2428
gen 2429
mp 2268 638 2430
intro 2431
dne 2432
mp 37 638 2433
intro 2434
gen 2435
mp 243 638 2436
intro 2437
dne 2438
intro 2439
mp 256 638 638
intro 2441
intro 2442
mp 258 638 2443
intro 2444
dne 2445
mp 256 2440 2446
intro 2447
mp 258 638 1931
intro 2449
dne 2450
mp 251 2448 2451
intro 2452
mp 259 2453 638
intro 2454
mp 244 638 638
intro 2456
intro 2457
mp 246 638 2458
intro 2459
dne 2460
mp 244 2455 2461
intro 2462
mp 238 638 638
intro 2464
intro 2465
mp 246 638 2466
intro 2467
dne 2468
mp 238 2463 2469
intro 2470
mp 247 2471 638
intro 2472
intro 2473
gen 2474
gen 2475
gen 2476
gen 2477
mp 265 2266 2478
intro 2479
s 2283
+ 2481 1
= 2482 2283
imp 2483 89
all 2484
imp 2485 89
spec 172 220 638
+ 2306 1
= 2488 2283
imp 2489 89
all 2490
imp 2491 89
= 2482 2306
imp 2493 89
all 2494
imp 2495 89
+ 1480 213
s 2497
+ 2498 1
* 431 17
+ 2500 127
= 2499 2501
imp 2502 89
all 2503
imp 2504 89
+ 2501 1
= 2506 5
imp 2507 89
all 2508
imp 2509 89
= 2499 5
imp 2511 89
all 2512
imp 2513 89
imp 2510 2514
imp 2505 2515
* 541 127
+ 2517 430
s 2518
+ 2519 1
= 2520 17
imp 2521 89
all 2522
imp 2523 89
= 2520 5
imp 2525 89
all 2526
imp 2527 89
imp 108 2528
imp 2524 2529
all 2530
s 220
spec 125 2532 638
spec 2531 223 2533
spec 2516 220 2534
+ 890 214
+ 2536 1
= 2537 2306
imp 2538 89
all 2539
imp 2540 89
= 2482 2536
imp 2542 89
all 2543
imp 2544 89
+ 1480 431
= 2499 2546
imp 2547 89
all 2548
imp 2549 89
+ 2546 1
= 2551 5
imp 2552 89
all 2553
imp 2554 89
imp 2555 2514
imp 2550 2556
spec 2531 1887 2533
spec 2557 223 2558
+ 890 211
+ 2560 1
= 2561 2536
imp 2562 89
all 2563
imp 2564 89
= 2482 2560
imp 2566 89
all 2567
imp 2568 89
+ 1480 214
= 2499 2570
imp 2571 89
all 2572
imp 2573 89
+ 2570 1
= 2575 5
imp 2576 89
all 2577
imp 2578 89
imp 2579 2514
imp 2574 2580
+ 219 234
spec 2531 2582 2533
spec 2581 1887 2583
= 2532 2582
= 2481 1
imp 2586 2514
spec 110 2532 638
spec 2587 2582 2588
= 1 2560
addS 219 112
law 2591
refl 2582
law 2593
subst 2590 2582 2532 2592 2594
mp 2585 2589 2595
mp 2569 2584 2596
+ 890 1
= 2598 890
imp 2599 89
all 2600
imp 2601 89
+ 1480 1
= 2603 1480
imp 2604 89
all 2605
imp 2606 89
= 927 5
imp 2608 89
all 2609
imp 2610 89
+ 1480 5
= 2575 2612
imp 2613 89
all 2614
imp 2615 89
imp 2611 2616
imp 2607 2617
+ 2517 1
= 2619 2517
imp 2620 89
all 2621
imp 2622 89
+ 2517 17
+ 2624 1
+ 2517 5
= 2625 2626
imp 2627 89
all 2628
imp 2629 89
imp 108 2630
imp 2623 2631
all 2632
* 693 213
+ 2634 1
= 2635 112
imp 2636 89
all 2637
imp 2638 89
+ 2634 17
+ 2640 1
= 2641 135
imp 2642 89
all 2643
imp 2644 89
imp 108 2645
imp 2639 2646
all 2647
all 2648
spec 144 219 638
spec 2649 219 2650
spec 2633 234 2651
spec 2618 211 2652
spec 92 219 638
mp 2602 2653 2654
mp 218 2655 638
mp 2565 2597 2656
mp 2545 2559 2657
+ 475 1
= 2659 2306
imp 2660 89
all 2661
imp 2662 89
= 2537 475
imp 2664 89
all 2665
imp 2666 89
= 2551 2500
imp 2668 89
all 2669
imp 2670 89
+ 2500 1
= 2672 5
imp 2673 89
all 2674
imp 2675 89
imp 2676 2555
imp 2671 2677
+ 2517 541
+ 2679 1
= 2680 17
imp 2681 89
all 2682
imp 2683 89
= 2680 5
imp 2685 89
all 2686
imp 2687 89
imp 108 2688
imp 2684 2689
all 2690
spec 125 1887 638
spec 2691 222 2692
spec 2678 223 2693
* 214 159
+ 2695 1
= 2696 475
imp 2697 89
all 2698
imp 2699 89
= 2537 2695
imp 2701 89
all 2702
imp 2703 89
* 431 234
= 2551 2705
imp 2706 89
all 2707
imp 2708 89
+ 2705 1
= 2710 5
imp 2711 89
all 2712
imp 2713 89
imp 2714 2555
imp 2709 2715
spec 2691 1883 2692
spec 2716 222 2717
= 1887 1883
= 2536 1
imp 2720 2555
spec 110 1887 638
spec 2721 1883 2722
= 1 2695
mulS 211 5
law 2725
refl 1883
law 2727
subst 2724 1883 1887 2726 2728
mp 2719 2723 2729
mp 2704 2718 2730
= 2710 660
imp 2732 89
all 2733
imp 2734 89
imp 1307 2735
imp 1479 2736
= 2395 541
imp 2738 89
all 2739
imp 2740 89
* 541 17
+ 2742 1
= 2743 737
imp 2744 89
all 2745
imp 2746 89
imp 108 2747
imp 2741 2748
all 2749
+ 693 1
= 2751 112
imp 2752 89
all 2753
imp 2754 89
* 693 17
+ 2756 1
= 2757 148
imp 2758 89
all 2759
imp 2760 89
imp 108 2761
imp 2755 2762
all 2763
all 2764
spec 157 211 638
spec 2765 211 2766
spec 2750 6 2767
spec 2737 1 2768
mp 1474 2769 1514
mp 195 2770 638
mp 2700 2731 2771
mp 2667 2694 2772
= 223 223
spec 2661 17 638
mp 2774 2775 2423
intro 2776
mp 2663 2773 2777
mp 2541 2658 2778
mp 2496 2535 2779
= 223 220
= 2306 1
imp 2782 2510
spec 110 223 638
spec 2783 220 2784
= 1 2283
refl 220
law 2787
subst 2786 220 213 638 2788
subst 2782 213 220 2789 638
mp 2781 2785 2790
mp 2492 2780 2791
mp 2486 2487 2792
intro 2793
imp 187 89
spec 209 1 638
spec 208 5 2796
mp 2795 2797 638
mp 195 2794 2798
intro 2799
dne 2800
intro 2801
intro 2802
intro 2803
gen 2804
gen 2805
gen 2806
gen 2807
gen 2808
gen 2809
mp 233 2480 2810
intro 2811
imp 637 89
spec 198 1 638
spec 197 5 2814
imp 121 89
imp 2816 2293
spec 189 5 638
spec 2817 1 2818
mp 183 2819 638
mp 187 2815 2820
imp 636 121
spec 110 5 638
spec 2822 1 2823
subst 637 1 5 638 642
mp 104 2824 2825
mp 108 638 2826
intro 2827
mp 2813 2821 2828
intro 2829
gen 2830
gen 2831
mp 210 2812 2832
intro 2833
= 160 17
imp 2835 89
all 2836
imp 2837 89
spec 172 5 638
= 373 17
imp 2840 89
all 2841
imp 2842 89
imp 108 1307
imp 2843 2844
spec 1320 1 1321
spec 2845 5 2846
imp 636 89
imp 2848 1307
imp 121 2849
spec 198 5 638
spec 2850 1 2851
mp 108 2852 638
mp 191 2853 638
mp 195 2847 2854
mp 187 2855 638
mp 2838 2839 2856
intro 2857
dne 2858
intro 2859
intro 2860
gen 2861
gen 2862
mp 203 2834 2863
intro 2864
spec 181 1 638
mp 175 2866 638
= 212 112
imp 2868 89
all 2869
imp 2870 89
spec 2869 1 638
+ 211 5
= 2873 1
= 1 133
refl 135
law 2876
subst 2875 135 17 638 2877
subst 892 17 135 2878 900
= 2873 128
subst 2289 5 176 638 2415
+ 51 2271
+ 112 176
+ 127 6
= 1 2884
= 2884 1
+ 112 401
+ 51 5
+ 127 2888
= 2889 1
+ 51 113
+ 127 5
+ 51 2892
= 2893 401
= 128 2270
spec 15 112 638
spec 2895 1 2896
refl 2891
law 2898
subst 2894 113 2271 2897 2899
+ 127 401
+ 51 128
= 2901 2902
+ 213 8
+ 213 1
+ 5 2905
= 2904 2906
all 2907
spec 34 112 638
spec 2908 51 2909
spec 2903 1 2910
subst 2890 2891 2882 2900 2911
= 2884 128
= 6 1
+ 1 51
spec 15 1 638
spec 14 51 2916
+ 5 51
= 1 2918
= 2918 1
+ 1 0
s 2921
+ 5 0
s 2923
= 2924 176
add0 1
law 2926
refl 2922
law 2928
subst 2925 2921 1 2927 2929
addS 1 0
law 2931
subst 2920 2922 176 2930 2932
refl 2915
law 2934
subst 2919 2915 176 2933 2935
subst 2914 2915 401 2917 2936
refl 2883
law 2938
subst 2913 176 401 2937 2939
subst 2886 2887 2882 2912 2940
subst 2885 2883 2882 2941 2939
+ 51 112
+ 2943 1
+ 51 127
+ 2945 5
= 2946 1
+ 2945 1
= 2948 2902
+ 2888 1
+ 51 8
= 2950 2951
all 2952
spec 23 51 638
spec 2953 112 2954
spec 2949 1 2955
subst 2947 2891 2882 2900 2956
= 2873 13
= 211 1
+ 112 51
spec 2895 51 2896
+ 127 51
= 1 2962
= 2962 1
+ 112 0
s 2965
+ 127 0
s 2967
= 2968 176
add0 112
law 2970
refl 2966
law 2972
subst 2969 2965 112 2971 2973
addS 112 0
law 2975
subst 2964 2966 234 2974 2976
refl 2960
law 2978
subst 2963 2960 234 2977 2979
subst 2959 2960 2943 2961 2980
refl 373
law 2982
subst 2958 234 2943 2981 2983
subst 2874 2944 2882 2957 2984
subst 2874 2882 2883 2942 2985
subst 2880 176 5 2881 2986
subst 2874 135 17 2879 2987
mp 2840 2872 2988
intro 2989
mp 2871 638 2990
intro 2991
gen 2992
mp 179 2867 2993
intro 2994
dne 2995
mp 2843 638 2996
intro 2997
= 112 113
subst 637 1 0 638 642
= 1 2965
+ 17 0
add0 17
law 3003
refl 3002
law 3005
subst 3001 3002 17 3004 3006
subst 2999 0 1 3000 3007
subst 1982 25 5 638 3008
mp 37 638 3009
intro 3010
dne 3011
mp 2843 638 3012
intro 3013
mp 175 2998 3014
intro 3015
dne 3016
mp 2843 638 3017
intro 3018
gen 3019
mp 107 638 3020
intro 3021
dne 3022
intro 3023
intro 3024
gen 3025
gen 3026
mp 199 2865 3027
intro 3028
imp 195 89
= 8 159
imp 3031 89
all 3032
imp 3033 89
imp 3030 3034
all 3035
imp 189 3036
all 3037
imp 97 89
= 8 0
imp 3040 89
all 3041
imp 3042 89
imp 3039 3043
all 3044
ind 189
mp 97 638 1951
intro 3047
dne 3048
intro 3049
gen 3050
mp 3045 3046 3051
= 25 234
imp 3053 89
all 3054
imp 3055 89
= 8 211
imp 3057 89
all 3058
imp 3059 89
spec 166 1 638
spec 165 17 3061
= 128 5
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
= 8 127
imp 3068 89
all 3069
imp 3070 89
imp 3067 3071
spec 3072 1 638
= 212 6
imp 3074 89
all 3075
imp 3076 89
imp 3066 3077
spec 166 17 638
spec 3078 1 3079
mp 121 3080 638
subst 1317 176 5 2881 3081
mp 2843 638 3082
intro 3083
mp 2816 3073 3084
mp 2293 3062 3085
subst 3060 176 5 2881 3086
mp 3056 638 3087
intro 3088
gen 3089
mp 179 2867 3090
intro 3091
dne 3092
mp 3034 638 3093
intro 3094
= 8 234
imp 3096 89
all 3097
imp 3098 89
spec 97 6 638
subst 3099 0 1 3000 3100
mp 3034 638 3101
intro 3102
mp 175 3095 3103
intro 3104
dne 3105
intro 3106
gen 3107
intro 3108
gen 3109
mp 3038 3052 3110
mp 190 3029 3111
intro 3112
= 176 0
imp 3114 89
= 6 176
imp 3116 89
all 3117
imp 3118 89
imp 3115 3119
imp 181 3120
all 3121
= 0 0
imp 3123 89
= 0 176
imp 3125 89
all 3126
imp 3127 89
imp 3124 3128
ind 181
refl 0
law 3131
mp 3123 638 3132
intro 3133
dne 3134
intro 3135
mp 3129 3130 3136
= 176 176
spec 3117 1 638
refl 176
law 3140
mp 3138 3139 3141
intro 3142
intro 3143
intro 3144
gen 3145
mp 3122 3137 3146
mp 182 3113 3147
intro 3148
nz 1
law 3150
+ 5 176
= 3152 2923
+ 1 6
= 3154 2921
= 6 0
imp 3155 3156
+ 1 159
= 3158 13
= 159 5
imp 3159 3160
all 3161
spec 46 176 638
spec 3162 0 3163
spec 3157 5 3164
+ 17 6
= 3166 1
+ 159 5
= 3168 1
= 1 3002
add0 5
law 3171
refl 2923
law 3173
subst 3170 2923 5 3172 3174
subst 3169 5 2923 3175 638
+ 51 13
= 1 3168
+ 51 17
+ 3179 5
= 3180 1
+ 51 18
= 3182 401
= 25 42
spec 15 5 638
spec 3184 1 3185
refl 2951
law 3187
subst 3183 8 13 3186 3188
+ 3179 1
+ 51 25
= 3190 3191
spec 2953 5 2954
spec 3192 1 3193
subst 3181 2951 3177 3189 3194
= 3168 13
spec 3184 51 3185
+ 17 51
= 1 3198
= 3198 1
s 3002
= 3201 176
refl 2924
law 3203
subst 3202 2923 5 3172 3204
addS 5 0
law 3206
subst 3200 2924 6 3205 3207
refl 2918
law 3209
subst 3199 2918 6 3208 3210
subst 1827 2918 2888 3197 3211
refl 7
law 3213
subst 3196 6 2888 3212 3214
subst 3169 2950 3177 3195 3215
subst 3178 7 3177 3216 3214
+ 5 401
+ 17 2888
= 3219 1
+ 17 401
= 3221 3191
+ 112 8
+ 5 113
= 3223 3224
all 3225
spec 34 5 638
spec 3226 51 3227
spec 3222 1 3228
subst 3220 2951 3177 3189 3229
= 3166 25
refl 3152
law 3232
subst 3231 176 401 2937 3233
subst 3167 3218 3177 3230 3234
subst 3167 3177 7 3217 3235
subst 3167 7 2923 3176 3236
mp 3153 3165 3237
mp 3114 3151 3238
mp 89 638 3239
intro 3240
gen 3241
mp 170 638 3242
intro 3243
dne 3244
intro 3245
gen 3246
mp 173 3149 3247
intro 3248
= 373 159
imp 3250 89
all 3251
imp 3252 89
spec 3251 1 638
+ 234 5
= 3255 176
= 1 135
refl 25
law 3258
subst 3257 25 5 638 3259
subst 2289 5 25 3260 2415
= 3255 1
+ 51 42
s 25
s 135
= 1 3265
= 3265 1
+ 42 51
+ 5 112
+ 3269 51
= 3270 1
+ 1 3179
= 3218 2951
spec 34 1 638
spec 33 51 3274
spec 3273 17 3275
+ 1 3198
+ 5 2960
= 3278 8
= 113 2271
spec 15 17 638
spec 3280 51 3281
refl 3277
law 3283
subst 3279 3198 3179 3282 3284
+ 3269 1
= 3286 3224
spec 23 1 638
spec 22 17 3288
spec 3287 51 3289
subst 3271 3277 3272 3285 3290
subst 3271 3272 3263 3276 3291
s 42
= 1 3270
+ 42 0
s 3295
+ 3269 0
s 3297
= 3298 176
add0 42
law 3300
refl 3296
law 3302
subst 3299 3295 42 3301 3303
addS 42 0
law 3305
subst 3271 3296 3293 3304 3306
refl 3268
law 3308
subst 3294 3268 3293 3307 3309
= 3265 176
spec 3280 1 3281
refl 3264
law 3313
subst 3311 25 42 3312 3314
subst 3267 3293 3268 3310 3315
subst 3267 3268 3263 3292 3316
subst 3266 3264 3263 3317 3314
+ 2943 5
= 3319 1
+ 51 135
= 3321 401
refl 3191
law 3323
subst 3322 25 42 3312 3324
= 2944 2891
spec 2953 17 2954
spec 3326 1 3327
subst 3320 3191 3263 3325 3328
= 3255 13
= 234 1
= 1 2960
= 2960 1
= 2966 176
refl 3201
law 3335
subst 3334 3002 17 3004 3336
addS 17 0
law 3338
subst 3333 3201 159 3337 3339
refl 3198
law 3341
subst 3332 3198 159 3340 3342
subst 3331 3198 3179 3282 3343
refl 160
law 3345
subst 3330 159 3179 3344 3346
subst 3262 3190 3263 3329 3347
subst 3262 3263 3264 3318 3348
subst 3256 25 5 3261 3349
mp 161 3254 3350
intro 3351
mp 3253 638 3352
intro 3353
gen 3354
mp 107 638 3355
intro 3356
dne 3357
intro 3358
gen 3359
gen 3360
mp 167 3249 3361
intro 3362
* 213 112
+ 3364 1
= 3365 146
imp 3366 89
all 3367
imp 3368 89
* 430 127
+ 3370 1
= 3371 3364
imp 3372 89
all 3373
imp 3374 89
* 5 112
* 127 1
+ 3376 3377
+ 3364 3378
= 3379 146
spec 3373 3378 638
* 17 127
+ 3382 64
+ 3370 3383
* 1 112
= 3384 3385
+ 213 5
+ 430 17
= 1 3388
refl 3387
law 3390
subst 3389 3387 127 638 3391
subst 2245 127 3387 3392 2247
* 3388 5
+ 3382 3394
+ 3370 3395
* 3388 1
= 3396 3397
= 1 2892
refl 113
law 3400
subst 3399 113 17 638 3401
subst 892 17 113 3402 900
= 3396 1
* 1 213
* 112 213
+ 3376 3406
+ 3405 3407
+ 64 3408
* 3387 113
* 3388 2892
= 1 3411
= 3411 1
+ 5 213
* 3414 2271
+ 17 430
+ 5 127
* 3416 3417
= 3418 1
+ 64 3376
+ 3405 3406
+ 3420 3421
* 5 17
+ 3423 3382
* 5 430
* 127 430
+ 3425 3426
+ 3424 3427
= 3428 1
+ 3376 3421
+ 64 3430
+ 3382 3427
+ 3423 3432
+ 3423 1
= 3433 3434
+ 3425 1
+ 3382 3436
+ 3382 1
+ 3425 3438
= 3437 3439
+ 3406 8
+ 3406 1
+ 5 3442
= 3441 3443
all 3444
spec 34 3376 638
spec 3445 3405 3446
spec 3440 3406 3447
refl 3431
law 3449
subst 3435 3430 3408 3448 3450
+ 3424 1
+ 3423 3438
= 3452 3453
* 17 112
+ 3455 5
+ 3456 1
+ 3455 8
= 3457 3458
all 3459
spec 23 64 638
spec 3460 3376 3461
spec 3454 3421 3462
subst 3429 3431 3409 3451 3463
* 5 2271
* 213 2271
+ 3465 3466
* 17 3417
* 430 3417
+ 3468 3469
= 3470 1
+ 3420 3466
+ 3424 3469
= 3473 3452
= 3469 1
* 213 1
+ 3476 3364
* 430 5
+ 3478 3370
= 3479 1
+ 3405 3364
+ 3425 3370
= 3482 3436
* 430 1
* 1 430
= 3484 3485
spec 66 213 638
spec 3486 112 3487
refl 3481
law 3489
subst 3483 3364 3406 3488 3490
+ 1 3370
= 3479 3492
spec 3486 1 3487
refl 3477
law 3495
subst 3493 3476 3405 3494 3496
subst 3480 3481 3421 3491 3497
* 430 8
+ 3478 3484
= 3499 3500
* 467 8
* 467 5
* 467 1
+ 3503 3504
= 3502 3505
all 3506
spec 74 213 638
spec 3507 1 3508
spec 3501 112 3509
subst 3475 3477 3421 3498 3510
refl 3472
law 3512
subst 3474 3466 3421 3511 3513
+ 1 3469
= 3470 3515
= 3468 1
+ 59 3376
+ 69 3382
+ 1 3382
= 3519 3520
* 1 17
= 70 3522
spec 66 5 638
spec 3523 1 3524
refl 3518
law 3526
subst 3521 59 64 3525 3527
* 112 8
* 112 1
+ 148 3530
= 3529 3531
all 3532
spec 74 5 638
spec 3533 1 3534
spec 72 112 3535
subst 3517 3518 3420 3528 3536
refl 3467
law 3538
subst 3516 3465 3420 3537 3539
subst 3471 3472 3422 3514 3540
* 3416 1
+ 70 3484
= 3542 3543
* 135 1
+ 3530 59
= 3545 3546
all 3547
spec 80 5 638
spec 3548 213 3549
spec 3544 2271 3550
subst 3419 3467 3422 3541 3551
subst 3419 3422 3409 3464 3552
* 3414 113
* 3416 2892
= 3555 3542
refl 3554
law 3557
subst 3556 113 2271 2897 3558
* 1 2892
= 3411 3560
+ 430 1
+ 1 430
= 3562 3563
spec 15 213 638
spec 3564 5 3565
refl 3410
law 3567
subst 3561 3387 3414 3566 3568
subst 3413 3554 3415 3559 3569
subst 3413 3415 3409 3553 3570
subst 3412 3410 3409 3571 3568
+ 3405 3376
+ 64 3573
+ 3406 3574
+ 3425 3382
+ 3423 3576
+ 3426 3577
= 3578 1
+ 3406 3573
+ 64 3580
+ 3426 3576
+ 3423 3582
= 3583 3434
= 3582 1
+ 3406 3376
+ 3405 3586
+ 3426 3382
+ 3425 3588
= 3589 3436
+ 3426 1
+ 1 3426
= 3591 3592
spec 15 3406 638
spec 3593 3376 3594
refl 3587
law 3596
subst 3590 3586 3407 3595 3597
+ 3426 3436
+ 3425 3591
= 3599 3600
* 213 467
+ 3602 8
+ 3602 1
+ 5 3604
= 3603 3605
all 3606
spec 34 3406 638
spec 3607 3405 3608
spec 3601 3376 3609
subst 3585 3587 3408 3598 3610
refl 3581
law 3612
subst 3584 3580 3408 3611 3613
+ 3426 3434
+ 3423 3591
= 3615 3616
spec 3607 64 3608
spec 3617 3573 3618
subst 3579 3581 3409 3614 3619
* 3387 1
+ 3376 3621
+ 3406 3622
+ 3426 3395
= 3624 3591
= 3395 1
+ 64 3405
+ 3376 3627
+ 3423 3425
+ 3382 3629
= 3630 1
+ 3376 3405
+ 64 3632
+ 3382 3425
+ 3423 3634
= 3635 3434
= 3438 3520
spec 15 3376 638
spec 3637 3405 3638
refl 3633
law 3640
subst 3636 3632 3573 3639 3641
+ 3382 3434
= 3643 3453
spec 3445 64 3446
spec 3644 3405 3645
subst 3631 3633 3574 3642 3646
= 3395 3438
= 3394 1
* 3414 1
* 3416 5
= 3651 1
+ 59 3476
+ 69 3478
= 3654 1
+ 64 3476
+ 3423 3478
= 3657 3434
refl 3656
law 3659
subst 3658 3476 3405 3494 3660
+ 1 3478
= 3654 3662
refl 3653
law 3664
subst 3663 59 64 3525 3665
subst 3655 3656 3627 3661 3666
spec 3544 1 3550
subst 3652 3653 3627 3667 3668
= 3394 64
refl 3621
law 3671
subst 3670 3387 3414 3566 3672
subst 3649 3650 3627 3669 3673
refl 3622
law 3675
subst 3648 3621 3627 3674 3676
subst 3626 3628 3574 3647 3677
refl 3623
law 3679
subst 3625 3622 3574 3678 3680
+ 1 3395
= 3396 3682
+ 3364 3622
refl 3684
law 3685
subst 3683 3364 3406 3488 3686
subst 3404 3623 3575 3681 3687
subst 3404 3575 3409 3620 3688
subst 3404 3409 3410 3572 3689
subst 3398 113 17 3403 3690
subst 3386 3387 127 3393 3691
mp 3380 3381 3692
intro 3693
mp 3375 638 3694
intro 3695
gen 3696
mp 116 638 3697
intro 3698
dne 3699
mp 3369 638 3700
intro 3701
gen 3702
mp 131 638 3703
intro 3704
dne 3705
intro 3706
intro 3707
gen 3708
gen 3709
gen 3710
gen 3711
mp 158 3363 3712
intro 3713
+ 213 112
+ 3715 1
= 3716 133
imp 3717 89
all 3718
imp 3719 89
+ 430 127
+ 3721 1
= 3722 3715
imp 3723 89
all 3724
imp 3725 89
+ 3715 8
= 3727 133
spec 3724 8 638
+ 3721 18
= 3730 2271
+ 3388 1
= 3730 3732
= 3730 1
+ 112 213
+ 5 3735
+ 1 3736
+ 3387 113
+ 3388 2892
= 1 3739
= 3739 1
+ 3414 2271
+ 3416 3417
= 3743 1
+ 1 3735
+ 5 3745
spec 3226 1 3227
spec 32 3735 3747
+ 213 2271
+ 5 3749
+ 430 3417
+ 17 3751
= 3752 25
= 3751 1
+ 1 3715
+ 5 3721
= 3756 8
spec 3564 112 3565
refl 3755
law 3759
subst 3757 3715 3735 3758 3760
+ 430 8
+ 5 3562
= 3762 3763
+ 467 8
+ 5 1290
= 3765 3766
all 3767
spec 34 213 638
spec 3768 1 3769
spec 3764 112 3770
subst 3754 3755 3745 3761 3771
refl 3750
law 3773
subst 3753 3749 3745 3772 3774
+ 3416 1
+ 17 3562
= 3776 3777
+ 135 1
= 3779 3223
all 3780
spec 23 5 638
spec 3781 213 3782
spec 3778 2271 3783
subst 3744 3750 3746 3775 3784
subst 3744 3746 3737 3748 3785
+ 3414 113
+ 3416 2892
= 3788 3776
refl 3787
law 3790
subst 3789 113 2271 2897 3791
+ 1 2892
= 3739 3793
refl 3738
law 3795
subst 3794 3387 3414 3566 3796
subst 3741 3787 3742 3792 3797
subst 3741 3742 3737 3786 3798
subst 3740 3738 3737 3799 3796
+ 3735 13
+ 127 430
+ 5 17
+ 3802 3803
= 3804 1
+ 1 3414
+ 112 3806
+ 5 3416
+ 127 3808
= 3809 1
+ 112 3414
+ 1 3811
+ 127 3416
+ 5 3813
= 3814 8
+ 127 25
+ 17 128
= 3816 3817
spec 2908 5 2909
spec 3818 213 3819
refl 3812
law 3821
subst 3815 3811 3736 3820 3822
+ 127 8
+ 5 128
= 3824 3825
spec 2908 1 2909
spec 3826 3414 3827
subst 3810 3812 3737 3823 3828
+ 213 13
+ 112 3830
+ 430 3803
+ 127 3832
= 3833 128
= 3832 1
+ 1 3387
+ 5 3388
= 3837 8
refl 3836
law 3839
subst 3838 3387 3414 3566 3840
spec 3764 5 3770
subst 3835 3836 3806 3841 3842
refl 3831
law 3844
subst 3834 3830 3806 3843 3845
+ 3802 1
+ 127 3562
= 3847 3848
+ 3387 1
= 3850 2904
all 3851
spec 23 112 638
spec 3852 213 3853
spec 3849 13 3854
subst 3805 3831 3807 3846 3855
subst 3805 3807 3737 3829 3856
+ 3735 8
+ 3802 18
= 3859 3847
refl 3858
law 3861
subst 3860 8 13 3186 3862
+ 1 18
= 3730 3864
refl 3727
law 3866
subst 3865 3715 3735 3758 3867
subst 3734 3858 3801 3863 3868
subst 3734 3801 3737 3857 3869
subst 3734 3737 3738 3800 3870
subst 3733 113 17 3403 3871
subst 3731 3387 127 3393 3872
mp 3728 3729 3873
intro 3874
mp 3726 638 3875
intro 3876
gen 3877
mp 116 638 3878
intro 3879
dne 3880
mp 3720 638 3881
intro 3882
gen 3883
mp 131 638 3884
intro 3885
dne 3886
intro 3887
intro 3888
gen 3889
gen 3890
gen 3891
gen 3892
mp 145 3714 3893
intro 3894
= 128 17
imp 3896 89
all 3897
imp 3898 89
= 2905 112
imp 3900 89
all 3901
imp 3902 89
= 3824 17
spec 3901 8 638
+ 213 18
= 3906 1
= 3906 13
= 1 127
+ 213 17
= 1 3910
refl 2892
law 3912
subst 3911 2892 112 638 3913
refl 112
law 3915
subst 3909 112 2892 3914 3916
+ 1 3417
+ 2892 1
+ 3910 5
= 1 3920
= 3920 1
+ 3417 1
+ 17 213
+ 3924 5
= 3925 1
+ 5 2270
spec 32 127 3747
+ 17 3387
= 3929 25
= 2905 2275
spec 15 127 638
spec 3931 1 3932
refl 3825
law 3934
subst 3930 128 2270 3933 3935
+ 3924 1
+ 17 2905
= 3937 3938
spec 3781 127 3782
spec 3939 1 3940
subst 3926 3825 3927 3936 3941
subst 3926 3927 3918 3928 3942
= 3920 13
spec 3931 5 3932
refl 3919
law 3946
subst 3944 2892 3417 3945 3947
subst 3922 3923 3918 3943 3948
subst 3921 3919 3918 3949 3947
+ 127 13
+ 213 3803
= 3952 1
+ 5 3910
= 3954 8
refl 3793
law 3956
subst 3955 2892 3417 3945 3957
all 3764
spec 34 127 638
spec 3959 1 3960
spec 2907 5 3961
subst 3953 3793 3918 3958 3962
= 3906 2905
refl 3824
law 3965
subst 3964 8 13 3186 3966
subst 3907 3951 3918 3963 3967
subst 3907 3918 3919 3950 3968
subst 3908 2892 112 3917 3969
subst 3907 113 17 3403 3970
mp 3904 3905 3971
intro 3972
mp 3903 638 3973
intro 3974
gen 3975
mp 116 638 3976
intro 3977
dne 3978
mp 3899 638 3979
intro 3980
gen 3981
mp 116 638 3982
intro 3983
dne 3984
intro 3985
intro 3986
gen 3987
gen 3988
gen 3989
mp 126 3895 3990
intro 3991
= 2923 1
spec 106 0 638
= 3002 1
subst 3995 5 1 638 3172
mp 3993 3994 3996
intro 3997
intro 3998
gen 3999
gen 4000
mp 111 3992 4001
intro 4002
= 2915 176
spec 100 51 638
= 1 6
subst 4006 176 401 2937 3141
subst 2920 401 176 4007 2917
mp 4004 4005 4008
intro 4009
gen 4010
mp 103 4003 4011
intro 4012
spec 95 1 638
spec 3 1 638
mp 3 4014 4015
intro 4016
gen 4017
mp 98 4013 4018
intro 4019
= 2921 1
spec 90 0 638
mp 4021 4022 2927
intro 4023
gen 4024
mp 93 4020 4025
intro 4026
* 69 176
* 5 176
* 17 4029
= 4028 4030
imp 84 4031
all 4032
* 59 0
* 1 0
* 5 4035
= 4034 4036
ind 84
* 69 0
= 4039 1
= 0 1
* 5 0
* 17 0
= 4043 70
= 1 4042
mul0 1
law 4046
refl 4035
law 4048
subst 4045 4035 0 4047 4049
refl 4042
law 4051
subst 4044 0 4035 4050 4052
= 1 4043
mul0 5
law 4055
subst 4054 4042 0 4056 4052
subst 4041 4042 4036 4053 4057
mul0 59
law 4059
subst 4040 0 4036 4058 4060
mp 4037 4038 4061
* 112 17
* 4063 6
= 4064 1
+ 82 69
* 4063 5
+ 4067 4063
= 4068 1
+ 83 69
* 112 69
+ 4071 4063
= 4072 1
+ 59 5
* 17 4074
+ 69 17
* 112 4076
= 4077 3530
* 17 6
= 1 4079
mulS 5 1
law 4081
refl 4029
law 4083
subst 4080 4029 4074 4082 4084
refl 4075
law 4086
subst 4078 4074 4029 4085 4087
= 1 4077
+ 69 1
* 112 4090
+ 4071 3530
= 4091 4092
* 127 8
* 127 5
+ 4095 3377
= 4094 4096
all 4097
spec 74 17 638
spec 4098 59 4099
spec 4093 5 4100
subst 4089 4075 4070 4101 4087
subst 4073 4075 4030 4088 4102
+ 1 4063
= 4068 4104
refl 4066
law 4106
subst 4105 82 83 638 4107
subst 4069 4070 4030 4103 4108
mulS 69 1
law 4110
subst 4065 4066 4030 4109 4111
intro 4112
gen 4113
mp 4033 4062 4114
gen 4115
gen 4116
mp 87 4027 4117
intro 4118
+ 112 17
* 4120 5
= 4121 1
* 1 18
* 5 4120
= 4124 1
+ 3522 64
+ 3376 3423
= 4127 1
+ 70 64
+ 148 3423
+ 148 1
= 4130 4131
spec 66 1 638
spec 65 5 4133
refl 4129
law 4135
subst 4132 64 59 4134 4136
+ 1 3423
= 4127 4138
spec 65 17 4133
refl 4126
law 4141
subst 4139 3522 70 4140 4142
subst 4128 4129 77 4137 4143
* 5 113
+ 3376 59
= 4145 4146
spec 74 1 638
spec 73 17 4148
spec 4147 5 4149
subst 4125 4126 77 4144 4150
* 4120 1
* 1 4120
= 4152 4153
spec 66 18 638
spec 4154 1 4155
subst 4122 4123 77 4151 4156
gen 4157
gen 4158
gen 4159
mp 81 4119 4160
intro 4161
* 17 3152
* 17 176
+ 69 4164
= 4163 4165
imp 72 4166
all 4167
* 5 2921
+ 59 4042
= 4169 4170
ind 72
* 17 2923
= 4173 1
= 69 1
+ 59 0
+ 69 0
= 4177 4090
refl 4176
law 4179
subst 4178 0 4042 4057 4180
= 1 4177
add0 59
law 4183
subst 4182 4176 59 4184 4180
subst 4175 4176 4170 4181 4185
= 4173 70
refl 4169
law 4188
subst 4187 2921 1 2927 4189
subst 4174 59 4170 4186 4190
mp 4171 4172 4191
* 112 3166
= 4193 1
* 17 9
s 18
* 112 4196
= 4197 1
+ 68 17
* 112 18
+ 4200 112
= 4201 1
+ 71 17
+ 4063 148
+ 4204 112
= 4205 1
+ 70 17
+ 69 4207
+ 148 112
+ 4063 4209
+ 4063 1
= 4210 4211
* 112 6
= 1 4213
mulS 17 1
law 4215
refl 4164
law 4217
subst 4214 4164 4207 4216 4218
refl 4208
law 4220
subst 4212 4207 4164 4219 4221
+ 4204 1
+ 4063 4131
= 4223 4224
* 127 112
+ 4226 5
+ 4227 1
+ 4226 8
= 4228 4229
all 4230
spec 23 69 638
spec 4231 70 4232
spec 4225 17 4233
subst 4206 4208 4165 4222 4234
= 4201 2271
refl 4199
law 4237
subst 4236 68 71 638 4238
subst 4202 4203 4165 4235 4239
mulS 17 8
law 4241
subst 4198 4199 4165 4240 4242
= 4193 3530
addS 5 1
law 4245
refl 4163
law 4247
subst 4244 3152 9 4246 4248
subst 4194 4195 4165 4243 4249
intro 4250
gen 4251
mp 4168 4192 4252
gen 4253
gen 4254
mp 75 4162 4255
intro 4256
= 4029 1593
imp 65 4258
all 4259
= 4035 48
ind 65
= 4042 1
* 0 5
= 1 4264
spec 49 1 638
refl 48
law 4267
subst 4265 48 0 4266 4268
subst 4263 0 48 4269 4047
mp 4261 4262 4270
= 4079 1
= 4076 1
+ 64 5
* 6 17
= 1 4275
spec 62 1 638
spec 61 5 4277
refl 1593
law 4279
subst 4276 1593 4274 4278 4280
= 4076 42
refl 4074
law 4283
subst 4282 59 64 638 4284
subst 4273 4274 1593 4281 4285
subst 4272 4074 1593 4286 4082
intro 4287
gen 4288
mp 4260 4271 4289
gen 4290
mp 67 4257 4291
intro 4292
* 6 176
+ 4029 176
= 4294 4295
imp 61 4296
all 4297
+ 4035 0
= 1752 4299
ind 61
= 1756 1
+ 4042 0
= 1 4303
add0 4035
law 4305
refl 4299
law 4307
subst 4304 4299 4035 4306 4308
subst 4041 4035 4299 4309 4050
subst 4302 0 4299 4310 1760
mp 4300 4301 4311
* 159 6
= 4313 1
+ 350 159
= 4315 1
+ 60 6
+ 69 5
+ 4318 159
= 4319 1
+ 60 5
s 4321
+ 4318 17
s 4323
= 4324 1
+ 4074 1
s 4326
+ 4076 5
s 4328
= 4329 1
+ 4074 176
+ 4076 6
= 4332 3154
refl 4331
law 4334
subst 4333 4074 4029 4085 4335
= 1 4332
addS 4074 1
law 4338
subst 4337 4331 4327 4339 4335
subst 4330 4331 4295 4336 4340
= 4324 176
+ 4318 1
+ 4090 5
= 4343 4344
+ 4063 5
+ 4346 1
+ 4211 5
= 4347 4348
all 4349
spec 29 59 638
spec 4350 1 4351
spec 4345 5 4352
refl 4322
law 4354
subst 4342 4321 4326 4353 4355
subst 4325 4327 4295 4341 4356
addS 60 5
law 4358
subst 4320 4322 4295 4357 4359
= 4315 3158
subst 4361 58 60 638 1902
subst 4316 4317 4295 4360 4362
mulS 6 1
law 4364
subst 4314 1900 4295 4363 4365
intro 4366
gen 4367
mp 4298 4312 4368
gen 4369
mp 63 4293 4370
intro 4371
* 51 176
= 4373 176
imp 56 4374
all 4375
* 51 0
= 4377 0
ind 56
mul0 51
law 4380
mp 4378 4379 4381
* 51 6
= 4383 1
+ 55 51
+ 331 51
= 4386 1
+ 55 0
s 4388
+ 331 0
s 4390
= 4391 1
s 55
= 332 176
refl 4393
law 4395
subst 4394 55 1 638 4396
= 4391 176
add0 55
law 4399
refl 4389
law 4401
subst 4398 4388 55 4400 4402
subst 4392 4393 176 4397 4403
addS 55 0
law 4405
subst 4387 4389 176 4404 4406
mulS 51 1
law 4408
subst 4384 4385 176 4407 4409
intro 4410
gen 4411
mp 4376 4382 4412
mp 57 4372 4413
intro 4414
* 5 51
= 4416 1
+ 4035 1
+ 4042 5
= 4419 1
= 4419 13
refl 4418
law 4422
subst 4421 4035 0 4047 4423
subst 4420 2 1 4015 4424
mulS 1 0
law 4426
subst 4417 4418 1 4425 4427
gen 4428
mp 54 4415 4429
intro 4430
* 0 176
= 4432 0
imp 49 4433
all 4434
* 0 0
= 4436 0
ind 49
mul0 0
law 4439
mp 4437 4438 4440
* 0 6
= 4442 1
+ 48 0
+ 4264 0
= 4445 1
add0 48
law 4447
subst 4446 48 0 638 4448
mulS 0 1
law 4450
subst 4443 4444 0 4449 4451
intro 4452
gen 4453
mp 4435 4441 4454
mp 50 4431 4455
intro 4456
= 113 25
imp 4458 888
= 128 8
= 127 5
imp 4460 4461
all 4462
spec 40 17 638
spec 4463 5 4464
spec 4459 1 4465
= 135 1
= 3269 1
spec 14 5 2916
subst 4468 13 8 4469 638
subst 4467 42 8 4470 3312
mp 36 4466 4471
intro 4472
gen 4473
gen 4474
gen 4475
mp 47 4457 4476
intro 4477
+ 17 176
= 4479 3152
imp 4480 37
imp 38 4481
all 4482
= 2923 2921
imp 4484 104
ind 38
subst 3995 2921 1 2927 638
subst 636 2923 1 4487 3175
intro 4488
mp 4485 4486 4489
= 3264 9
inj 25 8
law 4492
+ 112 6
= 4494 1
subst 4495 3152 9 4246 638
= 1 4494
addS 17 1
law 4498
refl 4479
law 4500
subst 4497 4479 3264 4499 4501
subst 3267 4479 9 4496 4502
mp 4491 4493 4503
mp 36 638 4504
intro 4505
intro 4506
gen 4507
mp 4483 4490 4508
gen 4509
gen 4510
mp 41 4478 4511
intro 4512
+ 112 18
= 4514 1
+ 4120 5
= 4516 1
+ 3803 1
+ 17 112
+ 4519 1
+ 17 113
= 4520 4521
spec 3781 17 3782
spec 4522 1 4523
= 4516 13
spec 3280 5 3281
refl 19
law 4527
subst 4525 18 3803 4526 4528
subst 4517 4518 31 4524 4529
= 1 4516
+ 4120 1
+ 112 25
= 4532 4533
= 3919 3824
all 4535
spec 23 17 638
spec 4536 5 4537
spec 4534 1 4538
subst 4531 19 20 4539 4528
subst 4515 19 31 4530 4540
gen 4541
gen 4542
gen 4543
mp 35 4513 4544
intro 4545
+ 17 13
+ 135 17
= 1 4548
spec 4536 1 4537
spec 3780 5 4550
refl 26
law 4552
subst 4549 26 4547 4551 4553
= 4514 113
refl 20
law 4556
subst 4555 8 13 3186 4557
subst 4515 4547 26 4554 4558
subst 4517 20 26 4559 4539
gen 4560
gen 4561
gen 4562
mp 30 4546 4563
intro 4564
+ 18 176
+ 17 3152
= 4566 4567
imp 21 4568
all 4569
+ 8 0
+ 5 2921
= 4571 4572
ind 21
+ 18 0
= 4575 1
= 18 25
= 1 2923
refl 2921
law 4579
subst 4578 2921 1 2927 4580
refl 8
law 4582
subst 4577 1 2921 4581 4583
add0 8
law 4585
subst 4576 8 4572 4584 4586
mp 4573 4574 4587
+ 4120 6
= 4589 1
s 19
s 4516
= 4592 1
s 20
s 4514
= 4595 1
+ 17 9
+ 112 4196
= 4598 113
= 1 3166
subst 4600 3152 9 4246 3233
refl 4597
law 4602
subst 4599 9 3152 4601 4603
= 1 4598
addS 17 8
law 4606
subst 4605 4597 4594 4607 4603
subst 4596 4597 4567 4604 4608
= 4592 176
refl 4591
law 4611
subst 4610 19 20 638 4612
subst 4593 4594 4567 4609 4613
addS 18 1
law 4615
subst 4590 4591 4567 4614 4616
intro 4617
gen 4618
mp 4570 4588 4619
gen 4620
gen 4621
mp 24 4565 4622
intro 4623
+ 176 5
= 3152 4625
imp 14 4626
all 4627
= 2921 2
ind 14
+ 0 5
= 1 4631
refl 2
law 4633
subst 4632 2 1 4015 4634
subst 3993 1 2 4635 2927
mp 4629 4630 4636
= 4196 1
s 13
+ 6 17
= 1 4640
spec 11 1 638
spec 10 5 4642
refl 4625
law 4644
subst 4641 4625 4639 4643 4645
= 4196 176
refl 9
law 4648
subst 4647 8 13 638 4649
subst 4638 4639 4625 4646 4650
subst 3167 9 4625 4651 4246
intro 4652
gen 4653
mp 4628 4637 4654
gen 4655
mp 16 4624 4656
intro 4657
+ 6 176
s 3152
= 4659 4660
imp 10 4661
all 4662
+ 176 0
= 4664 2922
ind 10
+ 6 0
= 4667 1
subst 3116 1 2921 4581 3141
add0 176
law 4670
subst 4668 176 2922 4669 4671
mp 4665 4666 4672
+ 159 6
= 4674 1
s 7
s 3168
= 4677 1
s 9
s 4196
= 4680 176
refl 4679
law 4682
subst 4681 9 3152 4601 4683
= 4677 176
refl 4676
law 4686
subst 4685 7 9 638 4687
subst 4678 4679 4660 4684 4688
addS 6 1
law 4690
subst 4675 4676 4660 4689 4691
intro 4692
gen 4693
mp 4663 4673 4694
gen 4695
mp 12 4658 4696
intro 4697
+ 0 176
= 4699 176
imp 3 4700
all 4701
+ 0 0
= 4703 0
ind 3
add0 0
law 4706
mp 4704 4705 4707
+ 0 6
= 4709 1
s 2
s 4631
= 4712 176
refl 4711
law 4714
subst 4713 2 1 638 4715
addS 0 1
law 4717
subst 4710 4711 176 4716 4718
intro 4719
gen 4720
mp 4702 4708 4721
mp 4 4698 4722"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 4 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (n1 = n2)))))) :=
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
