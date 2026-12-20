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
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 1
+ 22 2
* 22 4
s 24
= 23 25
imp 26 8
all 27
imp 28 8
* 2 25
+ 30 1
= 12 31
imp 32 8
all 33
imp 34 8
imp 35 8
imp 29 36
imp 37 8
v n3
s 39
s 40
+ 41 2
v n8
= 42 43
imp 44 8
all 45
imp 46 8
s 12
+ 48 2
v n4
* 40 50
s 51
= 49 52
imp 53 8
all 54
imp 55 8
v n5
* 2 52
+ 58 12
= 57 59
imp 60 8
all 61
imp 62 8
imp 63 8
imp 56 64
imp 65 8
s 4
+ 67 2
* 41 50
s 69
= 68 70
imp 71 8
all 72
imp 73 8
* 2 70
+ 75 4
= 57 76
imp 77 8
all 78
imp 79 8
imp 80 8
imp 74 81
imp 82 8
+ 12 4
s 84
+ 85 2
s 41
* 87 50
s 88
= 86 89
imp 90 8
all 91
imp 92 8
* 2 89
+ 94 84
= 57 95
imp 96 8
all 97
imp 98 8
imp 99 8
imp 93 100
imp 101 8
imp 83 102
imp 66 103
imp 47 104
all 105
all 106
all 107
s 50
+ 109 2
s 57
* 111 4
s 112
= 110 113
imp 114 8
all 115
imp 116 8
* 2 113
+ 118 50
= 12 119
imp 120 8
all 121
imp 122 8
imp 123 8
imp 117 124
imp 125 8
imp 126 8
imp 108 127
imp 128 8
imp 129 8
imp 38 130
imp 131 8
imp 132 8
imp 21 133
imp 134 8
imp 135 8
all 136
imp 137 8
imp 138 8
all 139
imp 140 8
s 43
= 42 142
imp 143 8
all 144
imp 145 8
imp 146 104
all 147
all 148
all 149
+ 40 2
s 111
* 152 4
s 153
= 151 154
imp 155 8
all 156
imp 157 8
* 2 154
+ 159 39
= 12 160
imp 161 8
all 162
imp 163 8
imp 164 8
imp 158 165
imp 166 8
imp 167 8
imp 150 168
imp 169 8
imp 170 8
imp 38 171
imp 172 8
imp 173 8
imp 21 174
imp 175 8
imp 176 8
all 177
imp 178 8
imp 179 8
all 180
imp 181 8
v n11
+ 183 43
s 184
= 42 185
imp 186 8
all 187
imp 188 8
imp 189 104
all 190
all 191
all 192
v n7
* 194 50
v n6
* 196 39
+ 195 197
s 198
+ 199 2
+ 43 57
s 201
s 202
* 203 4
s 204
= 200 205
imp 206 8
all 207
imp 208 8
* 2 205
+ 210 198
= 12 211
imp 212 8
all 213
imp 214 8
imp 215 8
imp 209 216
imp 217 8
imp 218 8
imp 193 219
imp 220 8
imp 221 8
imp 38 222
imp 223 8
imp 224 8
imp 21 225
imp 226 8
imp 227 8
all 228
imp 229 8
imp 230 8
all 231
imp 232 8
s 185
= 42 234
imp 235 8
all 236
imp 237 8
imp 238 104
all 239
all 240
all 241
* 194 39
+ 50 39
* 196 244
+ 243 245
s 246
+ 247 2
s 203
* 249 4
s 250
= 248 251
imp 252 8
all 253
imp 254 8
* 2 251
+ 256 246
= 12 257
imp 258 8
all 259
imp 260 8
imp 261 8
imp 255 262
imp 263 8
imp 264 8
imp 242 265
imp 266 8
imp 267 8
imp 38 268
imp 269 8
imp 270 8
imp 21 271
imp 272 8
imp 273 8
all 274
imp 275 8
imp 276 8
all 277
imp 278 8
imp 279 8
imp 233 280
imp 281 8
imp 182 282
imp 141 283
all 284
all 285
all 286
imp 182 287
imp 141 288
all 289
all 290
all 291"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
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
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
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
* 246 127
s 307
= 169 308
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
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
+ 51 1
* 51 5
s 342
= 341 343
imp 344 89
all 345
imp 346 89
* 1 343
+ 348 0
= 17 349
imp 350 89
all 351
imp 352 89
imp 353 89
imp 347 354
imp 355 89
s 51
+ 357 1
* 357 5
s 359
= 358 360
imp 361 89
all 362
imp 363 89
* 1 360
+ 365 51
= 17 366
imp 367 89
all 368
imp 369 89
imp 370 89
imp 364 371
imp 372 89
s 246
+ 374 1
= 375 0
imp 376 89
all 377
imp 378 89
* 374 127
s 380
= 7 381
imp 382 89
all 383
imp 384 89
* 1 381
+ 386 5
= 225 387
imp 388 89
all 389
imp 390 89
imp 391 89
imp 385 392
imp 393 89
s 18
+ 395 1
s 374
* 397 127
s 398
= 396 399
imp 400 89
all 401
imp 402 89
* 1 399
+ 404 18
= 225 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 403 410
imp 411 89
imp 394 412
imp 321 413
imp 379 414
all 415
all 416
all 417
+ 246 1
= 419 343
imp 420 89
all 421
imp 422 89
+ 348 112
= 17 424
imp 425 89
all 426
imp 427 89
imp 428 89
imp 423 429
imp 430 89
imp 431 89
imp 418 432
imp 433 89
imp 434 89
imp 373 435
imp 436 89
imp 437 89
imp 356 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 443 89
all 444
imp 445 89
imp 446 191
all 447
= 375 51
imp 449 89
all 450
imp 451 89
imp 452 414
all 453
all 454
all 455
= 419 360
imp 457 89
all 458
imp 459 89
+ 365 112
= 17 461
imp 462 89
all 463
imp 464 89
imp 465 89
imp 460 466
imp 467 89
imp 468 89
imp 456 469
imp 470 89
imp 471 89
imp 373 472
imp 473 89
imp 474 89
imp 356 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 480 89
all 481
imp 482 89
= 1 51
imp 483 484
all 485
= 341 6
imp 487 89
all 488
imp 489 89
all 490
= 264 17
imp 492 89
all 493
imp 494 89
imp 495 89
imp 263 496
imp 497 89
imp 498 89
all 499
imp 500 89
all 501
all 502
imp 301 292
all 504
all 505
all 506
all 507
imp 292 89
all 509
imp 510 89
all 511
all 512
all 513
= 341 17
imp 515 89
all 516
imp 517 89
= 341 5
imp 519 89
all 520
imp 521 89
= 341 69
imp 523 89
all 524
imp 525 89
imp 522 526
imp 518 527
all 528
all 529
* 112 1
= 531 17
imp 532 89
all 533
imp 534 89
= 531 69
imp 536 89
all 537
imp 538 89
imp 535 539
all 540
all 541
all 542
imp 173 108
all 544
all 545
= 25 69
imp 547 89
all 548
imp 549 89
imp 522 550
all 551
all 552
= 8 112
imp 554 89
all 555
imp 556 89
= 59 17
imp 558 89
all 559
imp 560 89
imp 557 561
imp 522 562
all 563
imp 121 89
imp 564 565
imp 566 89
imp 567 89
imp 522 568
imp 569 89
imp 570 89
all 571
imp 572 89
all 573
all 574
imp 522 197
all 576
* 5 5
* 5 578
s 579
= 58 580
imp 581 89
all 582
imp 583 89
imp 522 584
all 585
* 112 17
* 587 59
* 148 70
= 588 589
all 590
all 591
all 592
all 593
= 341 127
imp 595 89
all 596
imp 597 89
= 8 127
imp 599 89
all 600
imp 601 89
= 59 225
imp 603 89
all 604
imp 605 89
imp 602 606
imp 522 607
all 608
= 25 112
imp 610 89
all 611
imp 612 89
* 168 225
s 614
* 615 5
* 246 225
s 617
* 618 1
s 619
= 616 620
imp 621 89
all 622
imp 623 89
imp 624 89
all 625
imp 626 89
imp 219 627
imp 613 628
imp 609 629
imp 598 630
all 631
all 632
all 633
all 634
s 70
* 5 636
+ 637 1
* 17 638
s 639
s 69
* 641 636
= 640 642
all 643
all 644
all 645
= 59 112
imp 647 89
all 648
imp 649 89
imp 204 650
imp 522 651
all 652
= 7 112
imp 654 89
all 655
imp 656 89
* 6 127
s 658
* 659 1
* 308 17
s 661
= 660 662
imp 663 89
all 664
imp 665 89
imp 657 666
all 667
imp 668 89
all 669
imp 670 89
imp 653 671
imp 518 672
all 673
all 674
s 251
+ 587 5
* 676 677
+ 17 678
* 1 677
+ 680 17
* 681 246
+ 682 5
= 679 683
all 684
all 685
all 686
all 687
* 308 1
= 689 5
imp 690 89
all 691
imp 692 89
+ 225 5
= 694 314
imp 695 89
all 696
imp 697 89
imp 698 89
imp 312 699
imp 700 89
imp 693 701
imp 321 702
all 703
all 704
all 705
all 706
all 707
= 341 112
imp 709 89
all 710
imp 711 89
= 59 127
imp 713 89
all 714
imp 715 89
imp 557 716
imp 522 717
all 718
= 5 314
imp 720 89
all 721
imp 722 89
imp 723 89
imp 312 724
imp 725 89
= 169 225
imp 727 89
all 728
imp 729 89
v n6
* 168 731
s 732
= 7 733
imp 734 89
all 735
imp 736 89
v n7
* 1 733
+ 739 5
= 738 740
imp 741 89
all 742
imp 743 89
imp 744 89
imp 737 745
imp 746 89
= 112 740
imp 748 89
all 749
imp 750 89
imp 751 89
imp 737 752
imp 753 89
imp 747 754
imp 730 755
all 756
all 757
imp 758 89
imp 726 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 557 764
imp 719 765
imp 712 766
all 767
all 768
all 769
all 770
imp 292 602
all 772
all 773
all 774
all 775
= 128 5
imp 777 89
all 778
imp 779 89
* 168 127
s 781
= 7 782
imp 783 89
all 784
imp 785 89
* 1 782
+ 787 5
= 112 788
imp 789 89
all 790
imp 791 89
imp 792 89
imp 786 793
imp 794 89
imp 747 795
imp 730 796
all 797
all 798
imp 799 89
all 800
imp 801 89
imp 780 802
imp 564 803
imp 522 804
all 805
all 806
all 807
all 808
s 231
= 419 810
imp 811 89
all 812
imp 813 89
* 1 810
+ 815 112
= 17 816
imp 817 89
all 818
imp 819 89
imp 820 89
imp 814 821
imp 822 89
= 169 731
imp 824 89
all 825
imp 826 89
* 168 738
s 828
= 7 829
imp 830 89
all 831
imp 832 89
v n8
* 1 829
+ 835 5
= 834 836
imp 837 89
all 838
imp 839 89
imp 840 89
imp 833 841
imp 842 89
imp 843 292
imp 827 844
all 845
all 846
imp 847 89
imp 823 848
imp 849 89
imp 850 89
all 851
imp 852 89
imp 853 89
all 854
imp 855 89
all 856
all 857
all 858
all 859
* 168 834
s 861
= 7 862
imp 863 89
all 864
imp 865 89
v n9
* 1 862
+ 868 5
= 867 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 866 874
imp 875 89
imp 876 747
imp 730 877
all 878
all 879
= 169 112
imp 881 89
all 882
imp 883 89
= 225 788
imp 885 89
all 886
imp 887 89
imp 888 89
imp 786 889
imp 890 89
imp 891 747
imp 884 892
imp 880 893
all 894
all 895
all 896
all 897
all 898
all 899
all 900
s 738
= 375 902
imp 903 89
all 904
imp 905 89
imp 906 414
all 907
all 908
all 909
s 223
* 911 5
s 912
= 419 913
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
imp 910 927
imp 928 89
imp 929 89
imp 373 930
imp 931 89
imp 932 89
imp 356 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 938 89
all 939
imp 940 89
= 375 834
imp 942 89
all 943
imp 944 89
imp 945 414
all 946
all 947
all 948
* 226 5
s 950
= 419 951
imp 952 89
all 953
imp 954 89
* 1 951
+ 956 112
= 17 957
imp 958 89
all 959
imp 960 89
imp 961 89
imp 955 962
imp 963 89
imp 964 89
imp 949 965
imp 966 89
imp 967 89
imp 373 968
imp 969 89
imp 970 89
imp 356 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
s 834
s 980
= 375 981
imp 982 89
all 983
imp 984 89
imp 985 414
all 986
all 987
all 988
+ 112 127
s 990
+ 991 1
s 226
s 993
* 994 5
s 995
= 992 996
imp 997 89
all 998
imp 999 89
* 1 996
+ 1001 990
= 17 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 1000 1007
imp 1008 89
imp 1009 89
imp 989 1010
imp 1011 89
imp 1012 89
imp 373 1013
imp 1014 89
imp 1015 89
imp 356 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 979 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 941 1030
all 1031
all 1032
s 902
= 375 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 414
all 1039
all 1040
all 1041
s 911
* 1043 5
s 1044
= 419 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 112
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1049 1056
imp 1057 89
imp 1058 89
imp 1042 1059
imp 1060 89
imp 1061 89
imp 373 1062
imp 1063 89
imp 1064 89
imp 356 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
= 375 867
imp 1074 89
all 1075
imp 1076 89
imp 1077 414
all 1078
all 1079
all 1080
s 731
* 1082 5
s 1083
= 224 1084
imp 1085 89
all 1086
imp 1087 89
* 1 1084
+ 1089 127
= 17 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1088 1095
imp 1096 89
imp 1097 89
imp 1081 1098
imp 1099 89
imp 1100 89
imp 373 1101
imp 1102 89
imp 1103 89
imp 356 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
s 867
= 375 1113
imp 1114 89
all 1115
imp 1116 89
imp 1117 414
all 1118
all 1119
all 1120
s 1082
* 1122 5
s 1123
= 419 1124
imp 1125 89
all 1126
imp 1127 89
* 1 1124
+ 1129 112
= 17 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 1128 1135
imp 1136 89
imp 1137 89
imp 1121 1138
imp 1139 89
imp 1140 89
imp 373 1141
imp 1142 89
imp 1143 89
imp 356 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
= 17 8
imp 1153 89
imp 1152 1154
imp 1155 89
imp 1156 89
imp 1112 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1073 1165
all 1166
all 1167
= 224 951
imp 1169 89
all 1170
imp 1171 89
+ 956 127
= 17 1173
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
imp 1172 1178
imp 1179 89
imp 1180 89
imp 949 1181
imp 1182 89
imp 1183 89
imp 373 1184
imp 1185 89
imp 1186 89
imp 356 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 979 104
imp 1195 1196
all 1197
all 1198
= 375 980
imp 1200 89
all 1201
imp 1202 89
imp 1203 414
all 1204
all 1205
all 1206
* 993 5
s 1208
= 224 1209
imp 1210 89
all 1211
imp 1212 89
* 1 1209
+ 1214 127
= 17 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
imp 1213 1220
imp 1221 89
imp 1222 89
imp 1207 1223
imp 1224 89
imp 1225 89
imp 373 1226
imp 1227 89
imp 1228 89
imp 356 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
= 419 1209
imp 1238 89
all 1239
imp 1240 89
+ 1214 112
= 17 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1241 1247
imp 1248 89
imp 1249 89
imp 1207 1250
imp 1251 89
imp 1252 89
imp 373 1253
imp 1254 89
imp 1255 89
imp 356 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 104
imp 1237 1265
all 1266
all 1267
imp 1268 89
imp 1199 1269
imp 1270 89
all 1271
all 1199
+ 127 112
s 1274
+ 1275 1
= 1276 996
imp 1277 89
all 1278
imp 1279 89
+ 1001 1274
= 17 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1280 1286
imp 1287 89
imp 1288 89
imp 989 1289
imp 1290 89
imp 1291 89
imp 373 1292
imp 1293 89
imp 1294 89
imp 356 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1264 1303
imp 1195 1304
all 1305
all 1306
all 1307
imp 356 89
imp 418 1309
imp 1310 89
imp 1311 89
imp 373 1312
imp 1313 89
imp 1314 89
imp 356 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 373 89
imp 456 1324
imp 1325 89
imp 1326 89
imp 373 1327
imp 1328 89
imp 1329 89
imp 356 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 941 89
all 1339
imp 1340 89
all 1341
= 375 738
imp 1343 89
all 1344
imp 1345 89
imp 1346 414
all 1347
all 1348
all 1349
imp 823 89
imp 1350 1351
imp 1352 89
imp 1353 89
imp 373 1354
imp 1355 89
imp 1356 89
imp 356 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
all 1368
+ 226 1
= 1370 1084
imp 1371 89
all 1372
imp 1373 89
+ 1089 225
= 17 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1374 1380
imp 1381 89
imp 1382 89
imp 1081 1383
imp 1384 89
imp 1385 89
imp 373 1386
imp 1387 89
imp 1388 89
imp 356 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
= 224 1124
imp 1398 89
all 1399
imp 1400 89
+ 1129 127
= 17 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 1409 89
imp 1121 1410
imp 1411 89
imp 1412 89
imp 373 1413
imp 1414 89
imp 1415 89
imp 356 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
s 1113
= 375 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 414
all 1430
all 1431
all 1432
s 1122
* 1434 5
s 1435
= 419 1436
imp 1437 89
all 1438
imp 1439 89
* 1 1436
+ 1441 112
= 17 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1440 1447
imp 1448 89
imp 1449 89
imp 1433 1450
imp 1451 89
imp 1452 89
imp 373 1453
imp 1454 89
imp 1455 89
imp 356 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
= 1 18
imp 1464 1465
imp 1424 1466
imp 1397 1467
all 1468
all 1469
all 1470
all 1471
v n11
+ 1473 834
s 1474
= 375 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 414
all 1480
all 1481
all 1482
* 738 127
* 731 112
+ 1484 1485
s 1486
+ 1487 1
+ 834 225
s 1489
s 1490
* 1491 5
s 1492
= 1488 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 1486
= 17 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
imp 1506 89
imp 1483 1507
imp 1508 89
imp 1509 89
imp 373 1510
imp 1511 89
imp 1512 89
imp 356 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
s 1475
= 375 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 414
all 1527
all 1528
all 1529
* 738 112
* 731 1274
+ 1531 1532
s 1533
+ 1534 1
s 1491
* 1536 5
s 1537
= 1535 1538
imp 1539 89
all 1540
imp 1541 89
* 1 1538
+ 1543 1533
= 17 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1542 1549
imp 1550 89
imp 1551 89
imp 1530 1552
imp 1553 89
imp 1554 89
imp 373 1555
imp 1556 89
imp 1557 89
imp 356 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1521 1567
imp 1568 89
imp 1264 1569
imp 1195 1570
all 1571
all 1572
= 419 996
imp 1574 89
all 1575
imp 1576 89
+ 1001 112
= 17 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1577 1583
imp 1584 89
imp 1585 89
imp 989 1586
imp 1587 89
imp 1588 89
imp 373 1589
imp 1590 89
imp 1591 89
imp 356 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
+ 1473 980
s 1601
= 375 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 414
all 1607
all 1608
all 1609
+ 834 226
s 1611
s 1612
* 1613 5
s 1614
= 1488 1615
imp 1616 89
all 1617
imp 1618 89
* 1 1615
+ 1620 1486
= 17 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1619 1626
imp 1627 89
imp 1628 89
imp 1610 1629
imp 1630 89
imp 1631 89
imp 373 1632
imp 1633 89
imp 1634 89
imp 356 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
s 1602
= 375 1644
imp 1645 89
all 1646
imp 1647 89
imp 1648 414
all 1649
all 1650
all 1651
s 1613
* 1653 5
s 1654
= 1535 1655
imp 1656 89
all 1657
imp 1658 89
* 1 1655
+ 1660 1533
= 17 1661
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
imp 1659 1666
imp 1667 89
imp 1668 89
imp 1652 1669
imp 1670 89
imp 1671 89
imp 373 1672
imp 1673 89
imp 1674 89
imp 356 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 1643 1684
imp 1685 89
imp 1600 1686
imp 1237 1687
all 1688
all 1689
imp 1573 1690
all 1691
= 224 343
imp 1693 89
all 1694
imp 1695 89
+ 348 127
= 17 1697
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 1696 1702
imp 1703 89
imp 1704 89
imp 418 1705
imp 1706 89
imp 1707 89
imp 373 1708
imp 1709 89
imp 1710 89
imp 356 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
v n10
+ 1720 0
s 1721
= 375 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 414
all 1727
all 1728
all 1729
* 731 127
* 225 112
+ 1731 1732
s 1733
+ 1734 1
+ 738 0
s 1736
s 1737
* 1738 5
s 1739
= 1735 1740
imp 1741 89
all 1742
imp 1743 89
* 1 1740
+ 1745 1733
= 17 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1744 1751
imp 1752 89
imp 1753 89
imp 1730 1754
imp 1755 89
imp 1756 89
imp 373 1757
imp 1758 89
imp 1759 89
imp 356 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
s 1722
= 375 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 414
all 1774
all 1775
all 1776
* 225 1274
+ 1485 1778
s 1779
+ 1780 1
s 1738
* 1782 5
s 1783
= 1781 1784
imp 1785 89
all 1786
imp 1787 89
* 1 1784
+ 1789 1779
= 17 1790
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
imp 1788 1795
imp 1796 89
imp 1797 89
imp 1777 1798
imp 1799 89
imp 1800 89
imp 373 1801
imp 1802 89
imp 1803 89
imp 356 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1768 1813
imp 1814 89
imp 483 1815
imp 1719 1816
all 1817
all 1818
ind 1573
hyp
+ 1473 0
s 1822
= 375 1823
imp 1824 89
all 1825
imp 1826 89
imp 1827 414
all 1828
all 1829
all 1830
+ 834 0
s 1832
s 1833
* 1834 5
s 1835
= 419 1836
imp 1837 89
all 1838
imp 1839 89
* 1 1836
+ 1841 112
= 17 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1840 1847
imp 1848 89
imp 1849 89
imp 1831 1850
imp 1851 89
imp 1852 89
imp 373 1853
imp 1854 89
imp 1855 89
imp 356 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
+ 148 70
+ 146 148
= 1 1866
* 127 1
+ 1868 148
= 1869 112
= 1 17
spec 447 5 1821
mp 1719 1872 1821
refl 5
law 1874
subst 1871 5 0 1873 1875
* 127 0
+ 1877 531
= 1878 112
= 1 5
spec 485 1 1821
mp 483 1881 1821
refl 1
law 1883
subst 1880 1 51 1882 1884
* 112 51
+ 1877 1886
= 1887 1
+ 0 17
spec 3 17 1821
* 17 51
+ 0 1891
+ 0 1886
= 1893 2
spec 53 17 1821
refl 1892
law 1896
subst 1894 1891 17 1895 1897
+ 1 1886
= 1887 1899
* 112 0
mul0 112
law 1902
+ 1901 1891
refl 1904
law 1905
subst 1900 1901 0 1903 1906
subst 1888 1892 1889 1898 1907
subst 1888 1889 17 1890 1908
subst 1879 51 1 1885 1909
subst 1870 0 5 1876 1910
refl 1865
law 1912
subst 1867 1865 17 1911 1913
= 375 731
imp 1915 89
all 1916
imp 1917 89
imp 1918 414
all 1919
all 1920
all 1921
+ 1082 1
* 246 5
s 1924
= 1923 1925
imp 1926 89
all 1927
imp 1928 89
* 1 1925
+ 1930 731
= 17 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1929 1936
imp 1937 89
imp 1938 89
imp 1922 1939
imp 1940 89
imp 1941 89
imp 373 1942
imp 1943 89
imp 1944 89
imp 356 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
+ 127 0
s 1954
= 226 1
+ 51 127
+ 225 0
s 1958
= 1 1959
= 1959 1
+ 127 51
+ 225 1
+ 1 225
= 1963 1964
spec 15 127 1821
spec 1965 51 1966
+ 225 51
= 1 1968
= 1968 1
= 1959 193
add0 127
law 1972
refl 1955
law 1974
subst 1971 1954 127 1973 1975
addS 127 0
law 1977
subst 1970 1955 223 1976 1978
refl 1962
law 1980
subst 1969 1962 223 1979 1981
subst 1961 223 1962 1982 1976
subst 1961 1962 1957 1967 1983
subst 1960 1955 1957 1984 1975
subst 1956 1962 1957 1967 1982
subst 1956 1957 1955 1985 1986
subst 1953 223 1955 1987 1821
subst 1864 17 1865 1914 1988
mp 1768 1821 1989
s 1823
= 375 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 414
all 1996
all 1997
all 1998
s 1834
* 2000 5
s 2001
= 419 2002
imp 2003 89
all 2004
imp 2005 89
* 1 2002
+ 2007 112
= 17 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2006 2013
imp 2014 89
imp 2015 89
imp 1999 2016
imp 2017 89
imp 2018 89
imp 373 2019
imp 2020 89
imp 2021 89
imp 356 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
+ 112 17
+ 531 68
* 127 5
* 112 18
+ 2033 2034
= 1 2035
* 112 13
+ 2033 2037
= 2038 1274
* 112 2
+ 1868 2040
= 2041 1274
* 127 51
+ 0 51
* 112 2044
+ 2043 2045
= 2046 1
+ 17 112
= 1 1274
+ 1 127
= 128 2050
spec 15 112 1821
spec 2051 17 2052
refl 2031
law 2054
subst 2049 2031 2048 2053 2055
* 17 2044
+ 112 2057
+ 127 2045
= 2059 128
= 2045 1
= 2045 531
spec 3 51 1821
refl 2057
law 2064
subst 2062 2044 51 2063 2065
subst 2061 1891 17 1895 2066
refl 2058
law 2068
subst 2060 2057 17 2067 2069
+ 1 2045
= 2046 2071
spec 53 112 1821
+ 1886 2057
refl 2074
law 2075
subst 2072 1886 112 2073 2076
subst 2047 2058 2031 2070 2077
subst 2047 2031 2048 2053 2078
subst 2047 2048 2031 2056 2079
subst 2042 51 1 1885 2080
subst 2039 0 5 1876 2081
refl 2032
law 2083
subst 2036 2032 2031 2082 2084
+ 738 731
s 2086
+ 2087 1
= 2088 1925
imp 2089 89
all 2090
imp 2091 89
+ 1930 2086
= 17 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2092 2098
imp 2099 89
imp 2100 89
imp 1922 2101
imp 2102 89
imp 2103 89
imp 373 2104
imp 2105 89
imp 2106 89
imp 356 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
s 1955
= 993 1
+ 51 1957
s 1959
= 1 2119
= 2119 1
+ 1957 51
+ 51 225
+ 2123 51
= 2124 1
+ 51 1962
+ 51 1968
= 2127 341
refl 2126
law 2129
subst 2128 1962 1957 1967 2130
+ 2123 1
+ 51 1963
= 2132 2133
+ 51 5
+ 2135 1
+ 51 8
= 2136 2137
all 2138
spec 23 51 1821
spec 2139 127 2140
spec 2134 51 2141
subst 2125 2126 2118 2131 2142
s 1957
= 1 2124
+ 1957 0
s 2146
+ 2123 0
s 2148
= 2149 193
add0 1957
law 2151
refl 2147
law 2153
subst 2150 2146 1957 2152 2154
addS 1957 0
law 2156
subst 2125 2147 2144 2155 2157
refl 2122
law 2159
subst 2145 2122 2144 2158 2160
= 2119 193
refl 2116
law 2163
subst 2162 1955 1957 1984 2164
subst 2121 2144 2122 2161 2165
subst 2121 2122 2118 2143 2166
subst 2120 2116 2118 2167 2164
= 993 193
refl 911
law 2170
subst 2169 223 1957 1986 2171
subst 2117 2144 2122 2161 2172
subst 2117 2122 2118 2143 2173
subst 2117 2118 2116 2168 2174
s 1720
= 375 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 414
all 2181
all 2182
all 2183
* 1034 5
s 2185
= 1370 2186
imp 2187 89
all 2188
imp 2189 89
* 1 2186
+ 2191 225
= 17 2192
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 2190 2197
imp 2198 89
imp 2199 89
imp 2184 2200
imp 2201 89
imp 2202 89
imp 373 2203
imp 2204 89
imp 2205 89
imp 356 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
= 375 1720
imp 2215 89
all 2216
imp 2217 89
imp 2218 414
all 2219
all 2220
all 2221
* 902 5
s 2223
= 1923 2224
imp 2225 89
all 2226
imp 2227 89
* 1 2224
+ 2229 731
= 17 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2228 2235
imp 2236 89
imp 2237 89
imp 2222 2238
imp 2239 89
imp 2240 89
imp 373 2241
imp 2242 89
imp 2243 89
imp 356 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
= 375 1473
imp 2253 89
all 2254
imp 2255 89
imp 2256 414
all 2257
all 2258
all 2259
+ 902 1
* 980 5
s 2262
= 2261 2263
imp 2264 89
all 2265
imp 2266 89
* 1 2263
+ 2268 738
= 17 2269
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 2267 2274
imp 2275 89
imp 2276 89
imp 2260 2277
imp 2278 89
imp 2279 89
imp 373 2280
imp 2281 89
imp 2282 89
imp 356 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
s 1473
= 375 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 414
all 2297
all 2298
all 2299
* 981 5
s 2301
= 419 2302
imp 2303 89
all 2304
imp 2305 89
* 1 2302
+ 2307 112
= 17 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2306 2313
imp 2314 89
imp 2315 89
imp 2300 2316
imp 2317 89
imp 2318 89
imp 373 2319
imp 2320 89
imp 2321 89
imp 356 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
s 2292
= 375 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 414
all 2336
all 2337
all 2338
+ 738 112
s 2340
+ 2341 1
s 981
* 2343 5
s 2344
= 2342 2345
imp 2346 89
all 2347
imp 2348 89
* 1 2345
+ 2350 2340
= 17 2351
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 2349 2356
imp 2357 89
imp 2358 89
imp 2339 2359
imp 2360 89
imp 2361 89
imp 373 2362
imp 2363 89
imp 2364 89
imp 356 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2330 2373
imp 2291 2374
v n12
= 375 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 414
all 2381
all 2382
all 2383
* 1113 5
s 2385
= 224 2386
imp 2387 89
all 2388
imp 2389 89
* 1 2386
+ 2391 127
= 17 2392
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
imp 2390 2397
imp 2398 89
imp 2399 89
imp 2384 2400
imp 2401 89
imp 2402 89
imp 373 2403
imp 2404 89
imp 2405 89
imp 356 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
s 2376
= 375 2415
imp 2416 89
all 2417
imp 2418 89
imp 2419 414
all 2420
all 2421
all 2422
* 1425 5
s 2424
= 419 2425
imp 2426 89
all 2427
imp 2428 89
* 1 2425
+ 2430 112
= 17 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2429 2436
imp 2437 89
imp 2438 89
imp 2423 2439
imp 2440 89
imp 2441 89
imp 373 2442
imp 2443 89
imp 2444 89
imp 356 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
s 2415
= 375 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 414
all 2459
all 2460
all 2461
s 1425
* 2463 5
s 2464
= 1276 2465
imp 2466 89
all 2467
imp 2468 89
* 1 2465
+ 2470 1274
= 17 2471
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 2469 2476
imp 2477 89
imp 2478 89
imp 2462 2479
imp 2480 89
imp 2481 89
imp 373 2482
imp 2483 89
imp 2484 89
imp 356 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2453 2493
imp 2414 2494
all 2495
spec 1307 127 1821
spec 2496 112 2497
spec 2375 17 2498
mp 2252 2499 1821
mp 2214 2500 1821
subst 2115 911 2116 2175 2501
subst 2030 2031 2032 2085 2502
mp 1812 1990 2503
intro 2504
intro 2505
intro 2506
gen 2507
gen 2508
mp 1819 1820 2509
= 419 1084
imp 2511 89
all 2512
imp 2513 89
+ 1089 112
= 17 2515
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 2514 2520
imp 2521 89
imp 2522 89
imp 1081 2523
imp 2524 89
imp 2525 89
imp 373 2526
imp 2527 89
imp 2528 89
imp 356 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
spec 1368 17 1821
+ 2376 1113
s 2541
= 375 2542
imp 2543 89
all 2544
imp 2545 89
imp 2546 414
all 2547
all 2548
all 2549
* 834 225
+ 2551 1484
s 2552
+ 2553 1
+ 867 1082
s 2555
s 2556
* 2557 5
s 2558
= 2554 2559
imp 2560 89
all 2561
imp 2562 89
* 1 2559
+ 2564 2552
= 17 2565
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
imp 2563 2570
imp 2571 89
imp 2572 89
imp 2550 2573
imp 2574 89
imp 2575 89
imp 373 2576
imp 2577 89
imp 2578 89
imp 356 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
s 2542
= 375 2588
imp 2589 89
all 2590
imp 2591 89
imp 2592 414
all 2593
all 2594
all 2595
* 834 127
+ 225 127
* 738 2598
+ 2597 2599
s 2600
+ 2601 1
s 2557
* 2603 5
s 2604
= 2602 2605
imp 2606 89
all 2607
imp 2608 89
* 1 2605
+ 2610 2600
= 17 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2609 2616
imp 2617 89
imp 2618 89
imp 2596 2619
imp 2620 89
imp 2621 89
imp 373 2622
imp 2623 89
imp 2624 89
imp 356 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
imp 2587 2634
imp 2635 89
+ 2376 867
s 2637
= 375 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 414
all 2643
all 2644
all 2645
* 834 112
* 738 225
+ 2647 2648
s 2649
+ 2650 1
+ 867 731
s 2652
s 2653
* 2654 5
s 2655
= 2651 2656
imp 2657 89
all 2658
imp 2659 89
* 1 2656
+ 2661 2649
= 17 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2660 2667
imp 2668 89
imp 2669 89
imp 2646 2670
imp 2671 89
imp 2672 89
imp 373 2673
imp 2674 89
imp 2675 89
imp 356 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
s 2638
= 375 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 414
all 2690
all 2691
all 2692
+ 112 225
* 738 2694
+ 2551 2695
s 2696
+ 2697 1
s 2654
* 2699 5
s 2700
= 2698 2701
imp 2702 89
all 2703
imp 2704 89
* 1 2701
+ 2706 2696
= 17 2707
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
imp 2705 2712
imp 2713 89
imp 2714 89
imp 2693 2715
imp 2716 89
imp 2717 89
imp 373 2718
imp 2719 89
imp 2720 89
imp 356 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2684 2730
imp 2731 89
v n13
+ 2733 2176
s 2734
= 375 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 414
all 2740
all 2741
all 2742
+ 1720 902
s 2744
s 2745
* 2746 5
s 2747
= 419 2748
imp 2749 89
all 2750
imp 2751 89
* 1 2748
+ 2753 112
= 17 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2752 2759
imp 2760 89
imp 2761 89
imp 2743 2762
imp 2763 89
imp 2764 89
imp 373 2765
imp 2766 89
imp 2767 89
imp 356 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
* 225 17
* 127 42
+ 2777 2778
+ 2777 2033
+ 1485 2777
= 1 2781
* 225 1
+ 1485 2783
+ 5 112
* 225 2785
+ 1485 2786
= 2784 2787
= 224 1436
imp 2789 89
all 2790
imp 2791 89
+ 1441 127
= 17 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2792 2798
imp 2799 89
imp 2800 89
imp 1433 2801
imp 2802 89
imp 2803 89
imp 373 2804
imp 2805 89
imp 2806 89
imp 356 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
= 1370 1124
imp 2816 89
all 2817
imp 2818 89
+ 1129 225
= 17 2820
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
imp 2819 2825
imp 2826 89
imp 2827 89
imp 1121 2828
imp 2829 89
imp 2830 89
imp 373 2831
imp 2832 89
imp 2833 89
imp 356 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
= 224 2224
imp 2843 89
all 2844
imp 2845 89
+ 2229 127
= 17 2847
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
imp 2846 2852
imp 2853 89
imp 2854 89
imp 2222 2855
imp 2856 89
imp 2857 89
imp 373 2858
imp 2859 89
imp 2860 89
imp 356 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
= 1923 2186
imp 2870 89
all 2871
imp 2872 89
+ 2191 731
= 17 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2873 2879
imp 2880 89
imp 2881 89
imp 2184 2882
imp 2883 89
imp 2884 89
imp 373 2885
imp 2886 89
imp 2887 89
imp 356 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
s 2176
= 375 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 414
all 2902
all 2903
all 2904
s 1034
* 2906 5
s 2907
= 419 2908
imp 2909 89
all 2910
imp 2911 89
* 1 2908
+ 2913 112
= 17 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2912 2919
imp 2920 89
imp 2921 89
imp 2905 2922
imp 2923 89
imp 2924 89
imp 373 2925
imp 2926 89
imp 2927 89
imp 356 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
= 1 2785
imp 2936 2937
imp 2896 2938
imp 2869 2939
= 1370 2263
imp 2941 89
all 2942
imp 2943 89
+ 2268 225
= 17 2945
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 2944 2950
imp 2951 89
imp 2952 89
imp 2260 2953
imp 2954 89
imp 2955 89
imp 373 2956
imp 2957 89
imp 2958 89
imp 356 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
= 224 2302
imp 2968 89
all 2969
imp 2970 89
+ 2307 127
= 17 2972
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
imp 2971 2977
imp 2978 89
imp 2979 89
imp 2300 2980
imp 2981 89
imp 2982 89
imp 373 2983
imp 2984 89
imp 2985 89
imp 356 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
= 419 2345
imp 2995 89
all 2996
imp 2997 89
+ 2350 112
= 17 2999
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
imp 2998 3004
imp 3005 89
imp 3006 89
imp 2339 3007
imp 3008 89
imp 3009 89
imp 373 3010
imp 3011 89
imp 3012 89
imp 356 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 1465
imp 2994 3022
imp 2967 3023
all 3024
= 1370 2386
imp 3026 89
all 3027
imp 3028 89
+ 2391 225
= 17 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3029 3035
imp 3036 89
imp 3037 89
imp 2384 3038
imp 3039 89
imp 3040 89
imp 373 3041
imp 3042 89
imp 3043 89
imp 356 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
= 224 2425
imp 3053 89
all 3054
imp 3055 89
+ 2430 127
= 17 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3056 3062
imp 3063 89
imp 3064 89
imp 2423 3065
imp 3066 89
imp 3067 89
imp 373 3068
imp 3069 89
imp 3070 89
imp 356 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
= 419 2465
imp 3080 89
all 3081
imp 3082 89
+ 2470 112
= 17 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3083 3089
imp 3090 89
imp 3091 89
imp 2462 3092
imp 3093 89
imp 3094 89
imp 373 3095
imp 3096 89
imp 3097 89
imp 356 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 1465
imp 3079 3107
imp 3052 3108
all 3109
all 3110
spec 1471 112 1821
spec 3111 1 3112
spec 3025 17 3113
spec 2940 5 3114
mp 2537 3115 1821
mp 2842 3116 1821
mp 2815 3117 1821
subst 1871 5 42 3118 1875
refl 2779
law 3120
subst 2788 42 5 3119 3121
refl 2780
law 3123
subst 2782 2780 2779 3122 3124
* 867 731
+ 127 731
* 834 3127
+ 3126 3128
s 3129
+ 3130 1
= 3131 1925
imp 3132 89
all 3133
imp 3134 89
+ 1930 3129
= 17 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 3135 3141
imp 3142 89
imp 3143 89
imp 1922 3144
imp 3145 89
imp 3146 89
imp 373 3147
imp 3148 89
imp 3149 89
imp 356 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
+ 731 112
s 3159
s 3160
+ 731 246
s 3162
+ 738 127
s 3164
s 3165
= 3166 1
+ 112 731
+ 51 3168
+ 51 3169
+ 738 223
s 3171
= 1 3172
= 3172 1
+ 3169 51
+ 127 738
+ 51 3176
+ 3177 51
= 3178 1
+ 3168 51
+ 51 3180
+ 3176 51
+ 51 3182
= 3183 341
= 3182 1
+ 51 731
+ 112 3186
+ 127 341
+ 51 128
= 3188 3189
+ 225 8
+ 5 1963
= 3191 3192
all 3193
spec 34 112 1821
spec 3194 51 3195
spec 3190 731 3196
+ 731 51
+ 112 3198
+ 738 51
+ 127 3200
= 3201 128
+ 738 1
+ 1 738
= 3203 3204
spec 15 731 1821
spec 3205 51 3206
refl 3199
law 3208
subst 3202 3198 3186 3207 3209
+ 3176 1
+ 127 3203
= 3211 3212
+ 694 1
= 3214 3191
all 3215
spec 23 112 1821
spec 3216 731 3217
spec 3213 51 3218
subst 3185 3199 3187 3210 3219
subst 3185 3187 3169 3197 3220
refl 3181
law 3222
subst 3184 3180 3169 3221 3223
+ 3177 1
+ 51 3211
= 3225 3226
spec 2139 3168 2140
spec 3227 51 3228
subst 3179 3181 3170 3224 3229
s 3169
= 1 3178
+ 3169 0
s 3233
+ 3177 0
s 3235
= 3236 193
add0 3169
law 3238
refl 3234
law 3240
subst 3237 3233 3169 3239 3241
addS 3169 0
law 3243
subst 3179 3234 3231 3242 3244
refl 3175
law 3246
subst 3232 3175 3231 3245 3247
= 3172 193
= 3171 1
+ 51 112
+ 731 3251
+ 738 1957
= 3253 1
+ 51 3159
+ 51 3164
= 3256 341
spec 3205 112 3206
refl 3255
law 3259
subst 3257 3159 3168 3258 3260
+ 738 341
+ 51 3203
= 3262 3263
+ 834 8
+ 834 1
+ 5 3266
= 3265 3267
all 3268
spec 34 731 1821
spec 3269 51 3270
spec 3264 112 3271
subst 3254 3255 3169 3261 3272
= 3171 3203
= 223 1
+ 112 51
spec 2051 51 2052
= 1 1962
= 1962 1
+ 112 0
s 3280
= 1955 193
add0 112
law 3283
refl 3281
law 3285
subst 3282 3280 112 3284 3286
addS 112 0
law 3288
subst 3279 3281 246 3287 3289
refl 3276
law 3291
subst 3278 3276 246 3290 3292
subst 3275 3276 3251 3277 3293
refl 3162
law 3295
subst 3274 246 3251 3294 3296
subst 3250 3252 3169 3273 3297
refl 3163
law 3299
subst 3249 3162 3169 3298 3300
subst 3174 3231 3175 3248 3301
subst 3174 3175 3170 3230 3302
subst 3173 3163 3170 3303 3300
= 3166 193
= 3165 1
s 3168
= 1 3182
+ 3168 0
s 3309
+ 3176 0
s 3311
= 3312 193
add0 3168
law 3314
refl 3310
law 3316
subst 3313 3309 3168 3315 3317
addS 3168 0
law 3319
subst 3185 3310 3307 3318 3320
refl 3180
law 3322
subst 3308 3180 3307 3321 3323
= 3165 193
refl 3160
law 3326
subst 3325 3159 3168 3258 3327
subst 3306 3307 3180 3324 3328
subst 3306 3180 3169 3221 3329
refl 3161
law 3331
subst 3305 3160 3169 3330 3332
subst 3167 3231 3175 3248 3333
subst 3167 3175 3170 3230 3334
subst 3167 3170 3163 3304 3335
mp 2729 1821 1821
intro 3337
intro 3338
mp 2731 1821 3339
intro 3340
dne 3341
subst 3158 3161 3163 3336 3342
subst 2776 2779 2780 3125 3343
mp 2587 1821 3344
s 2735
= 375 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 414
all 3351
all 3352
all 3353
s 2746
* 3355 5
s 3356
= 419 3357
imp 3358 89
all 3359
imp 3360 89
* 1 3357
+ 3362 112
= 17 3363
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 3361 3368
imp 3369 89
imp 3370 89
imp 3354 3371
imp 3372 89
imp 3373 89
imp 373 3374
imp 3375 89
imp 3376 89
imp 356 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
+ 2783 146
+ 3386 2779
* 225 5
* 127 18
+ 3388 3389
* 731 17
* 225 2031
+ 3391 3392
= 1 3393
* 731 1
* 225 113
+ 3395 3396
* 731 5
+ 3398 1732
+ 3399 2787
= 3397 3400
* 731 2785
+ 112 2785
* 225 3403
+ 3402 3404
= 3405 1
* 1 127
* 1 225
* 17 127
* 17 225
+ 3409 3410
+ 3409 3411
+ 3408 3412
+ 3407 3413
= 1 3400
= 3400 1
+ 3408 3409
+ 3407 3411
+ 3417 3418
* 5 731
* 112 225
+ 3420 3421
* 5 225
* 112 731
+ 3421 3424
+ 3423 3425
+ 3422 3426
= 3427 1
+ 3407 3412
+ 3408 3429
+ 3423 1
+ 3420 3431
+ 3420 1
+ 3423 3433
= 3432 3434
* 17 738
+ 3436 8
+ 3436 1
+ 5 3438
= 3437 3439
all 3440
spec 34 3408 1821
spec 3441 3407 3442
spec 3435 3412 3443
+ 3409 3418
+ 3408 3445
+ 3421 3426
+ 3420 3447
= 3448 3433
+ 3421 3431
+ 3421 1
+ 3423 3451
= 3450 3452
* 127 731
+ 3454 8
+ 3454 1
+ 5 3456
= 3455 3457
all 3458
spec 34 3409 1821
spec 3459 3407 3460
spec 3453 3411 3461
refl 3446
law 3463
subst 3449 3445 3429 3462 3464
+ 3422 1
+ 3420 3451
= 3466 3467
+ 3436 5
+ 3469 1
= 3470 3437
all 3471
spec 23 3408 1821
spec 3472 3409 3473
spec 3468 3418 3474
subst 3428 3446 3430 3465 3475
subst 3428 3430 3414 3444 3476
+ 3417 2779
+ 3422 2787
= 3479 3466
= 2787 1
+ 3407 3409
+ 3410 3482
+ 3423 3421
+ 3424 3484
= 3485 1
+ 3410 3409
+ 3407 3487
+ 3424 3421
+ 3423 3489
= 3490 3431
+ 3424 1
+ 1 3424
= 3492 3493
spec 15 3410 1821
spec 3494 3409 3495
refl 3488
law 3497
subst 3491 3487 3411 3496 3498
+ 3424 3431
+ 3423 3492
= 3500 3501
* 127 738
+ 3503 8
+ 3503 1
+ 5 3505
= 3504 3506
all 3507
spec 34 3410 1821
spec 3508 3407 3509
spec 3502 3409 3510
subst 3486 3488 3418 3499 3511
+ 3410 2778
+ 3424 2786
= 3514 3492
= 2786 1
+ 1868 146
+ 3388 1732
= 3518 1
+ 3407 146
+ 3423 1732
= 3521 3431
= 2783 3408
spec 66 127 1821
spec 3523 17 3524
refl 3520
law 3526
subst 3522 146 3409 3525 3527
+ 1 1732
= 3518 3529
spec 3523 1 3524
refl 3517
law 3532
subst 3530 1868 3407 3531 3533
subst 3519 3520 3482 3528 3534
* 225 8
+ 3388 2783
= 3536 3537
* 731 8
+ 3398 3395
= 3539 3540
all 3541
spec 74 127 1821
spec 3542 1 3543
spec 3538 17 3544
subst 3516 3517 3482 3535 3545
refl 3513
law 3547
subst 3515 2778 3482 3546 3548
+ 1 2786
= 2787 3550
* 1 731
= 3395 3552
spec 66 225 1821
spec 3553 17 3554
subst 3551 2777 3410 3555 3121
subst 3481 3513 3483 3549 3556
subst 3481 3483 3418 3512 3557
refl 3478
law 3559
subst 3480 2779 3418 3558 3560
+ 1 2787
= 3400 3562
= 3399 1
+ 3408 146
+ 3420 1732
= 3566 3433
refl 3565
law 3568
subst 3567 146 3409 3525 3569
= 3399 3529
spec 3553 1 3554
refl 3386
law 3573
subst 3571 2783 3408 3572 3574
subst 3564 3565 3417 3570 3575
refl 3387
law 3577
subst 3563 3386 3417 3576 3578
subst 3416 3478 3419 3561 3579
subst 3416 3419 3414 3477 3580
subst 3415 3387 3414 3581 3578
+ 3408 3410
+ 3409 3409
+ 3407 3584
+ 3583 3585
+ 3420 3424
+ 3421 3421
+ 3423 3588
+ 3587 3589
= 3590 1
+ 3410 3585
+ 3408 3592
+ 3424 3589
+ 3420 3594
= 3595 3433
= 3594 1
+ 3410 3584
+ 3407 3598
+ 3424 3588
+ 3423 3600
= 3601 3431
= 3600 1
+ 3409 3487
+ 3421 3489
= 3605 3451
refl 3604
law 3607
subst 3606 3487 3411 3496 3608
+ 3424 3451
+ 3421 3492
= 3610 3611
spec 3508 3409 3509
spec 3612 3409 3613
subst 3603 3604 3412 3609 3614
refl 3599
law 3616
subst 3602 3598 3412 3615 3617
spec 3502 3584 3510
subst 3597 3599 3429 3618 3619
refl 3593
law 3621
subst 3596 3592 3429 3620 3622
+ 3587 1
+ 3420 3492
= 3624 3625
spec 3472 3410 3473
spec 3626 3585 3627
subst 3591 3593 3430 3623 3628
subst 3591 3430 3414 3444 3629
+ 17 42
* 127 3631
+ 3583 3632
+ 3587 3404
= 3634 3624
= 3404 1
+ 17 17
+ 1 3637
* 127 3638
+ 112 112
+ 5 3640
* 225 3641
= 3642 1
* 127 3637
+ 1868 3644
* 225 3640
+ 3388 3646
= 3647 1
+ 3407 3644
+ 3423 3646
= 3650 3431
= 3646 1
+ 146 146
+ 1732 1732
= 3654 1
+ 3409 146
+ 3421 1732
= 3657 3451
refl 3656
law 3659
subst 3658 146 3409 3525 3660
= 3654 3529
refl 3653
law 3663
subst 3662 146 3409 3525 3664
subst 3655 3656 3584 3661 3665
+ 1732 2783
= 3396 3667
spec 3542 17 3543
spec 3668 17 3669
subst 3652 3653 3584 3666 3670
refl 3649
law 3672
subst 3651 3644 3584 3671 3673
+ 1 3646
= 3647 3675
refl 3645
law 3677
subst 3676 1868 3407 3531 3678
subst 3648 3649 3585 3674 3679
spec 3538 3637 3544
subst 3643 3645 3585 3680 3681
= 3404 2783
+ 112 8
+ 5 113
= 3684 3685
+ 127 8
+ 5 128
= 3687 3688
all 3689
spec 34 17 1821
spec 3690 1 3691
spec 3686 17 3692
refl 3632
law 3694
subst 3683 3631 3638 3693 3695
subst 3636 3639 3585 3682 3696
refl 3633
law 3698
subst 3635 3632 3585 3697 3699
+ 1 3404
= 3405 3701
* 225 42
= 3402 1
+ 2783 2777
+ 3398 1485
= 3706 1
+ 3408 2777
+ 3420 1485
= 3709 3433
refl 3708
law 3711
subst 3710 2777 3410 3555 3712
+ 1 1485
= 3706 3714
refl 3705
law 3716
subst 3715 2783 3408 3572 3717
subst 3707 3708 3583 3713 3718
* 738 8
* 738 5
* 738 1
+ 3721 3722
= 3720 3723
all 3724
spec 74 225 1821
spec 3725 1 3726
spec 3541 17 3727
subst 3704 3705 3583 3719 3728
+ 3703 3632
refl 3730
law 3731
subst 3702 3703 3583 3729 3732
subst 3406 3633 3586 3700 3733
subst 3406 3586 3414 3630 3734
subst 3406 3414 3387 3582 3735
subst 3401 42 5 3119 3736
refl 3390
law 3738
subst 3394 3390 3387 3737 3739
* 867 127
* 834 731
+ 3741 3742
+ 3743 3129
s 3744
+ 3745 1
= 3746 1925
imp 3747 89
all 3748
imp 3749 89
+ 1930 3744
= 17 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3750 3756
imp 3757 89
imp 3758 89
imp 1922 3759
imp 3760 89
imp 3761 89
imp 373 3762
imp 3763 89
imp 3764 89
imp 356 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
s 3161
s 3163
s 3166
= 3776 1
+ 51 3170
s 3172
= 1 3779
= 3779 1
+ 3170 51
+ 51 3177
+ 3783 51
= 3784 1
+ 51 3175
+ 51 3178
= 3787 341
refl 3786
law 3789
subst 3788 3175 3170 3230 3790
+ 3783 1
+ 51 3225
= 3792 3793
spec 2139 3169 2140
spec 3794 51 3795
subst 3785 3786 3778 3791 3796
s 3170
= 1 3784
+ 3170 0
s 3800
+ 3783 0
s 3802
= 3803 193
add0 3170
law 3805
refl 3801
law 3807
subst 3804 3800 3170 3806 3808
addS 3170 0
law 3810
subst 3785 3801 3798 3809 3811
refl 3782
law 3813
subst 3799 3782 3798 3812 3814
= 3779 193
refl 3775
law 3817
subst 3816 3163 3170 3303 3818
subst 3781 3798 3782 3815 3819
subst 3781 3782 3778 3797 3820
subst 3780 3775 3778 3821 3818
= 3776 193
refl 3774
law 3824
subst 3823 3161 3170 3335 3825
subst 3777 3798 3782 3815 3826
subst 3777 3782 3778 3797 3827
subst 3777 3778 3775 3822 3828
+ 2733 1720
s 3830
= 375 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 414
all 3836
all 3837
all 3838
s 3743
+ 3840 1
+ 1720 738
s 3842
s 3843
* 3844 5
s 3845
= 3841 3846
imp 3847 89
all 3848
imp 3849 89
* 1 3846
+ 3851 3743
= 17 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3850 3857
imp 3858 89
imp 3859 89
imp 3839 3860
imp 3861 89
imp 3862 89
imp 373 3863
imp 3864 89
imp 3865 89
imp 356 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
s 3831
= 375 3875
imp 3876 89
all 3877
imp 3878 89
imp 3879 414
all 3880
all 3881
all 3882
s 3844
* 3884 5
s 3885
= 419 3886
imp 3887 89
all 3888
imp 3889 89
* 1 3886
+ 3891 112
= 17 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 3890 3897
imp 3898 89
imp 3899 89
imp 3883 3900
imp 3901 89
imp 3902 89
imp 373 3903
imp 3904 89
imp 3905 89
imp 356 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
s 3875
= 375 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 414
all 3920
all 3921
all 3922
+ 3743 112
s 3924
+ 3925 1
s 3884
* 3927 5
s 3928
= 3926 3929
imp 3930 89
all 3931
imp 3932 89
* 1 3929
+ 3934 3924
= 17 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 3933 3940
imp 3941 89
imp 3942 89
imp 3923 3943
imp 3944 89
imp 3945 89
imp 373 3946
imp 3947 89
imp 3948 89
imp 356 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3914 3957
imp 3874 3958
v n14
+ 3960 1473
s 3961
= 375 3962
imp 3963 89
all 3964
imp 3965 89
imp 3966 414
all 3967
all 3968
all 3969
* 1522 5
s 3971
= 224 3972
imp 3973 89
all 3974
imp 3975 89
* 1 3972
+ 3977 127
= 17 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3976 3983
imp 3984 89
imp 3985 89
imp 3970 3986
imp 3987 89
imp 3988 89
imp 373 3989
imp 3990 89
imp 3991 89
imp 356 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
s 3962
= 375 4001
imp 4002 89
all 4003
imp 4004 89
imp 4005 414
all 4006
all 4007
all 4008
s 1522
* 4010 5
s 4011
= 419 4012
imp 4013 89
all 4014
imp 4015 89
* 1 4012
+ 4017 112
= 17 4018
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
imp 4016 4023
imp 4024 89
imp 4025 89
imp 4009 4026
imp 4027 89
imp 4028 89
imp 373 4029
imp 4030 89
imp 4031 89
imp 356 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
s 4001
= 375 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 414
all 4046
all 4047
all 4048
s 4010
* 4050 5
s 4051
= 1276 4052
imp 4053 89
all 4054
imp 4055 89
* 1 4052
+ 4057 1274
= 17 4058
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
imp 4056 4063
imp 4064 89
imp 4065 89
imp 4049 4066
imp 4067 89
imp 4068 89
imp 373 4069
imp 4070 89
imp 4071 89
imp 356 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4040 4080
imp 4000 4081
all 4082
spec 1307 3160 1821
spec 4083 3386 4084
spec 3959 2779 4085
mp 2684 1821 1821
intro 4087
intro 4088
mp 2731 1821 4089
intro 4090
dne 4091
mp 2684 4086 4092
mp 2729 4093 3342
subst 3773 3774 3775 3829 4094
subst 3385 3387 3390 3740 4095
mp 2633 3345 4096
intro 4097
intro 4098
= 419 2186
imp 4100 89
all 4101
imp 4102 89
+ 2191 112
= 17 4104
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
imp 4103 4109
imp 4110 89
imp 4111 89
imp 2184 4112
imp 4113 89
imp 4114 89
imp 373 4115
imp 4116 89
imp 4117 89
imp 356 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
+ 3741 2647
s 4127
+ 4128 1
= 4129 3846
imp 4130 89
all 4131
imp 4132 89
+ 3851 4127
= 17 4134
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 4133 4139
imp 4140 89
imp 4141 89
imp 3839 4142
imp 4143 89
imp 4144 89
imp 373 4145
imp 4146 89
imp 4147 89
imp 356 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
* 867 112
* 834 1274
+ 4157 4158
s 4159
+ 4160 1
= 4161 3886
imp 4162 89
all 4163
imp 4164 89
+ 3891 4159
= 17 4166
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 4165 4171
imp 4172 89
imp 4173 89
imp 3883 4174
imp 4175 89
imp 4176 89
imp 373 4177
imp 4178 89
imp 4179 89
imp 356 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 4156 4189
imp 4190 89
imp 4126 4191
imp 2869 4192
= 224 2263
imp 4194 89
all 4195
imp 4196 89
+ 2268 127
= 17 4198
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 4197 4203
imp 4204 89
imp 4205 89
imp 2260 4206
imp 4207 89
imp 4208 89
imp 373 4209
imp 4210 89
imp 4211 89
imp 356 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
* 1720 127
+ 4221 4157
s 4222
+ 4223 1
= 4224 3972
imp 4225 89
all 4226
imp 4227 89
+ 3977 4222
= 17 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4228 4234
imp 4235 89
imp 4236 89
imp 3970 4237
imp 4238 89
imp 4239 89
imp 373 4240
imp 4241 89
imp 4242 89
imp 356 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
* 1720 112
* 867 1274
+ 4252 4253
s 4254
+ 4255 1
= 4256 4012
imp 4257 89
all 4258
imp 4259 89
+ 4017 4254
= 17 4261
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
imp 4260 4266
imp 4267 89
imp 4268 89
imp 4009 4269
imp 4270 89
imp 4271 89
imp 373 4272
imp 4273 89
imp 4274 89
imp 356 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
imp 4251 4284
imp 4285 89
imp 2330 4286
imp 4220 4287
all 4288
spec 4289 1 1821
spec 4193 17 4290
mp 2537 4291 1821
mp 2842 4292 1821
mp 2732 4099 4293
mp 2636 1821 4294
intro 4295
gen 4296
mp 2539 2540 4297
intro 4298
dne 4299
intro 4300
intro 4301
gen 4302
gen 4303
intro 4304
gen 4305
mp 1692 2510 4306
intro 4307
intro 4308
gen 4309
gen 4310
gen 4311
intro 4312
s 2598
+ 4314 1
= 4315 1436
imp 4316 89
all 4317
imp 4318 89
+ 1441 2598
= 17 4320
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 4319 4325
imp 4326 89
imp 4327 89
imp 1433 4328
imp 4329 89
imp 4330 89
imp 373 4331
imp 4332 89
imp 4333 89
imp 356 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
= 224 2908
imp 4343 89
all 4344
imp 4345 89
+ 2913 127
= 17 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4346 4352
imp 4353 89
imp 4354 89
imp 2905 4355
imp 4356 89
imp 4357 89
imp 373 4358
imp 4359 89
imp 4360 89
imp 356 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 2936 104
imp 4369 4370
= 224 2345
imp 4372 89
all 4373
imp 4374 89
+ 2350 127
= 17 4376
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
imp 4375 4381
imp 4382 89
imp 4383 89
imp 2339 4384
imp 4385 89
imp 4386 89
imp 373 4387
imp 4388 89
imp 4389 89
imp 356 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 3021 104
imp 4398 4399
all 4400
spec 1199 374 1821
spec 4401 1 4402
spec 4371 18 4403
mp 1464 4404 1821
+ 3160 1
= 4406 2908
imp 4407 89
all 4408
imp 4409 89
+ 2913 3159
= 17 4411
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
imp 4410 4416
imp 4417 89
imp 4418 89
imp 2905 4419
imp 4420 89
imp 4421 89
imp 373 4422
imp 4423 89
imp 4424 89
imp 356 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4126 4433
imp 2252 4434
= 1276 2345
imp 4436 89
all 4437
imp 4438 89
+ 2350 1274
= 17 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 4439 4445
imp 4446 89
imp 4447 89
imp 2339 4448
imp 4449 89
imp 4450 89
imp 373 4451
imp 4452 89
imp 4453 89
imp 356 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 2330 4462
imp 4220 4463
all 4464
spec 1307 112 1821
spec 4465 17 4466
spec 4435 5 4467
mp 1397 4468 1821
mp 1424 4469 1821
mp 4342 4405 4470
intro 4471
intro 4472
intro 4473
gen 4474
gen 4475
gen 4476
gen 4477
mp 1472 4313 4478
intro 4479
imp 1368 1341
all 4481
imp 446 89
all 4483
imp 4484 89
ind 1368
spec 4483 0 1821
mp 1323 4487 1821
intro 4488
mp 4485 4486 4489
spec 1341 1 1821
intro 4491
gen 4492
mp 4482 4490 4493
mp 1369 4480 4494
intro 4495
imp 1073 89
all 4497
imp 4498 89
imp 1341 4499
all 4500
imp 483 89
all 4502
imp 4503 89
ind 1341
spec 4502 51 1821
mp 1338 4506 1821
intro 4507
mp 4504 4505 4508
imp 1600 89
all 4510
imp 4511 89
= 992 1436
imp 4513 89
all 4514
imp 4515 89
+ 1441 990
= 17 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 4516 4522
imp 4523 89
imp 4524 89
imp 1433 4525
imp 4526 89
imp 4527 89
imp 373 4528
imp 4529 89
imp 4530 89
imp 356 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 2537 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 1264 4545
spec 1032 5 1821
spec 4546 1 4547
mp 941 4548 1821
imp 1464 89
all 4550
imp 4551 89
spec 4550 13 1821
mp 1024 1821 1821
intro 4554
intro 4555
mp 1026 1821 4556
intro 4557
dne 4558
mp 1024 4553 4559
intro 4560
mp 4552 1821 4561
intro 4562
gen 4563
mp 1029 4549 4564
intro 4565
dne 4566
mp 4512 1821 4567
intro 4568
gen 4569
mp 1340 1821 4570
intro 4571
dne 4572
intro 4573
gen 4574
mp 4501 4509 4575
mp 1342 4496 4576
intro 4577
s 357
s 4579
= 4580 349
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 347 4585
imp 4586 89
= 4580 366
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 364 4592
imp 4593 89
= 4580 314
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 312 4599
imp 4600 89
= 4580 387
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 385 4606
imp 4607 89
= 4580 405
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
imp 403 4613
imp 4614 89
imp 4608 4615
imp 4601 4616
imp 452 4617
all 4618
all 4619
all 4620
imp 4594 89
imp 4621 4622
imp 4623 89
imp 4624 89
imp 4594 4625
imp 4626 89
imp 4627 89
imp 4587 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
spec 1336 4580 1821
* 51 51
s 4635
= 341 4636
imp 4637 89
all 4638
imp 4639 89
* 1 4636
+ 4641 0
= 4580 4642
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
imp 4640 4647
imp 4648 89
* 357 51
s 4650
= 358 4651
imp 4652 89
all 4653
imp 4654 89
* 1 4651
+ 4656 51
= 4580 4657
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4655 4662
imp 4663 89
* 246 51
s 4665
= 169 4666
imp 4667 89
all 4668
imp 4669 89
* 1 4666
+ 4671 17
= 4580 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 4670 4677
imp 4678 89
* 374 51
s 4680
= 7 4681
imp 4682 89
all 4683
imp 4684 89
* 1 4681
+ 4686 5
= 4580 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4685 4692
imp 4693 89
* 397 51
s 4695
= 396 4696
imp 4697 89
all 4698
imp 4699 89
* 1 4696
+ 4701 18
= 4580 4702
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
imp 4700 4707
imp 4708 89
imp 4694 4709
imp 4679 4710
imp 452 4711
all 4712
all 4713
all 4714
imp 4664 89
imp 4715 4716
imp 4717 89
imp 4718 89
imp 4664 4719
imp 4720 89
imp 4721 89
imp 4649 4722
imp 4723 89
spec 4631 51 1821
+ 51 51
= 4726 4636
spec 4638 51 1821
= 1 4636
= 4636 1
= 1 4726
= 4726 1
+ 51 0
s 4733
= 4734 193
add0 51
law 4736
refl 4734
law 4738
subst 4735 4733 51 4737 4739
addS 51 0
law 4741
subst 4732 4734 357 4740 4742
refl 4726
law 4744
subst 4731 4726 357 4743 4745
= 4636 193
spec 56 51 1821
refl 4636
law 4749
subst 4747 4635 51 4748 4750
subst 4730 357 4726 4746 4751
subst 4729 4636 4726 4752 4750
mp 4727 4728 4753
intro 4754
mp 4640 1821 4755
* 357 4636
+ 4757 0
= 4580 4758
spec 4644 357 1821
= 4580 1
+ 51 4726
+ 51 4762
= 1 4758
= 4758 1
+ 4763 0
add0 4763
law 4767
+ 1 0
= 4758 4769
= 4757 1
* 4726 4726
= 4772 1
+ 4726 4726
+ 4726 1
+ 51 341
= 4775 4776
spec 2139 51 2140
spec 4777 4726 4778
* 51 4726
+ 4780 4780
= 4781 1
+ 4726 4780
= 4783 4775
= 4780 1
+ 4635 4635
= 4786 1
+ 51 4635
= 4788 341
refl 4788
law 4790
subst 4789 4635 51 4748 4791
+ 1 4635
= 4786 4793
refl 4786
law 4795
subst 4794 4635 51 4748 4796
subst 4787 4788 4726 4792 4797
* 51 341
+ 4635 55
= 4799 4800
* 51 8
+ 342 55
= 4802 4803
all 4804
spec 74 51 1821
spec 4805 51 4806
spec 4801 51 4807
subst 4785 4786 4726 4798 4808
refl 4783
law 4810
subst 4784 4780 4726 4809 4811
+ 1 4780
= 4781 4813
refl 4781
law 4815
subst 4814 4780 4726 4809 4816
subst 4782 4783 4774 4812 4817
* 4726 1
+ 55 55
= 4819 4820
* 2135 1
+ 55 59
= 4822 4823
all 4824
spec 80 51 1821
spec 4825 51 4826
spec 4821 4726 4827
subst 4773 4781 4774 4818 4828
subst 4773 4774 4763 4779 4829
* 4726 4636
= 4831 4819
refl 4831
law 4833
subst 4832 4636 4726 4752 4834
= 4757 4641
refl 4757
law 4837
subst 4836 357 4726 4746 4838
subst 4771 4831 4772 4835 4839
subst 4771 4772 4763 4830 4840
refl 4758
law 4842
subst 4770 4757 4763 4841 4843
subst 4765 4766 4763 4768 4844
subst 4764 4758 4763 4845 4843
+ 4762 51
= 4847 1
+ 4726 51
+ 51 4849
= 4850 341
spec 4777 51 4778
refl 4850
law 4853
subst 4851 4849 4762 4852 4854
+ 4762 1
+ 51 4775
= 4856 4857
spec 2139 4726 2140
spec 4858 51 4859
subst 4848 4850 4763 4855 4860
s 4762
= 1 4847
+ 4762 0
s 4864
= 4865 193
add0 4762
law 4867
refl 4865
law 4869
subst 4866 4864 4762 4868 4870
addS 4762 0
law 4872
subst 4848 4865 4862 4871 4873
refl 4847
law 4875
subst 4863 4847 4862 4874 4876
= 4580 193
= 4579 1
s 4726
= 1 4849
= 4849 1
+ 4726 0
s 4883
= 4884 193
add0 4726
law 4886
refl 4884
law 4888
subst 4885 4883 4726 4887 4889
addS 4726 0
law 4891
subst 4882 4884 4880 4890 4892
refl 4849
law 4894
subst 4881 4849 4880 4893 4895
= 4579 193
refl 4579
law 4898
subst 4897 357 4726 4746 4899
subst 4879 4880 4849 4896 4900
subst 4879 4849 4762 4852 4901
refl 4580
law 4903
subst 4878 4579 4762 4902 4904
subst 4761 4862 4847 4877 4905
subst 4761 4847 4763 4861 4906
subst 4761 4763 4758 4846 4907
mp 4759 4760 4908
intro 4909
mp 4646 4756 4910
intro 4911
mp 4649 1821 4912
+ 357 51
= 4914 4651
spec 4653 51 1821
= 4914 1
= 1 4651
= 4651 1
= 4651 193
= 4650 1
* 4726 51
= 4922 1
spec 4821 51 4827
subst 4923 4786 4726 4798 4924
= 4650 52
refl 4650
law 4927
subst 4926 357 4726 4746 4928
subst 4921 4922 4726 4925 4929
refl 4651
law 4931
subst 4920 4650 4726 4930 4932
subst 4919 4880 4849 4896 4933
subst 4919 4849 4762 4852 4934
subst 4918 4651 4762 4935 4932
+ 1 51
= 4914 4937
refl 4914
law 4939
subst 4938 357 4726 4746 4940
subst 4917 4849 4762 4852 4941
subst 4917 4762 4651 4936 4942
mp 4915 4916 4943
intro 4944
mp 4655 1821 4945
* 51 4651
+ 4947 51
= 4580 4948
spec 4659 51 1821
= 1 4948
= 4948 1
= 4948 4937
= 4947 1
* 51 4762
= 4955 1
+ 4635 4780
= 4957 1
+ 51 4780
= 4959 341
refl 4959
law 4961
subst 4960 4780 4726 4809 4962
= 4957 4813
refl 4957
law 4965
subst 4964 4635 51 4748 4966
subst 4958 4959 4762 4963 4967
spec 4801 4726 4807
subst 4956 4957 4762 4968 4969
= 4947 55
refl 4947
law 4972
subst 4971 4651 4762 4935 4973
subst 4954 4955 4762 4970 4974
refl 4948
law 4976
subst 4953 4947 4762 4975 4977
subst 4952 4847 4763 4861 4978
subst 4951 4948 4763 4979 4977
subst 4761 4763 4948 4980 4907
mp 4949 4950 4981
intro 4982
mp 4661 4946 4983
intro 4984
mp 4664 1821 4985
= 375 246
imp 4987 89
all 4988
imp 4989 89
spec 181 168 1821
= 341 246
imp 4992 89
all 4993
imp 4994 89
+ 911 1
= 4996 51
imp 4997 89
all 4998
imp 4999 89
= 4996 5
imp 5001 89
all 5002
imp 5003 89
imp 522 5004
imp 5000 5005
+ 993 1
= 5007 17
imp 5008 89
all 5009
imp 5010 89
= 5007 5
imp 5012 89
all 5013
imp 5014 89
imp 108 5015
imp 5011 5016
all 5017
s 168
spec 125 5019 1821
spec 5018 51 5020
spec 5006 168 5021
mp 452 5022 1821
spec 490 17 1821
mp 4995 5023 5024
mp 4990 4991 5025
intro 5026
dne 5027
intro 5028
intro 5029
intro 5030
gen 5031
gen 5032
gen 5033
mp 4715 1821 5034
mp 4664 5035 4985
intro 5036
mp 4718 4986 5037
intro 5038
mp 4721 4913 5039
intro 5040
mp 4724 4725 5041
intro 5042
mp 4633 4634 5043
intro 5044
mp 1338 4578 5045
intro 5046
imp 379 4617
all 5048
all 5049
all 5050
imp 4587 89
imp 5051 5052
imp 5053 89
imp 5054 89
imp 4594 5055
imp 5056 89
imp 5057 89
imp 4587 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
spec 1321 4580 1821
imp 379 4711
all 5065
all 5066
all 5067
imp 4649 89
imp 5068 5069
imp 5070 89
imp 5071 89
imp 4664 5072
imp 5073 89
imp 5074 89
imp 4649 5075
imp 5076 89
spec 5061 51 1821
= 2 246
imp 5079 89
all 5080
imp 5081 89
= 4996 0
imp 5083 89
all 5084
imp 5085 89
imp 97 5004
imp 5086 5087
spec 5018 0 5020
spec 5088 168 5089
mp 379 5090 1821
spec 97 168 1821
mp 5082 5091 5092
mp 4990 4991 5093
intro 5094
dne 5095
intro 5096
intro 5097
intro 5098
gen 5099
gen 5100
gen 5101
mp 5068 1821 5102
mp 4649 5103 4912
intro 5104
mp 5071 4986 5105
intro 5106
mp 5074 4913 5107
intro 5108
mp 5077 5078 5109
intro 5110
mp 5063 5064 5111
intro 5112
mp 1323 5047 5113
intro 5114
= 419 2224
imp 5116 89
all 5117
imp 5118 89
+ 2229 112
= 17 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 5119 5125
imp 5126 89
imp 5127 89
imp 2222 5128
imp 5129 89
imp 5130 89
imp 373 5131
imp 5132 89
imp 5133 89
imp 356 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
= 992 2908
imp 5143 89
all 5144
imp 5145 89
+ 2913 990
= 17 5147
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 5146 5152
imp 5153 89
imp 5154 89
imp 2905 5155
imp 5156 89
imp 5157 89
imp 373 5158
imp 5159 89
imp 5160 89
imp 356 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
imp 5142 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 1152 5175
spec 1032 17 1821
spec 5176 1 5177
mp 1264 5178 1821
s 2694
+ 5180 1
= 5181 2908
imp 5182 89
all 5183
imp 5184 89
+ 2913 2694
= 17 5186
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 5185 5191
imp 5192 89
imp 5193 89
imp 2905 5194
imp 5195 89
imp 5196 89
imp 373 5197
imp 5198 89
imp 5199 89
imp 356 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5142 104
imp 2869 5209
= 419 2263
imp 5211 89
all 5212
imp 5213 89
+ 2268 112
= 17 5215
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
imp 5214 5220
imp 5221 89
imp 5222 89
imp 2260 5223
imp 5224 89
imp 5225 89
imp 373 5226
imp 5227 89
imp 5228 89
imp 356 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 104
imp 4220 5238
all 5239
spec 1199 112 1821
spec 5240 1 5241
spec 5210 17 5242
mp 2537 1821 1821
intro 5244
intro 5245
mp 4541 1821 5246
intro 5247
dne 5248
mp 2537 5243 5249
mp 1397 5250 1821
mp 4539 1821 1821
intro 5252
intro 5253
mp 4541 1821 5254
intro 5255
dne 5256
subst 5208 1 17 5251 5257
mp 4342 1821 5258
intro 5259
gen 5260
mp 4544 5179 5261
intro 5262
dne 5263
intro 5264
intro 5265
gen 5266
gen 5267
gen 5268
mp 1308 5115 5269
intro 5270
spec 1271 1 1821
mp 1199 1821 1821
intro 5273
intro 5274
mp 1270 5272 5275
intro 5276
dne 5277
gen 5278
mp 1273 5271 5279
intro 5280
= 224 996
imp 5282 89
all 5283
imp 5284 89
+ 1001 127
= 17 5286
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 5285 5291
imp 5292 89
imp 5293 89
imp 989 5294
imp 5295 89
imp 5296 89
imp 373 5297
imp 5298 89
imp 5299 89
imp 356 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 1600 104
imp 5308 5309
all 5310
all 5311
imp 5312 89
imp 1268 5313
imp 5314 89
imp 1271 5315
all 5316
imp 446 104
imp 1719 5318
all 5319
all 5320
= 224 360
imp 5322 89
all 5323
imp 5324 89
+ 365 127
= 17 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 5325 5331
imp 5332 89
imp 5333 89
imp 456 5334
imp 5335 89
imp 5336 89
imp 373 5337
imp 5338 89
imp 5339 89
imp 356 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 483 104
imp 5348 5349
all 5350
all 5351
imp 5352 89
imp 5321 5353
imp 5354 89
ind 1271
= 17 1
spec 447 1 1821
mp 446 5358 1821
subst 1880 1 0 5359 1884
subst 5357 0 1 5360 1873
intro 5361
intro 5362
gen 5363
gen 5364
mp 5321 1821 5365
spec 485 5 1821
mp 5348 5367 1821
subst 5357 51 1 1885 5368
intro 5369
intro 5370
gen 5371
gen 5372
mp 5352 5366 5373
intro 5374
mp 5355 5356 5375
mp 1268 1821 1821
intro 5377
intro 5378
mp 1270 1821 5379
intro 5380
dne 5381
mp 1268 1821 5382
= 112 8
imp 5384 89
imp 4126 5385
imp 5386 89
imp 5387 89
imp 2869 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
all 5394
imp 2330 1154
imp 5396 89
imp 5397 89
imp 4220 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 1464 5406
spec 1167 17 1821
spec 5407 5 5408
mp 5308 5409 1821
= 112 17
= 127 8
imp 5412 89
imp 2453 5413
imp 5414 89
imp 5415 89
imp 2414 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
= 1370 2908
imp 5424 89
all 5425
imp 5426 89
+ 2913 225
= 17 5428
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
imp 5427 5433
imp 5434 89
imp 5435 89
imp 2905 5436
imp 5437 89
imp 5438 89
imp 373 5439
imp 5440 89
imp 5441 89
imp 356 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
= 375 2733
imp 5451 89
all 5452
imp 5453 89
imp 5454 414
all 5455
all 5456
all 5457
* 2176 5
s 5459
= 224 5460
imp 5461 89
all 5462
imp 5463 89
* 1 5460
+ 5465 127
= 17 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 5464 5471
imp 5472 89
imp 5473 89
imp 5458 5474
imp 5475 89
imp 5476 89
imp 373 5477
imp 5478 89
imp 5479 89
imp 356 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
s 2733
= 375 5489
imp 5490 89
all 5491
imp 5492 89
imp 5493 414
all 5494
all 5495
all 5496
* 2897 5
s 5498
= 419 5499
imp 5500 89
all 5501
imp 5502 89
* 1 5499
+ 5504 112
= 17 5505
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 5503 5510
imp 5511 89
imp 5512 89
imp 5497 5513
imp 5514 89
imp 5515 89
imp 373 5516
imp 5517 89
imp 5518 89
imp 356 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5527 1154
imp 5528 89
imp 5529 89
imp 5488 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 3021 5538
spec 1167 127 1821
spec 5539 17 5540
mp 5450 5541 1821
= 127 112
= 225 127
= 731 1
= 1274 1
= 1 225
refl 127
law 5548
subst 5547 127 8 1821 5549
+ 1 112
= 5551 18
= 1 127
= 1923 2386
imp 5554 89
all 5555
imp 5556 89
+ 2391 731
= 17 5558
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
imp 5557 5563
imp 5564 89
imp 5565 89
imp 2384 5566
imp 5567 89
imp 5568 89
imp 373 5569
imp 5570 89
imp 5571 89
imp 356 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
= 2261 5460
imp 5581 89
all 5582
imp 5583 89
+ 5465 738
= 17 5585
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 5584 5590
imp 5591 89
imp 5592 89
imp 5458 5593
imp 5594 89
imp 5595 89
imp 373 5596
imp 5597 89
imp 5598 89
imp 356 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
= 419 5460
imp 5608 89
all 5609
imp 5610 89
+ 5465 112
= 17 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5611 5617
imp 5618 89
imp 5619 89
imp 5458 5620
imp 5621 89
imp 5622 89
imp 373 5623
imp 5624 89
imp 5625 89
imp 356 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
= 127 1
imp 5634 5635
imp 5607 5636
= 375 3960
imp 5638 89
all 5639
imp 5640 89
imp 5641 414
all 5642
all 5643
all 5644
* 2292 5
s 5646
= 224 5647
imp 5648 89
all 5649
imp 5650 89
* 1 5647
+ 5652 127
= 17 5653
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
imp 5651 5658
imp 5659 89
imp 5660 89
imp 5645 5661
imp 5662 89
imp 5663 89
imp 373 5664
imp 5665 89
imp 5666 89
imp 356 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
= 419 5647
imp 5676 89
all 5677
imp 5678 89
+ 5652 112
= 17 5680
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 5679 5685
imp 5686 89
imp 5687 89
imp 5645 5688
imp 5689 89
imp 5690 89
imp 373 5691
imp 5692 89
imp 5693 89
imp 356 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 104
imp 5675 5703
all 5704
all 5705
s 3960
= 375 5707
imp 5708 89
all 5709
imp 5710 89
imp 5711 414
all 5712
all 5713
all 5714
* 2331 5
s 5716
= 224 5717
imp 5718 89
all 5719
imp 5720 89
* 1 5717
+ 5722 127
= 17 5723
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 5721 5728
imp 5729 89
imp 5730 89
imp 5715 5731
imp 5732 89
imp 5733 89
imp 373 5734
imp 5735 89
imp 5736 89
imp 356 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
= 419 5717
imp 5746 89
all 5747
imp 5748 89
+ 5722 112
= 17 5750
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
imp 5749 5755
imp 5756 89
imp 5757 89
imp 5715 5758
imp 5759 89
imp 5760 89
imp 373 5761
imp 5762 89
imp 5763 89
imp 356 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 104
imp 5745 5773
all 5774
all 5775
imp 5776 89
imp 5706 5777
mp 5706 1821 1821
intro 5779
intro 5780
mp 5778 1821 5781
intro 5782
dne 5783
spec 5705 112 5784
spec 5637 5 5785
mp 5580 5786 1821
mp 2414 5787 1821
refl 112
law 5789
subst 5553 112 5 5788 5790
= 25 18
= 1 112
= 1370 2425
imp 5794 89
all 5795
imp 5796 89
+ 2430 225
= 17 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
imp 5797 5803
imp 5804 89
imp 5805 89
imp 2423 5806
imp 5807 89
imp 5808 89
imp 373 5809
imp 5810 89
imp 5811 89
imp 356 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
= 1923 5499
imp 5821 89
all 5822
imp 5823 89
+ 5504 731
= 17 5825
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
imp 5824 5830
imp 5831 89
imp 5832 89
imp 5497 5833
imp 5834 89
imp 5835 89
imp 373 5836
imp 5837 89
imp 5838 89
imp 356 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
= 112 1
imp 5527 5848
imp 5847 5849
mp 5776 1821 1821
intro 5851
intro 5852
mp 5778 1821 5853
intro 5854
dne 5855
spec 5775 17 5856
spec 5850 1 5857
mp 5820 5858 1821
mp 2453 5859 1821
refl 17
law 5861
subst 5793 17 1 5860 5862
refl 8
law 5864
subst 5792 1 17 5863 5865
subst 5552 5 112 5791 5866
subst 5546 8 127 5550 5867
subst 5545 2031 127 5868 1821
intro 5869
mp 5412 1821 1821
intro 5871
intro 5872
mp 5414 1821 5873
intro 5874
dne 5875
mp 5412 5870 5876
intro 5877
mp 2453 1821 1821
intro 5879
intro 5880
mp 5414 1821 5881
intro 5882
dne 5883
mp 2453 5878 5884
intro 5885
mp 5415 1821 1821
intro 5887
intro 5888
mp 5417 1821 5889
intro 5890
dne 5891
mp 5415 5886 5892
intro 5893
mp 2414 1821 1821
intro 5895
intro 5896
mp 5417 1821 5897
intro 5898
dne 5899
mp 2414 5894 5900
intro 5901
mp 5418 5902 1821
mp 5544 1821 5903
intro 5904
gen 5905
mp 5420 1821 5906
intro 5907
dne 5908
mp 5543 1821 5909
intro 5910
gen 5911
mp 5423 5542 5912
intro 5913
dne 5914
intro 5915
mp 5384 1821 1821
intro 5917
intro 5918
mp 5386 1821 5919
intro 5920
dne 5921
mp 5384 5916 5922
intro 5923
mp 4126 1821 1821
intro 5925
intro 5926
mp 5386 1821 5927
intro 5928
dne 5929
mp 4126 5924 5930
intro 5931
mp 5387 1821 1821
intro 5933
intro 5934
mp 5389 1821 5935
intro 5936
dne 5937
mp 5387 5932 5938
intro 5939
mp 2869 1821 1821
intro 5941
intro 5942
mp 5389 1821 5943
intro 5944
dne 5945
mp 2869 5940 5946
intro 5947
mp 5390 5948 1821
mp 5411 1821 5949
intro 5950
gen 5951
mp 5392 1821 5952
intro 5953
dne 5954
mp 37 1821 5955
intro 5956
gen 5957
mp 5395 5410 5958
intro 5959
dne 5960
intro 5961
intro 5962
gen 5963
gen 5964
mp 5312 5383 5965
intro 5966
intro 5967
gen 5968
mp 5317 5376 5969
mp 1272 5281 5970
intro 5971
imp 5395 89
imp 2330 5413
imp 5974 89
imp 5975 89
imp 4220 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
* 226 17
s 5985
= 7 5986
imp 5987 89
all 5988
imp 5989 89
* 1 5986
+ 5991 5
= 112 5992
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
imp 5990 5997
imp 5998 89
imp 5999 89
all 6000
= 225 285
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
imp 283 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
all 6011
spec 513 5 1821
spec 6012 1 6013
spec 511 112 6014
= 225 8
imp 6016 89
imp 2453 6017
imp 6018 89
imp 6019 89
imp 2414 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
* 1122 112
s 6029
= 7 6030
imp 6031 89
all 6032
imp 6033 89
* 1 6030
+ 6035 5
= 127 6036
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 6034 6041
imp 6042 89
imp 6043 89
all 6044
imp 891 89
all 6046
imp 6047 89
= 731 285
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
imp 283 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
all 6058
spec 513 17 1821
spec 6059 5 6060
spec 6048 223 6061
= 731 8
imp 6063 89
imp 5527 6064
imp 6065 89
imp 6066 89
imp 5488 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
= 225 25
imp 6076 89
imp 2453 6077
imp 6078 89
imp 6079 89
imp 3052 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
spec 6073 5 1821
spec 6083 1 1821
= 225 349
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 347 6092
imp 6093 89
= 225 366
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 364 6099
imp 6100 89
= 834 314
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
imp 312 6106
imp 6107 89
= 834 387
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 385 6113
imp 6114 89
= 834 405
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
imp 403 6120
imp 6121 89
imp 6115 6122
imp 6108 6123
imp 2218 6124
all 6125
all 6126
all 6127
= 225 5120
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 5119 6133
imp 6134 89
imp 6135 89
imp 6128 6136
imp 6137 89
imp 6138 89
imp 6101 6139
imp 6140 89
imp 6141 89
imp 6094 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
spec 4218 112 1821
* 51 112
s 6149
= 341 6150
imp 6151 89
all 6152
imp 6153 89
* 1 6150
+ 6155 0
= 127 6156
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
imp 6154 6161
imp 6162 89
* 357 112
s 6164
= 358 6165
imp 6166 89
all 6167
imp 6168 89
* 1 6165
+ 6170 51
= 127 6171
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
imp 6169 6176
imp 6177 89
* 246 731
s 6179
= 169 6180
imp 6181 89
all 6182
imp 6183 89
* 1 6180
+ 6185 17
= 738 6186
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
imp 6184 6191
imp 6192 89
* 374 731
s 6194
= 7 6195
imp 6196 89
all 6197
imp 6198 89
* 1 6195
+ 6200 5
= 738 6201
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 6199 6206
imp 6207 89
* 397 731
s 6209
= 396 6210
imp 6211 89
all 6212
imp 6213 89
* 1 6210
+ 6215 18
= 738 6216
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 6214 6221
imp 6222 89
imp 6208 6223
imp 6193 6224
imp 1077 6225
all 6226
all 6227
all 6228
* 1082 112
s 6230
= 169 6231
imp 6232 89
all 6233
imp 6234 89
* 1 6231
+ 6236 17
= 127 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 6235 6242
imp 6243 89
imp 6244 89
imp 6229 6245
imp 6246 89
imp 6247 89
imp 6178 6248
imp 6249 89
imp 6250 89
imp 6163 6251
imp 6252 89
spec 6145 17 1821
mp 6163 1821 1821
mp 6178 1821 1821
= 4996 2897
imp 6257 89
all 6258
imp 6259 89
* 223 738
s 6261
= 419 6262
imp 6263 89
all 6264
imp 6265 89
* 1 6262
+ 6267 112
= 834 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 6266 6273
imp 6274 89
* 911 738
s 6276
= 7 6277
imp 6278 89
all 6279
imp 6280 89
* 1 6277
+ 6282 5
= 834 6283
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 6281 6288
imp 6289 89
s 135
+ 6291 1
* 1043 738
s 6293
= 6292 6294
imp 6295 89
all 6296
imp 6297 89
* 1 6294
+ 6299 135
= 834 6300
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
imp 6298 6305
imp 6306 89
imp 6290 6307
imp 6275 6308
imp 6260 6309
= 5007 2331
imp 6311 89
all 6312
imp 6313 89
* 226 834
s 6315
= 169 6316
imp 6317 89
all 6318
imp 6319 89
* 1 6316
+ 6321 17
= 867 6322
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 6320 6327
imp 6328 89
* 993 834
s 6330
= 7 6331
imp 6332 89
all 6333
imp 6334 89
* 1 6331
+ 6336 5
= 867 6337
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
imp 6335 6342
imp 6343 89
* 994 834
s 6345
= 396 6346
imp 6347 89
all 6348
imp 6349 89
* 1 6346
+ 6351 18
= 867 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 6350 6357
imp 6358 89
imp 6344 6359
imp 6329 6360
imp 6314 6361
all 6362
* 246 867
s 6364
= 169 6365
imp 6366 89
all 6367
imp 6368 89
* 1 6365
+ 6370 17
= 1720 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6369 6376
imp 6377 89
* 374 867
s 6379
= 7 6380
imp 6381 89
all 6382
imp 6383 89
* 1 6380
+ 6385 5
= 1720 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 6384 6391
imp 6392 89
* 397 867
s 6394
= 396 6395
imp 6396 89
all 6397
imp 6398 89
* 1 6395
+ 6400 18
= 1720 6401
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
imp 6399 6406
imp 6407 89
imp 6393 6408
imp 6378 6409
imp 2458 6410
all 6411
all 6412
spec 6413 17 1821
spec 6363 5 6414
spec 6310 1 6415
+ 867 1
= 6417 1425
imp 6418 89
all 6419
imp 6420 89
= 4996 1720
imp 6422 89
all 6423
imp 6424 89
+ 1720 1
= 6426 5
imp 6427 89
all 6428
imp 6429 89
imp 6430 5004
imp 6425 6431
spec 5018 834 5020
spec 6432 981 6433
mp 1077 6434 1821
+ 1113 1
= 6436 1425
imp 6437 89
all 6438
imp 6439 89
= 6417 1113
imp 6441 89
all 6442
imp 6443 89
= 6426 2176
imp 6445 89
all 6446
imp 6447 89
+ 2176 1
= 6449 5
imp 6450 89
all 6451
imp 6452 89
imp 6453 6430
imp 6448 6454
+ 1473 1
= 6456 17
imp 6457 89
all 6458
imp 6459 89
= 6456 5
imp 6461 89
all 6462
imp 6463 89
imp 108 6464
imp 6460 6465
all 6466
spec 125 834 1821
spec 6467 980 6468
spec 6455 981 6469
spec 102 834 1821
mp 6444 6470 6471
= 6436 1113
imp 6473 89
all 6474
imp 6475 89
= 6449 2176
imp 6477 89
all 6478
imp 6479 89
imp 6453 6453
imp 6480 6481
+ 2292 1
= 6483 17
imp 6484 89
all 6485
imp 6486 89
= 6483 5
imp 6488 89
all 6489
imp 6490 89
imp 108 6491
imp 6487 6492
all 6493
spec 125 980 1821
spec 6494 980 6495
spec 6482 981 6496
spec 92 980 1821
mp 6476 6497 6498
spec 102 980 1821
mp 6440 6499 6500
mp 6440 6472 6501
mp 6421 6435 6502
mp 1429 6416 6503
mp 6193 6504 1821
mp 6208 6505 1821
intro 6506
intro 6507
intro 6508
gen 6509
gen 6510
gen 6511
mp 6229 1821 6512
mp 6244 6513 1821
intro 6514
mp 6247 6256 6515
intro 6516
mp 6250 6255 6517
intro 6518
mp 6253 6254 6519
intro 6520
mp 6147 6148 6521
intro 6522
mp 4220 1821 6523
imp 2180 6124
all 6525
all 6526
all 6527
= 169 2186
imp 6529 89
all 6530
imp 6531 89
+ 2191 17
= 225 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 6532 6538
imp 6539 89
imp 6540 89
imp 6528 6541
imp 6542 89
imp 6543 89
imp 6101 6544
imp 6545 89
imp 6546 89
imp 6094 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
spec 2328 112 1821
imp 1117 6225
all 6554
all 6555
all 6556
imp 6557 6044
imp 6558 89
imp 6559 89
imp 6178 6560
imp 6561 89
imp 6562 89
imp 6163 6563
imp 6564 89
spec 6550 17 1821
= 4996 2176
imp 6567 89
all 6568
imp 6569 89
imp 6453 5004
imp 6570 6571
spec 5018 980 5020
spec 6572 981 6573
mp 1117 6574 1821
mp 6440 6575 6500
mp 1429 6416 6576
mp 6193 6577 1821
mp 6208 6578 1821
intro 6579
intro 6580
intro 6581
gen 6582
gen 6583
gen 6584
mp 6557 1821 6585
mp 6043 6586 1821
intro 6587
mp 6559 6256 6588
intro 6589
mp 6562 6255 6590
intro 6591
mp 6565 6566 6592
intro 6593
mp 6552 6553 6594
intro 6595
mp 2330 1821 6596
* 1434 112
s 6598
= 396 6599
imp 6600 89
all 6601
imp 6602 89
* 1 6599
+ 6604 18
= 127 6605
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 6603 6610
imp 6611 89
= 1370 6599
imp 6613 89
all 6614
imp 6615 89
+ 6604 225
= 127 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6616 6622
imp 6623 89
* 2906 127
s 6625
= 1923 6626
imp 6627 89
all 6628
imp 6629 89
* 1 6626
+ 6631 731
= 225 6632
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
imp 6630 6637
imp 6638 89
= 7 6626
imp 6640 89
all 6641
imp 6642 89
+ 6631 5
= 225 6644
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 6643 6649
imp 6650 89
= 225 1
imp 6651 6652
imp 6639 6653
* 2343 225
s 6655
= 169 6656
imp 6657 89
all 6658
imp 6659 89
* 1 6656
+ 6661 17
= 731 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 6660 6667
imp 6668 89
= 7 6656
imp 6670 89
all 6671
imp 6672 89
+ 6661 5
= 731 6674
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
imp 6673 6679
imp 6680 89
imp 6681 104
imp 6669 6682
all 6683
= 7 6180
imp 6685 89
all 6686
imp 6687 89
+ 6185 5
= 738 6689
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
imp 6688 6694
imp 6695 89
imp 6696 104
imp 6193 6697
all 6698
all 6699
= 834 326
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
imp 325 6705
imp 6706 89
imp 6707 104
imp 6108 6708
all 6709
all 6710
all 6711
spec 339 112 1821
spec 6712 17 6713
spec 6700 993 6714
spec 6684 127 6715
spec 6654 8 6716
mp 6624 6717 1821
+ 1122 1
= 6719 1122
imp 6720 89
all 6721
imp 6722 89
+ 1034 1
= 6724 1034
imp 6725 89
all 6726
imp 6727 89
* 902 127
s 6729
= 419 6730
imp 6731 89
all 6732
imp 6733 89
* 1 6730
+ 6735 112
= 225 6736
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
imp 6734 6741
imp 6742 89
* 1034 127
s 6744
= 7 6745
imp 6746 89
all 6747
imp 6748 89
* 1 6745
+ 6750 5
= 225 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 6749 6756
imp 6757 89
= 6292 6626
imp 6759 89
all 6760
imp 6761 89
+ 6631 135
= 225 6763
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
imp 6762 6768
imp 6769 89
imp 6758 6770
imp 6743 6771
imp 6728 6772
+ 981 1
= 6774 981
imp 6775 89
all 6776
imp 6777 89
* 980 225
s 6779
= 169 6780
imp 6781 89
all 6782
imp 6783 89
* 1 6780
+ 6785 17
= 731 6786
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
imp 6784 6791
imp 6792 89
* 981 225
s 6794
= 7 6795
imp 6796 89
all 6797
imp 6798 89
* 1 6795
+ 6800 5
= 731 6801
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 6799 6806
imp 6807 89
= 396 6656
imp 6809 89
all 6810
imp 6811 89
+ 6661 18
= 731 6813
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
imp 6812 6818
imp 6819 89
imp 6808 6820
imp 6793 6821
imp 6778 6822
all 6823
imp 1429 6225
all 6825
all 6826
spec 6827 225 1821
spec 6824 5 6828
spec 6773 1 6829
spec 92 993 1821
mp 6723 6830 6831
mp 6244 6832 1821
mp 6043 6833 1821
mp 6612 6718 6834
mp 5412 6597 6835
intro 6836
mp 5975 6524 6837
intro 6838
mp 5978 6087 6839
intro 6840
mp 6085 6086 6841
intro 6842
mp 6075 1821 6843
intro 6844
gen 6845
mp 6045 6062 6846
intro 6847
dne 6848
mp 6028 1821 6849
intro 6850
gen 6851
mp 6001 6015 6852
intro 6853
dne 6854
intro 6855
mp 1058 1821 1821
intro 6857
intro 6858
mp 1060 1821 6859
intro 6860
dne 6861
mp 1058 6856 6862
intro 6863
mp 1042 1821 1821
intro 6865
intro 6866
mp 1060 1821 6867
intro 6868
dne 6869
mp 1042 6864 6870
intro 6871
mp 1061 1821 1821
intro 6873
intro 6874
mp 1063 1821 6875
intro 6876
dne 6877
mp 1061 6872 6878
intro 6879
mp 373 1821 1821
intro 6881
intro 6882
mp 1063 1821 6883
intro 6884
dne 6885
mp 373 6880 6886
intro 6887
mp 1064 1821 1821
intro 6889
intro 6890
mp 1066 1821 6891
intro 6892
dne 6893
mp 1064 6888 6894
intro 6895
mp 356 1821 1821
intro 6897
intro 6898
mp 1066 1821 6899
intro 6900
dne 6901
mp 356 6896 6902
intro 6903
mp 1067 6904 1821
mp 5984 1821 6905
intro 6906
gen 6907
mp 1069 1821 6908
intro 6909
dne 6910
mp 5973 1821 6911
intro 6912
gen 6913
mp 1072 1821 6914
intro 6915
dne 6916
intro 6917
gen 6918
gen 6919
mp 1168 5972 6920
intro 6921
= 5181 1436
imp 6923 89
all 6924
imp 6925 89
+ 1441 2694
= 17 6927
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 6926 6932
imp 6933 89
imp 6934 89
imp 1433 6935
imp 6936 89
imp 6937 89
imp 373 6938
imp 6939 89
imp 6940 89
imp 356 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
imp 2537 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
+ 3307 1
= 6956 2908
imp 6957 89
all 6958
imp 6959 89
+ 2913 3168
= 17 6961
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
imp 6960 6966
imp 6967 89
imp 6968 89
imp 2905 6969
imp 6970 89
imp 6971 89
imp 373 6972
imp 6973 89
imp 6974 89
imp 356 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
imp 5142 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
+ 112 738
s 6990
+ 6991 1
= 6992 2345
imp 6993 89
all 6994
imp 6995 89
+ 2350 6990
= 17 6997
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
imp 6996 7002
imp 7003 89
imp 7004 89
imp 2339 7005
imp 7006 89
imp 7007 89
imp 373 7008
imp 7009 89
imp 7010 89
imp 356 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
imp 5237 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
spec 7023 1 1821
= 127 349
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
imp 347 7031
imp 7032 89
= 127 366
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 364 7038
imp 7039 89
= 738 314
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
imp 312 7045
imp 7046 89
= 738 387
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 385 7052
imp 7053 89
= 738 405
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
imp 403 7059
imp 7060 89
imp 7054 7061
imp 7047 7062
imp 1077 7063
all 7064
all 7065
all 7066
= 169 1084
imp 7068 89
all 7069
imp 7070 89
+ 1089 17
= 127 7072
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
imp 7071 7077
imp 7078 89
imp 7079 89
imp 7067 7080
imp 7081 89
imp 7082 89
imp 7040 7083
imp 7084 89
imp 7085 89
imp 7033 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
spec 5140 17 1821
* 51 17
s 7093
= 341 7094
imp 7095 89
all 7096
imp 7097 89
* 1 7094
+ 7099 0
= 112 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7098 7105
imp 7106 89
* 357 17
s 7108
= 358 7109
imp 7110 89
all 7111
imp 7112 89
* 1 7109
+ 7114 51
= 112 7115
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 7113 7120
imp 7121 89
= 169 618
imp 7123 89
all 7124
imp 7125 89
* 1 618
+ 7127 17
= 731 7128
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
imp 7126 7133
imp 7134 89
* 374 225
s 7136
= 7 7137
imp 7138 89
all 7139
imp 7140 89
* 1 7137
+ 7142 5
= 731 7143
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 7141 7148
imp 7149 89
* 397 225
s 7151
= 396 7152
imp 7153 89
all 7154
imp 7155 89
* 1 7152
+ 7157 18
= 731 7158
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
imp 7156 7163
imp 7164 89
imp 7150 7165
imp 7135 7166
imp 945 7167
all 7168
all 7169
all 7170
imp 7171 6000
imp 7172 89
imp 7173 89
imp 7122 7174
imp 7175 89
imp 7176 89
imp 7107 7177
imp 7178 89
spec 7089 5 1821
mp 7107 1821 1821
mp 7122 1821 1821
= 4996 1113
imp 7183 89
all 7184
imp 7185 89
* 223 731
s 7187
= 419 7188
imp 7189 89
all 7190
imp 7191 89
* 1 7188
+ 7193 112
= 738 7194
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
imp 7192 7199
imp 7200 89
* 911 731
s 7202
= 7 7203
imp 7204 89
all 7205
imp 7206 89
* 1 7203
+ 7208 5
= 738 7209
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
imp 7207 7214
imp 7215 89
* 1043 731
s 7217
= 6292 7218
imp 7219 89
all 7220
imp 7221 89
* 1 7218
+ 7223 135
= 738 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 7222 7229
imp 7230 89
imp 7216 7231
imp 7201 7232
imp 7186 7233
= 5007 2176
imp 7235 89
all 7236
imp 7237 89
* 226 738
s 7239
= 169 7240
imp 7241 89
all 7242
imp 7243 89
* 1 7240
+ 7245 17
= 834 7246
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
imp 7244 7251
imp 7252 89
* 993 738
s 7254
= 7 7255
imp 7256 89
all 7257
imp 7258 89
* 1 7255
+ 7260 5
= 834 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 7259 7266
imp 7267 89
* 994 738
s 7269
= 396 7270
imp 7271 89
all 7272
imp 7273 89
* 1 7270
+ 7275 18
= 834 7276
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 7274 7281
imp 7282 89
imp 7268 7283
imp 7253 7284
imp 7238 7285
all 7286
* 246 834
s 7288
= 169 7289
imp 7290 89
all 7291
imp 7292 89
* 1 7289
+ 7294 17
= 867 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
imp 7293 7300
imp 7301 89
* 374 834
s 7303
= 7 7304
imp 7305 89
all 7306
imp 7307 89
* 1 7304
+ 7309 5
= 867 7310
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
imp 7308 7315
imp 7316 89
* 397 834
s 7318
= 396 7319
imp 7320 89
all 7321
imp 7322 89
* 1 7319
+ 7324 18
= 867 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 7323 7330
imp 7331 89
imp 7317 7332
imp 7302 7333
imp 2296 7334
all 7335
all 7336
spec 7337 17 1821
spec 7287 5 7338
spec 7234 1 7339
= 3266 980
imp 7341 89
all 7342
imp 7343 89
= 4996 867
imp 7345 89
all 7346
imp 7347 89
= 6417 5
imp 7349 89
all 7350
imp 7351 89
imp 7352 5004
imp 7348 7353
spec 5018 738 5020
spec 7354 902 7355
mp 945 7356 1821
spec 102 738 1821
mp 7344 7357 7358
mp 1203 7340 7359
mp 7135 7360 1821
mp 7150 7361 1821
intro 7362
intro 7363
intro 7364
gen 7365
gen 7366
gen 7367
mp 7171 1821 7368
mp 5999 7369 1821
intro 7370
mp 7173 7182 7371
intro 7372
mp 7176 7181 7373
intro 7374
mp 7179 7180 7375
intro 7376
mp 7091 7092 7377
intro 7378
mp 5142 1821 7379
= 169 1425
imp 7381 89
all 7382
imp 7383 89
imp 747 292
imp 7384 7385
all 7386
all 7387
imp 7388 89
imp 6968 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
all 7395
= 169 2897
imp 7397 89
all 7398
imp 7399 89
imp 7400 844
all 7401
all 7402
imp 7403 89
imp 3006 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 876 292
imp 827 7413
all 7414
all 7415
imp 7416 89
imp 823 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
all 7425
= 1720 836
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
imp 833 7431
imp 7432 89
imp 7433 292
imp 827 7434
all 7435
all 7436
imp 7437 89
imp 823 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
all 7446
all 7447
spec 859 17 1821
spec 7448 5 7449
spec 7426 911 7450
spec 7412 5551 7451
s 3176
+ 7453 1
= 7454 2345
imp 7455 89
all 7456
imp 7457 89
+ 2350 3176
= 17 7459
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 7458 7464
imp 7465 89
imp 7466 89
imp 2339 7467
imp 7468 89
imp 7469 89
imp 373 7470
imp 7471 89
imp 7472 89
imp 356 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
+ 225 834
s 7482
+ 7483 1
= 7484 2465
imp 7485 89
all 7486
imp 7487 89
+ 2470 7482
= 17 7489
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
imp 7488 7494
imp 7495 89
imp 7496 89
imp 2462 7497
imp 7498 89
imp 7499 89
imp 373 7500
imp 7501 89
imp 7502 89
imp 356 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
= 112 349
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 347 7516
imp 7517 89
= 112 366
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 364 7523
imp 7524 89
= 731 314
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
imp 312 7530
imp 7531 89
= 731 387
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
imp 385 7537
imp 7538 89
= 731 405
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 403 7544
imp 7545 89
imp 7539 7546
imp 7532 7547
imp 2335 7548
all 7549
all 7550
all 7551
= 112 7459
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 7458 7557
imp 7558 89
imp 7559 89
imp 7552 7560
imp 7561 89
imp 7562 89
imp 7525 7563
imp 7564 89
imp 7565 89
imp 7518 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
spec 7509 5 1821
spec 7569 1 1821
* 51 127
s 7574
= 341 7575
imp 7576 89
all 7577
imp 7578 89
* 1 7575
+ 7580 0
= 225 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7579 7586
imp 7587 89
= 341 1034
imp 7589 89
all 7590
imp 7591 89
= 341 981
imp 7593 89
all 7594
imp 7595 89
* 51 225
s 7597
= 7 7598
imp 7599 89
all 7600
imp 7601 89
* 1 7598
+ 7603 5
= 731 7604
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
imp 7602 7609
imp 7610 89
= 7 7094
imp 7612 89
all 7613
imp 7614 89
+ 7099 5
= 112 7616
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
imp 7615 7621
imp 7622 89
imp 7611 7623
imp 7596 7624
spec 7387 0 1821
spec 7625 0 7626
spec 490 1082 1821
mp 7592 7627 7628
mp 7588 7629 1821
mp 356 1821 7630
* 357 127
s 7632
= 358 7633
imp 7634 89
all 7635
imp 7636 89
* 1 7633
+ 7638 51
= 225 7639
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
imp 7637 7644
imp 7645 89
= 358 1034
imp 7647 89
all 7648
imp 7649 89
= 358 981
imp 7651 89
all 7652
imp 7653 89
* 357 225
s 7655
= 7 7656
imp 7657 89
all 7658
imp 7659 89
* 1 7656
+ 7661 5
= 731 7662
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 7660 7667
imp 7668 89
= 7 7109
imp 7670 89
all 7671
imp 7672 89
+ 7114 5
= 112 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 7673 7679
imp 7680 89
imp 7669 7681
imp 7654 7682
spec 7387 51 1821
spec 7683 51 7684
= 341 902
imp 7686 89
all 7687
imp 7688 89
= 358 6
imp 7690 89
all 7691
imp 7692 89
imp 522 7693
spec 175 51 1821
spec 7694 1082 7695
spec 490 731 1821
mp 7689 7696 7697
mp 7650 7685 7698
mp 7646 7699 1821
mp 373 1821 7700
= 17 867
imp 7702 89
* 397 738
s 7704
= 396 7705
imp 7706 89
all 7707
imp 7708 89
* 1 7705
+ 7710 18
= 834 7711
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
imp 7709 7716
imp 7717 89
+ 397 1
= 7719 2897
imp 7720 89
all 7721
imp 7722 89
+ 1043 1
= 7724 2331
imp 7725 89
all 7726
imp 7727 89
* 1043 834
s 7729
= 7 7730
imp 7731 89
all 7732
imp 7733 89
* 1 7730
+ 7735 5
= 867 7736
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
imp 7734 7741
imp 7742 89
* 1043 225
s 7744
= 7 7745
imp 7746 89
all 7747
imp 7748 89
* 1 7745
+ 7750 5
= 731 7751
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
imp 7749 7756
imp 7757 89
imp 7743 7758
imp 7728 7759
= 169 2454
imp 7761 89
all 7762
imp 7763 89
* 168 867
s 7765
= 7 7766
imp 7767 89
all 7768
imp 7769 89
* 1 7766
+ 7771 5
= 1720 7772
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
imp 7770 7777
imp 7778 89
imp 7779 747
imp 7764 7780
all 7781
spec 7782 5019 1821
spec 7760 8 7783
= 7724 6
imp 7785 89
all 7786
imp 7787 89
imp 5004 7788
spec 175 5019 1821
spec 7789 1113 7790
mp 2180 7791 1821
mp 7723 7784 7792
* 374 738
s 7794
= 7 7795
imp 7796 89
all 7797
imp 7798 89
* 1 7795
+ 7800 5
= 834 7801
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
imp 7799 7806
imp 7807 89
* 246 738
s 7809
= 169 7810
imp 7811 89
all 7812
imp 7813 89
* 1 7810
+ 7815 17
= 834 7816
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
imp 7814 7821
imp 7822 89
= 4996 2292
imp 7824 89
all 7825
imp 7826 89
* 223 834
s 7828
= 419 7829
imp 7830 89
all 7831
imp 7832 89
* 1 7829
+ 7834 112
= 867 7835
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
imp 7833 7840
imp 7841 89
* 911 834
s 7843
= 7 7844
imp 7845 89
all 7846
imp 7847 89
* 1 7844
+ 7849 5
= 867 7850
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
imp 7848 7855
imp 7856 89
= 6292 7730
imp 7858 89
all 7859
imp 7860 89
+ 7735 135
= 867 7862
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
imp 7861 7867
imp 7868 89
imp 7857 7869
imp 7842 7870
imp 7827 7871
= 5007 2415
imp 7873 89
all 7874
imp 7875 89
* 226 867
s 7877
= 169 7878
imp 7879 89
all 7880
imp 7881 89
* 1 7878
+ 7883 17
= 1720 7884
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
imp 7882 7889
imp 7890 89
* 993 867
s 7892
= 7 7893
imp 7894 89
all 7895
imp 7896 89
* 1 7893
+ 7898 5
= 1720 7899
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
imp 7897 7904
imp 7905 89
* 994 867
s 7907
= 396 7908
imp 7909 89
all 7910
imp 7911 89
* 1 7908
+ 7913 18
= 1720 7914
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
imp 7912 7919
imp 7920 89
imp 7906 7921
imp 7891 7922
imp 7876 7923
all 7924
* 246 1720
s 7926
= 169 7927
imp 7928 89
all 7929
imp 7930 89
* 1 7927
+ 7932 17
= 1473 7933
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
imp 7931 7938
imp 7939 89
* 374 1720
s 7941
= 7 7942
imp 7943 89
all 7944
imp 7945 89
* 1 7942
+ 7947 5
= 1473 7948
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
imp 7946 7953
imp 7954 89
* 397 1720
s 7956
= 396 7957
imp 7958 89
all 7959
imp 7960 89
* 1 7957
+ 7962 18
= 1473 7963
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
imp 7961 7968
imp 7969 89
imp 7955 7970
imp 7940 7971
imp 5493 7972
all 7973
all 7974
spec 7975 17 1821
spec 7925 5 7976
spec 7872 1 7977
mp 2180 7978 1821
= 419 2897
imp 7980 89
all 7981
imp 7982 89
all 7782
s 5489
= 169 7985
imp 7986 89
all 7987
imp 7988 89
* 168 1720
s 7990
= 7 7991
imp 7992 89
all 7993
imp 7994 89
* 1 7991
+ 7996 5
= 1473 7997
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
imp 7995 8002
imp 8003 89
imp 8004 843
imp 7989 8005
all 8006
all 8007
= 224 2331
imp 8009 89
all 8010
imp 8011 89
* 223 225
s 8013
= 7 8014
imp 8015 89
all 8016
imp 8017 89
* 1 8014
+ 8019 5
= 731 8020
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 8018 8025
imp 8026 89
= 7 7829
imp 8028 89
all 8029
imp 8030 89
+ 7834 5
= 867 8032
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 8031 8037
imp 8038 89
imp 8027 8039
imp 8012 8040
imp 8008 8041
s 5707
= 169 8043
imp 8044 89
all 8045
imp 8046 89
* 168 1473
s 8048
= 7 8049
imp 8050 89
all 8051
imp 8052 89
* 1 8049
+ 8054 5
= 2376 8055
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 8053 8060
imp 8061 89
imp 8062 876
imp 8047 8063
all 8064
all 8065
imp 747 7779
imp 7764 8067
imp 8066 8068
all 8069
* 168 2376
s 8071
= 7 8072
imp 8073 89
all 8074
imp 8075 89
* 1 8072
+ 8077 5
= 2733 8078
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
imp 8076 8083
imp 8084 89
imp 8085 7779
imp 730 8086
all 8087
all 8088
imp 843 8004
imp 884 8090
imp 8089 8091
all 8092
all 8093
* 168 2733
s 8095
= 7 8096
imp 8097 89
all 8098
imp 8099 89
* 1 8096
+ 8101 5
= 3960 8102
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
imp 8100 8107
imp 8108 89
= 1473 740
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
imp 737 8114
imp 8115 89
imp 8109 8116
imp 730 8117
all 8118
all 8119
= 867 788
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
imp 786 8125
imp 8126 89
imp 8127 8062
imp 884 8128
imp 8120 8129
all 8130
all 8131
all 8132
* 168 3960
s 8134
= 7 8135
imp 8136 89
all 8137
imp 8138 89
v n15
* 1 8135
+ 8141 5
= 8140 8142
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
imp 8139 8147
imp 8148 89
imp 8149 747
imp 730 8150
all 8151
all 8152
imp 891 8085
imp 884 8154
imp 8153 8155
all 8156
all 8157
all 8158
all 8159
v n16
= 8161 869
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
imp 866 8166
imp 8167 89
imp 8168 747
imp 730 8169
all 8170
all 8171
= 3960 740
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
imp 737 8177
imp 8178 89
imp 891 8179
imp 884 8180
imp 8172 8181
all 8182
all 8183
all 8184
all 8185
all 8186
spec 900 738 1821
spec 8187 731 8188
spec 8160 127 8189
spec 8133 112 8190
spec 8094 1425 8191
spec 8070 17 8192
spec 8042 5 8193
mp 7984 8194 1821
= 419 374
imp 8196 89
all 8197
imp 8198 89
= 224 911
imp 8200 89
all 8201
imp 8202 89
= 224 5
imp 8204 89
all 8205
imp 8206 89
imp 5004 8207
imp 8203 8208
= 1370 17
imp 8210 89
all 8211
imp 8212 89
= 1370 5
imp 8214 89
all 8215
imp 8216 89
imp 108 8217
imp 8213 8218
all 8219
spec 125 168 1821
spec 8220 5019 8221
spec 8209 1425 8222
spec 102 168 1821
mp 8199 8223 8224
mp 2901 8225 1821
mp 7983 8195 8226
mp 321 8227 1821
mp 7823 7979 8228
= 4996 2331
imp 8230 89
all 8231
imp 8232 89
* 911 225
s 8234
= 7 8235
imp 8236 89
all 8237
imp 8238 89
* 1 8235
+ 8240 5
= 731 8241
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 8239 8246
imp 8247 89
imp 8248 7857
imp 8233 8249
imp 8008 8250
spec 8070 168 8192
spec 8251 1 8252
mp 7984 8253 1821
mp 2901 8254 1821
mp 394 8255 1821
mp 7808 8229 8256
mp 7718 7793 8257
intro 8258
= 419 1720
imp 8260 89
all 8261
imp 8262 89
= 4996 6
imp 8264 89
all 8265
imp 8266 89
imp 8207 8267
spec 175 168 1821
spec 8268 867 8269
= 113 1720
imp 8271 89
all 8272
imp 8273 89
imp 5848 89
imp 8275 8207
imp 780 8276
spec 210 17 1821
spec 8277 867 8278
= 419 2176
imp 8280 89
all 8281
imp 8282 89
= 224 6
imp 8284 89
all 8285
imp 8286 89
imp 8287 780
spec 545 17 1821
spec 8288 867 8289
imp 8267 8207
spec 545 168 1821
spec 8291 1113 8292
mp 2901 8293 1821
mp 8283 8290 8294
mp 8274 8279 8295
mp 7703 8296 1821
mp 8263 8270 8297
mp 2180 8259 8298
mp 412 1821 8299
intro 8300
s 2031
+ 8302 1
s 6
s 8304
* 8305 225
s 8306
= 8303 8307
imp 8308 89
all 8309
imp 8310 89
* 1 8307
+ 8312 2031
= 731 8313
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 8311 8318
imp 8319 89
subst 5793 17 867 1821 5862
+ 5 17
s 8322
+ 8323 1
s 2331
* 8325 225
s 8326
= 8324 8327
imp 8328 89
all 8329
imp 8330 89
* 1 8327
+ 8332 8322
= 731 8333
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 8331 8338
imp 8339 89
* 2176 127
s 8341
= 169 8342
imp 8343 89
all 8344
imp 8345 89
* 1 8342
+ 8347 17
= 225 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8346 8353
imp 8354 89
= 1923 8342
imp 8356 89
all 8357
imp 8358 89
+ 8347 731
= 225 8360
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
imp 8359 8365
imp 8366 89
* 2292 225
s 8368
= 2261 8369
imp 8370 89
all 8371
imp 8372 89
* 1 8369
+ 8374 738
= 731 8375
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
imp 8373 8380
imp 8381 89
= 7 8369
imp 8383 89
all 8384
imp 8385 89
+ 8374 5
= 731 8387
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
imp 8386 8392
imp 8393 89
imp 8394 5545
imp 8382 8395
* 2415 731
s 8397
= 169 8398
imp 8399 89
all 8400
imp 8401 89
* 1 8398
+ 8403 17
= 738 8404
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
imp 8402 8409
imp 8410 89
= 7 8398
imp 8412 89
all 8413
imp 8414 89
+ 8403 5
= 738 8416
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
imp 8415 8421
imp 8422 89
imp 8423 104
imp 8411 8424
all 8425
= 7 7810
imp 8427 89
all 8428
imp 8429 89
+ 7815 5
= 834 8431
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
imp 8430 8436
imp 8437 89
imp 8438 104
imp 7823 8439
all 8440
all 8441
= 867 314
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
imp 312 8447
imp 8448 89
= 867 326
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
imp 325 8454
imp 8455 89
imp 8456 104
imp 8449 8457
all 8458
all 8459
all 8460
spec 339 127 1821
spec 8461 112 8462
spec 8442 867 8463
spec 8426 225 8464
spec 8396 5 8465
* 2176 738
s 8467
= 1923 8468
imp 8469 89
all 8470
imp 8471 89
* 1 8468
+ 8473 731
= 834 8474
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
imp 8472 8479
imp 8480 89
= 6449 2897
imp 8482 89
all 8483
imp 8484 89
= 6483 2331
imp 8486 89
all 8487
imp 8488 89
* 2292 834
s 8490
= 7 8491
imp 8492 89
all 8493
imp 8494 89
* 1 8491
+ 8496 5
= 867 8497
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
imp 8495 8502
imp 8503 89
imp 8504 8394
imp 8489 8505
spec 7782 867 1821
spec 8506 225 8507
= 6483 2292
imp 8509 89
all 8510
imp 8511 89
imp 6491 6491
imp 8512 8513
+ 2415 1
= 8515 17
imp 8516 89
all 8517
imp 8518 89
= 8515 5
imp 8520 89
all 8521
imp 8522 89
imp 108 8523
imp 8519 8524
all 8525
spec 125 1113 1821
spec 8526 1113 8527
spec 8514 1425 8528
spec 92 1113 1821
mp 6480 8529 8530
spec 102 1113 1821
mp 8485 8531 8532
mp 8485 8508 8533
mp 8481 8534 1821
mp 8367 8466 8535
* 6 225
s 8537
= 419 8538
imp 8539 89
all 8540
imp 8541 89
* 1 8538
+ 8543 112
= 731 8544
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
imp 8542 8549
imp 8550 89
subst 8551 17 867 1821 1821
mp 8355 8536 8552
+ 738 5
s 8554
+ 8555 1
= 8556 8327
imp 8557 89
all 8558
imp 8559 89
+ 8332 8554
= 731 8561
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
imp 8560 8566
imp 8567 89
* 2897 127
s 8569
= 7 8570
imp 8571 89
all 8572
imp 8573 89
* 1 8570
+ 8575 5
= 225 8576
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
imp 8574 8581
imp 8582 89
= 6436 8570
imp 8584 89
all 8585
imp 8586 89
+ 8575 867
= 225 8588
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
imp 8587 8593
imp 8594 89
* 2331 225
s 8596
= 6449 8597
imp 8598 89
all 8599
imp 8600 89
* 1 8597
+ 8602 1720
= 731 8603
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
imp 8601 8608
imp 8609 89
= 7 8597
imp 8611 89
all 8612
imp 8613 89
+ 8602 5
= 731 8615
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
imp 8614 8620
imp 8621 89
= 867 1
imp 8622 8623
imp 8610 8624
* 2454 731
s 8626
= 169 8627
imp 8628 89
all 8629
imp 8630 89
* 1 8627
+ 8632 17
= 738 8633
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
imp 8631 8638
imp 8639 89
= 7 8627
imp 8641 89
all 8642
imp 8643 89
+ 8632 5
= 738 8645
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
imp 8644 8650
imp 8651 89
imp 8652 104
imp 8640 8653
all 8654
spec 8442 1113 8463
spec 8655 834 8656
spec 8625 1 8657
* 2897 738
s 8659
= 6436 8660
imp 8661 89
all 8662
imp 8663 89
* 1 8660
+ 8665 867
= 834 8666
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
imp 8664 8671
imp 8672 89
+ 2897 1
= 8674 2897
imp 8675 89
all 8676
imp 8677 89
+ 2331 1
= 8679 2331
imp 8680 89
all 8681
imp 8682 89
* 2331 834
s 8684
= 7 8685
imp 8686 89
all 8687
imp 8688 89
* 1 8685
+ 8690 5
= 867 8691
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
imp 8689 8696
imp 8697 89
imp 8698 8622
imp 8683 8699
spec 7782 1113 1821
spec 8700 834 8701
spec 92 1425 1821
mp 8678 8702 8703
mp 8673 8704 1821
mp 8595 8658 8705
* 8304 225
s 8707
= 169 8708
imp 8709 89
all 8710
imp 8711 89
* 1 8708
+ 8713 17
= 731 8714
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
imp 8712 8719
imp 8720 89
subst 8721 17 867 1821 1821
mp 8583 8706 8722
subst 8568 834 1 8723 1821
subst 8340 225 5 8553 8724
subst 8320 867 17 8321 8725
mp 412 1821 8726
intro 8727
mp 7703 8301 8728
intro 8729
dne 8730
intro 8731
intro 8732
intro 8733
gen 8734
gen 8735
gen 8736
mp 2905 1821 8737
mp 6968 8738 1821
intro 8739
mp 6971 7701 8740
intro 8741
mp 6974 7631 8742
intro 8743
mp 6977 7573 8744
intro 8745
mp 7571 7572 8746
intro 8747
intro 8748
mp 7388 1821 1821
intro 8750
intro 8751
mp 7390 1821 8752
intro 8753
dne 8754
mp 7388 8749 8755
intro 8756
mp 6968 1821 1821
intro 8758
intro 8759
mp 7390 1821 8760
intro 8761
dne 8762
mp 6968 8757 8763
intro 8764
mp 7391 8765 1821
mp 7511 1821 8766
intro 8767
gen 8768
mp 7393 1821 8769
intro 8770
dne 8771
mp 7481 1821 8772
intro 8773
gen 8774
mp 7396 7452 8775
intro 8776
dne 8777
mp 6983 7380 8778
intro 8779
mp 6986 7026 8780
intro 8781
mp 7025 1821 8782
intro 8783
gen 8784
mp 6001 6015 8785
intro 8786
dne 8787
intro 8788
mp 926 1821 1821
intro 8790
intro 8791
mp 928 1821 8792
intro 8793
dne 8794
mp 926 8789 8795
intro 8796
mp 910 1821 1821
intro 8798
intro 8799
mp 928 1821 8800
intro 8801
dne 8802
mp 910 8797 8803
intro 8804
mp 929 1821 1821
intro 8806
intro 8807
mp 931 1821 8808
intro 8809
dne 8810
mp 929 8805 8811
intro 8812
mp 931 1821 6883
intro 8814
dne 8815
mp 373 8813 8816
intro 8817
mp 932 1821 1821
intro 8819
intro 8820
mp 934 1821 8821
intro 8822
dne 8823
mp 932 8818 8824
intro 8825
mp 934 1821 6899
intro 8827
dne 8828
mp 356 8826 8829
intro 8830
mp 935 8831 1821
mp 6989 1821 8832
intro 8833
gen 8834
mp 937 1821 8835
intro 8836
dne 8837
mp 6955 1821 8838
intro 8839
gen 8840
mp 940 1821 8841
intro 8842
dne 8843
intro 8844
gen 8845
gen 8846
mp 1033 6922 8847
intro 8848
imp 8438 89
all 8850
imp 876 89
all 8852
imp 8853 89
= 1720 285
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
imp 283 8859
imp 8860 89
imp 8861 89
all 8862
imp 8863 89
all 8864
spec 513 731 1821
spec 8865 225 8866
spec 8854 5 8867
= 7 618
imp 8869 89
all 8870
imp 8871 89
+ 7127 5
= 731 8873
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
imp 8872 8878
imp 8879 89
= 169 7188
imp 8881 89
all 8882
imp 8883 89
+ 7193 17
= 738 8885
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
imp 8884 8890
imp 8891 89
= 7 7188
imp 8893 89
all 8894
imp 8895 89
+ 7193 5
= 738 8897
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
imp 8896 8902
imp 8903 89
imp 8904 104
imp 8892 8905
= 7 7240
imp 8907 89
all 8908
imp 8909 89
+ 7245 5
= 834 8911
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
imp 8910 8916
imp 8917 89
imp 8918 104
imp 7253 8919
all 8920
= 7 7289
imp 8922 89
all 8923
imp 8924 89
+ 7294 5
= 867 8926
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
imp 8925 8931
imp 8932 89
imp 8933 104
imp 7302 8934
all 8935
all 8936
= 1720 314
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
imp 312 8942
imp 8943 89
= 1720 326
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
imp 325 8949
imp 8950 89
imp 8951 104
imp 8944 8952
all 8953
all 8954
all 8955
spec 339 225 1821
spec 8956 127 8957
spec 8937 17 8958
spec 8921 1 8959
spec 8906 5 8960
= 419 127
imp 8962 89
all 8963
imp 8964 89
= 224 225
imp 8966 89
all 8967
imp 8968 89
imp 8039 8904
imp 8969 8970
imp 7779 843
imp 827 8972
all 8973
spec 8974 17 1821
spec 8971 1 8975
mp 8965 8976 1821
mp 8438 8977 1821
mp 8880 8961 8978
mp 7135 8979 1821
subst 8039 1 5 8980 1821
mp 7823 1821 8981
intro 8982
gen 8983
mp 8851 8868 8984
intro 8985
dne 8986
intro 8987
intro 8988
intro 8989
gen 8990
gen 8991
gen 8992
gen 8993
gen 8994
gen 8995
gen 8996
mp 901 8849 8997
intro 8998
imp 602 561
imp 522 9000
all 9001
+ 225 17
+ 9003 1
= 9004 5
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 9002 9009
imp 9010 89
imp 9011 89
imp 522 9012
imp 9013 89
imp 9014 89
all 9015
+ 3159 1
= 9017 5
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
imp 564 9022
imp 9023 89
imp 9024 89
imp 522 9025
imp 9026 89
imp 9027 89
all 9028
imp 9029 89
spec 574 113 1821
spec 9030 5 9031
= 169 738
imp 9033 89
all 9034
imp 9035 89
imp 9036 7413
all 9037
all 9038
imp 9039 89
imp 1180 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 843 795
imp 827 9049
all 9050
all 9051
imp 9052 89
all 9053
= 1963 5
imp 9055 89
all 9056
imp 9057 89
= 8 225
imp 9059 89
all 9060
imp 9061 89
imp 9062 561
imp 522 9063
all 9064
+ 731 1
= 9066 5
imp 9067 89
all 9068
imp 9069 89
imp 876 795
imp 9036 9071
all 9072
all 9073
imp 9074 89
all 9075
imp 9076 89
imp 9070 9077
imp 9065 9078
imp 522 9079
= 3203 5
imp 9081 89
all 9082
imp 9083 89
imp 7779 795
imp 730 9085
all 9086
all 9087
imp 9088 89
all 9089
imp 9090 89
imp 9084 9091
imp 564 9092
imp 522 9093
all 9094
= 3266 5
imp 9096 89
all 9097
imp 9098 89
imp 8116 795
imp 730 9100
all 9101
all 9102
imp 9103 89
all 9104
imp 9105 89
imp 9099 9106
imp 564 9107
imp 522 9108
all 9109
all 9110
spec 808 127 1821
spec 9111 112 9112
spec 9095 17 9113
spec 9080 1 9114
mp 522 9115 1821
mp 9002 9116 1821
= 1963 9003
imp 9118 89
all 9119
imp 9120 89
= 9066 3159
imp 9122 89
all 9123
imp 9124 89
imp 9021 9070
imp 9125 9126
= 3203 17
imp 9128 89
all 9129
imp 9130 89
imp 108 9084
imp 9131 9132
all 9133
+ 127 5
spec 125 127 1821
spec 9134 9135 9136
spec 9127 1 9137
= 9135 9135
spec 9119 5 1821
refl 9135
law 9141
mp 9139 9140 9142
intro 9143
mp 9121 9138 9144
mp 9008 9145 1821
mp 9058 9117 9146
= 169 834
imp 9148 89
all 9149
imp 9150 89
imp 7779 292
imp 9151 9152
all 9153
all 9154
imp 9155 89
imp 1382 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
* 226 112
s 9165
= 224 9166
imp 9167 89
all 9168
imp 9169 89
* 1 9166
+ 9171 127
= 5 9172
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
imp 9170 9177
imp 9178 89
= 7 615
imp 9180 89
all 9181
imp 9182 89
* 1 615
+ 9184 5
= 127 9185
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
imp 9183 9190
imp 9191 89
= 112 9185
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
imp 9183 9197
imp 9198 89
imp 9192 9199
imp 9036 9200
all 9201
all 9202
imp 9203 89
imp 9179 9204
imp 9205 89
imp 9206 89
all 9207
imp 9062 650
imp 522 9209
all 9210
= 8 731
imp 9212 89
all 9213
imp 9214 89
imp 9215 716
imp 522 9216
all 9217
* 1082 127
s 9219
= 169 9220
imp 9221 89
all 9222
imp 9223 89
* 1 9220
+ 9225 17
= 5 9226
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
imp 9224 9231
imp 9232 89
= 225 740
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
imp 737 9238
imp 9239 89
imp 9240 754
imp 9151 9241
all 9242
all 9243
imp 9244 89
imp 9233 9245
imp 9246 89
imp 9247 89
all 9248
imp 9249 89
imp 557 9250
imp 9218 9251
imp 712 9252
imp 557 606
imp 522 9254
all 9255
= 5 7128
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
imp 7126 9261
imp 9262 89
= 731 836
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 833 9268
imp 9269 89
= 112 836
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
imp 833 9275
imp 9276 89
imp 9270 9277
imp 730 9278
all 9279
all 9280
imp 9281 89
imp 9263 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 602 9287
imp 9256 9288
imp 598 9289
all 9290
spec 770 1 1821
spec 769 5 9292
spec 9291 112 9293
spec 9253 17 9294
mp 518 9295 1821
mp 9211 9296 1821
= 9017 17
imp 9298 89
all 9299
imp 9300 89
= 113 3159
imp 9302 89
all 9303
imp 9304 89
= 128 3164
imp 9306 89
all 9307
imp 9308 89
+ 3164 1
= 9310 5
imp 9311 89
all 9312
imp 9313 89
imp 9314 780
imp 9309 9315
= 1963 17
imp 9317 89
all 9318
imp 9319 89
imp 108 9058
imp 9320 9321
all 9322
spec 125 17 1821
spec 9323 9003 9324
spec 9316 5 9325
+ 17 225
= 9327 9003
spec 9303 225 1821
= 113 5551
spec 15 17 1821
spec 9330 225 9331
mp 9328 9329 9332
intro 9333
mp 9305 9326 9334
mp 9301 9335 1821
mp 117 9297 9336
= 169 867
imp 9338 89
all 9339
imp 9340 89
imp 8004 292
imp 9341 9342
all 9343
all 9344
imp 9345 89
imp 2237 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
spec 9352 1 1821
imp 876 9199
imp 9036 9356
all 9357
all 9358
imp 9359 89
imp 9179 9360
imp 9361 89
spec 9159 17 1821
mp 9179 1821 1821
= 419 834
imp 9365 89
all 9366
imp 9367 89
= 225 6689
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
imp 6688 9373
imp 9374 89
= 127 6689
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
imp 6688 9380
imp 9381 89
imp 9375 9382
imp 9368 9383
= 225 836
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
imp 833 9389
imp 9390 89
imp 9270 9391
imp 9341 9392
all 9393
spec 9394 5 1821
spec 9384 1 9395
mp 9036 9396 1821
= 7 6365
imp 9398 89
all 9399
imp 9400 89
+ 6370 5
= 1720 9402
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
imp 9401 9407
imp 9408 89
imp 9409 9375
imp 9368 9410
imp 8004 9270
imp 9341 9412
all 9413
spec 9414 5 1821
spec 9411 1 9415
mp 9036 9416 1821
mp 876 9417 1821
mp 9192 9397 9418
intro 9419
intro 9420
gen 9421
gen 9422
mp 9359 9364 9423
intro 9424
mp 9362 9363 9425
intro 9426
mp 9161 9355 9427
intro 9428
intro 9429
mp 9203 1821 1821
intro 9431
intro 9432
mp 9205 1821 9433
intro 9434
dne 9435
mp 9203 9430 9436
intro 9437
intro 9364
intro 9439
mp 9205 1821 9440
intro 9441
dne 9442
mp 9179 9438 9443
intro 9444
mp 9206 9445 1821
mp 9354 1821 9446
intro 9447
gen 9448
mp 9208 9337 9449
intro 9450
dne 9451
mp 9164 1821 9452
intro 9453
gen 9454
mp 9054 9147 9455
intro 9456
dne 9457
intro 9458
mp 9008 1821 1821
intro 9460
intro 9461
mp 9010 1821 9462
intro 9463
dne 9464
mp 9008 9459 9465
intro 9466
mp 9002 1821 1821
intro 9468
intro 9469
mp 9010 1821 9470
intro 9471
dne 9472
mp 9002 9467 9473
intro 9474
mp 9011 1821 1821
intro 9476
intro 9477
mp 9013 1821 9478
intro 9479
dne 9480
mp 9011 9475 9481
intro 9482
mp 522 1821 1821
intro 9484
intro 9485
mp 9013 1821 9486
intro 9487
dne 9488
mp 522 9483 9489
intro 9490
mp 9014 9491 1821
mp 9048 1821 9492
intro 9493
gen 9494
mp 9016 9032 9495
intro 9496
dne 9497
gen 9498
gen 9499
gen 9500
gen 9501
mp 860 8999 9502
intro 9503
= 169 127
imp 9505 89
all 9506
imp 9507 89
imp 843 9199
imp 9508 9509
all 9510
all 9511
imp 9512 89
all 9513
imp 9514 89
imp 557 9515
all 9516
= 25 17
imp 9518 89
all 9519
imp 9520 89
spec 9516 5 1821
spec 92 5 1821
mp 9521 9522 9523
intro 9524
= 169 223
imp 9526 89
all 9527
imp 9528 89
imp 9529 9509
all 9530
all 9531
imp 9532 89
all 9533
imp 9534 89
imp 657 9535
imp 9516 9536
all 9537
= 2 17
imp 9539 89
all 9540
imp 9541 89
= 169 0
imp 9543 89
all 9544
imp 9545 89
imp 9546 796
all 9547
all 9548
imp 9549 89
all 9550
imp 9551 89
imp 9542 9552
ind 9516
= 731 9185
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
imp 9183 9559
imp 9560 89
= 0 285
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
imp 283 9566
imp 9567 89
imp 9561 9568
imp 9546 9569
all 9570
all 9571
spec 9550 0 1821
= 169 17
imp 9574 89
all 9575
imp 9576 89
spec 181 5 1821
= 419 0
imp 9579 89
all 9580
imp 9581 89
= 419 5
imp 9583 89
all 9584
imp 9585 89
imp 97 9586
imp 9582 9587
= 224 17
imp 9589 89
all 9590
imp 9591 89
imp 108 8207
imp 9592 9593
all 9594
spec 125 6 1821
spec 9595 0 9596
spec 9588 5 9597
mp 9546 9598 1821
spec 97 5 1821
mp 9542 9599 9600
mp 9577 9578 9601
intro 9602
dne 9603
intro 9604
intro 9605
gen 9606
gen 9607
mp 9572 9573 9608
intro 9609
intro 9610
mp 9553 9554 9611
mp 557 1821 1821
= 169 226
imp 9614 89
all 9615
imp 9616 89
imp 876 754
imp 9617 9618
all 9619
all 9620
imp 9621 89
all 9622
imp 9623 89
imp 6696 89
all 9625
imp 843 89
all 9627
imp 9628 89
= 867 285
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
imp 283 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
all 9639
spec 513 225 1821
spec 9640 127 9641
spec 9629 5 9642
= 169 1082
imp 9644 89
all 9645
imp 9646 89
imp 7779 9277
imp 9647 9648
all 9649
all 9650
imp 9651 89
all 9652
imp 9653 89
= 169 8014
imp 9655 89
all 9656
imp 9657 89
+ 8019 17
= 5 9659
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
imp 9658 9664
imp 9665 89
imp 9391 9277
imp 827 9667
all 9668
all 9669
imp 9670 89
imp 9666 9671
imp 9672 89
imp 9673 89
all 9674
= 341 225
imp 9676 89
all 9677
imp 9678 89
= 59 731
imp 9680 89
all 9681
imp 9682 89
imp 9062 9683
imp 522 9684
all 9685
* 226 731
s 9687
= 169 9688
imp 9689 89
all 9690
imp 9691 89
* 1 9688
+ 9693 17
= 5 9694
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
imp 9692 9699
imp 9700 89
= 731 869
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
imp 866 9706
imp 9707 89
= 112 869
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 866 9713
imp 9714 89
imp 9708 9715
imp 9036 9716
all 9717
all 9718
imp 9719 89
imp 9701 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 9062 9725
imp 9686 9726
imp 9679 9727
= 341 731
imp 9729 89
all 9730
imp 9731 89
= 59 738
imp 9733 89
all 9734
imp 9735 89
imp 557 9736
imp 522 9737
all 9738
= 5 7816
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
imp 7814 9744
imp 9745 89
= 738 7772
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
imp 7770 9751
imp 9752 89
= 112 7772
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
imp 7770 9758
imp 9759 89
imp 9753 9760
imp 730 9761
all 9762
all 9763
imp 9764 89
imp 9746 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 9215 9770
imp 9739 9771
imp 9732 9772
all 9773
= 834 740
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
imp 737 9779
imp 9780 89
imp 9781 754
imp 730 9782
all 9783
all 9784
imp 9785 89
imp 726 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
imp 557 9791
imp 719 9792
imp 712 9793
all 9794
all 9795
spec 770 5 1821
spec 9796 112 9797
spec 9774 17 9798
spec 9728 1 9799
mp 598 9800 1821
= 8 738
imp 9802 89
all 9803
imp 9804 89
imp 9805 9683
imp 522 9806
spec 9807 1 1821
mp 522 9808 1821
= 128 731
imp 9810 89
all 9811
imp 9812 89
= 25 225
imp 9814 89
all 9815
imp 9816 89
imp 9058 108
imp 9817 9818
spec 125 1 1821
spec 124 112 9820
spec 9819 225 9821
mp 602 9822 1821
mp 9813 9823 1821
mp 9215 9809 9824
intro 9825
intro 9826
gen 9827
mp 609 9801 9828
= 3203 127
imp 9830 89
all 9831
imp 9832 89
= 25 834
imp 9834 89
all 9835
imp 9836 89
imp 9099 108
imp 9837 9838
spec 124 731 9820
spec 9839 112 9840
= 7 6262
imp 9842 89
all 9843
imp 9844 89
+ 6267 5
= 834 9846
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 9845 9851
imp 9852 89
= 8 834
imp 9854 89
all 9855
imp 9856 89
imp 9853 9857
= 8 867
imp 9859 89
all 9860
imp 9861 89
imp 876 9862
all 9863
= 8 1720
imp 9865 89
all 9866
imp 9867 89
imp 8861 9868
all 9869
all 9870
spec 775 731 1821
spec 9871 225 9872
spec 9864 17 9873
spec 9858 1 9874
mp 6696 9875 1821
mp 9805 9841 9876
mp 9833 9877 1821
mp 602 9829 9878
= 169 902
imp 9880 89
all 9881
imp 9882 89
imp 8004 9715
imp 9883 9884
all 9885
all 9886
imp 9887 89
all 9888
imp 9889 89
spec 9888 1 1821
= 5 225
imp 9892 89
= 419 738
imp 9894 89
all 9895
imp 9896 89
= 731 8926
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
imp 8925 9902
imp 9903 89
= 127 8926
imp 9905 89
all 9906
imp 9907 89
imp 9908 89
imp 8925 9909
imp 9910 89
imp 9904 9911
imp 9897 9912
= 225 7772
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
imp 7770 9918
imp 9919 89
imp 9753 9920
imp 9151 9921
all 9922
spec 9923 5 1821
spec 9913 1 9924
mp 827 9925 1821
= 7 7927
imp 9927 89
all 9928
imp 9929 89
+ 7932 5
= 1473 9931
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
imp 9930 9936
imp 9937 89
imp 9938 9904
imp 9897 9939
imp 8062 9753
imp 9151 9941
all 9942
spec 9943 5 1821
spec 9940 1 9944
mp 827 9945 1821
mp 7779 9946 1821
mp 9391 9926 9947
intro 9948
= 25 731
imp 9950 89
all 9951
imp 9952 89
imp 5357 89
imp 9954 9586
imp 121 9955
spec 210 5 1821
spec 9956 225 9957
= 419 6
imp 9959 89
all 9960
imp 9961 89
imp 9962 121
spec 545 5 1821
spec 9963 225 9964
mp 9647 9965 1821
mp 9953 9958 9966
mp 9893 9967 1821
mp 827 9949 9968
mp 9277 1821 9969
intro 9970
* 6 834
s 9972
= 169 9973
imp 9974 89
all 9975
imp 9976 89
* 1 9973
+ 9978 17
= 127 9979
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 9977 9984
imp 9985 89
subst 1871 5 225 1821 1875
* 1082 867
s 9988
= 7 9989
imp 9990 89
all 9991
imp 9992 89
* 1 9989
+ 9994 5
= 1720 9995
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
imp 9993 10000
imp 10001 89
* 902 834
s 10003
= 7 10004
imp 10005 89
all 10006
imp 10007 89
* 1 10004
+ 10009 5
= 127 10010
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
imp 10008 10015
imp 10016 89
= 224 9989
imp 10018 89
all 10019
imp 10020 89
+ 9994 127
= 1720 10022
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
imp 10021 10027
imp 10028 89
* 902 1720
s 10030
= 1370 10031
imp 10032 89
all 10033
imp 10034 89
* 1 10031
+ 10036 225
= 1473 10037
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
imp 10035 10042
imp 10043 89
= 7 10031
imp 10045 89
all 10046
imp 10047 89
+ 10036 5
= 1473 10049
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
imp 10048 10054
imp 10055 89
imp 10056 5635
imp 10044 10057
* 980 1473
s 10059
= 169 10060
imp 10061 89
all 10062
imp 10063 89
* 1 10060
+ 10065 17
= 2376 10066
imp 10067 89
all 10068
imp 10069 89
imp 10070 89
imp 10064 10071
imp 10072 89
= 7 10060
imp 10074 89
all 10075
imp 10076 89
+ 10065 5
= 2376 10078
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
imp 10077 10083
imp 10084 89
imp 10085 104
imp 10073 10086
all 10087
* 246 2376
s 10089
= 169 10090
imp 10091 89
all 10092
imp 10093 89
* 1 10090
+ 10095 17
= 2733 10096
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
imp 10094 10101
imp 10102 89
= 7 10090
imp 10104 89
all 10105
imp 10106 89
+ 10095 5
= 2733 10108
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
imp 10107 10113
imp 10114 89
imp 10115 104
imp 10103 10116
all 10117
all 10118
= 3960 314
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
imp 312 10124
imp 10125 89
= 3960 326
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
imp 325 10131
imp 10132 89
imp 10133 104
imp 10126 10134
all 10135
all 10136
all 10137
spec 339 867 1821
spec 10138 834 10139
spec 10119 225 10140
spec 10088 112 10141
spec 10058 1 10142
mp 10029 10143 1821
mp 10002 10144 1821
subst 10017 112 1 10145 1821
intro 10146
* 6 1720
s 10148
= 169 10149
imp 10150 89
all 10151
imp 10152 89
* 1 10149
+ 10154 17
= 1473 10155
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
imp 10153 10160
imp 10161 89
= 1 731
refl 225
law 10164
subst 10163 225 5 9987 10165
subst 10162 5 225 10166 1821
mp 10002 10147 10167
subst 9986 225 5 9987 10168
mp 9277 1821 10169
intro 10170
mp 9893 9971 10171
intro 10172
dne 10173
intro 10174
intro 10175
gen 10176
gen 10177
mp 9651 9891 10178
intro 10179
intro 10180
mp 9670 1821 1821
intro 10182
intro 10183
mp 9672 1821 10184
intro 10185
dne 10186
mp 9670 10181 10187
intro 10188
mp 9666 1821 1821
intro 10190
intro 10191
mp 9672 1821 10192
intro 10193
dne 10194
mp 9666 10189 10195
intro 10196
mp 9673 10197 1821
mp 9890 1821 10198
intro 10199
gen 10200
mp 9675 9879 10201
intro 10202
dne 10203
mp 9654 1821 10204
intro 10205
gen 10206
mp 9626 9643 10207
intro 10208
dne 10209
mp 9624 1821 10210
intro 10211
gen 10212
mp 9514 9613 10213
intro 10214
dne 10215
intro 10216
= 25 168
imp 10218 89
all 10219
imp 10220 89
imp 186 108
imp 10221 10222
spec 124 193 9820
spec 10223 17 10224
spec 102 1 1821
mp 102 10225 10226
mp 657 10227 1821
mp 557 10217 10228
intro 10229
intro 10230
gen 10231
mp 9538 9612 10232
mp 9517 9525 10233
intro 10234
intro 10235
intro 10236
gen 10237
gen 10238
gen 10239
gen 10240
mp 809 9504 10241
intro 10242
mp 289 1821 1821
intro 10244
intro 10245
mp 291 1821 10246
intro 10247
dne 10248
+ 5 284
= 10250 127
spec 9815 284 1821
* 5 308
+ 17 10253
= 10254 1
subst 5547 127 285 1821 5549
= 25 42
spec 15 5 1821
spec 10257 284 10258
subst 10255 285 127 10256 10259
mp 10251 10252 10260
intro 10261
mp 9817 1821 10262
intro 10263
gen 10264
mp 288 10249 10265
intro 10266
dne 10267
intro 10268
gen 10269
gen 10270
gen 10271
gen 10272
mp 776 10243 10273
intro 10274
= 7 127
imp 10276 89
all 10277
imp 10278 89
* 8538 1
* 8014 17
s 10281
= 10280 10282
imp 10283 89
all 10284
imp 10285 89
imp 10279 10286
all 10287
imp 10288 89
all 10289
imp 204 606
imp 522 10291
all 10292
* 6 731
s 10294
* 10295 1
* 6180 17
s 10297
= 10296 10298
imp 10299 89
all 10300
imp 10301 89
imp 657 10302
all 10303
imp 10304 89
all 10305
imp 10306 89
imp 10293 10307
imp 598 10308
spec 674 17 1821
spec 10309 5 10310
mp 712 10311 1821
mp 719 10312 1821
= 419 8014
imp 10314 89
all 10315
imp 10316 89
+ 8019 112
= 5 10318
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
imp 10317 10323
imp 10324 89
imp 843 9277
imp 827 10326
all 10327
all 10328
imp 10329 89
imp 10325 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
* 308 5
s 10336
* 307 225
+ 10338 17
* 10337 10339
+ 225 10340
= 10341 314
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
imp 312 10346
imp 10347 89
* 9688 112
s 10349
* 9687 738
+ 10351 127
* 10350 10352
+ 738 10353
= 10354 740
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
imp 737 10359
imp 10360 89
imp 747 10361
imp 730 10362
all 10363
all 10364
imp 10365 89
imp 10348 10366
imp 10367 89
s 293
* 278 127
+ 10370 5
* 10369 10371
+ 127 10372
spec 10333 10373 1821
= 25 307
imp 10375 89
all 10376
imp 10377 89
imp 121 9962
spec 175 5 1821
spec 10379 278 10380
= 128 307
imp 10382 89
all 10383
imp 10384 89
= 25 127
imp 10386 89
all 10387
imp 10388 89
= 113 225
imp 10390 89
all 10391
imp 10392 89
imp 9058 121
imp 10393 10394
= 128 17
imp 10396 89
all 10397
imp 10398 89
imp 108 780
imp 10399 10400
all 10401
spec 125 5 1821
spec 10402 112 10403
spec 10395 278 10404
mp 10389 10405 1821
+ 7574 1
= 10407 307
imp 10408 89
all 10409
imp 10410 89
= 128 7574
imp 10412 89
all 10413
imp 10414 89
= 1963 7597
imp 10416 89
all 10417
imp 10418 89
+ 7597 1
= 10420 5
imp 10421 89
all 10422
imp 10423 89
imp 10424 9058
imp 10419 10425
= 9066 17
imp 10427 89
all 10428
imp 10429 89
imp 108 9070
imp 10430 10431
all 10432
spec 125 112 1821
spec 10433 6149 10434
spec 10426 278 10435
= 112 6149
imp 5635 9058
spec 110 112 1821
spec 10438 6149 10439
= 1 7574
spec 56 112 1821
refl 6149
law 10443
subst 10441 6149 112 10442 10444
mp 10437 10440 10445
mp 10415 10436 10446
= 128 127
imp 10448 89
all 10449
imp 10450 89
= 341 223
imp 10452 89
all 10453
imp 10454 89
= 10420 231
imp 10456 89
all 10457
imp 10458 89
imp 9058 10459
imp 10455 10460
= 341 226
imp 10462 89
all 10463
imp 10464 89
+ 7093 1
= 10466 950
imp 10467 89
all 10468
imp 10469 89
imp 108 10470
imp 10465 10471
all 10472
= 10466 148
imp 10474 89
all 10475
imp 10476 89
imp 108 10477
imp 712 10478
all 10479
all 10480
spec 157 51 1821
spec 10481 168 10482
spec 10473 112 10483
spec 10461 112 10484
mp 4995 10485 5024
spec 92 112 1821
mp 10451 10486 10487
mp 10411 10447 10488
mp 10385 10406 10489
mp 10378 10381 10490
mp 312 1821 10491
* 1 10371
+ 10493 127
* 10494 279
+ 10495 5
= 10373 10496
spec 10343 10494 1821
s 689
* 10499 10339
+ 225 10500
* 1 10339
+ 10502 225
* 10503 308
+ 10504 17
= 10501 10505
* 8014 1
s 10507
* 8013 731
+ 10509 5
* 10508 10510
+ 731 10511
* 1 10510
+ 10513 731
* 10514 8014
+ 10515 5
= 10512 10516
all 10517
* 9688 1
s 10519
* 9687 17
+ 10521 5
* 10520 10522
+ 17 10523
* 1 10522
+ 10525 17
* 10526 9688
+ 10527 5
= 10524 10528
all 10529
all 10530
spec 687 278 1821
spec 10531 127 10532
spec 10518 5 10533
spec 10506 1 10534
mp 10497 10498 10535
intro 10536
mp 10345 10492 10537
intro 10538
mp 10348 1821 10539
* 733 1
= 10541 10353
imp 10542 89
all 10543
imp 10544 89
* 7810 1
= 10546 5
imp 10547 89
all 10548
imp 10549 89
+ 834 5
= 10551 7816
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
imp 7814 10556
imp 10557 89
imp 10550 10558
imp 7823 10559
+ 10509 112
* 10282 10561
= 169 7829
imp 10563 89
all 10564
imp 10565 89
+ 7834 17
= 867 10567
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
imp 10566 10572
imp 10573 89
* 7829 1
= 10575 5
imp 10576 89
all 10577
imp 10578 89
+ 867 5
= 10580 10567
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
imp 10566 10585
imp 10586 89
imp 10579 10587
imp 10574 10588
all 10589
* 6365 1
= 10591 5
imp 10592 89
all 10593
imp 10594 89
+ 1720 5
= 10596 6371
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
imp 6369 10601
imp 10602 89
imp 10595 10603
imp 6378 10604
all 10605
all 10606
= 1473 314
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
imp 312 10612
imp 10613 89
+ 1473 5
= 10615 314
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
imp 312 10620
imp 10621 89
imp 693 10622
imp 10614 10623
all 10624
all 10625
all 10626
spec 707 731 1821
spec 10627 225 10628
spec 10607 5 10629
spec 10590 1 10630
spec 10560 10562 10631
mp 747 10632 1821
= 10541 10350
imp 10634 89
all 10635
imp 10636 89
* 1082 738
s 10638
* 10639 127
s 10640
= 10546 10641
imp 10642 89
all 10643
imp 10644 89
* 10641 5
= 10546 10646
imp 10647 89
all 10648
imp 10649 89
imp 10645 10650
= 10575 17
imp 10652 89
all 10653
imp 10654 89
= 10575 69
imp 10656 89
all 10657
imp 10658 89
imp 10655 10659
all 10660
spec 542 8538 1821
spec 10661 10282 10662
spec 10651 10561 10663
= 7 731
imp 10665 89
all 10666
imp 10667 89
* 6 738
s 10669
* 10670 1
= 10671 10641
imp 10672 89
all 10673
imp 10674 89
imp 10668 10675
spec 10676 5 1821
mp 730 10677 1821
mp 10637 10664 10678
mp 10545 10633 10679
intro 10680
intro 10681
gen 10682
gen 10683
mp 10365 10540 10684
intro 10685
mp 10368 10374 10686
intro 10687
mp 10335 1821 10688
intro 10689
gen 10690
mp 10290 10313 10691
intro 10692
dne 10693
intro 10694
intro 10695
intro 10696
gen 10697
gen 10698
gen 10699
gen 10700
mp 771 10275 10701
intro 10702
mp 312 1821 1821
intro 10704
intro 10705
mp 320 1821 10706
intro 10707
dne 10708
mp 312 1821 10709
mp 318 1821 1821
intro 10711
intro 10712
mp 320 1821 10713
intro 10714
dne 10715
+ 731 17
= 10717 10318
imp 10718 89
all 10719
imp 10720 89
= 10507 17
imp 10722 89
all 10723
+ 9693 127
= 2340 10725
imp 10726 89
all 10727
imp 10728 89
* 8 8014
+ 10730 112
= 10717 10731
spec 10727 8 1821
* 18 9688
+ 10734 127
= 5551 10735
* 5 8014
+ 10737 112
= 1 738
refl 731
law 10740
subst 10739 731 10738 1821 10741
* 17 9688
+ 10743 127
+ 10744 1
= 10745 10735
* 9688 5
= 1 10747
refl 10507
law 10749
subst 10748 10507 17 1821 10750
subst 5793 17 10507 10751 5862
+ 10744 10747
= 10753 1
* 127 225
* 1 10755
* 5 10755
+ 3423 112
+ 10757 10758
+ 5 10759
+ 3408 10760
+ 10756 10761
+ 1 10762
= 1 10735
= 10735 1
+ 10757 3423
+ 5 10766
+ 3408 10767
+ 10756 10768
+ 1 10769
+ 10770 112
* 225 731
* 5 10772
* 17 10772
* 17 731
+ 10774 10775
+ 17 10776
+ 3420 10777
+ 10773 10778
+ 5 10779
+ 10780 127
= 10781 1
+ 10769 112
+ 1 10783
+ 10779 127
+ 5 10785
= 10786 8
= 10785 1
+ 10768 112
+ 10756 10789
+ 10778 127
+ 10773 10791
+ 10773 1
= 10792 10793
= 10791 1
+ 10767 112
+ 3408 10796
+ 10777 127
+ 3420 10798
= 10799 3433
= 10798 1
+ 10766 112
+ 5 10802
+ 10776 127
+ 17 10804
= 10805 25
+ 10776 1
+ 10775 1
+ 10774 10808
= 10807 10809
* 731 738
* 112 10811
+ 10812 5
+ 10813 1
+ 10812 8
= 10814 10815
all 10816
spec 23 10757 1821
spec 10817 3423 10818
spec 10810 112 10819
refl 10803
law 10821
subst 10806 10802 10759 10820 10822
+ 10777 1
+ 17 10807
= 10824 10825
= 159 3684
all 10827
spec 23 5 1821
spec 10828 10766 10829
spec 10826 112 10830
subst 10801 10803 10760 10823 10831
refl 10797
law 10833
subst 10800 10796 10760 10832 10834
+ 10778 1
+ 3420 10824
= 10836 10837
spec 3472 10767 3473
spec 10838 112 10839
subst 10795 10797 10761 10835 10840
refl 10790
law 10842
subst 10794 10789 10761 10841 10843
+ 10779 1
+ 10773 10836
= 10845 10846
* 17 10811
+ 10848 5
+ 10849 1
+ 10848 8
= 10850 10851
all 10852
spec 23 10756 1821
spec 10853 10768 10854
spec 10847 112 10855
subst 10788 10790 10762 10844 10856
refl 10784
law 10858
subst 10787 10783 10762 10857 10859
+ 10780 1
+ 5 10845
= 10861 10862
spec 23 1 1821
spec 22 10769 10864
spec 10863 112 10865
subst 10782 10784 10763 10860 10866
= 10735 2050
= 10734 1
+ 10755 225
+ 51 10870
* 13 10871
+ 10772 731
+ 51 10873
* 8322 10874
= 10875 1
+ 10756 3408
+ 1 10877
+ 10878 10767
+ 10773 3420
+ 5 10880
+ 10881 10777
= 10882 1
+ 10877 10767
+ 1 10884
+ 10880 10777
+ 5 10886
= 10887 8
+ 10880 1
+ 10773 3433
= 10889 10890
spec 10853 3408 10854
spec 10891 10767 10892
refl 10885
law 10894
subst 10888 10884 10769 10893 10895
+ 10881 1
+ 5 10889
= 10897 10898
spec 22 10877 10864
spec 10899 10767 10900
subst 10883 10885 10770 10896 10901
* 1 10871
* 5 10871
+ 10903 10904
* 5 10874
* 17 10874
+ 10906 10907
= 10908 1
+ 10878 10904
+ 10881 10907
= 10911 10897
= 10907 1
* 5 51
* 5 10870
+ 10914 10915
* 17 10873
+ 1891 10917
= 10918 1
+ 5 10915
+ 17 10917
= 10921 25
+ 10772 1
* 17 10923
+ 10774 70
= 10924 10925
* 112 8
+ 148 531
= 10927 10928
all 10929
spec 74 5 1821
spec 10930 10755 10931
spec 10926 225 10932
refl 10920
law 10934
subst 10922 10915 10766 10933 10935
+ 1 10917
= 10918 10937
spec 53 5 1821
refl 10916
law 10940
subst 10938 10914 5 10939 10941
subst 10919 10920 10767 10936 10942
* 17 341
+ 1891 70
= 10944 10945
spec 10930 51 10931
spec 10946 10870 10947
subst 10913 10916 10767 10943 10948
refl 10910
law 10950
subst 10912 10904 10767 10949 10951
+ 1 10907
= 10908 10953
= 10906 1
* 1 10870
+ 52 10956
* 5 10873
+ 10914 10958
= 10959 1
+ 1 10956
+ 5 10958
= 10962 8
* 5 10923
+ 10773 59
= 10964 10965
spec 74 1 1821
spec 73 10755 10967
spec 10966 225 10968
refl 10961
law 10970
subst 10963 10956 10877 10969 10971
+ 1 10958
= 10959 10973
spec 53 1 1821
refl 10957
law 10976
subst 10974 52 1 10975 10977
subst 10960 10961 10878 10972 10978
* 5 341
+ 10914 59
= 10980 10981
spec 73 51 10967
spec 10982 10870 10983
subst 10955 10957 10878 10979 10984
refl 10905
law 10986
subst 10954 10903 10878 10985 10987
subst 10909 10910 10879 10952 10988
* 8322 1
+ 59 70
= 10990 10991
spec 80 1 1821
spec 79 5 10993
spec 10992 10871 10994
subst 10876 10905 10879 10989 10995
subst 10876 10879 10770 10902 10996
* 13 8014
* 8322 9688
= 10999 10990
= 9688 1
+ 10870 51
+ 10873 51
= 11003 1
+ 10755 2123
+ 10772 341
+ 51 10923
= 11006 11007
+ 10811 8
+ 10811 1
+ 5 11010
= 11009 11011
all 11012
spec 34 10755 1821
spec 11013 51 11014
spec 11008 225 11015
+ 10755 1968
+ 10772 3198
= 11018 10923
+ 1 731
= 9066 11020
spec 15 225 1821
spec 11021 51 11022
refl 11017
law 11024
subst 11019 1968 2123 11023 11025
+ 10873 1
+ 10772 9066
= 11027 11028
+ 10811 5
+ 11030 1
= 11031 11009
all 11032
spec 23 10755 1821
spec 11033 225 11034
spec 11029 51 11035
subst 11004 11017 11005 11026 11036
subst 11004 11005 10871 11016 11037
s 10870
= 1 11003
+ 10870 0
s 11041
+ 10873 0
s 11043
= 11044 193
add0 10870
law 11046
refl 11042
law 11048
subst 11045 11041 10870 11047 11049
addS 10870 0
law 11051
subst 11004 11042 11039 11050 11052
refl 11002
law 11054
subst 11040 11002 11039 11053 11055
= 9688 193
= 9687 1
* 1957 225
* 2123 731
= 11060 1
+ 225 10755
spec 11021 10755 11022
+ 7597 10755
* 51 731
+ 11065 10772
+ 1 10772
= 11066 11067
spec 56 225 1821
refl 11064
law 11070
subst 11068 7597 225 11069 11071
* 2123 1
+ 55 2783
= 11073 11074
spec 4825 127 4826
spec 11075 225 11076
subst 11061 11064 11062 11072 11077
subst 11061 11062 10870 11063 11078
= 9687 3552
refl 8013
law 11081
subst 11080 223 1957 1986 11082
subst 11058 11059 10870 11079 11083
refl 8014
law 11085
subst 11057 8013 10870 11084 11086
subst 11001 11039 11002 11056 11087
subst 11001 11002 10871 11038 11088
refl 10998
law 11090
subst 11000 8014 10871 11089 11091
= 10734 9693
spec 10257 1 10258
refl 10730
law 11095
subst 11093 8 13 11094 11096
subst 10869 10998 10872 11092 11097
subst 10869 10872 10770 10997 11098
refl 10731
law 11100
subst 10868 10730 10770 11099 11101
subst 10765 10771 10763 10867 11102
subst 10764 10731 10763 11103 11101
+ 10760 10878
+ 10775 127
+ 10774 11106
+ 17 11107
+ 11108 10881
= 11109 1
+ 3408 10759
+ 10756 11111
+ 1 11112
+ 5 11113
+ 3420 11107
+ 10773 11115
+ 5 11116
+ 17 11117
= 11118 1
+ 5 11112
+ 1 11120
+ 17 11116
+ 5 11122
= 11123 8
= 11122 1
+ 5 11111
+ 10756 11126
+ 17 11115
+ 10773 11128
= 11129 10793
+ 17 3433
+ 3420 25
= 11131 11132
all 3686
spec 34 5 1821
spec 11134 3408 11135
spec 11133 10759 11136
refl 11127
law 11138
subst 11130 11126 10761 11137 11139
+ 17 10793
+ 10773 25
= 11141 11142
spec 11134 10756 11135
spec 11143 11111 11144
subst 11125 11127 10762 11140 11145
refl 11121
law 11147
subst 11124 11120 10762 11146 11148
spec 11134 1 11135
spec 32 11112 11150
subst 11119 11121 10763 11149 11151
+ 10759 10878
+ 5 11153
+ 11107 10881
+ 17 11155
= 11156 25
= 11155 1
+ 3408 10758
+ 10756 11159
+ 1 11160
+ 10757 11161
+ 3420 11106
+ 10773 11163
+ 5 11164
+ 10774 11165
= 11166 1
+ 10757 11160
+ 1 11168
+ 10774 11164
+ 5 11170
= 11171 8
= 11170 1
+ 10757 11159
+ 10756 11174
+ 10774 11163
+ 10773 11176
= 11177 10793
+ 10774 3433
+ 10774 1
+ 3420 11180
= 11179 11181
+ 10812 1
+ 5 11183
= 10815 11184
all 11185
spec 34 10757 1821
spec 11186 3408 11187
spec 11182 10758 11188
refl 11175
law 11190
subst 11178 11174 11111 11189 11191
+ 10774 10793
+ 10773 11180
= 11193 11194
spec 11186 10756 11187
spec 11195 11159 11196
subst 11173 11175 11112 11192 11197
refl 11169
law 11199
subst 11172 11168 11112 11198 11200
+ 10774 8
+ 5 11180
= 11202 11203
spec 11186 1 11187
spec 11204 11160 11205
subst 11167 11169 11113 11201 11206
+ 10758 10878
+ 10757 11208
+ 11106 10881
+ 10774 11210
= 11211 11180
= 11210 1
+ 3408 112
+ 10756 11214
+ 1 11215
+ 3423 11216
+ 3420 127
+ 10773 11218
+ 5 11219
+ 10775 11220
= 11221 1
+ 3423 11215
+ 1 11223
+ 10775 11219
+ 5 11225
= 11226 8
= 11225 1
+ 3423 11214
+ 10756 11229
+ 10775 11218
+ 10773 11231
= 11232 10793
+ 10775 3433
+ 3420 10808
= 11234 11235
* 112 738
+ 11237 8
+ 11237 1
+ 5 11239
= 11238 11240
all 11241
spec 34 3423 1821
spec 11242 3408 11243
spec 11236 112 11244
refl 11230
law 11246
subst 11233 11229 11159 11245 11247
+ 10775 10793
+ 10773 10808
= 11249 11250
spec 11242 10756 11243
spec 11251 11214 11252
subst 11228 11230 11160 11248 11253
refl 11224
law 11255
subst 11227 11223 11160 11254 11256
+ 10775 8
+ 5 10808
= 11258 11259
spec 11242 1 11243
spec 11260 11215 11261
subst 11222 11224 11161 11257 11262
+ 112 10878
+ 3423 11264
+ 127 10881
+ 10775 11266
= 11267 10808
= 11266 1
+ 112 10877
+ 1 11270
+ 127 10880
+ 5 11272
= 11273 8
= 11272 1
+ 112 3408
+ 10756 11276
+ 127 3420
+ 10773 11278
= 11279 10793
spec 2051 3408 2052
refl 11277
law 11282
subst 11280 11276 11214 11281 11283
+ 127 10793
+ 10773 128
= 11285 11286
spec 3194 10756 3195
spec 11287 3408 11288
subst 11275 11277 11215 11284 11289
refl 11271
law 11291
subst 11274 11270 11215 11290 11292
spec 3194 1 3195
spec 3689 10877 11294
subst 11269 11271 11216 11293 11295
refl 11265
law 11297
subst 11268 11264 11216 11296 11298
+ 11106 1
+ 10775 128
= 11300 11301
+ 11237 5
+ 11303 1
= 11304 11238
all 11305
spec 23 3423 1821
spec 11306 112 11307
spec 11302 10878 11308
subst 11213 11265 11217 11299 11309
subst 11213 11217 11161 11263 11310
refl 11209
law 11312
subst 11212 11208 11161 11311 11313
+ 11107 1
+ 10774 11300
= 11315 11316
spec 10817 10758 10818
spec 11317 10878 11318
subst 11158 11209 11162 11314 11319
subst 11158 11162 11113 11207 11320
refl 11154
law 11322
subst 11157 11153 11113 11321 11323
+ 11108 1
+ 17 11315
= 11325 11326
spec 10828 10759 10829
spec 11327 10878 11328
subst 11110 11154 11114 11324 11329
subst 11110 11114 10763 11152 11330
+ 10760 10507
+ 11108 10747
= 11333 11325
= 10747 1
* 10871 1
* 10874 5
= 11337 1
* 10870 1
+ 55 11339
* 10873 5
+ 342 11341
= 11342 1
+ 1 11339
+ 5 11341
= 11345 8
= 11341 1
* 10755 1
+ 11348 2783
* 10772 5
+ 11350 3398
= 11351 1
+ 10756 2783
+ 10773 3398
= 11354 10793
refl 11353
law 11356
subst 11355 2783 3408 3572 11357
+ 1 3398
= 11351 11359
= 11350 1
* 127 3408
* 225 3420
= 11363 1
* 3407 225
* 3423 1
* 5 2783
= 11366 11367
spec 86 1 1821
spec 85 127 11369
spec 11368 225 11370
* 1868 225
* 3388 731
= 11373 3552
refl 11372
law 11375
subst 11374 1868 3407 3531 11376
= 1 11373
* 3388 1
* 225 59
= 11379 11380
* 3398 1
* 731 59
= 11382 11383
all 11384
spec 86 127 1821
spec 11385 1 11386
spec 11381 225 11387
subst 11378 11372 11362 11388 11376
subst 11364 11372 11365 11377 11389
subst 11364 11365 10756 11371 11390
* 127 2783
* 225 3398
= 11393 2783
refl 11392
law 11395
subst 11394 2783 3408 3572 11396
* 10772 1
* 225 3395
= 11398 11399
spec 11385 225 11386
spec 11400 1 11401
subst 11361 11392 11362 11397 11402
subst 11361 11362 10756 11391 11403
refl 11349
law 11405
subst 11360 11348 10756 11404 11406
subst 11352 11353 10877 11358 11407
* 10873 1
+ 11398 3395
= 11409 11410
* 11030 1
* 10811 1
+ 11413 59
= 11412 11414
all 11415
spec 80 10755 1821
spec 11416 225 11417
spec 11411 1 11418
subst 11347 11349 10877 11408 11419
refl 11344
law 11421
subst 11346 11339 10877 11420 11422
+ 1 11341
= 11342 11424
spec 56 1 1821
refl 11340
law 11427
subst 11425 55 1 11426 11428
subst 11343 11344 10878 11423 11429
* 10874 1
+ 55 11409
= 11431 11432
spec 4825 10870 4826
spec 11433 1 11434
subst 11338 11340 10878 11430 11435
= 10747 64
subst 11437 8014 10871 11089 10750
subst 11335 11336 10878 11436 11438
refl 11332
law 11440
subst 11334 10507 10878 11439 11441
+ 1 10747
= 10753 11443
= 10744 1
= 10744 2050
= 10743 1
= 10743 70
refl 10737
law 11449
subst 11448 8014 10871 11089 11450
subst 11447 10904 10767 10949 11451
refl 10738
law 11453
subst 11446 10737 10767 11452 11454
subst 11445 10796 10760 10832 11455
+ 10738 10507
refl 11457
law 11458
subst 11444 10738 10760 11456 11459
subst 10754 11332 11105 11442 11460
subst 10754 11105 10763 11331 11461
subst 10754 10763 10731 11104 11462
subst 10746 10507 17 10752 11463
subst 10736 10738 731 10742 11464
mp 10732 10733 11465
intro 11466
mp 10729 1821 11467
intro 11468
gen 11469
mp 10724 1821 11470
intro 11471
dne 11472
mp 10721 1821 11473
intro 11474
gen 11475
mp 317 10716 11476
intro 11477
dne 11478
mp 698 10710 11479
intro 11480
intro 11481
intro 11482
gen 11483
gen 11484
gen 11485
gen 11486
gen 11487
mp 708 10703 11488
intro 11489
* 127 112
+ 11491 17
* 810 11492
+ 112 11493
= 11494 1
* 5 112
* 1 11496
* 17 112
* 1 11498
* 112 112
* 17 11500
* 1 11501
+ 17 11498
+ 5 11503
+ 11502 11504
+ 11499 11505
+ 11497 11506
+ 64 11507
* 5 11492
+ 11509 112
* 11510 223
+ 11511 17
= 1 11512
= 11512 1
+ 11502 11503
+ 11499 11515
+ 11497 11516
+ 64 11517
+ 11518 5
* 5 17
* 5 3409
* 112 127
* 5 11522
* 127 127
* 112 11524
* 5 11525
+ 112 11522
+ 11526 11527
+ 11523 11528
+ 11521 11529
+ 11520 11530
+ 11531 17
= 11532 1
+ 11517 5
+ 64 11534
+ 11530 17
+ 11520 11536
+ 11520 1
= 11537 11538
= 11536 1
+ 11516 5
+ 11497 11541
+ 11529 17
+ 11521 11543
+ 11521 1
= 11544 11545
= 11543 1
+ 11515 5
+ 11499 11548
+ 11528 17
+ 11523 11550
+ 11523 1
= 11551 11552
= 11550 1
+ 11503 5
+ 11502 11555
+ 11527 17
+ 11526 11557
+ 11526 1
= 11558 11559
= 11557 1
+ 5 11498
+ 17 11562
+ 112 25
+ 17 113
= 11564 11565
spec 3690 5 3691
spec 11566 11498 11567
+ 11498 5
+ 17 11569
+ 11522 17
+ 112 11571
= 11572 113
+ 11522 1
+ 1 11522
= 11574 11575
spec 15 11498 1821
spec 11576 5 11577
refl 11570
law 11579
subst 11573 11569 11562 11578 11580
+ 11527 1
+ 112 11574
= 11582 11583
+ 9135 1
= 11585 3687
all 11586
spec 23 17 1821
spec 11587 11498 11588
spec 11584 5 11589
subst 11561 11570 11563 11581 11590
subst 11561 11563 11504 11568 11591
refl 11556
law 11593
subst 11560 11555 11504 11592 11594
+ 11528 1
+ 11526 11582
= 11596 11597
* 225 225
* 127 11599
* 17 11600
+ 11601 5
+ 11602 1
+ 11601 8
= 11603 11604
all 11605
spec 23 11502 1821
spec 11606 11503 11607
spec 11598 5 11608
subst 11554 11556 11505 11595 11609
refl 11549
law 11611
subst 11553 11548 11505 11610 11612
+ 11529 1
+ 11523 11596
= 11614 11615
* 17 10755
+ 11617 5
+ 11618 1
+ 11617 8
= 11619 11620
all 11621
spec 23 11499 1821
spec 11622 11515 11623
spec 11616 5 11624
subst 11547 11549 11506 11613 11625
refl 11542
law 11627
subst 11546 11541 11506 11626 11628
+ 11530 1
+ 11521 11614
= 11630 11631
* 17 3421
+ 11633 5
+ 11634 1
+ 11633 8
= 11635 11636
all 11637
spec 23 11497 1821
spec 11638 11516 11639
spec 11632 5 11640
subst 11540 11542 11507 11629 11641
refl 11535
law 11643
subst 11539 11534 11507 11642 11644
+ 11531 1
+ 11520 11630
= 11646 11647
+ 11569 1
+ 11498 8
= 11649 11650
all 11651
spec 23 64 1821
spec 11652 11517 11653
spec 11648 5 11654
subst 11533 11535 11508 11645 11655
= 11512 42
= 11511 1
+ 11499 17
+ 64 11659
* 11660 3251
+ 11523 112
+ 11520 11662
* 11663 1957
= 11664 1
+ 64 11497
+ 11666 11516
+ 11520 11521
+ 11668 1
+ 11520 11545
= 11669 11670
spec 11652 11497 11653
spec 11671 11516 11672
* 64 3251
* 11659 3251
+ 11674 11675
* 11520 1957
* 11662 1957
+ 11677 11678
= 11679 1
+ 11666 11675
+ 11668 11678
= 11682 11669
= 11678 1
+ 11499 11502
+ 11685 11503
+ 11523 11526
+ 11687 1
+ 11523 11559
= 11688 11689
spec 11622 11502 11623
spec 11690 11503 11691
* 11499 3251
* 17 3251
+ 11693 11694
* 11523 1957
* 112 1957
+ 11696 11697
= 11698 1
+ 11685 11694
+ 11687 11697
= 11701 11688
= 11697 1
+ 1891 11498
+ 1886 11522
= 11705 11575
refl 11704
law 11707
subst 11706 1891 17 1895 11708
* 112 341
+ 1886 531
= 11710 11711
* 127 8
+ 2033 1868
= 11713 11714
all 11715
spec 74 17 1821
spec 11716 51 11717
spec 11712 112 11718
subst 11703 11704 11503 11709 11719
refl 11700
law 11721
subst 11702 11694 11503 11720 11722
+ 1 11697
= 11698 11724
= 11696 1
* 11499 51
* 11499 112
+ 11727 11728
* 11523 51
* 11523 127
+ 11730 11731
= 11732 1
+ 11499 11728
+ 11523 11731
= 11735 11552
= 11731 1
* 11498 112
* 1 11738
* 11522 127
* 5 11740
= 11741 59
* 11522 1
* 112 1868
= 11743 11744
* 2033 1
* 127 59
= 11746 11747
all 11748
spec 86 17 1821
spec 11749 112 11750
spec 11745 112 11751
refl 11739
law 11753
subst 11742 11738 11501 11752 11754
* 11523 1
* 5 11743
= 11756 11757
spec 85 11498 11369
spec 11758 112 11759
subst 11737 11739 11502 11755 11760
refl 11734
law 11762
subst 11736 11728 11502 11761 11763
+ 1 11731
= 11732 11765
spec 53 11499 1821
refl 11729
law 11768
subst 11766 11727 11499 11767 11769
subst 11733 11734 11685 11764 11770
* 11523 341
+ 11730 11756
= 11772 11773
* 11617 8
* 11617 5
* 11617 1
+ 11776 11777
= 11775 11778
all 11779
spec 74 11499 1821
spec 11780 51 11781
spec 11774 112 11782
subst 11726 11729 11685 11771 11783
refl 11695
law 11785
subst 11725 11693 11685 11784 11786
subst 11699 11700 11686 11723 11787
* 11662 1
+ 11756 531
= 11789 11790
* 11618 1
+ 11777 59
= 11792 11793
all 11794
spec 80 11499 1821
spec 11795 17 11796
spec 11791 3251 11797
subst 11684 11695 11686 11788 11798
subst 11684 11686 11516 11692 11799
refl 11681
law 11801
subst 11683 11675 11516 11800 11802
+ 1 11678
= 11679 11804
= 11677 1
* 64 51
* 64 112
+ 11807 11808
* 11520 51
* 11520 127
+ 11810 11811
= 11812 1
+ 64 11808
+ 11520 11811
= 11815 11538
* 11520 1
* 5 70
= 11817 11818
spec 85 5 11369
spec 11819 112 11820
refl 11814
law 11822
subst 11816 11808 11497 11821 11823
+ 1 11811
= 11812 11825
spec 53 64 1821
refl 11809
law 11828
subst 11826 11807 64 11827 11829
subst 11813 11814 11666 11824 11830
* 11520 341
+ 11810 11817
= 11832 11833
* 11498 8
* 11498 5
* 11498 1
+ 11836 11837
= 11835 11838
all 11839
spec 74 64 1821
spec 11840 51 11841
spec 11834 112 11842
subst 11806 11809 11666 11831 11843
refl 11676
law 11845
subst 11805 11674 11666 11844 11846
subst 11680 11681 11667 11803 11847
* 11663 1
+ 11817 11789
= 11849 11850
* 11569 1
+ 11837 59
= 11852 11853
all 11854
spec 80 64 1821
spec 11855 11659 11856
spec 11851 3251 11857
subst 11665 11676 11667 11848 11858
subst 11665 11667 11518 11673 11859
* 11660 246
* 11663 223
= 11862 11849
refl 11861
law 11864
subst 11863 246 3251 3294 11865
* 1 223
= 11511 11867
= 11510 1
+ 64 11499
+ 11870 17
+ 11520 11523
+ 11872 1
+ 11520 11552
= 11873 11874
spec 11652 11499 11653
spec 11875 17 11876
= 11510 5551
= 11509 1
* 1 11562
* 5 25
+ 11520 59
= 11881 11882
spec 73 5 10967
spec 11883 11498 11884
= 11509 59
= 11492 1
= 11492 42
= 1868 3407
spec 66 112 1821
spec 11889 17 11890
refl 677
law 11892
subst 11888 587 11498 11891 11893
subst 11887 11569 11562 11578 11894
refl 680
law 11896
subst 11886 677 11562 11895 11897
subst 11879 11880 11870 11885 11898
refl 681
law 11900
subst 11878 680 11870 11899 11901
subst 11869 11871 11660 11877 11902
refl 682
law 11904
subst 11868 681 11660 11903 11905
subst 11658 11861 11661 11866 11906
subst 11658 11661 11518 11860 11907
refl 683
law 11909
subst 11657 682 11518 11908 11910
subst 11514 11519 11508 11656 11911
subst 11513 683 11508 11912 11910
+ 11502 11562
+ 11499 11914
+ 11497 11915
+ 64 11916
+ 17 11917
+ 17 11522
+ 11526 11919
+ 11523 11920
+ 11521 11921
+ 11520 11922
+ 112 11923
= 11924 1
+ 17 11916
+ 64 11926
+ 112 11922
+ 11520 11928
= 11929 11538
= 11928 1
+ 17 11915
+ 11497 11932
+ 112 11921
+ 11521 11934
= 11935 11545
= 11934 1
+ 17 11914
+ 11499 11938
+ 112 11920
+ 11523 11940
= 11941 11552
= 11940 1
+ 11502 11563
+ 112 11919
+ 11526 11945
= 11946 11559
refl 11944
law 11948
subst 11947 11563 11504 11568 11949
+ 112 11559
+ 11526 113
= 11951 11952
spec 3690 11502 3691
spec 11953 11562 11954
subst 11943 11944 11505 11950 11955
refl 11939
law 11957
subst 11942 11938 11505 11956 11958
+ 112 11552
+ 11523 113
= 11960 11961
spec 3690 11499 3691
spec 11962 11914 11963
subst 11937 11939 11506 11959 11964
refl 11933
law 11966
subst 11936 11932 11506 11965 11967
+ 112 11545
+ 11521 113
= 11969 11970
spec 3690 11497 3691
spec 11971 11915 11972
subst 11931 11933 11507 11968 11973
refl 11927
law 11975
subst 11930 11926 11507 11974 11976
+ 112 11538
+ 11520 113
= 11978 11979
spec 3690 64 3691
spec 11980 11916 11981
subst 11925 11927 11508 11977 11982
= 11494 113
= 11493 1
* 1 112
+ 1 11986
+ 51 11987
* 11988 11562
* 5 127
+ 5 11990
+ 51 11991
* 11992 11919
= 11993 1
+ 11497 11685
+ 64 11995
+ 11562 11996
+ 11521 11687
+ 11520 11998
+ 11919 11999
= 12000 1
+ 11502 11498
+ 11499 12002
+ 11497 12003
+ 64 12004
+ 5 12005
+ 11526 11522
+ 11523 12007
+ 11521 12008
+ 11520 12009
+ 17 12010
= 12011 1
+ 5 12004
+ 64 12013
+ 17 12009
+ 11520 12015
= 12016 11538
= 12015 1
+ 5 12003
+ 11497 12019
+ 17 12008
+ 11521 12021
= 12022 11545
= 12021 1
+ 5 12002
+ 11499 12025
+ 17 12007
+ 11523 12027
= 12028 11552
+ 17 11559
+ 11526 25
= 12030 12031
spec 11134 11502 11135
spec 12032 11498 12033
refl 12026
law 12035
subst 12029 12025 11914 12034 12036
+ 17 11552
+ 11523 25
= 12038 12039
spec 11134 11499 11135
spec 12040 12002 12041
subst 12024 12026 11915 12037 12042
refl 12020
law 12044
subst 12023 12019 11915 12043 12045
+ 17 11545
+ 11521 25
= 12047 12048
spec 11134 11497 11135
spec 12049 12003 12050
subst 12018 12020 11916 12046 12051
refl 12014
law 12053
subst 12017 12013 11916 12052 12054
+ 17 11538
+ 11520 25
= 12056 12057
spec 11134 64 11135
spec 12058 12004 12059
subst 12012 12014 11917 12055 12060
+ 11498 11996
+ 5 12062
+ 11522 11999
+ 17 12064
= 12065 25
= 12064 1
+ 11498 11995
+ 64 12068
+ 11522 11998
+ 11520 12070
= 12071 11538
= 12070 1
+ 11498 11685
+ 11497 12074
+ 11522 11687
+ 11521 12076
= 12077 11545
= 12076 1
+ 11498 11502
+ 11499 12080
+ 11522 11526
+ 11523 12082
= 12083 11552
spec 11576 11502 11577
refl 12081
law 12086
subst 12084 12080 12002 12085 12087
+ 11522 11552
+ 11523 11574
= 12089 12090
+ 10755 8
+ 10755 1
+ 5 12093
= 12092 12094
all 12095
spec 34 11498 1821
spec 12096 11499 12097
spec 12091 11502 12098
subst 12079 12081 12003 12088 12099
refl 12075
law 12101
subst 12078 12074 12003 12100 12102
+ 11522 11545
+ 11521 11574
= 12104 12105
spec 12096 11497 12097
spec 12106 11685 12107
subst 12073 12075 12004 12103 12108
refl 12069
law 12110
subst 12072 12068 12004 12109 12111
+ 11522 11538
+ 11520 11574
= 12113 12114
spec 12096 64 12097
spec 12115 11995 12116
subst 12067 12069 12005 12112 12117
refl 12063
law 12119
subst 12066 12062 12005 12118 12120
+ 11919 1
+ 17 11574
= 12122 12123
spec 10828 11498 10829
spec 12124 11996 12125
subst 12001 12063 12006 12121 12126
subst 12001 12006 11917 12061 12127
* 51 11562
* 11987 11562
+ 12129 12130
* 51 11919
* 11991 11919
+ 12132 12133
= 12134 1
+ 11562 12130
+ 11919 12133
= 12137 12122
= 12133 1
+ 11497 11502
+ 11870 12140
+ 11521 11526
+ 11872 12142
= 12143 1
+ 11499 12140
+ 64 12145
+ 11523 12142
+ 11520 12147
= 12148 11538
+ 11523 11545
+ 11521 11552
= 12150 12151
+ 11617 1
+ 5 12153
= 11620 12154
all 12155
spec 34 11499 1821
spec 12156 11497 12157
spec 12152 11502 12158
refl 12146
law 12160
subst 12149 12145 11995 12159 12161
spec 11875 12140 11876
subst 12144 12146 11996 12162 12163
* 11986 11562
+ 11880 12165
* 5 11919
* 11990 11919
+ 12167 12168
= 12169 1
+ 11870 12165
+ 11872 12168
= 12172 11873
= 12168 1
* 11986 5
* 11986 11498
+ 12175 12176
* 11990 17
* 11990 11522
+ 12178 12179
= 12180 1
+ 11497 12176
+ 11521 12179
= 12183 11545
= 12179 1
* 112 11498
* 1 12186
* 127 11522
* 5 12188
= 12189 59
= 12188 1
* 587 112
* 11491 127
= 12193 3407
refl 12192
law 12195
subst 12194 587 11498 11891 12196
= 1 12193
* 11491 1
* 127 531
= 12199 12200
all 11381
spec 86 112 1821
spec 12202 17 12203
spec 12201 112 12204
subst 12198 12192 12186 12205 12196
subst 12191 12192 11738 12197 12206
subst 12191 11738 11501 11752 12207
refl 12187
law 12209
subst 12190 12186 11501 12208 12210
* 11990 1
* 5 1868
= 12212 12213
spec 85 112 11369
spec 12214 11498 12215
subst 12185 12187 11502 12211 12216
refl 12182
law 12218
subst 12184 12176 11502 12217 12219
+ 1 12179
= 12180 12221
= 12178 1
* 1 148
* 5 146
= 12225 59
spec 11889 5 11890
refl 12224
law 12228
subst 12226 148 11496 12227 12229
spec 12214 5 12215
subst 12223 12224 11497 12230 12231
refl 12177
law 12233
subst 12222 12175 11497 12232 12234
subst 12181 12182 12140 12220 12235
* 11990 25
+ 12178 12212
= 12237 12238
* 3410 8
* 3410 5
* 3410 1
+ 12241 12242
= 12240 12243
all 12244
spec 74 11986 1821
spec 12245 5 12246
spec 12239 11498 12247
subst 12174 12177 12140 12236 12248
refl 12171
law 12250
subst 12173 12165 12140 12249 12251
+ 1 12168
= 12169 12253
refl 12166
law 12255
subst 12254 11880 11870 11885 12256
subst 12170 12171 12141 12252 12257
* 11991 1
+ 59 12212
= 12259 12260
spec 79 11986 10993
spec 12261 11562 12262
subst 12139 12166 12141 12258 12263
subst 12139 12141 11996 12164 12264
refl 12136
law 12266
subst 12138 12130 11996 12265 12267
+ 1 12133
= 12134 12269
= 12132 1
* 51 11498
+ 342 12272
* 51 11522
+ 7093 12274
= 12275 1
+ 5 12272
+ 17 12274
= 12278 25
spec 56 11498 1821
refl 12277
law 12281
subst 12279 12272 11498 12280 12282
+ 1 12274
= 12275 12284
spec 56 5 1821
refl 12273
law 12287
subst 12285 342 5 12286 12288
subst 12276 12277 11562 12283 12289
* 51 25
+ 7093 55
= 12291 12292
spec 4805 5 4806
spec 12293 11498 12294
subst 12271 12273 11562 12290 12295
refl 12131
law 12297
subst 12270 12129 11562 12296 12298
subst 12135 12136 11997 12268 12299
* 11992 1
+ 55 12259
= 12301 12302
spec 4825 11987 4826
spec 12303 11562 12304
subst 11994 12131 11997 12300 12305
subst 11994 11997 11917 12128 12306
* 11988 677
* 11992 11492
= 12309 12301
refl 12308
law 12311
subst 12310 677 11562 11895 12312
* 1 11492
= 11493 12314
= 810 1
+ 11987 51
+ 11991 51
= 12318 1
+ 51 11986
+ 1 12320
+ 5 341
= 12322 2137
spec 34 1 1821
spec 33 51 12324
spec 12323 11986 12325
+ 11986 51
+ 1 12327
+ 11990 51
+ 5 12329
= 12330 8
+ 11990 1
+ 1 11990
= 12332 12333
spec 15 11986 1821
spec 12334 51 12335
refl 12328
law 12337
subst 12331 12327 12320 12336 12338
+ 11991 1
+ 5 12332
= 12340 12341
spec 22 11986 10864
spec 12342 51 12343
subst 12319 12328 12321 12339 12344
subst 12319 12321 11988 12326 12345
s 11987
= 1 12318
+ 11987 0
s 12349
+ 11991 0
s 12351
= 12352 193
add0 11987
law 12354
refl 12350
law 12356
subst 12353 12349 11987 12355 12357
addS 11987 0
law 12359
subst 12319 12350 12347 12358 12360
refl 12317
law 12362
subst 12348 12317 12347 12361 12363
= 810 193
= 231 1
* 3251 1
* 1957 5
= 12368 1
+ 55 531
+ 342 2033
= 12371 1
+ 1 531
+ 5 2033
= 12374 8
spec 11889 1 11890
refl 12373
law 12377
subst 12375 531 11986 12376 12378
+ 1 2033
= 12371 12380
refl 12370
law 12382
subst 12381 55 1 11426 12383
subst 12372 12373 11987 12379 12384
* 1957 1
+ 55 1868
= 12386 12387
spec 4825 112 4826
spec 12388 1 12389
subst 12369 12370 11987 12385 12390
= 231 64
refl 251
law 12393
subst 12392 246 3251 3294 12394
subst 12366 12367 11987 12391 12395
refl 676
law 12397
subst 12365 251 11987 12396 12398
subst 12316 12347 12317 12364 12399
subst 12316 12317 11988 12346 12400
refl 678
law 12402
subst 12315 676 11988 12401 12403
subst 11985 12308 11989 12313 12404
subst 11985 11989 11917 12307 12405
refl 679
law 12407
subst 11984 678 11917 12406 12408
subst 11495 11918 11508 11983 12409
subst 11495 11508 683 11913 12410
gen 12411
gen 12412
gen 12413
gen 12414
mp 688 11490 12415
intro 12416
imp 657 10286
all 12418
imp 12419 89
all 12420
imp 12421 89
imp 204 12422
all 12423
spec 12423 1 1821
spec 92 1 1821
mp 92 12425 12426
intro 12427
imp 263 10286
all 12429
imp 12430 89
all 12431
imp 12432 89
imp 219 12433
imp 12423 12434
all 12435
= 7 0
imp 12437 89
all 12438
imp 12439 89
imp 12440 666
all 12441
imp 12442 89
all 12443
imp 12444 89
imp 97 12445
ind 12423
* 6 112
s 12448
* 12449 1
* 279 0
s 12451
= 12450 12452
imp 12453 89
all 12454
imp 12455 89
imp 12440 12456
all 12457
spec 12443 0 1821
spec 181 1 1821
imp 97 186
imp 9546 12461
= 419 17
imp 12463 89
all 12464
imp 12465 89
imp 108 9586
imp 12466 12467
all 12468
spec 125 193 1821
spec 12469 0 12470
spec 12462 1 12471
mp 12440 12472 1821
spec 97 1 1821
mp 97 12473 12474
mp 180 12460 12475
intro 12476
dne 12477
intro 12478
gen 12479
mp 12458 12459 12480
intro 12481
intro 12482
mp 12446 12447 12483
spec 10223 5 10224
mp 102 12485 10226
mp 219 12486 1821
mp 204 1821 12487
= 7 223
imp 12489 89
all 12490
imp 12491 89
* 9688 17
s 12493
= 10296 12494
imp 12495 89
all 12496
imp 12497 89
imp 12492 12498
all 12499
imp 12500 89
all 12501
imp 12502 89
* 618 5
= 12504 10508
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
all 12509
= 113 112
imp 12511 89
all 12512
imp 12513 89
* 733 5
= 12515 10520
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
all 12520
imp 12521 89
imp 10279 12522
imp 10451 12523
imp 9686 12524
imp 9679 12525
imp 9215 9736
imp 522 12527
all 12528
* 829 5
s 10546
= 12530 12531
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
imp 219 12538
imp 9817 12539
imp 12529 12540
imp 9732 12541
all 12542
= 341 738
imp 12544 89
all 12545
imp 12546 89
= 59 834
imp 12548 89
all 12549
imp 12550 89
imp 602 12551
imp 522 12552
all 12553
* 862 5
* 7289 1
s 12556
= 12555 12557
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
imp 219 12564
imp 613 12565
imp 12554 12566
imp 12547 12567
all 12568
all 12569
spec 634 112 1821
spec 12570 17 12571
spec 12543 17 12572
spec 12526 5 12573
mp 598 12574 1821
mp 609 12575 1821
spec 92 17 1821
mp 12514 12576 12577
mp 884 12578 1821
= 7 226
imp 12580 89
all 12581
imp 12582 89
* 10639 17
s 12584
= 10671 12585
imp 12586 89
all 12587
imp 12588 89
imp 12583 12589
all 12590
imp 12591 89
all 12592
imp 12593 89
= 7 1082
imp 12595 89
all 12596
imp 12597 89
* 9973 1
* 10004 17
s 12600
= 12599 12601
imp 12602 89
all 12603
imp 12604 89
imp 12598 12605
all 12606
imp 12607 89
all 12608
imp 12609 89
* 127 12585
+ 12611 17
* 10639 12612
s 12613
= 10671 12614
imp 12615 89
all 12616
imp 12617 89
imp 12583 12618
all 12619
* 17 10508
+ 12621 1
spec 12608 12622 1821
* 862 1
= 12624 5
imp 12625 89
all 12626
imp 12627 89
s 10747
* 10350 12629
* 112 12629
+ 12631 5
* 9688 12632
s 12633
= 1 12614
* 10639 1
s 12636
* 127 12637
+ 12638 1
* 10639 12639
s 12640
* 10641 12637
= 12641 12642
* 10004 1
s 12644
* 5 12645
+ 12646 1
* 10004 12647
s 12648
* 10004 5
s 12650
* 12651 12645
= 12649 12652
all 12653
spec 645 9688 1821
spec 12654 112 12655
spec 12643 5 12656
refl 12634
law 12658
subst 12635 12634 12630 12657 12659
imp 5553 89
* 10641 12585
= 10671 12662
imp 12663 89
all 12664
imp 12665 89
* 10004 225
s 12667
= 12624 12668
imp 12669 89
all 12670
imp 12671 89
* 12668 5
= 12624 12673
imp 12674 89
all 12675
imp 12676 89
imp 12672 12677
= 10591 17
imp 12679 89
all 12680
imp 12681 89
= 10591 69
imp 12683 89
all 12684
imp 12685 89
imp 12682 12686
all 12687
* 193 731
s 12689
spec 542 12690 1821
spec 12688 10350 12691
spec 12678 12629 12692
= 7 225
imp 12694 89
all 12695
imp 12696 89
= 12599 12668
imp 12698 89
all 12699
imp 12700 89
imp 10668 12701
spec 12702 1 1821
spec 210 1 1821
spec 209 127 12704
spec 545 1 1821
spec 544 127 12706
mp 12583 12707 1821
mp 9062 12705 12708
mp 12661 12709 1821
mp 12697 12703 12710
mp 10675 12693 12711
mp 12666 1821 12712
intro 12713
* 10004 112
s 12715
* 12668 12716
= 12599 12717
imp 12718 89
all 12719
imp 12720 89
subst 1880 1 127 1821 1884
* 1082 834
s 12723
* 12724 1
= 12725 5
imp 12726 89
all 12727
imp 12728 89
* 12629 10350
= 1 12662
* 10641 1
* 1 10641
= 12732 12733
spec 66 10350 1821
spec 12734 12629 12735
refl 12630
law 12737
subst 12731 12630 12730 12736 12738
* 7240 1
= 12740 12585
imp 12741 89
all 12742
imp 12743 89
= 12725 12716
imp 12745 89
all 12746
imp 12747 89
* 12716 5
= 12725 12749
imp 12750 89
all 12751
imp 12752 89
imp 12748 12753
* 902 867
s 12755
* 12756 1
= 12757 17
imp 12758 89
all 12759
imp 12760 89
= 12757 69
imp 12762 89
all 12763
imp 12764 89
imp 12761 12765
all 12766
spec 542 7188 1821
spec 12767 12629 12768
spec 12754 10350 12769
* 7188 17
= 12771 12629
spec 12742 17 1821
mp 12772 12773 1821
intro 12774
mp 12744 12770 12775
subst 12729 12730 12630 12739 12776
subst 12721 127 1 12722 12777
mp 12666 1821 12778
intro 12779
mp 12661 12714 12780
intro 12781
dne 12782
subst 12628 12630 12634 12660 12783
intro 12784
gen 12785
mp 12620 12623 12786
intro 12787
mp 12610 1821 12788
intro 12789
gen 12790
mp 12507 1821 12791
intro 12792
dne 12793
mp 12594 1821 12794
intro 12795
gen 12796
mp 12510 12579 12797
intro 12798
dne 12799
mp 12503 1821 12800
intro 12801
gen 12802
mp 12421 12488 12803
intro 12804
dne 12805
intro 12806
intro 12807
gen 12808
mp 12436 12484 12809
mp 12424 12428 12810
intro 12811
intro 12812
gen 12813
gen 12814
mp 675 12417 12815
intro 12816
s 148
* 17 12818
+ 12819 5
* 112 12820
s 12821
= 12822 1
* 17 17
* 5 12824
* 1 12825
* 1 17
+ 12827 11520
+ 12826 12828
+ 51 12829
s 587
* 12831 12818
= 1 12832
= 12832 1
+ 51 11520
+ 51 12827
* 12835 12836
+ 51 11498
+ 51 11496
* 12838 12839
= 12840 1
+ 12826 11520
+ 12836 12842
* 5 11501
+ 12844 11498
+ 12839 12845
= 12846 1
+ 12827 12842
+ 51 12848
+ 11496 12845
+ 51 12850
= 12851 341
+ 12844 1
+ 11496 12853
+ 11496 1
+ 12844 12855
= 12854 12856
+ 3409 8
+ 3409 1
+ 5 12859
= 12858 12860
all 12861
spec 34 12827 1821
spec 12862 12826 12863
spec 12857 11520 12864
refl 12849
law 12866
subst 12852 12848 12829 12865 12867
+ 12839 1
+ 51 12855
= 12869 12870
spec 2139 12827 2140
spec 12871 12842 12872
subst 12847 12849 12830 12868 12873
* 51 12836
* 11520 12836
+ 12875 12876
* 51 12839
* 11498 12839
+ 12878 12879
= 12880 1
+ 12836 12876
+ 12839 12879
= 12883 12869
= 12879 1
+ 11520 12826
+ 11498 1
+ 1 11498
= 12887 12888
spec 15 11520 1821
spec 12889 12826 12890
* 11520 12827
+ 11810 12892
* 11498 51
* 11498 11496
+ 12894 12895
= 12896 1
+ 11520 12892
+ 11498 12895
= 12899 12887
= 12895 1
* 1 12824
* 5 12902
* 5 11500
* 17 12904
= 12905 1
* 64 12824
spec 11819 12824 11820
* 59 12824
* 69 11500
* 1 11500
= 12910 12911
= 70 12827
spec 66 5 1821
spec 12913 1 12914
refl 12909
law 12916
subst 12912 59 64 12915 12917
= 1 12910
* 148 1
* 112 59
= 12920 12921
all 12922
spec 86 5 1821
spec 12923 1 12924
spec 84 12824 12925
subst 12919 12909 12903 12926 12917
subst 12906 12909 12907 12918 12927
subst 12906 12907 12826 12908 12928
* 17 12827
* 5 12930
* 112 11496
* 17 12932
= 12933 70
= 12932 1
* 12827 17
* 11496 1
* 5 531
= 12937 12938
spec 85 17 11369
spec 12939 17 12940
* 70 17
* 148 112
= 12943 11986
= 531 11986
spec 66 17 1821
spec 12945 1 12946
refl 12942
law 12948
subst 12944 70 12827 12947 12949
= 1 12943
spec 11749 1 11750
spec 12922 17 12952
subst 12951 12942 12930 12953 12949
subst 12935 12942 12936 12950 12954
subst 12935 12936 12902 12941 12955
refl 12931
law 12957
subst 12934 12930 12902 12956 12958
* 17 531
= 11837 12960
spec 12923 17 12924
spec 12961 12827 12962
subst 12901 12931 12903 12959 12963
subst 12901 12903 12826 12929 12964
refl 12898
law 12966
subst 12900 12892 12826 12965 12967
+ 1 12895
= 12896 12969
spec 53 11520 1821
refl 12893
law 12972
subst 12970 11810 11520 12971 12973
subst 12897 12898 12886 12968 12974
* 11498 341
+ 12894 11837
= 12976 12977
* 11522 8
* 11522 5
+ 12980 11743
= 12979 12981
all 12982
spec 74 11520 1821
spec 12983 51 12984
spec 12978 12827 12985
subst 12885 12893 12886 12975 12986
subst 12885 12886 12842 12891 12987
refl 12882
law 12989
subst 12884 12876 12842 12988 12990
+ 1 12879
= 12880 12992
= 12878 1
* 51 12827
+ 4635 12995
* 51 11496
+ 4635 12997
= 12998 1
+ 51 12995
+ 51 12997
= 13001 341
spec 56 12827 1821
refl 13000
law 13004
subst 13002 12995 12827 13003 13005
+ 1 12997
= 12998 13007
refl 12996
law 13009
subst 13008 4635 51 4748 13010
subst 12999 13000 12836 13006 13011
spec 4801 12827 4807
subst 12994 12996 12836 13012 13013
refl 12877
law 13015
subst 12993 12875 12836 13014 13016
subst 12881 12882 12843 12991 13017
* 12838 1
+ 55 11837
= 13019 13020
spec 4825 11520 4826
spec 13021 12836 13022
subst 12841 12877 12843 13018 13023
subst 12841 12843 12830 12874 13024
* 12835 636
* 12838 12818
= 13027 13019
= 12818 1
+ 12827 51
+ 1 11496
= 12855 13031
spec 15 12827 1821
spec 13032 51 13033
s 12827
+ 11496 51
= 1 13036
= 13036 1
+ 12827 0
s 13039
+ 11496 0
s 13041
= 13042 193
add0 12827
law 13044
refl 13040
law 13046
subst 13043 13039 12827 13045 13047
addS 12827 0
law 13049
subst 13038 13040 13035 13048 13050
refl 13030
law 13052
subst 13037 13030 13035 13051 13053
= 12818 193
refl 636
law 13056
subst 13055 70 12827 12947 13057
subst 13029 13035 13030 13054 13058
subst 13029 13030 12836 13034 13059
refl 13026
law 13061
subst 13028 636 12836 13060 13062
* 1 12818
= 12832 13064
= 12831 1
+ 11520 51
spec 12889 51 12890
s 11520
+ 11498 51
= 1 13070
= 13070 1
+ 11520 0
s 13073
+ 11498 0
s 13075
= 13076 193
add0 11520
law 13078
refl 13074
law 13080
subst 13077 13073 11520 13079 13081
addS 11520 0
law 13083
subst 13072 13074 13069 13082 13084
refl 13067
law 13086
subst 13071 13067 13069 13085 13087
= 12831 193
spec 12945 5 12946
refl 641
law 13091
subst 13089 69 11520 13090 13092
subst 13066 13069 13067 13088 13093
subst 13066 13067 12835 13068 13094
refl 642
law 13096
subst 13065 641 12835 13095 13097
subst 12834 13026 12837 13063 13098
subst 12834 12837 12830 13025 13099
subst 12833 642 12830 13100 13097
+ 12829 51
+ 11496 11498
+ 12844 13103
+ 13104 51
= 13105 1
+ 51 12828
+ 12826 13107
+ 12844 341
+ 51 12853
= 13109 13110
* 17 11525
+ 13112 8
+ 13112 1
+ 5 13114
= 13113 13115
all 13116
spec 34 12826 1821
spec 13117 51 13118
spec 13111 12828 13119
+ 12828 51
+ 12826 13121
+ 13103 51
+ 12844 13123
= 13124 12853
= 13123 1
+ 12827 12835
+ 11496 341
= 13128 12870
spec 12862 51 12863
spec 13129 11520 13130
+ 12827 13067
+ 11496 13070
= 13133 12855
refl 13132
law 13135
subst 13134 13067 12835 13068 13136
+ 13103 1
+ 11496 12887
= 13138 13139
+ 3409 5
+ 13141 1
= 13142 12858
all 13143
spec 23 12827 1821
spec 13144 11520 13145
spec 13140 51 13146
subst 13126 13132 13127 13137 13147
subst 13126 13127 13107 13131 13148
refl 13122
law 13150
subst 13125 13121 13107 13149 13151
+ 13104 1
+ 12844 13138
= 13153 13154
+ 13112 5
+ 13156 1
= 13157 13113
all 13158
spec 23 12826 1821
spec 13159 12828 13160
spec 13155 51 13161
subst 13106 13122 13108 13152 13162
subst 13106 13108 12830 13120 13163
s 12829
= 1 13105
+ 12829 0
s 13167
+ 13104 0
s 13169
= 13170 193
add0 12829
law 13172
refl 13168
law 13174
subst 13171 13167 12829 13173 13175
addS 12829 0
law 13177
subst 13106 13168 13165 13176 13178
refl 13102
law 13180
subst 13166 13102 13165 13179 13181
= 12822 193
= 12821 1
* 1 11520
+ 13185 5
+ 1 13186
* 17 13187
* 5 11498
+ 13189 17
+ 5 13190
* 112 13191
= 13192 1
* 17 13186
+ 70 13194
* 112 13190
+ 148 13196
= 13197 1
+ 12827 13194
+ 11496 13196
= 13200 12855
= 13196 1
* 17 13185
+ 13203 69
* 112 13189
+ 13205 587
= 13206 1
+ 12826 69
+ 12844 587
= 13209 12853
refl 13208
law 13211
subst 13210 69 11520 13090 13212
+ 1 587
= 13206 13214
= 13205 1
* 17 11520
* 1 13217
* 5 12186
= 13219 59
= 12186 1
* 11520 17
spec 12961 17 12962
* 69 17
= 12192 11986
refl 13224
law 13226
subst 13225 69 11520 13090 13227
= 1 12192
* 587 1
* 112 70
= 13230 13231
spec 11749 5 11750
spec 13232 17 13233
subst 13229 13224 13217 13234 13227
subst 13221 13224 13222 13228 13235
subst 13221 13222 12825 13223 13236
refl 13218
law 13238
subst 13220 13217 12825 13237 13239
* 12827 11520
spec 12939 11520 12940
* 70 11520
* 148 11498
= 13244 11499
refl 13243
law 13246
subst 13245 70 12827 12947 13247
= 1 13244
spec 12922 11520 12952
subst 13249 13243 13203 13250 13247
subst 13216 13243 13241 13248 13251
subst 13216 13241 13218 13242 13252
subst 13216 13218 12826 13240 13253
refl 13204
law 13255
subst 13215 13203 12826 13254 13256
subst 13207 13208 12842 13213 13257
+ 13189 1
* 112 13259
+ 13205 531
= 13260 13261
spec 11716 13185 11717
spec 13262 5 13263
subst 13202 13204 12842 13258 13264
refl 13199
law 13266
subst 13201 13194 12842 13265 13267
+ 1 13196
= 13197 13269
refl 13195
law 13271
subst 13270 70 12827 12947 13272
subst 13198 13199 12848 13268 13273
spec 11716 1 11717
spec 10929 13186 13275
subst 13193 13195 12848 13274 13276
subst 13193 12848 12829 12865 13277
= 12821 531
= 12820 1
+ 13186 1
+ 13190 5
= 13282 1
+ 13185 13
+ 13189 8
+ 5 13259
= 13285 13286
* 17 11522
+ 13288 8
+ 13288 1
+ 5 13290
= 13289 13291
all 13292
spec 34 13185 1821
spec 13293 1 13294
spec 13287 5 13295
+ 13185 8
+ 13189 18
= 13298 13259
refl 13297
law 13300
subst 13299 8 13 11094 13301
+ 13190 1
+ 13189 25
= 13303 13304
+ 13288 5
+ 13306 1
= 13307 13289
all 13308
spec 23 13185 1821
spec 13309 5 13310
spec 13305 1 13311
subst 13283 13297 13284 13302 13312
subst 13283 13284 13187 13296 13313
= 12820 13
= 12819 1
* 5 12836
* 17 12839
= 13318 1
+ 5 13185
spec 10257 13185 10258
* 5 12827
+ 10914 13322
* 17 11496
+ 1891 13324
= 13325 1
+ 5 13322
+ 17 13324
= 13328 25
= 13324 1
* 64 17
spec 11819 17 11820
* 59 17
* 69 112
= 13334 11986
refl 13333
law 13336
subst 13335 59 64 12915 13337
= 1 13334
spec 84 17 12925
subst 13339 13333 13322 13340 13337
subst 13330 13333 13331 13338 13341
subst 13330 13331 13185 13332 13342
refl 13327
law 13344
subst 13329 13322 13185 13343 13345
+ 1 13324
= 13325 13347
refl 13323
law 13349
subst 13348 10914 5 10939 13350
subst 13326 13327 13320 13346 13351
spec 10946 12827 10947
subst 13319 13323 13320 13352 13353
subst 13319 13320 13186 13321 13354
= 12819 70
refl 637
law 13357
subst 13356 636 12836 13060 13358
subst 13316 13317 13186 13355 13359
refl 638
law 13361
subst 13315 637 13186 13360 13362
subst 13280 13281 13187 13314 13363
refl 639
law 13365
subst 13279 638 13187 13364 13366
subst 13184 13188 12829 13278 13367
refl 640
law 13369
subst 13183 639 12829 13368 13370
subst 12823 13165 13102 13182 13371
subst 12823 13102 12830 13164 13372
subst 12823 12830 642 13101 13373
gen 13374
gen 13375
gen 13376
mp 646 12817 13377
intro 13378
* 6180 5
* 7188 1
s 13381
= 13380 13382
imp 13383 89
all 13384
imp 13385 89
imp 13386 89
all 13387
imp 13388 89
= 58 225
imp 13390 89
all 13391
spec 9685 193 1821
spec 490 1 1821
mp 490 13393 13394
= 113 127
imp 13396 89
all 13397
imp 13398 89
imp 780 186
imp 9508 13400
spec 12469 17 12470
spec 13401 112 13402
+ 193 5
= 13404 17
spec 655 5 1821
+ 6 17
= 13407 1
+ 51 13
+ 168 5
= 1 13410
= 13410 1
+ 51 17
+ 13413 5
= 13414 1
+ 51 18
= 13416 341
refl 2137
law 13418
subst 13417 8 13 11094 13419
+ 13413 1
+ 51 25
= 13421 13422
spec 2139 5 2140
spec 13423 1 13424
subst 13415 2137 13409 13420 13425
= 13410 13
= 168 1
+ 5 51
spec 10257 51 10258
+ 17 51
= 1 13431
= 13431 1
+ 5 0
s 13434
+ 17 0
s 13436
= 13437 193
add0 5
law 13439
refl 13435
law 13441
subst 13438 13434 5 13440 13442
addS 5 0
law 13444
subst 13433 13435 6 13443 13445
refl 13429
law 13447
subst 13432 13429 6 13446 13448
subst 13428 13429 2135 13430 13449
refl 7
law 13451
subst 13427 6 2135 13450 13452
subst 13412 2136 13409 13426 13453
subst 13411 7 13409 13454 13452
+ 341 5
spec 2139 1 2140
spec 2138 5 13457
= 13407 42
= 6 1
spec 15 1 1821
spec 14 51 13461
= 1 13429
= 13429 1
s 4769
= 13435 193
add0 1
law 13467
refl 13465
law 13469
subst 13466 4769 1 13468 13470
addS 1 0
law 13472
subst 13464 13465 193 13471 13473
refl 4937
law 13475
subst 13463 4937 193 13474 13476
subst 13460 4937 341 13462 13477
refl 13404
law 13479
subst 13459 193 341 13478 13480
subst 13408 13456 13409 13458 13481
subst 13408 13409 7 13455 13482
subst 13408 7 17 1821 13483
mp 13405 13406 13484
intro 13485
mp 657 13403 13486
mp 13399 13487 1821
mp 10279 13395 13488
* 6262 5
s 12740
= 13490 13491
imp 13492 89
all 13493
imp 13494 89
imp 13495 89
all 13496
imp 13497 89
* 6180 1
* 6179 6179
* 6179 13500
s 13501
= 13499 13502
imp 13503 89
all 13504
= 341 6179
imp 13506 89
all 13507
imp 13508 89
spec 585 614 1821
= 341 231
imp 13511 89
all 13512
imp 13513 89
imp 522 13514
imp 10455 13515
spec 529 168 1821
spec 13516 225 13517
mp 4995 13518 5024
mp 9732 13519 1821
mp 13509 13510 13520
* 6316 5
s 12725
= 13522 13523
imp 13524 89
all 13525
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
* 223 17
* 223 6261
* 13531 13532
+ 13533 5
* 6262 13534
= 13535 13491
imp 13536 89
all 13537
imp 13538 89
* 246 6179
* 1924 13540
+ 13541 1
spec 13528 13542 1821
* 6180 13542
* 7188 13541
s 13545
= 13544 13546
spec 13537 13541 1821
= 13535 1
* 6180 13541
+ 13550 13499
* 6262 13533
+ 13552 13490
= 13553 1
+ 13550 13502
* 6261 6261
* 6261 13556
s 13557
+ 13552 13558
= 13559 1
* 732 13541
s 13561
+ 13550 13562
* 7809 13533
s 13564
+ 13552 13565
= 13566 1
+ 6180 732
* 13568 13541
s 13569
+ 6262 7809
* 13571 13533
s 13572
* 1 13533
s 13574
= 13573 13575
= 1 7240
= 7240 1
+ 246 168
* 13579 731
s 13580
+ 223 246
* 13582 738
s 13583
= 13584 1
+ 6179 732
s 13586
= 1 13571
+ 6262 1
+ 6261 1
s 13590
= 13589 13591
spec 11 6179 1821
spec 13592 732 13593
refl 13568
law 13595
subst 13588 13568 13587 13594 13596
= 13584 193
* 13582 1
+ 234 251
= 13599 13600
+ 226 5
* 13602 1
* 226 1
+ 13604 59
= 13603 13605
all 13606
spec 80 246 1821
spec 13607 168 13608
spec 13601 731 13609
refl 13581
law 13611
subst 13598 13580 13586 13610 13612
subst 13585 13587 13568 13597 13613
* 1 738
s 13615
= 7240 13616
+ 246 17
s 13618
= 1 13582
addS 246 17
law 13621
refl 13579
law 13623
subst 13620 13579 13619 13622 13624
= 226 193
+ 223 112
= 1 13627
refl 13618
law 13629
subst 13628 13618 127 1821 13630
refl 223
law 13632
subst 13626 127 13618 13631 13633
subst 1956 13619 13579 13625 13634
refl 7188
law 13636
subst 13617 223 13579 13635 13637
subst 13578 13581 13568 13614 13638
subst 13577 7188 13568 13639 13637
refl 13570
law 13641
subst 13576 13568 7188 13640 13642
+ 13550 13561
s 13644
+ 13552 13564
s 13646
= 13647 193
= 1 13572
* 13571 1
* 6262 1
* 7809 1
+ 13651 13652
= 13650 13653
+ 6316 5
* 13655 1
* 6316 1
+ 13657 59
= 13656 13658
all 13659
spec 80 6180 1821
spec 13660 732 13661
spec 13654 13541 13662
refl 13569
law 13664
subst 13649 13569 13644 13663 13665
refl 13645
law 13667
subst 13648 13644 13569 13666 13668
addS 13550 13561
law 13670
subst 13567 13645 13570 13669 13671
subst 13567 13570 13546 13643 13672
+ 13552 193
= 13559 13674
= 1 13564
= 13564 1
* 168 1924
* 731 13540
* 13678 13679
* 738 13532
* 1 13681
= 13682 13557
* 246 13531
= 1 13684
= 13684 1
* 168 5
* 246 13687
* 246 17
* 223 13689
= 13690 234
refl 13688
law 13692
subst 13691 13687 731 1821 13693
+ 13189 11496
+ 11520 13695
+ 5 13696
= 1 13690
= 13690 1
+ 5 11520
* 3251 13700
* 1957 11503
= 13702 1
+ 13700 13695
+ 11503 1
+ 17 12887
= 13705 13706
spec 10828 11520 10829
spec 13707 13695 13708
* 51 13700
* 112 13700
+ 13710 13711
* 51 11503
* 127 11503
+ 13713 13714
= 13715 1
+ 13700 13711
+ 11503 13714
= 13718 13705
= 13714 1
+ 11496 13189
+ 1 3409
= 12859 13722
spec 15 11496 1821
spec 13723 13189 13724
* 112 11520
+ 148 13726
* 127 11498
+ 146 13728
= 13729 1
+ 11496 13726
+ 3409 13728
= 13732 12859
= 13728 1
* 5 587
* 17 11491
= 13736 70
refl 13735
law 13738
subst 13737 587 11498 11891 13739
* 11496 17
* 3409 1
* 17 1868
= 13742 13743
spec 12923 112 12924
spec 13744 17 13745
* 148 17
* 146 112
= 13748 11986
refl 13747
law 13750
subst 13749 148 11496 12227 13751
= 1 13748
* 146 1
* 127 70
= 13754 13755
spec 12202 5 12203
spec 13756 17 13757
subst 13753 13747 13726 13758 13751
subst 13734 13747 13741 13752 13759
subst 13734 13741 13735 13746 13760
subst 13734 13735 13189 13740 13761
refl 13731
law 13763
subst 13733 13726 13189 13762 13764
+ 1 13728
= 13729 13766
refl 13727
law 13768
subst 13767 148 11496 12227 13769
subst 13730 13731 13721 13765 13770
* 127 25
+ 146 1868
= 13772 13773
all 3538
spec 74 112 1821
spec 13775 5 13776
spec 13774 11520 13777
subst 13720 13727 13721 13771 13778
subst 13720 13721 13695 13725 13779
refl 13717
law 13781
subst 13719 13711 13695 13780 13782
+ 1 13714
= 13715 13784
= 13713 1
* 51 11520
+ 342 13787
+ 7093 12272
= 13789 1
+ 5 13787
+ 17 12272
= 13792 25
spec 56 11520 1821
refl 13791
law 13795
subst 13793 13787 11520 13794 13796
+ 1 12272
= 13789 13798
refl 13788
law 13800
subst 13799 342 5 12286 13801
subst 13790 13791 13700 13797 13802
spec 12293 11520 12294
subst 13786 13788 13700 13803 13804
refl 13712
law 13806
subst 13785 13710 13700 13805 13807
subst 13716 13717 13704 13783 13808
spec 12388 13700 12389
subst 13703 13712 13704 13809 13810
subst 13703 13704 13697 13709 13811
* 3251 13687
* 1957 13689
= 13814 12386
= 13689 1
* 13413 5
* 3251 17
= 13818 1
+ 342 69
+ 7093 587
= 13821 1
+ 5 69
+ 17 587
= 13824 25
refl 13823
law 13826
subst 13825 69 11520 13090 13827
= 13821 13214
refl 13820
law 13830
subst 13829 342 5 12286 13831
subst 13822 13823 13700 13828 13832
= 12367 12370
spec 4825 17 4826
spec 13834 5 13835
subst 13819 13820 13700 13833 13836
= 13689 12827
= 246 1
spec 9330 51 9331
= 1 3276
= 3276 1
= 3281 193
add0 17
law 13844
refl 13437
law 13846
subst 13843 13436 17 13845 13847
addS 17 0
law 13849
subst 13842 13437 168 13848 13850
refl 13431
law 13852
subst 13841 13431 168 13851 13853
subst 13839 13431 13413 13840 13854
refl 13687
law 13856
subst 13838 168 13413 13855 13857
subst 13816 13817 13700 13837 13858
refl 13813
law 13860
subst 13815 13687 13700 13859 13861
* 1 13689
= 13690 13863
subst 13864 246 3251 3294 13693
subst 13699 13813 13701 13862 13865
subst 13699 13701 13697 13812 13866
subst 13698 13688 13697 13867 13693
+ 5 11496
* 13413 13869
+ 17 3409
* 3251 13871
= 13872 1
+ 11520 13189
+ 13869 13874
+ 11498 13288
+ 13871 13876
= 13877 1
+ 11496 13874
+ 5 13879
+ 3409 13876
+ 17 13881
= 13882 25
= 13881 1
+ 11520 13721
+ 3409 13288
+ 11498 13886
= 13887 12887
refl 13885
law 13889
subst 13888 13721 13695 13725 13890
+ 3409 12887
+ 11498 12859
= 13892 13893
+ 3421 8
+ 5 3451
= 13895 13896
all 13897
spec 34 11496 1821
spec 13898 11520 13899
spec 13894 13189 13900
subst 13884 13885 13696 13891 13901
refl 13880
law 13903
subst 13883 13879 13696 13902 13904
+ 13871 1
+ 17 12859
= 13906 13907
spec 10828 11496 10829
spec 13908 13874 13909
subst 13878 13880 13697 13905 13910
* 51 13869
* 17 13869
+ 13912 13913
* 51 13871
* 112 13871
+ 13915 13916
= 13917 1
+ 13869 13913
+ 13871 13916
= 13920 13906
= 13916 1
+ 69 13324
* 112 3409
+ 587 13924
= 13925 1
+ 11520 13324
+ 11498 13924
= 13928 12887
= 13924 1
* 11520 112
spec 12961 112 12962
* 587 127
= 13933 3407
refl 13334
law 13935
subst 13934 69 11520 13090 13936
= 1 13933
spec 13232 112 13233
subst 13938 13334 13324 13939 13936
subst 13930 13334 13931 13937 13940
subst 13930 13931 13189 13932 13941
refl 13927
law 13943
subst 13929 13324 13189 13942 13944
+ 1 13924
= 13925 13946
refl 13923
law 13948
subst 13947 69 11520 13090 13949
subst 13926 13927 13874 13945 13950
* 112 25
+ 587 531
= 13952 13953
spec 11716 5 11717
spec 13954 11496 13955
subst 13922 13923 13874 13951 13956
refl 13919
law 13958
subst 13921 13913 13874 13957 13959
+ 1 13916
= 13917 13961
= 13915 1
+ 342 12997
* 51 3409
+ 7093 13965
= 13966 1
+ 5 12997
+ 17 13965
= 13969 25
spec 56 11496 1821
refl 13968
law 13972
subst 13970 12997 11496 13971 13973
+ 1 13965
= 13966 13975
refl 13964
law 13977
subst 13976 342 5 12286 13978
subst 13967 13968 13869 13974 13979
spec 12293 11496 12294
subst 13963 13964 13869 13980 13981
refl 13914
law 13983
subst 13962 13912 13869 13982 13984
subst 13918 13919 13875 13960 13985
spec 13834 13869 13835
subst 13873 13914 13875 13986 13987
subst 13873 13875 13697 13911 13988
* 13413 1924
* 3251 13531
= 13991 12367
= 13531 1
* 3251 5
* 1957 17
= 13995 1
+ 342 148
+ 7093 146
= 13998 1
+ 5 148
+ 17 146
= 14001 25
refl 14000
law 14003
subst 14002 148 11496 12227 14004
+ 1 146
= 13998 14006
refl 13997
law 14008
subst 14007 342 5 12286 14009
subst 13999 14000 13869 14005 14010
spec 12388 5 12389
subst 13996 13997 13869 14011 14012
= 13531 12827
refl 1924
law 14015
subst 14014 246 3251 3294 14016
subst 13993 13994 13869 14013 14017
refl 13990
law 14019
subst 13992 1924 13869 14018 14020
* 1 13531
= 13684 14022
refl 13678
law 14024
subst 14023 168 13413 13855 14025
subst 13686 13990 13870 14021 14026
subst 13686 13870 13697 13989 14027
subst 13686 13697 13688 13868 14028
subst 13686 13688 6179 13694 14029
subst 13685 13678 6179 14030 14025
* 6261 1
= 14032 13557
= 1 13681
= 13681 1
* 731 246
* 14036 6179
* 738 223
* 14038 6261
* 1 6261
= 14039 14040
= 3722 13615
spec 66 731 1821
spec 14042 246 14043
refl 14037
law 14045
subst 14041 14036 6179 14044 14046
= 1 14039
* 14038 1
* 738 234
= 14049 14050
* 834 5
* 14052 1
* 834 59
= 14053 14054
all 14055
spec 86 731 1821
spec 14056 246 14057
spec 14051 6179 14058
subst 14048 14037 13679 14059 14046
subst 14035 14037 13500 14047 14060
refl 13679
law 14062
subst 14034 13679 13500 14061 14063
refl 13501
law 14065
subst 14033 13500 13679 14064 14066
subst 13683 6179 13678 14031 14067
* 13531 1
* 7809 14069
* 13684 3722
= 14070 14071
* 7828 59
* 834 1
* 231 14074
= 14073 14075
all 14076
* 5985 59
* 950 70
= 14078 14079
all 14080
all 14081
spec 593 168 1821
spec 14082 731 14083
spec 14077 1924 14084
spec 14072 13540 14085
subst 13677 13680 13501 14068 14086
refl 13561
law 14088
subst 13676 13561 13501 14087 14089
refl 13555
law 14091
subst 13675 13501 13561 14090 14092
subst 13560 13563 13546 13673 14093
+ 13552 1
= 13553 14095
refl 13551
law 14097
subst 14096 13499 13502 1821 14098
subst 13554 13555 13546 14094 14099
+ 13533 1
* 6262 14101
+ 13552 13651
= 14102 14103
* 6316 8
+ 13522 13657
= 14105 14106
all 14107
spec 74 6180 1821
spec 14108 13541 14109
spec 14104 1 14110
subst 13549 13551 13546 14100 14111
mp 13547 13548 14112
intro 14113
mp 13539 13543 14114
intro 14115
mp 13530 1821 14116
intro 14117
gen 14118
mp 13505 13521 14119
intro 14120
dne 14121
mp 13498 1821 14122
intro 14123
gen 14124
mp 13392 13489 14125
intro 14126
dne 14127
mp 13389 1821 14128
intro 14129
gen 14130
mp 218 1821 14131
intro 14132
dne 14133
intro 14134
intro 14135
intro 14136
intro 14137
gen 14138
gen 14139
gen 14140
gen 14141
mp 635 13379 14142
intro 14143
* 11491 69
= 14145 1
* 112 83
* 112 69
* 127 14148
= 14149 1
* 112 11818
* 146 148
= 1 14152
spec 13756 70 13757
refl 589
law 14155
subst 14153 589 14151 14154 14156
= 14149 1868
= 14148 1
* 17 148
= 1 14160
= 14160 1
= 14160 70
refl 11818
law 14164
subst 14163 70 12827 12947 14165
subst 14162 13322 13185 13343 14166
subst 14161 11818 13185 14167 14165
* 17 64
= 13726 1
* 1 69
= 13735 59
refl 14171
law 14173
subst 14172 69 11520 13090 14174
* 12827 5
spec 12939 5 12940
* 70 5
= 13747 12827
refl 14178
law 14180
subst 14179 70 12827 12947 14181
= 1 13747
spec 12922 5 12952
subst 14183 14178 14169 14184 14181
subst 14170 14178 14176 14182 14185
subst 14170 14176 14171 14177 14186
subst 14170 14171 13185 14175 14187
= 14148 531
refl 83
law 14190
subst 14189 59 64 12915 14191
subst 14159 14169 13185 14188 14192
subst 14159 13185 11818 14168 14193
refl 14147
law 14195
subst 14158 83 11818 14194 14196
subst 14150 14151 589 14157 14197
spec 12201 59 12204
subst 14146 14147 589 14198 14199
gen 14200
gen 14201
gen 14202
gen 14203
mp 594 14144 14204
intro 14205
spec 576 1 1821
mp 522 14207 1821
* 168 1
* 17 12824
s 14210
= 14209 14211
imp 14212 89
all 14213
imp 14214 89
s 59
* 6 14216
= 14217 580
spec 14213 14216 1821
s 64
* 193 14220
* 1 1
* 1 14222
s 14223
= 14221 14224
subst 1871 5 193 1821 1875
* 6 5
s 14227
* 8304 14228
= 14229 1
+ 14222 14223
+ 14222 14231
+ 14222 14232
+ 1 14233
+ 1 14234
+ 1 14235
+ 51 14236
+ 51 14237
* 193 193
* 193 14239
s 14240
* 6 6
* 6 14242
s 14243
= 1 14244
= 14244 1
+ 14237 51
+ 578 579
+ 578 14248
+ 578 14249
+ 5 14250
+ 5 14251
+ 5 14252
+ 51 14253
+ 14254 51
= 14255 1
+ 14236 51
+ 51 14257
+ 14253 51
+ 51 14259
= 14260 341
= 14259 1
+ 51 14235
+ 1 14263
spec 12323 14235 12325
+ 14235 51
+ 1 14266
+ 14252 51
+ 5 14268
= 14269 8
= 14268 1
+ 51 14234
+ 1 14272
spec 12323 14234 12325
+ 14234 51
+ 1 14275
+ 14251 51
+ 5 14277
= 14278 8
= 14277 1
+ 51 14233
+ 1 14281
spec 12323 14233 12325
+ 14233 51
+ 1 14284
+ 14250 51
+ 5 14286
= 14287 8
= 14286 1
+ 51 14232
+ 14222 14290
+ 578 341
+ 578 1
+ 51 14293
= 14292 14294
+ 12824 8
+ 12824 1
+ 5 14297
= 14296 14298
all 14299
spec 34 14222 1821
spec 14300 51 14301
spec 14295 14232 14302
+ 14232 51
+ 14222 14304
+ 14249 51
+ 578 14306
= 14307 14293
= 14306 1
+ 51 14231
+ 14222 14310
spec 14295 14231 14302
+ 14231 51
+ 14222 14313
+ 14248 51
+ 578 14315
= 14316 14293
= 14315 1
+ 51 14223
+ 14222 14319
spec 14295 14223 14302
+ 14223 51
+ 14222 14322
+ 579 51
+ 578 14324
= 14325 14293
+ 579 1
+ 1 579
= 14327 14328
spec 15 14223 1821
spec 14329 51 14330
refl 14323
law 14332
subst 14326 14322 14319 14331 14333
+ 14248 1
+ 578 14327
= 14335 14336
+ 12824 5
+ 14338 1
= 14339 14296
all 14340
spec 23 14222 1821
spec 14341 14223 14342
spec 14337 51 14343
subst 14318 14323 14320 14334 14344
subst 14318 14320 14310 14321 14345
refl 14314
law 14347
subst 14317 14313 14310 14346 14348
+ 14249 1
+ 578 14335
= 14350 14351
spec 14341 14231 14342
spec 14352 51 14353
subst 14309 14314 14311 14349 14354
subst 14309 14311 14290 14312 14355
refl 14305
law 14357
subst 14308 14304 14290 14356 14358
+ 14250 1
+ 578 14350
= 14360 14361
spec 14341 14232 14342
spec 14362 51 14363
subst 14289 14305 14291 14359 14364
subst 14289 14291 14281 14303 14365
refl 14285
law 14367
subst 14288 14284 14281 14366 14368
+ 14251 1
+ 5 14360
= 14370 14371
spec 22 14233 10864
spec 14372 51 14373
subst 14280 14285 14282 14369 14374
subst 14280 14282 14272 14283 14375
refl 14276
law 14377
subst 14279 14275 14272 14376 14378
+ 14252 1
+ 5 14370
= 14380 14381
spec 22 14234 10864
spec 14382 51 14383
subst 14271 14276 14273 14379 14384
subst 14271 14273 14263 14274 14385
refl 14267
law 14387
subst 14270 14266 14263 14386 14388
+ 14253 1
+ 5 14380
= 14390 14391
spec 22 14235 10864
spec 14392 51 14393
subst 14262 14267 14264 14389 14394
subst 14262 14264 14237 14265 14395
refl 14258
law 14397
subst 14261 14257 14237 14396 14398
+ 14254 1
+ 51 14390
= 14400 14401
spec 2139 14236 2140
spec 14402 51 14403
subst 14256 14258 14238 14399 14404
s 14237
= 1 14255
+ 14237 0
s 14408
+ 14254 0
s 14410
= 14411 193
add0 14237
law 14413
refl 14409
law 14415
subst 14412 14408 14237 14414 14416
addS 14237 0
law 14418
subst 14256 14409 14406 14417 14419
refl 14247
law 14421
subst 14407 14247 14406 14420 14422
= 14244 193
= 14243 1
+ 1 14222
+ 1 14426
+ 51 14427
* 341 14428
+ 5 578
+ 5 14430
+ 51 14431
* 2135 14432
= 14433 1
+ 1 14232
+ 14428 14435
+ 5 14249
+ 14432 14437
= 14438 1
+ 14427 14435
+ 51 14440
+ 14431 14437
+ 51 14442
= 14443 341
= 14442 1
+ 14426 14435
+ 1 14446
+ 14430 14437
+ 5 14448
= 14449 8
= 14448 1
+ 14222 14435
+ 1 14452
+ 578 14437
+ 5 14454
= 14455 8
+ 578 8
+ 5 14293
= 14457 14458
spec 14300 1 14301
spec 14459 14232 14460
refl 14453
law 14462
subst 14456 14452 14234 14461 14463
+ 14430 1
= 14465 14458
spec 22 14222 10864
spec 14466 14435 14467
subst 14451 14453 14235 14464 14468
refl 14447
law 14470
subst 14450 14446 14235 14469 14471
+ 14431 1
+ 5 14465
= 14473 14474
spec 22 14426 10864
spec 14475 14435 14476
subst 14445 14447 14236 14472 14477
refl 14441
law 14479
subst 14444 14440 14236 14478 14480
+ 14432 1
+ 51 14473
= 14482 14483
spec 2139 14427 2140
spec 14484 14435 14485
subst 14439 14441 14237 14481 14486
* 51 14428
* 1 14428
+ 14488 14489
* 51 14432
* 5 14432
+ 14491 14492
= 14493 1
+ 14428 14489
+ 14432 14492
= 14496 14482
= 14492 1
* 1 14427
+ 52 14499
* 5 14431
+ 10914 14501
= 14502 1
+ 1 14499
+ 5 14501
= 14505 8
= 14501 1
* 1 14426
+ 14222 14508
* 5 14430
+ 578 14510
= 14511 14293
* 5 8
+ 578 59
= 14513 14514
spec 73 1 10967
spec 14515 14222 14516
refl 14509
law 14518
subst 14512 14508 14231 14517 14519
spec 14515 14426 14516
subst 14507 14509 14232 14520 14521
refl 14504
law 14523
subst 14506 14499 14232 14522 14524
+ 1 14501
= 14502 14526
refl 14500
law 14528
subst 14527 52 1 10975 14529
subst 14503 14504 14435 14525 14530
spec 10982 14427 10983
subst 14498 14500 14435 14531 14532
refl 14495
law 14534
subst 14497 14489 14435 14533 14535
+ 1 14492
= 14493 14537
= 14491 1
* 51 14427
+ 4635 14540
* 51 14431
+ 4635 14542
= 14543 1
+ 51 14540
+ 51 14542
= 14546 341
= 14542 1
* 51 14426
+ 55 14549
* 51 14430
+ 342 14551
= 14552 1
+ 1 14549
+ 5 14551
= 14555 8
= 14551 1
* 51 14222
+ 55 14558
* 51 578
+ 342 14560
= 14561 1
+ 1 14558
+ 5 14560
= 14564 8
spec 56 14222 1821
refl 14563
law 14567
subst 14565 14558 14222 14566 14568
+ 1 14560
= 14561 14570
refl 14559
law 14572
subst 14571 55 1 11426 14573
subst 14562 14563 14426 14569 14574
spec 4805 1 4806
spec 4804 14222 14576
subst 14557 14559 14426 14575 14577
refl 14554
law 14579
subst 14556 14549 14426 14578 14580
+ 1 14551
= 14552 14582
refl 14550
law 14584
subst 14583 55 1 11426 14585
subst 14553 14554 14427 14581 14586
spec 4804 14426 14576
subst 14548 14550 14427 14587 14588
refl 14545
law 14590
subst 14547 14540 14427 14589 14591
+ 1 14542
= 14543 14593
refl 14541
law 14595
subst 14594 4635 51 4748 14596
subst 14544 14545 14428 14592 14597
spec 4801 14427 4807
subst 14539 14541 14428 14598 14599
refl 14490
law 14601
subst 14538 14488 14428 14600 14602
subst 14494 14495 14436 14536 14603
spec 4825 1 4826
spec 4824 14428 14605
subst 14434 14490 14436 14604 14606
subst 14434 14436 14237 14487 14607
* 341 14239
* 2135 14242
= 14610 4822
= 14242 1
* 341 341
* 2135 2135
= 14614 1
+ 341 14426
spec 2138 14426 13457
* 1 341
+ 4799 14618
* 51 2135
* 5 2135
+ 14620 14621
= 14622 1
+ 341 14618
+ 2135 14621
= 14625 2136
= 14621 1
+ 52 14222
+ 10914 578
+ 1 578
= 14629 14630
refl 14628
law 14632
subst 14631 52 1 10975 14633
spec 10982 1 10983
subst 14627 14628 14426 14634 14635
refl 14624
law 14637
subst 14626 14618 14426 14636 14638
+ 1 14621
= 14622 14640
= 14620 1
+ 4635 342
= 14643 1
+ 51 55
+ 51 342
= 14646 341
refl 14645
law 14648
subst 14647 55 1 11426 14649
+ 1 342
= 14643 14651
refl 4800
law 14653
subst 14652 4635 51 4748 14654
subst 14644 14645 341 14650 14655
spec 4801 1 4807
subst 14642 4800 341 14656 14657
refl 14619
law 14659
subst 14641 4799 341 14658 14660
subst 14623 14624 14616 14639 14661
spec 4824 341 14605
subst 14615 14619 14616 14662 14663
subst 14615 14616 14428 14617 14664
* 341 193
* 2135 6
= 14667 4822
refl 14666
law 14669
subst 14668 193 341 13478 14670
* 1 6
= 14242 14672
refl 14239
law 14674
subst 14673 193 341 13478 14675
subst 14612 14666 14613 14671 14676
subst 14612 14613 14428 14665 14677
refl 14609
law 14679
subst 14611 14239 14428 14678 14680
* 1 14242
= 14243 14682
refl 14240
law 14684
subst 14683 193 341 13478 14685
subst 14425 14609 14429 14681 14686
subst 14425 14429 14237 14608 14687
refl 14241
law 14689
subst 14424 14240 14237 14688 14690
subst 14246 14406 14247 14423 14691
subst 14246 14247 14238 14405 14692
subst 14245 14241 14238 14693 14690
+ 51 14426
* 4776 14695
+ 51 2135
+ 51 14430
* 14697 14698
= 14699 1
+ 1 14435
+ 51 14701
+ 14695 14702
+ 5 14437
+ 51 14704
+ 14698 14705
= 14706 1
+ 14426 14702
+ 51 14708
+ 14430 14705
+ 51 14710
= 14711 341
= 14710 1
+ 14222 14702
+ 1 14714
+ 578 14705
+ 5 14716
= 14717 8
= 14716 1
+ 14222 14701
+ 51 14720
+ 578 14704
+ 51 14722
= 14723 341
= 14722 1
spec 14459 14435 14460
subst 14725 14453 14235 14464 14726
refl 14721
law 14728
subst 14724 14720 14235 14727 14729
spec 14295 14701 14302
subst 14719 14721 14263 14730 14731
refl 14715
law 14733
subst 14718 14714 14263 14732 14734
spec 14466 14702 14467
subst 14713 14715 14264 14735 14736
subst 14713 14264 14237 14265 14737
refl 14709
law 14739
subst 14712 14708 14237 14738 14740
+ 14698 1
+ 51 14465
= 14742 14743
spec 2139 14426 2140
spec 14744 14702 14745
subst 14707 14709 14238 14741 14746
* 51 14695
* 341 14695
+ 14748 14749
* 51 14698
* 2135 14698
+ 14751 14752
= 14753 1
+ 14695 14749
+ 14698 14752
= 14756 14742
= 14752 1
+ 1 14231
+ 14695 14759
+ 5 14248
+ 14698 14761
= 14762 1
+ 14426 14759
+ 51 14764
+ 14430 14761
+ 51 14766
= 14767 341
= 14766 1
+ 14222 14759
+ 1 14770
+ 578 14761
+ 5 14772
= 14773 8
spec 14459 14231 14460
refl 14771
law 14776
subst 14774 14770 14435 14775 14777
spec 14466 14759 14467
subst 14769 14771 14701 14778 14779
refl 14765
law 14781
subst 14768 14764 14701 14780 14782
spec 14744 14759 14745
subst 14763 14765 14702 14783 14784
* 1 14695
+ 14748 14786
* 5 14698
+ 14751 14788
= 14789 1
+ 14695 14786
+ 14698 14788
= 14792 14742
= 14788 1
+ 52 14508
+ 10914 14510
= 14796 1
+ 1 14508
+ 5 14510
= 14799 8
refl 14798
law 14801
subst 14800 14508 14231 14517 14802
+ 1 14510
= 14796 14804
refl 14795
law 14806
subst 14805 52 1 10975 14807
subst 14797 14798 14759 14803 14808
spec 10982 14426 10983
subst 14794 14795 14759 14809 14810
refl 14791
law 14812
subst 14793 14786 14759 14811 14813
+ 1 14788
= 14789 14815
= 14751 1
+ 4635 14549
+ 4635 14551
= 14819 1
+ 51 14549
+ 51 14551
= 14822 341
refl 14821
law 14824
subst 14823 14549 14426 14578 14825
= 14819 14582
refl 14818
law 14828
subst 14827 4635 51 4748 14829
subst 14820 14821 14695 14826 14830
spec 4801 14426 4807
subst 14817 14818 14695 14831 14832
refl 14787
law 14834
subst 14816 14748 14695 14833 14835
subst 14790 14791 14760 14814 14836
spec 4824 14695 14605
subst 14758 14787 14760 14837 14838
subst 14758 14760 14702 14785 14839
refl 14755
law 14841
subst 14757 14749 14702 14840 14842
+ 1 14752
= 14753 14844
refl 14750
law 14846
subst 14845 14748 14695 14833 14847
subst 14754 14755 14703 14843 14848
* 14697 1
+ 55 4822
= 14850 14851
spec 4825 341 4826
spec 14852 14695 14853
subst 14700 14750 14703 14849 14854
subst 14700 14703 14238 14747 14855
* 193 1
s 14857
* 4776 14858
* 14697 14228
= 14860 14850
= 14228 1
+ 14426 51
+ 14430 51
= 14864 1
+ 51 14222
+ 1 14866
spec 12323 14222 12325
+ 14222 51
+ 1 14869
+ 578 51
+ 5 14871
= 14872 8
= 14293 14630
spec 15 14222 1821
spec 14874 51 14875
refl 14870
law 14877
subst 14873 14869 14866 14876 14878
spec 14466 51 14467
subst 14865 14870 14867 14879 14880
subst 14865 14867 14695 14868 14881
s 14426
= 1 14864
+ 14426 0
s 14885
+ 14430 0
s 14887
= 14888 193
add0 14426
law 14890
refl 14886
law 14892
subst 14889 14885 14426 14891 14893
addS 14426 0
law 14895
subst 14865 14886 14883 14894 14896
refl 14863
law 14898
subst 14884 14863 14883 14897 14899
= 14228 193
= 14227 1
* 341 1
* 2135 5
= 14904 1
+ 55 14222
+ 342 578
= 14907 14630
refl 14906
law 14909
subst 14908 55 1 11426 14910
spec 4824 1 14605
subst 14905 14906 14426 14911 14912
= 14227 64
refl 14857
law 14915
subst 14914 193 341 13478 14916
subst 14902 14903 14426 14913 14917
refl 14858
law 14919
subst 14901 14857 14426 14918 14920
subst 14862 14883 14863 14900 14921
subst 14862 14863 14695 14882 14922
refl 14859
law 14924
subst 14861 14858 14695 14923 14925
* 1 14228
= 14229 14927
s 193
= 8304 1
+ 341 51
+ 2135 51
= 14932 1
+ 51 4937
+ 51 13429
= 14935 341
refl 14934
law 14937
subst 14936 4937 341 13462 14938
spec 2138 51 13457
subst 14933 14934 4776 14939 14940
s 341
= 1 14932
+ 341 0
s 14944
+ 2135 0
s 14946
= 14947 193
add0 341
law 14949
refl 14945
law 14951
subst 14948 14944 341 14950 14952
addS 341 0
law 14954
subst 14933 14945 14942 14953 14955
refl 14931
law 14957
subst 14943 14931 14942 14956 14958
= 8304 193
refl 14929
law 14961
subst 14960 193 341 13478 14962
subst 14930 14942 14931 14959 14963
subst 14930 14931 4776 14941 14964
* 14929 14858
refl 14966
law 14967
subst 14928 14929 4776 14965 14968
subst 14230 14859 14696 14926 14969
subst 14230 14696 14238 14856 14970
subst 14230 14238 14241 14694 14971
subst 14225 193 5 14226 14972
mp 14218 14219 14973
intro 14974
mp 14215 1821 14975
intro 14976
gen 14977
mp 196 14208 14978
intro 14979
dne 14980
intro 14981
gen 14982
mp 586 14206 14983
intro 14984
spec 198 1 1821
= 0 1
imp 14987 89
imp 522 14988
spec 189 0 1821
spec 14989 1 14990
mp 522 14991 1821
subst 1880 1 0 1821 1884
mp 14987 14992 14993
intro 14994
mp 192 14986 14995
intro 14996
gen 14997
mp 577 14985 14998
intro 14999
= 8 246
imp 15001 89
all 15002
imp 15003 89
imp 15004 561
imp 522 15005
all 15006
imp 15007 565
imp 15008 89
imp 15009 89
imp 522 15010
imp 15011 89
imp 15012 89
all 15013
imp 15014 89
imp 573 15015
all 15016
= 8 0
imp 15018 89
all 15019
imp 15020 89
imp 15021 561
imp 522 15022
all 15023
imp 15024 200
imp 15025 89
imp 15026 89
imp 522 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
ind 573
= 59 168
imp 15034 89
all 15035
imp 15036 89
imp 15021 15037
imp 522 15038
all 15039
imp 102 89
imp 15040 15041
imp 15042 89
imp 15043 89
imp 490 15044
imp 15045 89
spec 15030 193 1821
mp 490 1821 13394
= 341 0
imp 15049 89
all 15050
imp 15051 89
spec 181 0 1821
imp 108 522
imp 518 15054
all 15055
spec 125 51 1821
spec 15056 1 15057
spec 15055 0 15058
mp 522 15059 1821
mp 15021 15060 1821
mp 15052 15053 15061
intro 15062
dne 15063
intro 15064
intro 15065
gen 15066
mp 15040 1821 15067
mp 102 15068 10226
intro 15069
mp 15043 15048 15070
intro 15071
mp 15046 15047 15072
intro 15073
mp 15032 15033 15074
= 8 223
imp 15076 89
all 15077
imp 15078 89
imp 15079 561
imp 522 15080
all 15081
imp 780 89
imp 15082 15083
imp 15084 89
imp 15085 89
imp 522 15086
imp 15087 89
imp 15088 89
all 15089
imp 15090 89
* 5 168
= 341 15092
imp 15093 89
all 15094
imp 15095 89
* 17 246
= 59 15097
imp 15098 89
all 15099
imp 15100 89
imp 15004 15101
imp 522 15102
all 15103
= 113 15092
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
imp 15104 15109
imp 15110 89
imp 15111 89
imp 15096 15112
imp 15113 89
spec 15089 14672 1821
= 341 168
imp 15116 89
all 15117
imp 15118 89
spec 529 1 1821
spec 528 6 15120
mp 522 15121 1821
spec 490 5 1821
mp 15119 15122 15123
mp 15096 1821 15124
= 1 168
imp 15126 89
= 70 112
imp 15128 89
all 15129
imp 15130 89
= 70 148
imp 15132 89
all 15133
imp 15134 89
imp 15131 15135
spec 542 1 1821
spec 541 5 15137
spec 15136 168 15138
imp 602 650
imp 522 15140
spec 15141 1 1821
mp 522 15142 1821
spec 544 17 12706
spec 209 168 12704
mp 15004 15145 1821
mp 15127 15146 1821
mp 263 15144 15147
mp 557 15143 15148
mp 561 15139 15149
mp 15101 1821 15150
intro 15151
= 64 15092
spec 15099 5 1821
= 12827 15097
subst 1880 1 168 1821 1884
* 1 246
= 251 15157
spec 66 168 1821
spec 15158 5 15159
subst 15155 168 1 15156 15160
mp 15153 15154 15161
intro 15162
mp 15101 1821 15163
intro 15164
mp 15127 15152 15165
intro 15166
dne 15167
intro 15168
intro 15169
gen 15170
mp 15104 1821 15171
= 8 15092
imp 15173 89
all 15174
imp 15175 89
spec 9323 1 9324
spec 10401 14672 15177
mp 121 15178 1821
spec 552 1 1821
spec 551 6 15180
mp 15119 15181 15123
mp 15176 15179 15182
mp 15108 15172 15183
intro 15184
mp 15111 15125 15185
intro 15186
mp 15114 15115 15187
intro 15188
intro 15189
mp 121 1821 1821
intro 15191
intro 15192
mp 566 1821 15193
intro 15194
dne 15195
mp 121 15190 15196
intro 15197
mp 564 1821 1821
intro 15199
intro 15200
mp 566 1821 15201
intro 15202
dne 15203
mp 564 15198 15204
intro 15205
mp 567 1821 1821
intro 15207
intro 15208
mp 569 1821 15209
intro 15210
dne 15211
mp 567 15206 15212
intro 15213
mp 569 1821 9486
intro 15215
dne 15216
mp 522 15214 15217
intro 15218
mp 570 15219 1821
mp 15091 1821 15220
intro 15221
gen 15222
mp 572 1821 15223
intro 15224
dne 15225
intro 15226
gen 15227
mp 15017 15075 15228
gen 15229
mp 575 15000 15230
intro 15231
+ 1891 1
= 15233 69
imp 15234 89
all 15235
imp 15236 89
= 25 1891
imp 15238 89
all 15239
imp 15240 89
= 113 1886
imp 15242 89
all 15243
imp 15244 89
+ 1886 1
= 15246 5
imp 15247 89
all 15248
imp 15249 89
imp 15250 121
imp 15245 15251
spec 10402 10914 10403
spec 15252 59 15253
= 5 10914
imp 5357 121
spec 110 5 1821
spec 15256 10914 15257
= 1 1891
refl 10914
law 15260
subst 15259 10914 5 10939 15261
mp 15255 15258 15262
mp 15241 15254 15263
= 15246 148
imp 15265 89
all 15266
imp 15267 89
imp 522 15268
imp 12514 15269
= 147 2033
imp 15271 89
all 15272
imp 15273 89
imp 108 15274
imp 10451 15275
all 15276
= 1963 112
imp 15278 89
all 15279
imp 15280 89
+ 2777 1
= 15282 148
imp 15283 89
all 15284
imp 15285 89
imp 108 15286
imp 15281 15287
all 15288
all 15289
spec 157 5 1821
spec 15290 5 15291
spec 15277 51 15292
spec 15270 1 15293
mp 9521 15294 9523
mp 522 15295 1821
mp 15237 15264 15296
intro 15297
gen 15298
gen 15299
mp 553 15232 15300
intro 15301
+ 13431 1
= 15303 13429
imp 15304 89
all 15305
imp 15306 89
= 11585 18
imp 15308 89
all 15309
imp 15310 89
imp 15311 10399
all 15312
spec 166 5 1821
spec 15313 1 15314
spec 164 51 15315
= 169 13429
imp 15317 89
all 15318
imp 15319 89
= 15303 168
imp 15321 89
all 15322
imp 15323 89
+ 3276 1
= 15325 246
imp 15326 89
all 15327
imp 15328 89
= 15325 5
imp 15330 89
all 15331
imp 15332 89
imp 9586 15333
imp 15329 15334
+ 1962 1
= 15336 17
imp 15337 89
all 15338
imp 15339 89
= 15336 5
imp 15341 89
all 15342
imp 15343 89
imp 108 15344
imp 15340 15345
all 15346
spec 125 13429 1821
spec 15347 6 15348
spec 15335 4937 15349
= 13429 6
imp 13433 15333
spec 110 13429 1821
spec 15352 6 15353
refl 6
law 15355
subst 15126 6 2135 13450 15356
subst 13433 2135 6 15357 13430
mp 15351 15354 15358
mp 15324 15350 15359
= 7 13429
imp 15361 89
all 15362
imp 15363 89
= 419 168
imp 15365 89
all 15366
imp 15367 89
imp 186 9586
imp 15368 15369
spec 9595 193 9596
spec 15370 4937 15371
mp 173 15372 1821
= 193 4937
imp 13460 186
spec 110 193 1821
spec 15375 4937 15376
subst 13463 4937 341 13462 13476
subst 13460 341 4937 15378 13478
mp 15374 15377 15379
mp 15364 15373 15380
mp 15320 15360 15381
mp 15307 15316 15382
intro 15383
gen 15384
gen 15385
mp 546 15302 15386
intro 15387
= 1868 587
imp 15389 89
all 15390
imp 15391 89
* 112 64
= 15393 69
spec 15390 64 1821
* 127 11520
= 15396 1
* 531 5
* 2033 17
= 15399 12827
refl 15398
law 15401
subst 15400 531 17 1821 15402
= 1 15399
spec 12202 1 12203
spec 11748 5 15405
subst 15404 15398 15393 15406 15402
subst 15397 15398 69 15403 15407
mp 15394 15395 15408
intro 15409
mp 15392 1821 15410
intro 15411
gen 15412
mp 534 1821 15413
intro 15414
dne 15415
intro 15416
gen 15417
gen 15418
gen 15419
mp 543 15388 15420
intro 15421
+ 4635 1
= 15423 69
imp 15424 89
all 15425
imp 15426 89
= 341 4635
imp 15428 89
all 15429
imp 15430 89
= 15423 5
imp 15432 89
all 15433
imp 15434 89
imp 15435 522
imp 15431 15436
spec 15056 4635 15057
spec 15437 59 15438
= 51 4635
= 51 1
imp 15441 522
spec 110 51 1821
spec 15442 4635 15443
= 1 4635
refl 4635
law 15446
subst 15445 4635 51 4748 15447
mp 15440 15444 15448
mp 15431 15439 15449
= 15423 148
imp 15451 89
all 15452
imp 15453 89
imp 522 15454
imp 712 15455
= 10466 2033
imp 15457 89
all 15458
imp 15459 89
imp 108 15460
imp 598 15461
all 15462
spec 10481 5 10482
spec 15463 51 15464
spec 15456 1 15465
mp 518 15466 1821
mp 522 15467 1821
mp 15427 15450 15468
intro 15469
intro 15470
gen 15471
gen 15472
mp 530 15422 15473
intro 15474
imp 301 89
all 15476
+ 689 5
= 15478 17
imp 15479 89
all 15480
imp 15481 89
imp 15482 89
imp 325 15483
imp 15484 89
imp 15485 89
all 15486
imp 15487 89
* 193 5
spec 502 15489 1821
spec 15488 17 15490
imp 333 89
all 15492
imp 15493 89
spec 15492 1 1821
= 15478 225
imp 15496 89
all 15497
imp 15498 89
imp 15499 89
imp 325 15500
imp 15501 89
imp 15502 333
* 615 1
+ 15504 5
= 15505 731
imp 15506 89
all 15507
imp 15508 89
imp 15509 89
imp 9183 15510
imp 15511 89
imp 15512 9561
all 15513
= 294 738
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
imp 283 15519
imp 15520 89
= 738 285
imp 15522 89
all 15523
imp 15524 89
imp 15525 89
imp 283 15526
imp 15527 89
imp 15521 15528
all 15529
all 15530
spec 507 112 1821
spec 15531 17 15532
spec 15514 5 15533
spec 15503 1 15534
mp 301 15535 1821
mp 292 15495 15536
intro 15537
mp 15494 1821 15538
intro 15539
gen 15540
mp 15477 15491 15541
intro 15542
dne 15543
gen 15544
gen 15545
gen 15546
mp 514 15475 15547
intro 15548
mp 283 1821 1821
intro 15550
intro 15551
mp 300 1821 15552
intro 15553
dne 15554
mp 283 1821 15555
mp 298 1821 1821
intro 15557
intro 15558
mp 300 1821 15559
intro 15560
dne 15561
spec 316 1 1821
+ 10336 17
= 15564 42
= 689 313
spec 66 279 1821
spec 15566 1 15567
refl 294
law 15569
subst 15565 293 284 15568 15570
= 1 15564
subst 15572 294 127 1821 15570
subst 6652 294 285 15571 15573
mp 286 15563 15574
intro 15575
mp 318 1821 15576
intro 15577
gen 15578
mp 297 15562 15579
intro 15580
dne 15581
mp 289 15556 15582
intro 15583
intro 15584
gen 15585
gen 15586
gen 15587
gen 15588
mp 508 15549 15589
intro 15590
= 264 168
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
imp 263 15596
imp 15597 89
imp 15598 89
all 15599
imp 15600 89
imp 501 15601
all 15602
= 7 168
imp 15604 89
all 15605
imp 15606 89
+ 14209 5
= 15608 0
imp 15609 89
all 15610
imp 15611 89
imp 15612 89
imp 15607 15613
imp 15614 89
imp 15615 89
all 15616
imp 15617 89
ind 501
+ 58 0
= 15620 0
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
imp 490 15625
imp 15626 89
spec 15616 0 1821
* 193 0
+ 15629 0
= 15630 0
spec 15622 0 1821
* 6 0
+ 15633 0
= 15634 1
mul0 193
law 15636
add0 15629
law 15638
subst 15635 15629 0 15637 15639
mp 15631 15632 15640
intro 15641
mp 15624 15048 15642
intro 15643
mp 15627 15628 15644
intro 15645
mp 15618 15619 15646
+ 234 5
= 15648 246
imp 15649 89
all 15650
imp 15651 89
imp 15652 89
imp 12492 15653
imp 15654 89
imp 15655 89
all 15656
imp 15657 89
mp 495 1821 1821
intro 15659
intro 15660
mp 497 1821 15661
intro 15662
dne 15663
+ 13604 5
= 15665 223
imp 15666 89
all 15667
imp 15668 89
imp 15669 89
imp 12583 15670
imp 15671 89
imp 15672 89
all 15673
imp 15674 89
= 6 246
imp 15676 89
+ 5019 1
= 15678 223
imp 15679 89
all 15680
imp 15681 89
+ 234 168
= 15683 246
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
imp 15682 15688
imp 15689 89
spec 15673 6 1821
imp 13428 89
= 375 5
imp 15693 89
all 15694
imp 15695 89
imp 15692 15696
imp 9586 15697
spec 210 6 1821
spec 15698 246 15699
mp 9529 15700 1821
mp 15677 15701 1821
mp 15682 1821 15702
+ 251 6
= 15704 168
spec 15685 1 1821
+ 231 168
= 15707 1
s 264
+ 231 17
s 15710
= 15711 193
refl 15709
law 15713
subst 15712 264 17 1821 15714
addS 251 5
law 15716
subst 15708 15709 168 15715 15717
mp 15705 15706 15718
intro 15719
mp 15687 15703 15720
intro 15721
mp 15690 15691 15722
intro 15723
mp 15675 1821 15724
intro 15725
+ 234 0
= 15727 246
imp 15728 89
all 15729
imp 15730 89
imp 15731 89
imp 10455 15732
imp 15733 89
spec 15673 0 1821
spec 490 112 1821
mp 10455 1821 15736
* 246 193
+ 15738 0
= 15739 168
spec 15729 193 1821
* 223 6
+ 15742 0
= 15743 1
+ 251 246
+ 231 223
= 15746 1
+ 64 1
+ 64 168
= 15748 15749
= 1 223
subst 15126 6 246 1821 15356
refl 246
law 15753
subst 15751 246 6 15752 15754
+ 58 6
refl 15756
law 15757
subst 15750 6 246 15755 15758
subst 15747 15704 168 15718 15759
mulS 246 1
law 15761
add0 15738
law 15763
subst 15744 15738 15745 15762 15764
subst 15744 15745 168 15760 15765
mp 15740 15741 15766
intro 15767
mp 15731 15737 15768
intro 15769
mp 15734 15735 15770
intro 15771
mp 15675 1821 15772
intro 15773
mp 15677 15726 15774
intro 15775
dne 15776
mp 15675 1821 15777
intro 15778
gen 15779
mp 494 15664 15780
intro 15781
dne 15782
intro 15783
mp 263 1821 1821
intro 15785
intro 15786
mp 497 1821 15787
intro 15788
dne 15789
mp 263 15784 15790
mp 15658 1821 15791
intro 15792
gen 15793
mp 500 1821 15794
intro 15795
dne 15796
intro 15797
gen 15798
mp 15603 15647 15799
gen 15800
mp 503 15591 15801
intro 15802
imp 97 490
spec 175 0 1821
spec 15804 1 15805
mp 97 15806 12474
gen 15807
mp 491 15803 15808
intro 15809
= 5 51
= 17 51
= 224 7109
imp 15813 89
all 15814
imp 15815 89
+ 7114 127
= 112 15817
imp 15818 89
all 15819
imp 15820 89
imp 15821 89
imp 15816 15822
imp 15823 89
imp 7681 5848
imp 15824 15825
= 169 6165
imp 15827 89
all 15828
imp 15829 89
+ 6170 17
= 127 15831
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
imp 15830 15836
imp 15837 89
= 7 6165
imp 15839 89
all 15840
imp 15841 89
+ 6170 5
= 127 15843
imp 15844 89
all 15845
imp 15846 89
imp 15847 89
imp 15842 15848
imp 15849 89
imp 15850 104
imp 15838 15851
all 15852
= 731 326
imp 15854 89
all 15855
imp 15856 89
imp 15857 89
imp 325 15858
imp 15859 89
imp 15860 104
imp 7532 15861
all 15862
all 15863
all 15864
spec 339 5 1821
spec 15865 1 15866
spec 337 51 15867
spec 15853 17 15868
spec 15826 51 15869
mp 468 15870 1821
mp 373 15871 1821
intro 15872
mp 468 1821 1821
intro 15874
intro 15875
mp 470 1821 15876
intro 15877
dne 15878
mp 468 15873 15879
intro 15880
mp 456 1821 1821
intro 15882
intro 15883
mp 470 1821 15884
intro 15885
dne 15886
mp 456 15881 15887
intro 15888
mp 471 1821 1821
intro 15890
intro 15891
mp 473 1821 15892
intro 15893
dne 15894
mp 471 15889 15895
intro 15896
mp 473 1821 6883
intro 15898
dne 15899
mp 373 15897 15900
intro 15901
mp 474 1821 1821
intro 15903
intro 15904
mp 476 1821 15905
intro 15906
dne 15907
mp 474 15902 15908
intro 15909
mp 476 1821 6899
intro 15911
dne 15912
mp 356 15910 15913
intro 15914
mp 477 15915 1821
mp 15812 1821 15916
intro 15917
gen 15918
mp 479 1821 15919
intro 15920
dne 15921
mp 15811 1821 15922
intro 15923
gen 15924
mp 482 1821 15925
intro 15926
dne 15927
intro 15928
gen 15929
mp 486 15810 15930
intro 15931
= 5 0
= 17 0
= 224 7094
imp 15935 89
all 15936
imp 15937 89
+ 7099 127
= 112 15939
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
imp 15938 15944
imp 15945 89
imp 7623 5848
imp 15946 15947
= 169 6150
imp 15949 89
all 15950
imp 15951 89
+ 6155 17
= 127 15953
imp 15954 89
all 15955
imp 15956 89
imp 15957 89
imp 15952 15958
imp 15959 89
= 7 6150
imp 15961 89
all 15962
imp 15963 89
+ 6155 5
= 127 15965
imp 15966 89
all 15967
imp 15968 89
imp 15969 89
imp 15964 15970
imp 15971 89
imp 15972 104
imp 15960 15973
all 15974
spec 337 0 15867
spec 15975 17 15976
spec 15948 0 15977
mp 431 15978 1821
mp 356 15979 1821
intro 15980
mp 431 1821 1821
intro 15982
intro 15983
mp 433 1821 15984
intro 15985
dne 15986
mp 431 15981 15987
intro 15988
mp 418 1821 1821
intro 15990
intro 15991
mp 433 1821 15992
intro 15993
dne 15994
mp 418 15989 15995
intro 15996
mp 434 1821 1821
intro 15998
intro 15999
mp 436 1821 16000
intro 16001
dne 16002
mp 434 15997 16003
intro 16004
mp 436 1821 6883
intro 16006
dne 16007
mp 373 16005 16008
intro 16009
mp 437 1821 1821
intro 16011
intro 16012
mp 439 1821 16013
intro 16014
dne 16015
mp 437 16010 16016
intro 16017
mp 439 1821 6899
intro 16019
dne 16020
mp 356 16018 16021
intro 16022
mp 440 16023 1821
mp 15934 1821 16024
intro 16025
gen 16026
mp 442 1821 16027
intro 16028
dne 16029
mp 15933 1821 16030
intro 16031
gen 16032
mp 445 1821 16033
intro 16034
dne 16035
intro 16036
gen 16037
mp 448 15932 16038
intro 16039
+ 689 17
= 16041 225
imp 16042 89
all 16043
imp 16044 89
imp 16045 89
imp 312 16046
imp 16047 89
+ 10507 112
= 16049 731
imp 16050 89
all 16051
imp 16052 89
imp 16053 89
imp 10317 16054
imp 16055 89
+ 10507 5
= 16057 731
imp 16058 89
all 16059
imp 16060 89
imp 16061 89
imp 8018 16062
imp 16063 89
imp 16064 5357
imp 16056 16065
+ 10519 17
= 16067 738
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
imp 9692 16072
imp 16073 89
= 7 9688
imp 16075 89
all 16076
imp 16077 89
+ 10519 5
= 16079 738
imp 16080 89
all 16081
imp 16082 89
imp 16083 89
imp 16078 16084
imp 16085 89
imp 16086 104
imp 16074 16087
all 16088
= 252 834
imp 16090 89
all 16091
imp 16092 89
imp 16093 89
imp 250 16094
imp 16095 89
= 264 834
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
imp 263 16101
imp 16102 89
imp 16103 104
imp 16096 16104
all 16105
all 16106
spec 276 127 1821
spec 16107 278 16108
spec 16089 5 16109
spec 16066 1 16110
imp 8027 16064
+ 10541 5
= 16113 738
imp 16114 89
all 16115
imp 16116 89
imp 16117 89
imp 737 16118
imp 16119 89
imp 747 16120
all 16121
= 834 285
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 283 16127
imp 16128 89
= 294 834
imp 16130 89
all 16131
imp 16132 89
imp 16133 89
imp 283 16134
imp 16135 89
imp 16129 16136
all 16137
all 16138
spec 305 127 1821
spec 16139 112 16140
spec 16122 17 16141
spec 16112 5 16142
mp 321 16143 1821
mp 16048 16111 16144
spec 16112 1 16142
mp 333 16146 1821
mp 15502 16145 16147
intro 16148
intro 16149
gen 16150
gen 16151
gen 16152
gen 16153
gen 16154
mp 340 16040 16155
intro 16156
mp 291 1821 15552
intro 16158
dne 16159
mp 283 1821 16160
spec 16043 1 1821
= 15564 1
subst 16163 285 127 10256 15571
mp 295 16162 16164
intro 16165
mp 16045 1821 16166
intro 16167
gen 16168
mp 288 10249 16169
intro 16170
dne 16171
mp 298 16161 16172
intro 16173
intro 16174
gen 16175
gen 16176
gen 16177
gen 16178
mp 306 16157 16179
intro 16180
imp 236 89
all 16182
= 232 15710
= 2050 5551
imp 16185 5543
= 1964 13
= 225 5
imp 16187 16188
all 16189
spec 46 112 1821
spec 16190 17 16191
spec 16186 231 16192
+ 5985 127
= 16194 1
+ 13604 112
+ 5985 112
= 16196 16197
imp 557 5357
imp 121 16199
spec 214 5 1821
spec 16200 1 16201
= 419 226
imp 16203 89
all 16204
imp 16205 89
= 224 1082
imp 16207 89
all 16208
imp 16209 89
+ 950 112
= 16211 731
+ 13604 127
= 16213 731
imp 16214 204
imp 16212 16215
imp 16210 16216
= 1370 902
imp 16218 89
all 16219
imp 16220 89
+ 1083 127
= 16222 738
* 1082 1
+ 16224 225
= 16225 738
imp 16226 204
imp 16223 16227
imp 16221 16228
all 16229
= 1923 980
imp 16231 89
all 16232
imp 16233 89
+ 2223 225
= 16235 834
* 902 1
+ 16237 17
= 16238 834
imp 16239 204
imp 16236 16240
imp 16234 16241
all 16242
all 16243
= 224 1113
imp 16245 89
all 16246
imp 16247 89
+ 2262 112
= 16249 867
* 980 1
+ 16251 17
= 16252 867
imp 16253 204
imp 16250 16254
imp 16248 16255
all 16256
all 16257
all 16258
= 232 1720
= 235 1720
imp 16261 204
imp 16260 16262
imp 230 16263
all 16264
all 16265
all 16266
all 16267
spec 244 225 1821
spec 16268 127 16269
spec 16259 17 16270
spec 16244 112 16271
spec 16230 1 16272
spec 16217 5 16273
mp 16206 16274 1821
mp 236 16275 1821
mp 233 16276 1821
mp 108 16202 16277
= 1370 1082
imp 16279 89
all 16280
imp 16281 89
= 16194 731
= 16196 731
imp 16284 557
imp 16283 16285
imp 16282 16286
= 1923 902
imp 16288 89
all 16289
imp 16290 89
+ 1083 225
= 16292 738
+ 16224 127
= 16294 738
imp 16295 204
imp 16293 16296
imp 16291 16297
all 16298
= 2261 980
imp 16300 89
all 16301
imp 16302 89
+ 2223 731
= 16304 834
imp 16305 16240
imp 16303 16306
all 16307
all 16308
spec 16259 112 16270
spec 16309 17 16310
spec 16299 5 16311
spec 16287 1 16312
mp 230 16313 1821
mp 233 16314 1821
mp 236 16315 1821
mp 204 16278 16316
subst 1871 5 1 16317 1875
subst 1880 1 5 16318 1884
refl 15710
law 16320
subst 16198 5 1 16319 16321
= 1 16211
refl 235
law 16324
subst 16323 235 225 1821 16325
subst 5545 235 15710 16322 16326
subst 16195 225 15710 16327 1821
mp 16184 16193 16328
mp 5411 1821 16329
intro 16330
gen 16331
mp 16183 1821 16332
intro 16333
dne 16334
mp 37 1821 16335
intro 16336
gen 16337
mp 255 1821 16338
intro 16339
dne 16340
intro 16341
mp 268 1821 1821
intro 16343
intro 16344
mp 270 1821 16345
intro 16346
dne 16347
mp 268 16342 16348
intro 16349
mp 270 1821 15787
intro 16351
dne 16352
mp 263 16350 16353
intro 16354
mp 271 16355 1821
intro 16356
mp 256 1821 1821
intro 16358
intro 16359
mp 258 1821 16360
intro 16361
dne 16362
mp 256 16357 16363
intro 16364
mp 250 1821 1821
intro 16366
intro 16367
mp 258 1821 16368
intro 16369
dne 16370
mp 250 16365 16371
intro 16372
mp 259 16373 1821
intro 16374
intro 16375
gen 16376
gen 16377
gen 16378
gen 16379
mp 277 16181 16380
intro 16381
s 16194
+ 16383 1
= 16384 16194
imp 16385 89
all 16386
imp 16387 89
spec 181 232 1821
+ 16211 1
= 16390 16194
imp 16391 89
all 16392
imp 16393 89
= 16384 16211
imp 16395 89
all 16396
imp 16397 89
+ 6230 225
s 16399
+ 16400 1
* 1082 17
+ 16402 127
= 16401 16403
imp 16404 89
all 16405
imp 16406 89
+ 16403 1
= 16408 5
imp 16409 89
all 16410
imp 16411 89
= 16401 5
imp 16413 89
all 16414
imp 16415 89
imp 16412 16416
imp 16407 16417
+ 6729 731
s 16419
+ 16420 1
= 16421 17
imp 16422 89
all 16423
imp 16424 89
= 16421 5
imp 16426 89
all 16427
imp 16428 89
imp 108 16429
imp 16425 16430
all 16431
s 232
spec 125 16433 1821
spec 16432 235 16434
spec 16418 232 16435
+ 5985 226
+ 16437 1
= 16438 16211
imp 16439 89
all 16440
imp 16441 89
= 16384 16437
imp 16443 89
all 16444
imp 16445 89
+ 6230 1082
= 16401 16447
imp 16448 89
all 16449
imp 16450 89
+ 16447 1
= 16452 5
imp 16453 89
all 16454
imp 16455 89
imp 16456 16416
imp 16451 16457
spec 16432 15746 16434
spec 16458 235 16459
+ 5985 223
+ 16461 1
= 16462 16437
imp 16463 89
all 16464
imp 16465 89
= 16384 16461
imp 16467 89
all 16468
imp 16469 89
+ 6230 226
= 16401 16471
imp 16472 89
all 16473
imp 16474 89
+ 16471 1
= 16476 5
imp 16477 89
all 16478
imp 16479 89
imp 16480 16416
imp 16475 16481
+ 231 246
spec 16432 16483 16434
spec 16482 15746 16484
= 16433 16483
= 16383 1
imp 16487 16416
spec 110 16433 1821
spec 16488 16483 16489
= 1 16461
addS 231 112
law 16492
refl 16483
law 16494
subst 16491 16483 16433 16493 16495
mp 16486 16490 16496
mp 16470 16485 16497
+ 5985 1
= 16499 5985
imp 16500 89
all 16501
imp 16502 89
+ 6230 1
= 16504 6230
imp 16505 89
all 16506
imp 16507 89
+ 6230 5
= 16476 16509
imp 16510 89
all 16511
imp 16512 89
imp 8217 16513
imp 16508 16514
+ 6729 1
= 16516 6729
imp 16517 89
all 16518
imp 16519 89
+ 6729 17
+ 16521 1
+ 6729 5
= 16522 16523
imp 16524 89
all 16525
imp 16526 89
imp 108 16527
imp 16520 16528
all 16529
+ 6779 1
= 16531 112
imp 16532 89
all 16533
imp 16534 89
+ 6779 17
+ 16536 1
= 16537 135
imp 16538 89
all 16539
imp 16540 89
imp 108 16541
imp 16535 16542
all 16543
all 16544
spec 144 231 1821
spec 16545 231 16546
spec 16530 246 16547
spec 16515 223 16548
spec 92 231 1821
mp 16503 16549 16550
mp 230 16551 1821
mp 16466 16498 16552
mp 16446 16460 16553
+ 950 1
= 16555 16211
imp 16556 89
all 16557
imp 16558 89
= 16438 950
imp 16560 89
all 16561
imp 16562 89
= 16452 16402
imp 16564 89
all 16565
imp 16566 89
+ 16402 1
= 16568 5
imp 16569 89
all 16570
imp 16571 89
imp 16572 16456
imp 16567 16573
+ 6729 902
+ 16575 1
= 16576 17
imp 16577 89
all 16578
imp 16579 89
= 16576 5
imp 16581 89
all 16582
imp 16583 89
imp 108 16584
imp 16580 16585
all 16586
spec 125 15746 1821
spec 16587 234 16588
spec 16574 235 16589
* 226 168
+ 16591 1
= 16592 950
imp 16593 89
all 16594
imp 16595 89
= 16438 16591
imp 16597 89
all 16598
imp 16599 89
* 1082 246
= 16452 16601
imp 16602 89
all 16603
imp 16604 89
+ 16601 1
= 16606 5
imp 16607 89
all 16608
imp 16609 89
imp 16610 16456
imp 16605 16611
spec 16587 15742 16588
spec 16612 234 16613
= 15746 15742
= 16437 1
imp 16616 16456
spec 110 15746 1821
spec 16617 15742 16618
= 1 16591
mulS 223 5
law 16621
refl 15742
law 16623
subst 16620 15742 15746 16622 16624
mp 16615 16619 16625
mp 16600 16614 16626
= 1370 226
imp 16628 89
all 16629
imp 16630 89
= 1923 1082
imp 16632 89
all 16633
imp 16634 89
= 16606 1083
imp 16636 89
all 16637
imp 16638 89
imp 9586 16639
imp 16635 16640
= 2261 902
imp 16642 89
all 16643
imp 16644 89
* 902 17
+ 16646 1
= 16647 2223
imp 16648 89
all 16649
imp 16650 89
imp 108 16651
imp 16645 16652
all 16653
+ 980 1
= 16655 112
imp 16656 89
all 16657
imp 16658 89
* 980 17
+ 16660 1
= 16661 148
imp 16662 89
all 16663
imp 16664 89
imp 108 16665
imp 16659 16666
all 16667
all 16668
spec 157 223 1821
spec 16669 223 16670
spec 16654 6 16671
spec 16641 1 16672
spec 92 223 1821
mp 16631 16673 16674
mp 186 16675 1821
mp 16596 16627 16676
mp 16563 16590 16677
= 235 235
spec 16557 17 1821
mp 16679 16680 16325
intro 16681
mp 16559 16678 16682
mp 16442 16554 16683
mp 16398 16436 16684
= 235 232
= 16211 1
imp 16687 16412
spec 110 235 1821
spec 16688 232 16689
= 1 16194
refl 232
law 16692
subst 16691 232 225 1821 16693
subst 16687 225 232 16694 1821
mp 16686 16690 16695
mp 16394 16685 16696
mp 16388 16389 16697
intro 16698
imp 204 89
spec 221 1 1821
spec 220 5 16701
mp 16700 16702 1821
mp 186 16699 16703
intro 16704
dne 16705
intro 16706
intro 16707
intro 16708
gen 16709
gen 16710
gen 16711
gen 16712
gen 16713
gen 16714
mp 245 16382 16715
intro 16716
imp 1880 89
spec 209 5 12704
imp 565 557
spec 206 5 1821
spec 16720 1 16721
mp 200 16722 1821
mp 204 16719 16723
spec 15256 1 15257
subst 1880 1 5 1821 1884
mp 104 16725 16726
mp 108 1821 16727
intro 16728
mp 16718 16724 16729
intro 16730
gen 16731
gen 16732
mp 222 16717 16733
intro 16734
spec 9595 1 9596
spec 12468 5 16736
spec 9956 1 9957
mp 108 16738 1821
mp 187 16739 1821
mp 186 16737 16740
mp 204 16741 1821
mp 9577 9578 16742
intro 16743
dne 16744
intro 16745
intro 16746
gen 16747
gen 16748
mp 215 16735 16749
intro 16750
mp 192 14986 1821
= 224 112
imp 16753 89
all 16754
imp 16755 89
spec 16754 1 1821
+ 223 5
= 16758 1
= 1 133
refl 135
law 16761
subst 16760 135 17 1821 16762
subst 5793 17 135 16763 5862
= 16758 128
+ 51 5551
+ 112 193
+ 127 6
= 1 16768
= 16768 1
+ 112 341
+ 127 2135
= 16772 1
+ 51 113
+ 51 9135
= 16775 341
spec 2051 1 2052
refl 16774
law 16778
subst 16776 113 5551 16777 16779
spec 3190 1 3196
subst 16773 16774 16766 16780 16781
= 16768 128
refl 16767
law 16784
subst 16783 193 341 13478 16785
subst 16770 16771 16766 16782 16786
subst 16769 16767 16766 16787 16785
+ 3251 1
+ 1957 5
= 16790 1
+ 1957 1
= 16792 3189
spec 2139 112 2140
spec 16793 1 16794
subst 16791 16774 16766 16780 16795
= 16758 13
refl 419
law 16798
subst 16797 246 3251 3294 16799
subst 16759 16789 16766 16796 16800
subst 16759 16766 16767 16788 16801
subst 16765 193 5 14226 16802
subst 16759 135 17 16764 16803
mp 12463 16757 16804
intro 16805
mp 16756 1821 16806
intro 16807
gen 16808
mp 196 16752 16809
intro 16810
dne 16811
mp 12466 1821 16812
intro 16813
= 112 113
= 1 3280
refl 13436
law 16817
subst 16816 13436 17 13845 16818
subst 16815 0 1 14993 16819
subst 5848 25 5 1821 16820
mp 37 1821 16821
intro 16822
dne 16823
mp 12466 1821 16824
intro 16825
mp 192 16814 16826
intro 16827
dne 16828
mp 12466 1821 16829
intro 16830
gen 16831
mp 107 1821 16832
intro 16833
dne 16834
intro 16835
intro 16836
gen 16837
gen 16838
mp 211 16751 16839
intro 16840
imp 186 89
= 8 168
imp 16843 89
all 16844
imp 16845 89
imp 16842 16846
all 16847
imp 206 16848
all 16849
imp 97 89
imp 16851 15021
all 16852
ind 206
mp 97 1821 12474
intro 16855
dne 16856
intro 16857
gen 16858
mp 16853 16854 16859
= 25 246
imp 16861 89
all 16862
imp 16863 89
spec 175 1 1821
spec 174 17 16865
imp 15083 602
spec 16867 1 1821
imp 780 8287
spec 175 17 1821
spec 16869 1 16870
mp 121 16871 1821
subst 8207 193 5 14226 16872
mp 12466 1821 16873
intro 16874
mp 565 16868 16875
mp 557 16866 16876
subst 15079 193 5 14226 16877
mp 16864 1821 16878
intro 16879
gen 16880
mp 196 16752 16881
intro 16882
dne 16883
mp 16846 1821 16884
intro 16885
spec 97 6 1821
subst 15004 0 1 14993 16887
mp 16846 1821 16888
intro 16889
mp 192 16886 16890
intro 16891
dne 16892
intro 16893
gen 16894
intro 16895
gen 16896
mp 16850 16860 16897
mp 207 16841 16898
intro 16899
= 193 0
imp 16901 89
= 6 193
imp 16903 89
all 16904
imp 16905 89
imp 16902 16906
imp 198 16907
all 16908
= 0 0
imp 16910 89
= 0 193
imp 16912 89
all 16913
imp 16914 89
imp 16911 16915
ind 198
refl 0
law 16918
mp 16910 1821 16919
intro 16920
dne 16921
intro 16922
mp 16916 16917 16923
= 193 193
spec 16904 1 1821
refl 193
law 16927
mp 16925 16926 16928
intro 16929
intro 16930
intro 16931
gen 16932
mp 16909 16924 16933
mp 199 16900 16934
intro 16935
mp 186 16737 1821
spec 110 1 1821
spec 109 5 16938
subst 1871 5 1 1821 1875
mp 1880 16939 16940
mp 204 16937 16941
mp 9577 9578 16942
intro 16943
intro 16944
gen 16945
gen 16946
mp 190 16936 16947
intro 16948
nz 1
law 16950
+ 5 193
= 16952 13434
+ 1 6
= 16954 4769
= 6 0
imp 16955 16956
+ 1 168
= 16958 13
= 168 5
imp 16959 16960
all 16961
spec 46 193 1821
spec 16962 0 16963
spec 16957 5 16964
+ 17 6
= 16966 1
= 1 13436
refl 13434
law 16969
subst 16968 13434 5 13440 16970
subst 13412 5 13434 16971 1821
+ 17 2135
= 16973 1
+ 17 341
= 16975 13422
spec 11134 51 11135
spec 16976 1 16977
subst 16974 2137 13409 13420 16978
= 16966 25
refl 16952
law 16981
subst 16980 193 341 13478 16982
subst 16967 12322 13409 16979 16983
subst 16967 13409 7 13455 16984
subst 16967 7 13434 16972 16985
mp 16953 16965 16986
mp 16901 16951 16987
mp 89 1821 16988
intro 16989
gen 16990
mp 179 1821 16991
intro 16992
dne 16993
intro 16994
gen 16995
mp 182 16949 16996
intro 16997
spec 15366 1 1821
+ 246 5
= 17000 193
= 1 135
refl 25
law 17003
subst 17002 25 5 1821 17004
subst 1871 5 25 17005 1875
= 17000 1
+ 51 42
s 25
= 1 6291
= 6291 1
+ 42 51
+ 2785 51
= 17013 1
+ 1 13413
spec 12323 17 12325
+ 1 13431
+ 5 3276
= 17018 8
refl 17017
law 17020
subst 17019 13431 13413 13840 17021
+ 2785 1
= 17023 3685
spec 22 17 10864
spec 17024 51 17025
subst 17014 17017 17015 17022 17026
subst 17014 17015 17008 17016 17027
s 42
= 1 17013
+ 42 0
s 17031
+ 2785 0
s 17033
= 17034 193
add0 42
law 17036
refl 17032
law 17038
subst 17035 17031 42 17037 17039
addS 42 0
law 17041
subst 17014 17032 17029 17040 17042
refl 17012
law 17044
subst 17030 17012 17029 17043 17045
= 6291 193
spec 9330 1 9331
refl 17009
law 17049
subst 17047 25 42 17048 17050
subst 17011 17029 17012 17046 17051
subst 17011 17012 17008 17028 17052
subst 17010 17009 17008 17053 17050
+ 3251 5
= 17055 1
+ 51 135
= 17057 341
refl 13422
law 17059
subst 17058 25 42 17048 17060
= 16789 16774
spec 2139 17 2140
spec 17062 1 17063
subst 17056 13422 17008 17061 17064
= 17000 13
refl 169
law 17067
subst 17066 168 13413 13855 17068
subst 17007 13421 17008 17065 17069
subst 17007 17008 17009 17054 17070
subst 17001 25 5 17006 17071
mp 170 16999 17072
intro 17073
mp 15368 1821 17074
intro 17075
gen 17076
mp 107 1821 17077
intro 17078
dne 17079
intro 17080
gen 17081
gen 17082
mp 176 16998 17083
intro 17084
spec 130 1 1821
+ 113 5
= 17087 18
= 11585 113
= 9135 112
imp 17089 17090
= 9004 8
= 9003 5
imp 17092 17093
all 17094
spec 40 113 1821
spec 17095 17 17096
spec 17091 5 17097
+ 9135 17
= 17099 1
+ 1 2785
+ 133 5
= 1 17102
= 17102 1
+ 17 127
+ 17105 5
= 17106 1
+ 5 5551
spec 32 112 11150
+ 17 9135
= 17110 25
refl 3685
law 17112
subst 17111 113 5551 16777 17113
+ 17105 1
+ 17 128
= 17115 17116
spec 10828 112 10829
spec 17117 1 17118
subst 17107 3685 17108 17114 17119
subst 17107 17108 17101 17109 17120
= 17102 13
spec 2051 5 2052
refl 159
law 17124
subst 17122 135 2785 17123 17125
subst 17104 17023 17101 17121 17126
subst 17103 159 17101 17127 17125
+ 5551 5
+ 5 127
+ 17130 17
= 17131 1
+ 1 135
+ 5 133
= 17134 8
refl 17133
law 17136
subst 17135 135 2785 17123 17137
+ 17130 1
= 17139 3688
spec 22 112 10864
spec 17140 5 17141
subst 17132 17133 17101 17138 17142
= 17099 42
refl 17087
law 17145
subst 17144 113 5551 16777 17146
subst 17100 17129 17101 17143 17147
subst 17100 17101 159 17128 17148
subst 17100 159 18 1821 17149
mp 17088 17098 17150
mp 114 17086 17151
intro 17152
mp 132 1821 17153
intro 17154
gen 17155
mp 162 1821 17156
intro 17157
dne 17158
intro 17159
gen 17160
gen 17161
gen 17162
mp 167 17085 17163
intro 17164
+ 1732 1
= 17166 146
imp 17167 89
all 17168
imp 17169 89
+ 1731 1
= 17171 1732
imp 17172 89
all 17173
imp 17174 89
+ 11496 1868
+ 1732 17176
= 17177 146
spec 17173 17176 1821
+ 3409 64
+ 1731 17180
= 17181 11986
= 1 10717
refl 694
law 17184
subst 17183 694 127 1821 17185
subst 5547 127 694 17186 5549
* 10717 5
+ 3409 17188
+ 1731 17189
* 10717 1
= 17190 17191
= 1 9135
refl 113
law 17194
subst 17193 113 17 1821 17195
subst 5793 17 113 17196 5862
= 17190 1
+ 11496 3421
+ 3408 17199
+ 64 17200
* 694 113
* 10717 9135
= 1 17203
= 17203 1
+ 5 225
* 17206 5551
+ 17 731
* 17208 17130
= 17209 1
+ 64 11496
+ 3408 3421
+ 17211 17212
+ 11520 3409
+ 3420 3454
+ 17214 17215
= 17216 1
+ 11496 17212
+ 64 17218
+ 3409 17215
+ 11520 17220
= 17221 11538
+ 3409 3433
+ 3420 12859
= 17223 17224
spec 13898 3408 13899
spec 17225 3421 17226
refl 17219
law 17228
subst 17222 17218 17200 17227 17229
+ 17214 1
+ 11520 12859
= 17231 17232
spec 11652 11496 11653
spec 17233 17212 17234
subst 17217 17219 17201 17230 17235
* 5 5551
* 225 5551
+ 17237 17238
* 17 17130
* 731 17130
+ 17240 17241
= 17242 1
+ 17211 17238
+ 17214 17241
= 17245 17231
= 17241 1
+ 2783 1732
+ 3398 1731
= 17249 1
+ 3408 1732
+ 3420 1731
= 17252 3433
spec 3553 112 3554
refl 17251
law 17255
subst 17253 1732 3421 17254 17256
+ 1 1731
= 17249 17258
refl 17248
law 17260
subst 17259 2783 3408 3572 17261
subst 17250 17251 17212 17257 17262
spec 3541 112 3727
subst 17247 17248 17212 17263 17264
refl 17244
law 17266
subst 17246 17238 17212 17265 17267
+ 1 17241
= 17242 17269
= 17240 1
+ 59 11496
+ 69 3409
= 17273 13722
refl 17272
law 17275
subst 17274 59 64 12915 17276
spec 10930 1 10931
spec 72 112 17278
subst 17271 17272 17211 17277 17279
refl 17239
law 17281
subst 17270 17237 17211 17280 17282
subst 17243 17244 17213 17268 17283
* 17208 1
+ 70 3395
= 17285 17286
* 135 1
+ 531 59
= 17288 17289
all 17290
spec 80 5 1821
spec 17291 225 17292
spec 17287 5551 17293
subst 17210 17239 17213 17284 17294
subst 17210 17213 17201 17236 17295
* 17206 113
* 17208 9135
= 17298 17285
refl 17297
law 17300
subst 17299 113 5551 16777 17301
* 1 9135
= 17203 17303
spec 11021 5 11022
refl 17202
law 17306
subst 17304 694 17206 17305 17307
subst 17205 17297 17207 17302 17308
subst 17205 17207 17201 17296 17309
subst 17204 17202 17201 17310 17307
+ 3408 11496
+ 64 17312
+ 3421 17313
+ 3420 3409
+ 11520 17315
+ 3454 17316
= 17317 1
+ 3421 17312
+ 64 17319
+ 3454 17315
+ 11520 17321
= 17322 11538
= 17321 1
+ 3421 11496
+ 3408 17325
+ 3454 3409
+ 3420 17327
= 17328 3433
+ 1 3454
= 3456 17330
spec 15 3421 1821
spec 17331 11496 17332
refl 17326
law 17334
subst 17329 17325 17199 17333 17335
+ 3454 3433
+ 3420 3456
= 17337 17338
* 225 738
+ 17340 8
+ 17340 1
+ 5 17342
= 17341 17343
all 17344
spec 34 3421 1821
spec 17345 3408 17346
spec 17339 11496 17347
subst 17324 17326 17200 17336 17348
refl 17320
law 17350
subst 17323 17319 17200 17349 17351
+ 3454 11538
+ 11520 3456
= 17353 17354
spec 17345 64 17346
spec 17355 17312 17356
subst 17318 17320 17201 17352 17357
* 694 1
+ 11496 17359
+ 3421 17360
+ 3454 17189
= 17362 3456
= 17189 1
+ 64 3408
+ 11496 17365
+ 11520 3420
+ 3409 17367
= 17368 1
+ 11496 3408
+ 64 17370
+ 3409 3420
+ 11520 17372
= 17373 11538
spec 13723 3408 13724
refl 17371
law 17376
subst 17374 17370 17312 17375 17377
+ 3409 11538
= 17379 17232
spec 13898 64 13899
spec 17380 3408 17381
subst 17369 17371 17313 17378 17382
= 17189 12859
= 17188 1
* 17206 1
* 17208 5
= 17387 1
+ 59 2783
+ 69 3398
= 17390 1
+ 64 2783
+ 11520 3398
= 17393 11538
refl 17392
law 17395
subst 17394 2783 3408 3572 17396
= 17390 11359
refl 17389
law 17399
subst 17398 59 64 12915 17400
subst 17391 17392 17365 17397 17401
spec 17287 1 17293
subst 17388 17389 17365 17402 17403
= 17188 64
refl 17359
law 17406
subst 17405 694 17206 17305 17407
subst 17385 17386 17365 17404 17408
refl 17360
law 17410
subst 17384 17359 17365 17409 17411
subst 17364 17366 17313 17383 17412
refl 17361
law 17414
subst 17363 17360 17313 17413 17415
+ 1 17189
= 17190 17417
+ 1732 17360
refl 17419
law 17420
subst 17418 1732 3421 17254 17421
subst 17198 17361 17314 17416 17422
subst 17198 17314 17201 17358 17423
subst 17198 17201 17202 17311 17424
subst 17192 113 17 17197 17425
subst 17182 694 127 17187 17426
mp 17178 17179 17427
intro 17428
mp 17175 1821 17429
intro 17430
gen 17431
mp 116 1821 17432
intro 17433
dne 17434
mp 17170 1821 17435
intro 17436
gen 17437
mp 131 1821 17438
intro 17439
dne 17440
intro 17441
intro 17442
gen 17443
gen 17444
gen 17445
gen 17446
mp 158 17165 17447
intro 17448
+ 225 112
+ 17450 1
= 17451 133
imp 17452 89
all 17453
imp 17454 89
+ 731 127
+ 17456 1
= 17457 17450
imp 17458 89
all 17459
imp 17460 89
+ 17450 8
= 17462 133
spec 17459 8 1821
+ 17456 18
= 17465 5551
+ 10717 1
= 17465 17467
= 17465 1
+ 5 2694
+ 1 17470
+ 694 113
+ 10717 9135
= 1 17473
= 17473 1
+ 17206 5551
+ 17208 17130
= 17477 1
+ 1 2694
+ 5 17479
spec 32 2694 11150
+ 225 5551
+ 5 17482
+ 731 17130
+ 17 17484
= 17485 25
= 17484 1
+ 1 17450
+ 5 17456
= 17489 8
spec 11021 112 11022
refl 17488
law 17492
subst 17490 17450 2694 17491 17493
+ 731 8
+ 5 9066
= 17495 17496
+ 738 8
+ 5 3203
= 17498 17499
all 17500
spec 34 225 1821
spec 17501 1 17502
spec 17497 112 17503
subst 17487 17488 17479 17494 17504
refl 17483
law 17506
subst 17486 17482 17479 17505 17507
+ 17208 1
+ 17 9066
= 17509 17510
spec 10828 225 10829
spec 17511 5551 17512
subst 17478 17483 17480 17508 17513
subst 17478 17480 17471 17481 17514
+ 17206 113
+ 17208 9135
= 17517 17509
refl 17516
law 17519
subst 17518 113 5551 16777 17520
+ 1 9135
= 17473 17522
refl 17472
law 17524
subst 17523 694 17206 17305 17525
subst 17475 17516 17476 17521 17526
subst 17475 17476 17471 17515 17527
subst 17474 17472 17471 17528 17525
+ 2694 13
+ 3127 8322
= 17531 1
+ 1 17206
+ 112 17533
+ 5 17208
+ 127 17535
= 17536 1
+ 112 17206
+ 1 17538
+ 127 17208
+ 5 17540
= 17541 8
+ 127 25
= 17543 17116
spec 3194 5 3195
spec 17544 225 17545
refl 17539
law 17547
subst 17542 17538 17470 17546 17548
spec 3689 17206 11294
subst 17537 17539 17471 17549 17550
+ 225 13
+ 112 17552
+ 731 8322
+ 127 17554
= 17555 128
= 17554 1
+ 1 694
+ 5 10717
= 17559 8
refl 17558
law 17561
subst 17560 694 17206 17305 17562
spec 17497 5 17503
subst 17557 17558 17533 17563 17564
refl 17553
law 17566
subst 17556 17552 17533 17565 17567
+ 3127 1
+ 127 9066
= 17569 17570
spec 3216 225 3217
spec 17571 13 17572
subst 17532 17553 17534 17568 17573
subst 17532 17534 17471 17551 17574
+ 2694 8
+ 3127 18
= 17577 17569
refl 17576
law 17579
subst 17578 8 13 11094 17580
+ 1 18
= 17465 17582
refl 17462
law 17584
subst 17583 17450 2694 17491 17585
subst 17469 17576 17530 17581 17586
subst 17469 17530 17471 17575 17587
subst 17469 17471 17472 17529 17588
subst 17468 113 17 17197 17589
subst 17466 694 127 17187 17590
mp 17463 17464 17591
intro 17592
mp 17461 1821 17593
intro 17594
gen 17595
mp 116 1821 17596
intro 17597
dne 17598
mp 17455 1821 17599
intro 17600
gen 17601
mp 131 1821 17602
intro 17603
dne 17604
intro 17605
intro 17606
gen 17607
gen 17608
gen 17609
gen 17610
mp 145 17449 17611
intro 17612
= 3687 17
spec 15279 8 1821
+ 225 18
= 17616 1
= 17616 13
= 1 9003
subst 17619 9135 112 1821 9142
subst 5553 112 9135 17620 5790
+ 1 17130
+ 9003 5
= 1 17623
= 17623 1
+ 9327 5
= 17626 1
+ 5 2050
spec 32 127 11150
+ 17 694
= 17630 25
spec 1965 1 1966
refl 3688
law 17633
subst 17631 128 2050 17632 17634
+ 9327 1
+ 17 1963
= 17636 17637
spec 10828 127 10829
spec 17638 1 17639
subst 17627 3688 17628 17635 17640
subst 17627 17628 17622 17629 17641
= 17623 13
spec 1965 5 1966
refl 11585
law 17645
subst 17643 9135 17130 17644 17646
subst 17625 17139 17622 17642 17647
subst 17624 11585 17622 17648 17646
+ 127 13
+ 225 8322
= 17651 1
+ 5 9003
= 17653 8
refl 17522
law 17655
subst 17654 9135 17130 17644 17656
all 17497
spec 34 127 1821
spec 17658 1 17659
spec 3193 5 17660
subst 17652 17522 17622 17657 17661
= 17616 1963
refl 3687
law 17664
subst 17663 8 13 11094 17665
subst 17617 17650 17622 17662 17666
subst 17617 17622 11585 17649 17667
subst 17618 9135 112 17621 17668
subst 17617 113 17 17197 17669
mp 17614 17615 17670
intro 17671
mp 15281 1821 17672
intro 17673
gen 17674
mp 116 1821 17675
intro 17676
dne 17677
mp 10399 1821 17678
intro 17679
gen 17680
mp 116 1821 17681
intro 17682
dne 17683
intro 17684
intro 17685
gen 17686
gen 17687
gen 17688
mp 126 17613 17689
intro 17690
= 13434 1
spec 106 0 1821
= 13436 1
subst 17694 5 1 1821 13440
mp 17692 17693 17695
intro 17696
intro 17697
gen 17698
gen 17699
mp 111 17691 17700
intro 17701
= 4937 193
spec 100 51 1821
= 1 6
subst 17705 193 341 13478 16928
subst 13464 341 193 17706 13462
mp 17703 17704 17707
intro 17708
gen 17709
mp 103 17702 17710
intro 17711
spec 95 1 1821
spec 3 1 1821
mp 3 17713 17714
intro 17715
gen 17716
mp 98 17712 17717
intro 17718
= 4769 1
spec 90 0 1821
mp 17720 17721 13468
intro 17722
gen 17723
mp 93 17719 17724
intro 17725
* 69 193
* 5 193
* 17 17728
= 17727 17729
imp 84 17730
all 17731
* 59 0
* 1 0
* 5 17734
= 17733 17735
ind 84
* 69 0
= 17738 1
* 5 0
* 17 0
= 17741 70
= 1 17740
mul0 1
law 17744
refl 17734
law 17746
subst 17743 17734 0 17745 17747
refl 17740
law 17749
subst 17742 0 17734 17748 17750
= 1 17741
mul0 5
law 17753
subst 17752 17740 0 17754 17750
subst 14987 17740 17735 17751 17755
mul0 59
law 17757
subst 17739 0 17735 17756 17758
mp 17736 17737 17759
* 587 6
= 17761 1
+ 82 69
* 587 5
+ 17764 587
= 17765 1
+ 83 69
+ 14148 587
= 17768 1
+ 59 5
* 17 17770
+ 69 17
* 112 17772
= 17773 531
* 17 6
= 1 17775
mulS 5 1
law 17777
refl 17728
law 17779
subst 17776 17728 17770 17778 17780
refl 17771
law 17782
subst 17774 17770 17728 17781 17783
= 1 17773
+ 69 1
* 112 17786
+ 14148 531
= 17787 17788
spec 11716 59 11717
spec 17789 5 17790
subst 17785 17771 17767 17791 17783
subst 17769 17771 17729 17784 17792
= 17765 13214
refl 17763
law 17795
subst 17794 82 83 1821 17796
subst 17766 17767 17729 17793 17797
mulS 69 1
law 17799
subst 17762 17763 17729 17798 17800
intro 17801
gen 17802
mp 17732 17760 17803
gen 17804
gen 17805
mp 87 17726 17806
intro 17807
* 2031 5
= 17809 1
* 1 18
* 5 2031
= 17812 1
+ 12827 64
+ 11496 11520
= 17815 1
+ 70 64
+ 148 11520
+ 148 1
= 17818 17819
spec 66 1 1821
spec 65 5 17821
refl 17817
law 17823
subst 17820 64 59 17822 17824
+ 1 11520
= 17815 17826
spec 65 17 17821
refl 17814
law 17829
subst 17827 12827 70 17828 17830
subst 17816 17817 77 17825 17831
* 5 113
+ 11496 59
= 17833 17834
spec 73 17 10967
spec 17835 5 17836
subst 17813 17814 77 17832 17837
* 2031 1
* 1 2031
= 17839 17840
spec 66 18 1821
spec 17841 1 17842
subst 17810 17811 77 17838 17843
gen 17844
gen 17845
gen 17846
mp 81 17808 17847
intro 17848
* 17 16952
* 17 193
+ 69 17851
= 17850 17852
imp 72 17853
all 17854
* 5 4769
+ 59 17740
= 17856 17857
ind 72
* 17 13434
= 17860 1
= 69 1
+ 59 0
+ 69 0
= 17864 17786
refl 17863
law 17866
subst 17865 0 17740 17755 17867
= 1 17864
add0 59
law 17870
subst 17869 17863 59 17871 17867
subst 17862 17863 17857 17868 17872
= 17860 70
refl 17856
law 17875
subst 17874 4769 1 13468 17876
subst 17861 59 17857 17873 17877
mp 17858 17859 17878
* 112 16966
= 17880 1
* 17 9
* 112 395
= 17883 1
+ 68 17
+ 2034 112
= 17886 1
+ 71 17
+ 587 148
+ 17889 112
= 17890 1
+ 70 17
+ 69 17892
+ 148 112
+ 587 17894
+ 587 1
= 17895 17896
* 112 6
= 1 17898
mulS 17 1
law 17900
refl 17851
law 17902
subst 17899 17851 17892 17901 17903
refl 17893
law 17905
subst 17897 17892 17851 17904 17906
+ 17889 1
+ 587 17819
= 17908 17909
+ 11491 5
+ 17911 1
+ 11491 8
= 17912 17913
all 17914
spec 23 69 1821
spec 17915 70 17916
spec 17910 17 17917
subst 17891 17893 17852 17907 17918
= 17886 5551
refl 17885
law 17921
subst 17920 68 71 1821 17922
subst 17887 17888 17852 17919 17923
mulS 17 8
law 17925
subst 17884 17885 17852 17924 17926
= 17880 531
addS 5 1
law 17929
refl 17850
law 17931
subst 17928 16952 9 17930 17932
subst 17881 17882 17852 17927 17933
intro 17934
gen 17935
mp 17855 17879 17936
gen 17937
gen 17938
mp 75 17849 17939
intro 17940
= 17728 15489
imp 65 17942
all 17943
= 17734 48
ind 65
= 17740 1
* 0 5
= 1 17948
spec 49 1 1821
refl 48
law 17951
subst 17949 48 0 17950 17952
subst 17947 0 48 17953 17745
mp 17945 17946 17954
= 17775 1
= 17772 1
+ 64 5
* 6 17
= 1 17959
spec 62 1 1821
spec 61 5 17961
refl 15489
law 17963
subst 17960 15489 17958 17962 17964
= 17772 42
refl 17770
law 17967
subst 17966 59 64 1821 17968
subst 17957 17958 15489 17965 17969
subst 17956 17770 15489 17970 17778
intro 17971
gen 17972
mp 17944 17955 17973
gen 17974
mp 67 17941 17975
intro 17976
* 6 193
+ 17728 193
= 17978 17979
imp 61 17980
all 17981
+ 17734 0
= 15629 17983
ind 61
= 15633 1
+ 17740 0
= 1 17987
add0 17734
law 17989
refl 17983
law 17991
subst 17988 17983 17734 17990 17992
subst 14987 17734 17983 17993 17748
subst 17986 0 17983 17994 15637
mp 17984 17985 17995
* 168 6
= 17997 1
+ 13687 168
= 17999 1
+ 60 6
+ 69 5
+ 18002 168
= 18003 1
+ 60 5
s 18005
+ 18002 17
s 18007
= 18008 1
+ 17770 1
s 18010
+ 17772 5
s 18012
= 18013 1
+ 17770 193
+ 17772 6
= 18016 16954
refl 18015
law 18018
subst 18017 17770 17728 17781 18019
= 1 18016
addS 17770 1
law 18022
subst 18021 18015 18011 18023 18019
subst 18014 18015 17979 18020 18024
= 18008 193
+ 18002 1
+ 17786 5
= 18027 18028
+ 677 1
+ 17896 5
= 18030 18031
all 18032
spec 29 59 1821
spec 18033 1 18034
spec 18029 5 18035
refl 18006
law 18037
subst 18026 18005 18010 18036 18038
subst 18009 18011 17979 18025 18039
addS 60 5
law 18041
subst 18004 18006 17979 18040 18042
= 17999 16958
subst 18044 58 60 1821 15758
subst 18000 18001 17979 18043 18045
mulS 6 1
law 18047
subst 17998 15756 17979 18046 18048
intro 18049
gen 18050
mp 17982 17996 18051
gen 18052
mp 63 17977 18053
intro 18054
* 51 193
= 18056 193
imp 56 18057
all 18058
* 51 0
= 18060 0
ind 56
mul0 51
law 18063
mp 18061 18062 18064
* 51 6
= 18066 1
+ 55 51
+ 342 51
= 18069 1
+ 55 0
s 18071
+ 342 0
s 18073
= 18074 1
s 55
= 343 193
refl 18076
law 18078
subst 18077 55 1 1821 18079
= 18074 193
add0 55
law 18082
refl 18072
law 18084
subst 18081 18071 55 18083 18085
subst 18075 18076 193 18080 18086
addS 55 0
law 18088
subst 18070 18072 193 18087 18089
mulS 51 1
law 18091
subst 18067 18068 193 18090 18092
intro 18093
gen 18094
mp 18059 18065 18095
mp 57 18055 18096
intro 18097
= 10914 1
+ 17734 1
+ 17740 5
= 18101 1
= 18101 13
refl 18100
law 18104
subst 18103 17734 0 17745 18105
subst 18102 2 1 17714 18106
mulS 1 0
law 18108
subst 18099 18100 1 18107 18109
gen 18110
mp 54 18098 18111
intro 18112
* 0 193
= 18114 0
imp 49 18115
all 18116
* 0 0
= 18118 0
ind 49
mul0 0
law 18121
mp 18119 18120 18122
* 0 6
= 18124 1
+ 48 0
+ 17948 0
= 18127 1
add0 48
law 18129
subst 18128 48 0 1821 18130
mulS 0 1
law 18132
subst 18125 18126 0 18131 18133
intro 18134
gen 18135
mp 18117 18123 18136
mp 50 18113 18137
intro 18138
= 113 25
imp 18140 5411
= 128 8
= 127 5
imp 18142 18143
all 18144
spec 40 17 1821
spec 18145 5 18146
spec 18141 1 18147
= 135 1
= 2785 1
spec 14 5 13461
subst 18150 13 8 18151 1821
subst 18149 42 8 18152 17048
mp 36 18148 18153
intro 18154
gen 18155
gen 18156
gen 18157
mp 47 18139 18158
intro 18159
+ 17 193
= 18161 16952
imp 18162 37
imp 38 18163
all 18164
= 13434 4769
imp 18166 104
ind 38
subst 17694 4769 1 13468 1821
subst 5357 13434 1 18169 16971
intro 18170
mp 18167 18168 18171
= 17009 9
inj 25 8
law 18174
+ 112 6
= 18176 1
subst 18177 16952 9 17930 1821
= 1 18176
addS 17 1
law 18180
refl 18161
law 18182
subst 18179 18161 17009 18181 18183
subst 17011 18161 9 18178 18184
mp 18173 18175 18185
mp 36 1821 18186
intro 18187
intro 18188
gen 18189
mp 18165 18172 18190
gen 18191
gen 18192
mp 41 18160 18193
intro 18194
+ 112 18
= 18196 1
+ 2031 5
= 18198 1
+ 8322 1
+ 2048 1
= 18201 11565
spec 10828 17 10829
spec 18202 1 18203
= 18198 13
spec 9330 5 9331
refl 19
law 18207
subst 18205 18 8322 18206 18208
subst 18199 18200 31 18204 18209
= 1 18198
+ 2031 1
= 18212 11564
spec 11587 5 11588
spec 18213 1 18214
subst 18211 19 20 18215 18208
subst 18197 19 31 18210 18216
gen 18217
gen 18218
gen 18219
mp 35 18195 18220
intro 18221
+ 17 13
+ 135 17
= 1 18224
spec 11587 1 11588
spec 10827 5 18226
refl 26
law 18228
subst 18225 26 18223 18227 18229
= 18196 113
refl 20
law 18232
subst 18231 8 13 11094 18233
subst 18197 18223 26 18230 18234
subst 18199 20 26 18235 18215
gen 18236
gen 18237
gen 18238
mp 30 18222 18239
intro 18240
+ 18 193
+ 17 16952
= 18242 18243
imp 21 18244
all 18245
+ 8 0
+ 5 4769
= 18247 18248
ind 21
+ 18 0
= 18251 1
= 18 25
= 1 13434
refl 4769
law 18255
subst 18254 4769 1 13468 18256
subst 18253 1 4769 18257 5865
add0 8
law 18259
subst 18252 8 18248 18258 18260
mp 18249 18250 18261
+ 2031 6
= 18263 1
s 19
s 18198
= 18266 1
s 20
s 18196
= 18269 1
+ 17 9
+ 112 395
= 18272 113
= 1 16966
subst 18274 16952 9 17930 16982
refl 18271
law 18276
subst 18273 9 16952 18275 18277
= 1 18272
addS 17 8
law 18280
subst 18279 18271 18268 18281 18277
subst 18270 18271 18243 18278 18282
= 18266 193
refl 18265
law 18285
subst 18284 19 20 1821 18286
subst 18267 18268 18243 18283 18287
addS 18 1
law 18289
subst 18264 18265 18243 18288 18290
intro 18291
gen 18292
mp 18246 18262 18293
gen 18294
gen 18295
mp 24 18241 18296
intro 18297
= 16952 13404
imp 14 18299
all 18300
= 4769 2
ind 14
+ 0 5
= 1 18304
refl 2
law 18306
subst 18305 2 1 17714 18307
subst 17692 1 2 18308 13468
mp 18302 18303 18309
= 395 1
s 13
= 1 13407
spec 11 1 1821
spec 10 5 18314
subst 18313 13404 18312 18315 13480
= 395 193
refl 9
law 18318
subst 18317 8 13 1821 18319
subst 18311 18312 13404 18316 18320
subst 16967 9 13404 18321 17930
intro 18322
gen 18323
mp 18301 18310 18324
gen 18325
mp 16 18298 18326
intro 18327
+ 6 193
s 16952
= 18329 18330
imp 10 18331
all 18332
+ 193 0
= 18334 13465
ind 10
+ 6 0
= 18337 1
subst 16903 1 4769 18257 16928
add0 193
law 18340
subst 18338 193 13465 18339 18341
mp 18335 18336 18342
+ 168 6
= 18344 1
s 7
s 13410
= 18347 1
s 9
s 395
= 18350 193
refl 18349
law 18352
subst 18351 9 16952 18275 18353
= 18347 193
refl 18346
law 18356
subst 18355 7 9 1821 18357
subst 18348 18349 18330 18354 18358
addS 6 1
law 18360
subst 18345 18346 18330 18359 18361
intro 18362
gen 18363
mp 18333 18343 18364
gen 18365
mp 12 18328 18366
intro 18367
+ 0 193
= 18369 193
imp 3 18370
all 18371
+ 0 0
= 18373 0
ind 3
add0 0
law 18376
mp 18374 18375 18377
+ 0 6
= 18379 1
s 2
s 18304
= 18382 193
refl 18381
law 18384
subst 18383 2 1 1821 18385
addS 0 1
law 18387
subst 18380 18381 193 18386 18388
intro 18389
gen 18390
mp 18372 18378 18391
mp 4 18368 18392"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 4 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = (Nat.succ n3)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = (Nat.succ (n0 + n3))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ ((n1 * n4) + (n2 * n5))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (n0 + n3))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (n0 + n3))) * n7))) + ((n1 * n4) + (n2 * n5)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = (Nat.succ (Nat.succ (n0 + n3)))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ ((n1 * n5) + (n2 * (n4 + n5)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (n0 + n3)))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (n0 + n3)))) * n7))) + ((n1 * n5) + (n2 * (n4 + n5))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n0))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2))))))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = (Nat.succ n3))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n7))) + n5))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = (Nat.succ (n0 + n3)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ ((n1 * n4) + (n2 * n5))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (n0 + n3))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (n0 + n3))) * n7))) + ((n1 * n4) + (n2 * n5))))))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = (Nat.succ (Nat.succ (n0 + n3))))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ ((n1 * n5) + (n2 * (n4 + n5)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (n0 + n3)))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (n0 + n3)))) * n7))) + ((n1 * n5) + (n2 * (n4 + n5))))))))))))))))))))))) :=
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
