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
s 22
s 43
s 44
v n7
+ 45 46
= 42 47
imp 48 8
all 49
imp 50 8
s 12
+ 52 2
v n4
* 40 54
s 55
= 53 56
imp 57 8
all 58
imp 59 8
v n5
* 2 56
+ 62 12
= 61 63
imp 64 8
all 65
imp 66 8
imp 67 8
imp 60 68
imp 69 8
s 4
+ 71 2
* 41 54
s 73
= 72 74
imp 75 8
all 76
imp 77 8
* 2 74
+ 79 4
= 61 80
imp 81 8
all 82
imp 83 8
imp 84 8
imp 78 85
imp 86 8
+ 12 4
s 88
+ 89 2
s 41
* 91 54
s 92
= 90 93
imp 94 8
all 95
imp 96 8
* 2 93
+ 98 88
= 61 99
imp 100 8
all 101
imp 102 8
imp 103 8
imp 97 104
imp 105 8
imp 87 106
imp 70 107
imp 51 108
all 109
all 110
all 111
+ 40 2
+ 45 54
s 114
* 115 4
s 116
= 113 117
imp 118 8
all 119
imp 120 8
* 2 117
+ 122 39
= 12 123
imp 124 8
all 125
imp 126 8
imp 127 8
imp 121 128
imp 129 8
imp 130 8
imp 112 131
imp 132 8
imp 133 8
imp 38 134
imp 135 8
imp 136 8
imp 21 137
imp 138 8
imp 139 8
all 140
imp 141 8
imp 142 8
all 143
imp 144 8
+ 45 12
+ 146 2
= 147 4
imp 148 8
all 149
imp 150 8
imp 145 151
all 152
all 153"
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
v n7
s 515
s 516
= 375 517
imp 518 89
all 519
imp 520 89
imp 521 414
all 522
all 523
all 524
s 223
s 526
* 527 5
s 528
= 419 529
imp 530 89
all 531
imp 532 89
* 1 529
+ 534 112
= 17 535
imp 536 89
all 537
imp 538 89
imp 539 89
imp 533 540
imp 541 89
imp 542 89
imp 525 543
imp 544 89
imp 545 89
imp 373 546
imp 547 89
imp 548 89
imp 356 549
imp 550 89
imp 551 89
all 552
imp 553 89
imp 554 89
all 555
imp 556 89
v n9
= 375 558
imp 559 89
all 560
imp 561 89
imp 562 414
all 563
all 564
all 565
v n6
s 567
* 568 5
s 569
= 224 570
imp 571 89
all 572
imp 573 89
* 1 570
+ 575 127
= 17 576
imp 577 89
all 578
imp 579 89
imp 580 89
imp 574 581
imp 582 89
imp 583 89
imp 566 584
imp 585 89
imp 586 89
imp 373 587
imp 588 89
imp 589 89
imp 356 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
s 558
= 375 599
imp 600 89
all 601
imp 602 89
imp 603 414
all 604
all 605
all 606
s 568
* 608 5
s 609
= 419 610
imp 611 89
all 612
imp 613 89
* 1 610
+ 615 112
= 17 616
imp 617 89
all 618
imp 619 89
imp 620 89
imp 614 621
imp 622 89
imp 623 89
imp 607 624
imp 625 89
imp 626 89
imp 373 627
imp 628 89
imp 629 89
imp 356 630
imp 631 89
imp 632 89
all 633
imp 634 89
imp 635 89
all 636
imp 637 89
= 17 8
imp 639 89
imp 638 640
imp 641 89
imp 642 89
imp 598 643
imp 644 89
imp 645 89
all 646
imp 647 89
imp 648 89
all 649
imp 650 89
imp 557 651
all 652
all 653
v n8
= 375 655
imp 656 89
all 657
imp 658 89
imp 659 414
all 660
all 661
all 662
* 226 5
s 664
= 224 665
imp 666 89
all 667
imp 668 89
* 1 665
+ 670 127
= 17 671
imp 672 89
all 673
imp 674 89
imp 675 89
imp 669 676
imp 677 89
imp 678 89
imp 663 679
imp 680 89
imp 681 89
imp 373 682
imp 683 89
imp 684 89
imp 356 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 89
all 691
imp 692 89
= 419 665
imp 694 89
all 695
imp 696 89
+ 670 112
= 17 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 705 89
imp 663 706
imp 707 89
imp 708 89
imp 373 709
imp 710 89
imp 711 89
imp 356 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
imp 720 104
imp 693 721
all 722
all 723
s 655
= 375 725
imp 726 89
all 727
imp 728 89
imp 729 414
all 730
all 731
all 732
s 226
* 734 5
s 735
= 224 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 127
= 17 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
imp 749 89
imp 733 750
imp 751 89
imp 752 89
imp 373 753
imp 754 89
imp 755 89
imp 356 756
imp 757 89
imp 758 89
all 759
imp 760 89
imp 761 89
all 762
imp 763 89
= 419 736
imp 765 89
all 766
imp 767 89
+ 741 112
= 17 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 768 774
imp 775 89
imp 776 89
imp 733 777
imp 778 89
imp 779 89
imp 373 780
imp 781 89
imp 782 89
imp 356 783
imp 784 89
imp 785 89
all 786
imp 787 89
imp 788 89
all 789
imp 790 89
imp 791 104
imp 764 792
all 793
all 794
imp 795 89
imp 724 796
imp 797 89
all 798
all 724
imp 373 89
imp 456 801
imp 802 89
imp 803 89
imp 373 804
imp 805 89
imp 806 89
imp 356 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 812 89
all 813
imp 814 89
= 341 17
imp 816 89
all 817
imp 818 89
= 341 5
imp 820 89
all 821
imp 822 89
= 341 69
imp 824 89
all 825
imp 826 89
imp 823 827
imp 819 828
all 829
all 830
* 112 1
= 832 17
imp 833 89
all 834
imp 835 89
= 832 69
imp 837 89
all 838
imp 839 89
imp 836 840
all 841
all 842
all 843
imp 173 108
all 845
all 846
= 25 69
imp 848 89
all 849
imp 850 89
imp 823 851
all 852
all 853
= 8 112
imp 855 89
all 856
imp 857 89
= 59 17
imp 859 89
all 860
imp 861 89
imp 858 862
imp 823 863
all 864
imp 121 89
imp 865 866
imp 867 89
imp 868 89
imp 823 869
imp 870 89
imp 871 89
all 872
imp 873 89
all 874
all 875
imp 823 197
all 877
* 5 5
* 5 879
s 880
= 58 881
imp 882 89
all 883
imp 884 89
imp 823 885
all 886
* 112 17
* 888 59
* 148 70
= 889 890
all 891
all 892
all 893
all 894
= 341 127
imp 896 89
all 897
imp 898 89
= 8 127
imp 900 89
all 901
imp 902 89
= 59 225
imp 904 89
all 905
imp 906 89
imp 903 907
imp 823 908
all 909
= 25 112
imp 911 89
all 912
imp 913 89
* 168 225
s 915
* 916 5
* 246 225
s 918
* 919 1
s 920
= 917 921
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 219 928
imp 914 929
imp 910 930
imp 899 931
all 932
all 933
all 934
all 935
s 70
* 5 937
+ 938 1
* 17 939
s 940
s 69
* 942 937
= 941 943
all 944
all 945
all 946
= 59 112
imp 948 89
all 949
imp 950 89
imp 204 951
imp 823 952
all 953
= 7 112
imp 955 89
all 956
imp 957 89
* 6 127
s 959
* 960 1
* 308 17
s 962
= 961 963
imp 964 89
all 965
imp 966 89
imp 958 967
all 968
imp 969 89
all 970
imp 971 89
imp 954 972
imp 819 973
all 974
all 975
s 251
+ 888 5
* 977 978
+ 17 979
* 1 978
+ 981 17
* 982 246
+ 983 5
= 980 984
all 985
all 986
all 987
all 988
* 308 1
= 990 5
imp 991 89
all 992
imp 993 89
+ 225 5
= 995 314
imp 996 89
all 997
imp 998 89
imp 999 89
imp 312 1000
imp 1001 89
imp 994 1002
imp 321 1003
all 1004
all 1005
all 1006
all 1007
all 1008
= 341 112
imp 1010 89
all 1011
imp 1012 89
= 59 127
imp 1014 89
all 1015
imp 1016 89
imp 858 1017
imp 823 1018
all 1019
= 5 314
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 312 1025
imp 1026 89
= 169 225
imp 1028 89
all 1029
imp 1030 89
* 168 567
s 1032
= 7 1033
imp 1034 89
all 1035
imp 1036 89
* 1 1033
+ 1038 5
= 515 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1037 1044
imp 1045 89
= 112 1039
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1037 1051
imp 1052 89
imp 1046 1053
imp 1031 1054
all 1055
all 1056
imp 1057 89
imp 1027 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 858 1063
imp 1020 1064
imp 1013 1065
all 1066
all 1067
all 1068
all 1069
imp 292 903
all 1071
all 1072
all 1073
all 1074
= 128 5
imp 1076 89
all 1077
imp 1078 89
* 168 127
s 1080
= 7 1081
imp 1082 89
all 1083
imp 1084 89
* 1 1081
+ 1086 5
= 112 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 1085 1092
imp 1093 89
imp 1046 1094
imp 1031 1095
all 1096
all 1097
imp 1098 89
all 1099
imp 1100 89
imp 1079 1101
imp 865 1102
imp 823 1103
all 1104
all 1105
all 1106
all 1107
s 231
= 419 1109
imp 1110 89
all 1111
imp 1112 89
* 1 1109
+ 1114 112
= 17 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1113 1120
imp 1121 89
= 169 567
imp 1123 89
all 1124
imp 1125 89
* 168 515
s 1127
= 7 1128
imp 1129 89
all 1130
imp 1131 89
* 1 1128
+ 1133 5
= 655 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 1132 1139
imp 1140 89
imp 1141 292
imp 1126 1142
all 1143
all 1144
imp 1145 89
imp 1122 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
all 1154
all 1155
all 1156
all 1157
* 168 655
s 1159
= 7 1160
imp 1161 89
all 1162
imp 1163 89
* 1 1160
+ 1165 5
= 558 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1164 1171
imp 1172 89
imp 1173 1046
imp 1031 1174
all 1175
all 1176
= 169 112
imp 1178 89
all 1179
imp 1180 89
= 225 1087
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1085 1186
imp 1187 89
imp 1188 1046
imp 1181 1189
imp 1177 1190
all 1191
all 1192
all 1193
all 1194
all 1195
all 1196
all 1197
= 375 516
imp 1199 89
all 1200
imp 1201 89
imp 1202 414
all 1203
all 1204
all 1205
* 526 5
s 1207
= 419 1208
imp 1209 89
all 1210
imp 1211 89
* 1 1208
+ 1213 112
= 17 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1212 1219
imp 1220 89
imp 1221 89
imp 1206 1222
imp 1223 89
imp 1224 89
imp 373 1225
imp 1226 89
imp 1227 89
imp 356 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
s 725
= 375 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 414
all 1242
all 1243
all 1244
+ 112 127
s 1246
+ 1247 1
s 734
* 1249 5
s 1250
= 1248 1251
imp 1252 89
all 1253
imp 1254 89
* 1 1251
+ 1256 1246
= 17 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1255 1262
imp 1263 89
imp 1264 89
imp 1245 1265
imp 1266 89
imp 1267 89
imp 373 1268
imp 1269 89
imp 1270 89
imp 356 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 720 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1236 1285
all 1286
all 1287
+ 127 112
s 1289
+ 1290 1
= 1291 1251
imp 1292 89
all 1293
imp 1294 89
+ 1256 1289
= 17 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1295 1301
imp 1302 89
imp 1303 89
imp 1245 1304
imp 1305 89
imp 1306 89
imp 373 1307
imp 1308 89
imp 1309 89
imp 356 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 791 1318
imp 693 1319
all 1320
all 1321
all 1322
imp 356 89
imp 418 1324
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
s 357
s 1339
s 1340
= 375 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 414
all 1346
all 1347
all 1348
s 1341
+ 1350 1
* 1350 5
s 1352
= 1351 1353
imp 1354 89
all 1355
imp 1356 89
* 1 1353
+ 1358 1341
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1357 1364
imp 1365 89
imp 1366 89
imp 1349 1367
imp 1368 89
imp 1369 89
imp 373 1370
imp 1371 89
imp 1372 89
imp 356 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1236 89
all 1382
imp 1383 89
all 1384
= 375 515
imp 1386 89
all 1387
imp 1388 89
imp 1389 414
all 1390
all 1391
all 1392
imp 1122 89
imp 1393 1394
imp 1395 89
imp 1396 89
imp 373 1397
imp 1398 89
imp 1399 89
imp 356 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
all 1411
= 224 112
imp 1413 89
all 1414
imp 1415 89
s 133
+ 1417 1
= 1418 135
imp 1419 89
all 1420
imp 1421 89
imp 108 1422
imp 1416 1423
all 1424
all 1425
all 1426
all 1427
+ 226 1
= 1429 570
imp 1430 89
all 1431
imp 1432 89
+ 575 225
= 17 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1433 1439
imp 1440 89
imp 1441 89
imp 566 1442
imp 1443 89
imp 1444 89
imp 373 1445
imp 1446 89
imp 1447 89
imp 356 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
= 224 610
imp 1457 89
all 1458
imp 1459 89
+ 615 127
= 17 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1460 1466
imp 1467 89
imp 1468 89
imp 607 1469
imp 1470 89
imp 1471 89
imp 373 1472
imp 1473 89
imp 1474 89
imp 356 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
s 599
= 375 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 414
all 1489
all 1490
all 1491
s 608
* 1493 5
s 1494
= 419 1495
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
imp 1492 1509
imp 1510 89
imp 1511 89
imp 373 1512
imp 1513 89
imp 1514 89
imp 356 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
= 1 18
imp 1523 1524
imp 1483 1525
imp 1456 1526
all 1527
all 1528
all 1529
all 1530
imp 791 108
imp 693 1532
all 1533
all 1534
all 1535
imp 1236 823
all 1537
all 1538
imp 1408 823
imp 819 1540
all 1541
all 1542
= 358 112
imp 1544 89
all 1545
imp 1546 89
imp 791 186
imp 693 1548
imp 1547 1549
all 1550
all 1551
all 1552
+ 1341 515
= 375 1554
imp 1555 89
all 1556
imp 1557 89
imp 1558 414
all 1559
all 1560
all 1561
+ 1341 127
s 1563
* 1564 5
s 1565
= 419 1566
imp 1567 89
all 1568
imp 1569 89
* 1 1566
+ 1571 112
= 17 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1570 1577
imp 1578 89
imp 1579 89
imp 1562 1580
imp 1581 89
imp 1582 89
imp 373 1583
imp 1584 89
imp 1585 89
imp 356 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
+ 1341 17
+ 1595 1
= 1596 5
imp 1597 89
all 1598
imp 1599 89
imp 1594 1600
all 1601
+ 1341 516
= 375 1603
imp 1604 89
all 1605
imp 1606 89
imp 1607 414
all 1608
all 1609
all 1610
+ 1341 223
s 1612
* 1613 5
s 1614
= 419 1615
imp 1616 89
all 1617
imp 1618 89
* 1 1615
+ 1620 112
= 17 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1619 1626
imp 1627 89
imp 1628 89
imp 1611 1629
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
+ 1341 168
+ 1644 1
= 1645 5
imp 1646 89
all 1647
imp 1648 89
imp 1643 1649
all 1650
imp 1602 1651
all 1652
+ 1341 0
= 375 1654
imp 1655 89
all 1656
imp 1657 89
imp 1658 414
all 1659
all 1660
all 1661
s 1654
* 1663 5
s 1664
= 419 1665
imp 1666 89
all 1667
imp 1668 89
* 1 1665
+ 1670 112
= 17 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1669 1676
imp 1677 89
imp 1678 89
imp 1662 1679
imp 1680 89
imp 1681 89
imp 373 1682
imp 1683 89
imp 1684 89
imp 356 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
+ 1654 1
= 1694 5
imp 1695 89
all 1696
imp 1697 89
imp 1693 1698
all 1699
ind 1602
= 1654 1
imp 1702 1698
hyp
spec 110 1654 1704
spec 1703 1 1705
= 419 1353
imp 1707 89
all 1708
imp 1709 89
+ 1358 112
= 17 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1710 1716
imp 1717 89
imp 1718 89
imp 1349 1719
imp 1720 89
imp 1721 89
imp 373 1722
imp 1723 89
imp 1724 89
imp 356 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
= 1341 1
imp 1733 1734
imp 1381 1735
= 224 1353
imp 1737 89
all 1738
imp 1739 89
+ 1358 127
= 17 1741
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
imp 1740 1746
imp 1747 89
imp 1748 89
imp 1349 1749
imp 1750 89
imp 1751 89
imp 373 1752
imp 1753 89
imp 1754 89
imp 356 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1733 104
imp 1763 1764
all 1765
spec 724 1341 1704
spec 1766 1341 1767
spec 1736 1 1768
mp 1381 1769 1704
= 375 567
imp 1771 89
all 1772
imp 1773 89
imp 1774 414
all 1775
all 1776
all 1777
* 246 5
s 1779
= 224 1780
imp 1781 89
all 1782
imp 1783 89
* 1 1780
+ 1785 127
= 17 1786
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
imp 1784 1791
imp 1792 89
imp 1793 89
imp 1778 1794
imp 1795 89
imp 1796 89
imp 373 1797
imp 1798 89
imp 1799 89
imp 356 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
+ 51 51
+ 51 1809
+ 51 1810
+ 51 1811
= 1 1341
+ 1811 51
= 1814 1
+ 1810 51
+ 51 1816
= 1817 341
= 1816 1
+ 1809 51
+ 51 1820
= 1821 341
+ 1809 1
+ 51 341
= 1823 1824
+ 51 5
+ 1826 1
+ 51 8
= 1827 1828
all 1829
spec 23 51 1704
spec 1830 51 1831
spec 1825 51 1832
refl 1821
law 1834
subst 1822 1820 1810 1833 1835
+ 1810 1
+ 51 1823
= 1837 1838
spec 1830 1809 1831
spec 1839 51 1840
subst 1819 1821 1811 1836 1841
refl 1817
law 1843
subst 1818 1816 1811 1842 1844
+ 1811 1
+ 51 1837
= 1846 1847
spec 1830 1810 1831
spec 1848 51 1849
subst 1815 1817 1812 1845 1850
s 1811
= 1 1814
+ 1811 0
s 1854
= 1855 193
add0 1811
law 1857
refl 1855
law 1859
subst 1856 1854 1811 1858 1860
addS 1811 0
law 1862
subst 1815 1855 1852 1861 1863
refl 1814
law 1865
subst 1853 1814 1852 1864 1866
= 1341 193
= 1340 1
s 1810
= 1 1816
+ 1810 0
s 1872
= 1873 193
add0 1810
law 1875
refl 1873
law 1877
subst 1874 1872 1810 1876 1878
addS 1810 0
law 1880
subst 1819 1873 1870 1879 1881
refl 1816
law 1883
subst 1871 1816 1870 1882 1884
= 1340 193
= 1339 1
s 1809
= 1 1820
= 1820 1
+ 1809 0
s 1891
= 1892 193
add0 1809
law 1894
refl 1892
law 1896
subst 1893 1891 1809 1895 1897
addS 1809 0
law 1899
subst 1890 1892 1888 1898 1900
refl 1820
law 1902
subst 1889 1820 1888 1901 1903
= 1339 193
= 1 1809
= 1809 1
+ 51 0
s 1908
= 1909 193
add0 51
law 1911
refl 1909
law 1913
subst 1910 1908 51 1912 1914
addS 51 0
law 1916
subst 1907 1909 357 1915 1917
refl 1809
law 1919
subst 1906 1809 357 1918 1920
refl 1339
law 1922
subst 1905 357 1809 1921 1923
subst 1887 1888 1820 1904 1924
subst 1887 1820 1810 1833 1925
refl 1340
law 1927
subst 1886 1339 1810 1926 1928
subst 1869 1870 1816 1885 1929
subst 1869 1816 1811 1842 1930
refl 1341
law 1932
subst 1868 1340 1811 1931 1933
subst 1734 1852 1814 1867 1934
subst 1734 1814 1812 1851 1935
subst 1813 1341 1812 1936 1933
+ 1812 0
add0 1812
law 1939
+ 1 0
= 1654 1941
refl 1654
law 1943
subst 1942 1341 1812 1936 1944
subst 1702 1938 1812 1940 1945
subst 1702 1812 1341 1937 1946
subst 1808 1654 1341 1947 1704
mp 1733 1770 1948
subst 1702 1341 1 1949 1947
mp 1702 1706 1950
intro 1951
gen 1952
mp 1700 1701 1953
+ 1341 655
= 375 1955
imp 1956 89
all 1957
imp 1958 89
imp 1959 414
all 1960
all 1961
all 1962
+ 1341 225
s 1964
* 1965 5
s 1966
= 419 1967
imp 1968 89
all 1969
imp 1970 89
* 1 1967
+ 1972 112
= 17 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 1971 1978
imp 1979 89
imp 1980 89
imp 1963 1981
imp 1982 89
imp 1983 89
imp 373 1984
imp 1985 89
imp 1986 89
imp 356 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
all 1996
+ 1341 5
spec 1411 1998 1704
+ 1341 246
+ 2000 1
= 2001 17
imp 2002 89
all 2003
imp 2004 89
+ 1341 112
s 2006
+ 2007 1
= 2008 17
imp 2009 89
all 2010
imp 2011 89
= 2001 2007
imp 2013 89
all 2014
imp 2015 89
+ 1612 1
= 2017 1564
imp 2018 89
all 2019
imp 2020 89
+ 1564 1
= 2022 5
imp 2023 89
all 2024
imp 2025 89
= 2017 5
imp 2027 89
all 2028
imp 2029 89
imp 2026 2030
imp 2021 2031
+ 1341 226
+ 2033 1
= 2034 17
imp 2035 89
all 2036
imp 2037 89
= 2034 5
imp 2039 89
all 2040
imp 2041 89
imp 108 2042
imp 2038 2043
all 2044
s 1595
spec 125 1644 1704
spec 2045 2046 2047
spec 2032 5 2048
= 1644 2046
= 2000 1
imp 2051 2030
spec 110 1644 1704
spec 2052 2046 2053
+ 51 17
+ 51 2055
+ 51 2056
+ 51 2057
+ 51 2058
+ 51 2059
= 1 2007
= 2007 1
+ 2059 51
+ 51 112
+ 51 2064
+ 51 2065
+ 51 2066
+ 51 2067
+ 2068 51
= 2069 1
+ 2058 51
+ 51 2071
+ 2067 51
+ 51 2073
= 2074 341
= 2073 1
+ 2057 51
+ 51 2077
+ 2066 51
+ 51 2079
= 2080 341
= 2079 1
+ 2056 51
+ 51 2083
+ 2065 51
+ 51 2085
= 2086 341
= 2085 1
+ 2055 51
+ 51 2089
+ 2064 51
+ 51 2091
= 2092 341
= 2091 1
+ 17 51
+ 51 2095
+ 112 51
+ 51 2097
= 2098 341
+ 1 112
= 113 2100
spec 15 17 1704
spec 2101 51 2102
refl 2096
law 2104
subst 2099 2095 2055 2103 2105
+ 2064 1
+ 51 113
= 2107 2108
spec 1830 17 1831
spec 2109 51 2110
subst 2094 2096 2056 2106 2111
refl 2090
law 2113
subst 2093 2089 2056 2112 2114
+ 2065 1
+ 51 2107
= 2116 2117
spec 1830 2055 1831
spec 2118 51 2119
subst 2088 2090 2057 2115 2120
refl 2084
law 2122
subst 2087 2083 2057 2121 2123
+ 2066 1
+ 51 2116
= 2125 2126
spec 1830 2056 1831
spec 2127 51 2128
subst 2082 2084 2058 2124 2129
refl 2078
law 2131
subst 2081 2077 2058 2130 2132
+ 2067 1
+ 51 2125
= 2134 2135
spec 1830 2057 1831
spec 2136 51 2137
subst 2076 2078 2059 2133 2138
refl 2072
law 2140
subst 2075 2071 2059 2139 2141
+ 2068 1
+ 51 2134
= 2143 2144
spec 1830 2058 1831
spec 2145 51 2146
subst 2070 2072 2060 2142 2147
s 2059
= 1 2069
+ 2059 0
s 2151
+ 2068 0
s 2153
= 2154 193
add0 2059
law 2156
refl 2152
law 2158
subst 2155 2151 2059 2157 2159
addS 2059 0
law 2161
subst 2070 2152 2149 2160 2162
refl 2063
law 2164
subst 2150 2063 2149 2163 2165
= 2007 193
= 2006 1
+ 1812 17
+ 1812 112
= 2170 1
+ 1811 17
+ 51 2172
+ 1811 112
+ 51 2174
= 2175 341
= 2174 1
+ 1810 17
+ 51 2178
+ 1810 112
+ 51 2180
= 2181 341
= 2180 1
+ 1809 17
+ 51 2184
+ 1809 112
+ 51 2186
= 2187 341
spec 1825 17 1832
refl 2185
law 2190
subst 2188 2184 2056 2189 2191
spec 1839 17 1840
subst 2183 2185 2057 2192 2193
refl 2179
law 2195
subst 2182 2178 2057 2194 2196
spec 1848 17 1849
subst 2177 2179 2058 2197 2198
refl 2173
law 2200
subst 2176 2172 2058 2199 2201
+ 1812 1
+ 51 1846
= 2203 2204
spec 1830 1811 1831
spec 2205 17 2206
subst 2171 2173 2059 2202 2207
= 2006 2100
refl 1595
law 2210
subst 2209 1341 1812 1936 2211
subst 2168 2169 2059 2208 2212
refl 2046
law 2214
subst 2167 1595 2059 2213 2215
subst 2062 2149 2063 2166 2216
subst 2062 2063 2060 2148 2217
subst 2061 2046 2060 2218 2215
+ 1812 2055
+ 1812 2064
= 2221 1
+ 1811 2055
+ 51 2223
+ 1811 2064
+ 51 2225
= 2226 341
= 2225 1
+ 1810 2055
+ 51 2229
+ 1810 2064
+ 51 2231
= 2232 341
= 2231 1
+ 1809 2055
+ 51 2235
+ 1809 2064
+ 51 2237
= 2238 341
spec 1825 2055 1832
refl 2236
law 2241
subst 2239 2235 2057 2240 2242
spec 1839 2055 1840
subst 2234 2236 2058 2243 2244
refl 2230
law 2246
subst 2233 2229 2058 2245 2247
spec 1848 2055 1849
subst 2228 2230 2059 2248 2249
refl 2224
law 2251
subst 2227 2223 2059 2250 2252
spec 2205 2055 2206
subst 2222 2224 2060 2253 2254
+ 1812 168
+ 1812 246
= 2257 2203
= 246 1
= 1 2097
= 2097 1
+ 17 0
s 2262
+ 112 0
s 2264
= 2265 193
add0 17
law 2267
refl 2263
law 2269
subst 2266 2262 17 2268 2270
addS 17 0
law 2272
subst 2261 2263 168 2271 2273
refl 2095
law 2275
subst 2260 2095 168 2274 2276
subst 2259 2095 2055 2103 2277
refl 2256
law 2279
subst 2258 168 2055 2278 2280
+ 1 246
= 2000 2282
refl 1644
law 2284
subst 2283 1341 1812 1936 2285
subst 2051 2256 2220 2281 2286
subst 2051 2220 2060 2255 2287
subst 2051 2060 2046 2219 2288
mp 2050 2054 2289
mp 2016 2049 2290
= 25 17
imp 2292 89
all 2293
imp 2294 89
= 2022 112
imp 2296 89
all 2297
imp 2298 89
imp 121 2026
imp 2299 2300
+ 1965 1
= 2302 17
imp 2303 89
all 2304
imp 2305 89
= 2302 5
imp 2307 89
all 2308
imp 2309 89
imp 108 2310
imp 2306 2311
all 2312
spec 125 2046 1704
spec 2313 5 2314
spec 2301 5 2315
= 2008 6
imp 2317 89
all 2318
imp 2319 89
= 2022 168
imp 2321 89
all 2322
imp 2323 89
imp 186 2026
imp 2324 2325
spec 2313 193 2314
spec 2326 5 2327
+ 2006 1
= 2329 5
imp 2330 89
all 2331
imp 2332 89
+ 1563 1
= 2334 5
imp 2335 89
all 2336
imp 2337 89
= 2022 6
imp 2339 89
all 2340
imp 2341 89
imp 2338 2342
spec 175 1595 1704
spec 2343 1 2344
+ 1341 558
= 375 2346
imp 2347 89
all 2348
imp 2349 89
imp 2350 414
all 2351
all 2352
all 2353
+ 1341 567
s 2355
* 2356 5
s 2357
= 419 2358
imp 2359 89
all 2360
imp 2361 89
* 1 2358
+ 2363 112
= 17 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2362 2369
imp 2370 89
imp 2371 89
imp 2354 2372
imp 2373 89
imp 2374 89
imp 373 2375
imp 2376 89
imp 2377 89
imp 356 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 2338
spec 2387 1 1704
mp 1995 2388 1704
mp 2333 2345 2389
mp 2320 2328 2390
s 1955
= 375 2392
imp 2393 89
all 2394
imp 2395 89
imp 2396 414
all 2397
all 2398
all 2399
s 1965
* 2401 5
s 2402
= 224 2403
imp 2404 89
all 2405
imp 2406 89
* 1 2403
+ 2408 127
= 17 2409
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
imp 2407 2414
imp 2415 89
imp 2416 89
imp 2400 2417
imp 2418 89
imp 2419 89
imp 373 2420
imp 2421 89
imp 2422 89
imp 356 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
= 358 2006
imp 2432 89
all 2433
imp 2434 89
= 358 1563
imp 2436 89
all 2437
imp 2438 89
= 224 2358
imp 2440 89
all 2441
imp 2442 89
+ 2363 127
= 17 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2443 2449
imp 2450 89
imp 2451 89
imp 2354 2452
imp 2453 89
imp 2454 89
imp 373 2455
imp 2456 89
imp 2457 89
imp 356 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
s 2346
= 375 2467
imp 2468 89
all 2469
imp 2470 89
imp 2471 414
all 2472
all 2473
all 2474
s 2356
* 2476 5
s 2477
= 419 2478
imp 2479 89
all 2480
imp 2481 89
* 1 2478
+ 2483 112
= 17 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2482 2489
imp 2490 89
imp 2491 89
imp 2475 2492
imp 2493 89
imp 2494 89
imp 373 2495
imp 2496 89
imp 2497 89
imp 356 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 186
imp 2466 2507
imp 2439 2508
= 358 1964
imp 2510 89
all 2511
imp 2512 89
v n10
+ 1341 2514
= 375 2515
imp 2516 89
all 2517
imp 2518 89
imp 2519 414
all 2520
all 2521
all 2522
s 1554
* 2524 5
s 2525
= 224 2526
imp 2527 89
all 2528
imp 2529 89
* 1 2526
+ 2531 127
= 17 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2530 2537
imp 2538 89
imp 2539 89
imp 2523 2540
imp 2541 89
imp 2542 89
imp 373 2543
imp 2544 89
imp 2545 89
imp 356 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
s 2515
= 375 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 414
all 2560
all 2561
all 2562
s 2524
* 2564 5
s 2565
= 419 2566
imp 2567 89
all 2568
imp 2569 89
* 1 2566
+ 2571 112
= 17 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2570 2577
imp 2578 89
imp 2579 89
imp 2563 2580
imp 2581 89
imp 2582 89
imp 373 2583
imp 2584 89
imp 2585 89
imp 356 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 186
imp 2554 2595
imp 2513 2596
all 2597
spec 1552 1595 1704
spec 2598 1 2599
spec 2509 5 2600
+ 1341 1
= 2602 2006
imp 2603 89
all 2604
imp 2605 89
= 358 1341
imp 2607 89
all 2608
imp 2609 89
= 2602 5
imp 2611 89
all 2612
imp 2613 89
= 358 5
imp 2615 89
all 2616
imp 2617 89
imp 2614 2618
imp 2610 2619
= 358 17
imp 2621 89
all 2622
imp 2623 89
imp 108 2618
imp 2624 2625
all 2626
spec 125 357 1704
spec 2627 1341 2628
spec 2620 1595 2629
+ 357 1339
= 2631 1341
spec 2608 1339 1704
= 2631 1
+ 1809 1810
spec 1825 1810 1832
+ 1809 1339
= 2637 1823
refl 2637
law 2639
subst 2638 1339 1810 1926 2640
+ 1 1339
= 2631 2642
refl 2631
law 2644
subst 2643 357 1809 1921 2645
subst 2634 2637 2635 2641 2646
subst 2634 2635 1812 2636 2647
subst 2634 1812 1341 1937 2648
mp 2632 2633 2649
intro 2650
mp 2610 2630 2651
= 1595 1595
spec 2604 17 1704
mp 2653 2654 2211
intro 2655
mp 2606 2652 2656
mp 2435 2601 2657
mp 1995 2658 1704
= 1429 1780
imp 2660 89
all 2661
imp 2662 89
+ 1785 225
= 17 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2663 2669
imp 2670 89
imp 2671 89
imp 1778 2672
imp 2673 89
imp 2674 89
imp 373 2675
imp 2676 89
imp 2677 89
imp 356 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
subst 2686 1644 2046 2289 1704
mp 2431 2659 2687
mp 219 2391 2688
mp 2012 2316 2689
= 5 5
= 17 1
imp 2692 121
spec 110 5 1704
spec 2693 5 2694
refl 5
law 2696
mp 2691 2695 2697
mp 2295 2690 2698
mp 2012 2291 2699
mp 2005 1704 2700
intro 2701
gen 2702
mp 1997 1999 2703
intro 2704
dne 2705
intro 2706
gen 2707
intro 2708
gen 2709
mp 1653 1954 2710
intro 2711
= 112 193
imp 2713 89
all 2714
spec 877 17 1704
= 341 357
imp 2717 89
all 2718
imp 2719 89
imp 2618 823
imp 2720 2721
imp 108 823
imp 819 2723
all 2724
spec 125 51 1704
spec 2725 357 2726
spec 2722 17 2727
spec 102 51 1704
mp 2720 2728 2729
mp 1547 2730 1704
mp 1013 2716 2731
= 419 17
imp 2733 89
all 2734
imp 2735 89
spec 1411 1 1704
+ 0 127
s 2738
+ 2739 1
= 2740 112
imp 2741 89
all 2742
imp 2743 89
= 224 2739
imp 2745 89
all 2746
imp 2747 89
+ 0 225
s 2749
= 1429 2750
imp 2751 89
all 2752
imp 2753 89
+ 2750 1
= 2755 5
imp 2756 89
all 2757
imp 2758 89
= 1429 5
imp 2760 89
all 2761
imp 2762 89
imp 2759 2763
imp 2754 2764
+ 568 1
= 2766 17
imp 2767 89
all 2768
imp 2769 89
= 2766 5
imp 2771 89
all 2772
imp 2773 89
imp 108 2774
imp 2770 2775
all 2776
+ 0 112
s 2778
spec 125 246 1704
spec 2777 2779 2780
spec 2765 17 2781
= 246 2779
= 223 1
imp 2784 2763
spec 110 246 1704
spec 2785 2779 2786
= 1 2739
= 2739 1
+ 1 127
= 128 2790
spec 15 112 1704
spec 2791 51 2792
+ 127 51
= 1 2794
= 2794 1
+ 127 0
s 2797
= 2798 193
add0 112
law 2800
refl 2265
law 2802
subst 2799 2264 112 2801 2803
addS 112 0
law 2805
subst 2796 2265 246 2804 2806
refl 2097
law 2808
subst 2795 2097 246 2807 2809
= 2739 193
spec 3 112 1704
refl 2779
law 2813
subst 2811 2778 112 2812 2814
subst 2789 246 2097 2810 2815
subst 2789 2097 2064 2793 2816
subst 2788 2779 2064 2817 2814
subst 2784 2097 2064 2793 2810
subst 2784 2064 2779 2818 2819
mp 2783 2787 2820
mp 2748 2782 2821
+ 5 127
+ 2823 1
= 2824 112
imp 2825 89
all 2826
imp 2827 89
= 2740 2823
imp 2829 89
all 2830
imp 2831 89
+ 17 225
= 2755 2833
imp 2834 89
all 2835
imp 2836 89
+ 2833 1
= 2838 5
imp 2839 89
all 2840
imp 2841 89
imp 2842 2759
imp 2837 2843
+ 0 567
s 2845
+ 2846 1
= 2847 17
imp 2848 89
all 2849
imp 2850 89
= 2847 5
imp 2852 89
all 2853
imp 2854 89
imp 108 2855
imp 2851 2856
all 2857
spec 125 2779 1704
spec 2858 2100 2859
spec 2844 17 2860
= 128 127
imp 2862 89
all 2863
imp 2864 89
+ 225 1
= 2866 5
imp 2867 89
all 2868
imp 2869 89
= 2755 18
imp 2871 89
all 2872
imp 2873 89
imp 2870 2874
imp 819 2875
+ 0 17
s 2877
+ 2878 1
= 2879 135
imp 2880 89
all 2881
imp 2882 89
imp 108 2883
imp 1013 2884
all 2885
all 2886
spec 1427 0 1704
spec 2887 1 2888
spec 2886 112 2889
spec 2876 112 2890
imp 720 823
imp 1013 2892
spec 1542 5 1704
spec 2893 1 2894
= 358 168
imp 2896 89
all 2897
imp 2898 89
= 358 6
imp 2900 89
all 2901
imp 2902 89
imp 2903 823
spec 846 51 1704
spec 2904 5 2905
subst 2618 127 6 1704 1704
mp 2899 2906 2907
mp 819 2895 2908
mp 1408 2909 1704
mp 823 2891 2910
spec 92 112 1704
mp 2865 2911 2912
mp 2832 2861 2913
= 2100 17
= 2823 1
imp 2916 2842
spec 110 2100 1704
spec 2917 17 2918
= 1 112
= 1429 529
imp 2921 89
all 2922
imp 2923 89
+ 534 225
= 17 2925
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
imp 2924 2930
imp 2931 89
imp 2932 89
imp 525 2933
imp 2934 89
imp 2935 89
imp 373 2936
imp 2937 89
imp 2938 89
imp 356 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
= 2766 1208
imp 2948 89
all 2949
imp 2950 89
+ 1213 567
= 17 2952
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 2951 2957
imp 2958 89
imp 2959 89
imp 1206 2960
imp 2961 89
imp 2962 89
imp 373 2963
imp 2964 89
imp 2965 89
imp 356 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
+ 516 1
= 2975 736
imp 2976 89
all 2977
imp 2978 89
+ 741 515
= 17 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2979 2985
imp 2986 89
imp 2987 89
imp 733 2988
imp 2989 89
imp 2990 89
imp 373 2991
imp 2992 89
imp 2993 89
imp 356 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
= 419 1251
imp 3003 89
all 3004
imp 3005 89
+ 1256 112
= 17 3007
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
imp 3006 3012
imp 3013 89
imp 3014 89
imp 1245 3015
imp 3016 89
imp 3017 89
imp 373 3018
imp 3019 89
imp 3020 89
imp 356 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
= 1 2823
imp 3029 3030
imp 3002 3031
imp 693 3032
= 375 2514
imp 3034 89
all 3035
imp 3036 89
imp 3037 414
all 3038
all 3039
all 3040
* 516 5
s 3042
= 1429 3043
imp 3044 89
all 3045
imp 3046 89
* 1 3043
+ 3048 225
= 17 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 3047 3054
imp 3055 89
imp 3056 89
imp 3041 3057
imp 3058 89
imp 3059 89
imp 373 3060
imp 3061 89
imp 3062 89
imp 356 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
s 2514
= 375 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 414
all 3077
all 3078
all 3079
* 517 5
s 3081
= 224 3082
imp 3083 89
all 3084
imp 3085 89
* 1 3082
+ 3087 127
= 17 3088
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
imp 3086 3093
imp 3094 89
imp 3095 89
imp 3080 3096
imp 3097 89
imp 3098 89
imp 373 3099
imp 3100 89
imp 3101 89
imp 356 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
s 3072
= 375 3111
imp 3112 89
all 3113
imp 3114 89
imp 3115 414
all 3116
all 3117
all 3118
s 517
* 3120 5
s 3121
= 419 3122
imp 3123 89
all 3124
imp 3125 89
* 1 3122
+ 3127 112
= 17 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 3126 3133
imp 3134 89
imp 3135 89
imp 3119 3136
imp 3137 89
imp 3138 89
imp 373 3139
imp 3140 89
imp 3141 89
imp 356 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 1524
imp 3110 3151
imp 3071 3152
all 3153
all 3154
spec 1530 5 1704
spec 3155 1 3156
spec 1528 112 3157
spec 3033 17 3158
mp 1408 3159 1704
= 2975 1780
imp 3161 89
all 3162
imp 3163 89
+ 1785 515
= 17 3165
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
imp 3164 3170
imp 3171 89
imp 3172 89
imp 1778 3173
imp 3174 89
imp 3175 89
imp 373 3176
imp 3177 89
imp 3178 89
imp 356 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
subst 3187 127 6 1704 1704
mp 2974 3160 3188
= 2766 1780
imp 3190 89
all 3191
imp 3192 89
+ 1785 567
= 17 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 3193 3199
imp 3200 89
imp 3201 89
imp 1778 3202
imp 3203 89
imp 3204 89
imp 373 3205
imp 3206 89
imp 3207 89
imp 356 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
s 6
= 226 193
refl 223
law 3219
subst 3218 127 6 1704 3220
subst 3216 223 3217 3221 1704
mp 2947 3189 3222
refl 17
law 3224
subst 2920 17 2100 3223 3225
mp 2915 2919 3226
mp 2828 2914 3227
mp 2744 2822 3228
mp 1416 1704 3229
intro 3230
gen 3231
mp 1410 2737 3232
intro 3233
dne 3234
mp 2736 1704 3235
intro 3236
gen 3237
mp 2715 2732 3238
intro 3239
dne 3240
intro 3241
intro 3242
intro 3243
gen 3244
gen 3245
gen 3246
mp 1553 2712 3247
intro 3248
= 17 193
imp 3250 89
all 3251
spec 877 5 1704
mp 819 3253 1704
= 375 568
imp 3255 89
all 3256
imp 3257 89
imp 3258 414
all 3259
all 3260
all 3261
* 374 5
s 3263
= 224 3264
imp 3265 89
all 3266
imp 3267 89
* 1 3264
+ 3269 127
= 17 3270
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
imp 3268 3275
imp 3276 89
imp 3277 89
imp 3262 3278
imp 3279 89
imp 3280 89
imp 373 3281
imp 3282 89
imp 3283 89
imp 356 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
spec 1538 1 1704
spec 1537 5 3293
subst 2686 17 193 1704 1704
mp 3292 3294 3295
mp 819 1704 3296
intro 3297
gen 3298
mp 3252 3254 3299
intro 3300
dne 3301
intro 3302
intro 3303
gen 3304
gen 3305
mp 1543 3249 3306
intro 3307
imp 557 823
all 3309
imp 1538 3310
all 3311
imp 483 823
all 3313
ind 1538
= 1 5
spec 485 1 1704
mp 483 3317 1704
refl 1
law 3319
subst 3316 1 51 3318 3320
spec 92 51 1704
subst 823 51 1 3321 3322
intro 3323
gen 3324
mp 3314 3315 3325
imp 791 89
all 3327
spec 1411 6 1704
spec 2725 1 2726
spec 2724 5 3330
imp 638 823
spec 3332 1 1704
mp 791 3333 1704
mp 823 3331 3334
= 224 1251
imp 3336 89
all 3337
imp 3338 89
+ 1256 127
= 17 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 3339 3345
imp 3346 89
imp 3347 89
imp 1245 3348
imp 3349 89
imp 3350 89
imp 373 3351
imp 3352 89
imp 3353 89
imp 356 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 1523 108
imp 1483 3363
imp 3150 108
imp 3110 3365
all 3366
spec 1535 168 1704
spec 3367 1 3368
spec 3364 5 3369
mp 791 3370 1704
mp 3362 3371 1704
mp 204 3335 3372
mp 819 1704 3373
intro 3374
gen 3375
mp 3328 3329 3376
intro 3377
dne 3378
intro 3379
gen 3380
intro 3381
gen 3382
mp 3312 3326 3383
mp 1539 3308 3384
intro 3385
= 17 0
imp 3387 89
spec 198 17 1704
mp 3388 3389 1704
spec 130 1 1704
+ 127 5
= 3392 1
spec 2791 1 2792
subst 3393 2100 17 3226 3394
mp 114 3391 3395
intro 3396
mp 132 1704 3397
intro 3398
gen 3399
mp 1410 2737 3400
intro 3401
dne 3402
mp 117 1704 3403
intro 3404
gen 3405
mp 2715 3390 3406
intro 3407
dne 3408
mp 108 1704 3409
intro 3410
= 1 17
= 224 343
imp 3413 89
all 3414
imp 3415 89
+ 348 127
= 17 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 3416 3422
imp 3423 89
imp 3424 89
imp 418 3425
imp 3426 89
imp 3427 89
imp 373 3428
imp 3429 89
imp 3430 89
imp 356 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
spec 447 5 1704
subst 2686 17 0 1704 1704
mp 3439 3440 3441
subst 3412 5 0 3442 2697
spec 97 1 1704
subst 204 0 5 3443 3444
mp 108 1704 3445
intro 3446
mp 3388 3411 3447
intro 3448
dne 3449
intro 3450
intro 3451
gen 3452
gen 3453
gen 3454
mp 1536 3386 3455
intro 3456
+ 225 127
s 3458
+ 3459 1
= 3460 1495
imp 3461 89
all 3462
imp 3463 89
+ 1500 3458
= 17 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
imp 3464 3470
imp 3471 89
imp 3472 89
imp 1492 3473
imp 3474 89
imp 3475 89
imp 373 3476
imp 3477 89
imp 3478 89
imp 356 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
= 224 3122
imp 3488 89
all 3489
imp 3490 89
+ 3127 127
= 17 3492
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 3491 3497
imp 3498 89
imp 3499 89
imp 3119 3500
imp 3501 89
imp 3502 89
imp 373 3503
imp 3504 89
imp 3505 89
imp 356 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3150 104
imp 3514 3515
v n11
s 3517
s 3518
= 375 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 414
all 3524
all 3525
all 3526
s 1237
* 3528 5
s 3529
= 224 3530
imp 3531 89
all 3532
imp 3533 89
* 1 3530
+ 3535 127
= 17 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 3534 3541
imp 3542 89
imp 3543 89
imp 3527 3544
imp 3545 89
imp 3546 89
imp 373 3547
imp 3548 89
imp 3549 89
imp 356 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
= 419 3530
imp 3559 89
all 3560
imp 3561 89
+ 3535 112
= 17 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3562 3568
imp 3569 89
imp 3570 89
imp 3527 3571
imp 3572 89
imp 3573 89
imp 373 3574
imp 3575 89
imp 3576 89
imp 356 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 104
imp 3558 3586
all 3587
spec 724 374 1704
spec 3588 1 3589
spec 3516 18 3590
mp 1523 3591 1704
= 2766 3043
imp 3593 89
all 3594
imp 3595 89
+ 3048 567
= 17 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3596 3602
imp 3603 89
imp 3604 89
imp 3041 3605
imp 3606 89
imp 3607 89
imp 373 3608
imp 3609 89
imp 3610 89
imp 356 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
= 419 3082
imp 3620 89
all 3621
imp 3622 89
+ 3087 112
= 17 3624
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
imp 3623 3629
imp 3630 89
imp 3631 89
imp 3080 3632
imp 3633 89
imp 3634 89
imp 373 3635
imp 3636 89
imp 3637 89
imp 356 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
+ 567 112
s 3647
+ 3648 1
= 3649 3122
imp 3650 89
all 3651
imp 3652 89
+ 3127 3647
= 17 3654
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 3653 3659
imp 3660 89
imp 3661 89
imp 3119 3662
imp 3663 89
imp 3664 89
imp 373 3665
imp 3666 89
imp 3667 89
imp 356 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3646 3676
imp 3619 3677
= 375 3517
imp 3679 89
all 3680
imp 3681 89
imp 3682 414
all 3683
all 3684
all 3685
* 725 5
s 3687
= 224 3688
imp 3689 89
all 3690
imp 3691 89
* 1 3688
+ 3693 127
= 17 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 3692 3699
imp 3700 89
imp 3701 89
imp 3686 3702
imp 3703 89
imp 3704 89
imp 373 3705
imp 3706 89
imp 3707 89
imp 356 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
= 375 3518
imp 3717 89
all 3718
imp 3719 89
imp 3720 414
all 3721
all 3722
all 3723
* 1237 5
s 3725
= 419 3726
imp 3727 89
all 3728
imp 3729 89
* 1 3726
+ 3731 112
= 17 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3730 3737
imp 3738 89
imp 3739 89
imp 3724 3740
imp 3741 89
imp 3742 89
imp 373 3743
imp 3744 89
imp 3745 89
imp 356 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
= 1291 3530
imp 3755 89
all 3756
imp 3757 89
+ 3535 1289
= 17 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3758 3764
imp 3765 89
imp 3766 89
imp 3527 3767
imp 3768 89
imp 3769 89
imp 373 3770
imp 3771 89
imp 3772 89
imp 356 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3754 3781
imp 3716 3782
all 3783
spec 1322 112 1704
spec 3784 17 3785
spec 3678 5 3786
mp 1456 3787 1704
mp 1483 3788 1704
mp 3487 3592 3789
intro 3790
intro 3791
intro 3792
gen 3793
gen 3794
gen 3795
gen 3796
mp 1531 3457 3797
intro 3798
+ 223 17
+ 3800 1
= 3801 135
imp 3802 89
all 3803
imp 3804 89
= 1418 3800
imp 3806 89
all 3807
imp 3808 89
+ 225 112
s 3810
+ 3811 1
+ 226 112
= 3812 3813
imp 3814 89
all 3815
imp 3816 89
+ 3813 1
= 3818 5
imp 3819 89
all 3820
imp 3821 89
= 3812 5
imp 3823 89
all 3824
imp 3825 89
imp 3822 3826
imp 3817 3827
+ 567 127
s 3829
+ 3830 1
= 3831 17
imp 3832 89
all 3833
imp 3834 89
= 3831 5
imp 3836 89
all 3837
imp 3838 89
imp 108 3839
imp 3835 3840
all 3841
+ 246 5
s 135
spec 125 3844 1704
spec 3842 3843 3845
spec 3828 25 3846
= 3844 3843
= 1417 1
imp 3849 3826
spec 110 3844 1704
spec 3850 3843 3851
= 1 3800
s 128
= 224 3854
spec 11 112 1704
spec 3855 5 3856
refl 3843
law 3858
subst 3853 3843 3844 3857 3859
mp 3848 3852 3860
mp 3809 3847 3861
= 1429 127
imp 3863 89
all 3864
imp 3865 89
= 3818 3392
imp 3867 89
all 3868
imp 3869 89
imp 121 3870
imp 3866 3871
= 2766 225
imp 3873 89
all 3874
imp 3875 89
+ 568 17
+ 3877 1
= 3878 995
imp 3879 89
all 3880
imp 3881 89
imp 108 3882
imp 3876 3883
all 3884
= 2975 112
imp 3886 89
all 3887
imp 3888 89
+ 516 17
+ 3890 1
= 3891 135
imp 3892 89
all 3893
imp 3894 89
imp 108 3895
imp 3889 3896
all 3897
all 3898
spec 144 246 1704
spec 3899 17 3900
spec 3885 5 3901
spec 3872 1 3902
mp 1416 3903 1704
mp 108 3904 1704
mp 3805 3862 3905
intro 3906
intro 3907
gen 3908
gen 3909
gen 3910
gen 3911
mp 1428 3799 3912
intro 3913
imp 1411 1384
all 3915
imp 446 89
all 3917
imp 3918 89
ind 1411
spec 3917 0 1704
mp 1338 3921 1704
intro 3922
mp 3919 3920 3923
spec 1384 1 1704
intro 3925
gen 3926
mp 3916 3924 3927
mp 1412 3914 3928
intro 3929
imp 557 89
all 3931
imp 3932 89
imp 1384 3933
all 3934
imp 483 89
all 3936
imp 3937 89
ind 1384
spec 3936 51 1704
mp 815 3940 1704
intro 3941
mp 3938 3939 3942
imp 3029 89
all 3944
imp 3945 89
= 419 570
imp 3947 89
all 3948
imp 3949 89
+ 575 112
= 17 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3950 3956
imp 3957 89
imp 3958 89
imp 566 3959
imp 3960 89
imp 3961 89
imp 373 3962
imp 3963 89
imp 3964 89
imp 356 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
= 1248 1495
imp 3974 89
all 3975
imp 3976 89
+ 1500 1246
= 17 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3977 3983
imp 3984 89
imp 3985 89
imp 1492 3986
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
imp 4000 89
imp 3973 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 791 4006
spec 1287 5 1704
spec 4007 1 4008
mp 1236 4009 1704
imp 1523 89
all 4011
imp 4012 89
spec 4011 13 1704
mp 1279 1704 1704
intro 4015
intro 4016
mp 1281 1704 4017
intro 4018
dne 4019
mp 1279 4014 4020
intro 4021
mp 4013 1704 4022
intro 4023
gen 4024
mp 1284 4010 4025
intro 4026
dne 4027
mp 3946 1704 4028
intro 4029
gen 4030
mp 1383 1704 4031
intro 4032
dne 4033
intro 4034
gen 4035
mp 3935 3943 4036
mp 1385 3930 4037
intro 4038
= 375 357
imp 4040 89
all 4041
imp 4042 89
imp 4043 414
all 4044
all 4045
all 4046
* 1339 5
s 4048
= 358 4049
imp 4050 89
all 4051
imp 4052 89
* 1 4049
+ 4054 51
= 17 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 4053 4060
imp 4061 89
imp 4062 89
imp 4047 4063
imp 4064 89
imp 4065 89
imp 373 4066
imp 4067 89
imp 4068 89
imp 356 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
= 375 1339
imp 4078 89
all 4079
imp 4080 89
imp 4081 414
all 4082
all 4083
all 4084
+ 1339 1
* 1340 5
s 4087
= 4086 4088
imp 4089 89
all 4090
imp 4091 89
* 1 4088
+ 4093 357
= 17 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4092 4099
imp 4100 89
imp 4101 89
imp 4085 4102
imp 4103 89
imp 4104 89
imp 373 4105
imp 4106 89
imp 4107 89
imp 356 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
= 375 1340
imp 4117 89
all 4118
imp 4119 89
imp 4120 414
all 4121
all 4122
all 4123
+ 1340 1
* 1341 5
s 4126
= 4125 4127
imp 4128 89
all 4129
imp 4130 89
* 1 4127
+ 4132 1339
= 17 4133
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
imp 4131 4138
imp 4139 89
imp 4140 89
imp 4124 4141
imp 4142 89
imp 4143 89
imp 373 4144
imp 4145 89
imp 4146 89
imp 356 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
= 419 4127
imp 4156 89
all 4157
imp 4158 89
+ 4132 112
= 17 4160
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 4159 4165
imp 4166 89
imp 4167 89
imp 4124 4168
imp 4169 89
imp 4170 89
imp 373 4171
imp 4172 89
imp 4173 89
imp 356 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
+ 357 112
s 4183
+ 4184 1
= 4185 1353
imp 4186 89
all 4187
imp 4188 89
+ 1358 4183
= 17 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4189 4195
imp 4196 89
imp 4197 89
imp 1349 4198
imp 4199 89
imp 4200 89
imp 373 4201
imp 4202 89
imp 4203 89
imp 356 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4182 4212
imp 4116 4213
= 224 4088
imp 4215 89
all 4216
imp 4217 89
+ 4093 127
= 17 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4218 4224
imp 4225 89
imp 4226 89
imp 4085 4227
imp 4228 89
imp 4229 89
imp 373 4230
imp 4231 89
imp 4232 89
imp 356 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
= 1291 1353
imp 4242 89
all 4243
imp 4244 89
+ 1358 1289
= 17 4246
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 4245 4251
imp 4252 89
imp 4253 89
imp 1349 4254
imp 4255 89
imp 4256 89
imp 373 4257
imp 4258 89
imp 4259 89
imp 356 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4182 4268
imp 4241 4269
all 4270
spec 1322 1339 1704
spec 4271 357 4272
spec 4214 1339 4273
mp 4116 4274 1704
mp 4155 4275 1704
subst 1733 2631 1341 2649 4276
intro 4277
+ 51 357
= 4279 1
= 1 1339
subst 4281 1339 1810 1926 1923
= 4279 341
refl 4279
law 4284
subst 4283 357 1809 1921 4285
subst 4280 1810 1339 4282 4286
= 419 4088
imp 4288 89
all 4289
imp 4290 89
+ 4093 112
= 17 4292
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 4291 4297
imp 4298 89
imp 4299 89
imp 4085 4300
imp 4301 89
imp 4302 89
imp 373 4303
imp 4304 89
imp 4305 89
imp 356 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
s 2064
+ 4315 1
= 4316 4127
imp 4317 89
all 4318
imp 4319 89
+ 4132 2064
= 17 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 4320 4326
imp 4327 89
imp 4328 89
imp 4124 4329
imp 4330 89
imp 4331 89
imp 373 4332
imp 4333 89
imp 4334 89
imp 356 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4314 4343
imp 4077 4344
= 224 4049
imp 4346 89
all 4347
imp 4348 89
+ 4054 127
= 17 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4349 4355
imp 4356 89
imp 4357 89
imp 4047 4358
imp 4359 89
imp 4360 89
imp 373 4361
imp 4362 89
imp 4363 89
imp 356 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
= 1291 4127
imp 4373 89
all 4374
imp 4375 89
+ 4132 1289
= 17 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
imp 4376 4382
imp 4383 89
imp 4384 89
imp 4124 4385
imp 4386 89
imp 4387 89
imp 373 4388
imp 4389 89
imp 4390 89
imp 356 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4314 4399
imp 4372 4400
all 4401
spec 1322 357 1704
spec 4402 51 4403
spec 4345 357 4404
mp 4077 4405 1704
mp 4116 4406 1704
subst 4182 4279 1339 4287 4407
mp 4155 4278 4408
intro 4409
= 1 357
refl 357
law 4412
subst 4411 357 1809 1921 4413
= 419 4049
imp 4415 89
all 4416
imp 4417 89
+ 4054 112
= 17 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 4418 4424
imp 4425 89
imp 4426 89
imp 4047 4427
imp 4428 89
imp 4429 89
imp 373 4430
imp 4431 89
imp 4432 89
imp 356 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
= 4316 4088
imp 4442 89
all 4443
imp 4444 89
+ 4093 2064
= 17 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4445 4451
imp 4452 89
imp 4453 89
imp 4085 4454
imp 4455 89
imp 4456 89
imp 373 4457
imp 4458 89
imp 4459 89
imp 356 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4441 4468
imp 815 4469
= 224 360
imp 4471 89
all 4472
imp 4473 89
+ 365 127
= 17 4475
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
imp 4474 4480
imp 4481 89
imp 4482 89
imp 456 4483
imp 4484 89
imp 4485 89
imp 373 4486
imp 4487 89
imp 4488 89
imp 356 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
= 1291 4088
imp 4498 89
all 4499
imp 4500 89
+ 4093 1289
= 17 4502
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
imp 4501 4507
imp 4508 89
imp 4509 89
imp 4085 4510
imp 4511 89
imp 4512 89
imp 373 4513
imp 4514 89
imp 4515 89
imp 356 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4441 4524
imp 4497 4525
all 4526
spec 1322 51 1704
spec 4527 51 4528
spec 4470 51 4529
mp 815 4530 1704
mp 4077 4531 1704
subst 4314 1809 357 4414 4532
mp 4116 4410 4533
intro 4534
+ 0 51
spec 3 51 1704
+ 2779 1
= 4538 4049
imp 4539 89
all 4540
imp 4541 89
+ 4054 2778
= 17 4543
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 4542 4548
imp 4549 89
imp 4550 89
imp 4047 4551
imp 4552 89
imp 4553 89
imp 373 4554
imp 4555 89
imp 4556 89
imp 356 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 483 4565
imp 1338 4566
= 1291 4049
imp 4568 89
all 4569
imp 4570 89
+ 4054 1289
= 17 4572
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
imp 4571 4577
imp 4578 89
imp 4579 89
imp 4047 4580
imp 4581 89
imp 4582 89
imp 373 4583
imp 4584 89
imp 4585 89
imp 356 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 483 4594
imp 3439 4595
all 4596
spec 1322 0 1704
spec 4597 0 4598
spec 4567 51 4599
mp 1338 4600 1704
mp 815 4601 1704
subst 4441 4536 51 4537 4602
mp 4077 4535 4603
intro 4604
mp 815 4605 1704
mp 1381 4039 4606
intro 4607
= 1340 349
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
imp 347 4613
imp 4614 89
= 1340 366
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
imp 364 4620
imp 4621 89
= 1340 314
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 312 4627
imp 4628 89
= 1340 387
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 385 4634
imp 4635 89
= 1340 405
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
imp 403 4641
imp 4642 89
imp 4636 4643
imp 4629 4644
imp 379 4645
all 4646
all 4647
all 4648
imp 4615 89
imp 4649 4650
imp 4651 89
imp 4652 89
imp 4622 4653
imp 4654 89
imp 4655 89
imp 4615 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
spec 1336 1340 1704
* 51 51
s 4663
= 341 4664
imp 4665 89
all 4666
imp 4667 89
* 1 4664
+ 4669 0
= 1340 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4668 4675
imp 4676 89
* 357 51
s 4678
= 358 4679
imp 4680 89
all 4681
imp 4682 89
* 1 4679
+ 4684 51
= 1340 4685
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
imp 4683 4690
imp 4691 89
* 246 51
s 4693
= 169 4694
imp 4695 89
all 4696
imp 4697 89
* 1 4694
+ 4699 17
= 1340 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4698 4705
imp 4706 89
* 374 51
s 4708
= 7 4709
imp 4710 89
all 4711
imp 4712 89
* 1 4709
+ 4714 5
= 1340 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 4713 4720
imp 4721 89
* 397 51
s 4723
= 396 4724
imp 4725 89
all 4726
imp 4727 89
* 1 4724
+ 4729 18
= 1340 4730
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
imp 4728 4735
imp 4736 89
imp 4722 4737
imp 4707 4738
imp 379 4739
all 4740
all 4741
all 4742
imp 4677 89
imp 4743 4744
imp 4745 89
imp 4746 89
imp 4692 4747
imp 4748 89
imp 4749 89
imp 4677 4750
imp 4751 89
spec 4659 51 1704
= 1809 4664
spec 4666 51 1704
= 1 4664
= 4664 1
= 4664 193
spec 56 51 1704
refl 4664
law 4760
subst 4758 4663 51 4759 4761
subst 4757 357 1809 1921 4762
subst 4756 4664 1809 4763 4761
mp 4754 4755 4764
intro 4765
mp 4668 1704 4766
* 357 4664
+ 4768 0
= 1340 4769
spec 4672 357 1704
= 1 4769
= 4769 1
= 4769 1941
= 4768 1
* 1809 1809
= 4776 1
+ 1809 1809
spec 1825 1809 1832
* 51 1809
+ 4780 4780
= 4781 1
+ 1809 4780
= 4783 1823
= 4780 1
+ 4663 4663
= 4786 1
+ 51 4663
= 4788 341
refl 4788
law 4790
subst 4789 4663 51 4759 4791
+ 1 4663
= 4786 4793
refl 4786
law 4795
subst 4794 4663 51 4759 4796
subst 4787 4788 1809 4792 4797
* 51 341
+ 4663 55
= 4799 4800
* 51 8
+ 342 55
= 4802 4803
all 4804
spec 74 51 1704
spec 4805 51 4806
spec 4801 51 4807
subst 4785 4786 1809 4798 4808
refl 4783
law 4810
subst 4784 4780 1809 4809 4811
+ 1 4780
= 4781 4813
refl 4781
law 4815
subst 4814 4780 1809 4809 4816
subst 4782 4783 4778 4812 4817
* 1809 1
+ 55 55
= 4819 4820
* 1826 1
+ 55 59
= 4822 4823
all 4824
spec 80 51 1704
spec 4825 51 4826
spec 4821 1809 4827
subst 4777 4781 4778 4818 4828
subst 4777 4778 1811 4779 4829
* 1809 4664
= 4831 4819
refl 4831
law 4833
subst 4832 4664 1809 4763 4834
= 4768 4669
refl 4768
law 4837
subst 4836 357 1809 1921 4838
subst 4775 4831 4776 4835 4839
subst 4775 4776 1811 4830 4840
refl 4769
law 4842
subst 4774 4768 1811 4841 4843
subst 4773 1854 1811 1858 4844
subst 4772 4769 1811 4845 4843
subst 1869 1811 4769 4846 1931
mp 4770 4771 4847
intro 4848
mp 4674 4767 4849
intro 4850
mp 4677 1704 4851
+ 357 51
= 4853 4679
spec 4681 51 1704
= 4853 1
= 1 4679
= 4679 1
= 4679 193
= 4678 1
* 1809 51
= 4861 1
spec 4821 51 4827
subst 4862 4786 1809 4798 4863
= 4678 52
refl 4678
law 4866
subst 4865 357 1809 1921 4867
subst 4860 4861 1809 4864 4868
refl 4679
law 4870
subst 4859 4678 1809 4869 4871
subst 4858 1888 1820 1904 4872
subst 4858 1820 1810 1833 4873
subst 4857 4679 1810 4874 4871
+ 1 51
= 4853 4876
refl 4853
law 4878
subst 4877 357 1809 1921 4879
subst 4856 1820 1810 1833 4880
subst 4856 1810 4679 4875 4881
mp 4854 4855 4882
intro 4883
mp 4683 1704 4884
* 51 4679
+ 4886 51
= 1340 4887
spec 4687 51 1704
= 1 4887
= 4887 1
= 4887 4876
= 4886 1
* 51 1810
= 4894 1
+ 4663 4780
= 4896 1
+ 51 4780
= 4898 341
refl 4898
law 4900
subst 4899 4780 1809 4809 4901
= 4896 4813
refl 4896
law 4904
subst 4903 4663 51 4759 4905
subst 4897 4898 1810 4902 4906
spec 4801 1809 4807
subst 4895 4896 1810 4907 4908
= 4886 55
refl 4886
law 4911
subst 4910 4679 1810 4874 4912
subst 4893 4894 1810 4909 4913
refl 4887
law 4915
subst 4892 4886 1810 4914 4916
subst 4891 1816 1811 1842 4917
subst 4890 4887 1811 4918 4916
subst 1869 1811 4887 4919 1931
mp 4888 4889 4920
intro 4921
mp 4689 4885 4922
intro 4923
mp 4692 1704 4924
= 375 246
imp 4926 89
all 4927
imp 4928 89
spec 181 168 1704
= 2 246
imp 4931 89
all 4932
imp 4933 89
+ 526 1
= 4935 0
imp 4936 89
all 4937
imp 4938 89
= 4935 5
imp 4940 89
all 4941
imp 4942 89
imp 97 4943
imp 4939 4944
+ 734 1
= 4946 17
imp 4947 89
all 4948
imp 4949 89
= 4946 5
imp 4951 89
all 4952
imp 4953 89
imp 108 4954
imp 4950 4955
all 4956
s 168
spec 125 4958 1704
spec 4957 0 4959
spec 4945 168 4960
mp 379 4961 1704
spec 97 168 1704
mp 4934 4962 4963
mp 4929 4930 4964
intro 4965
dne 4966
intro 4967
intro 4968
intro 4969
gen 4970
gen 4971
gen 4972
mp 4743 1704 4973
mp 4677 4974 4851
intro 4975
mp 4746 4925 4976
intro 4977
mp 4749 4852 4978
intro 4979
mp 4752 4753 4980
intro 4981
mp 4661 4662 4982
intro 4983
mp 1338 4608 4984
intro 4985
= 419 3043
imp 4987 89
all 4988
imp 4989 89
+ 3048 112
= 17 4991
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 4990 4996
imp 4997 89
imp 4998 89
imp 3041 4999
imp 5000 89
imp 5001 89
imp 373 5002
imp 5003 89
imp 5004 89
imp 356 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
= 1248 3122
imp 5014 89
all 5015
imp 5016 89
+ 3127 1246
= 17 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5017 5023
imp 5024 89
imp 5025 89
imp 3119 5026
imp 5027 89
imp 5028 89
imp 373 5029
imp 5030 89
imp 5031 89
imp 356 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 5013 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 638 5046
spec 1287 17 1704
spec 5047 1 5048
mp 791 5049 1704
+ 112 225
s 5051
+ 5052 1
= 5053 3122
imp 5054 89
all 5055
imp 5056 89
+ 3127 5051
= 17 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5057 5063
imp 5064 89
imp 5065 89
imp 3119 5066
imp 5067 89
imp 5068 89
imp 373 5069
imp 5070 89
imp 5071 89
imp 356 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
= 224 3043
imp 5081 89
all 5082
imp 5083 89
+ 3048 127
= 17 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5084 5090
imp 5091 89
imp 5092 89
imp 3041 5093
imp 5094 89
imp 5095 89
imp 373 5096
imp 5097 89
imp 5098 89
imp 356 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5013 104
imp 5107 5108
= 419 3688
imp 5110 89
all 5111
imp 5112 89
+ 3693 112
= 17 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
imp 5113 5119
imp 5120 89
imp 5121 89
imp 3686 5122
imp 5123 89
imp 5124 89
imp 373 5125
imp 5126 89
imp 5127 89
imp 356 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 104
imp 3716 5137
all 5138
spec 724 112 1704
spec 5139 1 5140
spec 5109 17 5141
mp 3973 1704 1704
intro 5143
intro 5144
mp 4002 1704 5145
intro 5146
dne 5147
mp 3973 5142 5148
mp 1456 5149 1704
mp 4000 1704 1704
intro 5151
intro 5152
mp 4002 1704 5153
intro 5154
dne 5155
subst 5080 1 17 5150 5156
mp 3487 1704 5157
intro 5158
gen 5159
mp 4005 5050 5160
intro 5161
dne 5162
intro 5163
intro 5164
gen 5165
gen 5166
gen 5167
mp 1323 4986 5168
intro 5169
= 5053 1495
imp 5171 89
all 5172
imp 5173 89
+ 1500 5051
= 17 5175
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
imp 5174 5180
imp 5181 89
imp 5182 89
imp 1492 5183
imp 5184 89
imp 5185 89
imp 373 5186
imp 5187 89
imp 5188 89
imp 356 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 3973 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
+ 112 567
s 5204
+ 5205 1
= 5206 3122
imp 5207 89
all 5208
imp 5209 89
+ 3127 5204
= 17 5211
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
imp 5210 5216
imp 5217 89
imp 5218 89
imp 3119 5219
imp 5220 89
imp 5221 89
imp 373 5222
imp 5223 89
imp 5224 89
imp 356 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5013 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
* 226 17
s 5240
= 7 5241
imp 5242 89
all 5243
imp 5244 89
* 1 5241
+ 5246 5
= 112 5247
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
imp 5245 5252
imp 5253 89
imp 5254 89
all 5255
= 225 285
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 283 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
all 5266
spec 513 5 1704
spec 5267 1 5268
spec 511 112 5269
+ 112 515
s 5271
+ 5272 1
= 5273 3530
imp 5274 89
all 5275
imp 5276 89
+ 3535 5271
= 17 5278
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 5277 5283
imp 5284 89
imp 5285 89
imp 3527 5286
imp 5287 89
imp 5288 89
imp 373 5289
imp 5290 89
imp 5291 89
imp 356 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 5136 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
spec 5304 1 1704
= 127 349
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 347 5312
imp 5313 89
= 127 366
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
imp 364 5319
imp 5320 89
= 515 314
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
imp 312 5326
imp 5327 89
= 515 387
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 385 5333
imp 5334 89
= 515 405
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 403 5340
imp 5341 89
imp 5335 5342
imp 5328 5343
imp 562 5344
all 5345
all 5346
all 5347
= 169 570
imp 5349 89
all 5350
imp 5351 89
+ 575 17
= 127 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5352 5358
imp 5359 89
imp 5360 89
imp 5348 5361
imp 5362 89
imp 5363 89
imp 5321 5364
imp 5365 89
imp 5366 89
imp 5314 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
spec 5011 17 1704
* 51 17
s 5374
= 341 5375
imp 5376 89
all 5377
imp 5378 89
* 1 5375
+ 5380 0
= 112 5381
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
imp 5379 5386
imp 5387 89
* 357 17
s 5389
= 358 5390
imp 5391 89
all 5392
imp 5393 89
* 1 5390
+ 5395 51
= 112 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5394 5401
imp 5402 89
= 169 919
imp 5404 89
all 5405
imp 5406 89
* 1 919
+ 5408 17
= 567 5409
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
imp 5407 5414
imp 5415 89
* 374 225
s 5417
= 7 5418
imp 5419 89
all 5420
imp 5421 89
* 1 5418
+ 5423 5
= 567 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5422 5429
imp 5430 89
* 397 225
s 5432
= 396 5433
imp 5434 89
all 5435
imp 5436 89
* 1 5433
+ 5438 18
= 567 5439
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
imp 5437 5444
imp 5445 89
imp 5431 5446
imp 5416 5447
imp 659 5448
all 5449
all 5450
all 5451
imp 5452 5255
imp 5453 89
imp 5454 89
imp 5403 5455
imp 5456 89
imp 5457 89
imp 5388 5458
imp 5459 89
spec 5370 5 1704
mp 5388 1704 1704
mp 5403 1704 1704
= 4935 599
imp 5464 89
all 5465
imp 5466 89
* 223 567
s 5468
= 419 5469
imp 5470 89
all 5471
imp 5472 89
* 1 5469
+ 5474 112
= 515 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5473 5480
imp 5481 89
* 526 567
s 5483
= 7 5484
imp 5485 89
all 5486
imp 5487 89
* 1 5484
+ 5489 5
= 515 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 5488 5495
imp 5496 89
+ 3844 1
* 527 567
s 5499
= 5498 5500
imp 5501 89
all 5502
imp 5503 89
* 1 5500
+ 5505 135
= 515 5506
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
imp 5504 5511
imp 5512 89
imp 5497 5513
imp 5482 5514
imp 5467 5515
= 4946 3072
imp 5517 89
all 5518
imp 5519 89
* 226 515
s 5521
= 169 5522
imp 5523 89
all 5524
imp 5525 89
* 1 5522
+ 5527 17
= 655 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 5526 5533
imp 5534 89
* 734 515
s 5536
= 7 5537
imp 5538 89
all 5539
imp 5540 89
* 1 5537
+ 5542 5
= 655 5543
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
imp 5541 5548
imp 5549 89
* 1249 515
s 5551
= 396 5552
imp 5553 89
all 5554
imp 5555 89
* 1 5552
+ 5557 18
= 655 5558
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
imp 5556 5563
imp 5564 89
imp 5550 5565
imp 5535 5566
imp 5520 5567
all 5568
* 246 655
s 5570
= 169 5571
imp 5572 89
all 5573
imp 5574 89
* 1 5571
+ 5576 17
= 558 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 5575 5582
imp 5583 89
* 374 655
s 5585
= 7 5586
imp 5587 89
all 5588
imp 5589 89
* 1 5586
+ 5591 5
= 558 5592
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
imp 5590 5597
imp 5598 89
* 397 655
s 5600
= 396 5601
imp 5602 89
all 5603
imp 5604 89
* 1 5601
+ 5606 18
= 558 5607
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 5605 5612
imp 5613 89
imp 5599 5614
imp 5584 5615
imp 3720 5616
all 5617
all 5618
spec 5619 17 1704
spec 5569 5 5620
spec 5516 1 5621
+ 655 1
= 5623 725
imp 5624 89
all 5625
imp 5626 89
= 4935 558
imp 5628 89
all 5629
imp 5630 89
+ 558 1
= 5632 5
imp 5633 89
all 5634
imp 5635 89
imp 5636 4943
imp 5631 5637
spec 4957 515 4959
spec 5638 516 5639
mp 659 5640 1704
spec 102 515 1704
mp 5627 5641 5642
mp 729 5622 5643
mp 5416 5644 1704
mp 5431 5645 1704
intro 5646
intro 5647
intro 5648
gen 5649
gen 5650
gen 5651
mp 5452 1704 5652
mp 5254 5653 1704
intro 5654
mp 5454 5463 5655
intro 5656
mp 5457 5462 5657
intro 5658
mp 5460 5461 5659
intro 5660
mp 5372 5373 5661
intro 5662
mp 5013 1704 5663
= 169 1484
imp 5665 89
all 5666
imp 5667 89
imp 1046 292
imp 5668 5669
all 5670
all 5671
imp 5672 89
imp 5218 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
= 169 3111
imp 5681 89
all 5682
imp 5683 89
imp 5684 1142
all 5685
all 5686
imp 5687 89
imp 3570 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 1173 292
imp 1126 5697
all 5698
all 5699
imp 5700 89
imp 1122 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
all 5709
= 2514 1134
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
imp 1132 5715
imp 5716 89
imp 5717 292
imp 1126 5718
all 5719
all 5720
imp 5721 89
imp 1122 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
all 5730
all 5731
spec 1157 17 1704
spec 5732 5 5733
spec 5710 526 5734
spec 5696 2100 5735
+ 127 515
s 5737
+ 5738 1
= 5739 3530
imp 5740 89
all 5741
imp 5742 89
+ 3535 5737
= 17 5744
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 5743 5749
imp 5750 89
imp 5751 89
imp 3527 5752
imp 5753 89
imp 5754 89
imp 373 5755
imp 5756 89
imp 5757 89
imp 356 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
v n12
s 5767
s 5768
= 375 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 414
all 5774
all 5775
all 5776
+ 225 655
s 5778
+ 5779 1
s 1484
* 5781 5
s 5782
= 5780 5783
imp 5784 89
all 5785
imp 5786 89
* 1 5783
+ 5788 5778
= 17 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5787 5794
imp 5795 89
imp 5796 89
imp 5777 5797
imp 5798 89
imp 5799 89
imp 373 5800
imp 5801 89
imp 5802 89
imp 356 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
= 112 349
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
imp 347 5816
imp 5817 89
= 112 366
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 364 5823
imp 5824 89
= 567 314
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
imp 312 5830
imp 5831 89
= 567 387
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 385 5837
imp 5838 89
= 567 405
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 403 5844
imp 5845 89
imp 5839 5846
imp 5832 5847
imp 3523 5848
all 5849
all 5850
all 5851
= 112 5744
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 5743 5857
imp 5858 89
imp 5859 89
imp 5852 5860
imp 5861 89
imp 5862 89
imp 5825 5863
imp 5864 89
imp 5865 89
imp 5818 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
spec 5809 5 1704
spec 5869 1 1704
* 51 127
s 5874
= 341 5875
imp 5876 89
all 5877
imp 5878 89
* 1 5875
+ 5880 0
= 225 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5879 5886
imp 5887 89
= 341 517
imp 5889 89
all 5890
imp 5891 89
= 341 1237
imp 5893 89
all 5894
imp 5895 89
* 51 225
s 5897
= 7 5898
imp 5899 89
all 5900
imp 5901 89
* 1 5898
+ 5903 5
= 567 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5902 5909
imp 5910 89
= 7 5375
imp 5912 89
all 5913
imp 5914 89
+ 5380 5
= 112 5916
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
imp 5915 5921
imp 5922 89
imp 5911 5923
imp 5896 5924
spec 5671 0 1704
spec 5925 0 5926
spec 490 568 1704
mp 5892 5927 5928
mp 5888 5929 1704
mp 356 1704 5930
* 357 127
s 5932
= 358 5933
imp 5934 89
all 5935
imp 5936 89
* 1 5933
+ 5938 51
= 225 5939
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 5937 5944
imp 5945 89
= 358 517
imp 5947 89
all 5948
imp 5949 89
= 358 1237
imp 5951 89
all 5952
imp 5953 89
* 357 225
s 5955
= 7 5956
imp 5957 89
all 5958
imp 5959 89
* 1 5956
+ 5961 5
= 567 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 5960 5967
imp 5968 89
= 7 5390
imp 5970 89
all 5971
imp 5972 89
+ 5395 5
= 112 5974
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
imp 5973 5979
imp 5980 89
imp 5969 5981
imp 5954 5982
spec 5671 51 1704
spec 5983 51 5984
= 341 516
imp 5986 89
all 5987
imp 5988 89
imp 823 2903
spec 175 51 1704
spec 5990 568 5991
spec 490 567 1704
mp 5989 5992 5993
mp 5950 5985 5994
mp 5946 5995 1704
mp 373 1704 5996
= 17 558
imp 5998 89
* 397 515
s 6000
= 396 6001
imp 6002 89
all 6003
imp 6004 89
* 1 6001
+ 6006 18
= 655 6007
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 6005 6012
imp 6013 89
+ 397 1
= 6015 3111
imp 6016 89
all 6017
imp 6018 89
+ 527 1
= 6020 3519
imp 6021 89
all 6022
imp 6023 89
* 527 655
s 6025
= 7 6026
imp 6027 89
all 6028
imp 6029 89
* 1 6026
+ 6031 5
= 558 6032
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 6030 6037
imp 6038 89
* 527 225
s 6040
= 7 6041
imp 6042 89
all 6043
imp 6044 89
* 1 6041
+ 6046 5
= 567 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 6045 6052
imp 6053 89
imp 6039 6054
imp 6024 6055
= 169 5769
imp 6057 89
all 6058
imp 6059 89
* 168 558
s 6061
= 7 6062
imp 6063 89
all 6064
imp 6065 89
* 1 6062
+ 6067 5
= 2514 6068
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
imp 6066 6073
imp 6074 89
imp 6075 1046
imp 6060 6076
all 6077
spec 6078 4958 1704
spec 6056 8 6079
= 6020 6
imp 6081 89
all 6082
imp 6083 89
imp 4943 6084
spec 175 4958 1704
spec 6085 599 6086
mp 3076 6087 1704
mp 6019 6080 6088
* 374 515
s 6090
= 7 6091
imp 6092 89
all 6093
imp 6094 89
* 1 6091
+ 6096 5
= 655 6097
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 6095 6102
imp 6103 89
* 246 515
s 6105
= 169 6106
imp 6107 89
all 6108
imp 6109 89
* 1 6106
+ 6111 17
= 655 6112
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
imp 6110 6117
imp 6118 89
= 4935 3518
imp 6120 89
all 6121
imp 6122 89
* 223 655
s 6124
= 419 6125
imp 6126 89
all 6127
imp 6128 89
* 1 6125
+ 6130 112
= 558 6131
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 6129 6136
imp 6137 89
* 526 655
s 6139
= 7 6140
imp 6141 89
all 6142
imp 6143 89
* 1 6140
+ 6145 5
= 558 6146
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
imp 6144 6151
imp 6152 89
= 5498 6026
imp 6154 89
all 6155
imp 6156 89
+ 6031 135
= 558 6158
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 6157 6163
imp 6164 89
imp 6153 6165
imp 6138 6166
imp 6123 6167
= 4946 5768
imp 6169 89
all 6170
imp 6171 89
* 226 558
s 6173
= 169 6174
imp 6175 89
all 6176
imp 6177 89
* 1 6174
+ 6179 17
= 2514 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6178 6185
imp 6186 89
* 734 558
s 6188
= 7 6189
imp 6190 89
all 6191
imp 6192 89
* 1 6189
+ 6194 5
= 2514 6195
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
imp 6193 6200
imp 6201 89
* 1249 558
s 6203
= 396 6204
imp 6205 89
all 6206
imp 6207 89
* 1 6204
+ 6209 18
= 2514 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
imp 6208 6215
imp 6216 89
imp 6202 6217
imp 6187 6218
imp 6172 6219
all 6220
v n13
s 6222
= 375 6223
imp 6224 89
all 6225
imp 6226 89
* 246 2514
s 6228
= 169 6229
imp 6230 89
all 6231
imp 6232 89
* 1 6229
+ 6234 17
= 3517 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6233 6240
imp 6241 89
* 374 2514
s 6243
= 7 6244
imp 6245 89
all 6246
imp 6247 89
* 1 6244
+ 6249 5
= 3517 6250
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
imp 6248 6255
imp 6256 89
* 397 2514
s 6258
= 396 6259
imp 6260 89
all 6261
imp 6262 89
* 1 6259
+ 6264 18
= 3517 6265
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
imp 6263 6270
imp 6271 89
imp 6257 6272
imp 6242 6273
imp 6227 6274
all 6275
all 6276
spec 6277 17 1704
spec 6221 5 6278
spec 6168 1 6279
mp 3076 6280 1704
= 419 3111
imp 6282 89
all 6283
imp 6284 89
all 6078
s 6223
= 169 6287
imp 6288 89
all 6289
imp 6290 89
* 168 2514
s 6292
= 7 6293
imp 6294 89
all 6295
imp 6296 89
* 1 6293
+ 6298 5
= 3517 6299
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 6297 6304
imp 6305 89
imp 6306 1141
imp 6291 6307
all 6308
all 6309
= 224 3519
imp 6311 89
all 6312
imp 6313 89
* 223 225
s 6315
= 7 6316
imp 6317 89
all 6318
imp 6319 89
* 1 6316
+ 6321 5
= 567 6322
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 6320 6327
imp 6328 89
= 7 6125
imp 6330 89
all 6331
imp 6332 89
+ 6130 5
= 558 6334
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
imp 6333 6339
imp 6340 89
imp 6329 6341
imp 6314 6342
imp 6310 6343
v n14
s 6345
s 6346
= 169 6347
imp 6348 89
all 6349
imp 6350 89
* 168 3517
s 6352
= 7 6353
imp 6354 89
all 6355
imp 6356 89
* 1 6353
+ 6358 5
= 5767 6359
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 6357 6364
imp 6365 89
imp 6366 1173
imp 6351 6367
all 6368
all 6369
imp 1046 6075
imp 6060 6371
imp 6370 6372
all 6373
* 168 5767
s 6375
= 7 6376
imp 6377 89
all 6378
imp 6379 89
* 1 6376
+ 6381 5
= 6222 6382
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 6380 6387
imp 6388 89
imp 6389 6075
imp 1031 6390
all 6391
all 6392
imp 1141 6306
imp 1181 6394
imp 6393 6395
all 6396
all 6397
* 168 6222
s 6399
= 7 6400
imp 6401 89
all 6402
imp 6403 89
* 1 6400
+ 6405 5
= 6345 6406
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 6404 6411
imp 6412 89
= 3517 1039
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 1037 6418
imp 6419 89
imp 6413 6420
imp 1031 6421
all 6422
all 6423
= 558 1087
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 1085 6429
imp 6430 89
imp 6431 6366
imp 1181 6432
imp 6424 6433
all 6434
all 6435
all 6436
* 168 6345
s 6438
= 7 6439
imp 6440 89
all 6441
imp 6442 89
v n15
* 1 6439
+ 6445 5
= 6444 6446
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 6443 6451
imp 6452 89
imp 6453 1046
imp 1031 6454
all 6455
all 6456
imp 1188 6389
imp 1181 6458
imp 6457 6459
all 6460
all 6461
all 6462
all 6463
v n16
= 6465 1166
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 1164 6470
imp 6471 89
imp 6472 1046
imp 1031 6473
all 6474
all 6475
= 6345 1039
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 1037 6481
imp 6482 89
imp 1188 6483
imp 1181 6484
imp 6476 6485
all 6486
all 6487
all 6488
all 6489
all 6490
spec 1197 515 1704
spec 6491 567 6492
spec 6464 127 6493
spec 6437 112 6494
spec 6398 1484 6495
spec 6374 17 6496
spec 6344 5 6497
mp 6286 6498 1704
= 419 374
imp 6500 89
all 6501
imp 6502 89
= 224 526
imp 6504 89
all 6505
imp 6506 89
= 224 5
imp 6508 89
all 6509
imp 6510 89
imp 4943 6511
imp 6507 6512
= 1429 17
imp 6514 89
all 6515
imp 6516 89
imp 108 2763
imp 6517 6518
all 6519
spec 125 168 1704
spec 6520 4958 6521
spec 6513 1484 6522
spec 102 168 1704
mp 6503 6523 6524
mp 3115 6525 1704
mp 6285 6499 6526
mp 321 6527 1704
mp 6119 6281 6528
= 4935 3519
imp 6530 89
all 6531
imp 6532 89
* 526 225
s 6534
= 7 6535
imp 6536 89
all 6537
imp 6538 89
* 1 6535
+ 6540 5
= 567 6541
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 6539 6546
imp 6547 89
imp 6548 6153
imp 6533 6549
imp 6310 6550
spec 6374 168 6496
spec 6551 1 6552
mp 6286 6553 1704
mp 3115 6554 1704
mp 394 6555 1704
mp 6104 6529 6556
mp 6014 6089 6557
intro 6558
= 419 2514
imp 6560 89
all 6561
imp 6562 89
= 4935 6
imp 6564 89
all 6565
imp 6566 89
imp 6511 6567
spec 175 168 1704
spec 6568 558 6569
= 113 2514
imp 6571 89
all 6572
imp 6573 89
= 112 1
imp 6575 89
imp 6576 6511
imp 1079 6577
spec 210 17 1704
spec 6578 558 6579
= 419 3072
imp 6581 89
all 6582
imp 6583 89
= 224 6
imp 6585 89
all 6586
imp 6587 89
imp 6588 1079
spec 846 17 1704
spec 6589 558 6590
imp 6567 6511
spec 846 168 1704
spec 6592 599 6593
mp 3115 6594 1704
mp 6584 6591 6595
mp 6574 6580 6596
mp 5999 6597 1704
mp 6563 6570 6598
mp 3076 6559 6599
mp 412 1704 6600
intro 6601
+ 112 17
s 6603
+ 6604 1
s 3217
* 6606 225
s 6607
= 6605 6608
imp 6609 89
all 6610
imp 6611 89
* 1 6608
+ 6613 6603
= 567 6614
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 6612 6619
imp 6620 89
subst 2920 17 558 1704 3225
+ 5 17
s 6623
+ 6624 1
s 3519
* 6626 225
s 6627
= 6625 6628
imp 6629 89
all 6630
imp 6631 89
* 1 6628
+ 6633 6623
= 567 6634
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
imp 6632 6639
imp 6640 89
* 3072 127
s 6642
= 169 6643
imp 6644 89
all 6645
imp 6646 89
* 1 6643
+ 6648 17
= 225 6649
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 6647 6654
imp 6655 89
= 2766 6643
imp 6657 89
all 6658
imp 6659 89
+ 6648 567
= 225 6661
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 6660 6666
imp 6667 89
* 3518 225
s 6669
= 2975 6670
imp 6671 89
all 6672
imp 6673 89
* 1 6670
+ 6675 515
= 567 6676
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
imp 6674 6681
imp 6682 89
= 7 6670
imp 6684 89
all 6685
imp 6686 89
+ 6675 5
= 567 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6687 6693
imp 6694 89
= 567 1
imp 6695 6696
imp 6683 6697
* 5768 567
s 6699
= 169 6700
imp 6701 89
all 6702
imp 6703 89
* 1 6700
+ 6705 17
= 515 6706
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
imp 6704 6711
imp 6712 89
= 7 6700
imp 6714 89
all 6715
imp 6716 89
+ 6705 5
= 515 6718
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 6717 6723
imp 6724 89
imp 6725 104
imp 6713 6726
all 6727
= 7 6106
imp 6729 89
all 6730
imp 6731 89
+ 6111 5
= 655 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 6732 6738
imp 6739 89
imp 6740 104
imp 6119 6741
all 6742
all 6743
= 558 314
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
imp 312 6749
imp 6750 89
= 558 326
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 325 6756
imp 6757 89
imp 6758 104
imp 6751 6759
all 6760
all 6761
all 6762
spec 339 127 1704
spec 6763 112 6764
spec 6744 558 6765
spec 6728 225 6766
spec 6698 5 6767
* 3072 515
s 6769
= 2766 6770
imp 6771 89
all 6772
imp 6773 89
* 1 6770
+ 6775 567
= 655 6776
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 6774 6781
imp 6782 89
+ 3072 1
= 6784 3111
imp 6785 89
all 6786
imp 6787 89
+ 3518 1
= 6789 3519
imp 6790 89
all 6791
imp 6792 89
* 3518 655
s 6794
= 7 6795
imp 6796 89
all 6797
imp 6798 89
* 1 6795
+ 6800 5
= 558 6801
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 6799 6806
imp 6807 89
imp 6808 6695
imp 6793 6809
spec 6078 558 1704
spec 6810 225 6811
= 6784 3072
imp 6813 89
all 6814
imp 6815 89
= 6789 3518
imp 6817 89
all 6818
imp 6819 89
= 6789 5
imp 6821 89
all 6822
imp 6823 89
imp 6824 6824
imp 6820 6825
+ 5768 1
= 6827 17
imp 6828 89
all 6829
imp 6830 89
= 6827 5
imp 6832 89
all 6833
imp 6834 89
imp 108 6835
imp 6831 6836
all 6837
spec 125 599 1704
spec 6838 599 6839
spec 6826 1484 6840
spec 92 599 1704
mp 6816 6841 6842
spec 102 599 1704
mp 6788 6843 6844
mp 6788 6812 6845
mp 6783 6846 1704
mp 6668 6768 6847
* 6 225
s 6849
= 419 6850
imp 6851 89
all 6852
imp 6853 89
* 1 6850
+ 6855 112
= 567 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 6854 6861
imp 6862 89
subst 6863 17 558 1704 1704
mp 6656 6848 6864
+ 515 5
s 6866
+ 6867 1
= 6868 6628
imp 6869 89
all 6870
imp 6871 89
+ 6633 6866
= 567 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6872 6878
imp 6879 89
* 3111 127
s 6881
= 7 6882
imp 6883 89
all 6884
imp 6885 89
* 1 6882
+ 6887 5
= 225 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6886 6893
imp 6894 89
+ 599 1
= 6896 6882
imp 6897 89
all 6898
imp 6899 89
+ 6887 558
= 225 6901
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
imp 6900 6906
imp 6907 89
* 3519 225
s 6909
= 6784 6910
imp 6911 89
all 6912
imp 6913 89
* 1 6910
+ 6915 2514
= 567 6916
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 6914 6921
imp 6922 89
= 7 6910
imp 6924 89
all 6925
imp 6926 89
+ 6915 5
= 567 6928
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6927 6933
imp 6934 89
= 558 1
imp 6935 6936
imp 6923 6937
* 5769 567
s 6939
= 169 6940
imp 6941 89
all 6942
imp 6943 89
* 1 6940
+ 6945 17
= 515 6946
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
imp 6944 6951
imp 6952 89
= 7 6940
imp 6954 89
all 6955
imp 6956 89
+ 6945 5
= 515 6958
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
imp 6957 6963
imp 6964 89
imp 6965 104
imp 6953 6966
all 6967
spec 6744 599 6765
spec 6968 655 6969
spec 6938 1 6970
* 3111 515
s 6972
= 6896 6973
imp 6974 89
all 6975
imp 6976 89
* 1 6973
+ 6978 558
= 655 6979
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
imp 6977 6984
imp 6985 89
+ 3111 1
= 6987 3111
imp 6988 89
all 6989
imp 6990 89
+ 3519 1
= 6992 3519
imp 6993 89
all 6994
imp 6995 89
* 3519 655
s 6997
= 7 6998
imp 6999 89
all 7000
imp 7001 89
* 1 6998
+ 7003 5
= 558 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7002 7009
imp 7010 89
imp 7011 6935
imp 6996 7012
spec 6078 599 1704
spec 7013 655 7014
spec 92 1484 1704
mp 6991 7015 7016
mp 6986 7017 1704
mp 6908 6971 7018
* 3217 225
s 7020
= 169 7021
imp 7022 89
all 7023
imp 7024 89
* 1 7021
+ 7026 17
= 567 7027
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 7025 7032
imp 7033 89
subst 7034 17 558 1704 1704
mp 6895 7019 7035
subst 6880 655 1 7036 1704
subst 6641 225 5 6865 7037
subst 6621 558 17 6622 7038
mp 412 1704 7039
intro 7040
mp 5999 6602 7041
intro 7042
dne 7043
intro 7044
intro 7045
intro 7046
gen 7047
gen 7048
gen 7049
mp 3119 1704 7050
mp 5218 7051 1704
intro 7052
mp 5221 5997 7053
intro 7054
mp 5224 5931 7055
intro 7056
mp 5227 5873 7057
intro 7058
mp 5871 5872 7059
intro 7060
intro 7061
mp 5672 1704 1704
intro 7063
intro 7064
mp 5674 1704 7065
intro 7066
dne 7067
mp 5672 7062 7068
intro 7069
mp 5218 1704 1704
intro 7071
intro 7072
mp 5674 1704 7073
intro 7074
dne 7075
mp 5218 7070 7076
intro 7077
mp 5675 7078 1704
mp 5811 1704 7079
intro 7080
gen 7081
mp 5677 1704 7082
intro 7083
dne 7084
mp 5766 1704 7085
intro 7086
gen 7087
mp 5680 5736 7088
intro 7089
dne 7090
mp 5233 5664 7091
intro 7092
mp 5236 5307 7093
intro 7094
mp 5306 1704 7095
intro 7096
gen 7097
mp 5256 5270 7098
intro 7099
dne 7100
intro 7101
mp 1221 1704 1704
intro 7103
intro 7104
mp 1223 1704 7105
intro 7106
dne 7107
mp 1221 7102 7108
intro 7109
mp 1206 1704 1704
intro 7111
intro 7112
mp 1223 1704 7113
intro 7114
dne 7115
mp 1206 7110 7116
intro 7117
mp 1224 1704 1704
intro 7119
intro 7120
mp 1226 1704 7121
intro 7122
dne 7123
mp 1224 7118 7124
intro 7125
mp 373 1704 1704
intro 7127
intro 7128
mp 1226 1704 7129
intro 7130
dne 7131
mp 373 7126 7132
intro 7133
mp 1227 1704 1704
intro 7135
intro 7136
mp 1229 1704 7137
intro 7138
dne 7139
mp 1227 7134 7140
intro 7141
mp 356 1704 1704
intro 7143
intro 7144
mp 1229 1704 7145
intro 7146
dne 7147
mp 356 7142 7148
intro 7149
mp 1230 7150 1704
mp 5239 1704 7151
intro 7152
gen 7153
mp 1232 1704 7154
intro 7155
dne 7156
mp 5203 1704 7157
intro 7158
gen 7159
mp 1235 1704 7160
intro 7161
dne 7162
intro 7163
gen 7164
gen 7165
mp 1288 5170 7166
intro 7167
imp 6740 89
all 7169
imp 1173 89
all 7171
imp 7172 89
= 2514 285
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
imp 283 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
all 7183
spec 513 567 1704
spec 7184 225 7185
spec 7173 5 7186
= 7 919
imp 7188 89
all 7189
imp 7190 89
+ 5408 5
= 567 7192
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 7191 7197
imp 7198 89
= 169 5469
imp 7200 89
all 7201
imp 7202 89
+ 5474 17
= 515 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 7203 7209
imp 7210 89
= 7 5469
imp 7212 89
all 7213
imp 7214 89
+ 5474 5
= 515 7216
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
imp 7215 7221
imp 7222 89
imp 7223 104
imp 7211 7224
= 7 5522
imp 7226 89
all 7227
imp 7228 89
+ 5527 5
= 655 7230
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 7229 7235
imp 7236 89
imp 7237 104
imp 5535 7238
all 7239
= 7 5571
imp 7241 89
all 7242
imp 7243 89
+ 5576 5
= 558 7245
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
imp 7244 7250
imp 7251 89
imp 7252 104
imp 5584 7253
all 7254
all 7255
= 2514 314
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 312 7261
imp 7262 89
= 2514 326
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
imp 325 7268
imp 7269 89
imp 7270 104
imp 7263 7271
all 7272
all 7273
all 7274
spec 339 225 1704
spec 7275 127 7276
spec 7256 17 7277
spec 7240 1 7278
spec 7225 5 7279
= 419 127
imp 7281 89
all 7282
imp 7283 89
= 224 225
imp 7285 89
all 7286
imp 7287 89
imp 6341 7223
imp 7288 7289
imp 6075 1141
imp 1126 7291
all 7292
spec 7293 17 1704
spec 7290 1 7294
mp 7284 7295 1704
mp 6740 7296 1704
mp 7199 7280 7297
mp 5416 7298 1704
subst 6341 1 5 7299 1704
mp 6119 1704 7300
intro 7301
gen 7302
mp 7170 7187 7303
intro 7304
dne 7305
intro 7306
intro 7307
intro 7308
gen 7309
gen 7310
gen 7311
gen 7312
gen 7313
gen 7314
gen 7315
mp 1198 7168 7316
intro 7317
imp 903 862
imp 823 7319
all 7320
+ 225 17
+ 7322 1
= 7323 5
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 7321 7328
imp 7329 89
imp 7330 89
imp 823 7331
imp 7332 89
imp 7333 89
all 7334
+ 3647 1
= 7336 5
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
imp 865 7341
imp 7342 89
imp 7343 89
imp 823 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
spec 875 113 1704
spec 7349 5 7350
= 169 515
imp 7352 89
all 7353
imp 7354 89
imp 7355 5697
all 7356
all 7357
imp 7358 89
imp 678 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 1141 1094
imp 1126 7368
all 7369
all 7370
imp 7371 89
all 7372
= 8 225
imp 7374 89
all 7375
imp 7376 89
imp 7377 862
imp 823 7378
all 7379
+ 567 1
= 7381 5
imp 7382 89
all 7383
imp 7384 89
imp 1173 1094
imp 7355 7386
all 7387
all 7388
imp 7389 89
all 7390
imp 7391 89
imp 7385 7392
imp 7380 7393
imp 823 7394
+ 515 1
= 7396 5
imp 7397 89
all 7398
imp 7399 89
imp 6075 1094
imp 1031 7401
all 7402
all 7403
imp 7404 89
all 7405
imp 7406 89
imp 7400 7407
imp 865 7408
imp 823 7409
all 7410
= 5623 5
imp 7412 89
all 7413
imp 7414 89
imp 6420 1094
imp 1031 7416
all 7417
all 7418
imp 7419 89
all 7420
imp 7421 89
imp 7415 7422
imp 865 7423
imp 823 7424
all 7425
all 7426
spec 1107 127 1704
spec 7427 112 7428
spec 7411 17 7429
spec 7395 1 7430
mp 823 7431 1704
mp 7321 7432 1704
= 2866 7322
imp 7434 89
all 7435
imp 7436 89
= 7381 3647
imp 7438 89
all 7439
imp 7440 89
imp 7340 7385
imp 7441 7442
= 7396 17
imp 7444 89
all 7445
imp 7446 89
imp 108 7400
imp 7447 7448
all 7449
spec 125 127 1704
spec 7450 3392 7451
spec 7443 1 7452
= 3392 3392
spec 7435 5 1704
refl 3392
law 7456
mp 7454 7455 7457
intro 7458
mp 7437 7453 7459
mp 7327 7460 1704
mp 2870 7433 7461
= 169 655
imp 7463 89
all 7464
imp 7465 89
imp 6075 292
imp 7466 7467
all 7468
all 7469
imp 7470 89
imp 1441 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
* 226 112
s 7480
= 224 7481
imp 7482 89
all 7483
imp 7484 89
* 1 7481
+ 7486 127
= 5 7487
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
imp 7485 7492
imp 7493 89
= 7 916
imp 7495 89
all 7496
imp 7497 89
* 1 916
+ 7499 5
= 127 7500
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 7498 7505
imp 7506 89
= 112 7500
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 7498 7512
imp 7513 89
imp 7507 7514
imp 7355 7515
all 7516
all 7517
imp 7518 89
imp 7494 7519
imp 7520 89
imp 7521 89
all 7522
imp 7377 951
imp 823 7524
all 7525
= 8 567
imp 7527 89
all 7528
imp 7529 89
imp 7530 1017
imp 823 7531
all 7532
* 568 127
s 7534
= 169 7535
imp 7536 89
all 7537
imp 7538 89
* 1 7535
+ 7540 17
= 5 7541
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
imp 7539 7546
imp 7547 89
= 225 1039
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
imp 1037 7553
imp 7554 89
imp 7555 1053
imp 7466 7556
all 7557
all 7558
imp 7559 89
imp 7548 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 858 7565
imp 7533 7566
imp 1013 7567
imp 858 907
imp 823 7569
all 7570
= 5 5409
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
imp 5407 7576
imp 7577 89
= 567 1134
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
imp 1132 7583
imp 7584 89
= 112 1134
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
imp 1132 7590
imp 7591 89
imp 7585 7592
imp 1031 7593
all 7594
all 7595
imp 7596 89
imp 7578 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 903 7602
imp 7571 7603
imp 899 7604
all 7605
spec 1069 1 1704
spec 1068 5 7607
spec 7606 112 7608
spec 7568 17 7609
mp 819 7610 1704
mp 7526 7611 1704
= 7336 17
imp 7613 89
all 7614
imp 7615 89
= 113 3647
imp 7617 89
all 7618
imp 7619 89
+ 515 127
= 128 7621
imp 7622 89
all 7623
imp 7624 89
+ 7621 1
= 7626 5
imp 7627 89
all 7628
imp 7629 89
imp 7630 1079
imp 7625 7631
= 2866 17
imp 7633 89
all 7634
imp 7635 89
imp 108 2870
imp 7636 7637
all 7638
spec 125 17 1704
spec 7639 7322 7640
spec 7632 5 7641
= 2833 7322
spec 7618 225 1704
spec 2101 225 2102
mp 7643 7644 7645
intro 7646
mp 7620 7642 7647
mp 7616 7648 1704
mp 117 7612 7649
= 169 558
imp 7651 89
all 7652
imp 7653 89
imp 6306 292
imp 7654 7655
all 7656
all 7657
imp 7658 89
imp 3604 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
spec 7665 1 1704
imp 1173 7514
imp 7355 7669
all 7670
all 7671
imp 7672 89
imp 7494 7673
imp 7674 89
spec 7474 17 1704
mp 7494 1704 1704
= 419 655
imp 7678 89
all 7679
imp 7680 89
* 246 567
s 7682
= 7 7683
imp 7684 89
all 7685
imp 7686 89
* 1 7683
+ 7688 5
= 225 7689
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
imp 7687 7694
imp 7695 89
= 127 7689
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
imp 7687 7701
imp 7702 89
imp 7696 7703
imp 7681 7704
= 225 1134
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 1132 7710
imp 7711 89
imp 7585 7712
imp 7654 7713
all 7714
spec 7715 5 1704
spec 7705 1 7716
mp 7355 7717 1704
* 246 558
s 7719
= 7 7720
imp 7721 89
all 7722
imp 7723 89
* 1 7720
+ 7725 5
= 2514 7726
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
imp 7724 7731
imp 7732 89
imp 7733 7696
imp 7681 7734
imp 6306 7585
imp 7654 7736
all 7737
spec 7738 5 1704
spec 7735 1 7739
mp 7355 7740 1704
mp 1173 7741 1704
mp 7507 7718 7742
intro 7743
intro 7744
gen 7745
gen 7746
mp 7672 7677 7747
intro 7748
mp 7675 7676 7749
intro 7750
mp 7476 7668 7751
intro 7752
intro 7753
mp 7518 1704 1704
intro 7755
intro 7756
mp 7520 1704 7757
intro 7758
dne 7759
mp 7518 7754 7760
intro 7761
intro 7677
intro 7763
mp 7520 1704 7764
intro 7765
dne 7766
mp 7494 7762 7767
intro 7768
mp 7521 7769 1704
mp 7667 1704 7770
intro 7771
gen 7772
mp 7523 7650 7773
intro 7774
dne 7775
mp 7479 1704 7776
intro 7777
gen 7778
mp 7373 7462 7779
intro 7780
dne 7781
intro 7782
mp 7327 1704 1704
intro 7784
intro 7785
mp 7329 1704 7786
intro 7787
dne 7788
mp 7327 7783 7789
intro 7790
mp 7321 1704 1704
intro 7792
intro 7793
mp 7329 1704 7794
intro 7795
dne 7796
mp 7321 7791 7797
intro 7798
mp 7330 1704 1704
intro 7800
intro 7801
mp 7332 1704 7802
intro 7803
dne 7804
mp 7330 7799 7805
intro 7806
mp 823 1704 1704
intro 7808
intro 7809
mp 7332 1704 7810
intro 7811
dne 7812
mp 823 7807 7813
intro 7814
mp 7333 7815 1704
mp 7367 1704 7816
intro 7817
gen 7818
mp 7335 7351 7819
intro 7820
dne 7821
gen 7822
gen 7823
gen 7824
gen 7825
mp 1158 7318 7826
intro 7827
= 169 127
imp 7829 89
all 7830
imp 7831 89
imp 1141 7514
imp 7832 7833
all 7834
all 7835
imp 7836 89
all 7837
imp 7838 89
imp 858 7839
all 7840
spec 7840 5 1704
spec 92 5 1704
mp 2295 7842 7843
intro 7844
= 169 223
imp 7846 89
all 7847
imp 7848 89
imp 7849 7833
all 7850
all 7851
imp 7852 89
all 7853
imp 7854 89
imp 958 7855
imp 7840 7856
all 7857
= 2 17
imp 7859 89
all 7860
imp 7861 89
= 169 0
imp 7863 89
all 7864
imp 7865 89
imp 7866 1095
all 7867
all 7868
imp 7869 89
all 7870
imp 7871 89
imp 7862 7872
ind 7840
= 567 7500
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 7498 7879
imp 7880 89
= 0 285
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
imp 283 7886
imp 7887 89
imp 7881 7888
imp 7866 7889
all 7890
all 7891
spec 7870 0 1704
= 169 17
imp 7894 89
all 7895
imp 7896 89
spec 181 5 1704
= 419 0
imp 7899 89
all 7900
imp 7901 89
= 419 5
imp 7903 89
all 7904
imp 7905 89
imp 97 7906
imp 7902 7907
= 224 17
imp 7909 89
all 7910
imp 7911 89
imp 108 6511
imp 7912 7913
all 7914
spec 125 6 1704
spec 7915 0 7916
spec 7908 5 7917
mp 7866 7918 1704
spec 97 5 1704
mp 7862 7919 7920
mp 7897 7898 7921
intro 7922
dne 7923
intro 7924
intro 7925
gen 7926
gen 7927
mp 7892 7893 7928
intro 7929
intro 7930
mp 7873 7874 7931
mp 858 1704 1704
= 169 226
imp 7934 89
all 7935
imp 7936 89
imp 1173 1053
imp 7937 7938
all 7939
all 7940
imp 7941 89
all 7942
imp 7943 89
= 515 7689
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
imp 7687 7949
imp 7950 89
imp 7951 89
all 7952
imp 1141 89
all 7954
imp 7955 89
= 558 285
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
imp 283 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
all 7966
spec 513 225 1704
spec 7967 127 7968
spec 7956 5 7969
= 169 568
imp 7971 89
all 7972
imp 7973 89
imp 6075 7592
imp 7974 7975
all 7976
all 7977
imp 7978 89
all 7979
imp 7980 89
= 169 6316
imp 7982 89
all 7983
imp 7984 89
+ 6321 17
= 5 7986
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
imp 7985 7991
imp 7992 89
imp 7712 7592
imp 1126 7994
all 7995
all 7996
imp 7997 89
imp 7993 7998
imp 7999 89
imp 8000 89
all 8001
= 341 225
imp 8003 89
all 8004
imp 8005 89
= 59 567
imp 8007 89
all 8008
imp 8009 89
imp 7377 8010
imp 823 8011
all 8012
* 226 567
s 8014
= 169 8015
imp 8016 89
all 8017
imp 8018 89
* 1 8015
+ 8020 17
= 5 8021
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
imp 8019 8026
imp 8027 89
= 567 1166
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 1164 8033
imp 8034 89
= 112 1166
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 1164 8040
imp 8041 89
imp 8035 8042
imp 7355 8043
all 8044
all 8045
imp 8046 89
imp 8028 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
imp 7377 8052
imp 8013 8053
imp 8006 8054
= 341 567
imp 8056 89
all 8057
imp 8058 89
= 59 515
imp 8060 89
all 8061
imp 8062 89
imp 858 8063
imp 823 8064
all 8065
= 5 6112
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
imp 6110 8071
imp 8072 89
= 515 6068
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
imp 6066 8078
imp 8079 89
= 112 6068
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
imp 6066 8085
imp 8086 89
imp 8080 8087
imp 1031 8088
all 8089
all 8090
imp 8091 89
imp 8073 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 7530 8097
imp 8066 8098
imp 8059 8099
all 8100
= 655 1039
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 1037 8106
imp 8107 89
imp 8108 1053
imp 1031 8109
all 8110
all 8111
imp 8112 89
imp 1027 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
imp 858 8118
imp 1020 8119
imp 1013 8120
all 8121
all 8122
spec 1069 5 1704
spec 8123 112 8124
spec 8101 17 8125
spec 8055 1 8126
mp 899 8127 1704
= 8 515
imp 8129 89
all 8130
imp 8131 89
imp 8132 8010
imp 823 8133
spec 8134 1 1704
mp 823 8135 1704
= 128 567
imp 8137 89
all 8138
imp 8139 89
= 25 225
imp 8141 89
all 8142
imp 8143 89
imp 2870 108
imp 8144 8145
spec 125 1 1704
spec 124 112 8147
spec 8146 225 8148
mp 903 8149 1704
mp 8140 8150 1704
mp 7530 8136 8151
intro 8152
intro 8153
gen 8154
mp 910 8128 8155
= 7396 127
imp 8157 89
all 8158
imp 8159 89
= 25 655
imp 8161 89
all 8162
imp 8163 89
imp 7415 108
imp 8164 8165
spec 124 567 8147
spec 8166 112 8167
* 223 515
s 8169
= 7 8170
imp 8171 89
all 8172
imp 8173 89
* 1 8170
+ 8175 5
= 655 8176
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 8174 8181
imp 8182 89
= 8 655
imp 8184 89
all 8185
imp 8186 89
imp 8183 8187
= 8 558
imp 8189 89
all 8190
imp 8191 89
imp 1173 8192
all 8193
= 8 2514
imp 8195 89
all 8196
imp 8197 89
imp 7180 8198
all 8199
all 8200
spec 1074 567 1704
spec 8201 225 8202
spec 8194 17 8203
spec 8188 1 8204
mp 7951 8205 1704
mp 8132 8168 8206
mp 8160 8207 1704
mp 903 8156 8208
= 169 516
imp 8210 89
all 8211
imp 8212 89
imp 6306 8042
imp 8213 8214
all 8215
all 8216
imp 8217 89
all 8218
imp 8219 89
spec 8218 1 1704
= 5 225
imp 8222 89
= 419 515
imp 8224 89
all 8225
imp 8226 89
= 567 7245
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
imp 7244 8232
imp 8233 89
= 127 7245
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
imp 7244 8239
imp 8240 89
imp 8234 8241
imp 8227 8242
= 225 6068
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
imp 6066 8248
imp 8249 89
imp 8080 8250
imp 7466 8251
all 8252
spec 8253 5 1704
spec 8243 1 8254
mp 1126 8255 1704
= 7 6229
imp 8257 89
all 8258
imp 8259 89
+ 6234 5
= 3517 8261
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
imp 8260 8266
imp 8267 89
imp 8268 8234
imp 8227 8269
imp 6366 8080
imp 7466 8271
all 8272
spec 8273 5 1704
spec 8270 1 8274
mp 1126 8275 1704
mp 6075 8276 1704
mp 7712 8256 8277
intro 8278
= 25 567
imp 8280 89
all 8281
imp 8282 89
imp 2692 89
imp 8284 7906
imp 121 8285
spec 210 5 1704
spec 8286 225 8287
= 419 6
imp 8289 89
all 8290
imp 8291 89
imp 8292 121
spec 846 5 1704
spec 8293 225 8294
mp 7974 8295 1704
mp 8283 8288 8296
mp 8223 8297 1704
mp 1126 8279 8298
mp 7592 1704 8299
intro 8300
* 6 655
s 8302
= 169 8303
imp 8304 89
all 8305
imp 8306 89
* 1 8303
+ 8308 17
= 127 8309
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
imp 8307 8314
imp 8315 89
subst 3412 5 225 1704 2697
* 568 558
s 8318
= 7 8319
imp 8320 89
all 8321
imp 8322 89
* 1 8319
+ 8324 5
= 2514 8325
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
imp 8323 8330
imp 8331 89
* 516 655
s 8333
= 7 8334
imp 8335 89
all 8336
imp 8337 89
* 1 8334
+ 8339 5
= 127 8340
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
imp 8338 8345
imp 8346 89
= 224 8319
imp 8348 89
all 8349
imp 8350 89
+ 8324 127
= 2514 8352
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 8351 8357
imp 8358 89
* 516 2514
s 8360
= 1429 8361
imp 8362 89
all 8363
imp 8364 89
* 1 8361
+ 8366 225
= 3517 8367
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
imp 8365 8372
imp 8373 89
= 7 8361
imp 8375 89
all 8376
imp 8377 89
+ 8366 5
= 3517 8379
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 8378 8384
imp 8385 89
= 127 1
imp 8386 8387
imp 8374 8388
* 725 3517
s 8390
= 169 8391
imp 8392 89
all 8393
imp 8394 89
* 1 8391
+ 8396 17
= 5767 8397
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
imp 8395 8402
imp 8403 89
= 7 8391
imp 8405 89
all 8406
imp 8407 89
+ 8396 5
= 5767 8409
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
imp 8408 8414
imp 8415 89
imp 8416 104
imp 8404 8417
all 8418
* 246 5767
s 8420
= 169 8421
imp 8422 89
all 8423
imp 8424 89
* 1 8421
+ 8426 17
= 6222 8427
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
imp 8425 8432
imp 8433 89
= 7 8421
imp 8435 89
all 8436
imp 8437 89
+ 8426 5
= 6222 8439
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
imp 8438 8444
imp 8445 89
imp 8446 104
imp 8434 8447
all 8448
all 8449
= 6345 314
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
imp 312 8455
imp 8456 89
= 6345 326
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
imp 325 8462
imp 8463 89
imp 8464 104
imp 8457 8465
all 8466
all 8467
all 8468
spec 339 558 1704
spec 8469 655 8470
spec 8450 225 8471
spec 8419 112 8472
spec 8389 1 8473
mp 8359 8474 1704
mp 8332 8475 1704
subst 8347 112 1 8476 1704
intro 8477
* 6 2514
s 8479
= 169 8480
imp 8481 89
all 8482
imp 8483 89
* 1 8480
+ 8485 17
= 3517 8486
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
imp 8484 8491
imp 8492 89
= 1 567
refl 225
law 8495
subst 8494 225 5 8317 8496
subst 8493 5 225 8497 1704
mp 8332 8478 8498
subst 8316 225 5 8317 8499
mp 7592 1704 8500
intro 8501
mp 8223 8301 8502
intro 8503
dne 8504
intro 8505
intro 8506
gen 8507
gen 8508
mp 7978 8221 8509
intro 8510
intro 8511
mp 7997 1704 1704
intro 8513
intro 8514
mp 7999 1704 8515
intro 8516
dne 8517
mp 7997 8512 8518
intro 8519
mp 7993 1704 1704
intro 8521
intro 8522
mp 7999 1704 8523
intro 8524
dne 8525
mp 7993 8520 8526
intro 8527
mp 8000 8528 1704
mp 8220 1704 8529
intro 8530
gen 8531
mp 8002 8209 8532
intro 8533
dne 8534
mp 7981 1704 8535
intro 8536
gen 8537
mp 7953 7970 8538
intro 8539
dne 8540
mp 7944 1704 8541
intro 8542
gen 8543
mp 7838 7933 8544
intro 8545
dne 8546
intro 8547
= 25 168
imp 8549 89
all 8550
imp 8551 89
imp 186 108
imp 8552 8553
spec 124 193 8147
spec 8554 17 8555
spec 102 1 1704
mp 102 8556 8557
mp 958 8558 1704
mp 858 8548 8559
intro 8560
intro 8561
gen 8562
mp 7858 7932 8563
mp 7841 7845 8564
intro 8565
intro 8566
intro 8567
gen 8568
gen 8569
gen 8570
gen 8571
mp 1108 7828 8572
intro 8573
mp 289 1704 1704
intro 8575
intro 8576
mp 291 1704 8577
intro 8578
dne 8579
+ 5 284
= 8581 127
spec 8142 284 1704
* 5 308
+ 17 8584
= 8585 1
= 1 225
refl 127
law 8588
subst 8587 127 285 1704 8589
= 25 42
spec 15 5 1704
spec 8591 284 8592
subst 8586 285 127 8590 8593
mp 8582 8583 8594
intro 8595
mp 8144 1704 8596
intro 8597
gen 8598
mp 288 8580 8599
intro 8600
dne 8601
intro 8602
gen 8603
gen 8604
gen 8605
gen 8606
mp 1075 8574 8607
intro 8608
= 7 127
imp 8610 89
all 8611
imp 8612 89
* 6850 1
* 6316 17
s 8615
= 8614 8616
imp 8617 89
all 8618
imp 8619 89
imp 8613 8620
all 8621
imp 8622 89
all 8623
imp 204 907
imp 823 8625
all 8626
* 6 567
s 8628
* 8629 1
* 7683 17
s 8631
= 8630 8632
imp 8633 89
all 8634
imp 8635 89
imp 958 8636
all 8637
imp 8638 89
all 8639
imp 8640 89
imp 8627 8641
imp 899 8642
spec 975 17 1704
spec 8643 5 8644
mp 1013 8645 1704
mp 1020 8646 1704
= 419 6316
imp 8648 89
all 8649
imp 8650 89
+ 6321 112
= 5 8652
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 8651 8657
imp 8658 89
imp 1141 7592
imp 1126 8660
all 8661
all 8662
imp 8663 89
imp 8659 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
* 308 5
s 8670
* 307 225
+ 8672 17
* 8671 8673
+ 225 8674
= 8675 314
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
imp 312 8680
imp 8681 89
* 8015 112
s 8683
* 8014 515
+ 8685 127
* 8684 8686
+ 515 8687
= 8688 1039
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
imp 1037 8693
imp 8694 89
imp 1046 8695
imp 1031 8696
all 8697
all 8698
imp 8699 89
imp 8682 8700
imp 8701 89
s 293
* 278 127
+ 8704 5
* 8703 8705
+ 127 8706
spec 8667 8707 1704
= 25 307
imp 8709 89
all 8710
imp 8711 89
imp 121 8292
spec 175 5 1704
spec 8713 278 8714
= 128 307
imp 8716 89
all 8717
imp 8718 89
= 25 127
imp 8720 89
all 8721
imp 8722 89
= 113 225
imp 8724 89
all 8725
imp 8726 89
imp 2870 121
imp 8727 8728
= 128 17
imp 8730 89
all 8731
imp 8732 89
imp 108 1079
imp 8733 8734
all 8735
spec 125 5 1704
spec 8736 112 8737
spec 8729 278 8738
mp 8723 8739 1704
+ 5874 1
= 8741 307
imp 8742 89
all 8743
imp 8744 89
= 128 5874
imp 8746 89
all 8747
imp 8748 89
= 2866 5897
imp 8750 89
all 8751
imp 8752 89
+ 5897 1
= 8754 5
imp 8755 89
all 8756
imp 8757 89
imp 8758 2870
imp 8753 8759
= 7381 17
imp 8761 89
all 8762
imp 8763 89
imp 108 7385
imp 8764 8765
all 8766
* 51 112
spec 125 112 1704
spec 8767 8768 8769
spec 8760 278 8770
= 112 8768
imp 8387 2870
spec 110 112 1704
spec 8773 8768 8774
= 1 5874
spec 56 112 1704
refl 8768
law 8778
subst 8776 8768 112 8777 8779
mp 8772 8775 8780
mp 8749 8771 8781
= 341 246
imp 8783 89
all 8784
imp 8785 89
= 341 223
imp 8787 89
all 8788
imp 8789 89
= 8754 231
imp 8791 89
all 8792
imp 8793 89
imp 2870 8794
imp 8790 8795
= 341 226
imp 8797 89
all 8798
imp 8799 89
+ 5374 1
= 8801 664
imp 8802 89
all 8803
imp 8804 89
imp 108 8805
imp 8800 8806
all 8807
= 8801 148
imp 8809 89
all 8810
imp 8811 89
imp 108 8812
imp 1013 8813
all 8814
all 8815
spec 157 51 1704
spec 8816 168 8817
spec 8808 112 8818
spec 8796 112 8819
spec 490 17 1704
mp 8786 8820 8821
mp 2865 8822 2912
mp 8745 8782 8823
mp 8719 8740 8824
mp 8712 8715 8825
mp 312 1704 8826
* 1 8705
+ 8828 127
* 8829 279
+ 8830 5
= 8707 8831
spec 8677 8829 1704
s 990
* 8834 8673
+ 225 8835
* 1 8673
+ 8837 225
* 8838 308
+ 8839 17
= 8836 8840
* 6316 1
s 8842
* 6315 567
+ 8844 5
* 8843 8845
+ 567 8846
* 1 8845
+ 8848 567
* 8849 6316
+ 8850 5
= 8847 8851
all 8852
* 8015 1
s 8854
* 8014 17
+ 8856 5
* 8855 8857
+ 17 8858
* 1 8857
+ 8860 17
* 8861 8015
+ 8862 5
= 8859 8863
all 8864
all 8865
spec 988 278 1704
spec 8866 127 8867
spec 8853 5 8868
spec 8841 1 8869
mp 8832 8833 8870
intro 8871
mp 8679 8827 8872
intro 8873
mp 8682 1704 8874
* 1033 1
= 8876 8687
imp 8877 89
all 8878
imp 8879 89
* 6106 1
= 8881 5
imp 8882 89
all 8883
imp 8884 89
+ 655 5
= 8886 6112
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
imp 6110 8891
imp 8892 89
imp 8885 8893
imp 6119 8894
+ 8844 112
* 8616 8896
= 169 6125
imp 8898 89
all 8899
imp 8900 89
+ 6130 17
= 558 8902
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
imp 8901 8907
imp 8908 89
* 6125 1
= 8910 5
imp 8911 89
all 8912
imp 8913 89
+ 558 5
= 8915 8902
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
imp 8901 8920
imp 8921 89
imp 8914 8922
imp 8909 8923
all 8924
= 169 7720
imp 8926 89
all 8927
imp 8928 89
+ 7725 17
= 2514 8930
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
imp 8929 8935
imp 8936 89
* 7720 1
= 8938 5
imp 8939 89
all 8940
imp 8941 89
+ 2514 5
= 8943 8930
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
imp 8929 8948
imp 8949 89
imp 8942 8950
imp 8937 8951
all 8952
all 8953
= 3517 314
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
imp 312 8959
imp 8960 89
+ 3517 5
= 8962 314
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 312 8967
imp 8968 89
imp 994 8969
imp 8961 8970
all 8971
all 8972
all 8973
spec 1008 567 1704
spec 8974 225 8975
spec 8954 5 8976
spec 8925 1 8977
spec 8895 8897 8978
mp 1046 8979 1704
= 8876 8684
imp 8981 89
all 8982
imp 8983 89
* 568 515
s 8985
* 8986 127
s 8987
= 8881 8988
imp 8989 89
all 8990
imp 8991 89
* 8988 5
= 8881 8993
imp 8994 89
all 8995
imp 8996 89
imp 8992 8997
= 8910 17
imp 8999 89
all 9000
imp 9001 89
= 8910 69
imp 9003 89
all 9004
imp 9005 89
imp 9002 9006
all 9007
spec 843 6850 1704
spec 9008 8616 9009
spec 8998 8896 9010
= 7 567
imp 9012 89
all 9013
imp 9014 89
* 6 515
s 9016
* 9017 1
= 9018 8988
imp 9019 89
all 9020
imp 9021 89
imp 9015 9022
spec 9023 5 1704
mp 1031 9024 1704
mp 8984 9011 9025
mp 8880 8980 9026
intro 9027
intro 9028
gen 9029
gen 9030
mp 8699 8875 9031
intro 9032
mp 8702 8708 9033
intro 9034
mp 8669 1704 9035
intro 9036
gen 9037
mp 8624 8647 9038
intro 9039
dne 9040
intro 9041
intro 9042
intro 9043
gen 9044
gen 9045
gen 9046
gen 9047
mp 1070 8609 9048
intro 9049
mp 312 1704 1704
intro 9051
intro 9052
mp 320 1704 9053
intro 9054
dne 9055
mp 312 1704 9056
mp 318 1704 1704
intro 9058
intro 9059
mp 320 1704 9060
intro 9061
dne 9062
+ 567 17
= 9064 8652
imp 9065 89
all 9066
imp 9067 89
= 8842 17
imp 9069 89
all 9070
+ 515 112
+ 8020 127
= 9072 9073
imp 9074 89
all 9075
imp 9076 89
* 8 6316
+ 9078 112
= 9064 9079
spec 9075 8 1704
* 18 8015
+ 9082 127
= 2100 9083
* 5 6316
+ 9085 112
= 1 515
refl 567
law 9088
subst 9087 567 9086 1704 9089
* 17 8015
+ 9091 127
+ 9092 1
= 9093 9083
* 8015 5
= 1 9095
refl 8842
law 9097
subst 9096 8842 17 1704 9098
subst 2920 17 8842 9099 3225
+ 9092 9095
= 9101 1
* 127 225
* 1 9103
* 1 225
* 5 9103
* 5 225
+ 9107 112
+ 9106 9108
+ 5 9109
+ 9105 9110
+ 9104 9111
+ 1 9112
= 1 9083
= 9083 1
+ 9106 9107
+ 5 9116
+ 9105 9117
+ 9104 9118
+ 1 9119
+ 9120 112
* 225 567
* 5 9122
* 5 567
* 17 9122
* 17 567
+ 9125 9126
+ 17 9127
+ 9124 9128
+ 9123 9129
+ 5 9130
+ 9131 127
= 9132 1
+ 9119 112
+ 1 9134
+ 9130 127
+ 5 9136
= 9137 8
= 9136 1
+ 9118 112
+ 9104 9140
+ 9129 127
+ 9123 9142
+ 9123 1
= 9143 9144
= 9142 1
+ 9117 112
+ 9105 9147
+ 9128 127
+ 9124 9149
+ 9124 1
= 9150 9151
= 9149 1
+ 9116 112
+ 5 9154
+ 9127 127
+ 17 9156
= 9157 25
+ 9127 1
+ 9126 1
+ 9125 9160
= 9159 9161
* 567 515
* 112 9163
+ 9164 5
+ 9165 1
+ 9164 8
= 9166 9167
all 9168
spec 23 9106 1704
spec 9169 9107 9170
spec 9162 112 9171
refl 9155
law 9173
subst 9158 9154 9109 9172 9174
+ 9128 1
+ 17 9159
= 9176 9177
+ 112 8
= 159 9179
all 9180
spec 23 5 1704
spec 9181 9116 9182
spec 9178 112 9183
subst 9153 9155 9110 9175 9184
refl 9148
law 9186
subst 9152 9147 9110 9185 9187
+ 9129 1
+ 9124 9176
= 9189 9190
* 17 515
+ 9192 5
+ 9193 1
+ 9192 8
= 9194 9195
all 9196
spec 23 9105 1704
spec 9197 9117 9198
spec 9191 112 9199
subst 9146 9148 9111 9188 9200
refl 9141
law 9202
subst 9145 9140 9111 9201 9203
+ 9130 1
+ 9123 9189
= 9205 9206
* 17 9163
+ 9208 5
+ 9209 1
+ 9208 8
= 9210 9211
all 9212
spec 23 9104 1704
spec 9213 9118 9214
spec 9207 112 9215
subst 9139 9141 9112 9204 9216
refl 9135
law 9218
subst 9138 9134 9112 9217 9219
+ 9131 1
+ 5 9205
= 9221 9222
spec 23 1 1704
spec 22 9119 9224
spec 9223 112 9225
subst 9133 9135 9113 9220 9226
= 9083 2790
= 9082 1
+ 9103 225
+ 51 9230
* 13 9231
+ 9122 567
+ 51 9233
* 6623 9234
= 9235 1
+ 9104 9105
+ 1 9237
+ 9238 9117
+ 9123 9124
+ 5 9240
+ 9241 9128
= 9242 1
+ 9237 9117
+ 1 9244
+ 9240 9128
+ 5 9246
= 9247 8
+ 9240 1
+ 9123 9151
= 9249 9250
spec 9213 9105 9214
spec 9251 9117 9252
refl 9245
law 9254
subst 9248 9244 9119 9253 9255
+ 9241 1
+ 5 9249
= 9257 9258
spec 22 9237 9224
spec 9259 9117 9260
subst 9243 9245 9120 9256 9261
* 1 9231
* 5 9231
+ 9263 9264
* 5 9234
* 17 9234
+ 9266 9267
= 9268 1
+ 9238 9264
+ 9241 9267
= 9271 9257
= 9267 1
* 5 51
* 5 9230
+ 9274 9275
* 17 51
* 17 9233
+ 9277 9278
= 9279 1
+ 5 9275
+ 17 9278
= 9282 25
+ 9122 1
* 17 9284
+ 9125 70
= 9285 9286
* 112 8
+ 148 832
= 9288 9289
all 9290
spec 74 5 1704
spec 9291 9103 9292
spec 9287 225 9293
refl 9281
law 9295
subst 9283 9275 9116 9294 9296
+ 1 9278
= 9279 9298
spec 53 5 1704
refl 9276
law 9301
subst 9299 9274 5 9300 9302
subst 9280 9281 9117 9297 9303
* 17 341
+ 9277 70
= 9305 9306
spec 9291 51 9292
spec 9307 9230 9308
subst 9273 9276 9117 9304 9309
refl 9270
law 9311
subst 9272 9264 9117 9310 9312
+ 1 9267
= 9268 9314
= 9266 1
* 1 9230
+ 52 9317
* 5 9233
+ 9274 9319
= 9320 1
+ 1 9317
+ 5 9319
= 9323 8
* 5 9284
+ 9123 59
= 9325 9326
spec 74 1 1704
spec 73 9103 9328
spec 9327 225 9329
refl 9322
law 9331
subst 9324 9317 9237 9330 9332
+ 1 9319
= 9320 9334
spec 53 1 1704
refl 9318
law 9337
subst 9335 52 1 9336 9338
subst 9321 9322 9238 9333 9339
* 5 341
+ 9274 59
= 9341 9342
spec 73 51 9328
spec 9343 9230 9344
subst 9316 9318 9238 9340 9345
refl 9265
law 9347
subst 9315 9263 9238 9346 9348
subst 9269 9270 9239 9313 9349
* 6623 1
+ 59 70
= 9351 9352
spec 80 1 1704
spec 79 5 9354
spec 9353 9231 9355
subst 9236 9265 9239 9350 9356
subst 9236 9239 9120 9262 9357
* 13 6316
* 6623 8015
= 9360 9351
= 8015 1
+ 9230 51
+ 9233 51
= 9364 1
+ 51 225
+ 9103 9366
+ 9122 341
+ 51 9284
= 9368 9369
+ 9163 8
+ 9163 1
+ 5 9372
= 9371 9373
all 9374
spec 34 9103 1704
spec 9375 51 9376
spec 9370 225 9377
+ 225 51
+ 9103 9379
+ 567 51
+ 9122 9381
= 9382 9284
+ 1 567
= 7381 9384
spec 15 225 1704
spec 9385 51 9386
refl 9380
law 9388
subst 9383 9379 9366 9387 9389
+ 9233 1
+ 9122 7381
= 9391 9392
+ 9163 5
+ 9394 1
= 9395 9371
all 9396
spec 23 9103 1704
spec 9397 225 9398
spec 9393 51 9399
subst 9365 9380 9367 9390 9400
subst 9365 9367 9231 9378 9401
s 9230
= 1 9364
+ 9230 0
s 9405
+ 9233 0
s 9407
= 9408 193
add0 9230
law 9410
refl 9406
law 9412
subst 9409 9405 9230 9411 9413
addS 9230 0
law 9415
subst 9365 9406 9403 9414 9416
refl 9363
law 9418
subst 9404 9363 9403 9417 9419
= 8015 193
= 8014 1
+ 51 127
* 9423 225
* 9366 567
= 9425 1
+ 225 9103
spec 9385 9103 9386
+ 5897 9103
* 51 567
+ 9430 9122
+ 1 9122
= 9431 9432
spec 56 225 1704
refl 9429
law 9435
subst 9433 5897 225 9434 9436
* 9366 1
* 225 1
+ 55 9439
= 9438 9440
spec 4825 127 4826
spec 9441 225 9442
subst 9426 9429 9427 9437 9443
subst 9426 9427 9230 9428 9444
* 1 567
= 8014 9446
= 226 1
+ 1 225
= 2866 9449
spec 15 127 1704
spec 9450 51 9451
= 1 9379
= 9379 1
+ 225 0
s 9455
= 9456 193
add0 127
law 9458
refl 2798
law 9460
subst 9457 2797 127 9459 9461
addS 127 0
law 9463
subst 9454 2798 223 9462 9464
refl 2794
law 9466
subst 9453 2794 223 9465 9467
subst 9448 2794 9423 9452 9468
refl 6315
law 9470
subst 9447 223 9423 9469 9471
subst 9422 9424 9230 9445 9472
refl 6316
law 9474
subst 9421 6315 9230 9473 9475
subst 9362 9403 9363 9420 9476
subst 9362 9363 9231 9402 9477
refl 9359
law 9479
subst 9361 6316 9231 9478 9480
= 9082 8020
spec 8591 1 8592
refl 9078
law 9484
subst 9482 8 13 9483 9485
subst 9229 9359 9232 9481 9486
subst 9229 9232 9120 9358 9487
refl 9079
law 9489
subst 9228 9078 9120 9488 9490
subst 9115 9121 9113 9227 9491
subst 9114 9079 9113 9492 9490
+ 9110 9238
+ 9126 127
+ 9125 9495
+ 17 9496
+ 9497 9241
= 9498 1
+ 9105 9109
+ 9104 9500
+ 1 9501
+ 5 9502
+ 9124 9496
+ 9123 9504
+ 5 9505
+ 17 9506
= 9507 1
+ 5 9501
+ 1 9509
+ 17 9505
+ 5 9511
= 9512 8
= 9511 1
+ 5 9500
+ 9104 9515
+ 17 9504
+ 9123 9517
= 9518 9144
+ 17 9151
+ 9124 25
= 9520 9521
+ 5 113
= 9179 9523
all 9524
spec 34 5 1704
spec 9525 9105 9526
spec 9522 9109 9527
refl 9516
law 9529
subst 9519 9515 9111 9528 9530
+ 17 9144
+ 9123 25
= 9532 9533
spec 9525 9104 9526
spec 9534 9500 9535
subst 9514 9516 9112 9531 9536
refl 9510
law 9538
subst 9513 9509 9112 9537 9539
spec 9525 1 9526
spec 32 9501 9541
subst 9508 9510 9113 9540 9542
+ 9109 9238
+ 5 9544
+ 9496 9241
+ 17 9546
= 9547 25
= 9546 1
+ 9105 9108
+ 9104 9550
+ 1 9551
+ 9106 9552
+ 9124 9495
+ 9123 9554
+ 5 9555
+ 9125 9556
= 9557 1
+ 9106 9551
+ 1 9559
+ 9125 9555
+ 5 9561
= 9562 8
= 9561 1
+ 9106 9550
+ 9104 9565
+ 9125 9554
+ 9123 9567
= 9568 9144
+ 9125 9151
+ 9125 1
+ 9124 9571
= 9570 9572
+ 9164 1
+ 5 9574
= 9167 9575
all 9576
spec 34 9106 1704
spec 9577 9105 9578
spec 9573 9108 9579
refl 9566
law 9581
subst 9569 9565 9500 9580 9582
+ 9125 9144
+ 9123 9571
= 9584 9585
spec 9577 9104 9578
spec 9586 9550 9587
subst 9564 9566 9501 9583 9588
refl 9560
law 9590
subst 9563 9559 9501 9589 9591
+ 9125 8
+ 5 9571
= 9593 9594
spec 9577 1 9578
spec 9595 9551 9596
subst 9558 9560 9502 9592 9597
+ 9108 9238
+ 9106 9599
+ 9495 9241
+ 9125 9601
= 9602 9571
= 9601 1
+ 9105 112
+ 9104 9605
+ 1 9606
+ 9107 9607
+ 9124 127
+ 9123 9609
+ 5 9610
+ 9126 9611
= 9612 1
+ 9107 9606
+ 1 9614
+ 9126 9610
+ 5 9616
= 9617 8
= 9616 1
+ 9107 9605
+ 9104 9620
+ 9126 9609
+ 9123 9622
= 9623 9144
+ 9126 9151
+ 9124 9160
= 9625 9626
* 112 515
+ 9628 8
+ 9628 1
+ 5 9630
= 9629 9631
all 9632
spec 34 9107 1704
spec 9633 9105 9634
spec 9627 112 9635
refl 9621
law 9637
subst 9624 9620 9550 9636 9638
+ 9126 9144
+ 9123 9160
= 9640 9641
spec 9633 9104 9634
spec 9642 9605 9643
subst 9619 9621 9551 9639 9644
refl 9615
law 9646
subst 9618 9614 9551 9645 9647
+ 9126 8
+ 5 9160
= 9649 9650
spec 9633 1 9634
spec 9651 9606 9652
subst 9613 9615 9552 9648 9653
+ 112 9238
+ 9107 9655
+ 127 9241
+ 9126 9657
= 9658 9160
= 9657 1
+ 112 9237
+ 1 9661
+ 127 9240
+ 5 9663
= 9664 8
= 9663 1
+ 112 9105
+ 9104 9667
+ 127 9124
+ 9123 9669
= 9670 9144
spec 2791 9105 2792
refl 9668
law 9673
subst 9671 9667 9605 9672 9674
+ 127 9144
+ 9123 128
= 9676 9677
+ 225 8
+ 5 2866
= 9679 9680
all 9681
spec 34 112 1704
spec 9682 9104 9683
spec 9678 9105 9684
subst 9666 9668 9606 9675 9685
refl 9662
law 9687
subst 9665 9661 9606 9686 9688
+ 127 8
+ 5 128
= 9690 9691
spec 9682 1 9683
spec 9692 9237 9693
subst 9660 9662 9607 9689 9694
refl 9656
law 9696
subst 9659 9655 9607 9695 9697
+ 9495 1
+ 9126 128
= 9699 9700
+ 9628 5
+ 9702 1
= 9703 9629
all 9704
spec 23 9107 1704
spec 9705 112 9706
spec 9701 9238 9707
subst 9604 9656 9608 9698 9708
subst 9604 9608 9552 9654 9709
refl 9600
law 9711
subst 9603 9599 9552 9710 9712
+ 9496 1
+ 9125 9699
= 9714 9715
spec 9169 9108 9170
spec 9716 9238 9717
subst 9549 9600 9553 9713 9718
subst 9549 9553 9502 9598 9719
refl 9545
law 9721
subst 9548 9544 9502 9720 9722
+ 9497 1
+ 17 9714
= 9724 9725
spec 9181 9109 9182
spec 9726 9238 9727
subst 9499 9545 9503 9723 9728
subst 9499 9503 9113 9543 9729
+ 9110 8842
+ 9497 9095
= 9732 9724
= 9095 1
* 9231 1
* 9234 5
= 9736 1
* 9230 1
+ 55 9738
* 9233 5
+ 342 9740
= 9741 1
+ 1 9738
+ 5 9740
= 9744 8
= 9740 1
* 9103 1
+ 9747 9439
* 9122 5
* 567 5
+ 9749 9750
= 9751 1
+ 9104 9439
+ 9123 9750
= 9754 9144
* 567 1
= 9756 9446
spec 66 225 1704
spec 9757 1 9758
refl 9753
law 9760
subst 9755 9439 9105 9759 9761
+ 1 9750
= 9751 9763
= 9749 1
* 127 9105
* 225 9124
= 9767 1
* 1 127
* 9769 225
* 9107 1
* 5 9439
= 9771 9772
spec 86 1 1704
spec 85 127 9774
spec 9773 225 9775
* 127 1
* 9777 225
* 225 5
* 9779 567
= 9780 9446
= 9439 9105
spec 66 127 1704
spec 9782 1 9783
refl 9778
law 9785
subst 9781 9777 9769 9784 9786
= 1 9780
* 9779 1
* 225 59
= 9789 9790
* 9750 1
* 567 59
= 9792 9793
all 9794
spec 86 127 1704
spec 9795 1 9796
spec 9791 225 9797
subst 9788 9778 9766 9798 9786
subst 9768 9778 9770 9787 9799
subst 9768 9770 9104 9776 9800
* 127 9439
* 225 9750
= 9803 9439
refl 9802
law 9805
subst 9804 9439 9105 9759 9806
* 9122 1
* 225 9756
= 9808 9809
spec 9795 225 9796
spec 9810 1 9811
subst 9765 9802 9766 9807 9812
subst 9765 9766 9104 9801 9813
refl 9748
law 9815
subst 9764 9747 9104 9814 9816
subst 9752 9753 9237 9762 9817
* 9233 1
+ 9808 9756
= 9819 9820
* 9394 1
* 9163 1
+ 9823 59
= 9822 9824
all 9825
spec 80 9103 1704
spec 9826 225 9827
spec 9821 1 9828
subst 9746 9748 9237 9818 9829
refl 9743
law 9831
subst 9745 9738 9237 9830 9832
+ 1 9740
= 9741 9834
spec 56 1 1704
refl 9739
law 9837
subst 9835 55 1 9836 9838
subst 9742 9743 9238 9833 9839
* 9234 1
+ 55 9819
= 9841 9842
spec 4825 9230 4826
spec 9843 1 9844
subst 9737 9739 9238 9840 9845
= 9095 64
subst 9847 6316 9231 9478 9098
subst 9734 9735 9238 9846 9848
refl 9731
law 9850
subst 9733 8842 9238 9849 9851
+ 1 9095
= 9101 9853
= 9092 1
= 9092 2790
= 9091 1
= 9091 70
refl 9085
law 9859
subst 9858 6316 9231 9478 9860
subst 9857 9264 9117 9310 9861
refl 9086
law 9863
subst 9856 9085 9117 9862 9864
subst 9855 9147 9110 9185 9865
+ 9086 8842
refl 9867
law 9868
subst 9854 9086 9110 9866 9869
subst 9102 9731 9494 9852 9870
subst 9102 9494 9113 9730 9871
subst 9102 9113 9079 9493 9872
subst 9094 8842 17 9100 9873
subst 9084 9086 567 9090 9874
mp 9080 9081 9875
intro 9876
mp 9077 1704 9877
intro 9878
gen 9879
mp 9071 1704 9880
intro 9881
dne 9882
mp 9068 1704 9883
intro 9884
gen 9885
mp 317 9063 9886
intro 9887
dne 9888
mp 999 9057 9889
intro 9890
intro 9891
intro 9892
gen 9893
gen 9894
gen 9895
gen 9896
gen 9897
mp 1009 9050 9898
intro 9899
* 127 112
+ 9901 17
* 1109 9902
+ 112 9903
= 9904 1
* 5 112
* 1 9906
* 17 112
* 1 9908
* 112 112
* 17 9910
* 1 9911
+ 17 9908
+ 5 9913
+ 9912 9914
+ 9909 9915
+ 9907 9916
+ 64 9917
* 5 9902
+ 9919 112
* 9920 223
+ 9921 17
= 1 9922
= 9922 1
+ 9912 9913
+ 9909 9925
+ 9907 9926
+ 64 9927
+ 9928 5
* 5 17
* 17 127
* 5 9931
* 112 127
* 5 9933
* 127 127
* 112 9935
* 5 9936
+ 112 9933
+ 9937 9938
+ 9934 9939
+ 9932 9940
+ 9930 9941
+ 9942 17
= 9943 1
+ 9927 5
+ 64 9945
+ 9941 17
+ 9930 9947
+ 9930 1
= 9948 9949
= 9947 1
+ 9926 5
+ 9907 9952
+ 9940 17
+ 9932 9954
+ 9932 1
= 9955 9956
= 9954 1
+ 9925 5
+ 9909 9959
+ 9939 17
+ 9934 9961
+ 9934 1
= 9962 9963
= 9961 1
+ 9913 5
+ 9912 9966
+ 9938 17
+ 9937 9968
+ 9937 1
= 9969 9970
= 9968 1
+ 5 9908
+ 17 9973
+ 112 25
+ 17 113
= 9975 9976
all 9692
spec 34 17 1704
spec 9978 5 9979
spec 9977 9908 9980
+ 9908 5
+ 17 9982
+ 9933 17
+ 112 9984
= 9985 113
+ 9933 1
+ 1 9933
= 9987 9988
spec 15 9908 1704
spec 9989 5 9990
refl 9983
law 9992
subst 9986 9982 9973 9991 9993
+ 9938 1
+ 112 9987
= 9995 9996
+ 3392 1
= 9998 9690
all 9999
spec 23 17 1704
spec 10000 9908 10001
spec 9997 5 10002
subst 9972 9983 9974 9994 10003
subst 9972 9974 9914 9981 10004
refl 9967
law 10006
subst 9971 9966 9914 10005 10007
+ 9939 1
+ 9937 9995
= 10009 10010
* 225 225
* 127 10012
* 17 10013
+ 10014 5
+ 10015 1
+ 10014 8
= 10016 10017
all 10018
spec 23 9912 1704
spec 10019 9913 10020
spec 10011 5 10021
subst 9965 9967 9915 10008 10022
refl 9960
law 10024
subst 9964 9959 9915 10023 10025
+ 9940 1
+ 9934 10009
= 10027 10028
* 17 9103
+ 10030 5
+ 10031 1
+ 10030 8
= 10032 10033
all 10034
spec 23 9909 1704
spec 10035 9925 10036
spec 10029 5 10037
subst 9958 9960 9916 10026 10038
refl 9953
law 10040
subst 9957 9952 9916 10039 10041
+ 9941 1
+ 9932 10027
= 10043 10044
* 112 225
* 17 10046
+ 10047 5
+ 10048 1
+ 10047 8
= 10049 10050
all 10051
spec 23 9907 1704
spec 10052 9926 10053
spec 10045 5 10054
subst 9951 9953 9917 10042 10055
refl 9946
law 10057
subst 9950 9945 9917 10056 10058
+ 9942 1
+ 9930 10043
= 10060 10061
+ 9982 1
+ 9908 8
= 10063 10064
all 10065
spec 23 64 1704
spec 10066 9927 10067
spec 10062 5 10068
subst 9944 9946 9918 10059 10069
= 9922 42
= 9921 1
+ 9909 17
+ 64 10073
* 10074 2064
+ 9934 112
+ 9930 10076
* 10077 9423
= 10078 1
+ 64 9907
+ 10080 9926
+ 9930 9932
+ 10082 1
+ 9930 9956
= 10083 10084
spec 10066 9907 10067
spec 10085 9926 10086
* 64 2064
* 10073 2064
+ 10088 10089
* 9930 9423
* 10076 9423
+ 10091 10092
= 10093 1
+ 10080 10089
+ 10082 10092
= 10096 10083
= 10092 1
+ 9909 9912
+ 10099 9913
+ 9934 9937
+ 10101 1
+ 9934 9970
= 10102 10103
spec 10035 9912 10036
spec 10104 9913 10105
* 9909 2064
* 17 2064
+ 10107 10108
* 9934 9423
* 112 9423
+ 10110 10111
= 10112 1
+ 10099 10108
+ 10101 10111
= 10115 10102
= 10111 1
+ 9277 9908
* 112 51
+ 10119 9933
= 10120 9988
spec 53 17 1704
refl 10118
law 10123
subst 10121 9277 17 10122 10124
* 112 341
+ 10119 832
= 10126 10127
* 127 8
* 127 5
+ 10130 9777
= 10129 10131
all 10132
spec 74 17 1704
spec 10133 51 10134
spec 10128 112 10135
subst 10117 10118 9913 10125 10136
refl 10114
law 10138
subst 10116 10108 9913 10137 10139
+ 1 10111
= 10112 10141
= 10110 1
* 9909 51
* 9909 112
+ 10144 10145
* 9934 51
* 9934 127
+ 10147 10148
= 10149 1
+ 9909 10145
+ 9934 10148
= 10152 9963
= 10148 1
* 9908 112
* 1 10155
* 9933 127
* 5 10157
= 10158 59
* 9933 1
* 112 9777
= 10160 10161
* 10130 1
* 127 59
= 10163 10164
all 10165
spec 86 17 1704
spec 10166 112 10167
spec 10162 112 10168
refl 10156
law 10170
subst 10159 10155 9911 10169 10171
* 9934 1
* 5 10160
= 10173 10174
spec 85 9908 9774
spec 10175 112 10176
subst 10154 10156 9912 10172 10177
refl 10151
law 10179
subst 10153 10145 9912 10178 10180
+ 1 10148
= 10149 10182
spec 53 9909 1704
refl 10146
law 10185
subst 10183 10144 9909 10184 10186
subst 10150 10151 10099 10181 10187
* 9934 341
+ 10147 10173
= 10189 10190
* 10030 8
* 10030 5
* 10030 1
+ 10193 10194
= 10192 10195
all 10196
spec 74 9909 1704
spec 10197 51 10198
spec 10191 112 10199
subst 10143 10146 10099 10188 10200
refl 10109
law 10202
subst 10142 10107 10099 10201 10203
subst 10113 10114 10100 10140 10204
* 10076 1
+ 10173 832
= 10206 10207
* 10031 1
+ 10194 59
= 10209 10210
all 10211
spec 80 9909 1704
spec 10212 17 10213
spec 10208 2064 10214
subst 10098 10109 10100 10205 10215
subst 10098 10100 9926 10106 10216
refl 10095
law 10218
subst 10097 10089 9926 10217 10219
+ 1 10092
= 10093 10221
= 10091 1
* 64 51
* 64 112
+ 10224 10225
* 9930 51
* 9930 127
+ 10227 10228
= 10229 1
+ 64 10225
+ 9930 10228
= 10232 9949
* 9930 1
* 5 70
= 10234 10235
spec 85 5 9774
spec 10236 112 10237
refl 10231
law 10239
subst 10233 10225 9907 10238 10240
+ 1 10228
= 10229 10242
spec 53 64 1704
refl 10226
law 10245
subst 10243 10224 64 10244 10246
subst 10230 10231 10080 10241 10247
* 9930 341
+ 10227 10234
= 10249 10250
* 9908 8
* 9908 5
* 9908 1
+ 10253 10254
= 10252 10255
all 10256
spec 74 64 1704
spec 10257 51 10258
spec 10251 112 10259
subst 10223 10226 10080 10248 10260
refl 10090
law 10262
subst 10222 10088 10080 10261 10263
subst 10094 10095 10081 10220 10264
* 10077 1
+ 10234 10206
= 10266 10267
* 9982 1
+ 10254 59
= 10269 10270
all 10271
spec 80 64 1704
spec 10272 10073 10273
spec 10268 2064 10274
subst 10079 10090 10081 10265 10275
subst 10079 10081 9928 10087 10276
* 10074 246
* 10077 223
= 10279 10266
refl 10278
law 10281
subst 10280 246 2064 2819 10282
* 1 223
= 9921 10284
= 9920 1
+ 64 9909
+ 10287 17
+ 9930 9934
+ 10289 1
+ 9930 9963
= 10290 10291
spec 10066 9909 10067
spec 10292 17 10293
= 9920 2100
= 9919 1
* 1 9973
* 5 25
+ 9930 59
= 10298 10299
spec 73 5 9328
spec 10300 9908 10301
= 9919 59
= 9902 1
= 9902 42
= 9777 9769
spec 66 112 1704
spec 10306 17 10307
refl 978
law 10309
subst 10305 888 9908 10308 10310
subst 10304 9982 9973 9991 10311
refl 981
law 10313
subst 10303 978 9973 10312 10314
subst 10296 10297 10287 10302 10315
refl 982
law 10317
subst 10295 981 10287 10316 10318
subst 10286 10288 10074 10294 10319
refl 983
law 10321
subst 10285 982 10074 10320 10322
subst 10072 10278 10075 10283 10323
subst 10072 10075 9928 10277 10324
refl 984
law 10326
subst 10071 983 9928 10325 10327
subst 9924 9929 9918 10070 10328
subst 9923 984 9918 10329 10327
+ 9912 9973
+ 9909 10331
+ 9907 10332
+ 64 10333
+ 17 10334
+ 17 9933
+ 9937 10336
+ 9934 10337
+ 9932 10338
+ 9930 10339
+ 112 10340
= 10341 1
+ 17 10333
+ 64 10343
+ 112 10339
+ 9930 10345
= 10346 9949
= 10345 1
+ 17 10332
+ 9907 10349
+ 112 10338
+ 9932 10351
= 10352 9956
= 10351 1
+ 17 10331
+ 9909 10355
+ 112 10337
+ 9934 10357
= 10358 9963
= 10357 1
+ 9912 9974
+ 112 10336
+ 9937 10362
= 10363 9970
refl 10361
law 10365
subst 10364 9974 9914 9981 10366
+ 112 9970
+ 9937 113
= 10368 10369
spec 9978 9912 9979
spec 10370 9973 10371
subst 10360 10361 9915 10367 10372
refl 10356
law 10374
subst 10359 10355 9915 10373 10375
+ 112 9963
+ 9934 113
= 10377 10378
spec 9978 9909 9979
spec 10379 10331 10380
subst 10354 10356 9916 10376 10381
refl 10350
law 10383
subst 10353 10349 9916 10382 10384
+ 112 9956
+ 9932 113
= 10386 10387
spec 9978 9907 9979
spec 10388 10332 10389
subst 10348 10350 9917 10385 10390
refl 10344
law 10392
subst 10347 10343 9917 10391 10393
+ 112 9949
+ 9930 113
= 10395 10396
spec 9978 64 9979
spec 10397 10333 10398
subst 10342 10344 9918 10394 10399
= 9904 113
= 9903 1
* 1 112
+ 1 10403
+ 51 10404
* 10405 9973
* 5 127
+ 5 10407
+ 51 10408
* 10409 10336
= 10410 1
+ 9907 10099
+ 64 10412
+ 9973 10413
+ 9932 10101
+ 9930 10415
+ 10336 10416
= 10417 1
+ 9912 9908
+ 9909 10419
+ 9907 10420
+ 64 10421
+ 5 10422
+ 9937 9933
+ 9934 10424
+ 9932 10425
+ 9930 10426
+ 17 10427
= 10428 1
+ 5 10421
+ 64 10430
+ 17 10426
+ 9930 10432
= 10433 9949
= 10432 1
+ 5 10420
+ 9907 10436
+ 17 10425
+ 9932 10438
= 10439 9956
= 10438 1
+ 5 10419
+ 9909 10442
+ 17 10424
+ 9934 10444
= 10445 9963
+ 17 9970
+ 9937 25
= 10447 10448
spec 9525 9912 9526
spec 10449 9908 10450
refl 10443
law 10452
subst 10446 10442 10331 10451 10453
+ 17 9963
+ 9934 25
= 10455 10456
spec 9525 9909 9526
spec 10457 10419 10458
subst 10441 10443 10332 10454 10459
refl 10437
law 10461
subst 10440 10436 10332 10460 10462
+ 17 9956
+ 9932 25
= 10464 10465
spec 9525 9907 9526
spec 10466 10420 10467
subst 10435 10437 10333 10463 10468
refl 10431
law 10470
subst 10434 10430 10333 10469 10471
+ 17 9949
+ 9930 25
= 10473 10474
spec 9525 64 9526
spec 10475 10421 10476
subst 10429 10431 10334 10472 10477
+ 9908 10413
+ 5 10479
+ 9933 10416
+ 17 10481
= 10482 25
= 10481 1
+ 9908 10412
+ 64 10485
+ 9933 10415
+ 9930 10487
= 10488 9949
= 10487 1
+ 9908 10099
+ 9907 10491
+ 9933 10101
+ 9932 10493
= 10494 9956
= 10493 1
+ 9908 9912
+ 9909 10497
+ 9933 9937
+ 9934 10499
= 10500 9963
spec 9989 9912 9990
refl 10498
law 10503
subst 10501 10497 10419 10502 10504
+ 9933 9963
+ 9934 9987
= 10506 10507
+ 9103 8
+ 9103 1
+ 5 10510
= 10509 10511
all 10512
spec 34 9908 1704
spec 10513 9909 10514
spec 10508 9912 10515
subst 10496 10498 10420 10505 10516
refl 10492
law 10518
subst 10495 10491 10420 10517 10519
+ 9933 9956
+ 9932 9987
= 10521 10522
spec 10513 9907 10514
spec 10523 10099 10524
subst 10490 10492 10421 10520 10525
refl 10486
law 10527
subst 10489 10485 10421 10526 10528
+ 9933 9949
+ 9930 9987
= 10530 10531
spec 10513 64 10514
spec 10532 10412 10533
subst 10484 10486 10422 10529 10534
refl 10480
law 10536
subst 10483 10479 10422 10535 10537
+ 10336 1
+ 17 9987
= 10539 10540
spec 9181 9908 9182
spec 10541 10413 10542
subst 10418 10480 10423 10538 10543
subst 10418 10423 10334 10478 10544
* 51 9973
* 10404 9973
+ 10546 10547
* 51 10336
* 10408 10336
+ 10549 10550
= 10551 1
+ 9973 10547
+ 10336 10550
= 10554 10539
= 10550 1
+ 9907 9912
+ 10287 10557
+ 9932 9937
+ 10289 10559
= 10560 1
+ 9909 10557
+ 64 10562
+ 9934 10559
+ 9930 10564
= 10565 9949
+ 9934 9956
+ 9932 9963
= 10567 10568
+ 10030 1
+ 5 10570
= 10033 10571
all 10572
spec 34 9909 1704
spec 10573 9907 10574
spec 10569 9912 10575
refl 10563
law 10577
subst 10566 10562 10412 10576 10578
spec 10292 10557 10293
subst 10561 10563 10413 10579 10580
* 10403 9973
+ 10297 10582
* 5 10336
* 10407 10336
+ 10584 10585
= 10586 1
+ 10287 10582
+ 10289 10585
= 10589 10290
= 10585 1
* 10403 5
* 10403 9908
+ 10592 10593
* 10407 17
* 10407 9933
+ 10595 10596
= 10597 1
+ 9907 10593
+ 9932 10596
= 10600 9956
= 10596 1
* 112 9908
* 1 10603
* 127 9933
* 5 10605
= 10606 59
= 10605 1
* 888 112
* 9901 127
= 10610 9769
refl 10609
law 10612
subst 10611 888 9908 10308 10613
= 1 10610
* 9901 1
* 127 832
= 10616 10617
all 9791
spec 86 112 1704
spec 10619 17 10620
spec 10618 112 10621
subst 10615 10609 10603 10622 10613
subst 10608 10609 10155 10614 10623
subst 10608 10155 9911 10169 10624
refl 10604
law 10626
subst 10607 10603 9911 10625 10627
* 10407 1
* 5 9777
= 10629 10630
spec 85 112 9774
spec 10631 9908 10632
subst 10602 10604 9912 10628 10633
refl 10599
law 10635
subst 10601 10593 9912 10634 10636
+ 1 10596
= 10597 10638
= 10595 1
* 1 148
* 5 146
= 10642 59
spec 10306 5 10307
refl 10641
law 10645
subst 10643 148 9906 10644 10646
spec 10631 5 10632
subst 10640 10641 9907 10647 10648
refl 10594
law 10650
subst 10639 10592 9907 10649 10651
subst 10598 10599 10557 10637 10652
* 10407 25
+ 10595 10629
= 10654 10655
* 17 225
* 10657 8
* 10657 5
* 10657 1
+ 10659 10660
= 10658 10661
all 10662
spec 74 10403 1704
spec 10663 5 10664
spec 10656 9908 10665
subst 10591 10594 10557 10653 10666
refl 10588
law 10668
subst 10590 10582 10557 10667 10669
+ 1 10585
= 10586 10671
refl 10583
law 10673
subst 10672 10297 10287 10302 10674
subst 10587 10588 10558 10670 10675
* 10408 1
+ 59 10629
= 10677 10678
spec 79 10403 9354
spec 10679 9973 10680
subst 10556 10583 10558 10676 10681
subst 10556 10558 10413 10581 10682
refl 10553
law 10684
subst 10555 10547 10413 10683 10685
+ 1 10550
= 10551 10687
= 10549 1
* 51 9908
+ 342 10690
* 51 9933
+ 5374 10692
= 10693 1
+ 5 10690
+ 17 10692
= 10696 25
spec 56 9908 1704
refl 10695
law 10699
subst 10697 10690 9908 10698 10700
+ 1 10692
= 10693 10702
spec 56 5 1704
refl 10691
law 10705
subst 10703 342 5 10704 10706
subst 10694 10695 9973 10701 10707
* 51 25
+ 5374 55
= 10709 10710
spec 4805 5 4806
spec 10711 9908 10712
subst 10689 10691 9973 10708 10713
refl 10548
law 10715
subst 10688 10546 9973 10714 10716
subst 10552 10553 10414 10686 10717
* 10409 1
+ 55 10677
= 10719 10720
spec 4825 10404 4826
spec 10721 9973 10722
subst 10411 10548 10414 10718 10723
subst 10411 10414 10334 10545 10724
* 10405 978
* 10409 9902
= 10727 10719
refl 10726
law 10729
subst 10728 978 9973 10312 10730
* 1 9902
= 9903 10732
= 1109 1
+ 10404 51
+ 10408 51
= 10736 1
+ 51 10403
+ 1 10738
+ 5 341
= 10740 1828
spec 34 1 1704
spec 33 51 10742
spec 10741 10403 10743
+ 10403 51
+ 1 10745
+ 10407 51
+ 5 10747
= 10748 8
+ 10407 1
+ 1 10407
= 10750 10751
spec 15 10403 1704
spec 10752 51 10753
refl 10746
law 10755
subst 10749 10745 10738 10754 10756
+ 10408 1
+ 5 10750
= 10758 10759
spec 22 10403 9224
spec 10760 51 10761
subst 10737 10746 10739 10757 10762
subst 10737 10739 10405 10744 10763
s 10404
= 1 10736
+ 10404 0
s 10767
+ 10408 0
s 10769
= 10770 193
add0 10404
law 10772
refl 10768
law 10774
subst 10771 10767 10404 10773 10775
addS 10404 0
law 10777
subst 10737 10768 10765 10776 10778
refl 10735
law 10780
subst 10766 10735 10765 10779 10781
= 1109 193
= 231 1
* 2064 1
* 9423 5
= 10786 1
+ 55 832
+ 342 10130
= 10789 1
+ 1 832
+ 5 10130
= 10792 8
spec 10306 1 10307
refl 10791
law 10795
subst 10793 832 10403 10794 10796
+ 1 10130
= 10789 10798
refl 10788
law 10800
subst 10799 55 1 9836 10801
subst 10790 10791 10404 10797 10802
* 9423 1
+ 55 9777
= 10804 10805
spec 4825 112 4826
spec 10806 1 10807
subst 10787 10788 10404 10803 10808
= 231 64
refl 251
law 10811
subst 10810 246 2064 2819 10812
subst 10784 10785 10404 10809 10813
refl 977
law 10815
subst 10783 251 10404 10814 10816
subst 10734 10765 10735 10782 10817
subst 10734 10735 10405 10764 10818
refl 979
law 10820
subst 10733 977 10405 10819 10821
subst 10402 10726 10406 10731 10822
subst 10402 10406 10334 10725 10823
refl 980
law 10825
subst 10401 979 10334 10824 10826
subst 9905 10335 9918 10400 10827
subst 9905 9918 984 10330 10828
gen 10829
gen 10830
gen 10831
gen 10832
mp 989 9900 10833
intro 10834
imp 958 8620
all 10836
imp 10837 89
all 10838
imp 10839 89
imp 204 10840
all 10841
spec 10841 1 1704
spec 92 1 1704
mp 92 10843 10844
intro 10845
imp 263 8620
all 10847
imp 10848 89
all 10849
imp 10850 89
imp 219 10851
imp 10841 10852
all 10853
= 7 0
imp 10855 89
all 10856
imp 10857 89
imp 10858 967
all 10859
imp 10860 89
all 10861
imp 10862 89
imp 97 10863
ind 10841
* 6 112
s 10866
* 10867 1
* 279 0
s 10869
= 10868 10870
imp 10871 89
all 10872
imp 10873 89
imp 10858 10874
all 10875
spec 10861 0 1704
spec 181 1 1704
imp 97 186
imp 7866 10879
imp 108 7906
imp 2736 10881
all 10882
spec 125 193 1704
spec 10883 0 10884
spec 10880 1 10885
mp 10858 10886 1704
mp 97 10887 3444
mp 180 10878 10888
intro 10889
dne 10890
intro 10891
gen 10892
mp 10876 10877 10893
intro 10894
intro 10895
mp 10864 10865 10896
spec 8554 5 8555
mp 102 10898 8557
mp 219 10899 1704
mp 204 1704 10900
= 7 223
imp 10902 89
all 10903
imp 10904 89
* 8015 17
s 10906
= 8630 10907
imp 10908 89
all 10909
imp 10910 89
imp 10905 10911
all 10912
imp 10913 89
all 10914
imp 10915 89
* 919 5
= 10917 8843
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
all 10922
= 113 112
imp 10924 89
all 10925
imp 10926 89
* 1033 5
= 10928 8855
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 8613 10935
imp 2865 10936
imp 8013 10937
imp 8006 10938
imp 7530 8063
imp 823 10940
all 10941
* 1128 5
s 8881
= 10943 10944
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
imp 219 10951
imp 8144 10952
imp 10942 10953
imp 8059 10954
all 10955
= 341 515
imp 10957 89
all 10958
imp 10959 89
= 59 655
imp 10961 89
all 10962
imp 10963 89
imp 903 10964
imp 823 10965
all 10966
* 1160 5
* 5571 1
s 10969
= 10968 10970
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
imp 219 10977
imp 914 10978
imp 10967 10979
imp 10960 10980
all 10981
all 10982
spec 935 112 1704
spec 10983 17 10984
spec 10956 17 10985
spec 10939 5 10986
mp 899 10987 1704
mp 910 10988 1704
spec 92 17 1704
mp 10927 10989 10990
mp 1181 10991 1704
= 7 226
imp 10993 89
all 10994
imp 10995 89
* 8986 17
s 10997
= 9018 10998
imp 10999 89
all 11000
imp 11001 89
imp 10996 11002
all 11003
imp 11004 89
all 11005
imp 11006 89
= 7 568
imp 11008 89
all 11009
imp 11010 89
* 8303 1
* 8334 17
s 11013
= 11012 11014
imp 11015 89
all 11016
imp 11017 89
imp 11011 11018
all 11019
imp 11020 89
all 11021
imp 11022 89
* 127 10998
+ 11024 17
* 8986 11025
s 11026
= 9018 11027
imp 11028 89
all 11029
imp 11030 89
imp 10996 11031
all 11032
* 17 8843
+ 11034 1
spec 11021 11035 1704
* 1160 1
= 11037 5
imp 11038 89
all 11039
imp 11040 89
s 9095
* 8684 11042
* 112 11042
+ 11044 5
* 8015 11045
s 11046
= 1 11027
* 8986 1
s 11049
* 127 11050
+ 11051 1
* 8986 11052
s 11053
* 8988 11050
= 11054 11055
* 8334 1
s 11057
* 5 11058
+ 11059 1
* 8334 11060
s 11061
* 8334 5
s 11063
* 11064 11058
= 11062 11065
all 11066
spec 946 8015 1704
spec 11067 112 11068
spec 11056 5 11069
refl 11047
law 11071
subst 11048 11047 11043 11070 11072
= 1 127
imp 11074 89
* 8988 10998
= 9018 11076
imp 11077 89
all 11078
imp 11079 89
* 8334 225
s 11081
= 11037 11082
imp 11083 89
all 11084
imp 11085 89
* 11082 5
= 11037 11087
imp 11088 89
all 11089
imp 11090 89
imp 11086 11091
= 8938 17
imp 11093 89
all 11094
imp 11095 89
= 8938 69
imp 11097 89
all 11098
imp 11099 89
imp 11096 11100
all 11101
* 193 567
s 11103
spec 843 11104 1704
spec 11102 8684 11105
spec 11092 11042 11106
= 7 225
imp 11108 89
all 11109
imp 11110 89
= 11012 11082
imp 11112 89
all 11113
imp 11114 89
imp 9015 11115
spec 11116 1 1704
spec 210 1 1704
spec 209 127 11118
spec 846 1 1704
spec 845 127 11120
mp 10996 11121 1704
mp 7377 11119 11122
mp 11075 11123 1704
mp 11111 11117 11124
mp 9022 11107 11125
mp 11080 1704 11126
intro 11127
* 8334 112
s 11129
* 11082 11130
= 11012 11131
imp 11132 89
all 11133
imp 11134 89
subst 3316 1 127 1704 3320
* 568 655
s 11137
* 11138 1
= 11139 5
imp 11140 89
all 11141
imp 11142 89
* 11042 8684
= 1 11076
* 8988 1
* 1 8988
= 11146 11147
spec 66 8684 1704
spec 11148 11042 11149
refl 11043
law 11151
subst 11145 11043 11144 11150 11152
* 5522 1
= 11154 10998
imp 11155 89
all 11156
imp 11157 89
= 11139 11130
imp 11159 89
all 11160
imp 11161 89
* 11130 5
= 11139 11163
imp 11164 89
all 11165
imp 11166 89
imp 11162 11167
* 516 558
s 11169
* 11170 1
= 11171 17
imp 11172 89
all 11173
imp 11174 89
= 11171 69
imp 11176 89
all 11177
imp 11178 89
imp 11175 11179
all 11180
spec 843 5469 1704
spec 11181 11042 11182
spec 11168 8684 11183
* 5469 17
= 11185 11042
spec 11156 17 1704
mp 11186 11187 1704
intro 11188
mp 11158 11184 11189
subst 11143 11144 11043 11153 11190
subst 11135 127 1 11136 11191
mp 11080 1704 11192
intro 11193
mp 11075 11128 11194
intro 11195
dne 11196
subst 11041 11043 11047 11073 11197
intro 11198
gen 11199
mp 11033 11036 11200
intro 11201
mp 11023 1704 11202
intro 11203
gen 11204
mp 10920 1704 11205
intro 11206
dne 11207
mp 11007 1704 11208
intro 11209
gen 11210
mp 10923 10992 11211
intro 11212
dne 11213
mp 10916 1704 11214
intro 11215
gen 11216
mp 10839 10901 11217
intro 11218
dne 11219
intro 11220
intro 11221
gen 11222
mp 10854 10897 11223
mp 10842 10846 11224
intro 11225
intro 11226
gen 11227
gen 11228
mp 976 10835 11229
intro 11230
s 148
* 17 11232
+ 11233 5
* 112 11234
s 11235
= 11236 1
* 17 17
* 5 11238
* 1 11239
* 1 17
+ 11241 9930
+ 11240 11242
+ 51 11243
s 888
* 11245 11232
= 1 11246
= 11246 1
+ 51 9930
+ 51 11241
* 11249 11250
+ 51 9908
+ 51 9906
* 11252 11253
= 11254 1
+ 11240 9930
+ 11250 11256
* 5 9911
+ 11258 9908
+ 11253 11259
= 11260 1
+ 11241 11256
+ 51 11262
+ 9906 11259
+ 51 11264
= 11265 341
+ 11258 1
+ 9906 11267
+ 9906 1
+ 11258 11269
= 11268 11270
+ 9931 8
+ 9931 1
+ 5 11273
= 11272 11274
all 11275
spec 34 11241 1704
spec 11276 11240 11277
spec 11271 9930 11278
refl 11263
law 11280
subst 11266 11262 11243 11279 11281
+ 11253 1
+ 51 11269
= 11283 11284
spec 1830 11241 1831
spec 11285 11256 11286
subst 11261 11263 11244 11282 11287
* 51 11250
* 9930 11250
+ 11289 11290
* 51 11253
* 9908 11253
+ 11292 11293
= 11294 1
+ 11250 11290
+ 11253 11293
= 11297 11283
= 11293 1
+ 9930 11240
+ 9908 1
+ 1 9908
= 11301 11302
spec 15 9930 1704
spec 11303 11240 11304
* 9930 11241
+ 10227 11306
* 9908 51
* 9908 9906
+ 11308 11309
= 11310 1
+ 9930 11306
+ 9908 11309
= 11313 11301
= 11309 1
* 1 11238
* 5 11316
* 5 9910
* 17 11318
= 11319 1
* 64 11238
spec 10236 11238 10237
* 59 11238
* 69 9910
* 1 9910
= 11324 11325
= 70 11241
spec 66 5 1704
spec 11327 1 11328
refl 11323
law 11330
subst 11326 59 64 11329 11331
= 1 11324
* 148 1
* 112 59
= 11334 11335
all 11336
spec 86 5 1704
spec 11337 1 11338
spec 84 11238 11339
subst 11333 11323 11317 11340 11331
subst 11320 11323 11321 11332 11341
subst 11320 11321 11240 11322 11342
* 17 11241
* 5 11344
* 112 9906
* 17 11346
= 11347 70
= 11346 1
* 11241 17
* 9906 1
* 5 832
= 11351 11352
spec 85 17 9774
spec 11353 17 11354
* 70 17
* 148 112
= 11357 10403
= 832 10403
spec 66 17 1704
spec 11359 1 11360
refl 11356
law 11362
subst 11358 70 11241 11361 11363
= 1 11357
spec 10166 1 10167
spec 11336 17 11366
subst 11365 11356 11344 11367 11363
subst 11349 11356 11350 11364 11368
subst 11349 11350 11316 11355 11369
refl 11345
law 11371
subst 11348 11344 11316 11370 11372
* 17 832
= 10254 11374
spec 11337 17 11338
spec 11375 11241 11376
subst 11315 11345 11317 11373 11377
subst 11315 11317 11240 11343 11378
refl 11312
law 11380
subst 11314 11306 11240 11379 11381
+ 1 11309
= 11310 11383
spec 53 9930 1704
refl 11307
law 11386
subst 11384 10227 9930 11385 11387
subst 11311 11312 11300 11382 11388
* 9908 341
+ 11308 10254
= 11390 11391
* 9933 8
* 9933 5
+ 11394 10160
= 11393 11395
all 11396
spec 74 9930 1704
spec 11397 51 11398
spec 11392 11241 11399
subst 11299 11307 11300 11389 11400
subst 11299 11300 11256 11305 11401
refl 11296
law 11403
subst 11298 11290 11256 11402 11404
+ 1 11293
= 11294 11406
= 11292 1
* 51 11241
+ 4663 11409
* 51 9906
+ 4663 11411
= 11412 1
+ 51 11409
+ 51 11411
= 11415 341
spec 56 11241 1704
refl 11414
law 11418
subst 11416 11409 11241 11417 11419
+ 1 11411
= 11412 11421
refl 11410
law 11423
subst 11422 4663 51 4759 11424
subst 11413 11414 11250 11420 11425
spec 4801 11241 4807
subst 11408 11410 11250 11426 11427
refl 11291
law 11429
subst 11407 11289 11250 11428 11430
subst 11295 11296 11257 11405 11431
* 11252 1
+ 55 10254
= 11433 11434
spec 4825 9930 4826
spec 11435 11250 11436
subst 11255 11291 11257 11432 11437
subst 11255 11257 11244 11288 11438
* 11249 937
* 11252 11232
= 11441 11433
= 11232 1
+ 11241 51
+ 1 9906
= 11269 11445
spec 15 11241 1704
spec 11446 51 11447
s 11241
+ 9906 51
= 1 11450
= 11450 1
+ 11241 0
s 11453
+ 9906 0
s 11455
= 11456 193
add0 11241
law 11458
refl 11454
law 11460
subst 11457 11453 11241 11459 11461
addS 11241 0
law 11463
subst 11452 11454 11449 11462 11464
refl 11444
law 11466
subst 11451 11444 11449 11465 11467
= 11232 193
refl 937
law 11470
subst 11469 70 11241 11361 11471
subst 11443 11449 11444 11468 11472
subst 11443 11444 11250 11448 11473
refl 11440
law 11475
subst 11442 937 11250 11474 11476
* 1 11232
= 11246 11478
= 11245 1
+ 9930 51
spec 11303 51 11304
s 9930
+ 9908 51
= 1 11484
= 11484 1
+ 9930 0
s 11487
+ 9908 0
s 11489
= 11490 193
add0 9930
law 11492
refl 11488
law 11494
subst 11491 11487 9930 11493 11495
addS 9930 0
law 11497
subst 11486 11488 11483 11496 11498
refl 11481
law 11500
subst 11485 11481 11483 11499 11501
= 11245 193
spec 11359 5 11360
refl 942
law 11505
subst 11503 69 9930 11504 11506
subst 11480 11483 11481 11502 11507
subst 11480 11481 11249 11482 11508
refl 943
law 11510
subst 11479 942 11249 11509 11511
subst 11248 11440 11251 11477 11512
subst 11248 11251 11244 11439 11513
subst 11247 943 11244 11514 11511
+ 11243 51
+ 9906 9908
+ 11258 11517
+ 11518 51
= 11519 1
+ 51 11242
+ 11240 11521
+ 11258 341
+ 51 11267
= 11523 11524
* 17 9936
+ 11526 8
+ 11526 1
+ 5 11528
= 11527 11529
all 11530
spec 34 11240 1704
spec 11531 51 11532
spec 11525 11242 11533
+ 11242 51
+ 11240 11535
+ 11517 51
+ 11258 11537
= 11538 11267
= 11537 1
+ 11241 11249
+ 9906 341
= 11542 11284
spec 11276 51 11277
spec 11543 9930 11544
+ 11241 11481
+ 9906 11484
= 11547 11269
refl 11546
law 11549
subst 11548 11481 11249 11482 11550
+ 11517 1
+ 9906 11301
= 11552 11553
+ 9931 5
+ 11555 1
= 11556 11272
all 11557
spec 23 11241 1704
spec 11558 9930 11559
spec 11554 51 11560
subst 11540 11546 11541 11551 11561
subst 11540 11541 11521 11545 11562
refl 11536
law 11564
subst 11539 11535 11521 11563 11565
+ 11518 1
+ 11258 11552
= 11567 11568
+ 11526 5
+ 11570 1
= 11571 11527
all 11572
spec 23 11240 1704
spec 11573 11242 11574
spec 11569 51 11575
subst 11520 11536 11522 11566 11576
subst 11520 11522 11244 11534 11577
s 11243
= 1 11519
+ 11243 0
s 11581
+ 11518 0
s 11583
= 11584 193
add0 11243
law 11586
refl 11582
law 11588
subst 11585 11581 11243 11587 11589
addS 11243 0
law 11591
subst 11520 11582 11579 11590 11592
refl 11516
law 11594
subst 11580 11516 11579 11593 11595
= 11236 193
= 11235 1
* 1 9930
+ 11599 5
+ 1 11600
* 17 11601
* 5 9908
+ 11603 17
+ 5 11604
* 112 11605
= 11606 1
* 17 11600
+ 70 11608
* 112 11604
+ 148 11610
= 11611 1
+ 11241 11608
+ 9906 11610
= 11614 11269
= 11610 1
* 17 11599
+ 11617 69
* 112 11603
+ 11619 888
= 11620 1
+ 11240 69
+ 11258 888
= 11623 11267
refl 11622
law 11625
subst 11624 69 9930 11504 11626
+ 1 888
= 11620 11628
= 11619 1
* 17 9930
* 1 11631
* 5 10603
= 11633 59
= 10603 1
* 9930 17
spec 11375 17 11376
* 69 17
= 10609 10403
refl 11638
law 11640
subst 11639 69 9930 11504 11641
= 1 10609
* 888 1
* 112 70
= 11644 11645
spec 10166 5 10167
spec 11646 17 11647
subst 11643 11638 11631 11648 11641
subst 11635 11638 11636 11642 11649
subst 11635 11636 11239 11637 11650
refl 11632
law 11652
subst 11634 11631 11239 11651 11653
* 11241 9930
spec 11353 9930 11354
* 70 9930
* 148 9908
= 11658 9909
refl 11657
law 11660
subst 11659 70 11241 11361 11661
= 1 11658
spec 11336 9930 11366
subst 11663 11657 11617 11664 11661
subst 11630 11657 11655 11662 11665
subst 11630 11655 11632 11656 11666
subst 11630 11632 11240 11654 11667
refl 11618
law 11669
subst 11629 11617 11240 11668 11670
subst 11621 11622 11256 11627 11671
+ 11603 1
* 112 11673
+ 11619 832
= 11674 11675
spec 10133 11599 10134
spec 11676 5 11677
subst 11616 11618 11256 11672 11678
refl 11613
law 11680
subst 11615 11608 11256 11679 11681
+ 1 11610
= 11611 11683
refl 11609
law 11685
subst 11684 70 11241 11361 11686
subst 11612 11613 11262 11682 11687
spec 10133 1 10134
spec 9290 11600 11689
subst 11607 11609 11262 11688 11690
subst 11607 11262 11243 11279 11691
= 11235 832
= 11234 1
+ 11600 1
+ 11604 5
= 11696 1
+ 11599 13
+ 11603 8
+ 5 11673
= 11699 11700
* 17 9933
+ 11702 8
+ 11702 1
+ 5 11704
= 11703 11705
all 11706
spec 34 11599 1704
spec 11707 1 11708
spec 11701 5 11709
+ 11599 8
+ 11603 18
= 11712 11673
refl 11711
law 11714
subst 11713 8 13 9483 11715
+ 11604 1
+ 11603 25
= 11717 11718
+ 11702 5
+ 11720 1
= 11721 11703
all 11722
spec 23 11599 1704
spec 11723 5 11724
spec 11719 1 11725
subst 11697 11711 11698 11716 11726
subst 11697 11698 11601 11710 11727
= 11234 13
= 11233 1
* 5 11250
* 17 11253
= 11732 1
+ 5 11599
spec 8591 11599 8592
* 5 11241
+ 9274 11736
* 17 9906
+ 9277 11738
= 11739 1
+ 5 11736
+ 17 11738
= 11742 25
= 11738 1
* 64 17
spec 10236 17 10237
* 59 17
* 69 112
= 11748 10403
refl 11747
law 11750
subst 11749 59 64 11329 11751
= 1 11748
spec 84 17 11339
subst 11753 11747 11736 11754 11751
subst 11744 11747 11745 11752 11755
subst 11744 11745 11599 11746 11756
refl 11741
law 11758
subst 11743 11736 11599 11757 11759
+ 1 11738
= 11739 11761
refl 11737
law 11763
subst 11762 9274 5 9300 11764
subst 11740 11741 11734 11760 11765
spec 9307 11241 9308
subst 11733 11737 11734 11766 11767
subst 11733 11734 11600 11735 11768
= 11233 70
refl 938
law 11771
subst 11770 937 11250 11474 11772
subst 11730 11731 11600 11769 11773
refl 939
law 11775
subst 11729 938 11600 11774 11776
subst 11694 11695 11601 11728 11777
refl 940
law 11779
subst 11693 939 11601 11778 11780
subst 11598 11602 11243 11692 11781
refl 941
law 11783
subst 11597 940 11243 11782 11784
subst 11237 11579 11516 11596 11785
subst 11237 11516 11244 11578 11786
subst 11237 11244 943 11515 11787
gen 11788
gen 11789
gen 11790
mp 947 11231 11791
intro 11792
* 7683 5
* 5469 1
s 11795
= 11794 11796
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
all 11801
imp 11802 89
= 58 225
imp 11804 89
all 11805
spec 8012 193 1704
spec 490 1 1704
mp 490 11807 11808
= 113 127
imp 11810 89
all 11811
imp 11812 89
imp 1079 186
imp 7832 11814
spec 10883 17 10884
spec 11815 112 11816
+ 193 5
= 11818 17
spec 956 5 1704
+ 6 17
= 11821 1
+ 51 13
+ 168 5
= 1 11824
= 11824 1
+ 2055 5
= 11827 1
+ 51 18
= 11829 341
refl 1828
law 11831
subst 11830 8 13 9483 11832
+ 2055 1
+ 51 25
= 11834 11835
spec 1830 5 1831
spec 11836 1 11837
subst 11828 1828 11823 11833 11838
= 11824 13
= 168 1
+ 5 51
spec 8591 51 8592
= 1 2095
= 2095 1
+ 5 0
s 11846
= 2263 193
add0 5
law 11849
refl 11847
law 11851
subst 11848 11846 5 11850 11852
addS 5 0
law 11854
subst 11845 11847 6 11853 11855
refl 11842
law 11857
subst 11844 11842 6 11856 11858
subst 11841 11842 1826 11843 11859
refl 7
law 11861
subst 11840 6 1826 11860 11862
subst 11826 1827 11823 11839 11863
subst 11825 7 11823 11864 11862
+ 341 5
spec 1830 1 1831
spec 1829 5 11867
= 11821 42
= 6 1
spec 15 1 1704
spec 14 51 11871
= 1 11842
= 11842 1
s 1941
= 11847 193
add0 1
law 11877
refl 11875
law 11879
subst 11876 1941 1 11878 11880
addS 1 0
law 11882
subst 11874 11875 193 11881 11883
refl 4876
law 11885
subst 11873 4876 193 11884 11886
subst 11870 4876 341 11872 11887
refl 11818
law 11889
subst 11869 193 341 11888 11890
subst 11822 11866 11823 11868 11891
subst 11822 11823 7 11865 11892
subst 11822 7 17 1704 11893
mp 11819 11820 11894
intro 11895
mp 958 11817 11896
mp 11813 11897 1704
mp 8613 11809 11898
* 8170 5
s 11154
= 11900 11901
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
* 7683 1
* 7682 7682
* 7682 11910
s 11911
= 11909 11912
imp 11913 89
all 11914
= 341 7682
imp 11916 89
all 11917
imp 11918 89
spec 886 915 1704
= 341 231
imp 11921 89
all 11922
imp 11923 89
imp 823 11924
imp 8790 11925
spec 830 168 1704
spec 11926 225 11927
mp 8786 11928 8821
mp 8059 11929 1704
mp 11919 11920 11930
* 226 655
s 11932
* 11933 5
s 11139
= 11934 11935
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
all 11940
imp 11941 89
* 223 17
* 223 8169
* 11943 11944
+ 11945 5
* 8170 11946
= 11947 11901
imp 11948 89
all 11949
imp 11950 89
* 246 7682
* 1779 11952
+ 11953 1
spec 11940 11954 1704
* 7683 11954
* 5469 11953
s 11957
= 11956 11958
spec 11949 11953 1704
= 11947 1
* 7683 11953
+ 11962 11909
* 8170 11945
+ 11964 11900
= 11965 1
+ 11962 11912
* 8169 8169
* 8169 11968
s 11969
+ 11964 11970
= 11971 1
* 1032 11953
s 11973
+ 11962 11974
* 6105 11945
s 11976
+ 11964 11977
= 11978 1
+ 7683 1032
* 11980 11953
s 11981
+ 8170 6105
* 11983 11945
s 11984
* 1 11945
s 11986
= 11985 11987
= 1 5522
= 5522 1
+ 246 168
* 11991 567
s 11992
+ 223 246
* 11994 515
s 11995
= 11996 1
+ 7682 1032
s 11998
= 1 11983
+ 8170 1
+ 8169 1
s 12002
= 12001 12003
spec 11 7682 1704
spec 12004 1032 12005
refl 11980
law 12007
subst 12000 11980 11999 12006 12008
= 11996 193
* 11994 1
+ 234 251
= 12011 12012
+ 226 5
* 12014 1
* 226 1
+ 12016 59
= 12015 12017
all 12018
spec 80 246 1704
spec 12019 168 12020
spec 12013 567 12021
refl 11993
law 12023
subst 12010 11992 11998 12022 12024
subst 11997 11999 11980 12009 12025
* 1 515
s 12027
= 5522 12028
+ 246 17
s 12030
= 1 11994
addS 246 17
law 12033
refl 11991
law 12035
subst 12032 11991 12031 12034 12036
+ 223 112
= 1 12038
refl 12030
law 12040
subst 12039 12030 127 1704 12041
subst 3218 127 12030 12042 3220
subst 9448 12031 11991 12037 12043
refl 5469
law 12045
subst 12029 223 11991 12044 12046
subst 11990 11993 11980 12026 12047
subst 11989 5469 11980 12048 12046
refl 11982
law 12050
subst 11988 11980 5469 12049 12051
+ 11962 11973
s 12053
+ 11964 11976
s 12055
= 12056 193
= 1 11984
* 11983 1
* 8170 1
* 6105 1
+ 12060 12061
= 12059 12062
+ 11933 5
* 12064 1
* 11933 1
+ 12066 59
= 12065 12067
all 12068
spec 80 7683 1704
spec 12069 1032 12070
spec 12063 11953 12071
refl 11981
law 12073
subst 12058 11981 12053 12072 12074
refl 12054
law 12076
subst 12057 12053 11981 12075 12077
addS 11962 11973
law 12079
subst 11979 12054 11982 12078 12080
subst 11979 11982 11958 12052 12081
+ 11964 193
= 11971 12083
= 1 11976
= 11976 1
* 168 1779
* 567 11952
* 12087 12088
* 515 11944
* 1 12090
= 12091 11969
* 246 11943
= 1 12093
= 12093 1
* 168 5
* 246 12096
* 246 17
* 223 12098
= 12099 234
refl 12097
law 12101
subst 12100 12096 567 1704 12102
+ 11603 9906
+ 9930 12104
+ 5 12105
= 1 12099
= 12099 1
+ 5 9930
* 2064 12109
* 9423 9913
= 12111 1
+ 12109 12104
+ 9913 1
+ 17 11301
= 12114 12115
spec 9181 9930 9182
spec 12116 12104 12117
* 51 12109
* 112 12109
+ 12119 12120
* 51 9913
* 127 9913
+ 12122 12123
= 12124 1
+ 12109 12120
+ 9913 12123
= 12127 12114
= 12123 1
+ 9906 11603
+ 1 9931
= 11273 12131
spec 15 9906 1704
spec 12132 11603 12133
* 112 9930
+ 148 12135
* 127 9908
+ 146 12137
= 12138 1
+ 9906 12135
+ 9931 12137
= 12141 11273
= 12137 1
* 5 888
* 17 9901
= 12145 70
refl 12144
law 12147
subst 12146 888 9908 10308 12148
* 9906 17
* 9931 1
* 17 9777
= 12151 12152
spec 11337 112 11338
spec 12153 17 12154
* 148 17
* 146 112
= 12157 10403
refl 12156
law 12159
subst 12158 148 9906 10644 12160
= 1 12157
* 146 1
* 127 70
= 12163 12164
spec 10619 5 10620
spec 12165 17 12166
subst 12162 12156 12135 12167 12160
subst 12143 12156 12150 12161 12168
subst 12143 12150 12144 12155 12169
subst 12143 12144 11603 12149 12170
refl 12140
law 12172
subst 12142 12135 11603 12171 12173
+ 1 12137
= 12138 12175
refl 12136
law 12177
subst 12176 148 9906 10644 12178
subst 12139 12140 12130 12174 12179
* 127 25
+ 146 9777
= 12181 12182
* 225 8
+ 9779 9439
= 12184 12185
all 12186
spec 74 112 1704
spec 12187 5 12188
spec 12183 9930 12189
subst 12129 12136 12130 12180 12190
subst 12129 12130 12104 12134 12191
refl 12126
law 12193
subst 12128 12120 12104 12192 12194
+ 1 12123
= 12124 12196
= 12122 1
* 51 9930
+ 342 12199
+ 5374 10690
= 12201 1
+ 5 12199
+ 17 10690
= 12204 25
spec 56 9930 1704
refl 12203
law 12207
subst 12205 12199 9930 12206 12208
+ 1 10690
= 12201 12210
refl 12200
law 12212
subst 12211 342 5 10704 12213
subst 12202 12203 12109 12209 12214
spec 10711 9930 10712
subst 12198 12200 12109 12215 12216
refl 12121
law 12218
subst 12197 12119 12109 12217 12219
subst 12125 12126 12113 12195 12220
spec 10806 12109 10807
subst 12112 12121 12113 12221 12222
subst 12112 12113 12106 12118 12223
* 2064 12096
* 9423 12098
= 12226 10804
= 12098 1
* 2055 5
* 2064 17
= 12230 1
+ 342 69
+ 5374 888
= 12233 1
+ 5 69
+ 17 888
= 12236 25
refl 12235
law 12238
subst 12237 69 9930 11504 12239
= 12233 11628
refl 12232
law 12242
subst 12241 342 5 10704 12243
subst 12234 12235 12109 12240 12244
= 10785 10788
spec 4825 17 4826
spec 12246 5 12247
subst 12231 12232 12109 12245 12248
= 12098 11241
refl 12096
law 12251
subst 12250 168 2055 2278 12252
subst 12228 12229 12109 12249 12253
refl 12225
law 12255
subst 12227 12096 12109 12254 12256
* 1 12098
= 12099 12258
subst 12259 246 2064 2819 12102
subst 12108 12225 12110 12257 12260
subst 12108 12110 12106 12224 12261
subst 12107 12097 12106 12262 12102
+ 5 9906
* 2055 12264
+ 17 9931
* 2064 12266
= 12267 1
+ 9930 11603
+ 12264 12269
+ 9908 11702
+ 12266 12271
= 12272 1
+ 9906 12269
+ 5 12274
+ 9931 12271
+ 17 12276
= 12277 25
= 12276 1
+ 9930 12130
+ 9931 11702
+ 9908 12281
= 12282 11301
refl 12280
law 12284
subst 12283 12130 12104 12134 12285
+ 9931 11301
+ 9908 11273
= 12287 12288
+ 10046 8
+ 10046 1
+ 5 12291
= 12290 12292
all 12293
spec 34 9906 1704
spec 12294 9930 12295
spec 12289 11603 12296
subst 12279 12280 12105 12286 12297
refl 12275
law 12299
subst 12278 12274 12105 12298 12300
+ 12266 1
+ 17 11273
= 12302 12303
spec 9181 9906 9182
spec 12304 12269 12305
subst 12273 12275 12106 12301 12306
* 51 12264
* 17 12264
+ 12308 12309
* 51 12266
* 112 12266
+ 12311 12312
= 12313 1
+ 12264 12309
+ 12266 12312
= 12316 12302
= 12312 1
+ 69 11738
* 112 9931
+ 888 12320
= 12321 1
+ 9930 11738
+ 9908 12320
= 12324 11301
= 12320 1
* 9930 112
spec 11375 112 11376
* 888 127
= 12329 9769
refl 11748
law 12331
subst 12330 69 9930 11504 12332
= 1 12329
spec 11646 112 11647
subst 12334 11748 11738 12335 12332
subst 12326 11748 12327 12333 12336
subst 12326 12327 11603 12328 12337
refl 12323
law 12339
subst 12325 11738 11603 12338 12340
+ 1 12320
= 12321 12342
refl 12319
law 12344
subst 12343 69 9930 11504 12345
subst 12322 12323 12269 12341 12346
* 112 25
+ 888 832
= 12348 12349
spec 10133 5 10134
spec 12350 9906 12351
subst 12318 12319 12269 12347 12352
refl 12315
law 12354
subst 12317 12309 12269 12353 12355
+ 1 12312
= 12313 12357
= 12311 1
+ 342 11411
* 51 9931
+ 5374 12361
= 12362 1
+ 5 11411
+ 17 12361
= 12365 25
spec 56 9906 1704
refl 12364
law 12368
subst 12366 11411 9906 12367 12369
+ 1 12361
= 12362 12371
refl 12360
law 12373
subst 12372 342 5 10704 12374
subst 12363 12364 12264 12370 12375
spec 10711 9906 10712
subst 12359 12360 12264 12376 12377
refl 12310
law 12379
subst 12358 12308 12264 12378 12380
subst 12314 12315 12270 12356 12381
spec 12246 12264 12247
subst 12268 12310 12270 12382 12383
subst 12268 12270 12106 12307 12384
* 2055 1779
* 2064 11943
= 12387 10785
= 11943 1
* 2064 5
* 9423 17
= 12391 1
+ 342 148
+ 5374 146
= 12394 1
+ 5 148
+ 17 146
= 12397 25
refl 12396
law 12399
subst 12398 148 9906 10644 12400
+ 1 146
= 12394 12402
refl 12393
law 12404
subst 12403 342 5 10704 12405
subst 12395 12396 12264 12401 12406
spec 10806 5 10807
subst 12392 12393 12264 12407 12408
= 11943 11241
refl 1779
law 12411
subst 12410 246 2064 2819 12412
subst 12389 12390 12264 12409 12413
refl 12386
law 12415
subst 12388 1779 12264 12414 12416
* 1 11943
= 12093 12418
refl 12087
law 12420
subst 12419 168 2055 2278 12421
subst 12095 12386 12265 12417 12422
subst 12095 12265 12106 12385 12423
subst 12095 12106 12097 12263 12424
subst 12095 12097 7682 12103 12425
subst 12094 12087 7682 12426 12421
* 8169 1
= 12428 11969
= 1 12090
= 12090 1
* 567 246
* 12432 7682
* 515 223
* 12434 8169
* 1 8169
= 12435 12436
* 515 1
= 12438 12027
spec 66 567 1704
spec 12439 246 12440
refl 12433
law 12442
subst 12437 12432 7682 12441 12443
= 1 12435
* 12434 1
* 515 234
= 12446 12447
* 655 5
* 12449 1
* 655 59
= 12450 12451
all 12452
spec 86 567 1704
spec 12453 246 12454
spec 12448 7682 12455
subst 12445 12433 12088 12456 12443
subst 12431 12433 11910 12444 12457
refl 12088
law 12459
subst 12430 12088 11910 12458 12460
refl 11911
law 12462
subst 12429 11910 12088 12461 12463
subst 12092 7682 12087 12427 12464
* 11943 1
* 6105 12466
* 12093 12438
= 12467 12468
* 6124 59
* 655 1
* 231 12471
= 12470 12472
all 12473
* 5240 59
* 664 70
= 12475 12476
all 12477
all 12478
spec 894 168 1704
spec 12479 567 12480
spec 12474 1779 12481
spec 12469 11952 12482
subst 12086 12089 11911 12465 12483
refl 11973
law 12485
subst 12085 11973 11911 12484 12486
refl 11967
law 12488
subst 12084 11911 11973 12487 12489
subst 11972 11975 11958 12082 12490
+ 11964 1
= 11965 12492
refl 11963
law 12494
subst 12493 11909 11912 1704 12495
subst 11966 11967 11958 12491 12496
+ 11945 1
* 8170 12498
+ 11964 12060
= 12499 12500
* 11933 8
+ 11934 12066
= 12502 12503
all 12504
spec 74 7683 1704
spec 12505 11953 12506
spec 12501 1 12507
subst 11961 11963 11958 12497 12508
mp 11959 11960 12509
intro 12510
mp 11951 11955 12511
intro 12512
mp 11942 1704 12513
intro 12514
gen 12515
mp 11915 11931 12516
intro 12517
dne 12518
mp 11908 1704 12519
intro 12520
gen 12521
mp 11806 11899 12522
intro 12523
dne 12524
mp 11803 1704 12525
intro 12526
gen 12527
mp 218 1704 12528
intro 12529
dne 12530
intro 12531
intro 12532
intro 12533
intro 12534
gen 12535
gen 12536
gen 12537
gen 12538
mp 936 11793 12539
intro 12540
* 9901 69
= 12542 1
* 112 83
* 112 69
* 127 12545
= 12546 1
* 112 10235
* 146 148
= 1 12549
spec 12165 70 12166
refl 890
law 12552
subst 12550 890 12548 12551 12553
= 12546 9777
= 12545 1
* 17 148
= 1 12557
= 12557 1
= 12557 70
refl 10235
law 12561
subst 12560 70 11241 11361 12562
subst 12559 11736 11599 11757 12563
subst 12558 10235 11599 12564 12562
* 17 64
= 12135 1
* 1 69
= 12144 59
refl 12568
law 12570
subst 12569 69 9930 11504 12571
* 11241 5
spec 11353 5 11354
* 70 5
= 12156 11241
refl 12575
law 12577
subst 12576 70 11241 11361 12578
= 1 12156
spec 11336 5 11366
subst 12580 12575 12566 12581 12578
subst 12567 12575 12573 12579 12582
subst 12567 12573 12568 12574 12583
subst 12567 12568 11599 12572 12584
= 12545 832
refl 83
law 12587
subst 12586 59 64 11329 12588
subst 12556 12566 11599 12585 12589
subst 12556 11599 10235 12565 12590
refl 12544
law 12592
subst 12555 83 10235 12591 12593
subst 12547 12548 890 12554 12594
spec 10618 59 10621
subst 12543 12544 890 12595 12596
gen 12597
gen 12598
gen 12599
gen 12600
mp 895 12541 12601
intro 12602
spec 877 1 1704
mp 823 12604 1704
* 168 1
* 17 11238
s 12607
= 12606 12608
imp 12609 89
all 12610
imp 12611 89
s 59
* 6 12613
= 12614 881
spec 12610 12613 1704
s 64
* 193 12617
* 1 1
* 1 12619
s 12620
= 12618 12621
subst 3412 5 193 1704 2697
* 6 5
s 12624
* 3217 12625
= 12626 1
+ 12619 12620
+ 12619 12628
+ 12619 12629
+ 1 12630
+ 1 12631
+ 1 12632
+ 51 12633
+ 51 12634
* 193 193
* 193 12636
s 12637
* 6 6
* 6 12639
s 12640
= 1 12641
= 12641 1
+ 12634 51
+ 879 880
+ 879 12645
+ 879 12646
+ 5 12647
+ 5 12648
+ 5 12649
+ 51 12650
+ 12651 51
= 12652 1
+ 12633 51
+ 51 12654
+ 12650 51
+ 51 12656
= 12657 341
= 12656 1
+ 51 12632
+ 1 12660
spec 10741 12632 10743
+ 12632 51
+ 1 12663
+ 12649 51
+ 5 12665
= 12666 8
= 12665 1
+ 51 12631
+ 1 12669
spec 10741 12631 10743
+ 12631 51
+ 1 12672
+ 12648 51
+ 5 12674
= 12675 8
= 12674 1
+ 51 12630
+ 1 12678
spec 10741 12630 10743
+ 12630 51
+ 1 12681
+ 12647 51
+ 5 12683
= 12684 8
= 12683 1
+ 51 12629
+ 12619 12687
+ 879 341
+ 879 1
+ 51 12690
= 12689 12691
+ 11238 8
+ 11238 1
+ 5 12694
= 12693 12695
all 12696
spec 34 12619 1704
spec 12697 51 12698
spec 12692 12629 12699
+ 12629 51
+ 12619 12701
+ 12646 51
+ 879 12703
= 12704 12690
= 12703 1
+ 51 12628
+ 12619 12707
spec 12692 12628 12699
+ 12628 51
+ 12619 12710
+ 12645 51
+ 879 12712
= 12713 12690
= 12712 1
+ 51 12620
+ 12619 12716
spec 12692 12620 12699
+ 12620 51
+ 12619 12719
+ 880 51
+ 879 12721
= 12722 12690
+ 880 1
+ 1 880
= 12724 12725
spec 15 12620 1704
spec 12726 51 12727
refl 12720
law 12729
subst 12723 12719 12716 12728 12730
+ 12645 1
+ 879 12724
= 12732 12733
+ 11238 5
+ 12735 1
= 12736 12693
all 12737
spec 23 12619 1704
spec 12738 12620 12739
spec 12734 51 12740
subst 12715 12720 12717 12731 12741
subst 12715 12717 12707 12718 12742
refl 12711
law 12744
subst 12714 12710 12707 12743 12745
+ 12646 1
+ 879 12732
= 12747 12748
spec 12738 12628 12739
spec 12749 51 12750
subst 12706 12711 12708 12746 12751
subst 12706 12708 12687 12709 12752
refl 12702
law 12754
subst 12705 12701 12687 12753 12755
+ 12647 1
+ 879 12747
= 12757 12758
spec 12738 12629 12739
spec 12759 51 12760
subst 12686 12702 12688 12756 12761
subst 12686 12688 12678 12700 12762
refl 12682
law 12764
subst 12685 12681 12678 12763 12765
+ 12648 1
+ 5 12757
= 12767 12768
spec 22 12630 9224
spec 12769 51 12770
subst 12677 12682 12679 12766 12771
subst 12677 12679 12669 12680 12772
refl 12673
law 12774
subst 12676 12672 12669 12773 12775
+ 12649 1
+ 5 12767
= 12777 12778
spec 22 12631 9224
spec 12779 51 12780
subst 12668 12673 12670 12776 12781
subst 12668 12670 12660 12671 12782
refl 12664
law 12784
subst 12667 12663 12660 12783 12785
+ 12650 1
+ 5 12777
= 12787 12788
spec 22 12632 9224
spec 12789 51 12790
subst 12659 12664 12661 12786 12791
subst 12659 12661 12634 12662 12792
refl 12655
law 12794
subst 12658 12654 12634 12793 12795
+ 12651 1
+ 51 12787
= 12797 12798
spec 1830 12633 1831
spec 12799 51 12800
subst 12653 12655 12635 12796 12801
s 12634
= 1 12652
+ 12634 0
s 12805
+ 12651 0
s 12807
= 12808 193
add0 12634
law 12810
refl 12806
law 12812
subst 12809 12805 12634 12811 12813
addS 12634 0
law 12815
subst 12653 12806 12803 12814 12816
refl 12644
law 12818
subst 12804 12644 12803 12817 12819
= 12641 193
= 12640 1
+ 1 12619
+ 1 12823
+ 51 12824
* 341 12825
+ 5 879
+ 5 12827
+ 51 12828
* 1826 12829
= 12830 1
+ 1 12629
+ 12825 12832
+ 5 12646
+ 12829 12834
= 12835 1
+ 12824 12832
+ 51 12837
+ 12828 12834
+ 51 12839
= 12840 341
= 12839 1
+ 12823 12832
+ 1 12843
+ 12827 12834
+ 5 12845
= 12846 8
= 12845 1
+ 12619 12832
+ 1 12849
+ 879 12834
+ 5 12851
= 12852 8
+ 879 8
+ 5 12690
= 12854 12855
spec 12697 1 12698
spec 12856 12629 12857
refl 12850
law 12859
subst 12853 12849 12631 12858 12860
+ 12827 1
= 12862 12855
spec 22 12619 9224
spec 12863 12832 12864
subst 12848 12850 12632 12861 12865
refl 12844
law 12867
subst 12847 12843 12632 12866 12868
+ 12828 1
+ 5 12862
= 12870 12871
spec 22 12823 9224
spec 12872 12832 12873
subst 12842 12844 12633 12869 12874
refl 12838
law 12876
subst 12841 12837 12633 12875 12877
+ 12829 1
+ 51 12870
= 12879 12880
spec 1830 12824 1831
spec 12881 12832 12882
subst 12836 12838 12634 12878 12883
* 51 12825
* 1 12825
+ 12885 12886
* 51 12829
* 5 12829
+ 12888 12889
= 12890 1
+ 12825 12886
+ 12829 12889
= 12893 12879
= 12889 1
* 1 12824
+ 52 12896
* 5 12828
+ 9274 12898
= 12899 1
+ 1 12896
+ 5 12898
= 12902 8
= 12898 1
* 1 12823
+ 12619 12905
* 5 12827
+ 879 12907
= 12908 12690
* 5 8
+ 879 59
= 12910 12911
spec 73 1 9328
spec 12912 12619 12913
refl 12906
law 12915
subst 12909 12905 12628 12914 12916
spec 12912 12823 12913
subst 12904 12906 12629 12917 12918
refl 12901
law 12920
subst 12903 12896 12629 12919 12921
+ 1 12898
= 12899 12923
refl 12897
law 12925
subst 12924 52 1 9336 12926
subst 12900 12901 12832 12922 12927
spec 9343 12824 9344
subst 12895 12897 12832 12928 12929
refl 12892
law 12931
subst 12894 12886 12832 12930 12932
+ 1 12889
= 12890 12934
= 12888 1
* 51 12824
+ 4663 12937
* 51 12828
+ 4663 12939
= 12940 1
+ 51 12937
+ 51 12939
= 12943 341
= 12939 1
* 51 12823
+ 55 12946
* 51 12827
+ 342 12948
= 12949 1
+ 1 12946
+ 5 12948
= 12952 8
= 12948 1
* 51 12619
+ 55 12955
* 51 879
+ 342 12957
= 12958 1
+ 1 12955
+ 5 12957
= 12961 8
spec 56 12619 1704
refl 12960
law 12964
subst 12962 12955 12619 12963 12965
+ 1 12957
= 12958 12967
refl 12956
law 12969
subst 12968 55 1 9836 12970
subst 12959 12960 12823 12966 12971
spec 4805 1 4806
spec 4804 12619 12973
subst 12954 12956 12823 12972 12974
refl 12951
law 12976
subst 12953 12946 12823 12975 12977
+ 1 12948
= 12949 12979
refl 12947
law 12981
subst 12980 55 1 9836 12982
subst 12950 12951 12824 12978 12983
spec 4804 12823 12973
subst 12945 12947 12824 12984 12985
refl 12942
law 12987
subst 12944 12937 12824 12986 12988
+ 1 12939
= 12940 12990
refl 12938
law 12992
subst 12991 4663 51 4759 12993
subst 12941 12942 12825 12989 12994
spec 4801 12824 4807
subst 12936 12938 12825 12995 12996
refl 12887
law 12998
subst 12935 12885 12825 12997 12999
subst 12891 12892 12833 12933 13000
spec 4825 1 4826
spec 4824 12825 13002
subst 12831 12887 12833 13001 13003
subst 12831 12833 12634 12884 13004
* 341 12636
* 1826 12639
= 13007 4822
= 12639 1
* 341 341
* 1826 1826
= 13011 1
+ 341 12823
spec 1829 12823 11867
* 1 341
+ 4799 13015
* 51 1826
* 5 1826
+ 13017 13018
= 13019 1
+ 341 13015
+ 1826 13018
= 13022 1827
= 13018 1
+ 52 12619
+ 9274 879
+ 1 879
= 13026 13027
refl 13025
law 13029
subst 13028 52 1 9336 13030
spec 9343 1 9344
subst 13024 13025 12823 13031 13032
refl 13021
law 13034
subst 13023 13015 12823 13033 13035
+ 1 13018
= 13019 13037
= 13017 1
+ 4663 342
= 13040 1
+ 51 55
+ 51 342
= 13043 341
refl 13042
law 13045
subst 13044 55 1 9836 13046
+ 1 342
= 13040 13048
refl 4800
law 13050
subst 13049 4663 51 4759 13051
subst 13041 13042 341 13047 13052
spec 4801 1 4807
subst 13039 4800 341 13053 13054
refl 13016
law 13056
subst 13038 4799 341 13055 13057
subst 13020 13021 13013 13036 13058
spec 4824 341 13002
subst 13012 13016 13013 13059 13060
subst 13012 13013 12825 13014 13061
* 341 193
* 1826 6
= 13064 4822
refl 13063
law 13066
subst 13065 193 341 11888 13067
* 1 6
= 12639 13069
refl 12636
law 13071
subst 13070 193 341 11888 13072
subst 13009 13063 13010 13068 13073
subst 13009 13010 12825 13062 13074
refl 13006
law 13076
subst 13008 12636 12825 13075 13077
* 1 12639
= 12640 13079
refl 12637
law 13081
subst 13080 193 341 11888 13082
subst 12822 13006 12826 13078 13083
subst 12822 12826 12634 13005 13084
refl 12638
law 13086
subst 12821 12637 12634 13085 13087
subst 12643 12803 12644 12820 13088
subst 12643 12644 12635 12802 13089
subst 12642 12638 12635 13090 13087
+ 51 12823
* 1824 13092
+ 51 1826
+ 51 12827
* 13094 13095
= 13096 1
+ 1 12832
+ 51 13098
+ 13092 13099
+ 5 12834
+ 51 13101
+ 13095 13102
= 13103 1
+ 12823 13099
+ 51 13105
+ 12827 13102
+ 51 13107
= 13108 341
= 13107 1
+ 12619 13099
+ 1 13111
+ 879 13102
+ 5 13113
= 13114 8
= 13113 1
+ 12619 13098
+ 51 13117
+ 879 13101
+ 51 13119
= 13120 341
= 13119 1
spec 12856 12832 12857
subst 13122 12850 12632 12861 13123
refl 13118
law 13125
subst 13121 13117 12632 13124 13126
spec 12692 13098 12699
subst 13116 13118 12660 13127 13128
refl 13112
law 13130
subst 13115 13111 12660 13129 13131
spec 12863 13099 12864
subst 13110 13112 12661 13132 13133
subst 13110 12661 12634 12662 13134
refl 13106
law 13136
subst 13109 13105 12634 13135 13137
+ 13095 1
+ 51 12862
= 13139 13140
spec 1830 12823 1831
spec 13141 13099 13142
subst 13104 13106 12635 13138 13143
* 51 13092
* 341 13092
+ 13145 13146
* 51 13095
* 1826 13095
+ 13148 13149
= 13150 1
+ 13092 13146
+ 13095 13149
= 13153 13139
= 13149 1
+ 1 12628
+ 13092 13156
+ 5 12645
+ 13095 13158
= 13159 1
+ 12823 13156
+ 51 13161
+ 12827 13158
+ 51 13163
= 13164 341
= 13163 1
+ 12619 13156
+ 1 13167
+ 879 13158
+ 5 13169
= 13170 8
spec 12856 12628 12857
refl 13168
law 13173
subst 13171 13167 12832 13172 13174
spec 12863 13156 12864
subst 13166 13168 13098 13175 13176
refl 13162
law 13178
subst 13165 13161 13098 13177 13179
spec 13141 13156 13142
subst 13160 13162 13099 13180 13181
* 1 13092
+ 13145 13183
* 5 13095
+ 13148 13185
= 13186 1
+ 13092 13183
+ 13095 13185
= 13189 13139
= 13185 1
+ 52 12905
+ 9274 12907
= 13193 1
+ 1 12905
+ 5 12907
= 13196 8
refl 13195
law 13198
subst 13197 12905 12628 12914 13199
+ 1 12907
= 13193 13201
refl 13192
law 13203
subst 13202 52 1 9336 13204
subst 13194 13195 13156 13200 13205
spec 9343 12823 9344
subst 13191 13192 13156 13206 13207
refl 13188
law 13209
subst 13190 13183 13156 13208 13210
+ 1 13185
= 13186 13212
= 13148 1
+ 4663 12946
+ 4663 12948
= 13216 1
+ 51 12946
+ 51 12948
= 13219 341
refl 13218
law 13221
subst 13220 12946 12823 12975 13222
= 13216 12979
refl 13215
law 13225
subst 13224 4663 51 4759 13226
subst 13217 13218 13092 13223 13227
spec 4801 12823 4807
subst 13214 13215 13092 13228 13229
refl 13184
law 13231
subst 13213 13145 13092 13230 13232
subst 13187 13188 13157 13211 13233
spec 4824 13092 13002
subst 13155 13184 13157 13234 13235
subst 13155 13157 13099 13182 13236
refl 13152
law 13238
subst 13154 13146 13099 13237 13239
+ 1 13149
= 13150 13241
refl 13147
law 13243
subst 13242 13145 13092 13230 13244
subst 13151 13152 13100 13240 13245
* 13094 1
+ 55 4822
= 13247 13248
spec 4825 341 4826
spec 13249 13092 13250
subst 13097 13147 13100 13246 13251
subst 13097 13100 12635 13144 13252
* 193 1
s 13254
* 1824 13255
* 13094 12625
= 13257 13247
= 12625 1
+ 12823 51
+ 12827 51
= 13261 1
+ 51 12619
+ 1 13263
spec 10741 12619 10743
+ 12619 51
+ 1 13266
+ 879 51
+ 5 13268
= 13269 8
= 12690 13027
spec 15 12619 1704
spec 13271 51 13272
refl 13267
law 13274
subst 13270 13266 13263 13273 13275
spec 12863 51 12864
subst 13262 13267 13264 13276 13277
subst 13262 13264 13092 13265 13278
s 12823
= 1 13261
+ 12823 0
s 13282
+ 12827 0
s 13284
= 13285 193
add0 12823
law 13287
refl 13283
law 13289
subst 13286 13282 12823 13288 13290
addS 12823 0
law 13292
subst 13262 13283 13280 13291 13293
refl 13260
law 13295
subst 13281 13260 13280 13294 13296
= 12625 193
= 12624 1
* 341 1
* 1826 5
= 13301 1
+ 55 12619
+ 342 879
= 13304 13027
refl 13303
law 13306
subst 13305 55 1 9836 13307
spec 4824 1 13002
subst 13302 13303 12823 13308 13309
= 12624 64
refl 13254
law 13312
subst 13311 193 341 11888 13313
subst 13299 13300 12823 13310 13314
refl 13255
law 13316
subst 13298 13254 12823 13315 13317
subst 13259 13280 13260 13297 13318
subst 13259 13260 13092 13279 13319
refl 13256
law 13321
subst 13258 13255 13092 13320 13322
* 1 12625
= 12626 13324
s 193
= 3217 1
+ 341 51
+ 1826 51
= 13329 1
+ 51 4876
+ 51 11842
= 13332 341
refl 13331
law 13334
subst 13333 4876 341 11872 13335
spec 1829 51 11867
subst 13330 13331 1824 13336 13337
s 341
= 1 13329
+ 341 0
s 13341
+ 1826 0
s 13343
= 13344 193
add0 341
law 13346
refl 13342
law 13348
subst 13345 13341 341 13347 13349
addS 341 0
law 13351
subst 13330 13342 13339 13350 13352
refl 13328
law 13354
subst 13340 13328 13339 13353 13355
= 3217 193
refl 13326
law 13358
subst 13357 193 341 11888 13359
subst 13327 13339 13328 13356 13360
subst 13327 13328 1824 13338 13361
* 13326 13255
refl 13363
law 13364
subst 13325 13326 1824 13362 13365
subst 12627 13256 13093 13323 13366
subst 12627 13093 12635 13253 13367
subst 12627 12635 12638 13091 13368
subst 12622 193 5 12623 13369
mp 12615 12616 13370
intro 13371
mp 12612 1704 13372
intro 13373
gen 13374
mp 196 12605 13375
intro 13376
dne 13377
intro 13378
gen 13379
mp 887 12603 13380
intro 13381
spec 198 1 1704
= 0 1
imp 13384 89
imp 823 13385
spec 189 0 1704
spec 13386 1 13387
mp 823 13388 1704
subst 3316 1 0 1704 3320
mp 13384 13389 13390
intro 13391
mp 192 13383 13392
intro 13393
gen 13394
mp 878 13382 13395
intro 13396
= 8 246
imp 13398 89
all 13399
imp 13400 89
imp 13401 862
imp 823 13402
all 13403
imp 13404 866
imp 13405 89
imp 13406 89
imp 823 13407
imp 13408 89
imp 13409 89
all 13410
imp 13411 89
imp 874 13412
all 13413
= 8 0
imp 13415 89
all 13416
imp 13417 89
imp 13418 862
imp 823 13419
all 13420
imp 13421 200
imp 13422 89
imp 13423 89
imp 823 13424
imp 13425 89
imp 13426 89
all 13427
imp 13428 89
ind 874
= 59 168
imp 13431 89
all 13432
imp 13433 89
imp 13418 13434
imp 823 13435
all 13436
imp 102 89
imp 13437 13438
imp 13439 89
imp 13440 89
imp 490 13441
imp 13442 89
spec 13427 193 1704
mp 490 1704 11808
= 341 0
imp 13446 89
all 13447
imp 13448 89
spec 181 0 1704
spec 2724 0 3330
mp 823 13451 1704
mp 13418 13452 1704
mp 13449 13450 13453
intro 13454
dne 13455
intro 13456
intro 13457
gen 13458
mp 13437 1704 13459
mp 102 13460 8557
intro 13461
mp 13440 13445 13462
intro 13463
mp 13443 13444 13464
intro 13465
mp 13429 13430 13466
= 8 223
imp 13468 89
all 13469
imp 13470 89
imp 13471 862
imp 823 13472
all 13473
imp 1079 89
imp 13474 13475
imp 13476 89
imp 13477 89
imp 823 13478
imp 13479 89
imp 13480 89
all 13481
imp 13482 89
* 5 168
= 341 13484
imp 13485 89
all 13486
imp 13487 89
* 17 246
= 59 13489
imp 13490 89
all 13491
imp 13492 89
imp 13401 13493
imp 823 13494
all 13495
= 113 13484
imp 13497 89
all 13498
imp 13499 89
imp 13500 89
imp 13496 13501
imp 13502 89
imp 13503 89
imp 13488 13504
imp 13505 89
spec 13481 13069 1704
= 341 168
imp 13508 89
all 13509
imp 13510 89
spec 830 1 1704
spec 829 6 13512
mp 823 13513 1704
spec 490 5 1704
mp 13511 13514 13515
mp 13488 1704 13516
= 1 168
imp 13518 89
= 70 112
imp 13520 89
all 13521
imp 13522 89
= 70 148
imp 13524 89
all 13525
imp 13526 89
imp 13523 13527
spec 843 1 1704
spec 842 5 13529
spec 13528 168 13530
imp 903 951
imp 823 13532
spec 13533 1 1704
mp 823 13534 1704
spec 845 17 11120
spec 209 168 11118
mp 13401 13537 1704
mp 13519 13538 1704
mp 263 13536 13539
mp 858 13535 13540
mp 862 13531 13541
mp 13493 1704 13542
intro 13543
= 64 13484
spec 13491 5 1704
= 11241 13489
subst 3316 1 168 1704 3320
* 1 246
= 251 13549
spec 66 168 1704
spec 13550 5 13551
subst 13547 168 1 13548 13552
mp 13545 13546 13553
intro 13554
mp 13493 1704 13555
intro 13556
mp 13519 13544 13557
intro 13558
dne 13559
intro 13560
intro 13561
gen 13562
mp 13496 1704 13563
= 8 13484
imp 13565 89
all 13566
imp 13567 89
spec 7639 1 7640
spec 8735 13069 13569
mp 121 13570 1704
spec 853 1 1704
spec 852 6 13572
mp 13511 13573 13515
mp 13568 13571 13574
mp 13500 13564 13575
intro 13576
mp 13503 13517 13577
intro 13578
mp 13506 13507 13579
intro 13580
intro 13581
mp 121 1704 1704
intro 13583
intro 13584
mp 867 1704 13585
intro 13586
dne 13587
mp 121 13582 13588
intro 13589
mp 865 1704 1704
intro 13591
intro 13592
mp 867 1704 13593
intro 13594
dne 13595
mp 865 13590 13596
intro 13597
mp 868 1704 1704
intro 13599
intro 13600
mp 870 1704 13601
intro 13602
dne 13603
mp 868 13598 13604
intro 13605
mp 870 1704 7810
intro 13607
dne 13608
mp 823 13606 13609
intro 13610
mp 871 13611 1704
mp 13483 1704 13612
intro 13613
gen 13614
mp 873 1704 13615
intro 13616
dne 13617
intro 13618
gen 13619
mp 13414 13467 13620
gen 13621
mp 876 13397 13622
intro 13623
+ 9277 1
= 13625 69
imp 13626 89
all 13627
imp 13628 89
= 25 9277
imp 13630 89
all 13631
imp 13632 89
= 113 10119
imp 13634 89
all 13635
imp 13636 89
+ 10119 1
= 13638 5
imp 13639 89
all 13640
imp 13641 89
imp 13642 121
imp 13637 13643
spec 8736 9274 8737
spec 13644 59 13645
= 5 9274
spec 2693 9274 2694
= 1 9277
refl 9274
law 13650
subst 13649 9274 5 9300 13651
mp 13647 13648 13652
mp 13633 13646 13653
= 13638 148
imp 13655 89
all 13656
imp 13657 89
imp 823 13658
imp 10927 13659
= 147 10130
imp 13661 89
all 13662
imp 13663 89
imp 108 13664
imp 2865 13665
all 13666
= 2866 112
imp 13668 89
all 13669
imp 13670 89
* 225 17
+ 13672 1
= 13673 148
imp 13674 89
all 13675
imp 13676 89
imp 108 13677
imp 13671 13678
all 13679
all 13680
spec 157 5 1704
spec 13681 5 13682
spec 13667 51 13683
spec 13660 1 13684
mp 2295 13685 7843
mp 823 13686 1704
mp 13629 13654 13687
intro 13688
gen 13689
gen 13690
mp 854 13624 13691
intro 13692
+ 2095 1
= 13694 11842
imp 13695 89
all 13696
imp 13697 89
= 9998 18
imp 13699 89
all 13700
imp 13701 89
imp 13702 8733
all 13703
spec 166 5 1704
spec 13704 1 13705
spec 164 51 13706
= 169 11842
imp 13708 89
all 13709
imp 13710 89
= 13694 168
imp 13712 89
all 13713
imp 13714 89
+ 2097 1
= 13716 246
imp 13717 89
all 13718
imp 13719 89
= 13716 5
imp 13721 89
all 13722
imp 13723 89
imp 7906 13724
imp 13720 13725
+ 2794 1
= 13727 17
imp 13728 89
all 13729
imp 13730 89
= 13727 5
imp 13732 89
all 13733
imp 13734 89
imp 108 13735
imp 13731 13736
all 13737
spec 125 11842 1704
spec 13738 6 13739
spec 13726 4876 13740
= 11842 6
imp 11845 13724
spec 110 11842 1704
spec 13743 6 13744
refl 6
law 13746
subst 13518 6 1826 11860 13747
subst 11845 1826 6 13748 11843
mp 13742 13745 13749
mp 13715 13741 13750
= 7 11842
imp 13752 89
all 13753
imp 13754 89
= 419 168
imp 13756 89
all 13757
imp 13758 89
imp 186 7906
imp 13759 13760
spec 7915 193 7916
spec 13761 4876 13762
mp 173 13763 1704
= 193 4876
imp 11870 186
spec 110 193 1704
spec 13766 4876 13767
subst 11873 4876 341 11872 11886
subst 11870 341 4876 13769 11888
mp 13765 13768 13770
mp 13755 13764 13771
mp 13711 13751 13772
mp 13698 13707 13773
intro 13774
gen 13775
gen 13776
mp 847 13693 13777
intro 13778
= 9777 888
imp 13780 89
all 13781
imp 13782 89
* 112 64
= 13784 69
spec 13781 64 1704
* 127 9930
= 13787 1
* 832 5
* 10130 17
= 13790 11241
refl 13789
law 13792
subst 13791 832 17 1704 13793
= 1 13790
spec 10619 1 10620
spec 10165 5 13796
subst 13795 13789 13784 13797 13793
subst 13788 13789 69 13794 13798
mp 13785 13786 13799
intro 13800
mp 13783 1704 13801
intro 13802
gen 13803
mp 835 1704 13804
intro 13805
dne 13806
intro 13807
gen 13808
gen 13809
gen 13810
mp 844 13779 13811
intro 13812
+ 4663 1
= 13814 69
imp 13815 89
all 13816
imp 13817 89
= 341 4663
imp 13819 89
all 13820
imp 13821 89
= 13814 5
imp 13823 89
all 13824
imp 13825 89
imp 13826 823
imp 13822 13827
spec 2725 4663 2726
spec 13828 59 13829
= 51 4663
= 51 1
imp 13832 823
spec 110 51 1704
spec 13833 4663 13834
= 1 4663
refl 4663
law 13837
subst 13836 4663 51 4759 13838
mp 13831 13835 13839
mp 13822 13830 13840
= 13814 148
imp 13842 89
all 13843
imp 13844 89
imp 823 13845
imp 1013 13846
= 8801 10130
imp 13848 89
all 13849
imp 13850 89
imp 108 13851
imp 899 13852
all 13853
spec 8816 5 8817
spec 13854 51 13855
spec 13847 1 13856
mp 819 13857 1704
mp 823 13858 1704
mp 13818 13841 13859
intro 13860
intro 13861
gen 13862
gen 13863
mp 831 13813 13864
intro 13865
imp 452 4645
all 13867
all 13868
all 13869
imp 4622 89
imp 13870 13871
imp 13872 89
imp 13873 89
imp 4622 13874
imp 13875 89
imp 13876 89
imp 4615 13877
imp 13878 89
imp 13879 89
all 13880
imp 13881 89
spec 813 1340 1704
imp 452 4739
all 13884
all 13885
all 13886
imp 4692 89
imp 13887 13888
imp 13889 89
imp 13890 89
imp 4692 13891
imp 13892 89
imp 13893 89
imp 4677 13894
imp 13895 89
spec 13880 51 1704
= 4935 51
imp 13898 89
all 13899
imp 13900 89
imp 823 4943
imp 13901 13902
spec 4957 51 4959
spec 13903 168 13904
mp 452 13905 1704
mp 8786 13906 8821
mp 4929 4930 13907
intro 13908
dne 13909
intro 13910
intro 13911
intro 13912
gen 13913
gen 13914
gen 13915
mp 13887 1704 13916
mp 4692 13917 4924
intro 13918
mp 13890 4925 13919
intro 13920
mp 13893 4852 13921
intro 13922
mp 13896 13897 13923
intro 13924
mp 13882 13883 13925
intro 13926
mp 815 13866 13927
intro 13928
spec 798 1 1704
mp 724 1704 1704
intro 13931
intro 13932
mp 797 13930 13933
intro 13934
dne 13935
gen 13936
mp 800 13929 13937
intro 13938
imp 3029 104
imp 3362 13940
all 13941
all 13942
imp 13943 89
imp 795 13944
imp 13945 89
imp 798 13946
all 13947
imp 446 104
imp 3439 13949
all 13950
all 13951
imp 483 104
imp 4497 13953
all 13954
all 13955
imp 13956 89
imp 13952 13957
imp 13958 89
ind 798
spec 447 1 1704
mp 446 13961 1704
subst 3316 1 0 13962 3320
mp 3439 3440 1704
subst 2692 0 1 13963 13964
intro 13965
intro 13966
gen 13967
gen 13968
mp 13952 1704 13969
spec 485 5 1704
mp 4497 13971 1704
subst 2692 51 1 3321 13972
intro 13973
intro 13974
gen 13975
gen 13976
mp 13956 13970 13977
intro 13978
mp 13959 13960 13979
mp 795 1704 1704
intro 13981
intro 13982
mp 797 1704 13983
intro 13984
dne 13985
mp 795 1704 13986
= 112 8
imp 13988 89
imp 3646 13989
imp 13990 89
imp 13991 89
imp 5107 13992
imp 13993 89
imp 13994 89
all 13995
imp 13996 89
imp 13997 89
all 13998
imp 3754 640
imp 14000 89
imp 14001 89
imp 3716 14002
imp 14003 89
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
all 14008
imp 14009 89
imp 1523 14010
spec 653 17 1704
spec 14011 5 14012
mp 3362 14013 1704
= 112 17
= 375 5767
imp 14016 89
all 14017
imp 14018 89
imp 14019 414
all 14020
all 14021
all 14022
* 599 5
s 14024
= 224 14025
imp 14026 89
all 14027
imp 14028 89
* 1 14025
+ 14030 127
= 17 14031
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
imp 14029 14036
imp 14037 89
imp 14038 89
imp 14023 14039
imp 14040 89
imp 14041 89
imp 373 14042
imp 14043 89
imp 14044 89
imp 356 14045
imp 14046 89
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
= 375 5768
imp 14054 89
all 14055
imp 14056 89
imp 14057 414
all 14058
all 14059
all 14060
* 1484 5
s 14062
= 419 14063
imp 14064 89
all 14065
imp 14066 89
* 1 14063
+ 14068 112
= 17 14069
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
imp 14067 14074
imp 14075 89
imp 14076 89
imp 14061 14077
imp 14078 89
imp 14079 89
imp 373 14080
imp 14081 89
imp 14082 89
imp 356 14083
imp 14084 89
imp 14085 89
all 14086
imp 14087 89
imp 14088 89
all 14089
imp 14090 89
= 127 8
imp 14092 89
imp 14091 14093
imp 14094 89
imp 14095 89
imp 14053 14096
imp 14097 89
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
all 14102
= 1429 3122
imp 14104 89
all 14105
imp 14106 89
+ 3127 225
= 17 14108
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
imp 14107 14113
imp 14114 89
imp 14115 89
imp 3119 14116
imp 14117 89
imp 14118 89
imp 373 14119
imp 14120 89
imp 14121 89
imp 356 14122
imp 14123 89
imp 14124 89
all 14125
imp 14126 89
imp 14127 89
all 14128
imp 14129 89
= 375 6222
imp 14131 89
all 14132
imp 14133 89
imp 14134 414
all 14135
all 14136
all 14137
* 3072 5
s 14139
= 224 14140
imp 14141 89
all 14142
imp 14143 89
* 1 14140
+ 14145 127
= 17 14146
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
imp 14144 14151
imp 14152 89
imp 14153 89
imp 14138 14154
imp 14155 89
imp 14156 89
imp 373 14157
imp 14158 89
imp 14159 89
imp 356 14160
imp 14161 89
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
all 14166
imp 14167 89
imp 6227 414
all 14169
all 14170
all 14171
* 3111 5
s 14173
= 419 14174
imp 14175 89
all 14176
imp 14177 89
* 1 14174
+ 14179 112
= 17 14180
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
imp 14178 14185
imp 14186 89
imp 14187 89
imp 14172 14188
imp 14189 89
imp 14190 89
imp 373 14191
imp 14192 89
imp 14193 89
imp 356 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
all 14200
imp 14201 89
imp 14202 640
imp 14203 89
imp 14204 89
imp 14168 14205
imp 14206 89
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
all 14211
imp 14212 89
imp 3585 14213
spec 653 127 1704
spec 14214 17 14215
mp 14130 14216 1704
= 127 112
= 225 127
= 1289 1
subst 8587 127 8 1704 8589
= 2100 18
= 2766 14025
imp 14223 89
all 14224
imp 14225 89
+ 14030 567
= 17 14227
imp 14228 89
all 14229
imp 14230 89
imp 14231 89
imp 14226 14232
imp 14233 89
imp 14234 89
imp 14023 14235
imp 14236 89
imp 14237 89
imp 373 14238
imp 14239 89
imp 14240 89
imp 356 14241
imp 14242 89
imp 14243 89
all 14244
imp 14245 89
imp 14246 89
all 14247
imp 14248 89
= 2975 14140
imp 14250 89
all 14251
imp 14252 89
+ 14145 515
= 17 14254
imp 14255 89
all 14256
imp 14257 89
imp 14258 89
imp 14253 14259
imp 14260 89
imp 14261 89
imp 14138 14262
imp 14263 89
imp 14264 89
imp 373 14265
imp 14266 89
imp 14267 89
imp 356 14268
imp 14269 89
imp 14270 89
all 14271
imp 14272 89
imp 14273 89
all 14274
imp 14275 89
= 419 14140
imp 14277 89
all 14278
imp 14279 89
+ 14145 112
= 17 14281
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
imp 14280 14286
imp 14287 89
imp 14288 89
imp 14138 14289
imp 14290 89
imp 14291 89
imp 373 14292
imp 14293 89
imp 14294 89
imp 356 14295
imp 14296 89
imp 14297 89
all 14298
imp 14299 89
imp 14300 89
all 14301
imp 14302 89
imp 14303 8387
imp 14276 14304
= 375 6345
imp 14306 89
all 14307
imp 14308 89
imp 14309 414
all 14310
all 14311
all 14312
* 3518 5
s 14314
= 224 14315
imp 14316 89
all 14317
imp 14318 89
* 1 14315
+ 14320 127
= 17 14321
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
imp 14319 14326
imp 14327 89
imp 14328 89
imp 14313 14329
imp 14330 89
imp 14331 89
imp 373 14332
imp 14333 89
imp 14334 89
imp 356 14335
imp 14336 89
imp 14337 89
all 14338
imp 14339 89
imp 14340 89
all 14341
imp 14342 89
= 419 14315
imp 14344 89
all 14345
imp 14346 89
+ 14320 112
= 17 14348
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
imp 14347 14353
imp 14354 89
imp 14355 89
imp 14313 14356
imp 14357 89
imp 14358 89
imp 373 14359
imp 14360 89
imp 14361 89
imp 356 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
imp 14367 89
all 14368
imp 14369 89
imp 14370 104
imp 14343 14371
all 14372
all 14373
= 375 6346
imp 14375 89
all 14376
imp 14377 89
imp 14378 414
all 14379
all 14380
all 14381
* 3519 5
s 14383
= 224 14384
imp 14385 89
all 14386
imp 14387 89
* 1 14384
+ 14389 127
= 17 14390
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
imp 14388 14395
imp 14396 89
imp 14397 89
imp 14382 14398
imp 14399 89
imp 14400 89
imp 373 14401
imp 14402 89
imp 14403 89
imp 356 14404
imp 14405 89
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
= 419 14384
imp 14413 89
all 14414
imp 14415 89
+ 14389 112
= 17 14417
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
imp 14416 14422
imp 14423 89
imp 14424 89
imp 14382 14425
imp 14426 89
imp 14427 89
imp 373 14428
imp 14429 89
imp 14430 89
imp 356 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
imp 14439 104
imp 14412 14440
all 14441
all 14442
imp 14443 89
imp 14374 14444
mp 14374 1704 1704
intro 14446
intro 14447
mp 14445 1704 14448
intro 14449
dne 14450
spec 14373 112 14451
spec 14305 5 14452
mp 14249 14453 1704
mp 14053 14454 1704
refl 112
law 14456
subst 11074 112 5 14455 14457
= 25 18
= 1429 14063
imp 14460 89
all 14461
imp 14462 89
+ 14068 225
= 17 14464
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
imp 14463 14469
imp 14470 89
imp 14471 89
imp 14061 14472
imp 14473 89
imp 14474 89
imp 373 14475
imp 14476 89
imp 14477 89
imp 356 14478
imp 14479 89
imp 14480 89
all 14481
imp 14482 89
imp 14483 89
all 14484
imp 14485 89
= 2766 14174
imp 14487 89
all 14488
imp 14489 89
+ 14179 567
= 17 14491
imp 14492 89
all 14493
imp 14494 89
imp 14495 89
imp 14490 14496
imp 14497 89
imp 14498 89
imp 14172 14499
imp 14500 89
imp 14501 89
imp 373 14502
imp 14503 89
imp 14504 89
imp 356 14505
imp 14506 89
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
imp 14202 6575
imp 14513 14514
mp 14443 1704 1704
intro 14516
intro 14517
mp 14445 1704 14518
intro 14519
dne 14520
spec 14442 17 14521
spec 14515 1 14522
mp 14486 14523 1704
mp 14091 14524 1704
subst 2920 17 1 14525 3225
refl 8
law 14527
subst 14459 1 17 14526 14528
subst 14222 5 112 14458 14529
subst 14220 8 127 14221 14530
subst 6696 6603 127 14531 1704
intro 14532
mp 14092 1704 1704
intro 14534
intro 14535
mp 14094 1704 14536
intro 14537
dne 14538
mp 14092 14533 14539
intro 14540
mp 14091 1704 1704
intro 14542
intro 14543
mp 14094 1704 14544
intro 14545
dne 14546
mp 14091 14541 14547
intro 14548
mp 14095 1704 1704
intro 14550
intro 14551
mp 14097 1704 14552
intro 14553
dne 14554
mp 14095 14549 14555
intro 14556
mp 14053 1704 1704
intro 14558
intro 14559
mp 14097 1704 14560
intro 14561
dne 14562
mp 14053 14557 14563
intro 14564
mp 14098 14565 1704
mp 14219 1704 14566
intro 14567
gen 14568
mp 14100 1704 14569
intro 14570
dne 14571
mp 14218 1704 14572
intro 14573
gen 14574
mp 14103 14217 14575
intro 14576
dne 14577
intro 14578
mp 13988 1704 1704
intro 14580
intro 14581
mp 13990 1704 14582
intro 14583
dne 14584
mp 13988 14579 14585
intro 14586
mp 3646 1704 1704
intro 14588
intro 14589
mp 13990 1704 14590
intro 14591
dne 14592
mp 3646 14587 14593
intro 14594
mp 13991 1704 1704
intro 14596
intro 14597
mp 13993 1704 14598
intro 14599
dne 14600
mp 13991 14595 14601
intro 14602
mp 5107 1704 1704
intro 14604
intro 14605
mp 13993 1704 14606
intro 14607
dne 14608
mp 5107 14603 14609
intro 14610
mp 13994 14611 1704
mp 14015 1704 14612
intro 14613
gen 14614
mp 13996 1704 14615
intro 14616
dne 14617
mp 37 1704 14618
intro 14619
gen 14620
mp 13999 14014 14621
intro 14622
dne 14623
intro 14624
intro 14625
gen 14626
gen 14627
mp 13943 13987 14628
intro 14629
intro 14630
gen 14631
mp 13948 13980 14632
mp 799 13939 14633
intro 14634
imp 13999 89
imp 3754 14093
imp 14637 89
imp 14638 89
imp 3716 14639
imp 14640 89
imp 14641 89
all 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
= 225 8
imp 14648 89
imp 14091 14649
imp 14650 89
imp 14651 89
imp 14053 14652
imp 14653 89
imp 14654 89
all 14655
imp 14656 89
imp 14657 89
all 14658
imp 14659 89
* 608 112
s 14661
= 7 14662
imp 14663 89
all 14664
imp 14665 89
* 1 14662
+ 14667 5
= 127 14668
imp 14669 89
all 14670
imp 14671 89
imp 14672 89
imp 14666 14673
imp 14674 89
imp 14675 89
all 14676
imp 1188 89
all 14678
imp 14679 89
= 567 285
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 283 14685
imp 14686 89
imp 14687 89
all 14688
imp 14689 89
all 14690
spec 513 17 1704
spec 14691 5 14692
spec 14680 223 14693
= 567 8
imp 14695 89
imp 14202 14696
imp 14697 89
imp 14698 89
imp 14168 14699
imp 14700 89
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
all 14705
imp 14706 89
= 1429 14025
imp 14708 89
all 14709
imp 14710 89
+ 14030 225
= 17 14712
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
imp 14711 14717
imp 14718 89
imp 14719 89
imp 14023 14720
imp 14721 89
imp 14722 89
imp 373 14723
imp 14724 89
imp 14725 89
imp 356 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
all 14732
imp 14733 89
= 225 25
imp 14735 89
imp 14091 14736
imp 14737 89
imp 14738 89
imp 14734 14739
imp 14740 89
imp 14741 89
all 14742
imp 14743 89
spec 14705 5 1704
spec 14742 1 1704
= 225 349
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
imp 347 14751
imp 14752 89
= 225 366
imp 14754 89
all 14755
imp 14756 89
imp 14757 89
imp 364 14758
imp 14759 89
= 655 314
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
imp 312 14765
imp 14766 89
= 655 387
imp 14768 89
all 14769
imp 14770 89
imp 14771 89
imp 385 14772
imp 14773 89
= 655 405
imp 14775 89
all 14776
imp 14777 89
imp 14778 89
imp 403 14779
imp 14780 89
imp 14774 14781
imp 14767 14782
imp 3037 14783
all 14784
all 14785
all 14786
= 225 4991
imp 14788 89
all 14789
imp 14790 89
imp 14791 89
imp 4990 14792
imp 14793 89
imp 14794 89
imp 14787 14795
imp 14796 89
imp 14797 89
imp 14760 14798
imp 14799 89
imp 14800 89
imp 14753 14801
imp 14802 89
imp 14803 89
all 14804
imp 14805 89
spec 3714 112 1704
s 8768
= 341 14808
imp 14809 89
all 14810
imp 14811 89
* 1 14808
+ 14813 0
= 127 14814
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
imp 14812 14819
imp 14820 89
* 357 112
s 14822
= 358 14823
imp 14824 89
all 14825
imp 14826 89
* 1 14823
+ 14828 51
= 127 14829
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
imp 14827 14834
imp 14835 89
= 169 7683
imp 14837 89
all 14838
imp 14839 89
+ 7688 17
= 515 14841
imp 14842 89
all 14843
imp 14844 89
imp 14845 89
imp 14840 14846
imp 14847 89
* 374 567
s 14849
= 7 14850
imp 14851 89
all 14852
imp 14853 89
* 1 14850
+ 14855 5
= 515 14856
imp 14857 89
all 14858
imp 14859 89
imp 14860 89
imp 14854 14861
imp 14862 89
* 397 567
s 14864
= 396 14865
imp 14866 89
all 14867
imp 14868 89
* 1 14865
+ 14870 18
= 515 14871
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
imp 14869 14876
imp 14877 89
imp 14863 14878
imp 14848 14879
imp 562 14880
all 14881
all 14882
all 14883
* 568 112
s 14885
= 169 14886
imp 14887 89
all 14888
imp 14889 89
* 1 14886
+ 14891 17
= 127 14892
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
imp 14890 14897
imp 14898 89
imp 14899 89
imp 14884 14900
imp 14901 89
imp 14902 89
imp 14836 14903
imp 14904 89
imp 14905 89
imp 14821 14906
imp 14907 89
spec 14804 17 1704
mp 14821 1704 1704
mp 14836 1704 1704
= 4935 3111
imp 14912 89
all 14913
imp 14914 89
= 419 8170
imp 14916 89
all 14917
imp 14918 89
+ 8175 112
= 655 14920
imp 14921 89
all 14922
imp 14923 89
imp 14924 89
imp 14919 14925
imp 14926 89
* 526 515
s 14928
= 7 14929
imp 14930 89
all 14931
imp 14932 89
* 1 14929
+ 14934 5
= 655 14935
imp 14936 89
all 14937
imp 14938 89
imp 14939 89
imp 14933 14940
imp 14941 89
* 527 515
s 14943
= 5498 14944
imp 14945 89
all 14946
imp 14947 89
* 1 14944
+ 14949 135
= 655 14950
imp 14951 89
all 14952
imp 14953 89
imp 14954 89
imp 14948 14955
imp 14956 89
imp 14942 14957
imp 14927 14958
imp 14915 14959
= 4946 3519
imp 14961 89
all 14962
imp 14963 89
= 169 11933
imp 14965 89
all 14966
imp 14967 89
* 1 11933
+ 14969 17
= 558 14970
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
imp 14968 14975
imp 14976 89
* 734 655
s 14978
= 7 14979
imp 14980 89
all 14981
imp 14982 89
* 1 14979
+ 14984 5
= 558 14985
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
imp 14983 14990
imp 14991 89
* 1249 655
s 14993
= 396 14994
imp 14995 89
all 14996
imp 14997 89
* 1 14994
+ 14999 18
= 558 15000
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
imp 14998 15005
imp 15006 89
imp 14992 15007
imp 14977 15008
imp 14964 15009
all 15010
* 374 558
s 15012
= 7 15013
imp 15014 89
all 15015
imp 15016 89
* 1 15013
+ 15018 5
= 2514 15019
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
imp 15017 15024
imp 15025 89
* 397 558
s 15027
= 396 15028
imp 15029 89
all 15030
imp 15031 89
* 1 15028
+ 15033 18
= 2514 15034
imp 15035 89
all 15036
imp 15037 89
imp 15038 89
imp 15032 15039
imp 15040 89
imp 15026 15041
imp 8937 15042
imp 5773 15043
all 15044
all 15045
spec 15046 17 1704
spec 15011 5 15047
spec 14960 1 15048
= 5632 1484
imp 15050 89
all 15051
imp 15052 89
= 4935 2514
imp 15054 89
all 15055
imp 15056 89
+ 2514 1
= 15058 5
imp 15059 89
all 15060
imp 15061 89
imp 15062 4943
imp 15057 15063
spec 4957 655 4959
spec 15064 1237 15065
mp 562 15066 1704
= 6896 1484
imp 15068 89
all 15069
imp 15070 89
= 5632 599
imp 15072 89
all 15073
imp 15074 89
= 15058 3072
imp 15076 89
all 15077
imp 15078 89
= 6784 5
imp 15080 89
all 15081
imp 15082 89
imp 15083 15062
imp 15079 15084
+ 3517 1
= 15086 17
imp 15087 89
all 15088
imp 15089 89
= 15086 5
imp 15091 89
all 15092
imp 15093 89
imp 108 15094
imp 15090 15095
all 15096
spec 125 655 1704
spec 15097 725 15098
spec 15085 1237 15099
spec 102 655 1704
mp 15075 15100 15101
= 6896 599
imp 15103 89
all 15104
imp 15105 89
imp 15083 15083
imp 6816 15107
= 6789 17
imp 15109 89
all 15110
imp 15111 89
imp 108 6824
imp 15112 15113
all 15114
spec 125 725 1704
spec 15115 725 15116
spec 15108 1237 15117
spec 92 725 1704
mp 15106 15118 15119
spec 102 725 1704
mp 15071 15120 15121
mp 15071 15102 15122
mp 15053 15067 15123
mp 1488 15049 15124
mp 14848 15125 1704
mp 14863 15126 1704
intro 15127
intro 15128
intro 15129
gen 15130
gen 15131
gen 15132
mp 14884 1704 15133
mp 14899 15134 1704
intro 15135
mp 14902 14911 15136
intro 15137
mp 14905 14910 15138
intro 15139
mp 14908 14909 15140
intro 15141
mp 14806 14807 15142
intro 15143
mp 3716 1704 15144
imp 3076 14783
all 15146
all 15147
all 15148
= 169 3082
imp 15150 89
all 15151
imp 15152 89
+ 3087 17
= 225 15154
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
imp 15153 15159
imp 15160 89
imp 15161 89
imp 15149 15162
imp 15163 89
imp 15164 89
imp 14760 15165
imp 15166 89
imp 15167 89
imp 14753 15168
imp 15169 89
imp 15170 89
all 15171
imp 15172 89
spec 3752 112 1704
imp 603 14880
all 15175
all 15176
all 15177
imp 15178 14676
imp 15179 89
imp 15180 89
imp 14836 15181
imp 15182 89
imp 15183 89
imp 14821 15184
imp 15185 89
spec 15171 17 1704
= 4935 3072
imp 15188 89
all 15189
imp 15190 89
imp 15083 4943
imp 15191 15192
spec 4957 725 4959
spec 15193 1237 15194
mp 603 15195 1704
mp 15071 15196 15121
mp 1488 15049 15197
mp 14848 15198 1704
mp 14863 15199 1704
intro 15200
intro 15201
intro 15202
gen 15203
gen 15204
gen 15205
mp 15178 1704 15206
mp 14675 15207 1704
intro 15208
mp 15180 14911 15209
intro 15210
mp 15183 14910 15211
intro 15212
mp 15186 15187 15213
intro 15214
mp 15173 15174 15215
intro 15216
mp 3754 1704 15217
* 1493 112
s 15219
= 396 15220
imp 15221 89
all 15222
imp 15223 89
* 1 15220
+ 15225 18
= 127 15226
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
imp 15224 15231
imp 15232 89
= 1429 15220
imp 15234 89
all 15235
imp 15236 89
+ 15225 225
= 127 15238
imp 15239 89
all 15240
imp 15241 89
imp 15242 89
imp 15237 15243
imp 15244 89
* 3120 127
s 15246
= 2766 15247
imp 15248 89
all 15249
imp 15250 89
* 1 15247
+ 15252 567
= 225 15253
imp 15254 89
all 15255
imp 15256 89
imp 15257 89
imp 15251 15258
imp 15259 89
= 7 15247
imp 15261 89
all 15262
imp 15263 89
+ 15252 5
= 225 15265
imp 15266 89
all 15267
imp 15268 89
imp 15269 89
imp 15264 15270
imp 15271 89
= 225 1
imp 15272 15273
imp 15260 15274
* 3528 225
s 15276
= 169 15277
imp 15278 89
all 15279
imp 15280 89
* 1 15277
+ 15282 17
= 567 15283
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
imp 15281 15288
imp 15289 89
= 7 15277
imp 15291 89
all 15292
imp 15293 89
+ 15282 5
= 567 15295
imp 15296 89
all 15297
imp 15298 89
imp 15299 89
imp 15294 15300
imp 15301 89
imp 15302 104
imp 15290 15303
all 15304
imp 7951 104
imp 14848 15306
all 15307
all 15308
= 655 326
imp 15310 89
all 15311
imp 15312 89
imp 15313 89
imp 325 15314
imp 15315 89
imp 15316 104
imp 14767 15317
all 15318
all 15319
all 15320
spec 339 112 1704
spec 15321 17 15322
spec 15309 734 15323
spec 15305 127 15324
spec 15275 8 15325
mp 15245 15326 1704
+ 608 1
= 15328 608
imp 15329 89
all 15330
imp 15331 89
+ 517 1
= 15333 517
imp 15334 89
all 15335
imp 15336 89
* 516 127
s 15338
= 419 15339
imp 15340 89
all 15341
imp 15342 89
* 1 15339
+ 15344 112
= 225 15345
imp 15346 89
all 15347
imp 15348 89
imp 15349 89
imp 15343 15350
imp 15351 89
* 517 127
s 15353
= 7 15354
imp 15355 89
all 15356
imp 15357 89
* 1 15354
+ 15359 5
= 225 15360
imp 15361 89
all 15362
imp 15363 89
imp 15364 89
imp 15358 15365
imp 15366 89
= 5498 15247
imp 15368 89
all 15369
imp 15370 89
+ 15252 135
= 225 15372
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
imp 15371 15377
imp 15378 89
imp 15367 15379
imp 15352 15380
imp 15337 15381
+ 1237 1
= 15383 1237
imp 15384 89
all 15385
imp 15386 89
* 725 225
s 15388
= 169 15389
imp 15390 89
all 15391
imp 15392 89
* 1 15389
+ 15394 17
= 567 15395
imp 15396 89
all 15397
imp 15398 89
imp 15399 89
imp 15393 15400
imp 15401 89
* 1237 225
s 15403
= 7 15404
imp 15405 89
all 15406
imp 15407 89
* 1 15404
+ 15409 5
= 567 15410
imp 15411 89
all 15412
imp 15413 89
imp 15414 89
imp 15408 15415
imp 15416 89
= 396 15277
imp 15418 89
all 15419
imp 15420 89
+ 15282 18
= 567 15422
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
imp 15421 15427
imp 15428 89
imp 15417 15429
imp 15402 15430
imp 15387 15431
all 15432
imp 1488 14880
all 15434
all 15435
spec 15436 225 1704
spec 15433 5 15437
spec 15382 1 15438
spec 92 734 1704
mp 15332 15439 15440
mp 14899 15441 1704
mp 14675 15442 1704
mp 15233 15327 15443
mp 14092 15218 15444
intro 15445
mp 14638 15145 15446
intro 15447
mp 14641 14746 15448
intro 15449
mp 14744 14745 15450
intro 15451
mp 14707 1704 15452
intro 15453
gen 15454
mp 14677 14694 15455
intro 15456
dne 15457
mp 14660 1704 15458
intro 15459
gen 15460
mp 5256 5270 15461
intro 15462
dne 15463
intro 15464
mp 542 1704 1704
intro 15466
intro 15467
mp 544 1704 15468
intro 15469
dne 15470
mp 542 15465 15471
intro 15472
mp 525 1704 1704
intro 15474
intro 15475
mp 544 1704 15476
intro 15477
dne 15478
mp 525 15473 15479
intro 15480
mp 545 1704 1704
intro 15482
intro 15483
mp 547 1704 15484
intro 15485
dne 15486
mp 545 15481 15487
intro 15488
mp 547 1704 7129
intro 15490
dne 15491
mp 373 15489 15492
intro 15493
mp 548 1704 1704
intro 15495
intro 15496
mp 550 1704 15497
intro 15498
dne 15499
mp 548 15494 15500
intro 15501
mp 550 1704 7145
intro 15503
dne 15504
mp 356 15502 15505
intro 15506
mp 551 15507 1704
mp 14647 1704 15508
intro 15509
gen 15510
mp 553 1704 15511
intro 15512
dne 15513
mp 14636 1704 15514
intro 15515
gen 15516
mp 556 1704 15517
intro 15518
dne 15519
intro 15520
gen 15521
gen 15522
mp 654 14635 15523
intro 15524
imp 301 89
all 15526
+ 990 5
= 15528 17
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
imp 325 15533
imp 15534 89
imp 15535 89
all 15536
imp 15537 89
* 193 5
spec 502 15539 1704
spec 15538 17 15540
imp 333 89
all 15542
imp 15543 89
spec 15542 1 1704
= 15528 225
imp 15546 89
all 15547
imp 15548 89
imp 15549 89
imp 325 15550
imp 15551 89
imp 15552 333
* 916 1
+ 15554 5
= 15555 567
imp 15556 89
all 15557
imp 15558 89
imp 15559 89
imp 7498 15560
imp 15561 89
imp 15562 7881
all 15563
= 294 515
imp 15565 89
all 15566
imp 15567 89
imp 15568 89
imp 283 15569
imp 15570 89
= 515 285
imp 15572 89
all 15573
imp 15574 89
imp 15575 89
imp 283 15576
imp 15577 89
imp 15571 15578
all 15579
all 15580
spec 507 112 1704
spec 15581 17 15582
spec 15564 5 15583
spec 15553 1 15584
mp 301 15585 1704
mp 292 15545 15586
intro 15587
mp 15544 1704 15588
intro 15589
gen 15590
mp 15527 15541 15591
intro 15592
dne 15593
gen 15594
gen 15595
gen 15596
mp 514 15525 15597
intro 15598
mp 283 1704 1704
intro 15600
intro 15601
mp 300 1704 15602
intro 15603
dne 15604
mp 283 1704 15605
mp 298 1704 1704
intro 15607
intro 15608
mp 300 1704 15609
intro 15610
dne 15611
spec 316 1 1704
+ 8670 17
= 15614 42
= 990 313
spec 66 279 1704
spec 15616 1 15617
refl 294
law 15619
subst 15615 293 284 15618 15620
= 1 15614
subst 15622 294 127 1704 15620
subst 15273 294 285 15621 15623
mp 286 15613 15624
intro 15625
mp 318 1704 15626
intro 15627
gen 15628
mp 297 15612 15629
intro 15630
dne 15631
mp 289 15606 15632
intro 15633
intro 15634
gen 15635
gen 15636
gen 15637
gen 15638
mp 508 15599 15639
intro 15640
= 264 168
imp 15642 89
all 15643
imp 15644 89
imp 15645 89
imp 263 15646
imp 15647 89
imp 15648 89
all 15649
imp 15650 89
imp 501 15651
all 15652
= 7 168
imp 15654 89
all 15655
imp 15656 89
+ 12606 5
= 15658 0
imp 15659 89
all 15660
imp 15661 89
imp 15662 89
imp 15657 15663
imp 15664 89
imp 15665 89
all 15666
imp 15667 89
ind 501
+ 58 0
= 15670 0
imp 15671 89
all 15672
imp 15673 89
imp 15674 89
imp 490 15675
imp 15676 89
spec 15666 0 1704
* 193 0
+ 15679 0
= 15680 0
spec 15672 0 1704
* 6 0
+ 15683 0
= 15684 1
mul0 193
law 15686
add0 15679
law 15688
subst 15685 15679 0 15687 15689
mp 15681 15682 15690
intro 15691
mp 15674 13445 15692
intro 15693
mp 15677 15678 15694
intro 15695
mp 15668 15669 15696
+ 234 5
= 15698 246
imp 15699 89
all 15700
imp 15701 89
imp 15702 89
imp 10905 15703
imp 15704 89
imp 15705 89
all 15706
imp 15707 89
mp 495 1704 1704
intro 15709
intro 15710
mp 497 1704 15711
intro 15712
dne 15713
+ 12016 5
= 15715 223
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
imp 10996 15720
imp 15721 89
imp 15722 89
all 15723
imp 15724 89
= 6 246
imp 15726 89
+ 4958 1
= 15728 223
imp 15729 89
all 15730
imp 15731 89
+ 234 168
= 15733 246
imp 15734 89
all 15735
imp 15736 89
imp 15737 89
imp 15732 15738
imp 15739 89
spec 15723 6 1704
imp 11841 89
= 375 5
imp 15743 89
all 15744
imp 15745 89
imp 15742 15746
imp 7906 15747
spec 210 6 1704
spec 15748 246 15749
mp 7849 15750 1704
mp 15727 15751 1704
mp 15732 1704 15752
+ 251 6
= 15754 168
spec 15735 1 1704
+ 231 168
= 15757 1
s 264
+ 231 17
s 15760
= 15761 193
refl 15759
law 15763
subst 15762 264 17 1704 15764
addS 251 5
law 15766
subst 15758 15759 168 15765 15767
mp 15755 15756 15768
intro 15769
mp 15737 15753 15770
intro 15771
mp 15740 15741 15772
intro 15773
mp 15725 1704 15774
intro 15775
+ 234 0
= 15777 246
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
imp 8790 15782
imp 15783 89
spec 15723 0 1704
spec 490 112 1704
mp 8790 1704 15786
* 246 193
+ 15788 0
= 15789 168
spec 15779 193 1704
* 223 6
+ 15792 0
= 15793 1
+ 251 246
+ 231 223
= 15796 1
+ 64 1
+ 64 168
= 15798 15799
= 1 223
subst 13518 6 246 1704 13747
refl 246
law 15803
subst 15801 246 6 15802 15804
+ 58 6
refl 15806
law 15807
subst 15800 6 246 15805 15808
subst 15797 15754 168 15768 15809
mulS 246 1
law 15811
add0 15788
law 15813
subst 15794 15788 15795 15812 15814
subst 15794 15795 168 15810 15815
mp 15790 15791 15816
intro 15817
mp 15781 15787 15818
intro 15819
mp 15784 15785 15820
intro 15821
mp 15725 1704 15822
intro 15823
mp 15727 15776 15824
intro 15825
dne 15826
mp 15725 1704 15827
intro 15828
gen 15829
mp 494 15714 15830
intro 15831
dne 15832
intro 15833
mp 263 1704 1704
intro 15835
intro 15836
mp 497 1704 15837
intro 15838
dne 15839
mp 263 15834 15840
mp 15708 1704 15841
intro 15842
gen 15843
mp 500 1704 15844
intro 15845
dne 15846
intro 15847
gen 15848
mp 15653 15697 15849
gen 15850
mp 503 15641 15851
intro 15852
imp 97 490
spec 175 0 1704
spec 15854 1 15855
mp 97 15856 3444
gen 15857
mp 491 15853 15858
intro 15859
= 5 51
= 17 51
= 224 5390
imp 15863 89
all 15864
imp 15865 89
+ 5395 127
= 112 15867
imp 15868 89
all 15869
imp 15870 89
imp 15871 89
imp 15866 15872
imp 15873 89
imp 5981 6575
imp 15874 15875
= 169 14823
imp 15877 89
all 15878
imp 15879 89
+ 14828 17
= 127 15881
imp 15882 89
all 15883
imp 15884 89
imp 15885 89
imp 15880 15886
imp 15887 89
= 7 14823
imp 15889 89
all 15890
imp 15891 89
+ 14828 5
= 127 15893
imp 15894 89
all 15895
imp 15896 89
imp 15897 89
imp 15892 15898
imp 15899 89
imp 15900 104
imp 15888 15901
all 15902
= 567 326
imp 15904 89
all 15905
imp 15906 89
imp 15907 89
imp 325 15908
imp 15909 89
imp 15910 104
imp 5832 15911
all 15912
all 15913
all 15914
spec 339 5 1704
spec 15915 1 15916
spec 337 51 15917
spec 15903 17 15918
spec 15876 51 15919
mp 468 15920 1704
mp 373 15921 1704
intro 15922
mp 468 1704 1704
intro 15924
intro 15925
mp 470 1704 15926
intro 15927
dne 15928
mp 468 15923 15929
intro 15930
mp 456 1704 1704
intro 15932
intro 15933
mp 470 1704 15934
intro 15935
dne 15936
mp 456 15931 15937
intro 15938
mp 471 1704 1704
intro 15940
intro 15941
mp 473 1704 15942
intro 15943
dne 15944
mp 471 15939 15945
intro 15946
mp 473 1704 7129
intro 15948
dne 15949
mp 373 15947 15950
intro 15951
mp 474 1704 1704
intro 15953
intro 15954
mp 476 1704 15955
intro 15956
dne 15957
mp 474 15952 15958
intro 15959
mp 476 1704 7145
intro 15961
dne 15962
mp 356 15960 15963
intro 15964
mp 477 15965 1704
mp 15862 1704 15966
intro 15967
gen 15968
mp 479 1704 15969
intro 15970
dne 15971
mp 15861 1704 15972
intro 15973
gen 15974
mp 482 1704 15975
intro 15976
dne 15977
intro 15978
gen 15979
mp 486 15860 15980
intro 15981
= 5 0
= 224 5375
imp 15984 89
all 15985
imp 15986 89
+ 5380 127
= 112 15988
imp 15989 89
all 15990
imp 15991 89
imp 15992 89
imp 15987 15993
imp 15994 89
imp 5923 6575
imp 15995 15996
= 169 14808
imp 15998 89
all 15999
imp 16000 89
+ 14813 17
= 127 16002
imp 16003 89
all 16004
imp 16005 89
imp 16006 89
imp 16001 16007
imp 16008 89
= 7 14808
imp 16010 89
all 16011
imp 16012 89
+ 14813 5
= 127 16014
imp 16015 89
all 16016
imp 16017 89
imp 16018 89
imp 16013 16019
imp 16020 89
imp 16021 104
imp 16009 16022
all 16023
spec 337 0 15917
spec 16024 17 16025
spec 15997 0 16026
mp 431 16027 1704
mp 356 16028 1704
intro 16029
mp 431 1704 1704
intro 16031
intro 16032
mp 433 1704 16033
intro 16034
dne 16035
mp 431 16030 16036
intro 16037
mp 418 1704 1704
intro 16039
intro 16040
mp 433 1704 16041
intro 16042
dne 16043
mp 418 16038 16044
intro 16045
mp 434 1704 1704
intro 16047
intro 16048
mp 436 1704 16049
intro 16050
dne 16051
mp 434 16046 16052
intro 16053
mp 436 1704 7129
intro 16055
dne 16056
mp 373 16054 16057
intro 16058
mp 437 1704 1704
intro 16060
intro 16061
mp 439 1704 16062
intro 16063
dne 16064
mp 437 16059 16065
intro 16066
mp 439 1704 7145
intro 16068
dne 16069
mp 356 16067 16070
intro 16071
mp 440 16072 1704
mp 3387 1704 16073
intro 16074
gen 16075
mp 442 1704 16076
intro 16077
dne 16078
mp 15983 1704 16079
intro 16080
gen 16081
mp 445 1704 16082
intro 16083
dne 16084
intro 16085
gen 16086
mp 448 15982 16087
intro 16088
+ 990 17
= 16090 225
imp 16091 89
all 16092
imp 16093 89
imp 16094 89
imp 312 16095
imp 16096 89
+ 8842 112
= 16098 567
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
imp 8651 16103
imp 16104 89
+ 8842 5
= 16106 567
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
imp 6320 16111
imp 16112 89
imp 16113 2692
imp 16105 16114
+ 8854 17
= 16116 515
imp 16117 89
all 16118
imp 16119 89
imp 16120 89
imp 8019 16121
imp 16122 89
= 7 8015
imp 16124 89
all 16125
imp 16126 89
+ 8854 5
= 16128 515
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
imp 16127 16133
imp 16134 89
imp 16135 104
imp 16123 16136
all 16137
= 252 655
imp 16139 89
all 16140
imp 16141 89
imp 16142 89
imp 250 16143
imp 16144 89
= 264 655
imp 16146 89
all 16147
imp 16148 89
imp 16149 89
imp 263 16150
imp 16151 89
imp 16152 104
imp 16145 16153
all 16154
all 16155
spec 276 127 1704
spec 16156 278 16157
spec 16138 5 16158
spec 16115 1 16159
imp 6329 16113
+ 8876 5
= 16162 515
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
imp 1037 16167
imp 16168 89
imp 1046 16169
all 16170
= 655 285
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
imp 283 16176
imp 16177 89
= 294 655
imp 16179 89
all 16180
imp 16181 89
imp 16182 89
imp 283 16183
imp 16184 89
imp 16178 16185
all 16186
all 16187
spec 305 127 1704
spec 16188 112 16189
spec 16171 17 16190
spec 16161 5 16191
mp 321 16192 1704
mp 16097 16160 16193
spec 16161 1 16191
mp 333 16195 1704
mp 15552 16194 16196
intro 16197
intro 16198
gen 16199
gen 16200
gen 16201
gen 16202
gen 16203
mp 340 16089 16204
intro 16205
mp 291 1704 15602
intro 16207
dne 16208
mp 283 1704 16209
spec 16092 1 1704
= 15614 1
subst 16212 285 127 8590 15621
mp 295 16211 16213
intro 16214
mp 16094 1704 16215
intro 16216
gen 16217
mp 288 8580 16218
intro 16219
dne 16220
mp 298 16210 16221
intro 16222
intro 16223
gen 16224
gen 16225
gen 16226
gen 16227
mp 306 16206 16228
intro 16229
imp 236 89
all 16231
= 232 15760
= 2790 2100
imp 16234 14218
= 9449 13
= 225 5
imp 16236 16237
all 16238
spec 46 112 1704
spec 16239 17 16240
spec 16235 231 16241
+ 5240 127
= 16243 1
+ 12016 112
+ 5240 112
= 16245 16246
imp 858 2692
imp 121 16248
spec 214 5 1704
spec 16249 1 16250
= 419 226
imp 16252 89
all 16253
imp 16254 89
= 224 568
imp 16256 89
all 16257
imp 16258 89
+ 664 112
= 16260 567
+ 12016 127
= 16262 567
imp 16263 204
imp 16261 16264
imp 16259 16265
= 1429 516
imp 16267 89
all 16268
imp 16269 89
+ 569 127
= 16271 515
* 568 1
+ 16273 225
= 16274 515
imp 16275 204
imp 16272 16276
imp 16270 16277
all 16278
= 2766 725
imp 16280 89
all 16281
imp 16282 89
+ 3042 225
= 16284 655
* 516 1
+ 16286 17
= 16287 655
imp 16288 204
imp 16285 16289
imp 16283 16290
all 16291
all 16292
= 224 599
imp 16294 89
all 16295
imp 16296 89
+ 3687 112
= 16298 558
* 725 1
+ 16300 17
= 16301 558
imp 16302 204
imp 16299 16303
imp 16297 16304
all 16305
all 16306
all 16307
= 232 2514
= 235 2514
imp 16310 204
imp 16309 16311
imp 230 16312
all 16313
all 16314
all 16315
all 16316
spec 244 225 1704
spec 16317 127 16318
spec 16308 17 16319
spec 16293 112 16320
spec 16279 1 16321
spec 16266 5 16322
mp 16255 16323 1704
mp 236 16324 1704
mp 233 16325 1704
mp 108 16251 16326
= 1429 568
imp 16328 89
all 16329
imp 16330 89
= 16243 567
= 16245 567
imp 16333 858
imp 16332 16334
imp 16331 16335
= 2766 516
imp 16337 89
all 16338
imp 16339 89
+ 569 225
= 16341 515
+ 16273 127
= 16343 515
imp 16344 204
imp 16342 16345
imp 16340 16346
all 16347
= 2975 725
imp 16349 89
all 16350
imp 16351 89
+ 3042 567
= 16353 655
imp 16354 16289
imp 16352 16355
all 16356
all 16357
spec 16308 112 16319
spec 16358 17 16359
spec 16348 5 16360
spec 16336 1 16361
mp 230 16362 1704
mp 233 16363 1704
mp 236 16364 1704
mp 204 16327 16365
subst 3412 5 1 16366 2697
subst 3316 1 5 16367 3320
refl 15760
law 16369
subst 16247 5 1 16368 16370
= 1 16260
refl 235
law 16373
subst 16372 235 225 1704 16374
subst 6696 235 15760 16371 16375
subst 16244 225 15760 16376 1704
mp 16233 16242 16377
mp 14015 1704 16378
intro 16379
gen 16380
mp 16232 1704 16381
intro 16382
dne 16383
mp 37 1704 16384
intro 16385
gen 16386
mp 255 1704 16387
intro 16388
dne 16389
intro 16390
mp 268 1704 1704
intro 16392
intro 16393
mp 270 1704 16394
intro 16395
dne 16396
mp 268 16391 16397
intro 16398
mp 270 1704 15837
intro 16400
dne 16401
mp 263 16399 16402
intro 16403
mp 271 16404 1704
intro 16405
mp 256 1704 1704
intro 16407
intro 16408
mp 258 1704 16409
intro 16410
dne 16411
mp 256 16406 16412
intro 16413
mp 250 1704 1704
intro 16415
intro 16416
mp 258 1704 16417
intro 16418
dne 16419
mp 250 16414 16420
intro 16421
mp 259 16422 1704
intro 16423
intro 16424
gen 16425
gen 16426
gen 16427
gen 16428
mp 277 16230 16429
intro 16430
s 16243
+ 16432 1
= 16433 16243
imp 16434 89
all 16435
imp 16436 89
spec 181 232 1704
+ 16260 1
= 16439 16243
imp 16440 89
all 16441
imp 16442 89
= 16433 16260
imp 16444 89
all 16445
imp 16446 89
+ 14885 225
s 16448
+ 16449 1
* 568 17
+ 16451 127
= 16450 16452
imp 16453 89
all 16454
imp 16455 89
+ 16452 1
= 16457 5
imp 16458 89
all 16459
imp 16460 89
= 16450 5
imp 16462 89
all 16463
imp 16464 89
imp 16461 16465
imp 16456 16466
+ 15338 567
s 16468
+ 16469 1
= 16470 17
imp 16471 89
all 16472
imp 16473 89
= 16470 5
imp 16475 89
all 16476
imp 16477 89
imp 108 16478
imp 16474 16479
all 16480
s 232
spec 125 16482 1704
spec 16481 235 16483
spec 16467 232 16484
+ 5240 226
+ 16486 1
= 16487 16260
imp 16488 89
all 16489
imp 16490 89
= 16433 16486
imp 16492 89
all 16493
imp 16494 89
+ 14885 568
= 16450 16496
imp 16497 89
all 16498
imp 16499 89
+ 16496 1
= 16501 5
imp 16502 89
all 16503
imp 16504 89
imp 16505 16465
imp 16500 16506
spec 16481 15796 16483
spec 16507 235 16508
+ 5240 223
+ 16510 1
= 16511 16486
imp 16512 89
all 16513
imp 16514 89
= 16433 16510
imp 16516 89
all 16517
imp 16518 89
+ 14885 226
= 16450 16520
imp 16521 89
all 16522
imp 16523 89
+ 16520 1
= 16525 5
imp 16526 89
all 16527
imp 16528 89
imp 16529 16465
imp 16524 16530
+ 231 246
spec 16481 16532 16483
spec 16531 15796 16533
= 16482 16532
= 16432 1
imp 16536 16465
spec 110 16482 1704
spec 16537 16532 16538
= 1 16510
addS 231 112
law 16541
refl 16532
law 16543
subst 16540 16532 16482 16542 16544
mp 16535 16539 16545
mp 16519 16534 16546
+ 5240 1
= 16548 5240
imp 16549 89
all 16550
imp 16551 89
+ 14885 1
= 16553 14885
imp 16554 89
all 16555
imp 16556 89
+ 14885 5
= 16525 16558
imp 16559 89
all 16560
imp 16561 89
imp 2763 16562
imp 16557 16563
+ 15338 1
= 16565 15338
imp 16566 89
all 16567
imp 16568 89
+ 15338 17
+ 16570 1
+ 15338 5
= 16571 16572
imp 16573 89
all 16574
imp 16575 89
imp 108 16576
imp 16569 16577
all 16578
+ 15388 1
= 16580 112
imp 16581 89
all 16582
imp 16583 89
+ 15388 17
+ 16585 1
= 16586 135
imp 16587 89
all 16588
imp 16589 89
imp 108 16590
imp 16584 16591
all 16592
all 16593
spec 144 231 1704
spec 16594 231 16595
spec 16579 246 16596
spec 16564 223 16597
spec 92 231 1704
mp 16552 16598 16599
mp 230 16600 1704
mp 16515 16547 16601
mp 16495 16509 16602
+ 664 1
= 16604 16260
imp 16605 89
all 16606
imp 16607 89
= 16487 664
imp 16609 89
all 16610
imp 16611 89
= 16501 16451
imp 16613 89
all 16614
imp 16615 89
+ 16451 1
= 16617 5
imp 16618 89
all 16619
imp 16620 89
imp 16621 16505
imp 16616 16622
+ 15338 516
+ 16624 1
= 16625 17
imp 16626 89
all 16627
imp 16628 89
= 16625 5
imp 16630 89
all 16631
imp 16632 89
imp 108 16633
imp 16629 16634
all 16635
spec 125 15796 1704
spec 16636 234 16637
spec 16623 235 16638
* 226 168
+ 16640 1
= 16641 664
imp 16642 89
all 16643
imp 16644 89
= 16487 16640
imp 16646 89
all 16647
imp 16648 89
* 568 246
= 16501 16650
imp 16651 89
all 16652
imp 16653 89
+ 16650 1
= 16655 5
imp 16656 89
all 16657
imp 16658 89
imp 16659 16505
imp 16654 16660
spec 16636 15792 16637
spec 16661 234 16662
= 15796 15792
= 16486 1
imp 16665 16505
spec 110 15796 1704
spec 16666 15792 16667
= 1 16640
mulS 223 5
law 16670
refl 15792
law 16672
subst 16669 15792 15796 16671 16673
mp 16664 16668 16674
mp 16649 16663 16675
= 1429 226
imp 16677 89
all 16678
imp 16679 89
= 2766 568
imp 16681 89
all 16682
imp 16683 89
= 16655 569
imp 16685 89
all 16686
imp 16687 89
imp 7906 16688
imp 16684 16689
= 2975 516
imp 16691 89
all 16692
imp 16693 89
* 516 17
+ 16695 1
= 16696 3042
imp 16697 89
all 16698
imp 16699 89
imp 108 16700
imp 16694 16701
all 16702
+ 725 1
= 16704 112
imp 16705 89
all 16706
imp 16707 89
* 725 17
+ 16709 1
= 16710 148
imp 16711 89
all 16712
imp 16713 89
imp 108 16714
imp 16708 16715
all 16716
all 16717
spec 157 223 1704
spec 16718 223 16719
spec 16703 6 16720
spec 16690 1 16721
spec 92 223 1704
mp 16680 16722 16723
mp 186 16724 1704
mp 16645 16676 16725
mp 16612 16639 16726
= 235 235
spec 16606 17 1704
mp 16728 16729 16374
intro 16730
mp 16608 16727 16731
mp 16491 16603 16732
mp 16447 16485 16733
= 235 232
= 16260 1
imp 16736 16461
spec 110 235 1704
spec 16737 232 16738
= 1 16243
refl 232
law 16741
subst 16740 232 225 1704 16742
subst 16736 225 232 16743 1704
mp 16735 16739 16744
mp 16443 16734 16745
mp 16437 16438 16746
intro 16747
imp 204 89
spec 221 1 1704
spec 220 5 16750
mp 16749 16751 1704
mp 186 16748 16752
intro 16753
dne 16754
intro 16755
intro 16756
intro 16757
gen 16758
gen 16759
gen 16760
gen 16761
gen 16762
gen 16763
mp 245 16431 16764
intro 16765
imp 3316 89
spec 209 5 11118
imp 866 858
spec 206 5 1704
spec 16769 1 16770
mp 200 16771 1704
mp 204 16768 16772
spec 2693 1 2694
subst 3316 1 5 1704 3320
mp 104 16774 16775
mp 108 1704 16776
intro 16777
mp 16767 16773 16778
intro 16779
gen 16780
gen 16781
mp 222 16766 16782
intro 16783
spec 7915 1 7916
spec 10882 5 16785
spec 8286 1 8287
mp 108 16787 1704
mp 187 16788 1704
mp 186 16786 16789
mp 204 16790 1704
mp 7897 7898 16791
intro 16792
dne 16793
intro 16794
intro 16795
gen 16796
gen 16797
mp 215 16784 16798
intro 16799
mp 192 13383 1704
spec 1414 1 1704
+ 223 5
= 16803 1
= 1 133
refl 135
law 16806
subst 16805 135 17 1704 16807
subst 2920 17 135 16808 3225
= 16803 128
+ 51 2100
+ 112 193
+ 127 6
= 1 16813
= 16813 1
+ 112 341
+ 127 1826
= 16817 1
+ 51 3392
= 16819 341
refl 2108
law 16821
subst 16820 113 2100 3394 16822
+ 127 341
+ 51 128
= 16824 16825
spec 9682 51 9683
spec 16826 1 16827
subst 16818 2108 16811 16823 16828
= 16813 128
refl 16812
law 16831
subst 16830 193 341 11888 16832
subst 16815 16816 16811 16829 16833
subst 16814 16812 16811 16834 16832
+ 9423 5
= 16836 1
+ 9423 1
= 16838 16825
spec 1830 112 1831
spec 16839 1 16840
subst 16837 2108 16811 16823 16841
= 16803 13
refl 419
law 16844
subst 16843 246 2064 2819 16845
subst 16804 2107 16811 16842 16846
subst 16804 16811 16812 16835 16847
subst 16810 193 5 12623 16848
subst 16804 135 17 16809 16849
mp 2733 16802 16850
intro 16851
mp 1416 1704 16852
intro 16853
gen 16854
mp 196 16801 16855
intro 16856
dne 16857
mp 2736 1704 16858
intro 16859
= 112 113
= 1 2264
refl 2262
law 16863
subst 16862 2262 17 2268 16864
subst 16861 0 1 13390 16865
subst 6575 25 5 1704 16866
mp 37 1704 16867
intro 16868
dne 16869
mp 2736 1704 16870
intro 16871
mp 192 16860 16872
intro 16873
dne 16874
mp 2736 1704 16875
intro 16876
gen 16877
mp 107 1704 16878
intro 16879
dne 16880
intro 16881
intro 16882
gen 16883
gen 16884
mp 211 16800 16885
intro 16886
imp 186 89
= 8 168
imp 16889 89
all 16890
imp 16891 89
imp 16888 16892
all 16893
imp 206 16894
all 16895
imp 97 89
imp 16897 13418
all 16898
ind 206
mp 97 1704 3444
intro 16901
dne 16902
intro 16903
gen 16904
mp 16899 16900 16905
= 25 246
imp 16907 89
all 16908
imp 16909 89
spec 175 1 1704
spec 174 17 16911
imp 13475 903
spec 16913 1 1704
imp 1079 6588
spec 175 17 1704
spec 16915 1 16916
mp 121 16917 1704
subst 6511 193 5 12623 16918
mp 2736 1704 16919
intro 16920
mp 866 16914 16921
mp 858 16912 16922
subst 13471 193 5 12623 16923
mp 16910 1704 16924
intro 16925
gen 16926
mp 196 16801 16927
intro 16928
dne 16929
mp 16892 1704 16930
intro 16931
spec 97 6 1704
subst 13401 0 1 13390 16933
mp 16892 1704 16934
intro 16935
mp 192 16932 16936
intro 16937
dne 16938
intro 16939
gen 16940
intro 16941
gen 16942
mp 16896 16906 16943
mp 207 16887 16944
intro 16945
= 193 0
imp 16947 89
= 6 193
imp 16949 89
all 16950
imp 16951 89
imp 16948 16952
imp 198 16953
all 16954
= 0 0
imp 16956 89
= 0 193
imp 16958 89
all 16959
imp 16960 89
imp 16957 16961
ind 198
refl 0
law 16964
mp 16956 1704 16965
intro 16966
dne 16967
intro 16968
mp 16962 16963 16969
= 193 193
spec 16950 1 1704
refl 193
law 16973
mp 16971 16972 16974
intro 16975
intro 16976
intro 16977
gen 16978
mp 16955 16970 16979
mp 199 16946 16980
intro 16981
mp 186 16786 1704
spec 110 1 1704
spec 109 5 16984
subst 3412 5 1 1704 2697
mp 3316 16985 16986
mp 204 16983 16987
mp 7897 7898 16988
intro 16989
intro 16990
gen 16991
gen 16992
mp 190 16982 16993
intro 16994
nz 1
law 16996
+ 5 193
= 16998 11846
+ 1 6
= 17000 1941
= 6 0
imp 17001 17002
+ 1 168
= 17004 13
= 168 5
imp 17005 17006
all 17007
spec 46 193 1704
spec 17008 0 17009
spec 17003 5 17010
+ 17 6
= 17012 1
= 1 2262
refl 11846
law 17015
subst 17014 11846 5 11850 17016
subst 11826 5 11846 17017 1704
+ 17 1826
= 17019 1
+ 17 341
= 17021 11835
spec 9525 51 9526
spec 17022 1 17023
subst 17020 1828 11823 11833 17024
= 17012 25
refl 16998
law 17027
subst 17026 193 341 11888 17028
subst 17013 10740 11823 17025 17029
subst 17013 11823 7 11865 17030
subst 17013 7 11846 17018 17031
mp 16999 17011 17032
mp 16947 16997 17033
mp 89 1704 17034
intro 17035
gen 17036
mp 179 1704 17037
intro 17038
dne 17039
intro 17040
gen 17041
mp 182 16995 17042
intro 17043
spec 13757 1 1704
= 3843 193
= 1 135
refl 25
law 17048
subst 17047 25 5 1704 17049
subst 3412 5 25 17050 2697
= 3843 1
+ 51 42
s 25
= 1 3844
= 3844 1
+ 42 51
+ 5 112
+ 17058 51
= 17059 1
+ 1 2055
spec 10741 17 10743
+ 1 2095
+ 5 2097
= 17064 8
refl 17063
law 17066
subst 17065 2095 2055 2103 17067
+ 17058 1
= 17069 9523
spec 22 17 9224
spec 17070 51 17071
subst 17060 17063 17061 17068 17072
subst 17060 17061 17053 17062 17073
s 42
= 1 17059
+ 42 0
s 17077
+ 17058 0
s 17079
= 17080 193
add0 42
law 17082
refl 17078
law 17084
subst 17081 17077 42 17083 17085
addS 42 0
law 17087
subst 17060 17078 17075 17086 17088
refl 17057
law 17090
subst 17076 17057 17075 17089 17091
= 3844 193
spec 2101 1 2102
refl 17054
law 17095
subst 17093 25 42 17094 17096
subst 17056 17075 17057 17092 17097
subst 17056 17057 17053 17074 17098
subst 17055 17054 17053 17099 17096
+ 2064 5
= 17101 1
+ 51 135
= 17103 341
refl 11835
law 17105
subst 17104 25 42 17094 17106
spec 2109 1 2110
subst 17102 11835 17053 17107 17108
= 3843 13
refl 169
law 17111
subst 17110 168 2055 2278 17112
subst 17052 11834 17053 17109 17113
subst 17052 17053 17054 17100 17114
subst 17046 25 5 17051 17115
mp 170 17045 17116
intro 17117
mp 13759 1704 17118
intro 17119
gen 17120
mp 107 1704 17121
intro 17122
dne 17123
intro 17124
gen 17125
gen 17126
mp 176 17044 17127
intro 17128
+ 113 5
= 17130 18
= 9998 113
= 3392 112
imp 17132 17133
= 7323 8
= 7322 5
imp 17135 17136
all 17137
spec 40 113 1704
spec 17138 17 17139
spec 17134 5 17140
+ 3392 17
= 17142 1
+ 1 17058
+ 133 5
= 1 17145
= 17145 1
+ 17 127
+ 17148 5
= 17149 1
+ 5 2100
spec 32 112 9541
+ 17 3392
= 17153 25
refl 9523
law 17155
subst 17154 113 2100 3394 17156
+ 17148 1
+ 17 128
= 17158 17159
spec 9181 112 9182
spec 17160 1 17161
subst 17150 9523 17151 17157 17162
subst 17150 17151 17144 17152 17163
= 17145 13
spec 2791 5 2792
refl 159
law 17167
subst 17165 135 17058 17166 17168
subst 17147 17069 17144 17164 17169
subst 17146 159 17144 17170 17168
+ 2100 5
+ 2823 17
= 17173 1
+ 1 135
+ 5 133
= 17176 8
refl 17175
law 17178
subst 17177 135 17058 17166 17179
= 2824 9691
spec 22 112 9224
spec 17181 5 17182
subst 17174 17175 17144 17180 17183
= 17142 42
refl 17130
law 17186
subst 17185 113 2100 3394 17187
subst 17143 17172 17144 17184 17188
subst 17143 17144 159 17171 17189
subst 17143 159 18 1704 17190
mp 17131 17141 17191
mp 114 3391 17192
intro 17193
mp 132 1704 17194
intro 17195
gen 17196
mp 162 1704 17197
intro 17198
dne 17199
intro 17200
gen 17201
gen 17202
gen 17203
mp 167 17129 17204
intro 17205
* 225 112
+ 17207 1
= 17208 146
imp 17209 89
all 17210
imp 17211 89
* 567 127
+ 17213 1
= 17214 17207
imp 17215 89
all 17216
imp 17217 89
+ 9906 9777
+ 17207 17219
= 17220 146
spec 17216 17219 1704
+ 9931 64
+ 17213 17223
= 17224 10403
= 1 9064
refl 995
law 17227
subst 17226 995 127 1704 17228
subst 8587 127 995 17229 8589
* 9064 5
+ 9931 17231
+ 17213 17232
* 9064 1
= 17233 17234
= 1 3392
refl 113
law 17237
subst 17236 113 17 1704 17238
subst 2920 17 113 17239 3225
= 17233 1
+ 9906 10046
+ 9105 17242
+ 64 17243
* 995 113
* 9064 3392
= 1 17246
= 17246 1
+ 5 225
* 17249 2100
+ 17 567
* 17251 2823
= 17252 1
+ 64 9906
+ 9105 10046
+ 17254 17255
+ 9930 9931
* 127 567
+ 9124 17258
+ 17257 17259
= 17260 1
+ 9906 17255
+ 64 17262
+ 9931 17259
+ 9930 17264
= 17265 9949
+ 9931 9151
+ 9124 11273
= 17267 17268
spec 12294 9105 12295
spec 17269 10046 17270
refl 17263
law 17272
subst 17266 17262 17243 17271 17273
+ 17257 1
+ 9930 11273
= 17275 17276
spec 10066 9906 10067
spec 17277 17255 17278
subst 17261 17263 17244 17274 17279
* 5 2100
* 225 2100
+ 17281 17282
* 17 2823
* 567 2823
+ 17284 17285
= 17286 1
+ 17254 17282
+ 17257 17285
= 17289 17275
= 17285 1
+ 9439 17207
+ 9750 17213
= 17293 1
+ 9105 17207
+ 9124 17213
= 17296 9151
spec 9757 112 9758
refl 17295
law 17299
subst 17297 17207 10046 17298 17300
+ 1 17213
= 17293 17302
refl 17292
law 17304
subst 17303 9439 9105 9759 17305
subst 17294 17295 17255 17301 17306
* 567 8
+ 9750 9756
= 17308 17309
* 515 8
* 515 5
+ 17312 12438
= 17311 17313
all 17314
spec 74 225 1704
spec 17315 1 17316
spec 17310 112 17317
subst 17291 17292 17255 17307 17318
refl 17288
law 17320
subst 17290 17282 17255 17319 17321
+ 1 17285
= 17286 17323
= 17284 1
+ 59 9906
+ 69 9931
= 17327 12131
refl 17326
law 17329
subst 17328 59 64 11329 17330
spec 9291 1 9292
spec 72 112 17332
subst 17325 17326 17254 17331 17333
refl 17283
law 17335
subst 17324 17281 17254 17334 17336
subst 17287 17288 17256 17322 17337
* 17251 1
+ 70 9756
= 17339 17340
* 135 1
+ 832 59
= 17342 17343
all 17344
spec 80 5 1704
spec 17345 225 17346
spec 17341 2100 17347
subst 17253 17283 17256 17338 17348
subst 17253 17256 17244 17280 17349
* 17249 113
* 17251 3392
= 17352 17339
refl 17351
law 17354
subst 17353 113 2100 3394 17355
* 1 3392
= 17246 17357
spec 9385 5 9386
refl 17245
law 17360
subst 17358 995 17249 17359 17361
subst 17248 17351 17250 17356 17362
subst 17248 17250 17244 17350 17363
subst 17247 17245 17244 17364 17361
+ 9105 9906
+ 64 17366
+ 10046 17367
+ 9124 9931
+ 9930 17369
+ 17258 17370
= 17371 1
+ 10046 17366
+ 64 17373
+ 17258 17369
+ 9930 17375
= 17376 9949
= 17375 1
+ 10046 9906
+ 9105 17379
+ 17258 9931
+ 9124 17381
= 17382 9151
+ 17258 1
+ 1 17258
= 17384 17385
spec 15 10046 1704
spec 17386 9906 17387
refl 17380
law 17389
subst 17383 17379 17242 17388 17390
+ 17258 9151
+ 9124 17384
= 17392 17393
* 225 515
+ 17395 8
+ 17395 1
+ 5 17397
= 17396 17398
all 17399
spec 34 10046 1704
spec 17400 9105 17401
spec 17394 9906 17402
subst 17378 17380 17243 17391 17403
refl 17374
law 17405
subst 17377 17373 17243 17404 17406
+ 17258 9949
+ 9930 17384
= 17408 17409
spec 17400 64 17401
spec 17410 17366 17411
subst 17372 17374 17244 17407 17412
* 995 1
+ 9906 17414
+ 10046 17415
+ 17258 17232
= 17417 17384
= 17232 1
+ 64 9105
+ 9906 17420
+ 9930 9124
+ 9931 17422
= 17423 1
+ 9906 9105
+ 64 17425
+ 9931 9124
+ 9930 17427
= 17428 9949
spec 12132 9105 12133
refl 17426
law 17431
subst 17429 17425 17366 17430 17432
+ 9931 9949
= 17434 17276
spec 12294 64 12295
spec 17435 9105 17436
subst 17424 17426 17367 17433 17437
= 17232 11273
= 17231 1
* 17249 1
* 17251 5
= 17442 1
+ 59 9439
+ 69 9750
= 17445 1
+ 64 9439
+ 9930 9750
= 17448 9949
refl 17447
law 17450
subst 17449 9439 9105 9759 17451
= 17445 9763
refl 17444
law 17454
subst 17453 59 64 11329 17455
subst 17446 17447 17420 17452 17456
spec 17341 1 17347
subst 17443 17444 17420 17457 17458
= 17231 64
refl 17414
law 17461
subst 17460 995 17249 17359 17462
subst 17440 17441 17420 17459 17463
refl 17415
law 17465
subst 17439 17414 17420 17464 17466
subst 17419 17421 17367 17438 17467
refl 17416
law 17469
subst 17418 17415 17367 17468 17470
+ 1 17232
= 17233 17472
+ 17207 17415
refl 17474
law 17475
subst 17473 17207 10046 17298 17476
subst 17241 17416 17368 17471 17477
subst 17241 17368 17244 17413 17478
subst 17241 17244 17245 17365 17479
subst 17235 113 17 17240 17480
subst 17225 995 127 17230 17481
mp 17221 17222 17482
intro 17483
mp 17218 1704 17484
intro 17485
gen 17486
mp 116 1704 17487
intro 17488
dne 17489
mp 17212 1704 17490
intro 17491
gen 17492
mp 131 1704 17493
intro 17494
dne 17495
intro 17496
intro 17497
gen 17498
gen 17499
gen 17500
gen 17501
mp 158 17206 17502
intro 17503
+ 3810 1
= 17505 133
imp 17506 89
all 17507
imp 17508 89
+ 3829 1
= 17510 3810
imp 17511 89
all 17512
imp 17513 89
+ 3810 8
= 17515 133
spec 17512 8 1704
+ 3829 18
= 17518 2100
+ 9064 1
= 17518 17520
= 17518 1
+ 5 5051
+ 1 17523
+ 995 113
+ 9064 3392
= 1 17526
= 17526 1
+ 17249 2100
+ 17251 2823
= 17530 1
+ 1 5051
+ 5 17532
spec 32 5051 9541
+ 225 2100
+ 5 17535
+ 567 2823
+ 17 17537
= 17538 25
= 17537 1
+ 1 3810
+ 5 3829
= 17542 8
spec 9385 112 9386
refl 17541
law 17545
subst 17543 3810 5051 17544 17546
+ 567 8
+ 5 7381
= 17548 17549
+ 515 8
+ 5 7396
= 17551 17552
all 17553
spec 34 225 1704
spec 17554 1 17555
spec 17550 112 17556
subst 17540 17541 17532 17547 17557
refl 17536
law 17559
subst 17539 17535 17532 17558 17560
+ 17251 1
+ 17 7381
= 17562 17563
spec 9181 225 9182
spec 17564 2100 17565
subst 17531 17536 17533 17561 17566
subst 17531 17533 17524 17534 17567
+ 17249 113
+ 17251 3392
= 17570 17562
refl 17569
law 17572
subst 17571 113 2100 3394 17573
+ 1 3392
= 17526 17575
refl 17525
law 17577
subst 17576 995 17249 17359 17578
subst 17528 17569 17529 17574 17579
subst 17528 17529 17524 17568 17580
subst 17527 17525 17524 17581 17578
+ 5051 13
+ 127 567
+ 17584 6623
= 17585 1
+ 1 17249
+ 112 17587
+ 5 17251
+ 127 17589
= 17590 1
+ 112 17249
+ 1 17592
+ 127 17251
+ 5 17594
= 17595 8
+ 127 25
= 17597 17159
spec 9682 5 9683
spec 17598 225 17599
refl 17593
law 17601
subst 17596 17592 17523 17600 17602
spec 9692 17249 9693
subst 17591 17593 17524 17603 17604
+ 225 13
+ 112 17606
+ 567 6623
+ 127 17608
= 17609 128
= 17608 1
+ 1 995
+ 5 9064
= 17613 8
refl 17612
law 17615
subst 17614 995 17249 17359 17616
spec 17550 5 17556
subst 17611 17612 17587 17617 17618
refl 17607
law 17620
subst 17610 17606 17587 17619 17621
+ 17584 1
+ 127 7381
= 17623 17624
+ 995 1
= 17626 9679
all 17627
spec 23 112 1704
spec 17628 225 17629
spec 17625 13 17630
subst 17586 17607 17588 17622 17631
subst 17586 17588 17524 17605 17632
+ 5051 8
+ 17584 18
= 17635 17623
refl 17634
law 17637
subst 17636 8 13 9483 17638
+ 1 18
= 17518 17640
refl 17515
law 17642
subst 17641 3810 5051 17544 17643
subst 17522 17634 17583 17639 17644
subst 17522 17583 17524 17633 17645
subst 17522 17524 17525 17582 17646
subst 17521 113 17 17240 17647
subst 17519 995 127 17230 17648
mp 17516 17517 17649
intro 17650
mp 17514 1704 17651
intro 17652
gen 17653
mp 116 1704 17654
intro 17655
dne 17656
mp 17509 1704 17657
intro 17658
gen 17659
mp 131 1704 17660
intro 17661
dne 17662
intro 17663
intro 17664
gen 17665
gen 17666
gen 17667
gen 17668
mp 145 17504 17669
intro 17670
= 9690 17
spec 13669 8 1704
+ 225 18
= 17674 1
= 17674 13
= 1 7322
subst 17677 3392 112 1704 7457
subst 11074 112 3392 17678 14457
+ 1 2823
+ 7322 5
= 1 17681
= 17681 1
+ 2833 5
= 17684 1
+ 5 2790
spec 32 127 9541
+ 17 995
= 17688 25
spec 9450 1 9451
refl 9691
law 17691
subst 17689 128 2790 17690 17692
+ 17 2866
= 2838 17694
spec 9181 127 9182
spec 17695 1 17696
subst 17685 9691 17686 17693 17697
subst 17685 17686 17680 17687 17698
= 17681 13
spec 9450 5 9451
refl 9998
law 17702
subst 17700 3392 2823 17701 17703
subst 17683 2824 17680 17699 17704
subst 17682 9998 17680 17705 17703
+ 127 13
+ 225 6623
= 17708 1
+ 5 7322
= 17710 8
refl 17575
law 17712
subst 17711 3392 2823 17701 17713
all 17550
spec 34 127 1704
spec 17715 1 17716
spec 9681 5 17717
subst 17709 17575 17680 17714 17718
= 17674 2866
refl 9690
law 17721
subst 17720 8 13 9483 17722
subst 17675 17707 17680 17719 17723
subst 17675 17680 9998 17706 17724
subst 17676 3392 112 17679 17725
subst 17675 113 17 17240 17726
mp 17672 17673 17727
intro 17728
mp 13671 1704 17729
intro 17730
gen 17731
mp 116 1704 17732
intro 17733
dne 17734
mp 8733 1704 17735
intro 17736
gen 17737
mp 116 1704 17738
intro 17739
dne 17740
intro 17741
intro 17742
gen 17743
gen 17744
gen 17745
mp 126 17671 17746
intro 17747
= 11846 1
spec 106 0 1704
= 2262 1
subst 17751 5 1 1704 11850
mp 17749 17750 17752
intro 17753
intro 17754
gen 17755
gen 17756
mp 111 17748 17757
intro 17758
= 4876 193
spec 100 51 1704
= 1 6
subst 17762 193 341 11888 16974
subst 11874 341 193 17763 11872
mp 17760 17761 17764
intro 17765
gen 17766
mp 103 17759 17767
intro 17768
spec 95 1 1704
spec 3 1 1704
mp 3 17770 17771
intro 17772
gen 17773
mp 98 17769 17774
intro 17775
= 1941 1
spec 90 0 1704
mp 17777 17778 11878
intro 17779
gen 17780
mp 93 17776 17781
intro 17782
* 69 193
* 5 193
* 17 17785
= 17784 17786
imp 84 17787
all 17788
* 59 0
* 1 0
* 5 17791
= 17790 17792
ind 84
* 69 0
= 17795 1
* 5 0
* 17 0
= 17798 70
= 1 17797
mul0 1
law 17801
refl 17791
law 17803
subst 17800 17791 0 17802 17804
refl 17797
law 17806
subst 17799 0 17791 17805 17807
= 1 17798
mul0 5
law 17810
subst 17809 17797 0 17811 17807
subst 13384 17797 17792 17808 17812
mul0 59
law 17814
subst 17796 0 17792 17813 17815
mp 17793 17794 17816
* 888 6
= 17818 1
+ 82 69
* 888 5
+ 17821 888
= 17822 1
+ 83 69
+ 12545 888
= 17825 1
+ 59 5
* 17 17827
+ 69 17
* 112 17829
= 17830 832
* 17 6
= 1 17832
mulS 5 1
law 17834
refl 17785
law 17836
subst 17833 17785 17827 17835 17837
refl 17828
law 17839
subst 17831 17827 17785 17838 17840
= 1 17830
+ 69 1
* 112 17843
+ 12545 832
= 17844 17845
spec 10133 59 10134
spec 17846 5 17847
subst 17842 17828 17824 17848 17840
subst 17826 17828 17786 17841 17849
= 17822 11628
refl 17820
law 17852
subst 17851 82 83 1704 17853
subst 17823 17824 17786 17850 17854
mulS 69 1
law 17856
subst 17819 17820 17786 17855 17857
intro 17858
gen 17859
mp 17789 17817 17860
gen 17861
gen 17862
mp 87 17783 17863
intro 17864
* 6603 5
= 17866 1
* 1 18
* 5 6603
= 17869 1
+ 11241 64
+ 9906 9930
= 17872 1
+ 70 64
+ 148 9930
+ 148 1
= 17875 17876
spec 66 1 1704
spec 65 5 17878
refl 17874
law 17880
subst 17877 64 59 17879 17881
+ 1 9930
= 17872 17883
spec 65 17 17878
refl 17871
law 17886
subst 17884 11241 70 17885 17887
subst 17873 17874 77 17882 17888
* 5 113
+ 9906 59
= 17890 17891
spec 73 17 9328
spec 17892 5 17893
subst 17870 17871 77 17889 17894
* 6603 1
* 1 6603
= 17896 17897
spec 66 18 1704
spec 17898 1 17899
subst 17867 17868 77 17895 17900
gen 17901
gen 17902
gen 17903
mp 81 17865 17904
intro 17905
* 17 16998
* 17 193
+ 69 17908
= 17907 17909
imp 72 17910
all 17911
* 5 1941
+ 59 17797
= 17913 17914
ind 72
* 17 11846
= 17917 1
= 69 1
+ 59 0
+ 69 0
= 17921 17843
refl 17920
law 17923
subst 17922 0 17797 17812 17924
= 1 17921
add0 59
law 17927
subst 17926 17920 59 17928 17924
subst 17919 17920 17914 17925 17929
= 17917 70
refl 17913
law 17932
subst 17931 1941 1 11878 17933
subst 17918 59 17914 17930 17934
mp 17915 17916 17935
* 112 17012
= 17937 1
* 17 9
* 112 395
= 17940 1
+ 68 17
* 112 18
+ 17943 112
= 17944 1
+ 71 17
+ 888 148
+ 17947 112
= 17948 1
+ 70 17
+ 69 17950
+ 148 112
+ 888 17952
+ 888 1
= 17953 17954
* 112 6
= 1 17956
mulS 17 1
law 17958
refl 17908
law 17960
subst 17957 17908 17950 17959 17961
refl 17951
law 17963
subst 17955 17950 17908 17962 17964
+ 17947 1
+ 888 17876
= 17966 17967
+ 9901 5
+ 17969 1
+ 9901 8
= 17970 17971
all 17972
spec 23 69 1704
spec 17973 70 17974
spec 17968 17 17975
subst 17949 17951 17909 17965 17976
= 17944 2100
refl 17942
law 17979
subst 17978 68 71 1704 17980
subst 17945 17946 17909 17977 17981
mulS 17 8
law 17983
subst 17941 17942 17909 17982 17984
= 17937 832
addS 5 1
law 17987
refl 17907
law 17989
subst 17986 16998 9 17988 17990
subst 17938 17939 17909 17985 17991
intro 17992
gen 17993
mp 17912 17936 17994
gen 17995
gen 17996
mp 75 17906 17997
intro 17998
= 17785 15539
imp 65 18000
all 18001
= 17791 48
ind 65
= 17797 1
* 0 5
= 1 18006
spec 49 1 1704
refl 48
law 18009
subst 18007 48 0 18008 18010
subst 18005 0 48 18011 17802
mp 18003 18004 18012
= 17832 1
= 17829 1
+ 64 5
* 6 17
= 1 18017
spec 62 1 1704
spec 61 5 18019
refl 15539
law 18021
subst 18018 15539 18016 18020 18022
= 17829 42
refl 17827
law 18025
subst 18024 59 64 1704 18026
subst 18015 18016 15539 18023 18027
subst 18014 17827 15539 18028 17835
intro 18029
gen 18030
mp 18002 18013 18031
gen 18032
mp 67 17999 18033
intro 18034
* 6 193
+ 17785 193
= 18036 18037
imp 61 18038
all 18039
+ 17791 0
= 15679 18041
ind 61
= 15683 1
+ 17797 0
= 1 18045
add0 17791
law 18047
refl 18041
law 18049
subst 18046 18041 17791 18048 18050
subst 13384 17791 18041 18051 17805
subst 18044 0 18041 18052 15687
mp 18042 18043 18053
* 168 6
= 18055 1
+ 12096 168
= 18057 1
+ 60 6
+ 69 5
+ 18060 168
= 18061 1
+ 60 5
s 18063
+ 18060 17
s 18065
= 18066 1
+ 17827 1
s 18068
+ 17829 5
s 18070
= 18071 1
+ 17827 193
+ 17829 6
= 18074 17000
refl 18073
law 18076
subst 18075 17827 17785 17838 18077
= 1 18074
addS 17827 1
law 18080
subst 18079 18073 18069 18081 18077
subst 18072 18073 18037 18078 18082
= 18066 193
+ 18060 1
+ 17843 5
= 18085 18086
+ 978 1
+ 17954 5
= 18088 18089
all 18090
spec 29 59 1704
spec 18091 1 18092
spec 18087 5 18093
refl 18064
law 18095
subst 18084 18063 18068 18094 18096
subst 18067 18069 18037 18083 18097
addS 60 5
law 18099
subst 18062 18064 18037 18098 18100
= 18057 17004
subst 18102 58 60 1704 15808
subst 18058 18059 18037 18101 18103
mulS 6 1
law 18105
subst 18056 15806 18037 18104 18106
intro 18107
gen 18108
mp 18040 18054 18109
gen 18110
mp 63 18035 18111
intro 18112
* 51 193
= 18114 193
imp 56 18115
all 18116
* 51 0
= 18118 0
ind 56
mul0 51
law 18121
mp 18119 18120 18122
* 51 6
= 18124 1
+ 55 51
+ 342 51
= 18127 1
+ 55 0
s 18129
+ 342 0
s 18131
= 18132 1
s 55
= 343 193
refl 18134
law 18136
subst 18135 55 1 1704 18137
= 18132 193
add0 55
law 18140
refl 18130
law 18142
subst 18139 18129 55 18141 18143
subst 18133 18134 193 18138 18144
addS 55 0
law 18146
subst 18128 18130 193 18145 18147
mulS 51 1
law 18149
subst 18125 18126 193 18148 18150
intro 18151
gen 18152
mp 18117 18123 18153
mp 57 18113 18154
intro 18155
= 9274 1
+ 17791 1
+ 17797 5
= 18159 1
= 18159 13
refl 18158
law 18162
subst 18161 17791 0 17802 18163
subst 18160 2 1 17771 18164
mulS 1 0
law 18166
subst 18157 18158 1 18165 18167
gen 18168
mp 54 18156 18169
intro 18170
* 0 193
= 18172 0
imp 49 18173
all 18174
* 0 0
= 18176 0
ind 49
mul0 0
law 18179
mp 18177 18178 18180
* 0 6
= 18182 1
+ 48 0
+ 18006 0
= 18185 1
add0 48
law 18187
subst 18186 48 0 1704 18188
mulS 0 1
law 18190
subst 18183 18184 0 18189 18191
intro 18192
gen 18193
mp 18175 18181 18194
mp 50 18171 18195
intro 18196
= 113 25
imp 18198 14015
= 128 8
= 127 5
imp 18200 18201
all 18202
spec 40 17 1704
spec 18203 5 18204
spec 18199 1 18205
= 135 1
= 17058 1
spec 14 5 11871
subst 18208 13 8 18209 1704
subst 18207 42 8 18210 17094
mp 36 18206 18211
intro 18212
gen 18213
gen 18214
gen 18215
mp 47 18197 18216
intro 18217
+ 17 193
= 18219 16998
imp 18220 37
imp 38 18221
all 18222
= 11846 1941
imp 18224 104
ind 38
subst 17751 1941 1 11878 1704
subst 2692 11846 1 18227 17017
intro 18228
mp 18225 18226 18229
= 17054 9
inj 25 8
law 18232
+ 112 6
= 18234 1
subst 18235 16998 9 17988 1704
= 1 18234
addS 17 1
law 18238
refl 18219
law 18240
subst 18237 18219 17054 18239 18241
subst 17056 18219 9 18236 18242
mp 18231 18233 18243
mp 36 1704 18244
intro 18245
intro 18246
gen 18247
mp 18223 18230 18248
gen 18249
gen 18250
mp 41 18218 18251
intro 18252
+ 112 18
= 18254 1
+ 6603 5
= 18256 1
+ 6623 1
+ 17 112
+ 18259 1
= 18260 9976
spec 9181 17 9182
spec 18261 1 18262
= 18256 13
spec 2101 5 2102
refl 19
law 18266
subst 18264 18 6623 18265 18267
subst 18257 18258 31 18263 18268
= 1 18256
+ 6603 1
= 18271 9975
spec 10000 5 10001
spec 18272 1 18273
subst 18270 19 20 18274 18267
subst 18255 19 31 18269 18275
gen 18276
gen 18277
gen 18278
mp 35 18253 18279
intro 18280
+ 17 13
+ 135 17
= 1 18283
spec 10000 1 10001
spec 9180 5 18285
refl 26
law 18287
subst 18284 26 18282 18286 18288
= 18254 113
refl 20
law 18291
subst 18290 8 13 9483 18292
subst 18255 18282 26 18289 18293
subst 18257 20 26 18294 18274
gen 18295
gen 18296
gen 18297
mp 30 18281 18298
intro 18299
+ 18 193
+ 17 16998
= 18301 18302
imp 21 18303
all 18304
+ 8 0
+ 5 1941
= 18306 18307
ind 21
+ 18 0
= 18310 1
= 18 25
= 1 11846
refl 1941
law 18314
subst 18313 1941 1 11878 18315
subst 18312 1 1941 18316 14528
add0 8
law 18318
subst 18311 8 18307 18317 18319
mp 18308 18309 18320
+ 6603 6
= 18322 1
s 19
s 18256
= 18325 1
s 20
s 18254
= 18328 1
+ 17 9
+ 112 395
= 18331 113
= 1 17012
subst 18333 16998 9 17988 17028
refl 18330
law 18335
subst 18332 9 16998 18334 18336
= 1 18331
addS 17 8
law 18339
subst 18338 18330 18327 18340 18336
subst 18329 18330 18302 18337 18341
= 18325 193
refl 18324
law 18344
subst 18343 19 20 1704 18345
subst 18326 18327 18302 18342 18346
addS 18 1
law 18348
subst 18323 18324 18302 18347 18349
intro 18350
gen 18351
mp 18305 18321 18352
gen 18353
gen 18354
mp 24 18300 18355
intro 18356
= 16998 11818
imp 14 18358
all 18359
= 1941 2
ind 14
+ 0 5
= 1 18363
refl 2
law 18365
subst 18364 2 1 17771 18366
subst 17749 1 2 18367 11878
mp 18361 18362 18368
= 395 1
s 13
= 1 11821
spec 11 1 1704
spec 10 5 18373
subst 18372 11818 18371 18374 11890
= 395 193
refl 9
law 18377
subst 18376 8 13 1704 18378
subst 18370 18371 11818 18375 18379
subst 17013 9 11818 18380 17988
intro 18381
gen 18382
mp 18360 18369 18383
gen 18384
mp 16 18357 18385
intro 18386
+ 6 193
s 16998
= 18388 18389
imp 10 18390
all 18391
+ 193 0
= 18393 11875
ind 10
+ 6 0
= 18396 1
subst 16949 1 1941 18316 16974
add0 193
law 18399
subst 18397 193 11875 18398 18400
mp 18394 18395 18401
+ 168 6
= 18403 1
s 7
s 11824
= 18406 1
s 9
s 395
= 18409 193
refl 18408
law 18411
subst 18410 9 16998 18334 18412
= 18406 193
refl 18405
law 18415
subst 18414 7 9 1704 18416
subst 18407 18408 18389 18413 18417
addS 6 1
law 18419
subst 18404 18405 18389 18418 18420
intro 18421
gen 18422
mp 18392 18402 18423
gen 18424
mp 12 18387 18425
intro 18426
+ 0 193
= 18428 193
imp 3 18429
all 18430
+ 0 0
= 18432 0
ind 3
add0 0
law 18435
mp 18433 18434 18436
+ 0 6
= 18438 1
s 2
s 18363
= 18441 193
refl 18440
law 18443
subst 18442 2 1 1704 18444
addS 0 1
law 18446
subst 18439 18440 193 18445 18447
intro 18448
gen 18449
mp 18431 18437 18450
mp 4 18427 18451"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 4
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 4 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 2 result10
    (link Peanis.Theory.pa target part10.rest 4 result11
    (link Peanis.Theory.pa target part11.rest 6 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n0)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n0)) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n0) + n2) = n1) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n0))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n0)) * n3))) + n1))))))))) → (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n0) + n2) = n1))))) :=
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
