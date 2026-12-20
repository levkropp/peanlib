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
= 42 45
imp 46 8
all 47
imp 48 8
s 12
+ 50 2
v n4
* 40 52
s 53
= 51 54
imp 55 8
all 56
imp 57 8
v n5
* 2 54
+ 60 12
= 59 61
imp 62 8
all 63
imp 64 8
imp 65 8
imp 58 66
imp 67 8
s 4
+ 69 2
* 41 52
s 71
= 70 72
imp 73 8
all 74
imp 75 8
* 2 72
+ 77 4
= 59 78
imp 79 8
all 80
imp 81 8
imp 82 8
imp 76 83
imp 84 8
+ 12 4
s 86
+ 87 2
s 41
* 89 52
s 90
= 88 91
imp 92 8
all 93
imp 94 8
* 2 91
+ 96 86
= 59 97
imp 98 8
all 99
imp 100 8
imp 101 8
imp 95 102
imp 103 8
imp 85 104
imp 68 105
imp 49 106
all 107
all 108
all 109
s 45
+ 111 2
* 111 4
s 113
= 112 114
imp 115 8
all 116
imp 117 8
* 2 114
+ 119 45
= 12 120
imp 121 8
all 122
imp 123 8
imp 124 8
imp 118 125
imp 126 8
imp 127 8
imp 110 128
imp 129 8
imp 130 8
imp 38 131
imp 132 8
imp 133 8
imp 21 134
imp 135 8
imp 136 8
all 137
imp 138 8
imp 139 8
all 140
imp 141 8"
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
* 51 5
s 222
= 216 223
imp 224 89
all 225
imp 226 89
* 1 223
+ 228 0
= 17 229
imp 230 89
all 231
imp 232 89
imp 233 89
imp 227 234
imp 235 89
s 51
+ 237 1
* 237 5
s 239
= 238 240
imp 241 89
all 242
imp 243 89
* 1 240
+ 245 51
= 17 246
imp 247 89
all 248
imp 249 89
imp 250 89
imp 244 251
imp 252 89
s 112
s 254
+ 255 1
= 256 51
imp 257 89
all 258
imp 259 89
* 254 127
s 261
= 169 262
imp 263 89
all 264
imp 265 89
v n5
* 1 262
+ 268 17
= 267 269
imp 270 89
all 271
imp 272 89
imp 273 89
imp 266 274
imp 275 89
* 255 127
s 277
= 7 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 5
= 267 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
s 18
+ 292 1
s 255
* 294 127
s 295
= 293 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 18
= 267 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
imp 291 309
imp 276 310
imp 260 311
all 312
all 313
all 314
imp 253 89
imp 315 316
imp 317 89
imp 318 89
imp 253 319
imp 320 89
imp 321 89
imp 236 322
imp 323 89
imp 324 89
all 325
imp 326 89
imp 327 89
all 328
imp 329 89
= 7 254
imp 331 89
all 332
imp 333 89
* 254 1
+ 335 5
= 336 17
imp 337 89
all 338
imp 339 89
imp 340 89
imp 334 341
imp 342 89
imp 343 89
all 344
imp 345 89
all 346
all 347
* 168 112
s 349
= 7 350
imp 351 89
all 352
imp 353 89
* 350 1
+ 355 5
= 356 127
imp 357 89
all 358
imp 359 89
imp 360 89
imp 354 361
imp 362 89
* 1 350
+ 364 5
= 127 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 354 370
imp 371 89
imp 363 372
all 373
all 374
all 375
all 376
imp 372 89
all 378
imp 379 89
all 380
all 381
all 382
= 216 17
imp 384 89
all 385
imp 386 89
= 216 5
imp 388 89
all 389
imp 390 89
= 216 69
imp 392 89
all 393
imp 394 89
imp 391 395
imp 387 396
all 397
all 398
* 112 1
= 400 17
imp 401 89
all 402
imp 403 89
= 400 69
imp 405 89
all 406
imp 407 89
imp 404 408
all 409
all 410
all 411
imp 173 108
all 413
all 414
= 25 69
imp 416 89
all 417
imp 418 89
imp 391 419
all 420
all 421
= 8 112
imp 423 89
all 424
imp 425 89
= 59 17
imp 427 89
all 428
imp 429 89
imp 426 430
imp 391 431
all 432
imp 121 89
imp 433 434
imp 435 89
imp 436 89
imp 391 437
imp 438 89
imp 439 89
all 440
imp 441 89
all 442
all 443
imp 391 197
all 445
* 5 5
* 5 447
s 448
= 58 449
imp 450 89
all 451
imp 452 89
imp 391 453
all 454
* 112 17
* 456 59
* 148 70
= 457 458
all 459
all 460
all 461
all 462
= 216 127
imp 464 89
all 465
imp 466 89
= 8 127
imp 468 89
all 469
imp 470 89
= 59 267
imp 472 89
all 473
imp 474 89
imp 471 475
imp 391 476
all 477
= 25 112
imp 479 89
all 480
imp 481 89
= 7 17
imp 483 89
all 484
imp 485 89
* 168 267
s 487
* 488 5
* 254 267
s 490
* 491 1
s 492
= 489 493
imp 494 89
all 495
imp 496 89
imp 497 89
all 498
imp 499 89
imp 486 500
imp 482 501
imp 478 502
imp 467 503
all 504
all 505
all 506
all 507
s 70
* 5 509
+ 510 1
* 17 511
s 512
s 69
* 514 509
= 513 515
all 516
all 517
all 518
= 59 112
imp 520 89
all 521
imp 522 89
imp 204 523
imp 391 524
all 525
= 7 112
imp 527 89
all 528
imp 529 89
* 6 127
s 531
* 532 1
* 262 17
s 534
= 533 535
imp 536 89
all 537
imp 538 89
imp 530 539
all 540
imp 541 89
all 542
imp 543 89
imp 526 544
imp 387 545
all 546
all 547
s 335
+ 456 5
* 549 550
+ 17 551
* 1 550
+ 553 17
* 554 254
+ 555 5
= 552 556
all 557
all 558
all 559
all 560
* 262 1
= 562 5
imp 563 89
all 564
imp 565 89
+ 267 5
= 567 269
imp 568 89
all 569
imp 570 89
imp 571 89
imp 266 572
imp 573 89
imp 566 574
imp 276 575
all 576
all 577
all 578
all 579
all 580
= 216 112
imp 582 89
all 583
imp 584 89
= 59 127
imp 586 89
all 587
imp 588 89
imp 426 589
imp 391 590
all 591
= 5 269
imp 593 89
all 594
imp 595 89
imp 596 89
imp 266 597
imp 598 89
= 169 267
imp 600 89
all 601
imp 602 89
v n6
* 168 604
s 605
= 7 606
imp 607 89
all 608
imp 609 89
v n7
* 1 606
+ 612 5
= 611 613
imp 614 89
all 615
imp 616 89
imp 617 89
imp 610 618
imp 619 89
= 112 613
imp 621 89
all 622
imp 623 89
imp 624 89
imp 610 625
imp 626 89
imp 620 627
imp 603 628
all 629
all 630
imp 631 89
imp 599 632
imp 633 89
imp 634 89
all 635
imp 636 89
imp 426 637
imp 592 638
imp 585 639
all 640
all 641
all 642
all 643
imp 372 471
all 645
all 646
all 647
all 648
imp 200 486
all 650
all 651
s 127
+ 653 1
s 267
= 654 655
imp 656 89
all 657
imp 658 89
* 653 5
+ 660 112
= 661 267
* 653 1
+ 663 17
= 664 267
imp 665 204
imp 662 666
imp 659 667
all 668
all 669
all 670
all 671
all 672
all 673
= 169 254
imp 675 89
all 676
imp 677 89
+ 335 17
= 679 127
imp 680 89
all 681
imp 682 89
imp 683 89
imp 678 684
imp 685 89
= 336 127
imp 687 89
all 688
imp 689 89
imp 690 89
imp 334 691
imp 692 89
imp 693 104
imp 686 694
all 695
all 696
all 697
all 698
imp 372 363
all 700
all 701
all 702
all 703
= 7 262
imp 705 89
all 706
imp 707 89
+ 268 5
= 267 709
imp 710 89
all 711
imp 712 89
imp 713 89
imp 708 714
imp 715 89
imp 716 104
imp 276 717
all 718
all 719
all 720
all 721
all 722
= 128 5
imp 724 89
all 725
imp 726 89
* 168 127
s 728
= 7 729
imp 730 89
all 731
imp 732 89
* 1 729
+ 734 5
= 112 735
imp 736 89
all 737
imp 738 89
imp 739 89
imp 733 740
imp 741 89
imp 620 742
imp 603 743
all 744
all 745
imp 746 89
all 747
imp 748 89
imp 727 749
imp 433 750
imp 391 751
all 752
all 753
all 754
all 755
+ 254 1
s 660
= 757 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 112
= 17 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
= 169 604
imp 772 89
all 773
imp 774 89
* 168 611
s 776
= 7 777
imp 778 89
all 779
imp 780 89
v n8
* 1 777
+ 783 5
= 782 784
imp 785 89
all 786
imp 787 89
imp 788 89
imp 781 789
imp 790 89
imp 791 372
imp 775 792
all 793
all 794
imp 795 89
imp 771 796
imp 797 89
imp 798 89
all 799
imp 800 89
imp 801 89
all 802
imp 803 89
all 804
all 805
all 806
all 807
* 168 782
s 809
= 7 810
imp 811 89
all 812
imp 813 89
v n9
* 1 810
+ 816 5
= 815 817
imp 818 89
all 819
imp 820 89
imp 821 89
imp 814 822
imp 823 89
imp 824 620
imp 603 825
all 826
all 827
= 169 112
imp 829 89
all 830
imp 831 89
= 267 735
imp 833 89
all 834
imp 835 89
imp 836 89
imp 733 837
imp 838 89
imp 839 620
imp 832 840
imp 828 841
all 842
all 843
all 844
all 845
all 846
all 847
all 848
s 611
= 256 850
imp 851 89
all 852
imp 853 89
imp 854 311
all 855
all 856
all 857
s 653
* 859 5
s 860
= 757 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 112
= 17 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 858 875
imp 876 89
imp 877 89
imp 253 878
imp 879 89
imp 880 89
imp 236 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 886 89
all 887
imp 888 89
= 256 782
imp 890 89
all 891
imp 892 89
imp 893 311
all 894
all 895
all 896
* 655 5
s 898
= 757 899
imp 900 89
all 901
imp 902 89
* 1 899
+ 904 112
= 17 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 903 910
imp 911 89
imp 912 89
imp 897 913
imp 914 89
imp 915 89
imp 253 916
imp 917 89
imp 918 89
imp 236 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 924 89
all 925
imp 926 89
s 782
s 928
= 256 929
imp 930 89
all 931
imp 932 89
imp 933 311
all 934
all 935
all 936
+ 112 127
s 938
+ 939 1
s 655
s 941
* 942 5
s 943
= 940 944
imp 945 89
all 946
imp 947 89
* 1 944
+ 949 938
= 17 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 948 955
imp 956 89
imp 957 89
imp 937 958
imp 959 89
imp 960 89
imp 253 961
imp 962 89
imp 963 89
imp 236 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 972 89
imp 927 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 889 978
all 979
all 980
= 256 0
imp 982 89
all 983
imp 984 89
imp 985 311
all 986
all 987
all 988
= 757 223
imp 990 89
all 991
imp 992 89
+ 228 112
= 17 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 993 999
imp 1000 89
imp 1001 89
imp 989 1002
imp 1003 89
imp 1004 89
imp 253 1005
imp 1006 89
imp 1007 89
imp 236 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 191
all 1017
= 757 240
imp 1019 89
all 1020
imp 1021 89
+ 245 112
= 17 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1022 1028
imp 1029 89
imp 1030 89
imp 315 1031
imp 1032 89
imp 1033 89
imp 253 1034
imp 1035 89
imp 1036 89
imp 236 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
= 1 51
imp 1045 1046
all 1047
s 850
= 256 1049
imp 1050 89
all 1051
imp 1052 89
imp 1053 311
all 1054
all 1055
all 1056
s 859
* 1058 5
s 1059
= 757 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 112
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1057 1074
imp 1075 89
imp 1076 89
imp 253 1077
imp 1078 89
imp 1079 89
imp 236 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
= 256 815
imp 1089 89
all 1090
imp 1091 89
imp 1092 311
all 1093
all 1094
all 1095
s 604
* 1097 5
s 1098
= 654 1099
imp 1100 89
all 1101
imp 1102 89
* 1 1099
+ 1104 127
= 17 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1103 1110
imp 1111 89
imp 1112 89
imp 1096 1113
imp 1114 89
imp 1115 89
imp 253 1116
imp 1117 89
imp 1118 89
imp 236 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
s 815
= 256 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 311
all 1133
all 1134
all 1135
s 1097
* 1137 5
s 1138
= 757 1139
imp 1140 89
all 1141
imp 1142 89
* 1 1139
+ 1144 112
= 17 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 1143 1150
imp 1151 89
imp 1152 89
imp 1136 1153
imp 1154 89
imp 1155 89
imp 253 1156
imp 1157 89
imp 1158 89
imp 236 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
= 17 8
imp 1168 89
imp 1167 1169
imp 1170 89
imp 1171 89
imp 1127 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
imp 1088 1180
all 1181
all 1182
= 654 899
imp 1184 89
all 1185
imp 1186 89
+ 904 127
= 17 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1187 1193
imp 1194 89
imp 1195 89
imp 897 1196
imp 1197 89
imp 1198 89
imp 253 1199
imp 1200 89
imp 1201 89
imp 236 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 927 104
imp 1210 1211
all 1212
all 1213
= 256 928
imp 1215 89
all 1216
imp 1217 89
imp 1218 311
all 1219
all 1220
all 1221
* 941 5
s 1223
= 654 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1222 1238
imp 1239 89
imp 1240 89
imp 253 1241
imp 1242 89
imp 1243 89
imp 236 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
= 757 1224
imp 1253 89
all 1254
imp 1255 89
+ 1229 112
= 17 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1256 1262
imp 1263 89
imp 1264 89
imp 1222 1265
imp 1266 89
imp 1267 89
imp 253 1268
imp 1269 89
imp 1270 89
imp 236 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 104
imp 1252 1280
all 1281
all 1282
imp 1283 89
imp 1214 1284
imp 1285 89
all 1286
all 1214
+ 127 112
s 1289
+ 1290 1
= 1291 944
imp 1292 89
all 1293
imp 1294 89
+ 949 1289
= 17 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1295 1301
imp 1302 89
imp 1303 89
imp 937 1304
imp 1305 89
imp 1306 89
imp 253 1307
imp 1308 89
imp 1309 89
imp 236 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1279 1318
imp 1210 1319
all 1320
all 1321
all 1322
imp 236 89
imp 989 1324
imp 1325 89
imp 1326 89
imp 253 1327
imp 1328 89
imp 1329 89
imp 236 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
= 256 237
imp 1339 89
all 1340
imp 1341 89
imp 1342 311
all 1343
all 1344
all 1345
s 237
* 1347 5
s 1348
= 238 1349
imp 1350 89
all 1351
imp 1352 89
* 1 1349
+ 1354 51
= 17 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1353 1360
imp 1361 89
imp 1362 89
imp 1346 1363
imp 1364 89
imp 1365 89
imp 253 1366
imp 1367 89
imp 1368 89
imp 236 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
= 256 1347
imp 1378 89
all 1379
imp 1380 89
imp 1381 311
all 1382
all 1383
all 1384
+ 1347 1
s 1347
* 1387 5
s 1388
= 1386 1389
imp 1390 89
all 1391
imp 1392 89
* 1 1389
+ 1394 237
= 17 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1393 1400
imp 1401 89
imp 1402 89
imp 1385 1403
imp 1404 89
imp 1405 89
imp 253 1406
imp 1407 89
imp 1408 89
imp 236 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
= 256 1387
imp 1418 89
all 1419
imp 1420 89
imp 1421 311
all 1422
all 1423
all 1424
+ 1387 1
s 1387
* 1427 5
s 1428
= 1426 1429
imp 1430 89
all 1431
imp 1432 89
* 1 1429
+ 1434 1347
= 17 1435
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
imp 1433 1440
imp 1441 89
imp 1442 89
imp 1425 1443
imp 1444 89
imp 1445 89
imp 253 1446
imp 1447 89
imp 1448 89
imp 236 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
= 256 1427
imp 1458 89
all 1459
imp 1460 89
imp 1461 311
all 1462
all 1463
all 1464
s 1427
* 1466 5
s 1467
= 757 1468
imp 1469 89
all 1470
imp 1471 89
* 1 1468
+ 1473 112
= 17 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1472 1479
imp 1480 89
imp 1481 89
imp 1465 1482
imp 1483 89
imp 1484 89
imp 253 1485
imp 1486 89
imp 1487 89
imp 236 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
+ 237 1347
= 1497 1
+ 51 51
+ 51 1499
+ 51 1500
+ 51 1501
= 1 1427
= 1427 1
+ 1501 51
= 1505 1
+ 1500 51
+ 51 1507
= 1508 216
= 1507 1
+ 1499 51
+ 51 1511
= 1512 216
+ 1499 1
+ 51 216
= 1514 1515
+ 51 5
+ 1517 1
+ 51 8
= 1518 1519
all 1520
hyp
spec 23 51 1522
spec 1521 51 1523
spec 1516 51 1524
refl 1512
law 1526
subst 1513 1511 1500 1525 1527
+ 1500 1
+ 51 1514
= 1529 1530
spec 1521 1499 1523
spec 1531 51 1532
subst 1510 1512 1501 1528 1533
refl 1508
law 1535
subst 1509 1507 1501 1534 1536
+ 1501 1
+ 51 1529
= 1538 1539
spec 1521 1500 1523
spec 1540 51 1541
subst 1506 1508 1502 1537 1542
s 1501
= 1 1505
+ 1501 0
s 1546
= 1547 193
add0 1501
law 1549
refl 1547
law 1551
subst 1548 1546 1501 1550 1552
addS 1501 0
law 1554
subst 1506 1547 1544 1553 1555
refl 1505
law 1557
subst 1545 1505 1544 1556 1558
= 1427 193
= 1387 1
s 1500
= 1 1507
+ 1500 0
s 1564
= 1565 193
add0 1500
law 1567
refl 1565
law 1569
subst 1566 1564 1500 1568 1570
addS 1500 0
law 1572
subst 1510 1565 1562 1571 1573
refl 1507
law 1575
subst 1563 1507 1562 1574 1576
= 1387 193
= 1347 1
s 1499
= 1 1511
= 1511 1
+ 1499 0
s 1583
= 1584 193
add0 1499
law 1586
refl 1584
law 1588
subst 1585 1583 1499 1587 1589
addS 1499 0
law 1591
subst 1582 1584 1580 1590 1592
refl 1511
law 1594
subst 1581 1511 1580 1593 1595
= 1347 193
= 1 1499
= 1499 1
+ 51 0
s 1600
= 1601 193
add0 51
law 1603
refl 1601
law 1605
subst 1602 1600 51 1604 1606
addS 51 0
law 1608
subst 1599 1601 237 1607 1609
refl 1499
law 1611
subst 1598 1499 237 1610 1612
refl 1347
law 1614
subst 1597 237 1499 1613 1615
subst 1579 1580 1511 1596 1616
subst 1579 1511 1500 1525 1617
refl 1387
law 1619
subst 1578 1347 1500 1618 1620
subst 1561 1562 1507 1577 1621
subst 1561 1507 1501 1534 1622
refl 1427
law 1624
subst 1560 1387 1501 1623 1625
subst 1504 1544 1505 1559 1626
subst 1504 1505 1502 1543 1627
subst 1503 1427 1502 1628 1625
+ 1499 1500
spec 1516 1500 1524
+ 1499 1347
= 1632 1514
refl 1632
law 1634
subst 1633 1347 1500 1618 1635
+ 1 1347
= 1497 1637
refl 1497
law 1639
subst 1638 237 1499 1613 1640
subst 1498 1632 1630 1636 1641
subst 1498 1630 1502 1631 1642
subst 1498 1502 1427 1629 1643
= 757 1429
imp 1645 89
all 1646
imp 1647 89
+ 1434 112
= 17 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 1648 1654
imp 1655 89
imp 1656 89
imp 1425 1657
imp 1658 89
imp 1659 89
imp 253 1660
imp 1661 89
imp 1662 89
imp 236 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
+ 237 112
s 1672
+ 1673 1
= 1674 1468
imp 1675 89
all 1676
imp 1677 89
+ 1473 1672
= 17 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 1678 1684
imp 1685 89
imp 1686 89
imp 1465 1687
imp 1688 89
imp 1689 89
imp 253 1690
imp 1691 89
imp 1692 89
imp 236 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1671 1701
imp 1417 1702
= 654 1389
imp 1704 89
all 1705
imp 1706 89
+ 1394 127
= 17 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 1707 1713
imp 1714 89
imp 1715 89
imp 1385 1716
imp 1717 89
imp 1718 89
imp 253 1719
imp 1720 89
imp 1721 89
imp 236 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
= 1291 1468
imp 1731 89
all 1732
imp 1733 89
+ 1473 1289
= 17 1735
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 1734 1740
imp 1741 89
imp 1742 89
imp 1465 1743
imp 1744 89
imp 1745 89
imp 253 1746
imp 1747 89
imp 1748 89
imp 236 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1671 1757
imp 1730 1758
all 1759
spec 1322 1347 1522
spec 1760 237 1761
spec 1703 1347 1762
mp 1417 1763 1522
mp 1457 1764 1522
subst 1496 1497 1427 1644 1765
intro 1766
+ 51 237
= 1768 1
= 1 1347
subst 1770 1347 1500 1618 1615
= 1768 216
refl 1768
law 1773
subst 1772 237 1499 1613 1774
subst 1769 1500 1347 1771 1775
= 757 1389
imp 1777 89
all 1778
imp 1779 89
+ 1394 112
= 17 1781
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
imp 1780 1786
imp 1787 89
imp 1788 89
imp 1385 1789
imp 1790 89
imp 1791 89
imp 253 1792
imp 1793 89
imp 1794 89
imp 236 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
+ 51 112
s 1804
+ 1805 1
= 1806 1429
imp 1807 89
all 1808
imp 1809 89
+ 1434 1804
= 17 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1810 1816
imp 1817 89
imp 1818 89
imp 1425 1819
imp 1820 89
imp 1821 89
imp 253 1822
imp 1823 89
imp 1824 89
imp 236 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1803 1833
imp 1377 1834
= 654 1349
imp 1836 89
all 1837
imp 1838 89
+ 1354 127
= 17 1840
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
imp 1839 1845
imp 1846 89
imp 1847 89
imp 1346 1848
imp 1849 89
imp 1850 89
imp 253 1851
imp 1852 89
imp 1853 89
imp 236 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
= 1291 1429
imp 1863 89
all 1864
imp 1865 89
+ 1434 1289
= 17 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1866 1872
imp 1873 89
imp 1874 89
imp 1425 1875
imp 1876 89
imp 1877 89
imp 253 1878
imp 1879 89
imp 1880 89
imp 236 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1803 1889
imp 1862 1890
all 1891
spec 1322 237 1522
spec 1892 51 1893
spec 1835 237 1894
mp 1377 1895 1522
mp 1417 1896 1522
subst 1671 1768 1347 1776 1897
mp 1457 1767 1898
intro 1899
= 1 237
refl 237
law 1902
subst 1901 237 1499 1613 1903
= 757 1349
imp 1905 89
all 1906
imp 1907 89
+ 1354 112
= 17 1909
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
imp 1908 1914
imp 1915 89
imp 1916 89
imp 1346 1917
imp 1918 89
imp 1919 89
imp 253 1920
imp 1921 89
imp 1922 89
imp 236 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
= 1806 1389
imp 1932 89
all 1933
imp 1934 89
+ 1394 1804
= 17 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
imp 1935 1941
imp 1942 89
imp 1943 89
imp 1385 1944
imp 1945 89
imp 1946 89
imp 253 1947
imp 1948 89
imp 1949 89
imp 236 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1931 1958
imp 330 1959
= 654 240
imp 1961 89
all 1962
imp 1963 89
+ 245 127
= 17 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1964 1970
imp 1971 89
imp 1972 89
imp 315 1973
imp 1974 89
imp 1975 89
imp 253 1976
imp 1977 89
imp 1978 89
imp 236 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
= 1291 1389
imp 1988 89
all 1989
imp 1990 89
+ 1394 1289
= 17 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 1991 1997
imp 1998 89
imp 1999 89
imp 1385 2000
imp 2001 89
imp 2002 89
imp 253 2003
imp 2004 89
imp 2005 89
imp 236 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 1931 2014
imp 1987 2015
all 2016
spec 1322 51 1522
spec 2017 51 2018
spec 1960 51 2019
mp 330 2020 1522
mp 1377 2021 1522
subst 1803 1499 237 1904 2022
mp 1417 1900 2023
intro 2024
+ 0 51
spec 3 51 1522
+ 0 112
s 2028
+ 2029 1
= 2030 1349
imp 2031 89
all 2032
imp 2033 89
+ 1354 2028
= 17 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 2034 2040
imp 2041 89
imp 2042 89
imp 1346 2043
imp 2044 89
imp 2045 89
imp 253 2046
imp 2047 89
imp 2048 89
imp 236 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 1045 2057
imp 1338 2058
= 654 223
imp 2060 89
all 2061
imp 2062 89
+ 228 127
= 17 2064
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
imp 2063 2069
imp 2070 89
imp 2071 89
imp 989 2072
imp 2073 89
imp 2074 89
imp 253 2075
imp 2076 89
imp 2077 89
imp 236 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
= 1291 1349
imp 2087 89
all 2088
imp 2089 89
+ 1354 1289
= 17 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 2090 2096
imp 2097 89
imp 2098 89
imp 1346 2099
imp 2100 89
imp 2101 89
imp 253 2102
imp 2103 89
imp 2104 89
imp 236 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 1045 2113
imp 2086 2114
all 2115
spec 1322 0 1522
spec 2116 0 2117
spec 2059 51 2118
mp 1338 2119 1522
mp 330 2120 1522
subst 1931 2026 51 2027 2121
mp 1377 2025 2122
intro 2123
mp 330 2124 1522
intro 2125
= 1387 229
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
imp 227 2131
imp 2132 89
= 1387 246
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 244 2138
imp 2139 89
= 1387 269
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
imp 266 2145
imp 2146 89
= 1387 284
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 282 2152
imp 2153 89
= 1387 302
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 300 2159
imp 2160 89
imp 2154 2161
imp 2147 2162
imp 985 2163
all 2164
all 2165
all 2166
imp 2133 89
imp 2167 2168
imp 2169 89
imp 2170 89
imp 2140 2171
imp 2172 89
imp 2173 89
imp 2133 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
spec 1336 1387 1522
* 51 51
s 2181
= 216 2182
imp 2183 89
all 2184
imp 2185 89
* 1 2182
+ 2187 0
= 1387 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
imp 2186 2193
imp 2194 89
* 237 51
s 2196
= 238 2197
imp 2198 89
all 2199
imp 2200 89
* 1 2197
+ 2202 51
= 1387 2203
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 2201 2208
imp 2209 89
* 254 51
s 2211
= 169 2212
imp 2213 89
all 2214
imp 2215 89
* 1 2212
+ 2217 17
= 1387 2218
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
imp 2216 2223
imp 2224 89
* 255 51
s 2226
= 7 2227
imp 2228 89
all 2229
imp 2230 89
* 1 2227
+ 2232 5
= 1387 2233
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
imp 2231 2238
imp 2239 89
* 294 51
s 2241
= 293 2242
imp 2243 89
all 2244
imp 2245 89
* 1 2242
+ 2247 18
= 1387 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2246 2253
imp 2254 89
imp 2240 2255
imp 2225 2256
imp 985 2257
all 2258
all 2259
all 2260
imp 2195 89
imp 2261 2262
imp 2263 89
imp 2264 89
imp 2210 2265
imp 2266 89
imp 2267 89
imp 2195 2268
imp 2269 89
spec 2177 51 1522
= 1499 2182
spec 2184 51 1522
= 1 2182
= 2182 1
= 2182 193
spec 56 51 1522
refl 2182
law 2278
subst 2276 2181 51 2277 2279
subst 2275 237 1499 1613 2280
subst 2274 2182 1499 2281 2279
mp 2272 2273 2282
intro 2283
mp 2186 1522 2284
* 237 2182
+ 2286 0
= 1387 2287
spec 2190 237 1522
= 1 2287
= 2287 1
+ 1 0
= 2287 2292
= 2286 1
* 1499 1499
= 2295 1
+ 1499 1499
spec 1516 1499 1524
* 51 1499
+ 2299 2299
= 2300 1
+ 1499 2299
= 2302 1514
= 2299 1
+ 2181 2181
= 2305 1
+ 51 2181
= 2307 216
refl 2307
law 2309
subst 2308 2181 51 2277 2310
+ 1 2181
= 2305 2312
refl 2305
law 2314
subst 2313 2181 51 2277 2315
subst 2306 2307 1499 2311 2316
* 51 216
+ 2181 55
= 2318 2319
* 51 8
+ 222 55
= 2321 2322
all 2323
spec 74 51 1522
spec 2324 51 2325
spec 2320 51 2326
subst 2304 2305 1499 2317 2327
refl 2302
law 2329
subst 2303 2299 1499 2328 2330
+ 1 2299
= 2300 2332
refl 2300
law 2334
subst 2333 2299 1499 2328 2335
subst 2301 2302 2297 2331 2336
* 1499 1
+ 55 55
= 2338 2339
* 1517 1
+ 55 59
= 2341 2342
all 2343
spec 80 51 1522
spec 2344 51 2345
spec 2340 1499 2346
subst 2296 2300 2297 2337 2347
subst 2296 2297 1501 2298 2348
* 1499 2182
= 2350 2338
refl 2350
law 2352
subst 2351 2182 1499 2281 2353
= 2286 2187
refl 2286
law 2356
subst 2355 237 1499 1613 2357
subst 2294 2350 2295 2354 2358
subst 2294 2295 1501 2349 2359
refl 2287
law 2361
subst 2293 2286 1501 2360 2362
subst 2291 1546 1501 1550 2363
subst 2290 2287 1501 2364 2362
subst 1561 1501 2287 2365 1623
mp 2288 2289 2366
intro 2367
mp 2192 2285 2368
intro 2369
mp 2195 1522 2370
+ 237 51
= 2372 2197
spec 2199 51 1522
= 2372 1
= 1 2197
= 2197 1
= 2197 193
= 2196 1
* 1499 51
= 2380 1
spec 2340 51 2346
subst 2381 2305 1499 2317 2382
= 2196 52
refl 2196
law 2385
subst 2384 237 1499 1613 2386
subst 2379 2380 1499 2383 2387
refl 2197
law 2389
subst 2378 2196 1499 2388 2390
subst 2377 1580 1511 1596 2391
subst 2377 1511 1500 1525 2392
subst 2376 2197 1500 2393 2390
+ 1 51
= 2372 2395
refl 2372
law 2397
subst 2396 237 1499 1613 2398
subst 2375 1511 1500 1525 2399
subst 2375 1500 2197 2394 2400
mp 2373 2374 2401
intro 2402
mp 2201 1522 2403
* 51 2197
+ 2405 51
= 1387 2406
spec 2205 51 1522
= 1 2406
= 2406 1
= 2406 2395
= 2405 1
* 51 1500
= 2413 1
+ 2181 2299
= 2415 1
+ 51 2299
= 2417 216
refl 2417
law 2419
subst 2418 2299 1499 2328 2420
= 2415 2332
refl 2415
law 2423
subst 2422 2181 51 2277 2424
subst 2416 2417 1500 2421 2425
spec 2320 1499 2326
subst 2414 2415 1500 2426 2427
= 2405 55
refl 2405
law 2430
subst 2429 2197 1500 2393 2431
subst 2412 2413 1500 2428 2432
refl 2406
law 2434
subst 2411 2405 1500 2433 2435
subst 2410 1507 1501 1534 2436
subst 2409 2406 1501 2437 2435
subst 1561 1501 2406 2438 1623
mp 2407 2408 2439
intro 2440
mp 2207 2404 2441
intro 2442
mp 2210 1522 2443
= 256 254
imp 2445 89
all 2446
imp 2447 89
spec 181 168 1522
= 2 254
imp 2450 89
all 2451
imp 2452 89
+ 859 1
= 2454 0
imp 2455 89
all 2456
imp 2457 89
= 2454 5
imp 2459 89
all 2460
imp 2461 89
imp 97 2462
imp 2458 2463
+ 941 1
= 2465 17
imp 2466 89
all 2467
imp 2468 89
= 2465 5
imp 2470 89
all 2471
imp 2472 89
imp 108 2473
imp 2469 2474
all 2475
s 168
spec 125 2477 1522
spec 2476 0 2478
spec 2464 168 2479
mp 985 2480 1522
spec 97 168 1522
mp 2453 2481 2482
mp 2448 2449 2483
intro 2484
dne 2485
intro 2486
intro 2487
intro 2488
gen 2489
gen 2490
gen 2491
mp 2261 1522 2492
mp 2195 2493 2370
intro 2494
mp 2264 2444 2495
intro 2496
mp 2267 2371 2497
intro 2498
mp 2270 2271 2499
intro 2500
mp 2179 2180 2501
intro 2502
mp 1338 2126 2503
intro 2504
= 757 1099
imp 2506 89
all 2507
imp 2508 89
+ 1104 112
= 17 2510
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
imp 2509 2515
imp 2516 89
imp 2517 89
imp 1096 2518
imp 2519 89
imp 2520 89
imp 253 2521
imp 2522 89
imp 2523 89
imp 236 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
s 1128
= 256 2533
imp 2534 89
all 2535
imp 2536 89
imp 2537 311
all 2538
all 2539
all 2540
s 1137
* 2542 5
s 2543
= 940 2544
imp 2545 89
all 2546
imp 2547 89
* 1 2544
+ 2549 938
= 17 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2548 2555
imp 2556 89
imp 2557 89
imp 2541 2558
imp 2559 89
imp 2560 89
imp 253 2561
imp 2562 89
imp 2563 89
imp 236 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 2532 2573
imp 2574 89
imp 2575 89
all 2576
v n10
= 256 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 311
all 2583
all 2584
all 2585
* 850 5
s 2587
= 757 2588
imp 2589 89
all 2590
imp 2591 89
* 1 2588
+ 2593 112
= 17 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2592 2599
imp 2600 89
imp 2601 89
imp 2586 2602
imp 2603 89
imp 2604 89
imp 253 2605
imp 2606 89
imp 2607 89
imp 236 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
s 2578
s 2617
= 256 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 311
all 2623
all 2624
all 2625
s 1049
* 2627 5
s 2628
= 940 2629
imp 2630 89
all 2631
imp 2632 89
* 1 2629
+ 2634 938
= 17 2635
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
imp 2633 2640
imp 2641 89
imp 2642 89
imp 2626 2643
imp 2644 89
imp 2645 89
imp 253 2646
imp 2647 89
imp 2648 89
imp 236 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2616 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 1167 2663
spec 980 17 1522
spec 2664 1 2665
mp 1279 2666 1522
+ 267 127
s 2668
+ 2669 1
= 2670 2544
imp 2671 89
all 2672
imp 2673 89
+ 2549 2668
= 17 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2674 2680
imp 2681 89
imp 2682 89
imp 2541 2683
imp 2684 89
imp 2685 89
imp 253 2686
imp 2687 89
imp 2688 89
imp 236 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
+ 112 267
s 2698
+ 2699 1
= 2700 2629
imp 2701 89
all 2702
imp 2703 89
+ 2634 2698
= 17 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2704 2710
imp 2711 89
imp 2712 89
imp 2626 2713
imp 2714 89
imp 2715 89
imp 253 2716
imp 2717 89
imp 2718 89
imp 236 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
+ 655 1
= 2728 1099
imp 2729 89
all 2730
imp 2731 89
+ 1104 267
= 17 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2732 2738
imp 2739 89
imp 2740 89
imp 1096 2741
imp 2742 89
imp 2743 89
imp 253 2744
imp 2745 89
imp 2746 89
imp 236 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
= 654 2588
imp 2756 89
all 2757
imp 2758 89
+ 2593 127
= 17 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2759 2765
imp 2766 89
imp 2767 89
imp 2586 2768
imp 2769 89
imp 2770 89
imp 253 2771
imp 2772 89
imp 2773 89
imp 236 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2616 104
imp 2782 2783
v n11
= 256 2785
imp 2786 89
all 2787
imp 2788 89
imp 2789 311
all 2790
all 2791
all 2792
* 928 5
s 2794
= 654 2795
imp 2796 89
all 2797
imp 2798 89
* 1 2795
+ 2800 127
= 17 2801
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 2799 2806
imp 2807 89
imp 2808 89
imp 2793 2809
imp 2810 89
imp 2811 89
imp 253 2812
imp 2813 89
imp 2814 89
imp 236 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
= 757 2795
imp 2824 89
all 2825
imp 2826 89
+ 2800 112
= 17 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2827 2833
imp 2834 89
imp 2835 89
imp 2793 2836
imp 2837 89
imp 2838 89
imp 253 2839
imp 2840 89
imp 2841 89
imp 236 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 104
imp 2823 2851
all 2852
spec 1214 112 1522
spec 2853 1 2854
spec 2784 17 2855
mp 2532 1522 1522
intro 2857
intro 2858
mp 2574 1522 2859
intro 2860
dne 2861
mp 2532 2856 2862
mp 2755 2863 1522
mp 2572 1522 1522
intro 2865
intro 2866
mp 2574 1522 2867
intro 2868
dne 2869
subst 2727 1 17 2864 2870
mp 2697 1522 2871
intro 2872
gen 2873
mp 2577 2667 2874
intro 2875
dne 2876
intro 2877
intro 2878
gen 2879
gen 2880
gen 2881
mp 1323 2505 2882
intro 2883
spec 1286 1 1522
mp 1214 1522 1522
intro 2886
intro 2887
mp 1285 2885 2888
intro 2889
dne 2890
gen 2891
mp 1288 2884 2892
intro 2893
= 654 944
imp 2895 89
all 2896
imp 2897 89
+ 949 127
= 17 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 2898 2904
imp 2905 89
imp 2906 89
imp 937 2907
imp 2908 89
imp 2909 89
imp 253 2910
imp 2911 89
imp 2912 89
imp 236 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
= 757 944
imp 2922 89
all 2923
imp 2924 89
+ 949 112
= 17 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 2925 2931
imp 2932 89
imp 2933 89
imp 937 2934
imp 2935 89
imp 2936 89
imp 253 2937
imp 2938 89
imp 2939 89
imp 236 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 104
imp 2921 2949
all 2950
all 2951
imp 2952 89
imp 1283 2953
imp 2954 89
imp 1286 2955
all 2956
imp 1016 104
imp 2086 2958
all 2959
all 2960
imp 1045 104
imp 1987 2962
all 2963
all 2964
imp 2965 89
imp 2961 2966
imp 2967 89
ind 1286
= 17 1
= 1 5
spec 1017 1 1522
mp 1016 2972 1522
refl 1
law 2974
subst 2971 1 0 2973 2975
spec 1017 5 1522
mp 2086 2977 1522
subst 2970 0 1 2976 2978
intro 2979
intro 2980
gen 2981
gen 2982
mp 2961 1522 2983
spec 1047 1 1522
mp 1045 2985 1522
subst 2971 1 51 2986 2975
spec 1047 5 1522
mp 1987 2988 1522
subst 2970 51 1 2987 2989
intro 2990
intro 2991
gen 2992
gen 2993
mp 2965 2984 2994
intro 2995
mp 2968 2969 2996
mp 1283 1522 1522
intro 2998
intro 2999
mp 1285 1522 3000
intro 3001
dne 3002
mp 1283 1522 3003
= 256 2617
imp 3005 89
all 3006
imp 3007 89
imp 3008 311
all 3009
all 3010
all 3011
* 1049 5
s 3013
= 757 3014
imp 3015 89
all 3016
imp 3017 89
* 1 3014
+ 3019 112
= 17 3020
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
imp 3018 3025
imp 3026 89
imp 3027 89
imp 3012 3028
imp 3029 89
imp 3030 89
imp 253 3031
imp 3032 89
imp 3033 89
imp 236 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
= 112 8
imp 3043 89
imp 3042 3044
imp 3045 89
imp 3046 89
imp 2782 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
= 757 2544
imp 3055 89
all 3056
imp 3057 89
+ 2549 112
= 17 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3058 3064
imp 3065 89
imp 3066 89
imp 2541 3067
imp 3068 89
imp 3069 89
imp 253 3070
imp 3071 89
imp 3072 89
imp 236 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
s 2785
= 256 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 311
all 3087
all 3088
all 3089
* 929 5
s 3091
= 757 3092
imp 3093 89
all 3094
imp 3095 89
* 1 3092
+ 3097 112
= 17 3098
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 3096 3103
imp 3104 89
imp 3105 89
imp 3090 3106
imp 3107 89
imp 3108 89
imp 253 3109
imp 3110 89
imp 3111 89
imp 236 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 1169
imp 3121 89
imp 3122 89
imp 2823 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3081 3131
spec 1182 17 1522
spec 3132 5 3133
mp 2921 3134 1522
= 112 17
v n12
= 256 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 311
all 3142
all 3143
all 3144
* 1128 5
s 3146
= 654 3147
imp 3148 89
all 3149
imp 3150 89
* 1 3147
+ 3152 127
= 17 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 3151 3158
imp 3159 89
imp 3160 89
imp 3145 3161
imp 3162 89
imp 3163 89
imp 253 3164
imp 3165 89
imp 3166 89
imp 236 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
s 3137
= 256 3176
imp 3177 89
all 3178
imp 3179 89
imp 3180 311
all 3181
all 3182
all 3183
* 2533 5
s 3185
= 757 3186
imp 3187 89
all 3188
imp 3189 89
* 1 3186
+ 3191 112
= 17 3192
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
imp 3190 3197
imp 3198 89
imp 3199 89
imp 3184 3200
imp 3201 89
imp 3202 89
imp 253 3203
imp 3204 89
imp 3205 89
imp 236 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
= 127 8
imp 3215 89
imp 3214 3216
imp 3217 89
imp 3218 89
imp 3175 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
= 2728 2629
imp 3227 89
all 3228
imp 3229 89
+ 2634 267
= 17 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3230 3236
imp 3237 89
imp 3238 89
imp 2626 3239
imp 3240 89
imp 3241 89
imp 253 3242
imp 3243 89
imp 3244 89
imp 236 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
s 3082
= 256 3254
imp 3255 89
all 3256
imp 3257 89
imp 3258 311
all 3259
all 3260
all 3261
s 929
* 3263 5
s 3264
= 757 3265
imp 3266 89
all 3267
imp 3268 89
* 1 3265
+ 3270 112
= 17 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 3269 3276
imp 3277 89
imp 3278 89
imp 3262 3279
imp 3280 89
imp 3281 89
imp 253 3282
imp 3283 89
imp 3284 89
imp 236 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
v n13
= 256 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 311
all 3299
all 3300
all 3301
* 2617 5
s 3303
= 654 3304
imp 3305 89
all 3306
imp 3307 89
* 1 3304
+ 3309 127
= 17 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 3308 3315
imp 3316 89
imp 3317 89
imp 3302 3318
imp 3319 89
imp 3320 89
imp 253 3321
imp 3322 89
imp 3323 89
imp 236 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
s 3294
= 256 3333
imp 3334 89
all 3335
imp 3336 89
imp 3337 311
all 3338
all 3339
all 3340
* 2618 5
s 3342
= 757 3343
imp 3344 89
all 3345
imp 3346 89
* 1 3343
+ 3348 112
= 17 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 3347 3354
imp 3355 89
imp 3356 89
imp 3341 3357
imp 3358 89
imp 3359 89
imp 253 3360
imp 3361 89
imp 3362 89
imp 236 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 1169
imp 3372 89
imp 3373 89
imp 3332 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3293 3382
spec 1182 127 1522
spec 3383 17 3384
mp 3253 3385 1522
= 127 112
= 267 127
= 604 1
+ 112 17
= 1289 1
= 1 267
refl 127
law 3393
subst 3392 127 8 1522 3394
+ 1 112
= 3396 18
= 1 127
+ 1097 1
= 3399 3147
imp 3400 89
all 3401
imp 3402 89
+ 3152 604
= 17 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 3403 3409
imp 3410 89
imp 3411 89
imp 3145 3412
imp 3413 89
imp 3414 89
imp 253 3415
imp 3416 89
imp 3417 89
imp 236 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
+ 850 1
= 3427 3304
imp 3428 89
all 3429
imp 3430 89
+ 3309 611
= 17 3432
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
imp 3431 3437
imp 3438 89
imp 3439 89
imp 3302 3440
imp 3441 89
imp 3442 89
imp 253 3443
imp 3444 89
imp 3445 89
imp 236 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
= 757 3304
imp 3455 89
all 3456
imp 3457 89
+ 3309 112
= 17 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 3458 3464
imp 3465 89
imp 3466 89
imp 3302 3467
imp 3468 89
imp 3469 89
imp 253 3470
imp 3471 89
imp 3472 89
imp 236 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
= 127 1
imp 3481 3482
imp 3454 3483
v n14
= 256 3485
imp 3486 89
all 3487
imp 3488 89
imp 3489 311
all 3490
all 3491
all 3492
* 3082 5
s 3494
= 654 3495
imp 3496 89
all 3497
imp 3498 89
* 1 3495
+ 3500 127
= 17 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3499 3506
imp 3507 89
imp 3508 89
imp 3493 3509
imp 3510 89
imp 3511 89
imp 253 3512
imp 3513 89
imp 3514 89
imp 236 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
= 757 3495
imp 3524 89
all 3525
imp 3526 89
+ 3500 112
= 17 3528
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
imp 3527 3533
imp 3534 89
imp 3535 89
imp 3493 3536
imp 3537 89
imp 3538 89
imp 253 3539
imp 3540 89
imp 3541 89
imp 236 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 104
imp 3523 3551
all 3552
all 3553
s 3485
= 256 3555
imp 3556 89
all 3557
imp 3558 89
imp 3559 311
all 3560
all 3561
all 3562
* 3254 5
s 3564
= 654 3565
imp 3566 89
all 3567
imp 3568 89
* 1 3565
+ 3570 127
= 17 3571
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 3569 3576
imp 3577 89
imp 3578 89
imp 3563 3579
imp 3580 89
imp 3581 89
imp 253 3582
imp 3583 89
imp 3584 89
imp 236 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
= 757 3565
imp 3594 89
all 3595
imp 3596 89
+ 3570 112
= 17 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3597 3603
imp 3604 89
imp 3605 89
imp 3563 3606
imp 3607 89
imp 3608 89
imp 253 3609
imp 3610 89
imp 3611 89
imp 236 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 104
imp 3593 3621
all 3622
all 3623
imp 3624 89
imp 3554 3625
mp 3554 1522 1522
intro 3627
intro 3628
mp 3626 1522 3629
intro 3630
dne 3631
spec 3553 112 3632
spec 3484 5 3633
mp 3426 3634 1522
mp 3175 3635 1522
refl 112
law 3637
subst 3398 112 5 3636 3638
= 25 18
= 1 112
= 2728 3186
imp 3642 89
all 3643
imp 3644 89
+ 3191 267
= 17 3646
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
imp 3645 3651
imp 3652 89
imp 3653 89
imp 3184 3654
imp 3655 89
imp 3656 89
imp 253 3657
imp 3658 89
imp 3659 89
imp 236 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
= 3399 3343
imp 3669 89
all 3670
imp 3671 89
+ 3348 604
= 17 3673
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 3672 3678
imp 3679 89
imp 3680 89
imp 3341 3681
imp 3682 89
imp 3683 89
imp 253 3684
imp 3685 89
imp 3686 89
imp 236 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
= 112 1
imp 3371 3696
imp 3695 3697
mp 3624 1522 1522
intro 3699
intro 3700
mp 3626 1522 3701
intro 3702
dne 3703
spec 3623 17 3704
spec 3698 1 3705
mp 3668 3706 1522
mp 3214 3707 1522
refl 17
law 3709
subst 3641 17 1 3708 3710
refl 8
law 3712
subst 3640 1 17 3711 3713
subst 3397 5 112 3639 3714
subst 3391 8 127 3395 3715
subst 3389 3390 127 3716 1522
intro 3717
mp 3215 1522 1522
intro 3719
intro 3720
mp 3217 1522 3721
intro 3722
dne 3723
mp 3215 3718 3724
intro 3725
mp 3214 1522 1522
intro 3727
intro 3728
mp 3217 1522 3729
intro 3730
dne 3731
mp 3214 3726 3732
intro 3733
mp 3218 1522 1522
intro 3735
intro 3736
mp 3220 1522 3737
intro 3738
dne 3739
mp 3218 3734 3740
intro 3741
mp 3175 1522 1522
intro 3743
intro 3744
mp 3220 1522 3745
intro 3746
dne 3747
mp 3175 3742 3748
intro 3749
mp 3221 3750 1522
mp 3388 1522 3751
intro 3752
gen 3753
mp 3223 1522 3754
intro 3755
dne 3756
mp 3387 1522 3757
intro 3758
gen 3759
mp 3226 3386 3760
intro 3761
dne 3762
intro 3763
mp 3043 1522 1522
intro 3765
intro 3766
mp 3045 1522 3767
intro 3768
dne 3769
mp 3043 3764 3770
intro 3771
mp 3042 1522 1522
intro 3773
intro 3774
mp 3045 1522 3775
intro 3776
dne 3777
mp 3042 3772 3778
intro 3779
mp 3046 1522 1522
intro 3781
intro 3782
mp 3048 1522 3783
intro 3784
dne 3785
mp 3046 3780 3786
intro 3787
mp 2782 1522 1522
intro 3789
intro 3790
mp 3048 1522 3791
intro 3792
dne 3793
mp 2782 3788 3794
intro 3795
mp 3049 3796 1522
mp 3136 1522 3797
intro 3798
gen 3799
mp 3051 1522 3800
intro 3801
dne 3802
mp 37 1522 3803
intro 3804
gen 3805
mp 3054 3135 3806
intro 3807
dne 3808
intro 3809
intro 3810
gen 3811
gen 3812
mp 2952 3004 3813
intro 3814
intro 3815
gen 3816
mp 2957 2997 3817
mp 1287 2894 3818
intro 3819
imp 3054 89
imp 3120 3216
imp 3822 89
imp 3823 89
imp 2823 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
* 655 17
s 3833
= 7 3834
imp 3835 89
all 3836
imp 3837 89
* 1 3834
+ 3839 5
= 112 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 3838 3845
imp 3846 89
imp 3847 89
all 3848
= 267 365
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 354 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
all 3859
spec 382 5 1522
spec 3860 1 3861
spec 380 112 3862
= 267 8
imp 3864 89
imp 3214 3865
imp 3866 89
imp 3867 89
imp 3175 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
* 1137 112
s 3877
= 7 3878
imp 3879 89
all 3880
imp 3881 89
* 1 3878
+ 3883 5
= 127 3884
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 3882 3889
imp 3890 89
imp 3891 89
all 3892
imp 839 89
all 3894
imp 3895 89
= 604 365
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 354 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
all 3906
spec 382 17 1522
spec 3907 5 3908
spec 3896 653 3909
= 604 8
imp 3911 89
imp 3371 3912
imp 3913 89
imp 3914 89
imp 3332 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
= 2728 3147
imp 3924 89
all 3925
imp 3926 89
+ 3152 267
= 17 3928
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
imp 3927 3933
imp 3934 89
imp 3935 89
imp 3145 3936
imp 3937 89
imp 3938 89
imp 253 3939
imp 3940 89
imp 3941 89
imp 236 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
= 267 25
imp 3951 89
imp 3214 3952
imp 3953 89
imp 3954 89
imp 3950 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
spec 3921 5 1522
spec 3958 1 1522
= 267 229
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 227 3967
imp 3968 89
= 267 246
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
imp 244 3974
imp 3975 89
= 782 269
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 266 3981
imp 3982 89
= 782 284
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 282 3988
imp 3989 89
= 782 302
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 300 3995
imp 3996 89
imp 3990 3997
imp 3983 3998
imp 2582 3999
all 4000
all 4001
all 4002
= 267 2594
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 2592 4008
imp 4009 89
imp 4010 89
imp 4003 4011
imp 4012 89
imp 4013 89
imp 3976 4014
imp 4015 89
imp 4016 89
imp 3969 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
spec 2821 112 1522
* 51 112
s 4024
= 216 4025
imp 4026 89
all 4027
imp 4028 89
* 1 4025
+ 4030 0
= 127 4031
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
imp 4029 4036
imp 4037 89
* 237 112
s 4039
= 238 4040
imp 4041 89
all 4042
imp 4043 89
* 1 4040
+ 4045 51
= 127 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4044 4051
imp 4052 89
* 254 604
s 4054
= 169 4055
imp 4056 89
all 4057
imp 4058 89
* 1 4055
+ 4060 17
= 611 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
imp 4059 4066
imp 4067 89
* 255 604
s 4069
= 7 4070
imp 4071 89
all 4072
imp 4073 89
* 1 4070
+ 4075 5
= 611 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 4074 4081
imp 4082 89
* 294 604
s 4084
= 293 4085
imp 4086 89
all 4087
imp 4088 89
* 1 4085
+ 4090 18
= 611 4091
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
imp 4089 4096
imp 4097 89
imp 4083 4098
imp 4068 4099
imp 1092 4100
all 4101
all 4102
all 4103
* 1097 112
s 4105
= 169 4106
imp 4107 89
all 4108
imp 4109 89
* 1 4106
+ 4111 17
= 127 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4110 4117
imp 4118 89
imp 4119 89
imp 4104 4120
imp 4121 89
imp 4122 89
imp 4053 4123
imp 4124 89
imp 4125 89
imp 4038 4126
imp 4127 89
spec 4020 17 1522
mp 4038 1522 1522
mp 4053 1522 1522
= 2454 2618
imp 4132 89
all 4133
imp 4134 89
* 653 611
s 4136
= 757 4137
imp 4138 89
all 4139
imp 4140 89
* 1 4137
+ 4142 112
= 782 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4141 4148
imp 4149 89
* 859 611
s 4151
= 7 4152
imp 4153 89
all 4154
imp 4155 89
* 1 4152
+ 4157 5
= 782 4158
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
imp 4156 4163
imp 4164 89
s 135
+ 4166 1
* 1058 611
s 4168
= 4167 4169
imp 4170 89
all 4171
imp 4172 89
* 1 4169
+ 4174 135
= 782 4175
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
imp 4173 4180
imp 4181 89
imp 4165 4182
imp 4150 4183
imp 4135 4184
= 2465 3254
imp 4186 89
all 4187
imp 4188 89
* 655 782
s 4190
= 169 4191
imp 4192 89
all 4193
imp 4194 89
* 1 4191
+ 4196 17
= 815 4197
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
imp 4195 4202
imp 4203 89
* 941 782
s 4205
= 7 4206
imp 4207 89
all 4208
imp 4209 89
* 1 4206
+ 4211 5
= 815 4212
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 4210 4217
imp 4218 89
* 942 782
s 4220
= 293 4221
imp 4222 89
all 4223
imp 4224 89
* 1 4221
+ 4226 18
= 815 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 4225 4232
imp 4233 89
imp 4219 4234
imp 4204 4235
imp 4189 4236
all 4237
s 3176
= 256 4239
imp 4240 89
all 4241
imp 4242 89
* 254 815
s 4244
= 169 4245
imp 4246 89
all 4247
imp 4248 89
* 1 4245
+ 4250 17
= 2578 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 4249 4256
imp 4257 89
* 255 815
s 4259
= 7 4260
imp 4261 89
all 4262
imp 4263 89
* 1 4260
+ 4265 5
= 2578 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 4264 4271
imp 4272 89
* 294 815
s 4274
= 293 4275
imp 4276 89
all 4277
imp 4278 89
* 1 4275
+ 4280 18
= 2578 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 4279 4286
imp 4287 89
imp 4273 4288
imp 4258 4289
imp 4243 4290
all 4291
all 4292
spec 4293 17 1522
spec 4238 5 4294
spec 4185 1 4295
+ 815 1
= 4297 2533
imp 4298 89
all 4299
imp 4300 89
= 2454 2578
imp 4302 89
all 4303
imp 4304 89
+ 2578 1
= 4306 5
imp 4307 89
all 4308
imp 4309 89
imp 4310 2462
imp 4305 4311
spec 2476 782 2478
spec 4312 929 4313
mp 1092 4314 1522
+ 1128 1
= 4316 2533
imp 4317 89
all 4318
imp 4319 89
= 4297 1128
imp 4321 89
all 4322
imp 4323 89
= 4306 2617
imp 4325 89
all 4326
imp 4327 89
+ 2617 1
= 4329 5
imp 4330 89
all 4331
imp 4332 89
imp 4333 4310
imp 4328 4334
+ 2785 1
= 4336 17
imp 4337 89
all 4338
imp 4339 89
= 4336 5
imp 4341 89
all 4342
imp 4343 89
imp 108 4344
imp 4340 4345
all 4346
spec 125 782 1522
spec 4347 928 4348
spec 4335 929 4349
spec 102 782 1522
mp 4324 4350 4351
= 4316 1128
imp 4353 89
all 4354
imp 4355 89
= 4329 2617
imp 4357 89
all 4358
imp 4359 89
imp 4333 4333
imp 4360 4361
+ 3082 1
= 4363 17
imp 4364 89
all 4365
imp 4366 89
= 4363 5
imp 4368 89
all 4369
imp 4370 89
imp 108 4371
imp 4367 4372
all 4373
spec 125 928 1522
spec 4374 928 4375
spec 4362 929 4376
spec 92 928 1522
mp 4356 4377 4378
spec 102 928 1522
mp 4320 4379 4380
mp 4320 4352 4381
mp 4301 4315 4382
mp 2537 4296 4383
mp 4068 4384 1522
mp 4083 4385 1522
intro 4386
intro 4387
intro 4388
gen 4389
gen 4390
gen 4391
mp 4104 1522 4392
mp 4119 4393 1522
intro 4394
mp 4122 4131 4395
intro 4396
mp 4125 4130 4397
intro 4398
mp 4128 4129 4399
intro 4400
mp 4022 4023 4401
intro 4402
mp 2823 1522 4403
imp 3008 3999
all 4405
all 4406
all 4407
= 169 3014
imp 4409 89
all 4410
imp 4411 89
+ 3019 17
= 267 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4412 4418
imp 4419 89
imp 4420 89
imp 4408 4421
imp 4422 89
imp 4423 89
imp 3976 4424
imp 4425 89
imp 4426 89
imp 3969 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
spec 3118 112 1522
imp 1132 4100
all 4434
all 4435
all 4436
imp 4437 3892
imp 4438 89
imp 4439 89
imp 4053 4440
imp 4441 89
imp 4442 89
imp 4038 4443
imp 4444 89
spec 4430 17 1522
= 2454 2617
imp 4447 89
all 4448
imp 4449 89
imp 4333 2462
imp 4450 4451
spec 2476 928 2478
spec 4452 929 4453
mp 1132 4454 1522
mp 4320 4455 4380
mp 2537 4296 4456
mp 4068 4457 1522
mp 4083 4458 1522
intro 4459
intro 4460
intro 4461
gen 4462
gen 4463
gen 4464
mp 4437 1522 4465
mp 3891 4466 1522
intro 4467
mp 4439 4131 4468
intro 4469
mp 4442 4130 4470
intro 4471
mp 4445 4446 4472
intro 4473
mp 4432 4433 4474
intro 4475
mp 3120 1522 4476
* 2542 112
s 4478
= 293 4479
imp 4480 89
all 4481
imp 4482 89
* 1 4479
+ 4484 18
= 127 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 4483 4490
imp 4491 89
= 2728 4479
imp 4493 89
all 4494
imp 4495 89
+ 4484 267
= 127 4497
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 4496 4502
imp 4503 89
* 2627 127
s 4505
= 3399 4506
imp 4507 89
all 4508
imp 4509 89
* 1 4506
+ 4511 604
= 267 4512
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 4510 4517
imp 4518 89
= 7 4506
imp 4520 89
all 4521
imp 4522 89
+ 4511 5
= 267 4524
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
imp 4523 4529
imp 4530 89
= 267 1
imp 4531 4532
imp 4519 4533
* 3263 267
s 4535
= 169 4536
imp 4537 89
all 4538
imp 4539 89
* 1 4536
+ 4541 17
= 604 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4540 4547
imp 4548 89
= 7 4536
imp 4550 89
all 4551
imp 4552 89
+ 4541 5
= 604 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 4553 4559
imp 4560 89
imp 4561 104
imp 4549 4562
all 4563
= 7 4055
imp 4565 89
all 4566
imp 4567 89
+ 4060 5
= 611 4569
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 4568 4574
imp 4575 89
imp 4576 104
imp 4068 4577
all 4578
all 4579
= 782 709
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 708 4585
imp 4586 89
imp 4587 104
imp 3983 4588
all 4589
all 4590
all 4591
spec 722 112 1522
spec 4592 17 4593
spec 4580 941 4594
spec 4564 127 4595
spec 4534 8 4596
mp 4504 4597 1522
+ 1137 1
= 4599 1137
imp 4600 89
all 4601
imp 4602 89
+ 1049 1
= 4604 1049
imp 4605 89
all 4606
imp 4607 89
* 850 127
s 4609
= 757 4610
imp 4611 89
all 4612
imp 4613 89
* 1 4610
+ 4615 112
= 267 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 4614 4621
imp 4622 89
* 1049 127
s 4624
= 7 4625
imp 4626 89
all 4627
imp 4628 89
* 1 4625
+ 4630 5
= 267 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 4629 4636
imp 4637 89
= 4167 4506
imp 4639 89
all 4640
imp 4641 89
+ 4511 135
= 267 4643
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 4642 4648
imp 4649 89
imp 4638 4650
imp 4623 4651
imp 4608 4652
+ 929 1
= 4654 929
imp 4655 89
all 4656
imp 4657 89
* 928 267
s 4659
= 169 4660
imp 4661 89
all 4662
imp 4663 89
* 1 4660
+ 4665 17
= 604 4666
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
imp 4664 4671
imp 4672 89
* 929 267
s 4674
= 7 4675
imp 4676 89
all 4677
imp 4678 89
* 1 4675
+ 4680 5
= 604 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4679 4686
imp 4687 89
= 293 4536
imp 4689 89
all 4690
imp 4691 89
+ 4541 18
= 604 4693
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 4692 4698
imp 4699 89
imp 4688 4700
imp 4673 4701
imp 4658 4702
all 4703
imp 2537 4100
all 4705
all 4706
spec 4707 267 1522
spec 4704 5 4708
spec 4653 1 4709
spec 92 941 1522
mp 4603 4710 4711
mp 4119 4712 1522
mp 3891 4713 1522
mp 4492 4598 4714
mp 3215 4477 4715
intro 4716
mp 3823 4404 4717
intro 4718
mp 3826 3962 4719
intro 4720
mp 3960 3961 4721
intro 4722
mp 3923 1522 4723
intro 4724
gen 4725
mp 3893 3910 4726
intro 4727
dne 4728
mp 3876 1522 4729
intro 4730
gen 4731
mp 3849 3863 4732
intro 4733
dne 4734
intro 4735
mp 1073 1522 1522
intro 4737
intro 4738
mp 1075 1522 4739
intro 4740
dne 4741
mp 1073 4736 4742
intro 4743
mp 1057 1522 1522
intro 4745
intro 4746
mp 1075 1522 4747
intro 4748
dne 4749
mp 1057 4744 4750
intro 4751
mp 1076 1522 1522
intro 4753
intro 4754
mp 1078 1522 4755
intro 4756
dne 4757
mp 1076 4752 4758
intro 4759
mp 253 1522 1522
intro 4761
intro 4762
mp 1078 1522 4763
intro 4764
dne 4765
mp 253 4760 4766
intro 4767
mp 1079 1522 1522
intro 4769
intro 4770
mp 1081 1522 4771
intro 4772
dne 4773
mp 1079 4768 4774
intro 4775
mp 236 1522 1522
intro 4777
intro 4778
mp 1081 1522 4779
intro 4780
dne 4781
mp 236 4776 4782
intro 4783
mp 1082 4784 1522
mp 3832 1522 4785
intro 4786
gen 4787
mp 1084 1522 4788
intro 4789
dne 4790
mp 3821 1522 4791
intro 4792
gen 4793
mp 1087 1522 4794
intro 4795
dne 4796
intro 4797
gen 4798
gen 4799
mp 1183 3820 4800
intro 4801
= 5 51
= 17 51
* 237 17
s 4805
= 654 4806
imp 4807 89
all 4808
imp 4809 89
* 1 4806
+ 4811 127
= 112 4812
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
imp 4810 4817
imp 4818 89
= 7 4806
imp 4820 89
all 4821
imp 4822 89
+ 4811 5
= 112 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4823 4829
imp 4830 89
imp 4831 3696
imp 4819 4832
= 169 4040
imp 4834 89
all 4835
imp 4836 89
+ 4045 17
= 127 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4837 4843
imp 4844 89
= 7 4040
imp 4846 89
all 4847
imp 4848 89
+ 4045 5
= 127 4850
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
imp 4849 4855
imp 4856 89
imp 4857 104
imp 4845 4858
all 4859
= 604 269
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 266 4865
imp 4866 89
= 604 709
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 708 4872
imp 4873 89
imp 4874 104
imp 4867 4875
all 4876
all 4877
all 4878
spec 722 5 1522
spec 4879 1 4880
spec 720 51 4881
spec 4860 17 4882
spec 4833 51 4883
mp 1030 4884 1522
mp 253 4885 1522
intro 4886
mp 1030 1522 1522
intro 4888
intro 4889
mp 1032 1522 4890
intro 4891
dne 4892
mp 1030 4887 4893
intro 4894
mp 315 1522 1522
intro 4896
intro 4897
mp 1032 1522 4898
intro 4899
dne 4900
mp 315 4895 4901
intro 4902
mp 1033 1522 1522
intro 4904
intro 4905
mp 1035 1522 4906
intro 4907
dne 4908
mp 1033 4903 4909
intro 4910
mp 1035 1522 4763
intro 4912
dne 4913
mp 253 4911 4914
intro 4915
mp 1036 1522 1522
intro 4917
intro 4918
mp 1038 1522 4919
intro 4920
dne 4921
mp 1036 4916 4922
intro 4923
mp 1038 1522 4779
intro 4925
dne 4926
mp 236 4924 4927
intro 4928
mp 1039 4929 1522
mp 4804 1522 4930
intro 4931
gen 4932
mp 1041 1522 4933
intro 4934
dne 4935
mp 4803 1522 4936
intro 4937
gen 4938
mp 1044 1522 4939
intro 4940
dne 4941
intro 4942
gen 4943
mp 1048 4802 4944
intro 4945
= 5 0
= 17 0
* 51 17
s 4949
= 654 4950
imp 4951 89
all 4952
imp 4953 89
* 1 4950
+ 4955 127
= 112 4956
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 4954 4961
imp 4962 89
= 7 4950
imp 4964 89
all 4965
imp 4966 89
+ 4955 5
= 112 4968
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
imp 4967 4973
imp 4974 89
imp 4975 3696
imp 4963 4976
= 169 4025
imp 4978 89
all 4979
imp 4980 89
+ 4030 17
= 127 4982
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
imp 4981 4987
imp 4988 89
= 7 4025
imp 4990 89
all 4991
imp 4992 89
+ 4030 5
= 127 4994
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
imp 4993 4999
imp 5000 89
imp 5001 104
imp 4989 5002
all 5003
spec 720 0 4881
spec 5004 17 5005
spec 4977 0 5006
mp 1001 5007 1522
mp 236 5008 1522
intro 5009
mp 1001 1522 1522
intro 5011
intro 5012
mp 1003 1522 5013
intro 5014
dne 5015
mp 1001 5010 5016
intro 5017
mp 989 1522 1522
intro 5019
intro 5020
mp 1003 1522 5021
intro 5022
dne 5023
mp 989 5018 5024
intro 5025
mp 1004 1522 1522
intro 5027
intro 5028
mp 1006 1522 5029
intro 5030
dne 5031
mp 1004 5026 5032
intro 5033
mp 1006 1522 4763
intro 5035
dne 5036
mp 253 5034 5037
intro 5038
mp 1007 1522 1522
intro 5040
intro 5041
mp 1009 1522 5042
intro 5043
dne 5044
mp 1007 5039 5045
intro 5046
mp 1009 1522 4779
intro 5048
dne 5049
mp 236 5047 5050
intro 5051
mp 1010 5052 1522
mp 4948 1522 5053
intro 5054
gen 5055
mp 1012 1522 5056
intro 5057
dne 5058
mp 4947 1522 5059
intro 5060
gen 5061
mp 1015 1522 5062
intro 5063
dne 5064
intro 5065
gen 5066
mp 1018 4946 5067
intro 5068
= 2700 2544
imp 5070 89
all 5071
imp 5072 89
+ 2549 2698
= 17 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5073 5079
imp 5080 89
imp 5081 89
imp 2541 5082
imp 5083 89
imp 5084 89
imp 253 5085
imp 5086 89
imp 5087 89
imp 236 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 2532 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
+ 112 604
s 5103
+ 5104 1
= 5105 2629
imp 5106 89
all 5107
imp 5108 89
+ 2634 5103
= 17 5110
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 5109 5115
imp 5116 89
imp 5117 89
imp 2626 5118
imp 5119 89
imp 5120 89
imp 253 5121
imp 5122 89
imp 5123 89
imp 236 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
imp 2616 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
+ 112 611
s 5139
+ 5140 1
= 5141 3265
imp 5142 89
all 5143
imp 5144 89
+ 3270 5139
= 17 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5145 5151
imp 5152 89
imp 5153 89
imp 3262 5154
imp 5155 89
imp 5156 89
imp 253 5157
imp 5158 89
imp 5159 89
imp 236 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 2850 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
spec 5172 1 1522
= 127 229
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
imp 227 5180
imp 5181 89
= 127 246
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 244 5187
imp 5188 89
= 611 269
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 266 5194
imp 5195 89
= 611 284
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 282 5201
imp 5202 89
= 611 302
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 300 5208
imp 5209 89
imp 5203 5210
imp 5196 5211
imp 1092 5212
all 5213
all 5214
all 5215
= 169 1099
imp 5217 89
all 5218
imp 5219 89
+ 1104 17
= 127 5221
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 5220 5226
imp 5227 89
imp 5228 89
imp 5216 5229
imp 5230 89
imp 5231 89
imp 5189 5232
imp 5233 89
imp 5234 89
imp 5182 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
spec 2614 17 1522
= 216 4950
imp 5242 89
all 5243
imp 5244 89
+ 4955 0
= 112 5246
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
imp 5245 5251
imp 5252 89
= 238 4806
imp 5254 89
all 5255
imp 5256 89
+ 4811 51
= 112 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5257 5263
imp 5264 89
= 169 491
imp 5266 89
all 5267
imp 5268 89
* 1 491
+ 5270 17
= 604 5271
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 5269 5276
imp 5277 89
* 255 267
s 5279
= 7 5280
imp 5281 89
all 5282
imp 5283 89
* 1 5280
+ 5285 5
= 604 5286
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 5284 5291
imp 5292 89
* 294 267
s 5294
= 293 5295
imp 5296 89
all 5297
imp 5298 89
* 1 5295
+ 5300 18
= 604 5301
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 5299 5306
imp 5307 89
imp 5293 5308
imp 5278 5309
imp 893 5310
all 5311
all 5312
all 5313
imp 5314 3848
imp 5315 89
imp 5316 89
imp 5265 5317
imp 5318 89
imp 5319 89
imp 5253 5320
imp 5321 89
spec 5238 5 1522
mp 5253 1522 1522
mp 5265 1522 1522
= 2454 1128
imp 5326 89
all 5327
imp 5328 89
* 653 604
s 5330
= 757 5331
imp 5332 89
all 5333
imp 5334 89
* 1 5331
+ 5336 112
= 611 5337
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 5335 5342
imp 5343 89
* 859 604
s 5345
= 7 5346
imp 5347 89
all 5348
imp 5349 89
* 1 5346
+ 5351 5
= 611 5352
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 5350 5357
imp 5358 89
* 1058 604
s 5360
= 4167 5361
imp 5362 89
all 5363
imp 5364 89
* 1 5361
+ 5366 135
= 611 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 5365 5372
imp 5373 89
imp 5359 5374
imp 5344 5375
imp 5329 5376
= 2465 2617
imp 5378 89
all 5379
imp 5380 89
* 655 611
s 5382
= 169 5383
imp 5384 89
all 5385
imp 5386 89
* 1 5383
+ 5388 17
= 782 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 5387 5394
imp 5395 89
* 941 611
s 5397
= 7 5398
imp 5399 89
all 5400
imp 5401 89
* 1 5398
+ 5403 5
= 782 5404
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 5402 5409
imp 5410 89
* 942 611
s 5412
= 293 5413
imp 5414 89
all 5415
imp 5416 89
* 1 5413
+ 5418 18
= 782 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 5417 5424
imp 5425 89
imp 5411 5426
imp 5396 5427
imp 5381 5428
all 5429
* 254 782
s 5431
= 169 5432
imp 5433 89
all 5434
imp 5435 89
* 1 5432
+ 5437 17
= 815 5438
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
imp 5436 5443
imp 5444 89
* 255 782
s 5446
= 7 5447
imp 5448 89
all 5449
imp 5450 89
* 1 5447
+ 5452 5
= 815 5453
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
imp 5451 5458
imp 5459 89
* 294 782
s 5461
= 293 5462
imp 5463 89
all 5464
imp 5465 89
* 1 5462
+ 5467 18
= 815 5468
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
imp 5466 5473
imp 5474 89
imp 5460 5475
imp 5445 5476
imp 3086 5477
all 5478
all 5479
spec 5480 17 1522
spec 5430 5 5481
spec 5377 1 5482
+ 782 1
= 5484 928
imp 5485 89
all 5486
imp 5487 89
= 2454 815
imp 5489 89
all 5490
imp 5491 89
= 4297 5
imp 5493 89
all 5494
imp 5495 89
imp 5496 2462
imp 5492 5497
spec 2476 611 2478
spec 5498 850 5499
mp 893 5500 1522
spec 102 611 1522
mp 5488 5501 5502
mp 1218 5483 5503
mp 5278 5504 1522
mp 5293 5505 1522
intro 5506
intro 5507
intro 5508
gen 5509
gen 5510
gen 5511
mp 5314 1522 5512
mp 3847 5513 1522
intro 5514
mp 5316 5325 5515
intro 5516
mp 5319 5324 5517
intro 5518
mp 5322 5323 5519
intro 5520
mp 5240 5241 5521
intro 5522
mp 2616 1522 5523
= 169 2533
imp 5525 89
all 5526
imp 5527 89
imp 620 372
imp 5528 5529
all 5530
all 5531
imp 5532 89
imp 5117 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
= 169 2618
imp 5541 89
all 5542
imp 5543 89
imp 5544 792
all 5545
all 5546
imp 5547 89
imp 3278 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 824 372
imp 775 5557
all 5558
all 5559
imp 5560 89
imp 771 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
all 5569
= 2578 784
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 781 5575
imp 5576 89
imp 5577 372
imp 775 5578
all 5579
all 5580
imp 5581 89
imp 771 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
all 5590
all 5591
spec 807 17 1522
spec 5592 5 5593
spec 5570 859 5594
spec 5556 3396 5595
+ 127 611
s 5597
+ 5598 1
= 5599 3265
imp 5600 89
all 5601
imp 5602 89
+ 3270 5597
= 17 5604
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 5603 5609
imp 5610 89
imp 5611 89
imp 3262 5612
imp 5613 89
imp 5614 89
imp 253 5615
imp 5616 89
imp 5617 89
imp 236 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 4243 311
all 5627
all 5628
all 5629
+ 267 782
s 5631
+ 5632 1
s 2533
* 5634 5
s 5635
= 5633 5636
imp 5637 89
all 5638
imp 5639 89
* 1 5636
+ 5641 5631
= 17 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5640 5647
imp 5648 89
imp 5649 89
imp 5630 5650
imp 5651 89
imp 5652 89
imp 253 5653
imp 5654 89
imp 5655 89
imp 236 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
= 112 229
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 227 5669
imp 5670 89
= 112 246
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 244 5676
imp 5677 89
= 604 284
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 282 5683
imp 5684 89
= 604 302
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 300 5690
imp 5691 89
imp 5685 5692
imp 4867 5693
imp 3258 5694
all 5695
all 5696
all 5697
= 112 5604
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 5603 5703
imp 5704 89
imp 5705 89
imp 5698 5706
imp 5707 89
imp 5708 89
imp 5678 5709
imp 5710 89
imp 5711 89
imp 5671 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
spec 5662 5 1522
spec 5715 1 1522
* 51 127
s 5720
= 216 5721
imp 5722 89
all 5723
imp 5724 89
* 1 5721
+ 5726 0
= 267 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 5725 5732
imp 5733 89
= 216 1049
imp 5735 89
all 5736
imp 5737 89
= 216 929
imp 5739 89
all 5740
imp 5741 89
* 51 267
s 5743
= 7 5744
imp 5745 89
all 5746
imp 5747 89
* 1 5744
+ 5749 5
= 604 5750
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
imp 5748 5755
imp 5756 89
imp 5757 4975
imp 5742 5758
spec 5531 0 1522
spec 5759 0 5760
spec 220 1097 1522
mp 5738 5761 5762
mp 5734 5763 1522
mp 236 1522 5764
* 237 127
s 5766
= 238 5767
imp 5768 89
all 5769
imp 5770 89
* 1 5767
+ 5772 51
= 267 5773
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
imp 5771 5778
imp 5779 89
= 238 1049
imp 5781 89
all 5782
imp 5783 89
= 238 929
imp 5785 89
all 5786
imp 5787 89
* 237 267
s 5789
= 7 5790
imp 5791 89
all 5792
imp 5793 89
* 1 5790
+ 5795 5
= 604 5796
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
imp 5794 5801
imp 5802 89
imp 5803 4831
imp 5788 5804
spec 5531 51 1522
spec 5805 51 5806
= 216 850
imp 5808 89
all 5809
imp 5810 89
= 238 6
imp 5812 89
all 5813
imp 5814 89
imp 391 5815
spec 175 51 1522
spec 5816 1097 5817
spec 220 604 1522
mp 5811 5818 5819
mp 5784 5807 5820
mp 5780 5821 1522
mp 253 1522 5822
= 17 815
imp 5824 89
* 294 611
s 5826
= 293 5827
imp 5828 89
all 5829
imp 5830 89
* 1 5827
+ 5832 18
= 782 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 5831 5838
imp 5839 89
+ 294 1
= 5841 2618
imp 5842 89
all 5843
imp 5844 89
+ 1058 1
= 5846 3254
imp 5847 89
all 5848
imp 5849 89
* 1058 782
s 5851
= 7 5852
imp 5853 89
all 5854
imp 5855 89
* 1 5852
+ 5857 5
= 815 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 5856 5863
imp 5864 89
* 1058 267
s 5866
= 7 5867
imp 5868 89
all 5869
imp 5870 89
* 1 5867
+ 5872 5
= 604 5873
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 5871 5878
imp 5879 89
imp 5865 5880
imp 5850 5881
= 169 4239
imp 5883 89
all 5884
imp 5885 89
* 168 815
s 5887
= 7 5888
imp 5889 89
all 5890
imp 5891 89
* 1 5888
+ 5893 5
= 2578 5894
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 5892 5899
imp 5900 89
imp 5901 620
imp 5886 5902
all 5903
spec 5904 2477 1522
spec 5882 8 5905
= 5846 6
imp 5907 89
all 5908
imp 5909 89
imp 2462 5910
spec 175 2477 1522
spec 5911 1128 5912
mp 3008 5913 1522
mp 5845 5906 5914
* 255 611
s 5916
= 7 5917
imp 5918 89
all 5919
imp 5920 89
* 1 5917
+ 5922 5
= 782 5923
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
imp 5921 5928
imp 5929 89
* 254 611
s 5931
= 169 5932
imp 5933 89
all 5934
imp 5935 89
* 1 5932
+ 5937 17
= 782 5938
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
imp 5936 5943
imp 5944 89
= 2454 3082
imp 5946 89
all 5947
imp 5948 89
* 653 782
s 5950
= 757 5951
imp 5952 89
all 5953
imp 5954 89
* 1 5951
+ 5956 112
= 815 5957
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
imp 5955 5962
imp 5963 89
* 859 782
s 5965
= 7 5966
imp 5967 89
all 5968
imp 5969 89
* 1 5966
+ 5971 5
= 815 5972
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
imp 5970 5977
imp 5978 89
= 4167 5852
imp 5980 89
all 5981
imp 5982 89
+ 5857 135
= 815 5984
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
imp 5983 5989
imp 5990 89
imp 5979 5991
imp 5964 5992
imp 5949 5993
= 2465 3176
imp 5995 89
all 5996
imp 5997 89
* 655 815
s 5999
= 169 6000
imp 6001 89
all 6002
imp 6003 89
* 1 6000
+ 6005 17
= 2578 6006
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
imp 6004 6011
imp 6012 89
* 941 815
s 6014
= 7 6015
imp 6016 89
all 6017
imp 6018 89
* 1 6015
+ 6020 5
= 2578 6021
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
imp 6019 6026
imp 6027 89
* 942 815
s 6029
= 293 6030
imp 6031 89
all 6032
imp 6033 89
* 1 6030
+ 6035 18
= 2578 6036
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 6034 6041
imp 6042 89
imp 6028 6043
imp 6013 6044
imp 5998 6045
all 6046
* 254 2578
s 6048
= 169 6049
imp 6050 89
all 6051
imp 6052 89
* 1 6049
+ 6054 17
= 2785 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6053 6060
imp 6061 89
* 255 2578
s 6063
= 7 6064
imp 6065 89
all 6066
imp 6067 89
* 1 6064
+ 6069 5
= 2785 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 6068 6075
imp 6076 89
* 294 2578
s 6078
= 293 6079
imp 6080 89
all 6081
imp 6082 89
* 1 6079
+ 6084 18
= 2785 6085
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 6083 6090
imp 6091 89
imp 6077 6092
imp 6062 6093
imp 3337 6094
all 6095
all 6096
spec 6097 17 1522
spec 6047 5 6098
spec 5994 1 6099
mp 3008 6100 1522
= 757 2618
imp 6102 89
all 6103
imp 6104 89
all 5904
s 3333
= 169 6107
imp 6108 89
all 6109
imp 6110 89
* 168 2578
s 6112
= 7 6113
imp 6114 89
all 6115
imp 6116 89
* 1 6113
+ 6118 5
= 2785 6119
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 6117 6124
imp 6125 89
imp 6126 791
imp 6111 6127
all 6128
all 6129
= 654 3254
imp 6131 89
all 6132
imp 6133 89
* 653 267
s 6135
= 7 6136
imp 6137 89
all 6138
imp 6139 89
* 1 6136
+ 6141 5
= 604 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 6140 6147
imp 6148 89
= 7 5951
imp 6150 89
all 6151
imp 6152 89
+ 5956 5
= 815 6154
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6153 6159
imp 6160 89
imp 6149 6161
imp 6134 6162
imp 6130 6163
s 3555
= 169 6165
imp 6166 89
all 6167
imp 6168 89
* 168 2785
s 6170
= 7 6171
imp 6172 89
all 6173
imp 6174 89
* 1 6171
+ 6176 5
= 3137 6177
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
imp 6175 6182
imp 6183 89
imp 6184 824
imp 6169 6185
all 6186
all 6187
imp 620 5901
imp 5886 6189
imp 6188 6190
all 6191
* 168 3137
s 6193
= 7 6194
imp 6195 89
all 6196
imp 6197 89
* 1 6194
+ 6199 5
= 3294 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 6198 6205
imp 6206 89
imp 6207 5901
imp 603 6208
all 6209
all 6210
imp 791 6126
imp 832 6212
imp 6211 6213
all 6214
all 6215
* 168 3294
s 6217
= 7 6218
imp 6219 89
all 6220
imp 6221 89
* 1 6218
+ 6223 5
= 3485 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
imp 6222 6229
imp 6230 89
= 2785 613
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 610 6236
imp 6237 89
imp 6231 6238
imp 603 6239
all 6240
all 6241
= 815 735
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 733 6247
imp 6248 89
imp 6249 6184
imp 832 6250
imp 6242 6251
all 6252
all 6253
all 6254
* 168 3485
s 6256
= 7 6257
imp 6258 89
all 6259
imp 6260 89
v n15
* 1 6257
+ 6263 5
= 6262 6264
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
imp 6261 6269
imp 6270 89
imp 6271 620
imp 603 6272
all 6273
all 6274
imp 839 6207
imp 832 6276
imp 6275 6277
all 6278
all 6279
all 6280
all 6281
v n16
= 6283 817
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 814 6288
imp 6289 89
imp 6290 620
imp 603 6291
all 6292
all 6293
= 3485 613
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
imp 610 6299
imp 6300 89
imp 839 6301
imp 832 6302
imp 6294 6303
all 6304
all 6305
all 6306
all 6307
all 6308
spec 848 611 1522
spec 6309 604 6310
spec 6282 127 6311
spec 6255 112 6312
spec 6216 2533 6313
spec 6192 17 6314
spec 6164 5 6315
mp 6106 6316 1522
= 757 255
imp 6318 89
all 6319
imp 6320 89
= 654 859
imp 6322 89
all 6323
imp 6324 89
= 654 5
imp 6326 89
all 6327
imp 6328 89
imp 2462 6329
imp 6325 6330
= 2728 17
imp 6332 89
all 6333
imp 6334 89
= 2728 5
imp 6336 89
all 6337
imp 6338 89
imp 108 6339
imp 6335 6340
all 6341
spec 125 168 1522
spec 6342 2477 6343
spec 6331 2533 6344
spec 102 168 1522
mp 6321 6345 6346
mp 2622 6347 1522
mp 6105 6317 6348
mp 276 6349 1522
mp 5945 6101 6350
= 2454 3254
imp 6352 89
all 6353
imp 6354 89
* 859 267
s 6356
= 7 6357
imp 6358 89
all 6359
imp 6360 89
* 1 6357
+ 6362 5
= 604 6363
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 6361 6368
imp 6369 89
imp 6370 5979
imp 6355 6371
imp 6130 6372
spec 6192 168 6314
spec 6373 1 6374
mp 6106 6375 1522
mp 2622 6376 1522
mp 291 6377 1522
mp 5930 6351 6378
mp 5840 5915 6379
intro 6380
= 757 2578
imp 6382 89
all 6383
imp 6384 89
= 2454 6
imp 6386 89
all 6387
imp 6388 89
imp 6329 6389
spec 175 168 1522
spec 6390 815 6391
= 113 2578
imp 6393 89
all 6394
imp 6395 89
imp 3696 89
imp 6397 6329
imp 727 6398
spec 210 17 1522
spec 6399 815 6400
= 757 2617
imp 6402 89
all 6403
imp 6404 89
= 654 6
imp 6406 89
all 6407
imp 6408 89
imp 6409 727
spec 414 17 1522
spec 6410 815 6411
imp 6389 6329
spec 414 168 1522
spec 6413 1128 6414
mp 2622 6415 1522
mp 6405 6412 6416
mp 6396 6401 6417
mp 5825 6418 1522
mp 6385 6392 6419
mp 3008 6381 6420
mp 309 1522 6421
intro 6422
s 3390
+ 6424 1
s 6
s 6426
* 6427 267
s 6428
= 6425 6429
imp 6430 89
all 6431
imp 6432 89
* 1 6429
+ 6434 3390
= 604 6435
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
imp 6433 6440
imp 6441 89
subst 3641 17 815 1522 3710
+ 5 17
s 6444
+ 6445 1
s 3254
* 6447 267
s 6448
= 6446 6449
imp 6450 89
all 6451
imp 6452 89
* 1 6449
+ 6454 6444
= 604 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 6453 6460
imp 6461 89
* 2617 127
s 6463
= 169 6464
imp 6465 89
all 6466
imp 6467 89
* 1 6464
+ 6469 17
= 267 6470
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 6468 6475
imp 6476 89
= 3399 6464
imp 6478 89
all 6479
imp 6480 89
+ 6469 604
= 267 6482
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6481 6487
imp 6488 89
* 3082 267
s 6490
= 3427 6491
imp 6492 89
all 6493
imp 6494 89
* 1 6491
+ 6496 611
= 604 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6495 6502
imp 6503 89
= 7 6491
imp 6505 89
all 6506
imp 6507 89
+ 6496 5
= 604 6509
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 6508 6514
imp 6515 89
imp 6516 3389
imp 6504 6517
* 3176 604
s 6519
= 169 6520
imp 6521 89
all 6522
imp 6523 89
* 1 6520
+ 6525 17
= 611 6526
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 6524 6531
imp 6532 89
= 7 6520
imp 6534 89
all 6535
imp 6536 89
+ 6525 5
= 611 6538
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 6537 6543
imp 6544 89
imp 6545 104
imp 6533 6546
all 6547
= 7 5932
imp 6549 89
all 6550
imp 6551 89
+ 5937 5
= 782 6553
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 6552 6558
imp 6559 89
imp 6560 104
imp 5945 6561
all 6562
all 6563
= 815 269
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 266 6569
imp 6570 89
= 815 709
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 708 6576
imp 6577 89
imp 6578 104
imp 6571 6579
all 6580
all 6581
all 6582
spec 722 127 1522
spec 6583 112 6584
spec 6564 815 6585
spec 6548 267 6586
spec 6518 5 6587
* 2617 611
s 6589
= 3399 6590
imp 6591 89
all 6592
imp 6593 89
* 1 6590
+ 6595 604
= 782 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 6594 6601
imp 6602 89
= 4329 2618
imp 6604 89
all 6605
imp 6606 89
= 4363 3254
imp 6608 89
all 6609
imp 6610 89
* 3082 782
s 6612
= 7 6613
imp 6614 89
all 6615
imp 6616 89
* 1 6613
+ 6618 5
= 815 6619
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
imp 6617 6624
imp 6625 89
imp 6626 6516
imp 6611 6627
spec 5904 815 1522
spec 6628 267 6629
= 4363 3082
imp 6631 89
all 6632
imp 6633 89
imp 4371 4371
imp 6634 6635
+ 3176 1
= 6637 17
imp 6638 89
all 6639
imp 6640 89
= 6637 5
imp 6642 89
all 6643
imp 6644 89
imp 108 6645
imp 6641 6646
all 6647
spec 125 1128 1522
spec 6648 1128 6649
spec 6636 2533 6650
spec 92 1128 1522
mp 4360 6651 6652
spec 102 1128 1522
mp 6607 6653 6654
mp 6607 6630 6655
mp 6603 6656 1522
mp 6489 6588 6657
* 6 267
s 6659
= 757 6660
imp 6661 89
all 6662
imp 6663 89
* 1 6660
+ 6665 112
= 604 6666
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
imp 6664 6671
imp 6672 89
subst 6673 17 815 1522 1522
mp 6477 6658 6674
+ 611 5
s 6676
+ 6677 1
= 6678 6449
imp 6679 89
all 6680
imp 6681 89
+ 6454 6676
= 604 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 6682 6688
imp 6689 89
* 2618 127
s 6691
= 7 6692
imp 6693 89
all 6694
imp 6695 89
* 1 6692
+ 6697 5
= 267 6698
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
imp 6696 6703
imp 6704 89
= 4316 6692
imp 6706 89
all 6707
imp 6708 89
+ 6697 815
= 267 6710
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 6709 6715
imp 6716 89
* 3254 267
s 6718
= 4329 6719
imp 6720 89
all 6721
imp 6722 89
* 1 6719
+ 6724 2578
= 604 6725
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 6723 6730
imp 6731 89
= 7 6719
imp 6733 89
all 6734
imp 6735 89
+ 6724 5
= 604 6737
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
imp 6736 6742
imp 6743 89
= 815 1
imp 6744 6745
imp 6732 6746
* 4239 604
s 6748
= 169 6749
imp 6750 89
all 6751
imp 6752 89
* 1 6749
+ 6754 17
= 611 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6753 6760
imp 6761 89
= 7 6749
imp 6763 89
all 6764
imp 6765 89
+ 6754 5
= 611 6767
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
imp 6766 6772
imp 6773 89
imp 6774 104
imp 6762 6775
all 6776
spec 6564 1128 6585
spec 6777 782 6778
spec 6747 1 6779
* 2618 611
s 6781
= 4316 6782
imp 6783 89
all 6784
imp 6785 89
* 1 6782
+ 6787 815
= 782 6788
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
imp 6786 6793
imp 6794 89
+ 2618 1
= 6796 2618
imp 6797 89
all 6798
imp 6799 89
+ 3254 1
= 6801 3254
imp 6802 89
all 6803
imp 6804 89
* 3254 782
s 6806
= 7 6807
imp 6808 89
all 6809
imp 6810 89
* 1 6807
+ 6812 5
= 815 6813
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
imp 6811 6818
imp 6819 89
imp 6820 6744
imp 6805 6821
spec 5904 1128 1522
spec 6822 782 6823
spec 92 2533 1522
mp 6800 6824 6825
mp 6795 6826 1522
mp 6717 6780 6827
* 6426 267
s 6829
= 169 6830
imp 6831 89
all 6832
imp 6833 89
* 1 6830
+ 6835 17
= 604 6836
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
imp 6834 6841
imp 6842 89
subst 6843 17 815 1522 1522
mp 6705 6828 6844
subst 6690 782 1 6845 1522
subst 6462 267 5 6675 6846
subst 6442 815 17 6443 6847
mp 309 1522 6848
intro 6849
mp 5825 6423 6850
intro 6851
dne 6852
intro 6853
intro 6854
intro 6855
gen 6856
gen 6857
gen 6858
mp 2626 1522 6859
mp 5117 6860 1522
intro 6861
mp 5120 5823 6862
intro 6863
mp 5123 5765 6864
intro 6865
mp 5126 5719 6866
intro 6867
mp 5717 5718 6868
intro 6869
intro 6870
mp 5532 1522 1522
intro 6872
intro 6873
mp 5534 1522 6874
intro 6875
dne 6876
mp 5532 6871 6877
intro 6878
mp 5117 1522 1522
intro 6880
intro 6881
mp 5534 1522 6882
intro 6883
dne 6884
mp 5117 6879 6885
intro 6886
mp 5535 6887 1522
mp 5664 1522 6888
intro 6889
gen 6890
mp 5537 1522 6891
intro 6892
dne 6893
mp 5626 1522 6894
intro 6895
gen 6896
mp 5540 5596 6897
intro 6898
dne 6899
mp 5132 5524 6900
intro 6901
mp 5135 5175 6902
intro 6903
mp 5174 1522 6904
intro 6905
gen 6906
mp 3849 3863 6907
intro 6908
dne 6909
intro 6910
mp 874 1522 1522
intro 6912
intro 6913
mp 876 1522 6914
intro 6915
dne 6916
mp 874 6911 6917
intro 6918
mp 858 1522 1522
intro 6920
intro 6921
mp 876 1522 6922
intro 6923
dne 6924
mp 858 6919 6925
intro 6926
mp 877 1522 1522
intro 6928
intro 6929
mp 879 1522 6930
intro 6931
dne 6932
mp 877 6927 6933
intro 6934
mp 879 1522 4763
intro 6936
dne 6937
mp 253 6935 6938
intro 6939
mp 880 1522 1522
intro 6941
intro 6942
mp 882 1522 6943
intro 6944
dne 6945
mp 880 6940 6946
intro 6947
mp 882 1522 4779
intro 6949
dne 6950
mp 236 6948 6951
intro 6952
mp 883 6953 1522
mp 5138 1522 6954
intro 6955
gen 6956
mp 885 1522 6957
intro 6958
dne 6959
mp 5102 1522 6960
intro 6961
gen 6962
mp 888 1522 6963
intro 6964
dne 6965
intro 6966
gen 6967
gen 6968
mp 981 5069 6969
intro 6970
imp 6560 89
all 6972
imp 824 89
all 6974
imp 6975 89
= 2578 365
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
imp 354 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
all 6986
spec 382 604 1522
spec 6987 267 6988
spec 6976 5 6989
= 7 491
imp 6991 89
all 6992
imp 6993 89
+ 5270 5
= 604 6995
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
imp 6994 7000
imp 7001 89
= 169 5331
imp 7003 89
all 7004
imp 7005 89
+ 5336 17
= 611 7007
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 7006 7012
imp 7013 89
= 7 5331
imp 7015 89
all 7016
imp 7017 89
+ 5336 5
= 611 7019
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 7018 7024
imp 7025 89
imp 7026 104
imp 7014 7027
= 7 5383
imp 7029 89
all 7030
imp 7031 89
+ 5388 5
= 782 7033
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 7032 7038
imp 7039 89
imp 7040 104
imp 5396 7041
all 7042
= 7 5432
imp 7044 89
all 7045
imp 7046 89
+ 5437 5
= 815 7048
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
imp 7047 7053
imp 7054 89
imp 7055 104
imp 5445 7056
all 7057
all 7058
= 2578 269
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
imp 266 7064
imp 7065 89
= 2578 709
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
imp 708 7071
imp 7072 89
imp 7073 104
imp 7066 7074
all 7075
all 7076
all 7077
spec 722 267 1522
spec 7078 127 7079
spec 7059 17 7080
spec 7043 1 7081
spec 7028 5 7082
= 757 127
imp 7084 89
all 7085
imp 7086 89
= 654 267
imp 7088 89
all 7089
imp 7090 89
imp 6161 7026
imp 7091 7092
imp 5901 791
imp 775 7094
all 7095
spec 7096 17 1522
spec 7093 1 7097
mp 7087 7098 1522
mp 6560 7099 1522
mp 7002 7083 7100
mp 5278 7101 1522
subst 6161 1 5 7102 1522
mp 5945 1522 7103
intro 7104
gen 7105
mp 6973 6990 7106
intro 7107
dne 7108
intro 7109
intro 7110
intro 7111
gen 7112
gen 7113
gen 7114
gen 7115
gen 7116
gen 7117
gen 7118
mp 849 6971 7119
intro 7120
imp 471 430
imp 391 7122
all 7123
+ 267 17
+ 7125 1
= 7126 5
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 7124 7131
imp 7132 89
imp 7133 89
imp 391 7134
imp 7135 89
imp 7136 89
all 7137
+ 604 112
+ 7139 1
= 7140 5
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
imp 433 7145
imp 7146 89
imp 7147 89
imp 391 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
spec 443 113 1522
spec 7153 5 7154
= 169 611
imp 7156 89
all 7157
imp 7158 89
imp 7159 5557
all 7160
all 7161
imp 7162 89
imp 1195 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 791 742
imp 775 7172
all 7173
all 7174
imp 7175 89
all 7176
+ 267 1
= 7178 5
imp 7179 89
all 7180
imp 7181 89
= 8 267
imp 7183 89
all 7184
imp 7185 89
imp 7186 430
imp 391 7187
all 7188
+ 604 1
= 7190 5
imp 7191 89
all 7192
imp 7193 89
imp 824 742
imp 7159 7195
all 7196
all 7197
imp 7198 89
all 7199
imp 7200 89
imp 7194 7201
imp 7189 7202
imp 391 7203
+ 611 1
= 7205 5
imp 7206 89
all 7207
imp 7208 89
imp 5901 742
imp 603 7210
all 7211
all 7212
imp 7213 89
all 7214
imp 7215 89
imp 7209 7216
imp 433 7217
imp 391 7218
all 7219
= 5484 5
imp 7221 89
all 7222
imp 7223 89
imp 6238 742
imp 603 7225
all 7226
all 7227
imp 7228 89
all 7229
imp 7230 89
imp 7224 7231
imp 433 7232
imp 391 7233
all 7234
all 7235
spec 755 127 1522
spec 7236 112 7237
spec 7220 17 7238
spec 7204 1 7239
mp 391 7240 1522
mp 7124 7241 1522
= 7178 7125
imp 7243 89
all 7244
imp 7245 89
= 7190 7139
imp 7247 89
all 7248
imp 7249 89
imp 7144 7194
imp 7250 7251
= 7205 17
imp 7253 89
all 7254
imp 7255 89
imp 108 7209
imp 7256 7257
all 7258
+ 127 5
spec 125 127 1522
spec 7259 7260 7261
spec 7252 1 7262
= 7260 7260
spec 7244 5 1522
refl 7260
law 7266
mp 7264 7265 7267
intro 7268
mp 7246 7263 7269
mp 7130 7270 1522
mp 7182 7242 7271
= 169 782
imp 7273 89
all 7274
imp 7275 89
imp 5901 372
imp 7276 7277
all 7278
all 7279
imp 7280 89
imp 2740 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
* 655 112
s 7290
= 654 7291
imp 7292 89
all 7293
imp 7294 89
* 1 7291
+ 7296 127
= 5 7297
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 7295 7302
imp 7303 89
= 7 488
imp 7305 89
all 7306
imp 7307 89
* 1 488
+ 7309 5
= 127 7310
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
imp 7308 7315
imp 7316 89
= 112 7310
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 7308 7322
imp 7323 89
imp 7317 7324
imp 7159 7325
all 7326
all 7327
imp 7328 89
imp 7304 7329
imp 7330 89
imp 7331 89
all 7332
imp 7186 523
imp 391 7334
all 7335
= 8 604
imp 7337 89
all 7338
imp 7339 89
imp 7340 589
imp 391 7341
all 7342
* 1097 127
s 7344
= 169 7345
imp 7346 89
all 7347
imp 7348 89
* 1 7345
+ 7350 17
= 5 7351
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 7349 7356
imp 7357 89
= 267 613
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
imp 610 7363
imp 7364 89
imp 7365 627
imp 7276 7366
all 7367
all 7368
imp 7369 89
imp 7358 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 426 7375
imp 7343 7376
imp 585 7377
imp 426 475
imp 391 7379
all 7380
= 5 5271
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 5269 7386
imp 7387 89
= 604 784
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
imp 781 7393
imp 7394 89
= 112 784
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
imp 781 7400
imp 7401 89
imp 7395 7402
imp 603 7403
all 7404
all 7405
imp 7406 89
imp 7388 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 471 7412
imp 7381 7413
imp 467 7414
all 7415
spec 643 1 1522
spec 642 5 7417
spec 7416 112 7418
spec 7378 17 7419
mp 387 7420 1522
mp 7336 7421 1522
= 7140 17
imp 7423 89
all 7424
imp 7425 89
= 113 7139
imp 7427 89
all 7428
imp 7429 89
+ 611 127
= 128 7431
imp 7432 89
all 7433
imp 7434 89
+ 7431 1
= 7436 5
imp 7437 89
all 7438
imp 7439 89
imp 7440 727
imp 7435 7441
= 7178 17
imp 7443 89
all 7444
imp 7445 89
imp 108 7182
imp 7446 7447
all 7448
spec 125 17 1522
spec 7449 7125 7450
spec 7442 5 7451
+ 17 267
= 7453 7125
spec 7428 267 1522
= 113 3396
spec 15 17 1522
spec 7456 267 7457
mp 7454 7455 7458
intro 7459
mp 7430 7452 7460
mp 7426 7461 1522
mp 117 7422 7462
= 3399 2588
imp 7464 89
all 7465
imp 7466 89
+ 2593 604
= 17 7468
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
imp 7467 7473
imp 7474 89
= 169 815
imp 7476 89
all 7477
imp 7478 89
imp 6126 372
imp 7479 7480
all 7481
all 7482
imp 7483 89
imp 7475 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
spec 7490 1 1522
imp 824 7324
imp 7159 7494
all 7495
all 7496
imp 7497 89
imp 7304 7498
imp 7499 89
spec 7284 17 1522
mp 7304 1522 1522
= 757 782
imp 7503 89
all 7504
imp 7505 89
= 267 4569
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
imp 4568 7511
imp 7512 89
= 127 4569
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 4568 7518
imp 7519 89
imp 7513 7520
imp 7506 7521
= 267 784
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 781 7527
imp 7528 89
imp 7395 7529
imp 7479 7530
all 7531
spec 7532 5 1522
spec 7522 1 7533
mp 7159 7534 1522
= 7 4245
imp 7536 89
all 7537
imp 7538 89
+ 4250 5
= 2578 7540
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
imp 7539 7545
imp 7546 89
imp 7547 7513
imp 7506 7548
imp 6126 7395
imp 7479 7550
all 7551
spec 7552 5 1522
spec 7549 1 7553
mp 7159 7554 1522
mp 824 7555 1522
mp 7317 7535 7556
intro 7557
intro 7558
gen 7559
gen 7560
mp 7497 7502 7561
intro 7562
mp 7500 7501 7563
intro 7564
mp 7286 7493 7565
intro 7566
intro 7567
mp 7328 1522 1522
intro 7569
intro 7570
mp 7330 1522 7571
intro 7572
dne 7573
mp 7328 7568 7574
intro 7575
intro 7502
intro 7577
mp 7330 1522 7578
intro 7579
dne 7580
mp 7304 7576 7581
intro 7582
mp 7331 7583 1522
mp 7492 1522 7584
intro 7585
gen 7586
mp 7333 7463 7587
intro 7588
dne 7589
mp 7289 1522 7590
intro 7591
gen 7592
mp 7177 7272 7593
intro 7594
dne 7595
intro 7596
mp 7130 1522 1522
intro 7598
intro 7599
mp 7132 1522 7600
intro 7601
dne 7602
mp 7130 7597 7603
intro 7604
mp 7124 1522 1522
intro 7606
intro 7607
mp 7132 1522 7608
intro 7609
dne 7610
mp 7124 7605 7611
intro 7612
mp 7133 1522 1522
intro 7614
intro 7615
mp 7135 1522 7616
intro 7617
dne 7618
mp 7133 7613 7619
intro 7620
mp 391 1522 1522
intro 7622
intro 7623
mp 7135 1522 7624
intro 7625
dne 7626
mp 391 7621 7627
intro 7628
mp 7136 7629 1522
mp 7171 1522 7630
intro 7631
gen 7632
mp 7138 7155 7633
intro 7634
dne 7635
gen 7636
gen 7637
gen 7638
gen 7639
mp 808 7121 7640
intro 7641
= 169 127
imp 7643 89
all 7644
imp 7645 89
imp 791 7324
imp 7646 7647
all 7648
all 7649
imp 7650 89
all 7651
imp 7652 89
imp 426 7653
all 7654
= 25 17
imp 7656 89
all 7657
imp 7658 89
spec 7654 5 1522
spec 92 5 1522
mp 7659 7660 7661
intro 7662
= 169 653
imp 7664 89
all 7665
imp 7666 89
imp 7667 7647
all 7668
all 7669
imp 7670 89
all 7671
imp 7672 89
imp 530 7673
imp 7654 7674
all 7675
= 2 17
imp 7677 89
all 7678
imp 7679 89
= 169 0
imp 7681 89
all 7682
imp 7683 89
imp 7684 743
all 7685
all 7686
imp 7687 89
all 7688
imp 7689 89
imp 7680 7690
ind 7654
= 604 7310
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 7308 7697
imp 7698 89
= 0 365
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 354 7704
imp 7705 89
imp 7699 7706
imp 7684 7707
all 7708
all 7709
spec 7688 0 1522
= 169 17
imp 7712 89
all 7713
imp 7714 89
spec 181 5 1522
= 757 0
imp 7717 89
all 7718
imp 7719 89
= 757 5
imp 7721 89
all 7722
imp 7723 89
imp 97 7724
imp 7720 7725
= 654 17
imp 7727 89
all 7728
imp 7729 89
imp 108 6329
imp 7730 7731
all 7732
spec 125 6 1522
spec 7733 0 7734
spec 7726 5 7735
mp 7684 7736 1522
spec 97 5 1522
mp 7680 7737 7738
mp 7715 7716 7739
intro 7740
dne 7741
intro 7742
intro 7743
gen 7744
gen 7745
mp 7710 7711 7746
intro 7747
intro 7748
mp 7691 7692 7749
mp 426 1522 1522
= 169 655
imp 7752 89
all 7753
imp 7754 89
imp 824 627
imp 7755 7756
all 7757
all 7758
imp 7759 89
all 7760
imp 7761 89
imp 4576 89
all 7763
imp 791 89
all 7765
imp 7766 89
= 815 365
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
imp 354 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
all 7777
spec 382 267 1522
spec 7778 127 7779
spec 7767 5 7780
= 169 1097
imp 7782 89
all 7783
imp 7784 89
imp 5901 7402
imp 7785 7786
all 7787
all 7788
imp 7789 89
all 7790
imp 7791 89
= 169 6136
imp 7793 89
all 7794
imp 7795 89
+ 6141 17
= 5 7797
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
imp 7796 7802
imp 7803 89
imp 7529 7402
imp 775 7805
all 7806
all 7807
imp 7808 89
imp 7804 7809
imp 7810 89
imp 7811 89
all 7812
= 216 267
imp 7814 89
all 7815
imp 7816 89
= 59 604
imp 7818 89
all 7819
imp 7820 89
imp 7186 7821
imp 391 7822
all 7823
* 655 604
s 7825
= 169 7826
imp 7827 89
all 7828
imp 7829 89
* 1 7826
+ 7831 17
= 5 7832
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
imp 7830 7837
imp 7838 89
= 604 817
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
imp 814 7844
imp 7845 89
= 112 817
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 814 7851
imp 7852 89
imp 7846 7853
imp 7159 7854
all 7855
all 7856
imp 7857 89
imp 7839 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7186 7863
imp 7824 7864
imp 7817 7865
= 216 604
imp 7867 89
all 7868
imp 7869 89
= 59 611
imp 7871 89
all 7872
imp 7873 89
imp 426 7874
imp 391 7875
all 7876
= 5 5938
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
imp 5936 7882
imp 7883 89
= 611 5894
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
imp 5892 7889
imp 7890 89
= 112 5894
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 5892 7896
imp 7897 89
imp 7891 7898
imp 603 7899
all 7900
all 7901
imp 7902 89
imp 7884 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7340 7908
imp 7877 7909
imp 7870 7910
all 7911
= 782 613
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
imp 610 7917
imp 7918 89
imp 7919 627
imp 603 7920
all 7921
all 7922
imp 7923 89
imp 599 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
imp 426 7929
imp 592 7930
imp 585 7931
all 7932
all 7933
spec 643 5 1522
spec 7934 112 7935
spec 7912 17 7936
spec 7866 1 7937
mp 467 7938 1522
= 8 611
imp 7940 89
all 7941
imp 7942 89
imp 7943 7821
imp 391 7944
spec 7945 1 1522
mp 391 7946 1522
= 128 604
imp 7948 89
all 7949
imp 7950 89
= 25 267
imp 7952 89
all 7953
imp 7954 89
imp 7182 108
imp 7955 7956
spec 125 1 1522
spec 124 112 7958
spec 7957 267 7959
mp 471 7960 1522
mp 7951 7961 1522
mp 7340 7947 7962
intro 7963
intro 7964
gen 7965
mp 478 7939 7966
= 7205 127
imp 7968 89
all 7969
imp 7970 89
= 25 782
imp 7972 89
all 7973
imp 7974 89
imp 7224 108
imp 7975 7976
spec 124 604 7958
spec 7977 112 7978
= 7 4137
imp 7980 89
all 7981
imp 7982 89
+ 4142 5
= 782 7984
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
imp 7983 7989
imp 7990 89
= 8 782
imp 7992 89
all 7993
imp 7994 89
imp 7991 7995
= 8 815
imp 7997 89
all 7998
imp 7999 89
imp 824 8000
all 8001
= 8 2578
imp 8003 89
all 8004
imp 8005 89
imp 6983 8006
all 8007
all 8008
spec 648 604 1522
spec 8009 267 8010
spec 8002 17 8011
spec 7996 1 8012
mp 4576 8013 1522
mp 7943 7979 8014
mp 7971 8015 1522
mp 471 7967 8016
= 169 850
imp 8018 89
all 8019
imp 8020 89
imp 6126 7853
imp 8021 8022
all 8023
all 8024
imp 8025 89
all 8026
imp 8027 89
spec 8026 1 1522
= 5 267
imp 8030 89
= 757 611
imp 8032 89
all 8033
imp 8034 89
= 604 7048
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 7047 8040
imp 8041 89
= 127 7048
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 7047 8047
imp 8048 89
imp 8042 8049
imp 8035 8050
= 267 5894
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
imp 5892 8056
imp 8057 89
imp 7891 8058
imp 7276 8059
all 8060
spec 8061 5 1522
spec 8051 1 8062
mp 775 8063 1522
= 7 6049
imp 8065 89
all 8066
imp 8067 89
+ 6054 5
= 2785 8069
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
imp 8068 8074
imp 8075 89
imp 8076 8042
imp 8035 8077
imp 6184 7891
imp 7276 8079
all 8080
spec 8081 5 1522
spec 8078 1 8082
mp 775 8083 1522
mp 5901 8084 1522
mp 7529 8064 8085
intro 8086
= 25 604
imp 8088 89
all 8089
imp 8090 89
imp 2970 89
imp 8092 7724
imp 121 8093
spec 210 5 1522
spec 8094 267 8095
= 757 6
imp 8097 89
all 8098
imp 8099 89
imp 8100 121
spec 414 5 1522
spec 8101 267 8102
mp 7785 8103 1522
mp 8091 8096 8104
mp 8031 8105 1522
mp 775 8087 8106
mp 7402 1522 8107
intro 8108
* 6 782
s 8110
= 169 8111
imp 8112 89
all 8113
imp 8114 89
* 1 8111
+ 8116 17
= 127 8117
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
imp 8115 8122
imp 8123 89
= 1 17
refl 5
law 8126
subst 8125 5 267 1522 8127
* 1097 815
s 8129
= 7 8130
imp 8131 89
all 8132
imp 8133 89
* 1 8130
+ 8135 5
= 2578 8136
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
imp 8134 8141
imp 8142 89
* 850 782
s 8144
= 7 8145
imp 8146 89
all 8147
imp 8148 89
* 1 8145
+ 8150 5
= 127 8151
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
imp 8149 8156
imp 8157 89
= 654 8130
imp 8159 89
all 8160
imp 8161 89
+ 8135 127
= 2578 8163
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
imp 8162 8168
imp 8169 89
* 850 2578
s 8171
= 2728 8172
imp 8173 89
all 8174
imp 8175 89
* 1 8172
+ 8177 267
= 2785 8178
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 8176 8183
imp 8184 89
= 7 8172
imp 8186 89
all 8187
imp 8188 89
+ 8177 5
= 2785 8190
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 8189 8195
imp 8196 89
imp 8197 3482
imp 8185 8198
* 928 2785
s 8200
= 169 8201
imp 8202 89
all 8203
imp 8204 89
* 1 8201
+ 8206 17
= 3137 8207
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 8205 8212
imp 8213 89
= 7 8201
imp 8215 89
all 8216
imp 8217 89
+ 8206 5
= 3137 8219
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
imp 8218 8224
imp 8225 89
imp 8226 104
imp 8214 8227
all 8228
* 254 3137
s 8230
= 169 8231
imp 8232 89
all 8233
imp 8234 89
* 1 8231
+ 8236 17
= 3294 8237
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
imp 8235 8242
imp 8243 89
= 7 8231
imp 8245 89
all 8246
imp 8247 89
+ 8236 5
= 3294 8249
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
imp 8248 8254
imp 8255 89
imp 8256 104
imp 8244 8257
all 8258
all 8259
= 3485 269
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
imp 266 8265
imp 8266 89
= 3485 709
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
imp 708 8272
imp 8273 89
imp 8274 104
imp 8267 8275
all 8276
all 8277
all 8278
spec 722 815 1522
spec 8279 782 8280
spec 8260 267 8281
spec 8229 112 8282
spec 8199 1 8283
mp 8170 8284 1522
mp 8143 8285 1522
subst 8158 112 1 8286 1522
intro 8287
* 6 2578
s 8289
= 169 8290
imp 8291 89
all 8292
imp 8293 89
* 1 8290
+ 8295 17
= 2785 8296
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
imp 8294 8301
imp 8302 89
= 1 604
refl 267
law 8305
subst 8304 267 5 8128 8306
subst 8303 5 267 8307 1522
mp 8143 8288 8308
subst 8124 267 5 8128 8309
mp 7402 1522 8310
intro 8311
mp 8031 8109 8312
intro 8313
dne 8314
intro 8315
intro 8316
gen 8317
gen 8318
mp 7789 8029 8319
intro 8320
intro 8321
mp 7808 1522 1522
intro 8323
intro 8324
mp 7810 1522 8325
intro 8326
dne 8327
mp 7808 8322 8328
intro 8329
mp 7804 1522 1522
intro 8331
intro 8332
mp 7810 1522 8333
intro 8334
dne 8335
mp 7804 8330 8336
intro 8337
mp 7811 8338 1522
mp 8028 1522 8339
intro 8340
gen 8341
mp 7813 8017 8342
intro 8343
dne 8344
mp 7792 1522 8345
intro 8346
gen 8347
mp 7764 7781 8348
intro 8349
dne 8350
mp 7762 1522 8351
intro 8352
gen 8353
mp 7652 7751 8354
intro 8355
dne 8356
intro 8357
= 25 168
imp 8359 89
all 8360
imp 8361 89
imp 186 108
imp 8362 8363
spec 124 193 7958
spec 8364 17 8365
spec 102 1 1522
mp 102 8366 8367
mp 530 8368 1522
mp 426 8358 8369
intro 8370
intro 8371
gen 8372
mp 7676 7750 8373
mp 7655 7663 8374
intro 8375
intro 8376
intro 8377
gen 8378
gen 8379
gen 8380
gen 8381
mp 756 7642 8382
intro 8383
+ 562 5
= 8385 267
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 708 8390
imp 8391 89
+ 562 17
= 8393 267
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
imp 266 8398
imp 8399 89
= 757 6136
imp 8401 89
all 8402
imp 8403 89
* 6136 1
+ 8405 112
= 8406 604
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 8404 8411
imp 8412 89
+ 8405 5
= 8414 604
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
imp 6140 8419
imp 8420 89
imp 8421 2970
imp 8413 8422
* 7826 1
+ 8424 17
= 8425 611
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
imp 7830 8430
imp 8431 89
= 7 7826
imp 8433 89
all 8434
imp 8435 89
+ 8424 5
= 8437 611
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 8436 8442
imp 8443 89
imp 8444 104
imp 8432 8445
all 8446
= 679 782
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
imp 678 8452
imp 8453 89
= 336 782
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
imp 334 8459
imp 8460 89
imp 8461 104
imp 8454 8462
all 8463
all 8464
spec 698 127 1522
spec 8465 349 8466
spec 8447 5 8467
spec 8423 1 8468
imp 6149 8421
* 606 1
+ 8471 5
= 8472 611
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
imp 610 8477
imp 8478 89
imp 620 8479
all 8480
= 782 365
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 354 8486
imp 8487 89
= 356 782
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 354 8493
imp 8494 89
imp 8488 8495
all 8496
all 8497
spec 703 127 1522
spec 8498 112 8499
spec 8481 17 8500
spec 8470 5 8501
mp 276 8502 1522
mp 8400 8469 8503
spec 8470 1 8501
mp 716 8505 1522
mp 8392 8504 8506
intro 8507
intro 8508
gen 8509
gen 8510
gen 8511
gen 8512
gen 8513
mp 723 8384 8514
intro 8515
mp 354 1522 1522
intro 8517
intro 8518
mp 371 1522 8519
intro 8520
dne 8521
mp 354 1522 8522
mp 369 1522 1522
intro 8524
intro 8525
mp 371 1522 8526
intro 8527
dne 8528
spec 8395 1 1522
* 262 5
+ 8531 17
= 8532 1
subst 3392 127 365 1522 3394
= 8532 42
= 562 268
spec 66 350 1522
spec 8536 1 8537
refl 356
law 8539
subst 8535 355 364 8538 8540
subst 8533 365 127 8534 8541
mp 357 8530 8542
intro 8543
mp 8397 1522 8544
intro 8545
gen 8546
mp 368 8529 8547
intro 8548
dne 8549
mp 360 8523 8550
intro 8551
intro 8552
gen 8553
gen 8554
gen 8555
gen 8556
mp 704 8516 8557
intro 8558
imp 665 89
all 8560
+ 660 17
= 661 8562
+ 1 127
= 8564 3396
imp 8565 3387
+ 1 267
= 8567 13
= 267 5
imp 8568 8569
all 8570
spec 46 112 1522
spec 8571 17 8572
spec 8566 660 8573
+ 3833 127
= 8575 1
* 655 1
+ 8577 112
+ 3833 112
= 8578 8579
imp 426 2970
imp 121 8581
spec 214 5 1522
spec 8582 1 8583
= 757 655
imp 8585 89
all 8586
imp 8587 89
= 654 1097
imp 8589 89
all 8590
imp 8591 89
+ 898 112
= 8593 604
+ 8577 127
= 8595 604
imp 8596 204
imp 8594 8597
imp 8592 8598
= 2728 850
imp 8600 89
all 8601
imp 8602 89
+ 1098 127
= 8604 611
* 1097 1
+ 8606 267
= 8607 611
imp 8608 204
imp 8605 8609
imp 8603 8610
all 8611
= 3399 928
imp 8613 89
all 8614
imp 8615 89
+ 2587 267
= 8617 782
* 850 1
+ 8619 17
= 8620 782
imp 8621 204
imp 8618 8622
imp 8616 8623
all 8624
all 8625
= 654 1128
imp 8627 89
all 8628
imp 8629 89
+ 2794 112
= 8631 815
* 928 1
+ 8633 17
= 8634 815
imp 8635 204
imp 8632 8636
imp 8630 8637
all 8638
all 8639
all 8640
= 661 2578
= 664 2578
imp 8643 204
imp 8642 8644
imp 659 8645
all 8646
all 8647
all 8648
all 8649
spec 673 267 1522
spec 8650 127 8651
spec 8641 17 8652
spec 8626 112 8653
spec 8612 1 8654
spec 8599 5 8655
mp 8588 8656 1522
mp 665 8657 1522
mp 662 8658 1522
mp 108 8584 8659
= 2728 1097
imp 8661 89
all 8662
imp 8663 89
= 8575 604
= 8578 604
imp 8666 426
imp 8665 8667
imp 8664 8668
= 3399 850
imp 8670 89
all 8671
imp 8672 89
+ 1098 267
= 8674 611
+ 8606 127
= 8676 611
imp 8677 204
imp 8675 8678
imp 8673 8679
all 8680
= 3427 928
imp 8682 89
all 8683
imp 8684 89
+ 2587 604
= 8686 782
imp 8687 8622
imp 8685 8688
all 8689
all 8690
spec 8641 112 8652
spec 8691 17 8692
spec 8681 5 8693
spec 8669 1 8694
mp 659 8695 1522
mp 662 8696 1522
mp 665 8697 1522
mp 204 8660 8698
subst 8125 5 1 8699 8127
subst 2971 1 5 8700 2975
refl 8562
law 8702
subst 8580 5 1 8701 8703
= 1 8593
refl 664
law 8706
subst 8705 664 267 1522 8707
subst 3389 664 8562 8704 8708
subst 8576 267 8562 8709 1522
mp 8563 8574 8710
mp 3136 1522 8711
intro 8712
gen 8713
mp 8561 1522 8714
intro 8715
dne 8716
mp 37 1522 8717
intro 8718
gen 8719
mp 682 1522 8720
intro 8721
dne 8722
intro 8723
mp 690 1522 1522
intro 8725
intro 8726
mp 692 1522 8727
intro 8728
dne 8729
mp 690 8724 8730
intro 8731
mp 334 1522 1522
intro 8733
intro 8734
mp 692 1522 8735
intro 8736
dne 8737
mp 334 8732 8738
intro 8739
mp 693 8740 1522
intro 8741
mp 683 1522 1522
intro 8743
intro 8744
mp 685 1522 8745
intro 8746
dne 8747
mp 683 8742 8748
intro 8749
mp 678 1522 1522
intro 8751
intro 8752
mp 685 1522 8753
intro 8754
dne 8755
mp 678 8750 8756
intro 8757
mp 686 8758 1522
intro 8759
intro 8760
gen 8761
gen 8762
gen 8763
gen 8764
mp 699 8559 8765
intro 8766
s 8575
+ 8768 1
= 8769 8575
imp 8770 89
all 8771
imp 8772 89
spec 181 661 1522
+ 8593 1
= 8775 8575
imp 8776 89
all 8777
imp 8778 89
= 8769 8593
imp 8780 89
all 8781
imp 8782 89
+ 4105 267
s 8784
+ 8785 1
* 1097 17
+ 8787 127
= 8786 8788
imp 8789 89
all 8790
imp 8791 89
+ 8788 1
= 8793 5
imp 8794 89
all 8795
imp 8796 89
= 8786 5
imp 8798 89
all 8799
imp 8800 89
imp 8797 8801
imp 8792 8802
+ 4609 604
s 8804
+ 8805 1
= 8806 17
imp 8807 89
all 8808
imp 8809 89
= 8806 5
imp 8811 89
all 8812
imp 8813 89
imp 108 8814
imp 8810 8815
all 8816
s 661
spec 125 8818 1522
spec 8817 664 8819
spec 8803 661 8820
+ 3833 655
+ 8822 1
= 8823 8593
imp 8824 89
all 8825
imp 8826 89
= 8769 8822
imp 8828 89
all 8829
imp 8830 89
+ 4105 1097
= 8786 8832
imp 8833 89
all 8834
imp 8835 89
+ 8832 1
= 8837 5
imp 8838 89
all 8839
imp 8840 89
imp 8841 8801
imp 8836 8842
+ 660 653
spec 8817 8844 8819
spec 8843 664 8845
+ 3833 653
+ 8847 1
= 8848 8822
imp 8849 89
all 8850
imp 8851 89
= 8769 8847
imp 8853 89
all 8854
imp 8855 89
+ 4105 655
= 8786 8857
imp 8858 89
all 8859
imp 8860 89
+ 8857 1
= 8862 5
imp 8863 89
all 8864
imp 8865 89
imp 8866 8801
imp 8861 8867
+ 660 254
spec 8817 8869 8819
spec 8868 8844 8870
= 8818 8869
= 8768 1
imp 8873 8801
spec 110 8818 1522
spec 8874 8869 8875
= 1 8847
addS 660 112
law 8878
refl 8869
law 8880
subst 8877 8869 8818 8879 8881
mp 8872 8876 8882
mp 8856 8871 8883
+ 3833 1
= 8885 3833
imp 8886 89
all 8887
imp 8888 89
+ 4105 1
= 8890 4105
imp 8891 89
all 8892
imp 8893 89
+ 4105 5
= 8862 8895
imp 8896 89
all 8897
imp 8898 89
imp 6339 8899
imp 8894 8900
+ 4609 1
= 8902 4609
imp 8903 89
all 8904
imp 8905 89
+ 4609 17
+ 8907 1
+ 4609 5
= 8908 8909
imp 8910 89
all 8911
imp 8912 89
imp 108 8913
imp 8906 8914
all 8915
+ 4659 1
= 8917 112
imp 8918 89
all 8919
imp 8920 89
+ 4659 17
+ 8922 1
= 8923 135
imp 8924 89
all 8925
imp 8926 89
imp 108 8927
imp 8921 8928
all 8929
all 8930
spec 144 660 1522
spec 8931 660 8932
spec 8916 254 8933
spec 8901 653 8934
spec 92 660 1522
mp 8889 8935 8936
mp 659 8937 1522
mp 8852 8884 8938
mp 8831 8846 8939
+ 898 1
= 8941 8593
imp 8942 89
all 8943
imp 8944 89
= 8823 898
imp 8946 89
all 8947
imp 8948 89
= 8837 8787
imp 8950 89
all 8951
imp 8952 89
+ 8787 1
= 8954 5
imp 8955 89
all 8956
imp 8957 89
imp 8958 8841
imp 8953 8959
+ 4609 850
+ 8961 1
= 8962 17
imp 8963 89
all 8964
imp 8965 89
= 8962 5
imp 8967 89
all 8968
imp 8969 89
imp 108 8970
imp 8966 8971
all 8972
spec 125 8844 1522
spec 8973 663 8974
spec 8960 664 8975
* 655 168
+ 8977 1
= 8978 898
imp 8979 89
all 8980
imp 8981 89
= 8823 8977
imp 8983 89
all 8984
imp 8985 89
* 1097 254
= 8837 8987
imp 8988 89
all 8989
imp 8990 89
+ 8987 1
= 8992 5
imp 8993 89
all 8994
imp 8995 89
imp 8996 8841
imp 8991 8997
* 653 6
spec 8973 8999 8974
spec 8998 663 9000
= 8844 8999
= 8822 1
imp 9003 8841
spec 110 8844 1522
spec 9004 8999 9005
= 1 8977
mulS 653 5
law 9008
refl 8999
law 9010
subst 9007 8999 8844 9009 9011
mp 9002 9006 9012
mp 8986 9001 9013
= 2728 655
imp 9015 89
all 9016
imp 9017 89
= 3399 1097
imp 9019 89
all 9020
imp 9021 89
= 8992 1098
imp 9023 89
all 9024
imp 9025 89
imp 7724 9026
imp 9022 9027
= 3427 850
imp 9029 89
all 9030
imp 9031 89
* 850 17
+ 9033 1
= 9034 2587
imp 9035 89
all 9036
imp 9037 89
imp 108 9038
imp 9032 9039
all 9040
+ 928 1
= 9042 112
imp 9043 89
all 9044
imp 9045 89
* 928 17
+ 9047 1
= 9048 148
imp 9049 89
all 9050
imp 9051 89
imp 108 9052
imp 9046 9053
all 9054
all 9055
spec 157 653 1522
spec 9056 653 9057
spec 9041 6 9058
spec 9028 1 9059
spec 92 653 1522
mp 9018 9060 9061
mp 186 9062 1522
mp 8982 9014 9063
mp 8949 8976 9064
= 664 664
spec 8943 17 1522
mp 9066 9067 8707
intro 9068
mp 8945 9065 9069
mp 8827 8940 9070
mp 8783 8821 9071
= 664 661
= 8593 1
imp 9074 8797
spec 110 664 1522
spec 9075 661 9076
= 1 8575
refl 661
law 9079
subst 9078 661 267 1522 9080
subst 9074 267 661 9081 1522
mp 9073 9077 9082
mp 8779 9072 9083
mp 8773 8774 9084
intro 9085
imp 204 89
spec 651 1 1522
spec 650 5 9088
mp 9087 9089 1522
mp 186 9086 9090
intro 9091
dne 9092
intro 9093
intro 9094
intro 9095
gen 9096
gen 9097
gen 9098
gen 9099
gen 9100
gen 9101
mp 674 8767 9102
intro 9103
imp 2971 89
spec 210 1 1522
spec 209 5 9106
imp 434 426
spec 206 5 1522
spec 9108 1 9109
mp 200 9110 1522
mp 204 9107 9111
imp 2970 121
spec 110 5 1522
spec 9113 1 9114
subst 2971 1 5 1522 2975
mp 104 9115 9116
mp 108 1522 9117
intro 9118
mp 9105 9112 9119
intro 9120
gen 9121
gen 9122
mp 652 9104 9123
intro 9124
+ 5 364
= 9126 127
spec 7953 364 1522
* 5 262
+ 17 9129
= 9130 1
= 25 42
spec 15 5 1522
spec 9132 364 9133
subst 9131 365 127 8534 9134
mp 9127 9128 9135
intro 9136
mp 7955 1522 9137
intro 9138
gen 9139
mp 368 8529 9140
intro 9141
dne 9142
intro 9143
gen 9144
gen 9145
gen 9146
gen 9147
mp 649 9125 9148
intro 9149
= 7 127
imp 9151 89
all 9152
imp 9153 89
* 6660 1
* 6136 17
s 9156
= 9155 9157
imp 9158 89
all 9159
imp 9160 89
imp 9154 9161
all 9162
imp 9163 89
all 9164
imp 204 475
imp 391 9166
all 9167
* 6 604
s 9169
* 9170 1
* 4055 17
s 9172
= 9171 9173
imp 9174 89
all 9175
imp 9176 89
imp 530 9177
all 9178
imp 9179 89
all 9180
imp 9181 89
imp 9168 9182
imp 467 9183
spec 547 17 1522
spec 9184 5 9185
mp 585 9186 1522
mp 592 9187 1522
+ 6141 112
= 5 9189
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
imp 8404 9194
imp 9195 89
imp 791 7402
imp 775 9197
all 9198
all 9199
imp 9200 89
imp 9196 9201
imp 9202 89
imp 9203 89
all 9204
imp 9205 89
s 8531
* 261 267
+ 9208 17
* 9207 9209
+ 267 9210
= 9211 269
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
imp 266 9216
imp 9217 89
* 7826 112
s 9219
* 7825 611
+ 9221 127
* 9220 9222
+ 611 9223
= 9224 613
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
imp 610 9229
imp 9230 89
imp 620 9231
imp 603 9232
all 9233
all 9234
imp 9235 89
imp 9218 9236
imp 9237 89
s 355
* 349 127
+ 9240 5
* 9239 9241
+ 127 9242
spec 9204 9243 1522
= 25 261
imp 9245 89
all 9246
imp 9247 89
imp 121 8100
spec 175 5 1522
spec 9249 349 9250
= 128 261
imp 9252 89
all 9253
imp 9254 89
= 25 127
imp 9256 89
all 9257
imp 9258 89
= 113 267
imp 9260 89
all 9261
imp 9262 89
imp 7182 121
imp 9263 9264
= 128 17
imp 9266 89
all 9267
imp 9268 89
imp 108 727
imp 9269 9270
all 9271
spec 125 5 1522
spec 9272 112 9273
spec 9265 349 9274
mp 9259 9275 1522
+ 5720 1
= 9277 261
imp 9278 89
all 9279
imp 9280 89
= 128 5720
imp 9282 89
all 9283
imp 9284 89
= 7178 5743
imp 9286 89
all 9287
imp 9288 89
+ 5743 1
= 9290 5
imp 9291 89
all 9292
imp 9293 89
imp 9294 7182
imp 9289 9295
= 7190 17
imp 9297 89
all 9298
imp 9299 89
imp 108 7194
imp 9300 9301
all 9302
spec 125 112 1522
spec 9303 4024 9304
spec 9296 349 9305
= 112 4024
imp 3482 7182
spec 110 112 1522
spec 9308 4024 9309
= 1 5720
spec 56 112 1522
refl 4024
law 9313
subst 9311 4024 112 9312 9314
mp 9307 9310 9315
mp 9285 9306 9316
= 128 127
imp 9318 89
all 9319
imp 9320 89
= 216 254
imp 9322 89
all 9323
imp 9324 89
= 216 653
imp 9326 89
all 9327
imp 9328 89
= 9290 660
imp 9330 89
all 9331
imp 9332 89
imp 7182 9333
imp 9329 9334
= 216 655
imp 9336 89
all 9337
imp 9338 89
+ 4949 1
= 9340 898
imp 9341 89
all 9342
imp 9343 89
imp 108 9344
imp 9339 9345
all 9346
= 9340 148
imp 9348 89
all 9349
imp 9350 89
imp 108 9351
imp 585 9352
all 9353
all 9354
spec 157 51 1522
spec 9355 168 9356
spec 9347 112 9357
spec 9335 112 9358
spec 220 17 1522
mp 9325 9359 9360
spec 92 112 1522
mp 9321 9361 9362
mp 9281 9317 9363
mp 9255 9276 9364
mp 9248 9251 9365
mp 266 1522 9366
* 1 9241
+ 9368 127
* 9369 350
+ 9370 5
= 9243 9371
spec 9213 9369 1522
s 562
* 9374 9209
+ 267 9375
* 1 9209
+ 9377 267
* 9378 262
+ 9379 17
= 9376 9380
s 8405
* 6135 604
+ 9383 5
* 9382 9384
+ 604 9385
* 1 9384
+ 9387 604
* 9388 6136
+ 9389 5
= 9386 9390
all 9391
s 8424
* 7825 17
+ 9394 5
* 9393 9395
+ 17 9396
* 1 9395
+ 9398 17
* 9399 7826
+ 9400 5
= 9397 9401
all 9402
all 9403
spec 560 349 1522
spec 9404 127 9405
spec 9392 5 9406
spec 9381 1 9407
mp 9372 9373 9408
intro 9409
mp 9215 9367 9410
intro 9411
mp 9218 1522 9412
= 8471 9223
imp 9414 89
all 9415
imp 9416 89
* 5932 1
= 9418 5
imp 9419 89
all 9420
imp 9421 89
+ 782 5
= 9423 5938
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
imp 5936 9428
imp 9429 89
imp 9422 9430
imp 5945 9431
+ 9383 112
* 9157 9433
= 169 5951
imp 9435 89
all 9436
imp 9437 89
+ 5956 17
= 815 9439
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
imp 9438 9444
imp 9445 89
* 5951 1
= 9447 5
imp 9448 89
all 9449
imp 9450 89
+ 815 5
= 9452 9439
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
imp 9438 9457
imp 9458 89
imp 9451 9459
imp 9446 9460
all 9461
* 4245 1
= 9463 5
imp 9464 89
all 9465
imp 9466 89
+ 2578 5
= 9468 4251
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
imp 4249 9473
imp 9474 89
imp 9467 9475
imp 4258 9476
all 9477
all 9478
= 2785 269
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
imp 266 9484
imp 9485 89
+ 2785 5
= 9487 269
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
imp 266 9492
imp 9493 89
imp 566 9494
imp 9486 9495
all 9496
all 9497
all 9498
spec 580 604 1522
spec 9499 267 9500
spec 9479 5 9501
spec 9462 1 9502
spec 9432 9434 9503
mp 620 9504 1522
= 8471 9220
imp 9506 89
all 9507
imp 9508 89
* 1097 611
s 9510
* 9511 127
s 9512
= 9418 9513
imp 9514 89
all 9515
imp 9516 89
* 9513 5
= 9418 9518
imp 9519 89
all 9520
imp 9521 89
imp 9517 9522
= 9447 17
imp 9524 89
all 9525
imp 9526 89
= 9447 69
imp 9528 89
all 9529
imp 9530 89
imp 9527 9531
all 9532
spec 411 6660 1522
spec 9533 9157 9534
spec 9523 9433 9535
= 7 604
imp 9537 89
all 9538
imp 9539 89
* 6 611
s 9541
* 9542 1
= 9543 9513
imp 9544 89
all 9545
imp 9546 89
imp 9540 9547
spec 9548 5 1522
mp 603 9549 1522
mp 9509 9536 9550
mp 9417 9505 9551
intro 9552
intro 9553
gen 9554
gen 9555
mp 9235 9413 9556
intro 9557
mp 9238 9244 9558
intro 9559
mp 9206 1522 9560
intro 9561
gen 9562
mp 9165 9188 9563
intro 9564
dne 9565
intro 9566
intro 9567
intro 9568
gen 9569
gen 9570
gen 9571
gen 9572
mp 644 9150 9573
intro 9574
mp 266 1522 1522
intro 9576
intro 9577
mp 275 1522 9578
intro 9579
dne 9580
mp 266 1522 9581
mp 273 1522 1522
intro 9583
intro 9584
mp 275 1522 9585
intro 9586
dne 9587
+ 604 17
= 9589 9189
imp 9590 89
all 9591
imp 9592 89
= 8405 17
imp 9594 89
all 9595
+ 611 112
+ 7831 127
= 9597 9598
imp 9599 89
all 9600
imp 9601 89
* 8 6136
+ 9603 112
= 9589 9604
spec 9600 8 1522
* 18 7826
+ 9607 127
= 3396 9608
* 5 6136
+ 9610 112
= 1 611
refl 604
law 9613
subst 9612 604 9611 1522 9614
* 17 7826
+ 9616 127
+ 9617 1
= 9618 9608
* 7826 5
= 1 9620
refl 8405
law 9622
subst 9621 8405 17 1522 9623
subst 3641 17 8405 9624 3710
+ 9617 9620
= 9626 1
* 127 267
* 1 9628
* 1 267
* 5 9628
* 5 267
+ 9632 112
+ 9631 9633
+ 5 9634
+ 9630 9635
+ 9629 9636
+ 1 9637
= 1 9608
= 9608 1
+ 9631 9632
+ 5 9641
+ 9630 9642
+ 9629 9643
+ 1 9644
+ 9645 112
* 267 604
* 5 9647
* 5 604
* 17 9647
* 17 604
+ 9650 9651
+ 17 9652
+ 9649 9653
+ 9648 9654
+ 5 9655
+ 9656 127
= 9657 1
+ 9644 112
+ 1 9659
+ 9655 127
+ 5 9661
= 9662 8
= 9661 1
+ 9643 112
+ 9629 9665
+ 9654 127
+ 9648 9667
+ 9648 1
= 9668 9669
= 9667 1
+ 9642 112
+ 9630 9672
+ 9653 127
+ 9649 9674
+ 9649 1
= 9675 9676
= 9674 1
+ 9641 112
+ 5 9679
+ 9652 127
+ 17 9681
= 9682 25
+ 9652 1
+ 9651 1
+ 9650 9685
= 9684 9686
* 604 611
* 112 9688
+ 9689 5
+ 9690 1
+ 9689 8
= 9691 9692
all 9693
spec 23 9631 1522
spec 9694 9632 9695
spec 9687 112 9696
refl 9680
law 9698
subst 9683 9679 9634 9697 9699
+ 9653 1
+ 17 9684
= 9701 9702
+ 112 8
= 159 9704
all 9705
spec 23 5 1522
spec 9706 9641 9707
spec 9703 112 9708
subst 9678 9680 9635 9700 9709
refl 9673
law 9711
subst 9677 9672 9635 9710 9712
+ 9654 1
+ 9649 9701
= 9714 9715
* 17 611
+ 9717 5
+ 9718 1
+ 9717 8
= 9719 9720
all 9721
spec 23 9630 1522
spec 9722 9642 9723
spec 9716 112 9724
subst 9671 9673 9636 9713 9725
refl 9666
law 9727
subst 9670 9665 9636 9726 9728
+ 9655 1
+ 9648 9714
= 9730 9731
* 17 9688
+ 9733 5
+ 9734 1
+ 9733 8
= 9735 9736
all 9737
spec 23 9629 1522
spec 9738 9643 9739
spec 9732 112 9740
subst 9664 9666 9637 9729 9741
refl 9660
law 9743
subst 9663 9659 9637 9742 9744
+ 9656 1
+ 5 9730
= 9746 9747
spec 23 1 1522
spec 22 9644 9749
spec 9748 112 9750
subst 9658 9660 9638 9745 9751
= 9608 8564
= 9607 1
+ 9628 267
+ 51 9755
* 13 9756
+ 9647 604
+ 51 9758
* 6444 9759
= 9760 1
+ 9629 9630
+ 1 9762
+ 9763 9642
+ 9648 9649
+ 5 9765
+ 9766 9653
= 9767 1
+ 9762 9642
+ 1 9769
+ 9765 9653
+ 5 9771
= 9772 8
+ 9765 1
+ 9648 9676
= 9774 9775
spec 9738 9630 9739
spec 9776 9642 9777
refl 9770
law 9779
subst 9773 9769 9644 9778 9780
+ 9766 1
+ 5 9774
= 9782 9783
spec 22 9762 9749
spec 9784 9642 9785
subst 9768 9770 9645 9781 9786
* 1 9756
* 5 9756
+ 9788 9789
* 5 9759
* 17 9759
+ 9791 9792
= 9793 1
+ 9763 9789
+ 9766 9792
= 9796 9782
= 9792 1
* 5 51
* 5 9755
+ 9799 9800
* 17 51
* 17 9758
+ 9802 9803
= 9804 1
+ 5 9800
+ 17 9803
= 9807 25
+ 9647 1
* 17 9809
+ 9650 70
= 9810 9811
* 112 8
+ 148 400
= 9813 9814
all 9815
spec 74 5 1522
spec 9816 9628 9817
spec 9812 267 9818
refl 9806
law 9820
subst 9808 9800 9641 9819 9821
+ 1 9803
= 9804 9823
spec 53 5 1522
refl 9801
law 9826
subst 9824 9799 5 9825 9827
subst 9805 9806 9642 9822 9828
* 17 216
+ 9802 70
= 9830 9831
spec 9816 51 9817
spec 9832 9755 9833
subst 9798 9801 9642 9829 9834
refl 9795
law 9836
subst 9797 9789 9642 9835 9837
+ 1 9792
= 9793 9839
= 9791 1
* 1 9755
+ 52 9842
* 5 9758
+ 9799 9844
= 9845 1
+ 1 9842
+ 5 9844
= 9848 8
* 5 9809
+ 9648 59
= 9850 9851
spec 74 1 1522
spec 73 9628 9853
spec 9852 267 9854
refl 9847
law 9856
subst 9849 9842 9762 9855 9857
+ 1 9844
= 9845 9859
spec 53 1 1522
refl 9843
law 9862
subst 9860 52 1 9861 9863
subst 9846 9847 9763 9858 9864
* 5 216
+ 9799 59
= 9866 9867
spec 73 51 9853
spec 9868 9755 9869
subst 9841 9843 9763 9865 9870
refl 9790
law 9872
subst 9840 9788 9763 9871 9873
subst 9794 9795 9764 9838 9874
* 6444 1
+ 59 70
= 9876 9877
spec 80 1 1522
spec 79 5 9879
spec 9878 9756 9880
subst 9761 9790 9764 9875 9881
subst 9761 9764 9645 9787 9882
* 13 6136
* 6444 7826
= 9885 9876
= 7826 1
+ 9755 51
+ 9758 51
= 9889 1
+ 51 267
+ 9628 9891
+ 9647 216
+ 51 9809
= 9893 9894
+ 9688 8
+ 9688 1
+ 5 9897
= 9896 9898
all 9899
spec 34 9628 1522
spec 9900 51 9901
spec 9895 267 9902
+ 267 51
+ 9628 9904
+ 604 51
+ 9647 9906
= 9907 9809
+ 1 604
= 7190 9909
spec 15 267 1522
spec 9910 51 9911
refl 9905
law 9913
subst 9908 9904 9891 9912 9914
+ 9758 1
+ 9647 7190
= 9916 9917
+ 9688 5
+ 9919 1
= 9920 9896
all 9921
spec 23 9628 1522
spec 9922 267 9923
spec 9918 51 9924
subst 9890 9905 9892 9915 9925
subst 9890 9892 9756 9903 9926
s 9755
= 1 9889
+ 9755 0
s 9930
+ 9758 0
s 9932
= 9933 193
add0 9755
law 9935
refl 9931
law 9937
subst 9934 9930 9755 9936 9938
addS 9755 0
law 9940
subst 9890 9931 9928 9939 9941
refl 9888
law 9943
subst 9929 9888 9928 9942 9944
= 7826 193
= 7825 1
+ 51 127
* 9948 267
* 9891 604
= 9950 1
+ 267 9628
spec 9910 9628 9911
+ 5743 9628
* 51 604
+ 9955 9647
+ 1 9647
= 9956 9957
spec 56 267 1522
refl 9954
law 9960
subst 9958 5743 267 9959 9961
* 9891 1
* 267 1
+ 55 9964
= 9963 9965
spec 2344 127 2345
spec 9966 267 9967
subst 9951 9954 9952 9962 9968
subst 9951 9952 9755 9953 9969
* 1 604
= 7825 9971
= 655 1
+ 127 51
= 7178 8567
spec 15 127 1522
spec 9975 51 9976
= 1 9904
= 9904 1
+ 127 0
s 9980
+ 267 0
s 9982
= 9983 193
add0 127
law 9985
refl 9981
law 9987
subst 9984 9980 127 9986 9988
addS 127 0
law 9990
subst 9979 9981 653 9989 9991
refl 9974
law 9993
subst 9978 9974 653 9992 9994
subst 9973 9974 9948 9977 9995
refl 6135
law 9997
subst 9972 653 9948 9996 9998
subst 9947 9949 9755 9970 9999
refl 6136
law 10001
subst 9946 6135 9755 10000 10002
subst 9887 9928 9888 9945 10003
subst 9887 9888 9756 9927 10004
refl 9884
law 10006
subst 9886 6136 9756 10005 10007
= 9607 7831
spec 9132 1 9133
refl 9603
law 10011
subst 10009 8 13 10010 10012
subst 9754 9884 9757 10008 10013
subst 9754 9757 9645 9883 10014
refl 9604
law 10016
subst 9753 9603 9645 10015 10017
subst 9640 9646 9638 9752 10018
subst 9639 9604 9638 10019 10017
+ 9635 9763
+ 9651 127
+ 9650 10022
+ 17 10023
+ 10024 9766
= 10025 1
+ 9630 9634
+ 9629 10027
+ 1 10028
+ 5 10029
+ 9649 10023
+ 9648 10031
+ 5 10032
+ 17 10033
= 10034 1
+ 5 10028
+ 1 10036
+ 17 10032
+ 5 10038
= 10039 8
= 10038 1
+ 5 10027
+ 9629 10042
+ 17 10031
+ 9648 10044
= 10045 9669
+ 17 9676
+ 9649 25
= 10047 10048
+ 5 113
= 9704 10050
all 10051
spec 34 5 1522
spec 10052 9630 10053
spec 10049 9634 10054
refl 10043
law 10056
subst 10046 10042 9636 10055 10057
+ 17 9669
+ 9648 25
= 10059 10060
spec 10052 9629 10053
spec 10061 10027 10062
subst 10041 10043 9637 10058 10063
refl 10037
law 10065
subst 10040 10036 9637 10064 10066
spec 10052 1 10053
spec 32 10028 10068
subst 10035 10037 9638 10067 10069
+ 9634 9763
+ 5 10071
+ 10023 9766
+ 17 10073
= 10074 25
= 10073 1
+ 9630 9633
+ 9629 10077
+ 1 10078
+ 9631 10079
+ 9649 10022
+ 9648 10081
+ 5 10082
+ 9650 10083
= 10084 1
+ 9631 10078
+ 1 10086
+ 9650 10082
+ 5 10088
= 10089 8
= 10088 1
+ 9631 10077
+ 9629 10092
+ 9650 10081
+ 9648 10094
= 10095 9669
+ 9650 9676
+ 9650 1
+ 9649 10098
= 10097 10099
+ 9689 1
+ 5 10101
= 9692 10102
all 10103
spec 34 9631 1522
spec 10104 9630 10105
spec 10100 9633 10106
refl 10093
law 10108
subst 10096 10092 10027 10107 10109
+ 9650 9669
+ 9648 10098
= 10111 10112
spec 10104 9629 10105
spec 10113 10077 10114
subst 10091 10093 10028 10110 10115
refl 10087
law 10117
subst 10090 10086 10028 10116 10118
+ 9650 8
+ 5 10098
= 10120 10121
spec 10104 1 10105
spec 10122 10078 10123
subst 10085 10087 10029 10119 10124
+ 9633 9763
+ 9631 10126
+ 10022 9766
+ 9650 10128
= 10129 10098
= 10128 1
+ 9630 112
+ 9629 10132
+ 1 10133
+ 9632 10134
+ 9649 127
+ 9648 10136
+ 5 10137
+ 9651 10138
= 10139 1
+ 9632 10133
+ 1 10141
+ 9651 10137
+ 5 10143
= 10144 8
= 10143 1
+ 9632 10132
+ 9629 10147
+ 9651 10136
+ 9648 10149
= 10150 9669
+ 9651 9676
+ 9649 9685
= 10152 10153
* 112 611
+ 10155 8
+ 10155 1
+ 5 10157
= 10156 10158
all 10159
spec 34 9632 1522
spec 10160 9630 10161
spec 10154 112 10162
refl 10148
law 10164
subst 10151 10147 10077 10163 10165
+ 9651 9669
+ 9648 9685
= 10167 10168
spec 10160 9629 10161
spec 10169 10132 10170
subst 10146 10148 10078 10166 10171
refl 10142
law 10173
subst 10145 10141 10078 10172 10174
+ 9651 8
+ 5 9685
= 10176 10177
spec 10160 1 10161
spec 10178 10133 10179
subst 10140 10142 10079 10175 10180
+ 112 9763
+ 9632 10182
+ 127 9766
+ 9651 10184
= 10185 9685
= 10184 1
+ 112 9762
+ 1 10188
+ 127 9765
+ 5 10190
= 10191 8
= 10190 1
+ 112 9630
+ 9629 10194
+ 127 9649
+ 9648 10196
= 10197 9669
= 128 8564
spec 15 112 1522
spec 10199 9630 10200
refl 10195
law 10202
subst 10198 10194 10132 10201 10203
+ 127 9669
+ 9648 128
= 10205 10206
+ 267 8
+ 5 7178
= 10208 10209
all 10210
spec 34 112 1522
spec 10211 9629 10212
spec 10207 9630 10213
subst 10193 10195 10133 10204 10214
refl 10189
law 10216
subst 10192 10188 10133 10215 10217
+ 127 8
+ 5 128
= 10219 10220
spec 10211 1 10212
spec 10221 9762 10222
subst 10187 10189 10134 10218 10223
refl 10183
law 10225
subst 10186 10182 10134 10224 10226
+ 10022 1
+ 9651 128
= 10228 10229
+ 10155 5
+ 10231 1
= 10232 10156
all 10233
spec 23 9632 1522
spec 10234 112 10235
spec 10230 9763 10236
subst 10131 10183 10135 10227 10237
subst 10131 10135 10079 10181 10238
refl 10127
law 10240
subst 10130 10126 10079 10239 10241
+ 10023 1
+ 9650 10228
= 10243 10244
spec 9694 9633 9695
spec 10245 9763 10246
subst 10076 10127 10080 10242 10247
subst 10076 10080 10029 10125 10248
refl 10072
law 10250
subst 10075 10071 10029 10249 10251
+ 10024 1
+ 17 10243
= 10253 10254
spec 9706 9634 9707
spec 10255 9763 10256
subst 10026 10072 10030 10252 10257
subst 10026 10030 9638 10070 10258
+ 9635 8405
+ 10024 9620
= 10261 10253
= 9620 1
* 9756 1
* 9759 5
= 10265 1
* 9755 1
+ 55 10267
* 9758 5
+ 222 10269
= 10270 1
+ 1 10267
+ 5 10269
= 10273 8
= 10269 1
* 9628 1
+ 10276 9964
* 9647 5
* 604 5
+ 10278 10279
= 10280 1
+ 9629 9964
+ 9648 10279
= 10283 9669
* 604 1
= 10285 9971
spec 66 267 1522
spec 10286 1 10287
refl 10282
law 10289
subst 10284 9964 9630 10288 10290
+ 1 10279
= 10280 10292
= 10278 1
* 127 9630
* 267 9649
= 10296 1
* 1 127
* 10298 267
* 9632 1
* 5 9964
= 10300 10301
spec 86 1 1522
spec 85 127 10303
spec 10302 267 10304
* 127 1
* 10306 267
* 267 5
* 10308 604
= 10309 9971
= 9964 9630
spec 66 127 1522
spec 10311 1 10312
refl 10307
law 10314
subst 10310 10306 10298 10313 10315
= 1 10309
* 10308 1
* 267 59
= 10318 10319
* 10279 1
* 604 59
= 10321 10322
all 10323
spec 86 127 1522
spec 10324 1 10325
spec 10320 267 10326
subst 10317 10307 10295 10327 10315
subst 10297 10307 10299 10316 10328
subst 10297 10299 9629 10305 10329
* 127 9964
* 267 10279
= 10332 9964
refl 10331
law 10334
subst 10333 9964 9630 10288 10335
* 9647 1
* 267 10285
= 10337 10338
spec 10324 267 10325
spec 10339 1 10340
subst 10294 10331 10295 10336 10341
subst 10294 10295 9629 10330 10342
refl 10277
law 10344
subst 10293 10276 9629 10343 10345
subst 10281 10282 9762 10291 10346
* 9758 1
+ 10337 10285
= 10348 10349
* 9919 1
* 9688 1
+ 10352 59
= 10351 10353
all 10354
spec 80 9628 1522
spec 10355 267 10356
spec 10350 1 10357
subst 10275 10277 9762 10347 10358
refl 10272
law 10360
subst 10274 10267 9762 10359 10361
+ 1 10269
= 10270 10363
spec 56 1 1522
refl 10268
law 10366
subst 10364 55 1 10365 10367
subst 10271 10272 9763 10362 10368
* 9759 1
+ 55 10348
= 10370 10371
spec 2344 9755 2345
spec 10372 1 10373
subst 10266 10268 9763 10369 10374
= 9620 64
subst 10376 6136 9756 10005 9623
subst 10263 10264 9763 10375 10377
refl 10260
law 10379
subst 10262 8405 9763 10378 10380
+ 1 9620
= 9626 10382
= 9617 1
= 9617 8564
= 9616 1
= 9616 70
refl 9610
law 10388
subst 10387 6136 9756 10005 10389
subst 10386 9789 9642 9835 10390
refl 9611
law 10392
subst 10385 9610 9642 10391 10393
subst 10384 9672 9635 9710 10394
+ 9611 8405
refl 10396
law 10397
subst 10383 9611 9635 10395 10398
subst 9627 10260 10021 10381 10399
subst 9627 10021 9638 10259 10400
subst 9627 9638 9604 10020 10401
subst 9619 8405 17 9625 10402
subst 9609 9611 604 9615 10403
mp 9605 9606 10404
intro 10405
mp 9602 1522 10406
intro 10407
gen 10408
mp 9596 1522 10409
intro 10410
dne 10411
mp 9593 1522 10412
intro 10413
gen 10414
mp 272 9588 10415
intro 10416
dne 10417
mp 571 9582 10418
intro 10419
intro 10420
intro 10421
gen 10422
gen 10423
gen 10424
gen 10425
gen 10426
mp 581 9575 10427
intro 10428
* 127 112
+ 10430 17
* 758 10431
+ 112 10432
= 10433 1
* 5 112
* 1 10435
* 17 112
* 1 10437
* 112 112
* 17 10439
* 1 10440
+ 17 10437
+ 5 10442
+ 10441 10443
+ 10438 10444
+ 10436 10445
+ 64 10446
* 5 10431
+ 10448 112
* 10449 653
+ 10450 17
= 1 10451
= 10451 1
+ 10441 10442
+ 10438 10454
+ 10436 10455
+ 64 10456
+ 10457 5
* 5 17
* 17 127
* 5 10460
* 112 127
* 5 10462
* 127 127
* 112 10464
* 5 10465
+ 112 10462
+ 10466 10467
+ 10463 10468
+ 10461 10469
+ 10459 10470
+ 10471 17
= 10472 1
+ 10456 5
+ 64 10474
+ 10470 17
+ 10459 10476
+ 10459 1
= 10477 10478
= 10476 1
+ 10455 5
+ 10436 10481
+ 10469 17
+ 10461 10483
+ 10461 1
= 10484 10485
= 10483 1
+ 10454 5
+ 10438 10488
+ 10468 17
+ 10463 10490
+ 10463 1
= 10491 10492
= 10490 1
+ 10442 5
+ 10441 10495
+ 10467 17
+ 10466 10497
+ 10466 1
= 10498 10499
= 10497 1
+ 5 10437
+ 17 10502
+ 112 25
+ 17 113
= 10504 10505
all 10221
spec 34 17 1522
spec 10507 5 10508
spec 10506 10437 10509
+ 10437 5
+ 17 10511
+ 10462 17
+ 112 10513
= 10514 113
+ 10462 1
+ 1 10462
= 10516 10517
spec 15 10437 1522
spec 10518 5 10519
refl 10512
law 10521
subst 10515 10511 10502 10520 10522
+ 10467 1
+ 112 10516
= 10524 10525
+ 7260 1
= 10527 10219
all 10528
spec 23 17 1522
spec 10529 10437 10530
spec 10526 5 10531
subst 10501 10512 10503 10523 10532
subst 10501 10503 10443 10510 10533
refl 10496
law 10535
subst 10500 10495 10443 10534 10536
+ 10468 1
+ 10466 10524
= 10538 10539
* 267 267
* 127 10541
* 17 10542
+ 10543 5
+ 10544 1
+ 10543 8
= 10545 10546
all 10547
spec 23 10441 1522
spec 10548 10442 10549
spec 10540 5 10550
subst 10494 10496 10444 10537 10551
refl 10489
law 10553
subst 10493 10488 10444 10552 10554
+ 10469 1
+ 10463 10538
= 10556 10557
* 17 9628
+ 10559 5
+ 10560 1
+ 10559 8
= 10561 10562
all 10563
spec 23 10438 1522
spec 10564 10454 10565
spec 10558 5 10566
subst 10487 10489 10445 10555 10567
refl 10482
law 10569
subst 10486 10481 10445 10568 10570
+ 10470 1
+ 10461 10556
= 10572 10573
* 112 267
* 17 10575
+ 10576 5
+ 10577 1
+ 10576 8
= 10578 10579
all 10580
spec 23 10436 1522
spec 10581 10455 10582
spec 10574 5 10583
subst 10480 10482 10446 10571 10584
refl 10475
law 10586
subst 10479 10474 10446 10585 10587
+ 10471 1
+ 10459 10572
= 10589 10590
+ 10511 1
+ 10437 8
= 10592 10593
all 10594
spec 23 64 1522
spec 10595 10456 10596
spec 10591 5 10597
subst 10473 10475 10447 10588 10598
= 10451 42
= 10450 1
+ 10438 17
+ 64 10602
* 10603 1804
+ 10463 112
+ 10459 10605
* 10606 9948
= 10607 1
+ 64 10436
+ 10609 10455
+ 10459 10461
+ 10611 1
+ 10459 10485
= 10612 10613
spec 10595 10436 10596
spec 10614 10455 10615
* 64 1804
* 10602 1804
+ 10617 10618
* 10459 9948
* 10605 9948
+ 10620 10621
= 10622 1
+ 10609 10618
+ 10611 10621
= 10625 10612
= 10621 1
+ 10438 10441
+ 10628 10442
+ 10463 10466
+ 10630 1
+ 10463 10499
= 10631 10632
spec 10564 10441 10565
spec 10633 10442 10634
* 10438 1804
* 17 1804
+ 10636 10637
* 10463 9948
* 112 9948
+ 10639 10640
= 10641 1
+ 10628 10637
+ 10630 10640
= 10644 10631
= 10640 1
+ 9802 10437
* 112 51
+ 10648 10462
= 10649 10517
spec 53 17 1522
refl 10647
law 10652
subst 10650 9802 17 10651 10653
* 112 216
+ 10648 400
= 10655 10656
* 127 8
* 127 5
+ 10659 10306
= 10658 10660
all 10661
spec 74 17 1522
spec 10662 51 10663
spec 10657 112 10664
subst 10646 10647 10442 10654 10665
refl 10643
law 10667
subst 10645 10637 10442 10666 10668
+ 1 10640
= 10641 10670
= 10639 1
* 10438 51
* 10438 112
+ 10673 10674
* 10463 51
* 10463 127
+ 10676 10677
= 10678 1
+ 10438 10674
+ 10463 10677
= 10681 10492
= 10677 1
* 10437 112
* 1 10684
* 10462 127
* 5 10686
= 10687 59
* 10462 1
* 112 10306
= 10689 10690
* 10659 1
* 127 59
= 10692 10693
all 10694
spec 86 17 1522
spec 10695 112 10696
spec 10691 112 10697
refl 10685
law 10699
subst 10688 10684 10440 10698 10700
* 10463 1
* 5 10689
= 10702 10703
spec 85 10437 10303
spec 10704 112 10705
subst 10683 10685 10441 10701 10706
refl 10680
law 10708
subst 10682 10674 10441 10707 10709
+ 1 10677
= 10678 10711
spec 53 10438 1522
refl 10675
law 10714
subst 10712 10673 10438 10713 10715
subst 10679 10680 10628 10710 10716
* 10463 216
+ 10676 10702
= 10718 10719
* 10559 8
* 10559 5
* 10559 1
+ 10722 10723
= 10721 10724
all 10725
spec 74 10438 1522
spec 10726 51 10727
spec 10720 112 10728
subst 10672 10675 10628 10717 10729
refl 10638
law 10731
subst 10671 10636 10628 10730 10732
subst 10642 10643 10629 10669 10733
* 10605 1
+ 10702 400
= 10735 10736
* 10560 1
+ 10723 59
= 10738 10739
all 10740
spec 80 10438 1522
spec 10741 17 10742
spec 10737 1804 10743
subst 10627 10638 10629 10734 10744
subst 10627 10629 10455 10635 10745
refl 10624
law 10747
subst 10626 10618 10455 10746 10748
+ 1 10621
= 10622 10750
= 10620 1
* 64 51
* 64 112
+ 10753 10754
* 10459 51
* 10459 127
+ 10756 10757
= 10758 1
+ 64 10754
+ 10459 10757
= 10761 10478
* 10459 1
* 5 70
= 10763 10764
spec 85 5 10303
spec 10765 112 10766
refl 10760
law 10768
subst 10762 10754 10436 10767 10769
+ 1 10757
= 10758 10771
spec 53 64 1522
refl 10755
law 10774
subst 10772 10753 64 10773 10775
subst 10759 10760 10609 10770 10776
* 10459 216
+ 10756 10763
= 10778 10779
* 10437 8
* 10437 5
* 10437 1
+ 10782 10783
= 10781 10784
all 10785
spec 74 64 1522
spec 10786 51 10787
spec 10780 112 10788
subst 10752 10755 10609 10777 10789
refl 10619
law 10791
subst 10751 10617 10609 10790 10792
subst 10623 10624 10610 10749 10793
* 10606 1
+ 10763 10735
= 10795 10796
* 10511 1
+ 10783 59
= 10798 10799
all 10800
spec 80 64 1522
spec 10801 10602 10802
spec 10797 1804 10803
subst 10608 10619 10610 10794 10804
subst 10608 10610 10457 10616 10805
* 10603 254
* 10606 653
= 10808 10795
= 653 1
+ 112 51
spec 10199 51 10200
= 1 9974
= 9974 1
+ 112 0
s 10815
= 9981 193
add0 112
law 10818
refl 10816
law 10820
subst 10817 10815 112 10819 10821
addS 112 0
law 10823
subst 10814 10816 254 10822 10824
refl 10811
law 10826
subst 10813 10811 254 10825 10827
subst 10810 10811 1804 10812 10828
refl 10807
law 10830
subst 10809 254 1804 10829 10831
* 1 653
= 10450 10833
= 10449 1
+ 64 10438
+ 10836 17
+ 10459 10463
+ 10838 1
+ 10459 10492
= 10839 10840
spec 10595 10438 10596
spec 10841 17 10842
= 10449 3396
= 10448 1
* 1 10502
* 5 25
+ 10459 59
= 10847 10848
spec 73 5 9853
spec 10849 10437 10850
= 10448 59
= 10431 1
= 10431 42
= 10306 10298
spec 66 112 1522
spec 10855 17 10856
refl 550
law 10858
subst 10854 456 10437 10857 10859
subst 10853 10511 10502 10520 10860
refl 553
law 10862
subst 10852 550 10502 10861 10863
subst 10845 10846 10836 10851 10864
refl 554
law 10866
subst 10844 553 10836 10865 10867
subst 10835 10837 10603 10843 10868
refl 555
law 10870
subst 10834 554 10603 10869 10871
subst 10601 10807 10604 10832 10872
subst 10601 10604 10457 10806 10873
refl 556
law 10875
subst 10600 555 10457 10874 10876
subst 10453 10458 10447 10599 10877
subst 10452 556 10447 10878 10876
+ 10441 10502
+ 10438 10880
+ 10436 10881
+ 64 10882
+ 17 10883
+ 17 10462
+ 10466 10885
+ 10463 10886
+ 10461 10887
+ 10459 10888
+ 112 10889
= 10890 1
+ 17 10882
+ 64 10892
+ 112 10888
+ 10459 10894
= 10895 10478
= 10894 1
+ 17 10881
+ 10436 10898
+ 112 10887
+ 10461 10900
= 10901 10485
= 10900 1
+ 17 10880
+ 10438 10904
+ 112 10886
+ 10463 10906
= 10907 10492
= 10906 1
+ 10441 10503
+ 112 10885
+ 10466 10911
= 10912 10499
refl 10910
law 10914
subst 10913 10503 10443 10510 10915
+ 112 10499
+ 10466 113
= 10917 10918
spec 10507 10441 10508
spec 10919 10502 10920
subst 10909 10910 10444 10916 10921
refl 10905
law 10923
subst 10908 10904 10444 10922 10924
+ 112 10492
+ 10463 113
= 10926 10927
spec 10507 10438 10508
spec 10928 10880 10929
subst 10903 10905 10445 10925 10930
refl 10899
law 10932
subst 10902 10898 10445 10931 10933
+ 112 10485
+ 10461 113
= 10935 10936
spec 10507 10436 10508
spec 10937 10881 10938
subst 10897 10899 10446 10934 10939
refl 10893
law 10941
subst 10896 10892 10446 10940 10942
+ 112 10478
+ 10459 113
= 10944 10945
spec 10507 64 10508
spec 10946 10882 10947
subst 10891 10893 10447 10943 10948
= 10433 113
= 10432 1
* 1 112
+ 1 10952
+ 51 10953
* 10954 10502
* 5 127
+ 5 10956
+ 51 10957
* 10958 10885
= 10959 1
+ 10436 10628
+ 64 10961
+ 10502 10962
+ 10461 10630
+ 10459 10964
+ 10885 10965
= 10966 1
+ 10441 10437
+ 10438 10968
+ 10436 10969
+ 64 10970
+ 5 10971
+ 10466 10462
+ 10463 10973
+ 10461 10974
+ 10459 10975
+ 17 10976
= 10977 1
+ 5 10970
+ 64 10979
+ 17 10975
+ 10459 10981
= 10982 10478
= 10981 1
+ 5 10969
+ 10436 10985
+ 17 10974
+ 10461 10987
= 10988 10485
= 10987 1
+ 5 10968
+ 10438 10991
+ 17 10973
+ 10463 10993
= 10994 10492
+ 17 10499
+ 10466 25
= 10996 10997
spec 10052 10441 10053
spec 10998 10437 10999
refl 10992
law 11001
subst 10995 10991 10880 11000 11002
+ 17 10492
+ 10463 25
= 11004 11005
spec 10052 10438 10053
spec 11006 10968 11007
subst 10990 10992 10881 11003 11008
refl 10986
law 11010
subst 10989 10985 10881 11009 11011
+ 17 10485
+ 10461 25
= 11013 11014
spec 10052 10436 10053
spec 11015 10969 11016
subst 10984 10986 10882 11012 11017
refl 10980
law 11019
subst 10983 10979 10882 11018 11020
+ 17 10478
+ 10459 25
= 11022 11023
spec 10052 64 10053
spec 11024 10970 11025
subst 10978 10980 10883 11021 11026
+ 10437 10962
+ 5 11028
+ 10462 10965
+ 17 11030
= 11031 25
= 11030 1
+ 10437 10961
+ 64 11034
+ 10462 10964
+ 10459 11036
= 11037 10478
= 11036 1
+ 10437 10628
+ 10436 11040
+ 10462 10630
+ 10461 11042
= 11043 10485
= 11042 1
+ 10437 10441
+ 10438 11046
+ 10462 10466
+ 10463 11048
= 11049 10492
spec 10518 10441 10519
refl 11047
law 11052
subst 11050 11046 10968 11051 11053
+ 10462 10492
+ 10463 10516
= 11055 11056
+ 9628 8
+ 9628 1
+ 5 11059
= 11058 11060
all 11061
spec 34 10437 1522
spec 11062 10438 11063
spec 11057 10441 11064
subst 11045 11047 10969 11054 11065
refl 11041
law 11067
subst 11044 11040 10969 11066 11068
+ 10462 10485
+ 10461 10516
= 11070 11071
spec 11062 10436 11063
spec 11072 10628 11073
subst 11039 11041 10970 11069 11074
refl 11035
law 11076
subst 11038 11034 10970 11075 11077
+ 10462 10478
+ 10459 10516
= 11079 11080
spec 11062 64 11063
spec 11081 10961 11082
subst 11033 11035 10971 11078 11083
refl 11029
law 11085
subst 11032 11028 10971 11084 11086
+ 10885 1
+ 17 10516
= 11088 11089
spec 9706 10437 9707
spec 11090 10962 11091
subst 10967 11029 10972 11087 11092
subst 10967 10972 10883 11027 11093
* 51 10502
* 10953 10502
+ 11095 11096
* 51 10885
* 10957 10885
+ 11098 11099
= 11100 1
+ 10502 11096
+ 10885 11099
= 11103 11088
= 11099 1
+ 10436 10441
+ 10836 11106
+ 10461 10466
+ 10838 11108
= 11109 1
+ 10438 11106
+ 64 11111
+ 10463 11108
+ 10459 11113
= 11114 10478
+ 10463 10485
+ 10461 10492
= 11116 11117
+ 10559 1
+ 5 11119
= 10562 11120
all 11121
spec 34 10438 1522
spec 11122 10436 11123
spec 11118 10441 11124
refl 11112
law 11126
subst 11115 11111 10961 11125 11127
spec 10841 11106 10842
subst 11110 11112 10962 11128 11129
* 10952 10502
+ 10846 11131
* 5 10885
* 10956 10885
+ 11133 11134
= 11135 1
+ 10836 11131
+ 10838 11134
= 11138 10839
= 11134 1
* 10952 5
* 10952 10437
+ 11141 11142
* 10956 17
* 10956 10462
+ 11144 11145
= 11146 1
+ 10436 11142
+ 10461 11145
= 11149 10485
= 11145 1
* 112 10437
* 1 11152
* 127 10462
* 5 11154
= 11155 59
= 11154 1
* 456 112
* 10430 127
= 11159 10298
refl 11158
law 11161
subst 11160 456 10437 10857 11162
= 1 11159
* 10430 1
* 127 400
= 11165 11166
all 10320
spec 86 112 1522
spec 11168 17 11169
spec 11167 112 11170
subst 11164 11158 11152 11171 11162
subst 11157 11158 10684 11163 11172
subst 11157 10684 10440 10698 11173
refl 11153
law 11175
subst 11156 11152 10440 11174 11176
* 10956 1
* 5 10306
= 11178 11179
spec 85 112 10303
spec 11180 10437 11181
subst 11151 11153 10441 11177 11182
refl 11148
law 11184
subst 11150 11142 10441 11183 11185
+ 1 11145
= 11146 11187
= 11144 1
* 1 148
* 5 146
= 11191 59
spec 10855 5 10856
refl 11190
law 11194
subst 11192 148 10435 11193 11195
spec 11180 5 11181
subst 11189 11190 10436 11196 11197
refl 11143
law 11199
subst 11188 11141 10436 11198 11200
subst 11147 11148 11106 11186 11201
* 10956 25
+ 11144 11178
= 11203 11204
* 17 267
* 11206 8
* 11206 5
* 11206 1
+ 11208 11209
= 11207 11210
all 11211
spec 74 10952 1522
spec 11212 5 11213
spec 11205 10437 11214
subst 11140 11143 11106 11202 11215
refl 11137
law 11217
subst 11139 11131 11106 11216 11218
+ 1 11134
= 11135 11220
refl 11132
law 11222
subst 11221 10846 10836 10851 11223
subst 11136 11137 11107 11219 11224
* 10957 1
+ 59 11178
= 11226 11227
spec 79 10952 9879
spec 11228 10502 11229
subst 11105 11132 11107 11225 11230
subst 11105 11107 10962 11130 11231
refl 11102
law 11233
subst 11104 11096 10962 11232 11234
+ 1 11099
= 11100 11236
= 11098 1
* 51 10437
+ 222 11239
* 51 10462
+ 4949 11241
= 11242 1
+ 5 11239
+ 17 11241
= 11245 25
spec 56 10437 1522
refl 11244
law 11248
subst 11246 11239 10437 11247 11249
+ 1 11241
= 11242 11251
spec 56 5 1522
refl 11240
law 11254
subst 11252 222 5 11253 11255
subst 11243 11244 10502 11250 11256
* 51 25
+ 4949 55
= 11258 11259
spec 2324 5 2325
spec 11260 10437 11261
subst 11238 11240 10502 11257 11262
refl 11097
law 11264
subst 11237 11095 10502 11263 11265
subst 11101 11102 10963 11235 11266
* 10958 1
+ 55 11226
= 11268 11269
spec 2344 10953 2345
spec 11270 10502 11271
subst 10960 11097 10963 11267 11272
subst 10960 10963 10883 11094 11273
* 10954 550
* 10958 10431
= 11276 11268
refl 11275
law 11278
subst 11277 550 10502 10861 11279
* 1 10431
= 10432 11281
= 758 1
+ 10953 51
+ 10957 51
= 11285 1
+ 51 10952
+ 1 11287
+ 5 216
= 11289 1519
spec 34 1 1522
spec 33 51 11291
spec 11290 10952 11292
+ 10952 51
+ 1 11294
+ 10956 51
+ 5 11296
= 11297 8
+ 10956 1
+ 1 10956
= 11299 11300
spec 15 10952 1522
spec 11301 51 11302
refl 11295
law 11304
subst 11298 11294 11287 11303 11305
+ 10957 1
+ 5 11299
= 11307 11308
spec 22 10952 9749
spec 11309 51 11310
subst 11286 11295 11288 11306 11311
subst 11286 11288 10954 11293 11312
s 10953
= 1 11285
+ 10953 0
s 11316
+ 10957 0
s 11318
= 11319 193
add0 10953
law 11321
refl 11317
law 11323
subst 11320 11316 10953 11322 11324
addS 10953 0
law 11326
subst 11286 11317 11314 11325 11327
refl 11284
law 11329
subst 11315 11284 11314 11328 11330
= 758 193
= 660 1
* 1804 1
* 9948 5
= 11335 1
+ 55 400
+ 222 10659
= 11338 1
+ 1 400
+ 5 10659
= 11341 8
spec 10855 1 10856
refl 11340
law 11344
subst 11342 400 10952 11343 11345
+ 1 10659
= 11338 11347
refl 11337
law 11349
subst 11348 55 1 10365 11350
subst 11339 11340 10953 11346 11351
* 9948 1
+ 55 10306
= 11353 11354
spec 2344 112 2345
spec 11355 1 11356
subst 11336 11337 10953 11352 11357
= 660 64
refl 335
law 11360
subst 11359 254 1804 10829 11361
subst 11333 11334 10953 11358 11362
refl 549
law 11364
subst 11332 335 10953 11363 11365
subst 11283 11314 11284 11331 11366
subst 11283 11284 10954 11313 11367
refl 551
law 11369
subst 11282 549 10954 11368 11370
subst 10951 11275 10955 11280 11371
subst 10951 10955 10883 11274 11372
refl 552
law 11374
subst 10950 551 10883 11373 11375
subst 10434 10884 10447 10949 11376
subst 10434 10447 556 10879 11377
gen 11378
gen 11379
gen 11380
gen 11381
mp 561 10429 11382
intro 11383
imp 530 9161
all 11385
imp 11386 89
all 11387
imp 11388 89
imp 204 11389
all 11390
spec 11390 1 1522
spec 92 1 1522
mp 92 11392 11393
intro 11394
imp 334 9161
all 11396
imp 11397 89
all 11398
imp 11399 89
imp 486 11400
imp 11390 11401
all 11402
= 7 0
imp 11404 89
all 11405
imp 11406 89
imp 11407 539
all 11408
imp 11409 89
all 11410
imp 11411 89
imp 97 11412
ind 11390
* 6 112
s 11415
* 11416 1
* 350 0
s 11418
= 11417 11419
imp 11420 89
all 11421
imp 11422 89
imp 11407 11423
all 11424
spec 11410 0 1522
spec 181 1 1522
imp 97 186
imp 7684 11428
= 757 17
imp 11430 89
all 11431
imp 11432 89
imp 108 7724
imp 11433 11434
all 11435
spec 125 193 1522
spec 11436 0 11437
spec 11429 1 11438
mp 11407 11439 1522
spec 97 1 1522
mp 97 11440 11441
mp 180 11427 11442
intro 11443
dne 11444
intro 11445
gen 11446
mp 11425 11426 11447
intro 11448
intro 11449
mp 11413 11414 11450
spec 8364 5 8365
mp 102 11452 8367
mp 486 11453 1522
mp 204 1522 11454
= 7 653
imp 11456 89
all 11457
imp 11458 89
* 7826 17
s 11460
= 9171 11461
imp 11462 89
all 11463
imp 11464 89
imp 11459 11465
all 11466
imp 11467 89
all 11468
imp 11469 89
* 491 5
= 11471 9382
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
all 11476
= 113 112
imp 11478 89
all 11479
imp 11480 89
* 606 5
= 11482 9393
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
all 11487
imp 11488 89
imp 9154 11489
imp 9321 11490
imp 7824 11491
imp 7817 11492
imp 7340 7874
imp 391 11494
all 11495
* 777 5
s 9418
= 11497 11498
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
all 11503
imp 11504 89
imp 486 11505
imp 7955 11506
imp 11496 11507
imp 7870 11508
all 11509
= 216 611
imp 11511 89
all 11512
imp 11513 89
= 59 782
imp 11515 89
all 11516
imp 11517 89
imp 471 11518
imp 391 11519
all 11520
* 810 5
* 5432 1
s 11523
= 11522 11524
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 486 11531
imp 482 11532
imp 11521 11533
imp 11514 11534
all 11535
all 11536
spec 507 112 1522
spec 11537 17 11538
spec 11510 17 11539
spec 11493 5 11540
mp 467 11541 1522
mp 478 11542 1522
spec 92 17 1522
mp 11481 11543 11544
mp 832 11545 1522
= 7 655
imp 11547 89
all 11548
imp 11549 89
* 9511 17
s 11551
= 9543 11552
imp 11553 89
all 11554
imp 11555 89
imp 11550 11556
all 11557
imp 11558 89
all 11559
imp 11560 89
= 7 1097
imp 11562 89
all 11563
imp 11564 89
* 8111 1
* 8145 17
s 11567
= 11566 11568
imp 11569 89
all 11570
imp 11571 89
imp 11565 11572
all 11573
imp 11574 89
all 11575
imp 11576 89
* 127 11552
+ 11578 17
* 9511 11579
s 11580
= 9543 11581
imp 11582 89
all 11583
imp 11584 89
imp 11550 11585
all 11586
* 17 9382
+ 11588 1
spec 11575 11589 1522
* 810 1
= 11591 5
imp 11592 89
all 11593
imp 11594 89
s 9620
* 9220 11596
* 112 11596
+ 11598 5
* 7826 11599
s 11600
= 1 11581
* 9511 1
s 11603
* 127 11604
+ 11605 1
* 9511 11606
s 11607
* 9513 11604
= 11608 11609
* 8145 1
s 11611
* 5 11612
+ 11613 1
* 8145 11614
s 11615
* 8145 5
s 11617
* 11618 11612
= 11616 11619
all 11620
spec 518 7826 1522
spec 11621 112 11622
spec 11610 5 11623
refl 11601
law 11625
subst 11602 11601 11597 11624 11626
imp 3398 89
* 9513 11552
= 9543 11629
imp 11630 89
all 11631
imp 11632 89
* 8145 267
s 11634
= 11591 11635
imp 11636 89
all 11637
imp 11638 89
* 11635 5
= 11591 11640
imp 11641 89
all 11642
imp 11643 89
imp 11639 11644
= 9463 17
imp 11646 89
all 11647
imp 11648 89
= 9463 69
imp 11650 89
all 11651
imp 11652 89
imp 11649 11653
all 11654
* 193 604
s 11656
spec 411 11657 1522
spec 11655 9220 11658
spec 11645 11596 11659
= 7 267
imp 11661 89
all 11662
imp 11663 89
= 11566 11635
imp 11665 89
all 11666
imp 11667 89
imp 9540 11668
spec 11669 1 1522
spec 209 127 9106
spec 414 1 1522
spec 413 127 11672
mp 11550 11673 1522
mp 7186 11671 11674
mp 11628 11675 1522
mp 11664 11670 11676
mp 9547 11660 11677
mp 11633 1522 11678
intro 11679
* 8145 112
s 11681
* 11635 11682
= 11566 11683
imp 11684 89
all 11685
imp 11686 89
subst 2971 1 127 1522 2975
* 1097 782
s 11689
* 11690 1
= 11691 5
imp 11692 89
all 11693
imp 11694 89
* 11596 9220
= 1 11629
* 9513 1
* 1 9513
= 11698 11699
spec 66 9220 1522
spec 11700 11596 11701
refl 11597
law 11703
subst 11697 11597 11696 11702 11704
* 5383 1
= 11706 11552
imp 11707 89
all 11708
imp 11709 89
= 11691 11682
imp 11711 89
all 11712
imp 11713 89
* 11682 5
= 11691 11715
imp 11716 89
all 11717
imp 11718 89
imp 11714 11719
* 850 815
s 11721
* 11722 1
= 11723 17
imp 11724 89
all 11725
imp 11726 89
= 11723 69
imp 11728 89
all 11729
imp 11730 89
imp 11727 11731
all 11732
spec 411 5331 1522
spec 11733 11596 11734
spec 11720 9220 11735
* 5331 17
= 11737 11596
spec 11708 17 1522
mp 11738 11739 1522
intro 11740
mp 11710 11736 11741
subst 11695 11696 11597 11705 11742
subst 11687 127 1 11688 11743
mp 11633 1522 11744
intro 11745
mp 11628 11680 11746
intro 11747
dne 11748
subst 11595 11597 11601 11627 11749
intro 11750
gen 11751
mp 11587 11590 11752
intro 11753
mp 11577 1522 11754
intro 11755
gen 11756
mp 11474 1522 11757
intro 11758
dne 11759
mp 11561 1522 11760
intro 11761
gen 11762
mp 11477 11546 11763
intro 11764
dne 11765
mp 11470 1522 11766
intro 11767
gen 11768
mp 11388 11455 11769
intro 11770
dne 11771
intro 11772
intro 11773
gen 11774
mp 11403 11451 11775
mp 11391 11395 11776
intro 11777
intro 11778
gen 11779
gen 11780
mp 548 11384 11781
intro 11782
s 148
* 17 11784
+ 11785 5
* 112 11786
s 11787
= 11788 1
* 17 17
* 5 11790
* 1 11791
* 1 17
+ 11793 10459
+ 11792 11794
+ 51 11795
s 456
* 11797 11784
= 1 11798
= 11798 1
+ 51 10459
+ 51 11793
* 11801 11802
+ 51 10437
+ 51 10435
* 11804 11805
= 11806 1
+ 11792 10459
+ 11802 11808
* 5 10440
+ 11810 10437
+ 11805 11811
= 11812 1
+ 11793 11808
+ 51 11814
+ 10435 11811
+ 51 11816
= 11817 216
+ 11810 1
+ 10435 11819
+ 10435 1
+ 11810 11821
= 11820 11822
+ 10460 8
+ 10460 1
+ 5 11825
= 11824 11826
all 11827
spec 34 11793 1522
spec 11828 11792 11829
spec 11823 10459 11830
refl 11815
law 11832
subst 11818 11814 11795 11831 11833
+ 11805 1
+ 51 11821
= 11835 11836
spec 1521 11793 1523
spec 11837 11808 11838
subst 11813 11815 11796 11834 11839
* 51 11802
* 10459 11802
+ 11841 11842
* 51 11805
* 10437 11805
+ 11844 11845
= 11846 1
+ 11802 11842
+ 11805 11845
= 11849 11835
= 11845 1
+ 10459 11792
+ 10437 1
+ 1 10437
= 11853 11854
spec 15 10459 1522
spec 11855 11792 11856
* 10459 11793
+ 10756 11858
* 10437 51
* 10437 10435
+ 11860 11861
= 11862 1
+ 10459 11858
+ 10437 11861
= 11865 11853
= 11861 1
* 1 11790
* 5 11868
* 5 10439
* 17 11870
= 11871 1
* 64 11790
spec 10765 11790 10766
* 59 11790
* 69 10439
* 1 10439
= 11876 11877
= 70 11793
spec 66 5 1522
spec 11879 1 11880
refl 11875
law 11882
subst 11878 59 64 11881 11883
= 1 11876
* 148 1
* 112 59
= 11886 11887
all 11888
spec 86 5 1522
spec 11889 1 11890
spec 84 11790 11891
subst 11885 11875 11869 11892 11883
subst 11872 11875 11873 11884 11893
subst 11872 11873 11792 11874 11894
* 17 11793
* 5 11896
* 112 10435
* 17 11898
= 11899 70
= 11898 1
* 11793 17
* 10435 1
* 5 400
= 11903 11904
spec 85 17 10303
spec 11905 17 11906
* 70 17
* 148 112
= 11909 10952
= 400 10952
spec 66 17 1522
spec 11911 1 11912
refl 11908
law 11914
subst 11910 70 11793 11913 11915
= 1 11909
spec 10695 1 10696
spec 11888 17 11918
subst 11917 11908 11896 11919 11915
subst 11901 11908 11902 11916 11920
subst 11901 11902 11868 11907 11921
refl 11897
law 11923
subst 11900 11896 11868 11922 11924
* 17 400
= 10783 11926
spec 11889 17 11890
spec 11927 11793 11928
subst 11867 11897 11869 11925 11929
subst 11867 11869 11792 11895 11930
refl 11864
law 11932
subst 11866 11858 11792 11931 11933
+ 1 11861
= 11862 11935
spec 53 10459 1522
refl 11859
law 11938
subst 11936 10756 10459 11937 11939
subst 11863 11864 11852 11934 11940
* 10437 216
+ 11860 10783
= 11942 11943
* 10462 8
* 10462 5
+ 11946 10689
= 11945 11947
all 11948
spec 74 10459 1522
spec 11949 51 11950
spec 11944 11793 11951
subst 11851 11859 11852 11941 11952
subst 11851 11852 11808 11857 11953
refl 11848
law 11955
subst 11850 11842 11808 11954 11956
+ 1 11845
= 11846 11958
= 11844 1
* 51 11793
+ 2181 11961
* 51 10435
+ 2181 11963
= 11964 1
+ 51 11961
+ 51 11963
= 11967 216
spec 56 11793 1522
refl 11966
law 11970
subst 11968 11961 11793 11969 11971
+ 1 11963
= 11964 11973
refl 11962
law 11975
subst 11974 2181 51 2277 11976
subst 11965 11966 11802 11972 11977
spec 2320 11793 2326
subst 11960 11962 11802 11978 11979
refl 11843
law 11981
subst 11959 11841 11802 11980 11982
subst 11847 11848 11809 11957 11983
* 11804 1
+ 55 10783
= 11985 11986
spec 2344 10459 2345
spec 11987 11802 11988
subst 11807 11843 11809 11984 11989
subst 11807 11809 11796 11840 11990
* 11801 509
* 11804 11784
= 11993 11985
= 11784 1
+ 11793 51
+ 1 10435
= 11821 11997
spec 15 11793 1522
spec 11998 51 11999
s 11793
+ 10435 51
= 1 12002
= 12002 1
+ 11793 0
s 12005
+ 10435 0
s 12007
= 12008 193
add0 11793
law 12010
refl 12006
law 12012
subst 12009 12005 11793 12011 12013
addS 11793 0
law 12015
subst 12004 12006 12001 12014 12016
refl 11996
law 12018
subst 12003 11996 12001 12017 12019
= 11784 193
refl 509
law 12022
subst 12021 70 11793 11913 12023
subst 11995 12001 11996 12020 12024
subst 11995 11996 11802 12000 12025
refl 11992
law 12027
subst 11994 509 11802 12026 12028
* 1 11784
= 11798 12030
= 11797 1
+ 10459 51
spec 11855 51 11856
s 10459
+ 10437 51
= 1 12036
= 12036 1
+ 10459 0
s 12039
+ 10437 0
s 12041
= 12042 193
add0 10459
law 12044
refl 12040
law 12046
subst 12043 12039 10459 12045 12047
addS 10459 0
law 12049
subst 12038 12040 12035 12048 12050
refl 12033
law 12052
subst 12037 12033 12035 12051 12053
= 11797 193
spec 11911 5 11912
refl 514
law 12057
subst 12055 69 10459 12056 12058
subst 12032 12035 12033 12054 12059
subst 12032 12033 11801 12034 12060
refl 515
law 12062
subst 12031 514 11801 12061 12063
subst 11800 11992 11803 12029 12064
subst 11800 11803 11796 11991 12065
subst 11799 515 11796 12066 12063
+ 11795 51
+ 10435 10437
+ 11810 12069
+ 12070 51
= 12071 1
+ 51 11794
+ 11792 12073
+ 11810 216
+ 51 11819
= 12075 12076
* 17 10465
+ 12078 8
+ 12078 1
+ 5 12080
= 12079 12081
all 12082
spec 34 11792 1522
spec 12083 51 12084
spec 12077 11794 12085
+ 11794 51
+ 11792 12087
+ 12069 51
+ 11810 12089
= 12090 11819
= 12089 1
+ 11793 11801
+ 10435 216
= 12094 11836
spec 11828 51 11829
spec 12095 10459 12096
+ 11793 12033
+ 10435 12036
= 12099 11821
refl 12098
law 12101
subst 12100 12033 11801 12034 12102
+ 12069 1
+ 10435 11853
= 12104 12105
+ 10460 5
+ 12107 1
= 12108 11824
all 12109
spec 23 11793 1522
spec 12110 10459 12111
spec 12106 51 12112
subst 12092 12098 12093 12103 12113
subst 12092 12093 12073 12097 12114
refl 12088
law 12116
subst 12091 12087 12073 12115 12117
+ 12070 1
+ 11810 12104
= 12119 12120
+ 12078 5
+ 12122 1
= 12123 12079
all 12124
spec 23 11792 1522
spec 12125 11794 12126
spec 12121 51 12127
subst 12072 12088 12074 12118 12128
subst 12072 12074 11796 12086 12129
s 11795
= 1 12071
+ 11795 0
s 12133
+ 12070 0
s 12135
= 12136 193
add0 11795
law 12138
refl 12134
law 12140
subst 12137 12133 11795 12139 12141
addS 11795 0
law 12143
subst 12072 12134 12131 12142 12144
refl 12068
law 12146
subst 12132 12068 12131 12145 12147
= 11788 193
= 11787 1
* 1 10459
+ 12151 5
+ 1 12152
* 17 12153
* 5 10437
+ 12155 17
+ 5 12156
* 112 12157
= 12158 1
* 17 12152
+ 70 12160
* 112 12156
+ 148 12162
= 12163 1
+ 11793 12160
+ 10435 12162
= 12166 11821
= 12162 1
* 17 12151
+ 12169 69
* 112 12155
+ 12171 456
= 12172 1
+ 11792 69
+ 11810 456
= 12175 11819
refl 12174
law 12177
subst 12176 69 10459 12056 12178
+ 1 456
= 12172 12180
= 12171 1
* 17 10459
* 1 12183
* 5 11152
= 12185 59
= 11152 1
* 10459 17
spec 11927 17 11928
* 69 17
= 11158 10952
refl 12190
law 12192
subst 12191 69 10459 12056 12193
= 1 11158
* 456 1
* 112 70
= 12196 12197
spec 10695 5 10696
spec 12198 17 12199
subst 12195 12190 12183 12200 12193
subst 12187 12190 12188 12194 12201
subst 12187 12188 11791 12189 12202
refl 12184
law 12204
subst 12186 12183 11791 12203 12205
* 11793 10459
spec 11905 10459 11906
* 70 10459
* 148 10437
= 12210 10438
refl 12209
law 12212
subst 12211 70 11793 11913 12213
= 1 12210
spec 11888 10459 11918
subst 12215 12209 12169 12216 12213
subst 12182 12209 12207 12214 12217
subst 12182 12207 12184 12208 12218
subst 12182 12184 11792 12206 12219
refl 12170
law 12221
subst 12181 12169 11792 12220 12222
subst 12173 12174 11808 12179 12223
+ 12155 1
* 112 12225
+ 12171 400
= 12226 12227
spec 10662 12151 10663
spec 12228 5 12229
subst 12168 12170 11808 12224 12230
refl 12165
law 12232
subst 12167 12160 11808 12231 12233
+ 1 12162
= 12163 12235
refl 12161
law 12237
subst 12236 70 11793 11913 12238
subst 12164 12165 11814 12234 12239
spec 10662 1 10663
spec 9815 12152 12241
subst 12159 12161 11814 12240 12242
subst 12159 11814 11795 11831 12243
= 11787 400
= 11786 1
+ 12152 1
+ 12156 5
= 12248 1
+ 12151 13
+ 12155 8
+ 5 12225
= 12251 12252
* 17 10462
+ 12254 8
+ 12254 1
+ 5 12256
= 12255 12257
all 12258
spec 34 12151 1522
spec 12259 1 12260
spec 12253 5 12261
+ 12151 8
+ 12155 18
= 12264 12225
refl 12263
law 12266
subst 12265 8 13 10010 12267
+ 12156 1
+ 12155 25
= 12269 12270
+ 12254 5
+ 12272 1
= 12273 12255
all 12274
spec 23 12151 1522
spec 12275 5 12276
spec 12271 1 12277
subst 12249 12263 12250 12268 12278
subst 12249 12250 12153 12262 12279
= 11786 13
= 11785 1
* 5 11802
* 17 11805
= 12284 1
+ 5 12151
spec 9132 12151 9133
* 5 11793
+ 9799 12288
* 17 10435
+ 9802 12290
= 12291 1
+ 5 12288
+ 17 12290
= 12294 25
= 12290 1
* 64 17
spec 10765 17 10766
* 59 17
* 69 112
= 12300 10952
refl 12299
law 12302
subst 12301 59 64 11881 12303
= 1 12300
spec 84 17 11891
subst 12305 12299 12288 12306 12303
subst 12296 12299 12297 12304 12307
subst 12296 12297 12151 12298 12308
refl 12293
law 12310
subst 12295 12288 12151 12309 12311
+ 1 12290
= 12291 12313
refl 12289
law 12315
subst 12314 9799 5 9825 12316
subst 12292 12293 12286 12312 12317
spec 9832 11793 9833
subst 12285 12289 12286 12318 12319
subst 12285 12286 12152 12287 12320
= 11785 70
refl 510
law 12323
subst 12322 509 11802 12026 12324
subst 12282 12283 12152 12321 12325
refl 511
law 12327
subst 12281 510 12152 12326 12328
subst 12246 12247 12153 12280 12329
refl 512
law 12331
subst 12245 511 12153 12330 12332
subst 12150 12154 11795 12244 12333
refl 513
law 12335
subst 12149 512 11795 12334 12336
subst 11789 12131 12068 12148 12337
subst 11789 12068 11796 12130 12338
subst 11789 11796 515 12067 12339
gen 12340
gen 12341
gen 12342
mp 519 11783 12343
intro 12344
* 4055 5
* 5331 1
s 12347
= 12346 12348
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
all 12353
imp 12354 89
= 58 267
imp 12356 89
all 12357
spec 7823 193 1522
spec 220 1 1522
mp 220 12359 12360
= 113 127
imp 12362 89
all 12363
imp 12364 89
imp 727 186
imp 7646 12366
spec 11436 17 11437
spec 12367 112 12368
+ 193 5
= 12370 17
spec 528 5 1522
+ 6 17
= 12373 1
+ 51 13
+ 168 5
= 1 12376
= 12376 1
+ 51 17
+ 12379 5
= 12380 1
+ 51 18
= 12382 216
refl 1519
law 12384
subst 12383 8 13 10010 12385
+ 12379 1
+ 51 25
= 12387 12388
spec 1521 5 1523
spec 12389 1 12390
subst 12381 1519 12375 12386 12391
= 12376 13
= 168 1
+ 5 51
spec 9132 51 9133
+ 17 51
= 1 12397
= 12397 1
+ 5 0
s 12400
+ 17 0
s 12402
= 12403 193
add0 5
law 12405
refl 12401
law 12407
subst 12404 12400 5 12406 12408
addS 5 0
law 12410
subst 12399 12401 6 12409 12411
refl 12395
law 12413
subst 12398 12395 6 12412 12414
subst 12394 12395 1517 12396 12415
refl 7
law 12417
subst 12393 6 1517 12416 12418
subst 12378 1518 12375 12392 12419
subst 12377 7 12375 12420 12418
+ 216 5
spec 1521 1 1523
spec 1520 5 12423
= 12373 42
= 6 1
spec 15 1 1522
spec 14 51 12427
= 1 12395
= 12395 1
s 2292
= 12401 193
add0 1
law 12433
refl 12431
law 12435
subst 12432 2292 1 12434 12436
addS 1 0
law 12438
subst 12430 12431 193 12437 12439
refl 2395
law 12441
subst 12429 2395 193 12440 12442
subst 12426 2395 216 12428 12443
refl 12370
law 12445
subst 12425 193 216 12444 12446
subst 12374 12422 12375 12424 12447
subst 12374 12375 7 12421 12448
subst 12374 7 17 1522 12449
mp 12371 12372 12450
intro 12451
mp 530 12369 12452
mp 12365 12453 1522
mp 9154 12361 12454
* 4137 5
s 11706
= 12456 12457
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
all 12462
imp 12463 89
* 4055 1
* 4054 4054
* 4054 12466
s 12467
= 12465 12468
imp 12469 89
all 12470
= 216 4054
imp 12472 89
all 12473
imp 12474 89
spec 454 487 1522
= 216 660
imp 12477 89
all 12478
imp 12479 89
imp 391 12480
imp 9329 12481
spec 398 168 1522
spec 12482 267 12483
mp 9325 12484 9360
mp 7870 12485 1522
mp 12475 12476 12486
* 4191 5
s 11691
= 12488 12489
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
* 653 17
* 653 4136
* 12497 12498
+ 12499 5
* 4137 12500
= 12501 12457
imp 12502 89
all 12503
imp 12504 89
* 254 5
* 254 4054
* 12506 12507
+ 12508 1
spec 12494 12509 1522
* 4055 12509
* 5331 12508
s 12512
= 12511 12513
spec 12503 12508 1522
= 12501 1
* 4055 12508
+ 12517 12465
* 4137 12499
+ 12519 12456
= 12520 1
+ 12517 12468
* 4136 4136
* 4136 12523
s 12524
+ 12519 12525
= 12526 1
* 605 12508
s 12528
+ 12517 12529
* 5931 12499
s 12531
+ 12519 12532
= 12533 1
+ 4055 605
* 12535 12508
s 12536
+ 4137 5931
* 12538 12499
s 12539
* 1 12499
s 12541
= 12540 12542
= 1 5383
= 5383 1
+ 254 168
* 12546 604
s 12547
+ 653 254
* 12549 611
s 12550
= 12551 1
+ 4054 605
s 12553
= 1 12538
+ 4137 1
+ 4136 1
s 12557
= 12556 12558
spec 11 4054 1522
spec 12559 605 12560
refl 12535
law 12562
subst 12555 12535 12554 12561 12563
= 12551 193
* 12549 1
+ 663 335
= 12566 12567
+ 655 5
* 12569 1
+ 8577 59
= 12570 12571
all 12572
spec 80 254 1522
spec 12573 168 12574
spec 12568 604 12575
refl 12548
law 12577
subst 12565 12547 12553 12576 12578
subst 12552 12554 12535 12564 12579
* 1 611
s 12581
= 5383 12582
+ 254 17
s 12584
= 1 12549
addS 254 17
law 12587
refl 12546
law 12589
subst 12586 12546 12585 12588 12590
= 655 193
+ 653 112
= 1 12593
refl 12584
law 12595
subst 12594 12584 127 1522 12596
refl 653
law 12598
subst 12592 127 12584 12597 12599
subst 9973 12585 12546 12591 12600
refl 5331
law 12602
subst 12583 653 12546 12601 12603
subst 12545 12548 12535 12580 12604
subst 12544 5331 12535 12605 12603
refl 12537
law 12607
subst 12543 12535 5331 12606 12608
+ 12517 12528
s 12610
+ 12519 12531
s 12612
= 12613 193
= 1 12539
* 12538 1
* 4137 1
* 5931 1
+ 12617 12618
= 12616 12619
+ 4191 5
* 12621 1
* 4191 1
+ 12623 59
= 12622 12624
all 12625
spec 80 4055 1522
spec 12626 605 12627
spec 12620 12508 12628
refl 12536
law 12630
subst 12615 12536 12610 12629 12631
refl 12611
law 12633
subst 12614 12610 12536 12632 12634
addS 12517 12528
law 12636
subst 12534 12611 12537 12635 12637
subst 12534 12537 12513 12609 12638
+ 12519 193
= 12526 12640
= 1 12531
= 12531 1
* 168 12506
* 604 12507
* 12644 12645
* 611 12498
* 1 12647
= 12648 12524
* 254 12497
= 1 12650
= 12650 1
* 168 5
* 254 12653
* 254 17
* 653 12655
= 12656 663
refl 12654
law 12658
subst 12657 12653 604 1522 12659
+ 12155 10435
+ 10459 12661
+ 5 12662
= 1 12656
= 12656 1
+ 5 10459
* 1804 12666
* 9948 10442
= 12668 1
+ 12666 12661
+ 10442 1
+ 17 11853
= 12671 12672
spec 9706 10459 9707
spec 12673 12661 12674
* 51 12666
* 112 12666
+ 12676 12677
* 51 10442
* 127 10442
+ 12679 12680
= 12681 1
+ 12666 12677
+ 10442 12680
= 12684 12671
= 12680 1
+ 10435 12155
+ 1 10460
= 11825 12688
spec 15 10435 1522
spec 12689 12155 12690
* 112 10459
+ 148 12692
* 127 10437
+ 146 12694
= 12695 1
+ 10435 12692
+ 10460 12694
= 12698 11825
= 12694 1
* 5 456
* 17 10430
= 12702 70
refl 12701
law 12704
subst 12703 456 10437 10857 12705
* 10435 17
* 10460 1
* 17 10306
= 12708 12709
spec 11889 112 11890
spec 12710 17 12711
* 148 17
* 146 112
= 12714 10952
refl 12713
law 12716
subst 12715 148 10435 11193 12717
= 1 12714
* 146 1
* 127 70
= 12720 12721
spec 11168 5 11169
spec 12722 17 12723
subst 12719 12713 12692 12724 12717
subst 12700 12713 12707 12718 12725
subst 12700 12707 12701 12712 12726
subst 12700 12701 12155 12706 12727
refl 12697
law 12729
subst 12699 12692 12155 12728 12730
+ 1 12694
= 12695 12732
refl 12693
law 12734
subst 12733 148 10435 11193 12735
subst 12696 12697 12687 12731 12736
* 127 25
+ 146 10306
= 12738 12739
* 267 8
+ 10308 9964
= 12741 12742
all 12743
spec 74 112 1522
spec 12744 5 12745
spec 12740 10459 12746
subst 12686 12693 12687 12737 12747
subst 12686 12687 12661 12691 12748
refl 12683
law 12750
subst 12685 12677 12661 12749 12751
+ 1 12680
= 12681 12753
= 12679 1
* 51 10459
+ 222 12756
+ 4949 11239
= 12758 1
+ 5 12756
+ 17 11239
= 12761 25
spec 56 10459 1522
refl 12760
law 12764
subst 12762 12756 10459 12763 12765
+ 1 11239
= 12758 12767
refl 12757
law 12769
subst 12768 222 5 11253 12770
subst 12759 12760 12666 12766 12771
spec 11260 10459 11261
subst 12755 12757 12666 12772 12773
refl 12678
law 12775
subst 12754 12676 12666 12774 12776
subst 12682 12683 12670 12752 12777
spec 11355 12666 11356
subst 12669 12678 12670 12778 12779
subst 12669 12670 12663 12675 12780
* 1804 12653
* 9948 12655
= 12783 11353
= 12655 1
* 12379 5
* 1804 17
= 12787 1
+ 222 69
+ 4949 456
= 12790 1
+ 5 69
+ 17 456
= 12793 25
refl 12792
law 12795
subst 12794 69 10459 12056 12796
= 12790 12180
refl 12789
law 12799
subst 12798 222 5 11253 12800
subst 12791 12792 12666 12797 12801
= 11334 11337
spec 2344 17 2345
spec 12803 5 12804
subst 12788 12789 12666 12802 12805
= 12655 11793
= 254 1
spec 7456 51 7457
= 1 10811
= 10811 1
= 10816 193
add0 17
law 12813
refl 12403
law 12815
subst 12812 12402 17 12814 12816
addS 17 0
law 12818
subst 12811 12403 168 12817 12819
refl 12397
law 12821
subst 12810 12397 168 12820 12822
subst 12808 12397 12379 12809 12823
refl 12653
law 12825
subst 12807 168 12379 12824 12826
subst 12785 12786 12666 12806 12827
refl 12782
law 12829
subst 12784 12653 12666 12828 12830
* 1 12655
= 12656 12832
subst 12833 254 1804 10829 12659
subst 12665 12782 12667 12831 12834
subst 12665 12667 12663 12781 12835
subst 12664 12654 12663 12836 12659
+ 5 10435
* 12379 12838
+ 17 10460
* 1804 12840
= 12841 1
+ 10459 12155
+ 12838 12843
+ 10437 12254
+ 12840 12845
= 12846 1
+ 10435 12843
+ 5 12848
+ 10460 12845
+ 17 12850
= 12851 25
= 12850 1
+ 10459 12687
+ 10460 12254
+ 10437 12855
= 12856 11853
refl 12854
law 12858
subst 12857 12687 12661 12691 12859
+ 10460 11853
+ 10437 11825
= 12861 12862
+ 10575 8
+ 10575 1
+ 5 12865
= 12864 12866
all 12867
spec 34 10435 1522
spec 12868 10459 12869
spec 12863 12155 12870
subst 12853 12854 12662 12860 12871
refl 12849
law 12873
subst 12852 12848 12662 12872 12874
+ 12840 1
+ 17 11825
= 12876 12877
spec 9706 10435 9707
spec 12878 12843 12879
subst 12847 12849 12663 12875 12880
* 51 12838
* 17 12838
+ 12882 12883
* 51 12840
* 112 12840
+ 12885 12886
= 12887 1
+ 12838 12883
+ 12840 12886
= 12890 12876
= 12886 1
+ 69 12290
* 112 10460
+ 456 12894
= 12895 1
+ 10459 12290
+ 10437 12894
= 12898 11853
= 12894 1
* 10459 112
spec 11927 112 11928
* 456 127
= 12903 10298
refl 12300
law 12905
subst 12904 69 10459 12056 12906
= 1 12903
spec 12198 112 12199
subst 12908 12300 12290 12909 12906
subst 12900 12300 12901 12907 12910
subst 12900 12901 12155 12902 12911
refl 12897
law 12913
subst 12899 12290 12155 12912 12914
+ 1 12894
= 12895 12916
refl 12893
law 12918
subst 12917 69 10459 12056 12919
subst 12896 12897 12843 12915 12920
* 112 25
+ 456 400
= 12922 12923
spec 10662 5 10663
spec 12924 10435 12925
subst 12892 12893 12843 12921 12926
refl 12889
law 12928
subst 12891 12883 12843 12927 12929
+ 1 12886
= 12887 12931
= 12885 1
+ 222 11963
* 51 10460
+ 4949 12935
= 12936 1
+ 5 11963
+ 17 12935
= 12939 25
spec 56 10435 1522
refl 12938
law 12942
subst 12940 11963 10435 12941 12943
+ 1 12935
= 12936 12945
refl 12934
law 12947
subst 12946 222 5 11253 12948
subst 12937 12938 12838 12944 12949
spec 11260 10435 11261
subst 12933 12934 12838 12950 12951
refl 12884
law 12953
subst 12932 12882 12838 12952 12954
subst 12888 12889 12844 12930 12955
spec 12803 12838 12804
subst 12842 12884 12844 12956 12957
subst 12842 12844 12663 12881 12958
* 12379 12506
* 1804 12497
= 12961 11334
= 12497 1
* 1804 5
* 9948 17
= 12965 1
+ 222 148
+ 4949 146
= 12968 1
+ 5 148
+ 17 146
= 12971 25
refl 12970
law 12973
subst 12972 148 10435 11193 12974
+ 1 146
= 12968 12976
refl 12967
law 12978
subst 12977 222 5 11253 12979
subst 12969 12970 12838 12975 12980
spec 11355 5 11356
subst 12966 12967 12838 12981 12982
= 12497 11793
refl 12506
law 12985
subst 12984 254 1804 10829 12986
subst 12963 12964 12838 12983 12987
refl 12960
law 12989
subst 12962 12506 12838 12988 12990
* 1 12497
= 12650 12992
refl 12644
law 12994
subst 12993 168 12379 12824 12995
subst 12652 12960 12839 12991 12996
subst 12652 12839 12663 12959 12997
subst 12652 12663 12654 12837 12998
subst 12652 12654 4054 12660 12999
subst 12651 12644 4054 13000 12995
* 4136 1
= 13002 12524
= 1 12647
= 12647 1
* 604 254
* 13006 4054
* 611 653
* 13008 4136
* 1 4136
= 13009 13010
* 611 1
= 13012 12581
spec 66 604 1522
spec 13013 254 13014
refl 13007
law 13016
subst 13011 13006 4054 13015 13017
= 1 13009
* 13008 1
* 611 663
= 13020 13021
* 782 5
* 13023 1
* 782 59
= 13024 13025
all 13026
spec 86 604 1522
spec 13027 254 13028
spec 13022 4054 13029
subst 13019 13007 12645 13030 13017
subst 13005 13007 12466 13018 13031
refl 12645
law 13033
subst 13004 12645 12466 13032 13034
refl 12467
law 13036
subst 13003 12466 12645 13035 13037
subst 12649 4054 12644 13001 13038
* 12497 1
* 5931 13040
* 12650 13012
= 13041 13042
* 5950 59
* 782 1
* 660 13045
= 13044 13046
all 13047
* 3833 59
* 898 70
= 13049 13050
all 13051
all 13052
spec 462 168 1522
spec 13053 604 13054
spec 13048 12506 13055
spec 13043 12507 13056
subst 12643 12646 12467 13039 13057
refl 12528
law 13059
subst 12642 12528 12467 13058 13060
refl 12522
law 13062
subst 12641 12467 12528 13061 13063
subst 12527 12530 12513 12639 13064
+ 12519 1
= 12520 13066
refl 12518
law 13068
subst 13067 12465 12468 1522 13069
subst 12521 12522 12513 13065 13070
+ 12499 1
* 4137 13072
+ 12519 12617
= 13073 13074
* 4191 8
+ 12488 12623
= 13076 13077
all 13078
spec 74 4055 1522
spec 13079 12508 13080
spec 13075 1 13081
subst 12516 12518 12513 13071 13082
mp 12514 12515 13083
intro 13084
mp 12505 12510 13085
intro 13086
mp 12496 1522 13087
intro 13088
gen 13089
mp 12471 12487 13090
intro 13091
dne 13092
mp 12464 1522 13093
intro 13094
gen 13095
mp 12358 12455 13096
intro 13097
dne 13098
mp 12355 1522 13099
intro 13100
gen 13101
mp 485 1522 13102
intro 13103
dne 13104
intro 13105
intro 13106
intro 13107
intro 13108
gen 13109
gen 13110
gen 13111
gen 13112
mp 508 12345 13113
intro 13114
* 10430 69
= 13116 1
* 112 83
* 112 69
* 127 13119
= 13120 1
* 112 10764
* 146 148
= 1 13123
spec 12722 70 12723
refl 458
law 13126
subst 13124 458 13122 13125 13127
= 13120 10306
= 13119 1
* 17 148
= 1 13131
= 13131 1
= 13131 70
refl 10764
law 13135
subst 13134 70 11793 11913 13136
subst 13133 12288 12151 12309 13137
subst 13132 10764 12151 13138 13136
* 17 64
= 12692 1
* 1 69
= 12701 59
refl 13142
law 13144
subst 13143 69 10459 12056 13145
* 11793 5
spec 11905 5 11906
* 70 5
= 12713 11793
refl 13149
law 13151
subst 13150 70 11793 11913 13152
= 1 12713
spec 11888 5 11918
subst 13154 13149 13140 13155 13152
subst 13141 13149 13147 13153 13156
subst 13141 13147 13142 13148 13157
subst 13141 13142 12151 13146 13158
= 13119 400
refl 83
law 13161
subst 13160 59 64 11881 13162
subst 13130 13140 12151 13159 13163
subst 13130 12151 10764 13139 13164
refl 13118
law 13166
subst 13129 83 10764 13165 13167
subst 13121 13122 458 13128 13168
spec 11167 59 11170
subst 13117 13118 458 13169 13170
gen 13171
gen 13172
gen 13173
gen 13174
mp 463 13115 13175
intro 13176
spec 445 1 1522
mp 391 13178 1522
* 168 1
* 17 11790
s 13181
= 13180 13182
imp 13183 89
all 13184
imp 13185 89
s 59
* 6 13187
= 13188 449
spec 13184 13187 1522
s 64
* 193 13191
* 1 1
* 1 13193
s 13194
= 13192 13195
subst 8125 5 193 1522 8127
* 6 5
s 13198
* 6426 13199
= 13200 1
+ 13193 13194
+ 13193 13202
+ 13193 13203
+ 1 13204
+ 1 13205
+ 1 13206
+ 51 13207
+ 51 13208
* 193 193
* 193 13210
s 13211
* 6 6
* 6 13213
s 13214
= 1 13215
= 13215 1
+ 13208 51
+ 447 448
+ 447 13219
+ 447 13220
+ 5 13221
+ 5 13222
+ 5 13223
+ 51 13224
+ 13225 51
= 13226 1
+ 13207 51
+ 51 13228
+ 13224 51
+ 51 13230
= 13231 216
= 13230 1
+ 51 13206
+ 1 13234
spec 11290 13206 11292
+ 13206 51
+ 1 13237
+ 13223 51
+ 5 13239
= 13240 8
= 13239 1
+ 51 13205
+ 1 13243
spec 11290 13205 11292
+ 13205 51
+ 1 13246
+ 13222 51
+ 5 13248
= 13249 8
= 13248 1
+ 51 13204
+ 1 13252
spec 11290 13204 11292
+ 13204 51
+ 1 13255
+ 13221 51
+ 5 13257
= 13258 8
= 13257 1
+ 51 13203
+ 13193 13261
+ 447 216
+ 447 1
+ 51 13264
= 13263 13265
+ 11790 8
+ 11790 1
+ 5 13268
= 13267 13269
all 13270
spec 34 13193 1522
spec 13271 51 13272
spec 13266 13203 13273
+ 13203 51
+ 13193 13275
+ 13220 51
+ 447 13277
= 13278 13264
= 13277 1
+ 51 13202
+ 13193 13281
spec 13266 13202 13273
+ 13202 51
+ 13193 13284
+ 13219 51
+ 447 13286
= 13287 13264
= 13286 1
+ 51 13194
+ 13193 13290
spec 13266 13194 13273
+ 13194 51
+ 13193 13293
+ 448 51
+ 447 13295
= 13296 13264
+ 448 1
+ 1 448
= 13298 13299
spec 15 13194 1522
spec 13300 51 13301
refl 13294
law 13303
subst 13297 13293 13290 13302 13304
+ 13219 1
+ 447 13298
= 13306 13307
+ 11790 5
+ 13309 1
= 13310 13267
all 13311
spec 23 13193 1522
spec 13312 13194 13313
spec 13308 51 13314
subst 13289 13294 13291 13305 13315
subst 13289 13291 13281 13292 13316
refl 13285
law 13318
subst 13288 13284 13281 13317 13319
+ 13220 1
+ 447 13306
= 13321 13322
spec 13312 13202 13313
spec 13323 51 13324
subst 13280 13285 13282 13320 13325
subst 13280 13282 13261 13283 13326
refl 13276
law 13328
subst 13279 13275 13261 13327 13329
+ 13221 1
+ 447 13321
= 13331 13332
spec 13312 13203 13313
spec 13333 51 13334
subst 13260 13276 13262 13330 13335
subst 13260 13262 13252 13274 13336
refl 13256
law 13338
subst 13259 13255 13252 13337 13339
+ 13222 1
+ 5 13331
= 13341 13342
spec 22 13204 9749
spec 13343 51 13344
subst 13251 13256 13253 13340 13345
subst 13251 13253 13243 13254 13346
refl 13247
law 13348
subst 13250 13246 13243 13347 13349
+ 13223 1
+ 5 13341
= 13351 13352
spec 22 13205 9749
spec 13353 51 13354
subst 13242 13247 13244 13350 13355
subst 13242 13244 13234 13245 13356
refl 13238
law 13358
subst 13241 13237 13234 13357 13359
+ 13224 1
+ 5 13351
= 13361 13362
spec 22 13206 9749
spec 13363 51 13364
subst 13233 13238 13235 13360 13365
subst 13233 13235 13208 13236 13366
refl 13229
law 13368
subst 13232 13228 13208 13367 13369
+ 13225 1
+ 51 13361
= 13371 13372
spec 1521 13207 1523
spec 13373 51 13374
subst 13227 13229 13209 13370 13375
s 13208
= 1 13226
+ 13208 0
s 13379
+ 13225 0
s 13381
= 13382 193
add0 13208
law 13384
refl 13380
law 13386
subst 13383 13379 13208 13385 13387
addS 13208 0
law 13389
subst 13227 13380 13377 13388 13390
refl 13218
law 13392
subst 13378 13218 13377 13391 13393
= 13215 193
= 13214 1
+ 1 13193
+ 1 13397
+ 51 13398
* 216 13399
+ 5 447
+ 5 13401
+ 51 13402
* 1517 13403
= 13404 1
+ 1 13203
+ 13399 13406
+ 5 13220
+ 13403 13408
= 13409 1
+ 13398 13406
+ 51 13411
+ 13402 13408
+ 51 13413
= 13414 216
= 13413 1
+ 13397 13406
+ 1 13417
+ 13401 13408
+ 5 13419
= 13420 8
= 13419 1
+ 13193 13406
+ 1 13423
+ 447 13408
+ 5 13425
= 13426 8
+ 447 8
+ 5 13264
= 13428 13429
spec 13271 1 13272
spec 13430 13203 13431
refl 13424
law 13433
subst 13427 13423 13205 13432 13434
+ 13401 1
= 13436 13429
spec 22 13193 9749
spec 13437 13406 13438
subst 13422 13424 13206 13435 13439
refl 13418
law 13441
subst 13421 13417 13206 13440 13442
+ 13402 1
+ 5 13436
= 13444 13445
spec 22 13397 9749
spec 13446 13406 13447
subst 13416 13418 13207 13443 13448
refl 13412
law 13450
subst 13415 13411 13207 13449 13451
+ 13403 1
+ 51 13444
= 13453 13454
spec 1521 13398 1523
spec 13455 13406 13456
subst 13410 13412 13208 13452 13457
* 51 13399
* 1 13399
+ 13459 13460
* 51 13403
* 5 13403
+ 13462 13463
= 13464 1
+ 13399 13460
+ 13403 13463
= 13467 13453
= 13463 1
* 1 13398
+ 52 13470
* 5 13402
+ 9799 13472
= 13473 1
+ 1 13470
+ 5 13472
= 13476 8
= 13472 1
* 1 13397
+ 13193 13479
* 5 13401
+ 447 13481
= 13482 13264
* 5 8
+ 447 59
= 13484 13485
spec 73 1 9853
spec 13486 13193 13487
refl 13480
law 13489
subst 13483 13479 13202 13488 13490
spec 13486 13397 13487
subst 13478 13480 13203 13491 13492
refl 13475
law 13494
subst 13477 13470 13203 13493 13495
+ 1 13472
= 13473 13497
refl 13471
law 13499
subst 13498 52 1 9861 13500
subst 13474 13475 13406 13496 13501
spec 9868 13398 9869
subst 13469 13471 13406 13502 13503
refl 13466
law 13505
subst 13468 13460 13406 13504 13506
+ 1 13463
= 13464 13508
= 13462 1
* 51 13398
+ 2181 13511
* 51 13402
+ 2181 13513
= 13514 1
+ 51 13511
+ 51 13513
= 13517 216
= 13513 1
* 51 13397
+ 55 13520
* 51 13401
+ 222 13522
= 13523 1
+ 1 13520
+ 5 13522
= 13526 8
= 13522 1
* 51 13193
+ 55 13529
* 51 447
+ 222 13531
= 13532 1
+ 1 13529
+ 5 13531
= 13535 8
spec 56 13193 1522
refl 13534
law 13538
subst 13536 13529 13193 13537 13539
+ 1 13531
= 13532 13541
refl 13530
law 13543
subst 13542 55 1 10365 13544
subst 13533 13534 13397 13540 13545
spec 2324 1 2325
spec 2323 13193 13547
subst 13528 13530 13397 13546 13548
refl 13525
law 13550
subst 13527 13520 13397 13549 13551
+ 1 13522
= 13523 13553
refl 13521
law 13555
subst 13554 55 1 10365 13556
subst 13524 13525 13398 13552 13557
spec 2323 13397 13547
subst 13519 13521 13398 13558 13559
refl 13516
law 13561
subst 13518 13511 13398 13560 13562
+ 1 13513
= 13514 13564
refl 13512
law 13566
subst 13565 2181 51 2277 13567
subst 13515 13516 13399 13563 13568
spec 2320 13398 2326
subst 13510 13512 13399 13569 13570
refl 13461
law 13572
subst 13509 13459 13399 13571 13573
subst 13465 13466 13407 13507 13574
spec 2344 1 2345
spec 2343 13399 13576
subst 13405 13461 13407 13575 13577
subst 13405 13407 13208 13458 13578
* 216 13210
* 1517 13213
= 13581 2341
= 13213 1
* 216 216
* 1517 1517
= 13585 1
+ 216 13397
spec 1520 13397 12423
* 1 216
+ 2318 13589
* 51 1517
* 5 1517
+ 13591 13592
= 13593 1
+ 216 13589
+ 1517 13592
= 13596 1518
= 13592 1
+ 52 13193
+ 9799 447
+ 1 447
= 13600 13601
refl 13599
law 13603
subst 13602 52 1 9861 13604
spec 9868 1 9869
subst 13598 13599 13397 13605 13606
refl 13595
law 13608
subst 13597 13589 13397 13607 13609
+ 1 13592
= 13593 13611
= 13591 1
+ 2181 222
= 13614 1
+ 51 55
+ 51 222
= 13617 216
refl 13616
law 13619
subst 13618 55 1 10365 13620
+ 1 222
= 13614 13622
refl 2319
law 13624
subst 13623 2181 51 2277 13625
subst 13615 13616 216 13621 13626
spec 2320 1 2326
subst 13613 2319 216 13627 13628
refl 13590
law 13630
subst 13612 2318 216 13629 13631
subst 13594 13595 13587 13610 13632
spec 2343 216 13576
subst 13586 13590 13587 13633 13634
subst 13586 13587 13399 13588 13635
* 216 193
* 1517 6
= 13638 2341
refl 13637
law 13640
subst 13639 193 216 12444 13641
* 1 6
= 13213 13643
refl 13210
law 13645
subst 13644 193 216 12444 13646
subst 13583 13637 13584 13642 13647
subst 13583 13584 13399 13636 13648
refl 13580
law 13650
subst 13582 13210 13399 13649 13651
* 1 13213
= 13214 13653
refl 13211
law 13655
subst 13654 193 216 12444 13656
subst 13396 13580 13400 13652 13657
subst 13396 13400 13208 13579 13658
refl 13212
law 13660
subst 13395 13211 13208 13659 13661
subst 13217 13377 13218 13394 13662
subst 13217 13218 13209 13376 13663
subst 13216 13212 13209 13664 13661
+ 51 13397
* 1515 13666
+ 51 1517
+ 51 13401
* 13668 13669
= 13670 1
+ 1 13406
+ 51 13672
+ 13666 13673
+ 5 13408
+ 51 13675
+ 13669 13676
= 13677 1
+ 13397 13673
+ 51 13679
+ 13401 13676
+ 51 13681
= 13682 216
= 13681 1
+ 13193 13673
+ 1 13685
+ 447 13676
+ 5 13687
= 13688 8
= 13687 1
+ 13193 13672
+ 51 13691
+ 447 13675
+ 51 13693
= 13694 216
= 13693 1
spec 13430 13406 13431
subst 13696 13424 13206 13435 13697
refl 13692
law 13699
subst 13695 13691 13206 13698 13700
spec 13266 13672 13273
subst 13690 13692 13234 13701 13702
refl 13686
law 13704
subst 13689 13685 13234 13703 13705
spec 13437 13673 13438
subst 13684 13686 13235 13706 13707
subst 13684 13235 13208 13236 13708
refl 13680
law 13710
subst 13683 13679 13208 13709 13711
+ 13669 1
+ 51 13436
= 13713 13714
spec 1521 13397 1523
spec 13715 13673 13716
subst 13678 13680 13209 13712 13717
* 51 13666
* 216 13666
+ 13719 13720
* 51 13669
* 1517 13669
+ 13722 13723
= 13724 1
+ 13666 13720
+ 13669 13723
= 13727 13713
= 13723 1
+ 1 13202
+ 13666 13730
+ 5 13219
+ 13669 13732
= 13733 1
+ 13397 13730
+ 51 13735
+ 13401 13732
+ 51 13737
= 13738 216
= 13737 1
+ 13193 13730
+ 1 13741
+ 447 13732
+ 5 13743
= 13744 8
spec 13430 13202 13431
refl 13742
law 13747
subst 13745 13741 13406 13746 13748
spec 13437 13730 13438
subst 13740 13742 13672 13749 13750
refl 13736
law 13752
subst 13739 13735 13672 13751 13753
spec 13715 13730 13716
subst 13734 13736 13673 13754 13755
* 1 13666
+ 13719 13757
* 5 13669
+ 13722 13759
= 13760 1
+ 13666 13757
+ 13669 13759
= 13763 13713
= 13759 1
+ 52 13479
+ 9799 13481
= 13767 1
+ 1 13479
+ 5 13481
= 13770 8
refl 13769
law 13772
subst 13771 13479 13202 13488 13773
+ 1 13481
= 13767 13775
refl 13766
law 13777
subst 13776 52 1 9861 13778
subst 13768 13769 13730 13774 13779
spec 9868 13397 9869
subst 13765 13766 13730 13780 13781
refl 13762
law 13783
subst 13764 13757 13730 13782 13784
+ 1 13759
= 13760 13786
= 13722 1
+ 2181 13520
+ 2181 13522
= 13790 1
+ 51 13520
+ 51 13522
= 13793 216
refl 13792
law 13795
subst 13794 13520 13397 13549 13796
= 13790 13553
refl 13789
law 13799
subst 13798 2181 51 2277 13800
subst 13791 13792 13666 13797 13801
spec 2320 13397 2326
subst 13788 13789 13666 13802 13803
refl 13758
law 13805
subst 13787 13719 13666 13804 13806
subst 13761 13762 13731 13785 13807
spec 2343 13666 13576
subst 13729 13758 13731 13808 13809
subst 13729 13731 13673 13756 13810
refl 13726
law 13812
subst 13728 13720 13673 13811 13813
+ 1 13723
= 13724 13815
refl 13721
law 13817
subst 13816 13719 13666 13804 13818
subst 13725 13726 13674 13814 13819
* 13668 1
+ 55 2341
= 13821 13822
spec 2344 216 2345
spec 13823 13666 13824
subst 13671 13721 13674 13820 13825
subst 13671 13674 13209 13718 13826
* 193 1
s 13828
* 1515 13829
* 13668 13199
= 13831 13821
= 13199 1
+ 13397 51
+ 13401 51
= 13835 1
+ 51 13193
+ 1 13837
spec 11290 13193 11292
+ 13193 51
+ 1 13840
+ 447 51
+ 5 13842
= 13843 8
= 13264 13601
spec 15 13193 1522
spec 13845 51 13846
refl 13841
law 13848
subst 13844 13840 13837 13847 13849
spec 13437 51 13438
subst 13836 13841 13838 13850 13851
subst 13836 13838 13666 13839 13852
s 13397
= 1 13835
+ 13397 0
s 13856
+ 13401 0
s 13858
= 13859 193
add0 13397
law 13861
refl 13857
law 13863
subst 13860 13856 13397 13862 13864
addS 13397 0
law 13866
subst 13836 13857 13854 13865 13867
refl 13834
law 13869
subst 13855 13834 13854 13868 13870
= 13199 193
= 13198 1
* 216 1
* 1517 5
= 13875 1
+ 55 13193
+ 222 447
= 13878 13601
refl 13877
law 13880
subst 13879 55 1 10365 13881
spec 2343 1 13576
subst 13876 13877 13397 13882 13883
= 13198 64
refl 13828
law 13886
subst 13885 193 216 12444 13887
subst 13873 13874 13397 13884 13888
refl 13829
law 13890
subst 13872 13828 13397 13889 13891
subst 13833 13854 13834 13871 13892
subst 13833 13834 13666 13853 13893
refl 13830
law 13895
subst 13832 13829 13666 13894 13896
* 1 13199
= 13200 13898
s 193
= 6426 1
+ 216 51
+ 1517 51
= 13903 1
+ 51 2395
+ 51 12395
= 13906 216
refl 13905
law 13908
subst 13907 2395 216 12428 13909
spec 1520 51 12423
subst 13904 13905 1515 13910 13911
s 216
= 1 13903
+ 216 0
s 13915
+ 1517 0
s 13917
= 13918 193
add0 216
law 13920
refl 13916
law 13922
subst 13919 13915 216 13921 13923
addS 216 0
law 13925
subst 13904 13916 13913 13924 13926
refl 13902
law 13928
subst 13914 13902 13913 13927 13929
= 6426 193
refl 13900
law 13932
subst 13931 193 216 12444 13933
subst 13901 13913 13902 13930 13934
subst 13901 13902 1515 13912 13935
* 13900 13829
refl 13937
law 13938
subst 13899 13900 1515 13936 13939
subst 13201 13830 13667 13897 13940
subst 13201 13667 13209 13827 13941
subst 13201 13209 13212 13665 13942
subst 13196 193 5 13197 13943
mp 13189 13190 13944
intro 13945
mp 13186 1522 13946
intro 13947
gen 13948
mp 196 13179 13949
intro 13950
dne 13951
intro 13952
gen 13953
mp 455 13177 13954
intro 13955
spec 198 1 1522
= 0 1
imp 13958 89
imp 391 13959
spec 189 0 1522
spec 13960 1 13961
mp 391 13962 1522
subst 2971 1 0 1522 2975
mp 13958 13963 13964
intro 13965
mp 192 13957 13966
intro 13967
gen 13968
mp 446 13956 13969
intro 13970
= 8 254
imp 13972 89
all 13973
imp 13974 89
imp 13975 430
imp 391 13976
all 13977
imp 13978 434
imp 13979 89
imp 13980 89
imp 391 13981
imp 13982 89
imp 13983 89
all 13984
imp 13985 89
imp 442 13986
all 13987
= 8 0
imp 13989 89
all 13990
imp 13991 89
imp 13992 430
imp 391 13993
all 13994
imp 13995 200
imp 13996 89
imp 13997 89
imp 391 13998
imp 13999 89
imp 14000 89
all 14001
imp 14002 89
ind 442
= 59 168
imp 14005 89
all 14006
imp 14007 89
imp 13992 14008
imp 391 14009
all 14010
imp 102 89
imp 14011 14012
imp 14013 89
imp 14014 89
imp 220 14015
imp 14016 89
spec 14001 193 1522
mp 220 1522 12360
= 216 0
imp 14020 89
all 14021
imp 14022 89
spec 181 0 1522
imp 108 391
imp 387 14025
all 14026
spec 125 51 1522
spec 14027 1 14028
spec 14026 0 14029
mp 391 14030 1522
mp 13992 14031 1522
mp 14023 14024 14032
intro 14033
dne 14034
intro 14035
intro 14036
gen 14037
mp 14011 1522 14038
mp 102 14039 8367
intro 14040
mp 14014 14019 14041
intro 14042
mp 14017 14018 14043
intro 14044
mp 14003 14004 14045
= 8 653
imp 14047 89
all 14048
imp 14049 89
imp 14050 430
imp 391 14051
all 14052
imp 727 89
imp 14053 14054
imp 14055 89
imp 14056 89
imp 391 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
* 5 168
= 216 14063
imp 14064 89
all 14065
imp 14066 89
* 17 254
= 59 14068
imp 14069 89
all 14070
imp 14071 89
imp 13975 14072
imp 391 14073
all 14074
= 113 14063
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
imp 14075 14080
imp 14081 89
imp 14082 89
imp 14067 14083
imp 14084 89
spec 14060 13643 1522
= 216 168
imp 14087 89
all 14088
imp 14089 89
spec 398 1 1522
spec 397 6 14091
mp 391 14092 1522
spec 220 5 1522
mp 14090 14093 14094
mp 14067 1522 14095
= 1 168
imp 14097 89
= 70 112
imp 14099 89
all 14100
imp 14101 89
= 70 148
imp 14103 89
all 14104
imp 14105 89
imp 14102 14106
spec 411 1 1522
spec 410 5 14108
spec 14107 168 14109
imp 471 523
imp 391 14111
spec 14112 1 1522
mp 391 14113 1522
spec 413 17 11672
spec 209 168 9106
mp 13975 14116 1522
mp 14098 14117 1522
mp 334 14115 14118
mp 426 14114 14119
mp 430 14110 14120
mp 14072 1522 14121
intro 14122
= 64 14063
spec 14070 5 1522
= 11793 14068
subst 2971 1 168 1522 2975
* 1 254
= 335 14128
spec 66 168 1522
spec 14129 5 14130
subst 14126 168 1 14127 14131
mp 14124 14125 14132
intro 14133
mp 14072 1522 14134
intro 14135
mp 14098 14123 14136
intro 14137
dne 14138
intro 14139
intro 14140
gen 14141
mp 14075 1522 14142
= 8 14063
imp 14144 89
all 14145
imp 14146 89
spec 7449 1 7450
spec 9271 13643 14148
mp 121 14149 1522
spec 421 1 1522
spec 420 6 14151
mp 14090 14152 14094
mp 14147 14150 14153
mp 14079 14143 14154
intro 14155
mp 14082 14096 14156
intro 14157
mp 14085 14086 14158
intro 14159
intro 14160
mp 121 1522 1522
intro 14162
intro 14163
mp 435 1522 14164
intro 14165
dne 14166
mp 121 14161 14167
intro 14168
mp 433 1522 1522
intro 14170
intro 14171
mp 435 1522 14172
intro 14173
dne 14174
mp 433 14169 14175
intro 14176
mp 436 1522 1522
intro 14178
intro 14179
mp 438 1522 14180
intro 14181
dne 14182
mp 436 14177 14183
intro 14184
mp 438 1522 7624
intro 14186
dne 14187
mp 391 14185 14188
intro 14189
mp 439 14190 1522
mp 14062 1522 14191
intro 14192
gen 14193
mp 441 1522 14194
intro 14195
dne 14196
intro 14197
gen 14198
mp 13988 14046 14199
gen 14200
mp 444 13971 14201
intro 14202
+ 9802 1
= 14204 69
imp 14205 89
all 14206
imp 14207 89
= 25 9802
imp 14209 89
all 14210
imp 14211 89
= 113 10648
imp 14213 89
all 14214
imp 14215 89
+ 10648 1
= 14217 5
imp 14218 89
all 14219
imp 14220 89
imp 14221 121
imp 14216 14222
spec 9272 9799 9273
spec 14223 59 14224
= 5 9799
spec 9113 9799 9114
= 1 9802
refl 9799
law 14229
subst 14228 9799 5 9825 14230
mp 14226 14227 14231
mp 14212 14225 14232
= 14217 148
imp 14234 89
all 14235
imp 14236 89
imp 391 14237
imp 11481 14238
= 147 10659
imp 14240 89
all 14241
imp 14242 89
imp 108 14243
imp 9321 14244
all 14245
= 7178 112
imp 14247 89
all 14248
imp 14249 89
* 267 17
+ 14251 1
= 14252 148
imp 14253 89
all 14254
imp 14255 89
imp 108 14256
imp 14250 14257
all 14258
all 14259
spec 157 5 1522
spec 14260 5 14261
spec 14246 51 14262
spec 14239 1 14263
mp 7659 14264 7661
mp 391 14265 1522
mp 14208 14233 14266
intro 14267
gen 14268
gen 14269
mp 422 14203 14270
intro 14271
+ 12397 1
= 14273 12395
imp 14274 89
all 14275
imp 14276 89
= 10527 18
imp 14278 89
all 14279
imp 14280 89
imp 14281 9269
all 14282
spec 166 5 1522
spec 14283 1 14284
spec 164 51 14285
= 169 12395
imp 14287 89
all 14288
imp 14289 89
= 14273 168
imp 14291 89
all 14292
imp 14293 89
+ 10811 1
= 14295 254
imp 14296 89
all 14297
imp 14298 89
= 14295 5
imp 14300 89
all 14301
imp 14302 89
imp 7724 14303
imp 14299 14304
+ 9974 1
= 14306 17
imp 14307 89
all 14308
imp 14309 89
= 14306 5
imp 14311 89
all 14312
imp 14313 89
imp 108 14314
imp 14310 14315
all 14316
spec 125 12395 1522
spec 14317 6 14318
spec 14305 2395 14319
= 12395 6
imp 12399 14303
spec 110 12395 1522
spec 14322 6 14323
refl 6
law 14325
subst 14097 6 1517 12416 14326
subst 12399 1517 6 14327 12396
mp 14321 14324 14328
mp 14294 14320 14329
= 7 12395
imp 14331 89
all 14332
imp 14333 89
= 757 168
imp 14335 89
all 14336
imp 14337 89
imp 186 7724
imp 14338 14339
spec 7733 193 7734
spec 14340 2395 14341
mp 173 14342 1522
= 193 2395
imp 12426 186
spec 110 193 1522
spec 14345 2395 14346
subst 12429 2395 216 12428 12442
subst 12426 216 2395 14348 12444
mp 14344 14347 14349
mp 14334 14343 14350
mp 14290 14330 14351
mp 14277 14286 14352
intro 14353
gen 14354
gen 14355
mp 415 14272 14356
intro 14357
= 10306 456
imp 14359 89
all 14360
imp 14361 89
* 112 64
= 14363 69
spec 14360 64 1522
* 127 10459
= 14366 1
* 400 5
* 10659 17
= 14369 11793
refl 14368
law 14371
subst 14370 400 17 1522 14372
= 1 14369
spec 11168 1 11169
spec 10694 5 14375
subst 14374 14368 14363 14376 14372
subst 14367 14368 69 14373 14377
mp 14364 14365 14378
intro 14379
mp 14362 1522 14380
intro 14381
gen 14382
mp 403 1522 14383
intro 14384
dne 14385
intro 14386
gen 14387
gen 14388
gen 14389
mp 412 14358 14390
intro 14391
+ 2181 1
= 14393 69
imp 14394 89
all 14395
imp 14396 89
= 216 2181
imp 14398 89
all 14399
imp 14400 89
= 14393 5
imp 14402 89
all 14403
imp 14404 89
imp 14405 391
imp 14401 14406
spec 14027 2181 14028
spec 14407 59 14408
= 51 2181
= 51 1
imp 14411 391
spec 110 51 1522
spec 14412 2181 14413
= 1 2181
refl 2181
law 14416
subst 14415 2181 51 2277 14417
mp 14410 14414 14418
mp 14401 14409 14419
= 14393 148
imp 14421 89
all 14422
imp 14423 89
imp 391 14424
imp 585 14425
= 9340 10659
imp 14427 89
all 14428
imp 14429 89
imp 108 14430
imp 467 14431
all 14432
spec 9355 5 9356
spec 14433 51 14434
spec 14426 1 14435
mp 387 14436 1522
mp 391 14437 1522
mp 14397 14420 14438
intro 14439
intro 14440
gen 14441
gen 14442
mp 399 14392 14443
intro 14444
imp 363 89
all 14446
= 8385 17
imp 14448 89
all 14449
imp 14450 89
imp 14451 89
imp 708 14452
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
* 193 5
spec 347 14458 1522
spec 14457 17 14459
imp 716 89
all 14461
imp 14462 89
spec 14461 1 1522
imp 8392 716
* 488 1
+ 14466 5
= 14467 604
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
imp 7308 14472
imp 14473 89
imp 14474 7699
all 14475
= 356 611
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 354 14481
imp 14482 89
= 611 365
imp 14484 89
all 14485
imp 14486 89
imp 14487 89
imp 354 14488
imp 14489 89
imp 14483 14490
all 14491
all 14492
spec 376 112 1522
spec 14493 17 14494
spec 14476 5 14495
spec 14465 1 14496
mp 363 14497 1522
mp 372 14464 14498
intro 14499
mp 14463 1522 14500
intro 14501
gen 14502
mp 14447 14460 14503
intro 14504
dne 14505
gen 14506
gen 14507
gen 14508
mp 383 14445 14509
intro 14510
mp 362 1522 8519
intro 14512
dne 14513
mp 354 1522 14514
mp 360 1522 1522
intro 14516
intro 14517
mp 362 1522 14518
intro 14519
dne 14520
spec 271 1 1522
= 1 8532
subst 14523 356 127 1522 8540
subst 4532 356 365 8541 14524
mp 366 14522 14525
intro 14526
mp 273 1522 14527
intro 14528
gen 14529
mp 359 14521 14530
intro 14531
dne 14532
mp 369 14515 14533
intro 14534
intro 14535
gen 14536
gen 14537
gen 14538
gen 14539
mp 377 14511 14540
intro 14541
= 336 168
imp 14543 89
all 14544
imp 14545 89
imp 14546 89
imp 334 14547
imp 14548 89
imp 14549 89
all 14550
imp 14551 89
imp 346 14552
all 14553
= 7 168
imp 14555 89
all 14556
imp 14557 89
+ 13180 5
= 14559 0
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
imp 14558 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
ind 346
+ 58 0
= 14571 0
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
imp 220 14576
imp 14577 89
spec 14567 0 1522
* 193 0
+ 14580 0
= 14581 0
spec 14573 0 1522
* 6 0
+ 14584 0
= 14585 1
mul0 193
law 14587
add0 14580
law 14589
subst 14586 14580 0 14588 14590
mp 14582 14583 14591
intro 14592
mp 14575 14019 14593
intro 14594
mp 14578 14579 14595
intro 14596
mp 14569 14570 14597
+ 663 5
= 14599 254
imp 14600 89
all 14601
imp 14602 89
imp 14603 89
imp 11459 14604
imp 14605 89
imp 14606 89
all 14607
imp 14608 89
mp 340 1522 1522
intro 14610
intro 14611
mp 342 1522 14612
intro 14613
dne 14614
+ 8577 5
= 14616 653
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
imp 11550 14621
imp 14622 89
imp 14623 89
all 14624
imp 14625 89
= 6 254
imp 14627 89
+ 2477 1
= 14629 653
imp 14630 89
all 14631
imp 14632 89
+ 663 168
= 14634 254
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
imp 14633 14639
imp 14640 89
spec 14624 6 1522
imp 12394 89
= 256 5
imp 14644 89
all 14645
imp 14646 89
imp 14643 14647
imp 7724 14648
spec 210 6 1522
spec 14649 254 14650
mp 7667 14651 1522
mp 14628 14652 1522
mp 14633 1522 14653
+ 335 6
= 14655 168
spec 14636 1 1522
+ 660 168
= 14658 1
s 336
s 8562
= 14661 193
refl 14660
law 14663
subst 14662 336 17 1522 14664
addS 335 5
law 14666
subst 14659 14660 168 14665 14667
mp 14656 14657 14668
intro 14669
mp 14638 14654 14670
intro 14671
mp 14641 14642 14672
intro 14673
mp 14626 1522 14674
intro 14675
+ 663 0
= 14677 254
imp 14678 89
all 14679
imp 14680 89
imp 14681 89
imp 9329 14682
imp 14683 89
spec 14624 0 1522
spec 220 112 1522
mp 9329 1522 14686
* 254 193
+ 14688 0
= 14689 168
spec 14679 193 1522
+ 8999 0
= 14692 1
+ 335 254
= 8844 1
+ 64 1
+ 64 168
= 14696 14697
= 1 653
subst 14097 6 254 1522 14326
refl 254
law 14701
subst 14699 254 6 14700 14702
+ 58 6
refl 14704
law 14705
subst 14698 6 254 14703 14706
subst 14695 14655 168 14668 14707
mulS 254 1
law 14709
add0 14688
law 14711
subst 14693 14688 14694 14710 14712
subst 14693 14694 168 14708 14713
mp 14690 14691 14714
intro 14715
mp 14681 14687 14716
intro 14717
mp 14684 14685 14718
intro 14719
mp 14626 1522 14720
intro 14721
mp 14628 14676 14722
intro 14723
dne 14724
mp 14626 1522 14725
intro 14726
gen 14727
mp 339 14615 14728
intro 14729
dne 14730
intro 14731
mp 342 1522 8735
intro 14733
dne 14734
mp 334 14732 14735
mp 14609 1522 14736
intro 14737
gen 14738
mp 345 1522 14739
intro 14740
dne 14741
intro 14742
gen 14743
mp 14554 14598 14744
gen 14745
mp 348 14542 14746
intro 14747
imp 260 2163
all 14749
all 14750
all 14751
imp 2140 89
imp 14752 14753
imp 14754 89
imp 14755 89
imp 2140 14756
imp 14757 89
imp 14758 89
imp 2133 14759
imp 14760 89
imp 14761 89
all 14762
imp 14763 89
spec 328 1387 1522
imp 260 2257
all 14766
all 14767
all 14768
imp 2210 89
imp 14769 14770
imp 14771 89
imp 14772 89
imp 2210 14773
imp 14774 89
imp 14775 89
imp 2195 14776
imp 14777 89
spec 14762 51 1522
= 2454 51
imp 14780 89
all 14781
imp 14782 89
imp 391 2462
imp 14783 14784
spec 2476 51 2478
spec 14785 168 14786
mp 260 14787 1522
mp 9325 14788 9360
mp 2448 2449 14789
intro 14790
dne 14791
intro 14792
intro 14793
intro 14794
gen 14795
gen 14796
gen 14797
mp 14769 1522 14798
mp 2210 14799 2443
intro 14800
mp 14772 2444 14801
intro 14802
mp 14775 2371 14803
intro 14804
mp 14778 14779 14805
intro 14806
mp 14764 14765 14807
intro 14808
mp 330 14748 14809
intro 14810
imp 97 220
spec 175 0 1522
spec 14812 1 14813
mp 97 14814 11441
gen 14815
mp 221 14811 14816
intro 14817
spec 7733 1 7734
spec 11435 5 14819
spec 8094 1 8095
mp 108 14821 1522
mp 187 14822 1522
mp 186 14820 14823
mp 204 14824 1522
mp 7715 7716 14825
intro 14826
dne 14827
intro 14828
intro 14829
gen 14830
gen 14831
mp 215 14818 14832
intro 14833
mp 192 13957 1522
= 654 112
imp 14836 89
all 14837
imp 14838 89
spec 14837 1 1522
+ 653 5
= 14841 1
= 1 133
refl 135
law 14844
subst 14843 135 17 1522 14845
subst 3641 17 135 14846 3710
= 14841 128
+ 51 3396
+ 112 193
+ 127 6
= 1 14851
= 14851 1
+ 112 216
+ 127 1517
= 14855 1
+ 51 113
+ 51 7260
= 14858 216
spec 10199 1 10200
refl 14857
law 14861
subst 14859 113 3396 14860 14862
+ 127 216
+ 51 128
= 14864 14865
spec 10211 51 10212
spec 14866 1 14867
subst 14856 14857 14849 14863 14868
= 14851 128
refl 14850
law 14871
subst 14870 193 216 12444 14872
subst 14853 14854 14849 14869 14873
subst 14852 14850 14849 14874 14872
+ 1804 1
+ 9948 5
= 14877 1
+ 9948 1
= 14879 14865
spec 1521 112 1523
spec 14880 1 14881
subst 14878 14857 14849 14863 14882
= 14841 13
refl 757
law 14885
subst 14884 254 1804 10829 14886
subst 14842 14876 14849 14883 14887
subst 14842 14849 14850 14875 14888
subst 14848 193 5 13197 14889
subst 14842 135 17 14847 14890
mp 11430 14840 14891
intro 14892
mp 14839 1522 14893
intro 14894
gen 14895
mp 196 14835 14896
intro 14897
dne 14898
mp 11433 1522 14899
intro 14900
= 112 113
= 1 10815
refl 12402
law 14904
subst 14903 12402 17 12814 14905
subst 14902 0 1 13964 14906
subst 3696 25 5 1522 14907
mp 37 1522 14908
intro 14909
dne 14910
mp 11433 1522 14911
intro 14912
mp 192 14901 14913
intro 14914
dne 14915
mp 11433 1522 14916
intro 14917
gen 14918
mp 107 1522 14919
intro 14920
dne 14921
intro 14922
intro 14923
gen 14924
gen 14925
mp 211 14834 14926
intro 14927
imp 186 89
= 8 168
imp 14930 89
all 14931
imp 14932 89
imp 14929 14933
all 14934
imp 206 14935
all 14936
imp 97 89
imp 14938 13992
all 14939
ind 206
mp 97 1522 11441
intro 14942
dne 14943
intro 14944
gen 14945
mp 14940 14941 14946
= 25 254
imp 14948 89
all 14949
imp 14950 89
spec 175 1 1522
spec 174 17 14952
imp 14054 471
spec 14954 1 1522
imp 727 6409
spec 175 17 1522
spec 14956 1 14957
mp 121 14958 1522
subst 6329 193 5 13197 14959
mp 11433 1522 14960
intro 14961
mp 434 14955 14962
mp 426 14953 14963
subst 14050 193 5 13197 14964
mp 14951 1522 14965
intro 14966
gen 14967
mp 196 14835 14968
intro 14969
dne 14970
mp 14933 1522 14971
intro 14972
spec 97 6 1522
subst 13975 0 1 13964 14974
mp 14933 1522 14975
intro 14976
mp 192 14973 14977
intro 14978
dne 14979
intro 14980
gen 14981
intro 14982
gen 14983
mp 14937 14947 14984
mp 207 14928 14985
intro 14986
= 193 0
imp 14988 89
= 6 193
imp 14990 89
all 14991
imp 14992 89
imp 14989 14993
imp 198 14994
all 14995
= 0 0
imp 14997 89
= 0 193
imp 14999 89
all 15000
imp 15001 89
imp 14998 15002
ind 198
refl 0
law 15005
mp 14997 1522 15006
intro 15007
dne 15008
intro 15009
mp 15003 15004 15010
= 193 193
spec 14991 1 1522
refl 193
law 15014
mp 15012 15013 15015
intro 15016
intro 15017
intro 15018
gen 15019
mp 14996 15011 15020
mp 199 14987 15021
intro 15022
mp 186 14820 1522
spec 110 1 1522
spec 109 5 15025
subst 8125 5 1 1522 8127
mp 2971 15026 15027
mp 204 15024 15028
mp 7715 7716 15029
intro 15030
intro 15031
gen 15032
gen 15033
mp 190 15023 15034
intro 15035
nz 1
law 15037
+ 5 193
= 15039 12400
+ 1 6
= 15041 2292
= 6 0
imp 15042 15043
+ 1 168
= 15045 13
= 168 5
imp 15046 15047
all 15048
spec 46 193 1522
spec 15049 0 15050
spec 15044 5 15051
+ 17 6
= 15053 1
= 1 12402
refl 12400
law 15056
subst 15055 12400 5 12406 15057
subst 12378 5 12400 15058 1522
+ 17 1517
= 15060 1
+ 17 216
= 15062 12388
spec 10052 51 10053
spec 15063 1 15064
subst 15061 1519 12375 12386 15065
= 15053 25
refl 15039
law 15068
subst 15067 193 216 12444 15069
subst 15054 11289 12375 15066 15070
subst 15054 12375 7 12421 15071
subst 15054 7 12400 15059 15072
mp 15040 15052 15073
mp 14988 15038 15074
mp 89 1522 15075
intro 15076
gen 15077
mp 179 1522 15078
intro 15079
dne 15080
intro 15081
gen 15082
mp 182 15036 15083
intro 15084
spec 14336 1 1522
+ 254 5
= 15087 193
= 1 135
refl 25
law 15090
subst 15089 25 5 1522 15091
subst 8125 5 25 15092 8127
= 15087 1
+ 51 42
s 25
= 1 4166
= 4166 1
+ 42 51
+ 5 112
+ 15100 51
= 15101 1
+ 1 12379
spec 11290 17 11292
+ 1 12397
+ 5 10811
= 15106 8
refl 15105
law 15108
subst 15107 12397 12379 12809 15109
+ 15100 1
= 15111 10050
spec 22 17 9749
spec 15112 51 15113
subst 15102 15105 15103 15110 15114
subst 15102 15103 15095 15104 15115
s 42
= 1 15101
+ 42 0
s 15119
+ 15100 0
s 15121
= 15122 193
add0 42
law 15124
refl 15120
law 15126
subst 15123 15119 42 15125 15127
addS 42 0
law 15129
subst 15102 15120 15117 15128 15130
refl 15099
law 15132
subst 15118 15099 15117 15131 15133
= 4166 193
spec 7456 1 7457
refl 15096
law 15137
subst 15135 25 42 15136 15138
subst 15098 15117 15099 15134 15139
subst 15098 15099 15095 15116 15140
subst 15097 15096 15095 15141 15138
+ 1804 5
= 15143 1
+ 51 135
= 15145 216
refl 12388
law 15147
subst 15146 25 42 15136 15148
= 14876 14857
spec 1521 17 1523
spec 15150 1 15151
subst 15144 12388 15095 15149 15152
= 15087 13
refl 169
law 15155
subst 15154 168 12379 12824 15156
subst 15094 12387 15095 15153 15157
subst 15094 15095 15096 15142 15158
subst 15088 25 5 15093 15159
mp 170 15086 15160
intro 15161
mp 14338 1522 15162
intro 15163
gen 15164
mp 107 1522 15165
intro 15166
dne 15167
intro 15168
gen 15169
gen 15170
mp 176 15085 15171
intro 15172
spec 130 1 1522
+ 113 5
= 15175 18
= 10527 113
= 7260 112
imp 15177 15178
= 7126 8
= 7125 5
imp 15180 15181
all 15182
spec 40 113 1522
spec 15183 17 15184
spec 15179 5 15185
+ 7260 17
= 15187 1
+ 1 15100
+ 133 5
= 1 15190
= 15190 1
+ 17 127
+ 15193 5
= 15194 1
+ 5 3396
spec 32 112 10068
+ 17 7260
= 15198 25
refl 10050
law 15200
subst 15199 113 3396 14860 15201
+ 15193 1
+ 17 128
= 15203 15204
spec 9706 112 9707
spec 15205 1 15206
subst 15195 10050 15196 15202 15207
subst 15195 15196 15189 15197 15208
= 15190 13
spec 10199 5 10200
refl 159
law 15212
subst 15210 135 15100 15211 15213
subst 15192 15111 15189 15209 15214
subst 15191 159 15189 15215 15213
+ 3396 5
+ 5 127
+ 15218 17
= 15219 1
+ 1 135
+ 5 133
= 15222 8
refl 15221
law 15224
subst 15223 135 15100 15211 15225
+ 15218 1
= 15227 10220
spec 22 112 9749
spec 15228 5 15229
subst 15220 15221 15189 15226 15230
= 15187 42
refl 15175
law 15233
subst 15232 113 3396 14860 15234
subst 15188 15217 15189 15231 15235
subst 15188 15189 159 15216 15236
subst 15188 159 18 1522 15237
mp 15176 15186 15238
mp 114 15174 15239
intro 15240
mp 132 1522 15241
intro 15242
gen 15243
mp 162 1522 15244
intro 15245
dne 15246
intro 15247
gen 15248
gen 15249
gen 15250
mp 167 15173 15251
intro 15252
* 267 112
+ 15254 1
= 15255 146
imp 15256 89
all 15257
imp 15258 89
* 604 127
+ 15260 1
= 15261 15254
imp 15262 89
all 15263
imp 15264 89
+ 10435 10306
+ 15254 15266
= 15267 146
spec 15263 15266 1522
+ 10460 64
+ 15260 15270
= 15271 10952
= 1 9589
refl 567
law 15274
subst 15273 567 127 1522 15275
subst 3392 127 567 15276 3394
* 9589 5
+ 10460 15278
+ 15260 15279
* 9589 1
= 15280 15281
= 1 7260
refl 113
law 15284
subst 15283 113 17 1522 15285
subst 3641 17 113 15286 3710
= 15280 1
+ 10435 10575
+ 9630 15289
+ 64 15290
* 567 113
* 9589 7260
= 1 15293
= 15293 1
+ 5 267
* 15296 3396
+ 17 604
* 15298 15218
= 15299 1
+ 64 10435
+ 9630 10575
+ 15301 15302
+ 10459 10460
* 127 604
+ 9649 15305
+ 15304 15306
= 15307 1
+ 10435 15302
+ 64 15309
+ 10460 15306
+ 10459 15311
= 15312 10478
+ 10460 9676
+ 9649 11825
= 15314 15315
spec 12868 9630 12869
spec 15316 10575 15317
refl 15310
law 15319
subst 15313 15309 15290 15318 15320
+ 15304 1
+ 10459 11825
= 15322 15323
spec 10595 10435 10596
spec 15324 15302 15325
subst 15308 15310 15291 15321 15326
* 5 3396
* 267 3396
+ 15328 15329
* 17 15218
* 604 15218
+ 15331 15332
= 15333 1
+ 15301 15329
+ 15304 15332
= 15336 15322
= 15332 1
+ 9964 15254
+ 10279 15260
= 15340 1
+ 9630 15254
+ 9649 15260
= 15343 9676
spec 10286 112 10287
refl 15342
law 15346
subst 15344 15254 10575 15345 15347
+ 1 15260
= 15340 15349
refl 15339
law 15351
subst 15350 9964 9630 10288 15352
subst 15341 15342 15302 15348 15353
* 604 8
+ 10279 10285
= 15355 15356
* 611 8
* 611 5
+ 15359 13012
= 15358 15360
all 15361
spec 74 267 1522
spec 15362 1 15363
spec 15357 112 15364
subst 15338 15339 15302 15354 15365
refl 15335
law 15367
subst 15337 15329 15302 15366 15368
+ 1 15332
= 15333 15370
= 15331 1
+ 59 10435
+ 69 10460
= 15374 12688
refl 15373
law 15376
subst 15375 59 64 11881 15377
spec 9816 1 9817
spec 72 112 15379
subst 15372 15373 15301 15378 15380
refl 15330
law 15382
subst 15371 15328 15301 15381 15383
subst 15334 15335 15303 15369 15384
* 15298 1
+ 70 10285
= 15386 15387
* 135 1
+ 400 59
= 15389 15390
all 15391
spec 80 5 1522
spec 15392 267 15393
spec 15388 3396 15394
subst 15300 15330 15303 15385 15395
subst 15300 15303 15291 15327 15396
* 15296 113
* 15298 7260
= 15399 15386
refl 15398
law 15401
subst 15400 113 3396 14860 15402
* 1 7260
= 15293 15404
spec 9910 5 9911
refl 15292
law 15407
subst 15405 567 15296 15406 15408
subst 15295 15398 15297 15403 15409
subst 15295 15297 15291 15397 15410
subst 15294 15292 15291 15411 15408
+ 9630 10435
+ 64 15413
+ 10575 15414
+ 9649 10460
+ 10459 15416
+ 15305 15417
= 15418 1
+ 10575 15413
+ 64 15420
+ 15305 15416
+ 10459 15422
= 15423 10478
= 15422 1
+ 10575 10435
+ 9630 15426
+ 15305 10460
+ 9649 15428
= 15429 9676
+ 15305 1
+ 1 15305
= 15431 15432
spec 15 10575 1522
spec 15433 10435 15434
refl 15427
law 15436
subst 15430 15426 15289 15435 15437
+ 15305 9676
+ 9649 15431
= 15439 15440
* 267 611
+ 15442 8
+ 15442 1
+ 5 15444
= 15443 15445
all 15446
spec 34 10575 1522
spec 15447 9630 15448
spec 15441 10435 15449
subst 15425 15427 15290 15438 15450
refl 15421
law 15452
subst 15424 15420 15290 15451 15453
+ 15305 10478
+ 10459 15431
= 15455 15456
spec 15447 64 15448
spec 15457 15413 15458
subst 15419 15421 15291 15454 15459
* 567 1
+ 10435 15461
+ 10575 15462
+ 15305 15279
= 15464 15431
= 15279 1
+ 64 9630
+ 10435 15467
+ 10459 9649
+ 10460 15469
= 15470 1
+ 10435 9630
+ 64 15472
+ 10460 9649
+ 10459 15474
= 15475 10478
spec 12689 9630 12690
refl 15473
law 15478
subst 15476 15472 15413 15477 15479
+ 10460 10478
= 15481 15323
spec 12868 64 12869
spec 15482 9630 15483
subst 15471 15473 15414 15480 15484
= 15279 11825
= 15278 1
* 15296 1
* 15298 5
= 15489 1
+ 59 9964
+ 69 10279
= 15492 1
+ 64 9964
+ 10459 10279
= 15495 10478
refl 15494
law 15497
subst 15496 9964 9630 10288 15498
= 15492 10292
refl 15491
law 15501
subst 15500 59 64 11881 15502
subst 15493 15494 15467 15499 15503
spec 15388 1 15394
subst 15490 15491 15467 15504 15505
= 15278 64
refl 15461
law 15508
subst 15507 567 15296 15406 15509
subst 15487 15488 15467 15506 15510
refl 15462
law 15512
subst 15486 15461 15467 15511 15513
subst 15466 15468 15414 15485 15514
refl 15463
law 15516
subst 15465 15462 15414 15515 15517
+ 1 15279
= 15280 15519
+ 15254 15462
refl 15521
law 15522
subst 15520 15254 10575 15345 15523
subst 15288 15463 15415 15518 15524
subst 15288 15415 15291 15460 15525
subst 15288 15291 15292 15412 15526
subst 15282 113 17 15287 15527
subst 15272 567 127 15277 15528
mp 15268 15269 15529
intro 15530
mp 15265 1522 15531
intro 15532
gen 15533
mp 116 1522 15534
intro 15535
dne 15536
mp 15259 1522 15537
intro 15538
gen 15539
mp 131 1522 15540
intro 15541
dne 15542
intro 15543
intro 15544
gen 15545
gen 15546
gen 15547
gen 15548
mp 158 15253 15549
intro 15550
+ 267 112
+ 15552 1
= 15553 133
imp 15554 89
all 15555
imp 15556 89
+ 604 127
+ 15558 1
= 15559 15552
imp 15560 89
all 15561
imp 15562 89
+ 15552 8
= 15564 133
spec 15561 8 1522
+ 15558 18
= 15567 3396
+ 9589 1
= 15567 15569
= 15567 1
+ 5 2698
+ 1 15572
+ 567 113
+ 9589 7260
= 1 15575
= 15575 1
+ 15296 3396
+ 15298 15218
= 15579 1
+ 1 2698
+ 5 15581
spec 32 2698 10068
+ 267 3396
+ 5 15584
+ 604 15218
+ 17 15586
= 15587 25
= 15586 1
+ 1 15552
+ 5 15558
= 15591 8
spec 9910 112 9911
refl 15590
law 15594
subst 15592 15552 2698 15593 15595
+ 604 8
+ 5 7190
= 15597 15598
+ 611 8
+ 5 7205
= 15600 15601
all 15602
spec 34 267 1522
spec 15603 1 15604
spec 15599 112 15605
subst 15589 15590 15581 15596 15606
refl 15585
law 15608
subst 15588 15584 15581 15607 15609
+ 15298 1
+ 17 7190
= 15611 15612
spec 9706 267 9707
spec 15613 3396 15614
subst 15580 15585 15582 15610 15615
subst 15580 15582 15573 15583 15616
+ 15296 113
+ 15298 7260
= 15619 15611
refl 15618
law 15621
subst 15620 113 3396 14860 15622
+ 1 7260
= 15575 15624
refl 15574
law 15626
subst 15625 567 15296 15406 15627
subst 15577 15618 15578 15623 15628
subst 15577 15578 15573 15617 15629
subst 15576 15574 15573 15630 15627
+ 2698 13
+ 127 604
+ 15633 6444
= 15634 1
+ 1 15296
+ 112 15636
+ 5 15298
+ 127 15638
= 15639 1
+ 112 15296
+ 1 15641
+ 127 15298
+ 5 15643
= 15644 8
+ 127 25
= 15646 15204
spec 10211 5 10212
spec 15647 267 15648
refl 15642
law 15650
subst 15645 15641 15572 15649 15651
spec 10221 15296 10222
subst 15640 15642 15573 15652 15653
+ 267 13
+ 112 15655
+ 604 6444
+ 127 15657
= 15658 128
= 15657 1
+ 1 567
+ 5 9589
= 15662 8
refl 15661
law 15664
subst 15663 567 15296 15406 15665
spec 15599 5 15605
subst 15660 15661 15636 15666 15667
refl 15656
law 15669
subst 15659 15655 15636 15668 15670
+ 15633 1
+ 127 7190
= 15672 15673
+ 567 1
= 15675 10208
all 15676
spec 23 112 1522
spec 15677 267 15678
spec 15674 13 15679
subst 15635 15656 15637 15671 15680
subst 15635 15637 15573 15654 15681
+ 2698 8
+ 15633 18
= 15684 15672
refl 15683
law 15686
subst 15685 8 13 10010 15687
+ 1 18
= 15567 15689
refl 15564
law 15691
subst 15690 15552 2698 15593 15692
subst 15571 15683 15632 15688 15693
subst 15571 15632 15573 15682 15694
subst 15571 15573 15574 15631 15695
subst 15570 113 17 15287 15696
subst 15568 567 127 15277 15697
mp 15565 15566 15698
intro 15699
mp 15563 1522 15700
intro 15701
gen 15702
mp 116 1522 15703
intro 15704
dne 15705
mp 15557 1522 15706
intro 15707
gen 15708
mp 131 1522 15709
intro 15710
dne 15711
intro 15712
intro 15713
gen 15714
gen 15715
gen 15716
gen 15717
mp 145 15551 15718
intro 15719
= 10219 17
spec 14248 8 1522
+ 267 18
= 15723 1
= 15723 13
= 1 7125
subst 15726 7260 112 1522 7267
subst 3398 112 7260 15727 3638
+ 1 15218
+ 7125 5
= 1 15730
= 15730 1
+ 7453 5
= 15733 1
+ 5 8564
spec 32 127 10068
+ 17 567
= 15737 25
spec 9975 1 9976
refl 10220
law 15740
subst 15738 128 8564 15739 15741
+ 7453 1
+ 17 7178
= 15743 15744
spec 9706 127 9707
spec 15745 1 15746
subst 15734 10220 15735 15742 15747
subst 15734 15735 15729 15736 15748
= 15730 13
spec 9975 5 9976
refl 10527
law 15752
subst 15750 7260 15218 15751 15753
subst 15732 15227 15729 15749 15754
subst 15731 10527 15729 15755 15753
+ 127 13
+ 267 6444
= 15758 1
+ 5 7125
= 15760 8
refl 15624
law 15762
subst 15761 7260 15218 15751 15763
all 15599
spec 34 127 1522
spec 15765 1 15766
spec 10210 5 15767
subst 15759 15624 15729 15764 15768
= 15723 7178
refl 10219
law 15771
subst 15770 8 13 10010 15772
subst 15724 15757 15729 15769 15773
subst 15724 15729 10527 15756 15774
subst 15725 7260 112 15728 15775
subst 15724 113 17 15287 15776
mp 15721 15722 15777
intro 15778
mp 14250 1522 15779
intro 15780
gen 15781
mp 116 1522 15782
intro 15783
dne 15784
mp 9269 1522 15785
intro 15786
gen 15787
mp 116 1522 15788
intro 15789
dne 15790
intro 15791
intro 15792
gen 15793
gen 15794
gen 15795
mp 126 15720 15796
intro 15797
= 12400 1
spec 106 0 1522
= 12402 1
subst 15801 5 1 1522 12406
mp 15799 15800 15802
intro 15803
intro 15804
gen 15805
gen 15806
mp 111 15798 15807
intro 15808
= 2395 193
spec 100 51 1522
= 1 6
subst 15812 193 216 12444 15015
subst 12430 216 193 15813 12428
mp 15810 15811 15814
intro 15815
gen 15816
mp 103 15809 15817
intro 15818
spec 95 1 1522
spec 3 1 1522
mp 3 15820 15821
intro 15822
gen 15823
mp 98 15819 15824
intro 15825
= 2292 1
spec 90 0 1522
mp 15827 15828 12434
intro 15829
gen 15830
mp 93 15826 15831
intro 15832
* 69 193
* 5 193
* 17 15835
= 15834 15836
imp 84 15837
all 15838
* 59 0
* 1 0
* 5 15841
= 15840 15842
ind 84
* 69 0
= 15845 1
* 5 0
* 17 0
= 15848 70
= 1 15847
mul0 1
law 15851
refl 15841
law 15853
subst 15850 15841 0 15852 15854
refl 15847
law 15856
subst 15849 0 15841 15855 15857
= 1 15848
mul0 5
law 15860
subst 15859 15847 0 15861 15857
subst 13958 15847 15842 15858 15862
mul0 59
law 15864
subst 15846 0 15842 15863 15865
mp 15843 15844 15866
* 456 6
= 15868 1
+ 82 69
* 456 5
+ 15871 456
= 15872 1
+ 83 69
+ 13119 456
= 15875 1
+ 59 5
* 17 15877
+ 69 17
* 112 15879
= 15880 400
* 17 6
= 1 15882
mulS 5 1
law 15884
refl 15835
law 15886
subst 15883 15835 15877 15885 15887
refl 15878
law 15889
subst 15881 15877 15835 15888 15890
= 1 15880
+ 69 1
* 112 15893
+ 13119 400
= 15894 15895
spec 10662 59 10663
spec 15896 5 15897
subst 15892 15878 15874 15898 15890
subst 15876 15878 15836 15891 15899
= 15872 12180
refl 15870
law 15902
subst 15901 82 83 1522 15903
subst 15873 15874 15836 15900 15904
mulS 69 1
law 15906
subst 15869 15870 15836 15905 15907
intro 15908
gen 15909
mp 15839 15867 15910
gen 15911
gen 15912
mp 87 15833 15913
intro 15914
* 3390 5
= 15916 1
* 1 18
* 5 3390
= 15919 1
+ 11793 64
+ 10435 10459
= 15922 1
+ 70 64
+ 148 10459
+ 148 1
= 15925 15926
spec 66 1 1522
spec 65 5 15928
refl 15924
law 15930
subst 15927 64 59 15929 15931
+ 1 10459
= 15922 15933
spec 65 17 15928
refl 15921
law 15936
subst 15934 11793 70 15935 15937
subst 15923 15924 77 15932 15938
* 5 113
+ 10435 59
= 15940 15941
spec 73 17 9853
spec 15942 5 15943
subst 15920 15921 77 15939 15944
* 3390 1
* 1 3390
= 15946 15947
spec 66 18 1522
spec 15948 1 15949
subst 15917 15918 77 15945 15950
gen 15951
gen 15952
gen 15953
mp 81 15915 15954
intro 15955
* 17 15039
* 17 193
+ 69 15958
= 15957 15959
imp 72 15960
all 15961
* 5 2292
+ 59 15847
= 15963 15964
ind 72
* 17 12400
= 15967 1
= 69 1
+ 59 0
+ 69 0
= 15971 15893
refl 15970
law 15973
subst 15972 0 15847 15862 15974
= 1 15971
add0 59
law 15977
subst 15976 15970 59 15978 15974
subst 15969 15970 15964 15975 15979
= 15967 70
refl 15963
law 15982
subst 15981 2292 1 12434 15983
subst 15968 59 15964 15980 15984
mp 15965 15966 15985
* 112 15053
= 15987 1
* 17 9
* 112 292
= 15990 1
+ 68 17
* 112 18
+ 15993 112
= 15994 1
+ 71 17
+ 456 148
+ 15997 112
= 15998 1
+ 70 17
+ 69 16000
+ 148 112
+ 456 16002
+ 456 1
= 16003 16004
* 112 6
= 1 16006
mulS 17 1
law 16008
refl 15958
law 16010
subst 16007 15958 16000 16009 16011
refl 16001
law 16013
subst 16005 16000 15958 16012 16014
+ 15997 1
+ 456 15926
= 16016 16017
+ 10430 5
+ 16019 1
+ 10430 8
= 16020 16021
all 16022
spec 23 69 1522
spec 16023 70 16024
spec 16018 17 16025
subst 15999 16001 15959 16015 16026
= 15994 3396
refl 15992
law 16029
subst 16028 68 71 1522 16030
subst 15995 15996 15959 16027 16031
mulS 17 8
law 16033
subst 15991 15992 15959 16032 16034
= 15987 400
addS 5 1
law 16037
refl 15957
law 16039
subst 16036 15039 9 16038 16040
subst 15988 15989 15959 16035 16041
intro 16042
gen 16043
mp 15962 15986 16044
gen 16045
gen 16046
mp 75 15956 16047
intro 16048
= 15835 14458
imp 65 16050
all 16051
= 15841 48
ind 65
= 15847 1
* 0 5
= 1 16056
spec 49 1 1522
refl 48
law 16059
subst 16057 48 0 16058 16060
subst 16055 0 48 16061 15852
mp 16053 16054 16062
= 15882 1
= 15879 1
+ 64 5
* 6 17
= 1 16067
spec 62 1 1522
spec 61 5 16069
refl 14458
law 16071
subst 16068 14458 16066 16070 16072
= 15879 42
refl 15877
law 16075
subst 16074 59 64 1522 16076
subst 16065 16066 14458 16073 16077
subst 16064 15877 14458 16078 15885
intro 16079
gen 16080
mp 16052 16063 16081
gen 16082
mp 67 16049 16083
intro 16084
* 6 193
+ 15835 193
= 16086 16087
imp 61 16088
all 16089
+ 15841 0
= 14580 16091
ind 61
= 14584 1
+ 15847 0
= 1 16095
add0 15841
law 16097
refl 16091
law 16099
subst 16096 16091 15841 16098 16100
subst 13958 15841 16091 16101 15855
subst 16094 0 16091 16102 14588
mp 16092 16093 16103
* 168 6
= 16105 1
+ 12653 168
= 16107 1
+ 60 6
+ 69 5
+ 16110 168
= 16111 1
+ 60 5
s 16113
+ 16110 17
s 16115
= 16116 1
+ 15877 1
s 16118
+ 15879 5
s 16120
= 16121 1
+ 15877 193
+ 15879 6
= 16124 15041
refl 16123
law 16126
subst 16125 15877 15835 15888 16127
= 1 16124
addS 15877 1
law 16130
subst 16129 16123 16119 16131 16127
subst 16122 16123 16087 16128 16132
= 16116 193
+ 16110 1
+ 15893 5
= 16135 16136
+ 550 1
+ 16004 5
= 16138 16139
all 16140
spec 29 59 1522
spec 16141 1 16142
spec 16137 5 16143
refl 16114
law 16145
subst 16134 16113 16118 16144 16146
subst 16117 16119 16087 16133 16147
addS 60 5
law 16149
subst 16112 16114 16087 16148 16150
= 16107 15045
subst 16152 58 60 1522 14706
subst 16108 16109 16087 16151 16153
mulS 6 1
law 16155
subst 16106 14704 16087 16154 16156
intro 16157
gen 16158
mp 16090 16104 16159
gen 16160
mp 63 16085 16161
intro 16162
* 51 193
= 16164 193
imp 56 16165
all 16166
* 51 0
= 16168 0
ind 56
mul0 51
law 16171
mp 16169 16170 16172
* 51 6
= 16174 1
+ 55 51
+ 222 51
= 16177 1
+ 55 0
s 16179
+ 222 0
s 16181
= 16182 1
s 55
= 223 193
refl 16184
law 16186
subst 16185 55 1 1522 16187
= 16182 193
add0 55
law 16190
refl 16180
law 16192
subst 16189 16179 55 16191 16193
subst 16183 16184 193 16188 16194
addS 55 0
law 16196
subst 16178 16180 193 16195 16197
mulS 51 1
law 16199
subst 16175 16176 193 16198 16200
intro 16201
gen 16202
mp 16167 16173 16203
mp 57 16163 16204
intro 16205
= 9799 1
+ 15841 1
+ 15847 5
= 16209 1
= 16209 13
refl 16208
law 16212
subst 16211 15841 0 15852 16213
subst 16210 2 1 15821 16214
mulS 1 0
law 16216
subst 16207 16208 1 16215 16217
gen 16218
mp 54 16206 16219
intro 16220
* 0 193
= 16222 0
imp 49 16223
all 16224
* 0 0
= 16226 0
ind 49
mul0 0
law 16229
mp 16227 16228 16230
* 0 6
= 16232 1
+ 48 0
+ 16056 0
= 16235 1
add0 48
law 16237
subst 16236 48 0 1522 16238
mulS 0 1
law 16240
subst 16233 16234 0 16239 16241
intro 16242
gen 16243
mp 16225 16231 16244
mp 50 16221 16245
intro 16246
= 113 25
imp 16248 3136
= 128 8
= 127 5
imp 16250 16251
all 16252
spec 40 17 1522
spec 16253 5 16254
spec 16249 1 16255
= 135 1
= 15100 1
spec 14 5 12427
subst 16258 13 8 16259 1522
subst 16257 42 8 16260 15136
mp 36 16256 16261
intro 16262
gen 16263
gen 16264
gen 16265
mp 47 16247 16266
intro 16267
+ 17 193
= 16269 15039
imp 16270 37
imp 38 16271
all 16272
= 12400 2292
imp 16274 104
ind 38
subst 15801 2292 1 12434 1522
subst 2970 12400 1 16277 15058
intro 16278
mp 16275 16276 16279
= 15096 9
inj 25 8
law 16282
+ 112 6
= 16284 1
subst 16285 15039 9 16038 1522
= 1 16284
addS 17 1
law 16288
refl 16269
law 16290
subst 16287 16269 15096 16289 16291
subst 15098 16269 9 16286 16292
mp 16281 16283 16293
mp 36 1522 16294
intro 16295
intro 16296
gen 16297
mp 16273 16280 16298
gen 16299
gen 16300
mp 41 16268 16301
intro 16302
+ 112 18
= 16304 1
+ 3390 5
= 16306 1
+ 6444 1
+ 17 112
+ 16309 1
= 16310 10505
spec 9706 17 9707
spec 16311 1 16312
= 16306 13
spec 7456 5 7457
refl 19
law 16316
subst 16314 18 6444 16315 16317
subst 16307 16308 31 16313 16318
= 1 16306
+ 3390 1
= 16321 10504
spec 10529 5 10530
spec 16322 1 16323
subst 16320 19 20 16324 16317
subst 16305 19 31 16319 16325
gen 16326
gen 16327
gen 16328
mp 35 16303 16329
intro 16330
+ 17 13
+ 135 17
= 1 16333
spec 10529 1 10530
spec 9705 5 16335
refl 26
law 16337
subst 16334 26 16332 16336 16338
= 16304 113
refl 20
law 16341
subst 16340 8 13 10010 16342
subst 16305 16332 26 16339 16343
subst 16307 20 26 16344 16324
gen 16345
gen 16346
gen 16347
mp 30 16331 16348
intro 16349
+ 18 193
+ 17 15039
= 16351 16352
imp 21 16353
all 16354
+ 8 0
+ 5 2292
= 16356 16357
ind 21
+ 18 0
= 16360 1
= 18 25
= 1 12400
refl 2292
law 16364
subst 16363 2292 1 12434 16365
subst 16362 1 2292 16366 3713
add0 8
law 16368
subst 16361 8 16357 16367 16369
mp 16358 16359 16370
+ 3390 6
= 16372 1
s 19
s 16306
= 16375 1
s 20
s 16304
= 16378 1
+ 17 9
+ 112 292
= 16381 113
= 1 15053
subst 16383 15039 9 16038 15069
refl 16380
law 16385
subst 16382 9 15039 16384 16386
= 1 16381
addS 17 8
law 16389
subst 16388 16380 16377 16390 16386
subst 16379 16380 16352 16387 16391
= 16375 193
refl 16374
law 16394
subst 16393 19 20 1522 16395
subst 16376 16377 16352 16392 16396
addS 18 1
law 16398
subst 16373 16374 16352 16397 16399
intro 16400
gen 16401
mp 16355 16371 16402
gen 16403
gen 16404
mp 24 16350 16405
intro 16406
= 15039 12370
imp 14 16408
all 16409
= 2292 2
ind 14
+ 0 5
= 1 16413
refl 2
law 16415
subst 16414 2 1 15821 16416
subst 15799 1 2 16417 12434
mp 16411 16412 16418
= 292 1
s 13
= 1 12373
spec 11 1 1522
spec 10 5 16423
subst 16422 12370 16421 16424 12446
= 292 193
refl 9
law 16427
subst 16426 8 13 1522 16428
subst 16420 16421 12370 16425 16429
subst 15054 9 12370 16430 16038
intro 16431
gen 16432
mp 16410 16419 16433
gen 16434
mp 16 16407 16435
intro 16436
+ 6 193
s 15039
= 16438 16439
imp 10 16440
all 16441
+ 193 0
= 16443 12431
ind 10
+ 6 0
= 16446 1
subst 14990 1 2292 16366 15015
add0 193
law 16449
subst 16447 193 12431 16448 16450
mp 16444 16445 16451
+ 168 6
= 16453 1
s 7
s 12376
= 16456 1
s 9
s 292
= 16459 193
refl 16458
law 16461
subst 16460 9 15039 16384 16462
= 16456 193
refl 16455
law 16465
subst 16464 7 9 1522 16466
subst 16457 16458 16439 16463 16467
addS 6 1
law 16469
subst 16454 16455 16439 16468 16470
intro 16471
gen 16472
mp 16442 16452 16473
gen 16474
mp 12 16437 16475
intro 16476
+ 0 193
= 16478 193
imp 3 16479
all 16480
+ 0 0
= 16482 0
ind 3
add0 0
law 16485
mp 16483 16484 16486
+ 0 6
= 16488 1
s 2
s 16413
= 16491 193
refl 16490
law 16493
subst 16492 2 1 1522 16494
addS 0 1
law 16496
subst 16489 16490 193 16495 16497
intro 16498
gen 16499
mp 16481 16487 16500
mp 4 16477 16501"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 9 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 4 result10
    (link Peanis.Theory.pa target part10.rest 5 result11 bodyOk))))))))))))
theorem exportedNegative :
    ((∀ n0 : Nat, (((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ n2)) + n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (n3 + n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1))) + (n3 + n4))) → False)) → False) → False)) → False))))))) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n2) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n1))) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∃ n0 : Nat, (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) ∧ (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0))))) ∧ ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ n2)) + n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ (n3 + n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1))) + (n3 + n4))))))))))) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n2) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n1))) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))) :=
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
