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
v n9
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
s 57
+ 109 2
v n6
s 111
* 112 4
s 113
= 110 114
imp 115 8
all 116
imp 117 8
* 2 114
+ 119 57
= 12 120
imp 121 8
all 122
imp 123 8
imp 124 8
imp 118 125
imp 126 8
imp 127 8
imp 108 128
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
imp 141 8
s 43
= 42 143
imp 144 8
all 145
imp 146 8
imp 147 104
all 148
all 149
all 150
s 50
+ 152 2
s 112
* 154 4
s 155
= 153 156
imp 157 8
all 158
imp 159 8
* 2 156
+ 161 50
= 12 162
imp 163 8
all 164
imp 165 8
imp 166 8
imp 160 167
imp 168 8
imp 169 8
imp 151 170
imp 171 8
imp 172 8
imp 38 173
imp 174 8
imp 175 8
imp 21 176
imp 177 8
imp 178 8
all 179
imp 180 8
imp 181 8
all 182
imp 183 8
s 143
= 42 185
imp 186 8
all 187
imp 188 8
imp 189 104
all 190
all 191
all 192
+ 40 2
s 154
* 195 4
s 196
= 194 197
imp 198 8
all 199
imp 200 8
* 2 197
+ 202 39
= 12 203
imp 204 8
all 205
imp 206 8
imp 207 8
imp 201 208
imp 209 8
imp 210 8
imp 193 211
imp 212 8
imp 213 8
imp 38 214
imp 215 8
imp 216 8
imp 21 217
imp 218 8
imp 219 8
all 220
imp 221 8
imp 222 8
all 223
imp 224 8
= 2 84
imp 225 226
imp 184 227
imp 142 228
all 229
all 230
all 231
all 232"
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
= 341 17
imp 801 89
all 802
imp 803 89
= 341 5
imp 805 89
all 806
imp 807 89
= 341 69
imp 809 89
all 810
imp 811 89
imp 808 812
imp 804 813
all 814
all 815
* 112 1
= 817 17
imp 818 89
all 819
imp 820 89
= 817 69
imp 822 89
all 823
imp 824 89
imp 821 825
all 826
all 827
all 828
imp 173 108
all 830
all 831
= 25 69
imp 833 89
all 834
imp 835 89
imp 808 836
all 837
all 838
= 8 112
imp 840 89
all 841
imp 842 89
= 59 17
imp 844 89
all 845
imp 846 89
imp 843 847
imp 808 848
all 849
imp 121 89
imp 850 851
imp 852 89
imp 853 89
imp 808 854
imp 855 89
imp 856 89
all 857
imp 858 89
all 859
all 860
imp 808 197
all 862
* 5 5
* 5 864
s 865
= 58 866
imp 867 89
all 868
imp 869 89
imp 808 870
all 871
* 112 17
* 873 59
* 148 70
= 874 875
all 876
all 877
all 878
all 879
= 341 127
imp 881 89
all 882
imp 883 89
= 8 127
imp 885 89
all 886
imp 887 89
= 59 225
imp 889 89
all 890
imp 891 89
imp 888 892
imp 808 893
all 894
= 25 112
imp 896 89
all 897
imp 898 89
* 168 225
s 900
* 901 5
* 246 225
s 903
* 904 1
s 905
= 902 906
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 219 913
imp 899 914
imp 895 915
imp 884 916
all 917
all 918
all 919
all 920
s 70
* 5 922
+ 923 1
* 17 924
s 925
s 69
* 927 922
= 926 928
all 929
all 930
all 931
= 59 112
imp 933 89
all 934
imp 935 89
imp 204 936
imp 808 937
all 938
= 7 112
imp 940 89
all 941
imp 942 89
* 6 127
s 944
* 945 1
* 308 17
s 947
= 946 948
imp 949 89
all 950
imp 951 89
imp 943 952
all 953
imp 954 89
all 955
imp 956 89
imp 939 957
imp 804 958
all 959
all 960
s 251
+ 873 5
* 962 963
+ 17 964
* 1 963
+ 966 17
* 967 246
+ 968 5
= 965 969
all 970
all 971
all 972
all 973
* 308 1
= 975 5
imp 976 89
all 977
imp 978 89
+ 225 5
= 980 314
imp 981 89
all 982
imp 983 89
imp 984 89
imp 312 985
imp 986 89
imp 979 987
imp 321 988
all 989
all 990
all 991
all 992
all 993
= 341 112
imp 995 89
all 996
imp 997 89
= 59 127
imp 999 89
all 1000
imp 1001 89
imp 843 1002
imp 808 1003
all 1004
= 5 314
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 312 1010
imp 1011 89
= 169 225
imp 1013 89
all 1014
imp 1015 89
* 168 567
s 1017
= 7 1018
imp 1019 89
all 1020
imp 1021 89
* 1 1018
+ 1023 5
= 515 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1022 1029
imp 1030 89
= 112 1024
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1022 1036
imp 1037 89
imp 1031 1038
imp 1016 1039
all 1040
all 1041
imp 1042 89
imp 1012 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 843 1048
imp 1005 1049
imp 998 1050
all 1051
all 1052
all 1053
all 1054
imp 292 888
all 1056
all 1057
all 1058
all 1059
= 128 5
imp 1061 89
all 1062
imp 1063 89
* 168 127
s 1065
= 7 1066
imp 1067 89
all 1068
imp 1069 89
* 1 1066
+ 1071 5
= 112 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1070 1077
imp 1078 89
imp 1031 1079
imp 1016 1080
all 1081
all 1082
imp 1083 89
all 1084
imp 1085 89
imp 1064 1086
imp 850 1087
imp 808 1088
all 1089
all 1090
all 1091
all 1092
s 231
= 419 1094
imp 1095 89
all 1096
imp 1097 89
* 1 1094
+ 1099 112
= 17 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1098 1105
imp 1106 89
= 169 567
imp 1108 89
all 1109
imp 1110 89
* 168 515
s 1112
= 7 1113
imp 1114 89
all 1115
imp 1116 89
* 1 1113
+ 1118 5
= 655 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1117 1124
imp 1125 89
imp 1126 292
imp 1111 1127
all 1128
all 1129
imp 1130 89
imp 1107 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
all 1139
all 1140
all 1141
all 1142
* 168 655
s 1144
= 7 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 5
= 558 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
imp 1158 1031
imp 1016 1159
all 1160
all 1161
= 169 112
imp 1163 89
all 1164
imp 1165 89
= 225 1072
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1070 1171
imp 1172 89
imp 1173 1031
imp 1166 1174
imp 1162 1175
all 1176
all 1177
all 1178
all 1179
all 1180
all 1181
all 1182
= 375 516
imp 1184 89
all 1185
imp 1186 89
imp 1187 414
all 1188
all 1189
all 1190
* 526 5
s 1192
= 419 1193
imp 1194 89
all 1195
imp 1196 89
* 1 1193
+ 1198 112
= 17 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1197 1204
imp 1205 89
imp 1206 89
imp 1191 1207
imp 1208 89
imp 1209 89
imp 373 1210
imp 1211 89
imp 1212 89
imp 356 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
s 725
= 375 1222
imp 1223 89
all 1224
imp 1225 89
imp 1226 414
all 1227
all 1228
all 1229
+ 112 127
s 1231
+ 1232 1
s 734
* 1234 5
s 1235
= 1233 1236
imp 1237 89
all 1238
imp 1239 89
* 1 1236
+ 1241 1231
= 17 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1240 1247
imp 1248 89
imp 1249 89
imp 1230 1250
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
imp 1264 89
imp 720 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1221 1270
all 1271
all 1272
+ 127 112
s 1274
+ 1275 1
= 1276 1236
imp 1277 89
all 1278
imp 1279 89
+ 1241 1274
= 17 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1280 1286
imp 1287 89
imp 1288 89
imp 1230 1289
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
imp 791 1303
imp 693 1304
all 1305
all 1306
all 1307
s 599
= 375 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 414
all 1314
all 1315
all 1316
+ 225 127
s 1318
+ 1319 1
s 608
* 1321 5
s 1322
= 1320 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 1318
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1317 1337
imp 1338 89
imp 1339 89
imp 373 1340
imp 1341 89
imp 1342 89
imp 356 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
= 419 1323
imp 1352 89
all 1353
imp 1354 89
+ 1328 112
= 17 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1355 1361
imp 1362 89
imp 1363 89
imp 1317 1364
imp 1365 89
imp 1366 89
imp 373 1367
imp 1368 89
imp 1369 89
imp 356 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
v n10
s 1379
s 1380
= 375 1381
imp 1382 89
all 1383
imp 1384 89
imp 1385 414
all 1386
all 1387
all 1388
s 517
* 1390 5
s 1391
= 224 1392
imp 1393 89
all 1394
imp 1395 89
* 1 1392
+ 1397 127
= 17 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1396 1403
imp 1404 89
imp 1405 89
imp 1389 1406
imp 1407 89
imp 1408 89
imp 373 1409
imp 1410 89
imp 1411 89
imp 356 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
= 419 1392
imp 1421 89
all 1422
imp 1423 89
+ 1397 112
= 17 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1424 1430
imp 1431 89
imp 1432 89
imp 1389 1433
imp 1434 89
imp 1435 89
imp 373 1436
imp 1437 89
imp 1438 89
imp 356 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1447 104
imp 1420 1448
v n11
s 1450
s 1451
= 375 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 414
all 1457
all 1458
all 1459
s 1222
* 1461 5
s 1462
= 224 1463
imp 1464 89
all 1465
imp 1466 89
* 1 1463
+ 1468 127
= 17 1469
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
imp 1467 1474
imp 1475 89
imp 1476 89
imp 1460 1477
imp 1478 89
imp 1479 89
imp 373 1480
imp 1481 89
imp 1482 89
imp 356 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
= 419 1463
imp 1492 89
all 1493
imp 1494 89
+ 1468 112
= 17 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1495 1501
imp 1502 89
imp 1503 89
imp 1460 1504
imp 1505 89
imp 1506 89
imp 373 1507
imp 1508 89
imp 1509 89
imp 356 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 104
imp 1491 1519
all 1520
hyp
spec 724 374 1522
spec 1521 1 1523
spec 1449 18 1524
mp 1378 1525 1522
= 224 610
imp 1527 89
all 1528
imp 1529 89
+ 615 127
= 17 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1530 1536
imp 1537 89
imp 1538 89
imp 607 1539
imp 1540 89
imp 1541 89
imp 373 1542
imp 1543 89
imp 1544 89
imp 356 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
+ 226 1
= 1554 570
imp 1555 89
all 1556
imp 1557 89
+ 575 225
= 17 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1558 1564
imp 1565 89
imp 1566 89
imp 566 1567
imp 1568 89
imp 1569 89
imp 373 1570
imp 1571 89
imp 1572 89
imp 356 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
= 375 1379
imp 1582 89
all 1583
imp 1584 89
imp 1585 414
all 1586
all 1587
all 1588
+ 568 1
* 516 5
s 1591
= 1590 1592
imp 1593 89
all 1594
imp 1595 89
* 1 1592
+ 1597 567
= 17 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1596 1603
imp 1604 89
imp 1605 89
imp 1589 1606
imp 1607 89
imp 1608 89
imp 373 1609
imp 1610 89
imp 1611 89
imp 356 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
= 375 1380
imp 1621 89
all 1622
imp 1623 89
imp 1624 414
all 1625
all 1626
all 1627
* 517 5
s 1629
= 419 1630
imp 1631 89
all 1632
imp 1633 89
* 1 1630
+ 1635 112
= 17 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 1634 1641
imp 1642 89
imp 1643 89
imp 1628 1644
imp 1645 89
imp 1646 89
imp 373 1647
imp 1648 89
imp 1649 89
imp 356 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
+ 567 112
s 1659
+ 1660 1
= 1661 1392
imp 1662 89
all 1663
imp 1664 89
+ 1397 1659
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1665 1671
imp 1672 89
imp 1673 89
imp 1389 1674
imp 1675 89
imp 1676 89
imp 373 1677
imp 1678 89
imp 1679 89
imp 356 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1658 1688
imp 1620 1689
= 375 1450
imp 1691 89
all 1692
imp 1693 89
imp 1694 414
all 1695
all 1696
all 1697
* 725 5
s 1699
= 224 1700
imp 1701 89
all 1702
imp 1703 89
* 1 1700
+ 1705 127
= 17 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 1704 1711
imp 1712 89
imp 1713 89
imp 1698 1714
imp 1715 89
imp 1716 89
imp 373 1717
imp 1718 89
imp 1719 89
imp 356 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
= 375 1451
imp 1729 89
all 1730
imp 1731 89
imp 1732 414
all 1733
all 1734
all 1735
* 1222 5
s 1737
= 419 1738
imp 1739 89
all 1740
imp 1741 89
* 1 1738
+ 1743 112
= 17 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 1742 1749
imp 1750 89
imp 1751 89
imp 1736 1752
imp 1753 89
imp 1754 89
imp 373 1755
imp 1756 89
imp 1757 89
imp 356 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
= 1276 1463
imp 1767 89
all 1768
imp 1769 89
+ 1468 1274
= 17 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 1770 1776
imp 1777 89
imp 1778 89
imp 1460 1779
imp 1780 89
imp 1781 89
imp 373 1782
imp 1783 89
imp 1784 89
imp 356 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1766 1793
imp 1728 1794
all 1795
spec 1307 112 1522
spec 1796 17 1797
spec 1690 5 1798
mp 1581 1799 1522
mp 1553 1800 1522
mp 1351 1526 1801
intro 1802
intro 1803
intro 1804
gen 1805
gen 1806
gen 1807
gen 1808
intro 1809
= 419 570
imp 1811 89
all 1812
imp 1813 89
+ 575 112
= 17 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1814 1820
imp 1821 89
imp 1822 89
imp 566 1823
imp 1824 89
imp 1825 89
imp 373 1826
imp 1827 89
imp 1828 89
imp 356 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
= 1233 1323
imp 1838 89
all 1839
imp 1840 89
+ 1328 1231
= 17 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1841 1847
imp 1848 89
imp 1849 89
imp 1317 1850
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
imp 1864 89
imp 1837 1865
imp 1866 89
imp 1867 89
all 1868
= 419 1592
imp 1870 89
all 1871
imp 1872 89
+ 1597 112
= 17 1874
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
imp 1873 1879
imp 1880 89
imp 1881 89
imp 1589 1882
imp 1883 89
imp 1884 89
imp 373 1885
imp 1886 89
imp 1887 89
imp 356 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
= 1233 1392
imp 1897 89
all 1898
imp 1899 89
+ 1397 1231
= 17 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1900 1906
imp 1907 89
imp 1908 89
imp 1389 1909
imp 1910 89
imp 1911 89
imp 373 1912
imp 1913 89
imp 1914 89
imp 356 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1896 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 638 1929
spec 1272 17 1522
spec 1930 1 1931
mp 791 1932 1522
+ 112 225
s 1934
+ 1935 1
= 1936 1392
imp 1937 89
all 1938
imp 1939 89
+ 1397 1934
= 17 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1940 1946
imp 1947 89
imp 1948 89
imp 1389 1949
imp 1950 89
imp 1951 89
imp 373 1952
imp 1953 89
imp 1954 89
imp 356 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
= 224 1592
imp 1964 89
all 1965
imp 1966 89
+ 1597 127
= 17 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1967 1973
imp 1974 89
imp 1975 89
imp 1589 1976
imp 1977 89
imp 1978 89
imp 373 1979
imp 1980 89
imp 1981 89
imp 356 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1896 104
imp 1990 1991
= 419 1700
imp 1993 89
all 1994
imp 1995 89
+ 1705 112
= 17 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1996 2002
imp 2003 89
imp 2004 89
imp 1698 2005
imp 2006 89
imp 2007 89
imp 373 2008
imp 2009 89
imp 2010 89
imp 356 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 104
imp 1728 2020
all 2021
spec 724 112 1522
spec 2022 1 2023
spec 1992 17 2024
mp 1837 1522 1522
intro 2026
intro 2027
mp 1866 1522 2028
intro 2029
dne 2030
mp 1837 2025 2031
mp 1581 2032 1522
mp 1864 1522 1522
intro 2034
intro 2035
mp 1866 1522 2036
intro 2037
dne 2038
subst 1963 1 17 2033 2039
mp 1351 1522 2040
intro 2041
gen 2042
mp 1869 1933 2043
intro 2044
dne 2045
intro 2046
intro 2047
gen 2048
gen 2049
gen 2050
mp 1308 1810 2051
intro 2052
= 1936 1323
imp 2054 89
all 2055
imp 2056 89
+ 1328 1934
= 17 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 2057 2063
imp 2064 89
imp 2065 89
imp 1317 2066
imp 2067 89
imp 2068 89
imp 373 2069
imp 2070 89
imp 2071 89
imp 356 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 1837 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
+ 112 567
s 2087
+ 2088 1
= 2089 1392
imp 2090 89
all 2091
imp 2092 89
+ 1397 2087
= 17 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2093 2099
imp 2100 89
imp 2101 89
imp 1389 2102
imp 2103 89
imp 2104 89
imp 373 2105
imp 2106 89
imp 2107 89
imp 356 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 1896 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
* 226 17
s 2123
= 7 2124
imp 2125 89
all 2126
imp 2127 89
* 1 2124
+ 2129 5
= 112 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2128 2135
imp 2136 89
imp 2137 89
all 2138
= 225 285
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 283 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
all 2149
spec 513 5 1522
spec 2150 1 2151
spec 511 112 2152
+ 112 515
s 2154
+ 2155 1
= 2156 1463
imp 2157 89
all 2158
imp 2159 89
+ 1468 2154
= 17 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2160 2166
imp 2167 89
imp 2168 89
imp 1460 2169
imp 2170 89
imp 2171 89
imp 373 2172
imp 2173 89
imp 2174 89
imp 356 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
imp 2019 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
spec 2187 1 1522
= 127 349
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 347 2195
imp 2196 89
= 127 366
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 364 2202
imp 2203 89
= 515 314
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 312 2209
imp 2210 89
= 515 387
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 385 2216
imp 2217 89
= 515 405
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
imp 403 2223
imp 2224 89
imp 2218 2225
imp 2211 2226
imp 562 2227
all 2228
all 2229
all 2230
= 169 570
imp 2232 89
all 2233
imp 2234 89
+ 575 17
= 127 2236
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
imp 2235 2241
imp 2242 89
imp 2243 89
imp 2231 2244
imp 2245 89
imp 2246 89
imp 2204 2247
imp 2248 89
imp 2249 89
imp 2197 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
spec 1894 17 1522
* 51 17
s 2257
= 341 2258
imp 2259 89
all 2260
imp 2261 89
* 1 2258
+ 2263 0
= 112 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 2262 2269
imp 2270 89
* 357 17
s 2272
= 358 2273
imp 2274 89
all 2275
imp 2276 89
* 1 2273
+ 2278 51
= 112 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2277 2284
imp 2285 89
= 169 904
imp 2287 89
all 2288
imp 2289 89
* 1 904
+ 2291 17
= 567 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2290 2297
imp 2298 89
* 374 225
s 2300
= 7 2301
imp 2302 89
all 2303
imp 2304 89
* 1 2301
+ 2306 5
= 567 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2305 2312
imp 2313 89
* 397 225
s 2315
= 396 2316
imp 2317 89
all 2318
imp 2319 89
* 1 2316
+ 2321 18
= 567 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2320 2327
imp 2328 89
imp 2314 2329
imp 2299 2330
imp 659 2331
all 2332
all 2333
all 2334
imp 2335 2138
imp 2336 89
imp 2337 89
imp 2286 2338
imp 2339 89
imp 2340 89
imp 2271 2341
imp 2342 89
spec 2253 5 1522
mp 2271 1522 1522
mp 2286 1522 1522
+ 526 1
= 2347 599
imp 2348 89
all 2349
imp 2350 89
* 223 567
s 2352
= 419 2353
imp 2354 89
all 2355
imp 2356 89
* 1 2353
+ 2358 112
= 515 2359
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 2357 2364
imp 2365 89
* 526 567
s 2367
= 7 2368
imp 2369 89
all 2370
imp 2371 89
* 1 2368
+ 2373 5
= 515 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2372 2379
imp 2380 89
s 135
+ 2382 1
* 527 567
s 2384
= 2383 2385
imp 2386 89
all 2387
imp 2388 89
* 1 2385
+ 2390 135
= 515 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 2389 2396
imp 2397 89
imp 2381 2398
imp 2366 2399
imp 2351 2400
+ 734 1
= 2402 1380
imp 2403 89
all 2404
imp 2405 89
* 226 515
s 2407
= 169 2408
imp 2409 89
all 2410
imp 2411 89
* 1 2408
+ 2413 17
= 655 2414
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 2412 2419
imp 2420 89
* 734 515
s 2422
= 7 2423
imp 2424 89
all 2425
imp 2426 89
* 1 2423
+ 2428 5
= 655 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2427 2434
imp 2435 89
* 1234 515
s 2437
= 396 2438
imp 2439 89
all 2440
imp 2441 89
* 1 2438
+ 2443 18
= 655 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2442 2449
imp 2450 89
imp 2436 2451
imp 2421 2452
imp 2406 2453
all 2454
* 246 655
s 2456
= 169 2457
imp 2458 89
all 2459
imp 2460 89
* 1 2457
+ 2462 17
= 558 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2461 2468
imp 2469 89
* 374 655
s 2471
= 7 2472
imp 2473 89
all 2474
imp 2475 89
* 1 2472
+ 2477 5
= 558 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 2476 2483
imp 2484 89
* 397 655
s 2486
= 396 2487
imp 2488 89
all 2489
imp 2490 89
* 1 2487
+ 2492 18
= 558 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2491 2498
imp 2499 89
imp 2485 2500
imp 2470 2501
imp 1732 2502
all 2503
all 2504
spec 2505 17 1522
spec 2455 5 2506
spec 2401 1 2507
+ 655 1
= 2509 725
imp 2510 89
all 2511
imp 2512 89
= 2347 558
imp 2514 89
all 2515
imp 2516 89
+ 558 1
= 2518 5
imp 2519 89
all 2520
imp 2521 89
= 2347 5
imp 2523 89
all 2524
imp 2525 89
imp 2522 2526
imp 2517 2527
= 2402 17
imp 2529 89
all 2530
imp 2531 89
= 2402 5
imp 2533 89
all 2534
imp 2535 89
imp 108 2536
imp 2532 2537
all 2538
s 168
spec 125 2540 1522
spec 2539 515 2541
spec 2528 516 2542
mp 659 2543 1522
spec 102 515 1522
mp 2513 2544 2545
mp 729 2508 2546
mp 2299 2547 1522
mp 2314 2548 1522
intro 2549
intro 2550
intro 2551
gen 2552
gen 2553
gen 2554
mp 2335 1522 2555
mp 2137 2556 1522
intro 2557
mp 2337 2346 2558
intro 2559
mp 2340 2345 2560
intro 2561
mp 2343 2344 2562
intro 2563
mp 2255 2256 2564
intro 2565
mp 1896 1522 2566
= 169 1309
imp 2568 89
all 2569
imp 2570 89
imp 1031 292
imp 2571 2572
all 2573
all 2574
imp 2575 89
imp 2101 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
= 169 1381
imp 2584 89
all 2585
imp 2586 89
imp 2587 1127
all 2588
all 2589
imp 2590 89
imp 1503 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
+ 1 112
imp 1158 292
imp 1111 2601
all 2602
all 2603
imp 2604 89
imp 1107 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
all 2613
= 1379 1119
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 1117 2619
imp 2620 89
imp 2621 292
imp 1111 2622
all 2623
all 2624
imp 2625 89
imp 1107 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
all 2634
all 2635
spec 1142 17 1522
spec 2636 5 2637
spec 2614 526 2638
spec 2599 2600 2639
+ 127 515
s 2641
+ 2642 1
= 2643 1463
imp 2644 89
all 2645
imp 2646 89
+ 1468 2641
= 17 2648
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
imp 2647 2653
imp 2654 89
imp 2655 89
imp 1460 2656
imp 2657 89
imp 2658 89
imp 373 2659
imp 2660 89
imp 2661 89
imp 356 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
v n12
s 2671
s 2672
= 375 2673
imp 2674 89
all 2675
imp 2676 89
imp 2677 414
all 2678
all 2679
all 2680
+ 225 655
s 2682
+ 2683 1
s 1309
* 2685 5
s 2686
= 2684 2687
imp 2688 89
all 2689
imp 2690 89
* 1 2687
+ 2692 2682
= 17 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2691 2698
imp 2699 89
imp 2700 89
imp 2681 2701
imp 2702 89
imp 2703 89
imp 373 2704
imp 2705 89
imp 2706 89
imp 356 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
= 112 349
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 347 2720
imp 2721 89
= 112 366
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 364 2727
imp 2728 89
= 567 314
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 312 2734
imp 2735 89
= 567 387
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 385 2741
imp 2742 89
= 567 405
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 403 2748
imp 2749 89
imp 2743 2750
imp 2736 2751
imp 1456 2752
all 2753
all 2754
all 2755
= 112 2648
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
imp 2647 2761
imp 2762 89
imp 2763 89
imp 2756 2764
imp 2765 89
imp 2766 89
imp 2729 2767
imp 2768 89
imp 2769 89
imp 2722 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
spec 2713 5 1522
spec 2773 1 1522
* 51 127
s 2778
= 341 2779
imp 2780 89
all 2781
imp 2782 89
* 1 2779
+ 2784 0
= 225 2785
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 2783 2790
imp 2791 89
= 341 517
imp 2793 89
all 2794
imp 2795 89
= 341 1222
imp 2797 89
all 2798
imp 2799 89
* 51 225
s 2801
= 7 2802
imp 2803 89
all 2804
imp 2805 89
* 1 2802
+ 2807 5
= 567 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2806 2813
imp 2814 89
= 7 2258
imp 2816 89
all 2817
imp 2818 89
+ 2263 5
= 112 2820
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
imp 2819 2825
imp 2826 89
imp 2815 2827
imp 2800 2828
spec 2574 0 1522
spec 2829 0 2830
spec 490 568 1522
mp 2796 2831 2832
mp 2792 2833 1522
mp 356 1522 2834
* 357 127
s 2836
= 358 2837
imp 2838 89
all 2839
imp 2840 89
* 1 2837
+ 2842 51
= 225 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2841 2848
imp 2849 89
= 358 517
imp 2851 89
all 2852
imp 2853 89
= 358 1222
imp 2855 89
all 2856
imp 2857 89
* 357 225
s 2859
= 7 2860
imp 2861 89
all 2862
imp 2863 89
* 1 2860
+ 2865 5
= 567 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 2864 2871
imp 2872 89
= 7 2273
imp 2874 89
all 2875
imp 2876 89
+ 2278 5
= 112 2878
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2877 2883
imp 2884 89
imp 2873 2885
imp 2858 2886
spec 2574 51 1522
spec 2887 51 2888
= 341 516
imp 2890 89
all 2891
imp 2892 89
= 358 6
imp 2894 89
all 2895
imp 2896 89
imp 808 2897
spec 175 51 1522
spec 2898 568 2899
spec 490 567 1522
mp 2893 2900 2901
mp 2854 2889 2902
mp 2850 2903 1522
mp 373 1522 2904
= 17 558
imp 2906 89
* 397 515
s 2908
= 396 2909
imp 2910 89
all 2911
imp 2912 89
* 1 2909
+ 2914 18
= 655 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 2913 2920
imp 2921 89
+ 397 1
= 2923 1381
imp 2924 89
all 2925
imp 2926 89
+ 527 1
= 2928 1452
imp 2929 89
all 2930
imp 2931 89
* 527 655
s 2933
= 7 2934
imp 2935 89
all 2936
imp 2937 89
* 1 2934
+ 2939 5
= 558 2940
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
imp 2938 2945
imp 2946 89
* 527 225
s 2948
= 7 2949
imp 2950 89
all 2951
imp 2952 89
* 1 2949
+ 2954 5
= 567 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2953 2960
imp 2961 89
imp 2947 2962
imp 2932 2963
= 169 2673
imp 2965 89
all 2966
imp 2967 89
* 168 558
s 2969
= 7 2970
imp 2971 89
all 2972
imp 2973 89
* 1 2970
+ 2975 5
= 1379 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
imp 2974 2981
imp 2982 89
imp 2983 1031
imp 2968 2984
all 2985
spec 2986 2540 1522
spec 2964 8 2987
= 2928 6
imp 2989 89
all 2990
imp 2991 89
imp 2526 2992
spec 175 2540 1522
spec 2993 599 2994
mp 1624 2995 1522
mp 2927 2988 2996
* 374 515
s 2998
= 7 2999
imp 3000 89
all 3001
imp 3002 89
* 1 2999
+ 3004 5
= 655 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3003 3010
imp 3011 89
* 246 515
s 3013
= 169 3014
imp 3015 89
all 3016
imp 3017 89
* 1 3014
+ 3019 17
= 655 3020
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
imp 3018 3025
imp 3026 89
= 2347 1451
imp 3028 89
all 3029
imp 3030 89
* 223 655
s 3032
= 419 3033
imp 3034 89
all 3035
imp 3036 89
* 1 3033
+ 3038 112
= 558 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 3037 3044
imp 3045 89
* 526 655
s 3047
= 7 3048
imp 3049 89
all 3050
imp 3051 89
* 1 3048
+ 3053 5
= 558 3054
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
imp 3052 3059
imp 3060 89
= 2383 2934
imp 3062 89
all 3063
imp 3064 89
+ 2939 135
= 558 3066
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
imp 3065 3071
imp 3072 89
imp 3061 3073
imp 3046 3074
imp 3031 3075
= 2402 2672
imp 3077 89
all 3078
imp 3079 89
* 226 558
s 3081
= 169 3082
imp 3083 89
all 3084
imp 3085 89
* 1 3082
+ 3087 17
= 1379 3088
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
imp 3086 3093
imp 3094 89
* 734 558
s 3096
= 7 3097
imp 3098 89
all 3099
imp 3100 89
* 1 3097
+ 3102 5
= 1379 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3101 3108
imp 3109 89
* 1234 558
s 3111
= 396 3112
imp 3113 89
all 3114
imp 3115 89
* 1 3112
+ 3117 18
= 1379 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3116 3123
imp 3124 89
imp 3110 3125
imp 3095 3126
imp 3080 3127
all 3128
v n13
s 3130
= 375 3131
imp 3132 89
all 3133
imp 3134 89
* 246 1379
s 3136
= 169 3137
imp 3138 89
all 3139
imp 3140 89
* 1 3137
+ 3142 17
= 1450 3143
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 3141 3148
imp 3149 89
* 374 1379
s 3151
= 7 3152
imp 3153 89
all 3154
imp 3155 89
* 1 3152
+ 3157 5
= 1450 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 3156 3163
imp 3164 89
* 397 1379
s 3166
= 396 3167
imp 3168 89
all 3169
imp 3170 89
* 1 3167
+ 3172 18
= 1450 3173
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
imp 3171 3178
imp 3179 89
imp 3165 3180
imp 3150 3181
imp 3135 3182
all 3183
all 3184
spec 3185 17 1522
spec 3129 5 3186
spec 3076 1 3187
mp 1624 3188 1522
= 419 1381
imp 3190 89
all 3191
imp 3192 89
all 2986
s 3131
= 169 3195
imp 3196 89
all 3197
imp 3198 89
* 168 1379
s 3200
= 7 3201
imp 3202 89
all 3203
imp 3204 89
* 1 3201
+ 3206 5
= 1450 3207
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
imp 3205 3212
imp 3213 89
imp 3214 1126
imp 3199 3215
all 3216
all 3217
= 224 1452
imp 3219 89
all 3220
imp 3221 89
* 223 225
s 3223
= 7 3224
imp 3225 89
all 3226
imp 3227 89
* 1 3224
+ 3229 5
= 567 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3228 3235
imp 3236 89
= 7 3033
imp 3238 89
all 3239
imp 3240 89
+ 3038 5
= 558 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3241 3247
imp 3248 89
imp 3237 3249
imp 3222 3250
imp 3218 3251
v n14
s 3253
s 3254
= 169 3255
imp 3256 89
all 3257
imp 3258 89
* 168 1450
s 3260
= 7 3261
imp 3262 89
all 3263
imp 3264 89
* 1 3261
+ 3266 5
= 2671 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3265 3272
imp 3273 89
imp 3274 1158
imp 3259 3275
all 3276
all 3277
imp 1031 2983
imp 2968 3279
imp 3278 3280
all 3281
* 168 2671
s 3283
= 7 3284
imp 3285 89
all 3286
imp 3287 89
* 1 3284
+ 3289 5
= 3130 3290
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
imp 3288 3295
imp 3296 89
imp 3297 2983
imp 1016 3298
all 3299
all 3300
imp 1126 3214
imp 1166 3302
imp 3301 3303
all 3304
all 3305
* 168 3130
s 3307
= 7 3308
imp 3309 89
all 3310
imp 3311 89
* 1 3308
+ 3313 5
= 3253 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3312 3319
imp 3320 89
= 1450 1024
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 1022 3326
imp 3327 89
imp 3321 3328
imp 1016 3329
all 3330
all 3331
= 558 1072
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 1070 3337
imp 3338 89
imp 3339 3274
imp 1166 3340
imp 3332 3341
all 3342
all 3343
all 3344
* 168 3253
s 3346
= 7 3347
imp 3348 89
all 3349
imp 3350 89
v n15
* 1 3347
+ 3353 5
= 3352 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 3351 3359
imp 3360 89
imp 3361 1031
imp 1016 3362
all 3363
all 3364
imp 1173 3297
imp 1166 3366
imp 3365 3367
all 3368
all 3369
all 3370
all 3371
v n16
= 3373 1151
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 1149 3378
imp 3379 89
imp 3380 1031
imp 1016 3381
all 3382
all 3383
= 3253 1024
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 1022 3389
imp 3390 89
imp 1173 3391
imp 1166 3392
imp 3384 3393
all 3394
all 3395
all 3396
all 3397
all 3398
spec 1182 515 1522
spec 3399 567 3400
spec 3372 127 3401
spec 3345 112 3402
spec 3306 1309 3403
spec 3282 17 3404
spec 3252 5 3405
mp 3194 3406 1522
= 419 374
imp 3408 89
all 3409
imp 3410 89
= 224 526
imp 3412 89
all 3413
imp 3414 89
= 224 5
imp 3416 89
all 3417
imp 3418 89
imp 2526 3419
imp 3415 3420
= 1554 17
imp 3422 89
all 3423
imp 3424 89
= 1554 5
imp 3426 89
all 3427
imp 3428 89
imp 108 3429
imp 3425 3430
all 3431
spec 125 168 1522
spec 3432 2540 3433
spec 3421 1309 3434
spec 102 168 1522
mp 3411 3435 3436
mp 1385 3437 1522
mp 3193 3407 3438
mp 321 3439 1522
mp 3027 3189 3440
= 2347 1452
imp 3442 89
all 3443
imp 3444 89
* 526 225
s 3446
= 7 3447
imp 3448 89
all 3449
imp 3450 89
* 1 3447
+ 3452 5
= 567 3453
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 3451 3458
imp 3459 89
imp 3460 3061
imp 3445 3461
imp 3218 3462
spec 3282 168 3404
spec 3463 1 3464
mp 3194 3465 1522
mp 1385 3466 1522
mp 394 3467 1522
mp 3012 3441 3468
mp 2922 2997 3469
intro 3470
= 419 1379
imp 3472 89
all 3473
imp 3474 89
= 2347 6
imp 3476 89
all 3477
imp 3478 89
imp 3419 3479
spec 175 168 1522
spec 3480 558 3481
= 113 1379
imp 3483 89
all 3484
imp 3485 89
= 112 1
imp 3487 89
imp 3488 3419
imp 1064 3489
spec 210 17 1522
spec 3490 558 3491
= 419 1380
imp 3493 89
all 3494
imp 3495 89
= 224 6
imp 3497 89
all 3498
imp 3499 89
imp 3500 1064
spec 831 17 1522
spec 3501 558 3502
imp 3479 3419
spec 831 168 1522
spec 3504 599 3505
mp 1385 3506 1522
mp 3496 3503 3507
mp 3486 3492 3508
mp 2907 3509 1522
mp 3475 3482 3510
mp 1624 3471 3511
mp 412 1522 3512
intro 3513
+ 112 17
s 3515
+ 3516 1
s 6
s 3518
* 3519 225
s 3520
= 3517 3521
imp 3522 89
all 3523
imp 3524 89
* 1 3521
+ 3526 3515
= 567 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 3525 3532
imp 3533 89
= 1 112
refl 17
law 3536
subst 3535 17 558 1522 3537
+ 5 17
s 3539
+ 3540 1
s 1452
* 3542 225
s 3543
= 3541 3544
imp 3545 89
all 3546
imp 3547 89
* 1 3544
+ 3549 3539
= 567 3550
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 3548 3555
imp 3556 89
* 1380 127
s 3558
= 169 3559
imp 3560 89
all 3561
imp 3562 89
* 1 3559
+ 3564 17
= 225 3565
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 3563 3570
imp 3571 89
= 1590 3559
imp 3573 89
all 3574
imp 3575 89
+ 3564 567
= 225 3577
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 3576 3582
imp 3583 89
+ 516 1
* 1451 225
s 3586
= 3585 3587
imp 3588 89
all 3589
imp 3590 89
* 1 3587
+ 3592 515
= 567 3593
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 3591 3598
imp 3599 89
= 7 3587
imp 3601 89
all 3602
imp 3603 89
+ 3592 5
= 567 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3604 3610
imp 3611 89
= 567 1
imp 3612 3613
imp 3600 3614
* 2672 567
s 3616
= 169 3617
imp 3618 89
all 3619
imp 3620 89
* 1 3617
+ 3622 17
= 515 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3621 3628
imp 3629 89
= 7 3617
imp 3631 89
all 3632
imp 3633 89
+ 3622 5
= 515 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 3634 3640
imp 3641 89
imp 3642 104
imp 3630 3643
all 3644
= 7 3014
imp 3646 89
all 3647
imp 3648 89
+ 3019 5
= 655 3650
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 3649 3655
imp 3656 89
imp 3657 104
imp 3027 3658
all 3659
all 3660
= 558 314
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 312 3666
imp 3667 89
= 558 326
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 325 3673
imp 3674 89
imp 3675 104
imp 3668 3676
all 3677
all 3678
all 3679
spec 339 127 1522
spec 3680 112 3681
spec 3661 558 3682
spec 3645 225 3683
spec 3615 5 3684
* 1380 515
s 3686
= 1590 3687
imp 3688 89
all 3689
imp 3690 89
* 1 3687
+ 3692 567
= 655 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
imp 3691 3698
imp 3699 89
+ 1380 1
= 3701 1381
imp 3702 89
all 3703
imp 3704 89
+ 1451 1
= 3706 1452
imp 3707 89
all 3708
imp 3709 89
* 1451 655
s 3711
= 7 3712
imp 3713 89
all 3714
imp 3715 89
* 1 3712
+ 3717 5
= 558 3718
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 3716 3723
imp 3724 89
imp 3725 3612
imp 3710 3726
spec 2986 558 1522
spec 3727 225 3728
= 3701 1380
imp 3730 89
all 3731
imp 3732 89
= 3706 1451
imp 3734 89
all 3735
imp 3736 89
= 3706 5
imp 3738 89
all 3739
imp 3740 89
imp 3741 3741
imp 3737 3742
+ 2672 1
= 3744 17
imp 3745 89
all 3746
imp 3747 89
= 3744 5
imp 3749 89
all 3750
imp 3751 89
imp 108 3752
imp 3748 3753
all 3754
spec 125 599 1522
spec 3755 599 3756
spec 3743 1309 3757
spec 92 599 1522
mp 3733 3758 3759
spec 102 599 1522
mp 3705 3760 3761
mp 3705 3729 3762
mp 3700 3763 1522
mp 3584 3685 3764
* 6 225
s 3766
= 419 3767
imp 3768 89
all 3769
imp 3770 89
* 1 3767
+ 3772 112
= 567 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3771 3778
imp 3779 89
subst 3780 17 558 1522 1522
mp 3572 3765 3781
+ 515 5
s 3783
+ 3784 1
= 3785 3544
imp 3786 89
all 3787
imp 3788 89
+ 3549 3783
= 567 3790
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
imp 3789 3795
imp 3796 89
* 1381 127
s 3798
= 7 3799
imp 3800 89
all 3801
imp 3802 89
* 1 3799
+ 3804 5
= 225 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3803 3810
imp 3811 89
+ 599 1
= 3813 3799
imp 3814 89
all 3815
imp 3816 89
+ 3804 558
= 225 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3817 3823
imp 3824 89
* 1452 225
s 3826
= 3701 3827
imp 3828 89
all 3829
imp 3830 89
* 1 3827
+ 3832 1379
= 567 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 3831 3838
imp 3839 89
= 7 3827
imp 3841 89
all 3842
imp 3843 89
+ 3832 5
= 567 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3844 3850
imp 3851 89
= 558 1
imp 3852 3853
imp 3840 3854
* 2673 567
s 3856
= 169 3857
imp 3858 89
all 3859
imp 3860 89
* 1 3857
+ 3862 17
= 515 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 3861 3868
imp 3869 89
= 7 3857
imp 3871 89
all 3872
imp 3873 89
+ 3862 5
= 515 3875
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
imp 3874 3880
imp 3881 89
imp 3882 104
imp 3870 3883
all 3884
spec 3661 599 3682
spec 3885 655 3886
spec 3855 1 3887
* 1381 515
s 3889
= 3813 3890
imp 3891 89
all 3892
imp 3893 89
* 1 3890
+ 3895 558
= 655 3896
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 3894 3901
imp 3902 89
+ 1381 1
= 3904 1381
imp 3905 89
all 3906
imp 3907 89
+ 1452 1
= 3909 1452
imp 3910 89
all 3911
imp 3912 89
* 1452 655
s 3914
= 7 3915
imp 3916 89
all 3917
imp 3918 89
* 1 3915
+ 3920 5
= 558 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 3919 3926
imp 3927 89
imp 3928 3852
imp 3913 3929
spec 2986 599 1522
spec 3930 655 3931
spec 92 1309 1522
mp 3908 3932 3933
mp 3903 3934 1522
mp 3825 3888 3935
* 3518 225
s 3937
= 169 3938
imp 3939 89
all 3940
imp 3941 89
* 1 3938
+ 3943 17
= 567 3944
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
imp 3942 3949
imp 3950 89
subst 3951 17 558 1522 1522
mp 3812 3936 3952
subst 3797 655 1 3953 1522
subst 3557 225 5 3782 3954
subst 3534 558 17 3538 3955
mp 412 1522 3956
intro 3957
mp 2907 3514 3958
intro 3959
dne 3960
intro 3961
intro 3962
intro 3963
gen 3964
gen 3965
gen 3966
mp 1389 1522 3967
mp 2101 3968 1522
intro 3969
mp 2104 2905 3970
intro 3971
mp 2107 2835 3972
intro 3973
mp 2110 2777 3974
intro 3975
mp 2775 2776 3976
intro 3977
intro 3978
mp 2575 1522 1522
intro 3980
intro 3981
mp 2577 1522 3982
intro 3983
dne 3984
mp 2575 3979 3985
intro 3986
mp 2101 1522 1522
intro 3988
intro 3989
mp 2577 1522 3990
intro 3991
dne 3992
mp 2101 3987 3993
intro 3994
mp 2578 3995 1522
mp 2715 1522 3996
intro 3997
gen 3998
mp 2580 1522 3999
intro 4000
dne 4001
mp 2670 1522 4002
intro 4003
gen 4004
mp 2583 2640 4005
intro 4006
dne 4007
mp 2116 2567 4008
intro 4009
mp 2119 2190 4010
intro 4011
mp 2189 1522 4012
intro 4013
gen 4014
mp 2139 2153 4015
intro 4016
dne 4017
intro 4018
mp 1206 1522 1522
intro 4020
intro 4021
mp 1208 1522 4022
intro 4023
dne 4024
mp 1206 4019 4025
intro 4026
mp 1191 1522 1522
intro 4028
intro 4029
mp 1208 1522 4030
intro 4031
dne 4032
mp 1191 4027 4033
intro 4034
mp 1209 1522 1522
intro 4036
intro 4037
mp 1211 1522 4038
intro 4039
dne 4040
mp 1209 4035 4041
intro 4042
mp 373 1522 1522
intro 4044
intro 4045
mp 1211 1522 4046
intro 4047
dne 4048
mp 373 4043 4049
intro 4050
mp 1212 1522 1522
intro 4052
intro 4053
mp 1214 1522 4054
intro 4055
dne 4056
mp 1212 4051 4057
intro 4058
mp 356 1522 1522
intro 4060
intro 4061
mp 1214 1522 4062
intro 4063
dne 4064
mp 356 4059 4065
intro 4066
mp 1215 4067 1522
mp 2122 1522 4068
intro 4069
gen 4070
mp 1217 1522 4071
intro 4072
dne 4073
mp 2086 1522 4074
intro 4075
gen 4076
mp 1220 1522 4077
intro 4078
dne 4079
intro 4080
gen 4081
gen 4082
mp 1273 2053 4083
intro 4084
imp 3657 89
all 4086
imp 1158 89
all 4088
imp 4089 89
= 1379 285
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
imp 283 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
all 4100
spec 513 567 1522
spec 4101 225 4102
spec 4090 5 4103
= 7 904
imp 4105 89
all 4106
imp 4107 89
+ 2291 5
= 567 4109
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 4108 4114
imp 4115 89
= 169 2353
imp 4117 89
all 4118
imp 4119 89
+ 2358 17
= 515 4121
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 4120 4126
imp 4127 89
= 7 2353
imp 4129 89
all 4130
imp 4131 89
+ 2358 5
= 515 4133
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
imp 4132 4138
imp 4139 89
imp 4140 104
imp 4128 4141
= 7 2408
imp 4143 89
all 4144
imp 4145 89
+ 2413 5
= 655 4147
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 4146 4152
imp 4153 89
imp 4154 104
imp 2421 4155
all 4156
= 7 2457
imp 4158 89
all 4159
imp 4160 89
+ 2462 5
= 558 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 4161 4167
imp 4168 89
imp 4169 104
imp 2470 4170
all 4171
all 4172
= 1379 314
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 312 4178
imp 4179 89
= 1379 326
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 325 4185
imp 4186 89
imp 4187 104
imp 4180 4188
all 4189
all 4190
all 4191
spec 339 225 1522
spec 4192 127 4193
spec 4173 17 4194
spec 4157 1 4195
spec 4142 5 4196
= 419 127
imp 4198 89
all 4199
imp 4200 89
= 224 225
imp 4202 89
all 4203
imp 4204 89
imp 3249 4140
imp 4205 4206
imp 2983 1126
imp 1111 4208
all 4209
spec 4210 17 1522
spec 4207 1 4211
mp 4201 4212 1522
mp 3657 4213 1522
mp 4116 4197 4214
mp 2299 4215 1522
subst 3249 1 5 4216 1522
mp 3027 1522 4217
intro 4218
gen 4219
mp 4087 4104 4220
intro 4221
dne 4222
intro 4223
intro 4224
intro 4225
gen 4226
gen 4227
gen 4228
gen 4229
gen 4230
gen 4231
gen 4232
mp 1183 4085 4233
intro 4234
imp 888 847
imp 808 4236
all 4237
+ 225 17
+ 4239 1
= 4240 5
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
imp 4238 4245
imp 4246 89
imp 4247 89
imp 808 4248
imp 4249 89
imp 4250 89
all 4251
+ 1659 1
= 4253 5
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 850 4258
imp 4259 89
imp 4260 89
imp 808 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
spec 860 113 1522
spec 4266 5 4267
= 169 515
imp 4269 89
all 4270
imp 4271 89
imp 4272 2601
all 4273
all 4274
imp 4275 89
imp 678 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 1126 1079
imp 1111 4285
all 4286
all 4287
imp 4288 89
all 4289
+ 225 1
= 4291 5
imp 4292 89
all 4293
imp 4294 89
= 8 225
imp 4296 89
all 4297
imp 4298 89
imp 4299 847
imp 808 4300
all 4301
+ 567 1
= 4303 5
imp 4304 89
all 4305
imp 4306 89
imp 1158 1079
imp 4272 4308
all 4309
all 4310
imp 4311 89
all 4312
imp 4313 89
imp 4307 4314
imp 4302 4315
imp 808 4316
+ 515 1
= 4318 5
imp 4319 89
all 4320
imp 4321 89
imp 2983 1079
imp 1016 4323
all 4324
all 4325
imp 4326 89
all 4327
imp 4328 89
imp 4322 4329
imp 850 4330
imp 808 4331
all 4332
= 2509 5
imp 4334 89
all 4335
imp 4336 89
imp 3328 1079
imp 1016 4338
all 4339
all 4340
imp 4341 89
all 4342
imp 4343 89
imp 4337 4344
imp 850 4345
imp 808 4346
all 4347
all 4348
spec 1092 127 1522
spec 4349 112 4350
spec 4333 17 4351
spec 4317 1 4352
mp 808 4353 1522
mp 4238 4354 1522
= 4291 4239
imp 4356 89
all 4357
imp 4358 89
= 4303 1659
imp 4360 89
all 4361
imp 4362 89
imp 4257 4307
imp 4363 4364
= 4318 17
imp 4366 89
all 4367
imp 4368 89
imp 108 4322
imp 4369 4370
all 4371
+ 127 5
spec 125 127 1522
spec 4372 4373 4374
spec 4365 1 4375
= 4373 4373
spec 4357 5 1522
refl 4373
law 4379
mp 4377 4378 4380
intro 4381
mp 4359 4376 4382
mp 4244 4383 1522
mp 4295 4355 4384
= 169 655
imp 4386 89
all 4387
imp 4388 89
imp 2983 292
imp 4389 4390
all 4391
all 4392
imp 4393 89
imp 1566 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
* 226 112
s 4403
= 224 4404
imp 4405 89
all 4406
imp 4407 89
* 1 4404
+ 4409 127
= 5 4410
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 4408 4415
imp 4416 89
= 7 901
imp 4418 89
all 4419
imp 4420 89
* 1 901
+ 4422 5
= 127 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 4421 4428
imp 4429 89
= 112 4423
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 4421 4435
imp 4436 89
imp 4430 4437
imp 4272 4438
all 4439
all 4440
imp 4441 89
imp 4417 4442
imp 4443 89
imp 4444 89
all 4445
imp 4299 936
imp 808 4447
all 4448
= 8 567
imp 4450 89
all 4451
imp 4452 89
imp 4453 1002
imp 808 4454
all 4455
* 568 127
s 4457
= 169 4458
imp 4459 89
all 4460
imp 4461 89
* 1 4458
+ 4463 17
= 5 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 4462 4469
imp 4470 89
= 225 1024
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 1022 4476
imp 4477 89
imp 4478 1038
imp 4389 4479
all 4480
all 4481
imp 4482 89
imp 4471 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 843 4488
imp 4456 4489
imp 998 4490
imp 843 892
imp 808 4492
all 4493
= 5 2292
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 2290 4499
imp 4500 89
= 567 1119
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 1117 4506
imp 4507 89
= 112 1119
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 1117 4513
imp 4514 89
imp 4508 4515
imp 1016 4516
all 4517
all 4518
imp 4519 89
imp 4501 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 888 4525
imp 4494 4526
imp 884 4527
all 4528
spec 1054 1 1522
spec 1053 5 4530
spec 4529 112 4531
spec 4491 17 4532
mp 804 4533 1522
mp 4449 4534 1522
= 4253 17
imp 4536 89
all 4537
imp 4538 89
= 113 1659
imp 4540 89
all 4541
imp 4542 89
+ 515 127
= 128 4544
imp 4545 89
all 4546
imp 4547 89
+ 4544 1
= 4549 5
imp 4550 89
all 4551
imp 4552 89
imp 4553 1064
imp 4548 4554
= 4291 17
imp 4556 89
all 4557
imp 4558 89
imp 108 4295
imp 4559 4560
all 4561
spec 125 17 1522
spec 4562 4239 4563
spec 4555 5 4564
+ 17 225
= 4566 4239
spec 4541 225 1522
= 113 2600
spec 15 17 1522
spec 4569 225 4570
mp 4567 4568 4571
intro 4572
mp 4543 4565 4573
mp 4539 4574 1522
mp 117 4535 4575
= 169 558
imp 4577 89
all 4578
imp 4579 89
imp 3214 292
imp 4580 4581
all 4582
all 4583
imp 4584 89
imp 1605 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
spec 4591 1 1522
imp 1158 4437
imp 4272 4595
all 4596
all 4597
imp 4598 89
imp 4417 4599
imp 4600 89
spec 4397 17 1522
mp 4417 1522 1522
= 419 655
imp 4604 89
all 4605
imp 4606 89
* 246 567
s 4608
= 7 4609
imp 4610 89
all 4611
imp 4612 89
* 1 4609
+ 4614 5
= 225 4615
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
imp 4613 4620
imp 4621 89
= 127 4615
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 4613 4627
imp 4628 89
imp 4622 4629
imp 4607 4630
= 225 1119
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 1117 4636
imp 4637 89
imp 4508 4638
imp 4580 4639
all 4640
spec 4641 5 1522
spec 4631 1 4642
mp 4272 4643 1522
* 246 558
s 4645
= 7 4646
imp 4647 89
all 4648
imp 4649 89
* 1 4646
+ 4651 5
= 1379 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4650 4657
imp 4658 89
imp 4659 4622
imp 4607 4660
imp 3214 4508
imp 4580 4662
all 4663
spec 4664 5 1522
spec 4661 1 4665
mp 4272 4666 1522
mp 1158 4667 1522
mp 4430 4644 4668
intro 4669
intro 4670
gen 4671
gen 4672
mp 4598 4603 4673
intro 4674
mp 4601 4602 4675
intro 4676
mp 4399 4594 4677
intro 4678
intro 4679
mp 4441 1522 1522
intro 4681
intro 4682
mp 4443 1522 4683
intro 4684
dne 4685
mp 4441 4680 4686
intro 4687
intro 4603
intro 4689
mp 4443 1522 4690
intro 4691
dne 4692
mp 4417 4688 4693
intro 4694
mp 4444 4695 1522
mp 4593 1522 4696
intro 4697
gen 4698
mp 4446 4576 4699
intro 4700
dne 4701
mp 4402 1522 4702
intro 4703
gen 4704
mp 4290 4385 4705
intro 4706
dne 4707
intro 4708
mp 4244 1522 1522
intro 4710
intro 4711
mp 4246 1522 4712
intro 4713
dne 4714
mp 4244 4709 4715
intro 4716
mp 4238 1522 1522
intro 4718
intro 4719
mp 4246 1522 4720
intro 4721
dne 4722
mp 4238 4717 4723
intro 4724
mp 4247 1522 1522
intro 4726
intro 4727
mp 4249 1522 4728
intro 4729
dne 4730
mp 4247 4725 4731
intro 4732
mp 808 1522 1522
intro 4734
intro 4735
mp 4249 1522 4736
intro 4737
dne 4738
mp 808 4733 4739
intro 4740
mp 4250 4741 1522
mp 4284 1522 4742
intro 4743
gen 4744
mp 4252 4268 4745
intro 4746
dne 4747
gen 4748
gen 4749
gen 4750
gen 4751
mp 1143 4235 4752
intro 4753
= 169 127
imp 4755 89
all 4756
imp 4757 89
imp 1126 4437
imp 4758 4759
all 4760
all 4761
imp 4762 89
all 4763
imp 4764 89
imp 843 4765
all 4766
= 25 17
imp 4768 89
all 4769
imp 4770 89
spec 4766 5 1522
spec 92 5 1522
mp 4771 4772 4773
intro 4774
= 169 223
imp 4776 89
all 4777
imp 4778 89
imp 4779 4759
all 4780
all 4781
imp 4782 89
all 4783
imp 4784 89
imp 943 4785
imp 4766 4786
all 4787
= 2 17
imp 4789 89
all 4790
imp 4791 89
= 169 0
imp 4793 89
all 4794
imp 4795 89
imp 4796 1080
all 4797
all 4798
imp 4799 89
all 4800
imp 4801 89
imp 4792 4802
ind 4766
= 567 4423
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4421 4809
imp 4810 89
= 0 285
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
imp 283 4816
imp 4817 89
imp 4811 4818
imp 4796 4819
all 4820
all 4821
spec 4800 0 1522
= 169 17
imp 4824 89
all 4825
imp 4826 89
spec 181 5 1522
= 419 0
imp 4829 89
all 4830
imp 4831 89
= 419 5
imp 4833 89
all 4834
imp 4835 89
imp 97 4836
imp 4832 4837
= 224 17
imp 4839 89
all 4840
imp 4841 89
imp 108 3419
imp 4842 4843
all 4844
spec 125 6 1522
spec 4845 0 4846
spec 4838 5 4847
mp 4796 4848 1522
spec 97 5 1522
mp 4792 4849 4850
mp 4827 4828 4851
intro 4852
dne 4853
intro 4854
intro 4855
gen 4856
gen 4857
mp 4822 4823 4858
intro 4859
intro 4860
mp 4803 4804 4861
mp 843 1522 1522
= 169 226
imp 4864 89
all 4865
imp 4866 89
imp 1158 1038
imp 4867 4868
all 4869
all 4870
imp 4871 89
all 4872
imp 4873 89
= 515 4615
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 4613 4879
imp 4880 89
imp 4881 89
all 4882
imp 1126 89
all 4884
imp 4885 89
= 558 285
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
imp 283 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
all 4896
spec 513 225 1522
spec 4897 127 4898
spec 4886 5 4899
= 169 568
imp 4901 89
all 4902
imp 4903 89
imp 2983 4515
imp 4904 4905
all 4906
all 4907
imp 4908 89
all 4909
imp 4910 89
= 169 3224
imp 4912 89
all 4913
imp 4914 89
+ 3229 17
= 5 4916
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 4915 4921
imp 4922 89
imp 4638 4515
imp 1111 4924
all 4925
all 4926
imp 4927 89
imp 4923 4928
imp 4929 89
imp 4930 89
all 4931
= 341 225
imp 4933 89
all 4934
imp 4935 89
= 59 567
imp 4937 89
all 4938
imp 4939 89
imp 4299 4940
imp 808 4941
all 4942
* 226 567
s 4944
= 169 4945
imp 4946 89
all 4947
imp 4948 89
* 1 4945
+ 4950 17
= 5 4951
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 4949 4956
imp 4957 89
= 567 1151
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
imp 1149 4963
imp 4964 89
= 112 1151
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 1149 4970
imp 4971 89
imp 4965 4972
imp 4272 4973
all 4974
all 4975
imp 4976 89
imp 4958 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4299 4982
imp 4943 4983
imp 4936 4984
= 341 567
imp 4986 89
all 4987
imp 4988 89
= 59 515
imp 4990 89
all 4991
imp 4992 89
imp 843 4993
imp 808 4994
all 4995
= 5 3020
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
imp 3018 5001
imp 5002 89
= 515 2976
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
imp 2974 5008
imp 5009 89
= 112 2976
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
imp 2974 5015
imp 5016 89
imp 5010 5017
imp 1016 5018
all 5019
all 5020
imp 5021 89
imp 5003 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 4453 5027
imp 4996 5028
imp 4989 5029
all 5030
= 655 1024
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 1022 5036
imp 5037 89
imp 5038 1038
imp 1016 5039
all 5040
all 5041
imp 5042 89
imp 1012 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 843 5048
imp 1005 5049
imp 998 5050
all 5051
all 5052
spec 1054 5 1522
spec 5053 112 5054
spec 5031 17 5055
spec 4985 1 5056
mp 884 5057 1522
= 8 515
imp 5059 89
all 5060
imp 5061 89
imp 5062 4940
imp 808 5063
spec 5064 1 1522
mp 808 5065 1522
= 128 567
imp 5067 89
all 5068
imp 5069 89
= 25 225
imp 5071 89
all 5072
imp 5073 89
imp 4295 108
imp 5074 5075
spec 125 1 1522
spec 124 112 5077
spec 5076 225 5078
mp 888 5079 1522
mp 5070 5080 1522
mp 4453 5066 5081
intro 5082
intro 5083
gen 5084
mp 895 5058 5085
= 4318 127
imp 5087 89
all 5088
imp 5089 89
= 25 655
imp 5091 89
all 5092
imp 5093 89
imp 4337 108
imp 5094 5095
spec 124 567 5077
spec 5096 112 5097
* 223 515
s 5099
= 7 5100
imp 5101 89
all 5102
imp 5103 89
* 1 5100
+ 5105 5
= 655 5106
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
imp 5104 5111
imp 5112 89
= 8 655
imp 5114 89
all 5115
imp 5116 89
imp 5113 5117
= 8 558
imp 5119 89
all 5120
imp 5121 89
imp 1158 5122
all 5123
= 8 1379
imp 5125 89
all 5126
imp 5127 89
imp 4097 5128
all 5129
all 5130
spec 1059 567 1522
spec 5131 225 5132
spec 5124 17 5133
spec 5118 1 5134
mp 4881 5135 1522
mp 5062 5098 5136
mp 5090 5137 1522
mp 888 5086 5138
= 169 516
imp 5140 89
all 5141
imp 5142 89
imp 3214 4972
imp 5143 5144
all 5145
all 5146
imp 5147 89
all 5148
imp 5149 89
spec 5148 1 1522
= 5 225
imp 5152 89
= 419 515
imp 5154 89
all 5155
imp 5156 89
= 567 4162
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
imp 4161 5162
imp 5163 89
= 127 4162
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 4161 5169
imp 5170 89
imp 5164 5171
imp 5157 5172
= 225 2976
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 2974 5178
imp 5179 89
imp 5010 5180
imp 4389 5181
all 5182
spec 5183 5 1522
spec 5173 1 5184
mp 1111 5185 1522
= 7 3137
imp 5187 89
all 5188
imp 5189 89
+ 3142 5
= 1450 5191
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
imp 5190 5196
imp 5197 89
imp 5198 5164
imp 5157 5199
imp 3274 5010
imp 4389 5201
all 5202
spec 5203 5 1522
spec 5200 1 5204
mp 1111 5205 1522
mp 2983 5206 1522
mp 4638 5186 5207
intro 5208
= 25 567
imp 5210 89
all 5211
imp 5212 89
= 17 1
imp 5214 89
imp 5215 4836
imp 121 5216
spec 210 5 1522
spec 5217 225 5218
= 419 6
imp 5220 89
all 5221
imp 5222 89
imp 5223 121
spec 831 5 1522
spec 5224 225 5225
mp 4904 5226 1522
mp 5213 5219 5227
mp 5153 5228 1522
mp 1111 5209 5229
mp 4515 1522 5230
intro 5231
* 6 655
s 5233
= 169 5234
imp 5235 89
all 5236
imp 5237 89
* 1 5234
+ 5239 17
= 127 5240
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
imp 5238 5245
imp 5246 89
= 1 17
refl 5
law 5249
subst 5248 5 225 1522 5250
* 568 558
s 5252
= 7 5253
imp 5254 89
all 5255
imp 5256 89
* 1 5253
+ 5258 5
= 1379 5259
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
imp 5257 5264
imp 5265 89
* 516 655
s 5267
= 7 5268
imp 5269 89
all 5270
imp 5271 89
* 1 5268
+ 5273 5
= 127 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5272 5279
imp 5280 89
= 224 5253
imp 5282 89
all 5283
imp 5284 89
+ 5258 127
= 1379 5286
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 5285 5291
imp 5292 89
* 516 1379
s 5294
= 1554 5295
imp 5296 89
all 5297
imp 5298 89
* 1 5295
+ 5300 225
= 1450 5301
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 5299 5306
imp 5307 89
= 7 5295
imp 5309 89
all 5310
imp 5311 89
+ 5300 5
= 1450 5313
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 5312 5318
imp 5319 89
= 127 1
imp 5320 5321
imp 5308 5322
* 725 1450
s 5324
= 169 5325
imp 5326 89
all 5327
imp 5328 89
* 1 5325
+ 5330 17
= 2671 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
imp 5329 5336
imp 5337 89
= 7 5325
imp 5339 89
all 5340
imp 5341 89
+ 5330 5
= 2671 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 5342 5348
imp 5349 89
imp 5350 104
imp 5338 5351
all 5352
* 246 2671
s 5354
= 169 5355
imp 5356 89
all 5357
imp 5358 89
* 1 5355
+ 5360 17
= 3130 5361
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
imp 5359 5366
imp 5367 89
= 7 5355
imp 5369 89
all 5370
imp 5371 89
+ 5360 5
= 3130 5373
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
imp 5372 5378
imp 5379 89
imp 5380 104
imp 5368 5381
all 5382
all 5383
= 3253 314
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 312 5389
imp 5390 89
= 3253 326
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
imp 325 5396
imp 5397 89
imp 5398 104
imp 5391 5399
all 5400
all 5401
all 5402
spec 339 558 1522
spec 5403 655 5404
spec 5384 225 5405
spec 5353 112 5406
spec 5323 1 5407
mp 5293 5408 1522
mp 5266 5409 1522
subst 5281 112 1 5410 1522
intro 5411
* 6 1379
s 5413
= 169 5414
imp 5415 89
all 5416
imp 5417 89
* 1 5414
+ 5419 17
= 1450 5420
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 5418 5425
imp 5426 89
= 1 567
refl 225
law 5429
subst 5428 225 5 5251 5430
subst 5427 5 225 5431 1522
mp 5266 5412 5432
subst 5247 225 5 5251 5433
mp 4515 1522 5434
intro 5435
mp 5153 5232 5436
intro 5437
dne 5438
intro 5439
intro 5440
gen 5441
gen 5442
mp 4908 5151 5443
intro 5444
intro 5445
mp 4927 1522 1522
intro 5447
intro 5448
mp 4929 1522 5449
intro 5450
dne 5451
mp 4927 5446 5452
intro 5453
mp 4923 1522 1522
intro 5455
intro 5456
mp 4929 1522 5457
intro 5458
dne 5459
mp 4923 5454 5460
intro 5461
mp 4930 5462 1522
mp 5150 1522 5463
intro 5464
gen 5465
mp 4932 5139 5466
intro 5467
dne 5468
mp 4911 1522 5469
intro 5470
gen 5471
mp 4883 4900 5472
intro 5473
dne 5474
mp 4874 1522 5475
intro 5476
gen 5477
mp 4764 4863 5478
intro 5479
dne 5480
intro 5481
= 25 168
imp 5483 89
all 5484
imp 5485 89
imp 186 108
imp 5486 5487
spec 124 193 5077
spec 5488 17 5489
spec 102 1 1522
mp 102 5490 5491
mp 943 5492 1522
mp 843 5482 5493
intro 5494
intro 5495
gen 5496
mp 4788 4862 5497
mp 4767 4775 5498
intro 5499
intro 5500
intro 5501
gen 5502
gen 5503
gen 5504
gen 5505
mp 1093 4754 5506
intro 5507
mp 289 1522 1522
intro 5509
intro 5510
mp 291 1522 5511
intro 5512
dne 5513
+ 5 284
= 5515 127
spec 5072 284 1522
* 5 308
+ 17 5518
= 5519 1
= 1 225
refl 127
law 5522
subst 5521 127 285 1522 5523
= 25 42
spec 15 5 1522
spec 5525 284 5526
subst 5520 285 127 5524 5527
mp 5516 5517 5528
intro 5529
mp 5074 1522 5530
intro 5531
gen 5532
mp 288 5514 5533
intro 5534
dne 5535
intro 5536
gen 5537
gen 5538
gen 5539
gen 5540
mp 1060 5508 5541
intro 5542
= 7 127
imp 5544 89
all 5545
imp 5546 89
* 3767 1
* 3224 17
s 5549
= 5548 5550
imp 5551 89
all 5552
imp 5553 89
imp 5547 5554
all 5555
imp 5556 89
all 5557
imp 204 892
imp 808 5559
all 5560
* 6 567
s 5562
* 5563 1
* 4609 17
s 5565
= 5564 5566
imp 5567 89
all 5568
imp 5569 89
imp 943 5570
all 5571
imp 5572 89
all 5573
imp 5574 89
imp 5561 5575
imp 884 5576
spec 960 17 1522
spec 5577 5 5578
mp 998 5579 1522
mp 1005 5580 1522
= 419 3224
imp 5582 89
all 5583
imp 5584 89
+ 3229 112
= 5 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
imp 5585 5591
imp 5592 89
imp 1126 4515
imp 1111 5594
all 5595
all 5596
imp 5597 89
imp 5593 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
* 308 5
s 5604
* 307 225
+ 5606 17
* 5605 5607
+ 225 5608
= 5609 314
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 312 5614
imp 5615 89
* 4945 112
s 5617
* 4944 515
+ 5619 127
* 5618 5620
+ 515 5621
= 5622 1024
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 1022 5627
imp 5628 89
imp 1031 5629
imp 1016 5630
all 5631
all 5632
imp 5633 89
imp 5616 5634
imp 5635 89
s 293
* 278 127
+ 5638 5
* 5637 5639
+ 127 5640
spec 5601 5641 1522
= 25 307
imp 5643 89
all 5644
imp 5645 89
imp 121 5223
spec 175 5 1522
spec 5647 278 5648
= 128 307
imp 5650 89
all 5651
imp 5652 89
= 25 127
imp 5654 89
all 5655
imp 5656 89
= 113 225
imp 5658 89
all 5659
imp 5660 89
imp 4295 121
imp 5661 5662
= 128 17
imp 5664 89
all 5665
imp 5666 89
imp 108 1064
imp 5667 5668
all 5669
spec 125 5 1522
spec 5670 112 5671
spec 5663 278 5672
mp 5657 5673 1522
+ 2778 1
= 5675 307
imp 5676 89
all 5677
imp 5678 89
= 128 2778
imp 5680 89
all 5681
imp 5682 89
= 4291 2801
imp 5684 89
all 5685
imp 5686 89
+ 2801 1
= 5688 5
imp 5689 89
all 5690
imp 5691 89
imp 5692 4295
imp 5687 5693
= 4303 17
imp 5695 89
all 5696
imp 5697 89
imp 108 4307
imp 5698 5699
all 5700
* 51 112
spec 125 112 1522
spec 5701 5702 5703
spec 5694 278 5704
= 112 5702
imp 5321 4295
spec 110 112 1522
spec 5707 5702 5708
= 1 2778
spec 56 112 1522
refl 5702
law 5712
subst 5710 5702 112 5711 5713
mp 5706 5709 5714
mp 5683 5705 5715
= 128 127
imp 5717 89
all 5718
imp 5719 89
= 341 246
imp 5721 89
all 5722
imp 5723 89
= 341 223
imp 5725 89
all 5726
imp 5727 89
= 5688 231
imp 5729 89
all 5730
imp 5731 89
imp 4295 5732
imp 5728 5733
= 341 226
imp 5735 89
all 5736
imp 5737 89
+ 2257 1
= 5739 664
imp 5740 89
all 5741
imp 5742 89
imp 108 5743
imp 5738 5744
all 5745
= 5739 148
imp 5747 89
all 5748
imp 5749 89
imp 108 5750
imp 998 5751
all 5752
all 5753
spec 157 51 1522
spec 5754 168 5755
spec 5746 112 5756
spec 5734 112 5757
spec 490 17 1522
mp 5724 5758 5759
spec 92 112 1522
mp 5720 5760 5761
mp 5679 5716 5762
mp 5653 5674 5763
mp 5646 5649 5764
mp 312 1522 5765
* 1 5639
+ 5767 127
* 5768 279
+ 5769 5
= 5641 5770
spec 5611 5768 1522
s 975
* 5773 5607
+ 225 5774
* 1 5607
+ 5776 225
* 5777 308
+ 5778 17
= 5775 5779
* 3224 1
s 5781
* 3223 567
+ 5783 5
* 5782 5784
+ 567 5785
* 1 5784
+ 5787 567
* 5788 3224
+ 5789 5
= 5786 5790
all 5791
* 4945 1
s 5793
* 4944 17
+ 5795 5
* 5794 5796
+ 17 5797
* 1 5796
+ 5799 17
* 5800 4945
+ 5801 5
= 5798 5802
all 5803
all 5804
spec 973 278 1522
spec 5805 127 5806
spec 5792 5 5807
spec 5780 1 5808
mp 5771 5772 5809
intro 5810
mp 5613 5766 5811
intro 5812
mp 5616 1522 5813
* 1018 1
= 5815 5621
imp 5816 89
all 5817
imp 5818 89
* 3014 1
= 5820 5
imp 5821 89
all 5822
imp 5823 89
+ 655 5
= 5825 3020
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
imp 3018 5830
imp 5831 89
imp 5824 5832
imp 3027 5833
+ 5783 112
* 5550 5835
= 169 3033
imp 5837 89
all 5838
imp 5839 89
+ 3038 17
= 558 5841
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
imp 5840 5846
imp 5847 89
* 3033 1
= 5849 5
imp 5850 89
all 5851
imp 5852 89
+ 558 5
= 5854 5841
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 5840 5859
imp 5860 89
imp 5853 5861
imp 5848 5862
all 5863
= 169 4646
imp 5865 89
all 5866
imp 5867 89
+ 4651 17
= 1379 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 5868 5874
imp 5875 89
* 4646 1
= 5877 5
imp 5878 89
all 5879
imp 5880 89
+ 1379 5
= 5882 5869
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 5868 5887
imp 5888 89
imp 5881 5889
imp 5876 5890
all 5891
all 5892
= 1450 314
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
imp 312 5898
imp 5899 89
+ 1450 5
= 5901 314
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 312 5906
imp 5907 89
imp 979 5908
imp 5900 5909
all 5910
all 5911
all 5912
spec 993 567 1522
spec 5913 225 5914
spec 5893 5 5915
spec 5864 1 5916
spec 5834 5836 5917
mp 1031 5918 1522
= 5815 5618
imp 5920 89
all 5921
imp 5922 89
* 568 515
s 5924
* 5925 127
s 5926
= 5820 5927
imp 5928 89
all 5929
imp 5930 89
* 5927 5
= 5820 5932
imp 5933 89
all 5934
imp 5935 89
imp 5931 5936
= 5849 17
imp 5938 89
all 5939
imp 5940 89
= 5849 69
imp 5942 89
all 5943
imp 5944 89
imp 5941 5945
all 5946
spec 828 3767 1522
spec 5947 5550 5948
spec 5937 5835 5949
= 7 567
imp 5951 89
all 5952
imp 5953 89
* 6 515
s 5955
* 5956 1
= 5957 5927
imp 5958 89
all 5959
imp 5960 89
imp 5954 5961
spec 5962 5 1522
mp 1016 5963 1522
mp 5923 5950 5964
mp 5819 5919 5965
intro 5966
intro 5967
gen 5968
gen 5969
mp 5633 5814 5970
intro 5971
mp 5636 5642 5972
intro 5973
mp 5603 1522 5974
intro 5975
gen 5976
mp 5558 5581 5977
intro 5978
dne 5979
intro 5980
intro 5981
intro 5982
gen 5983
gen 5984
gen 5985
gen 5986
mp 1055 5543 5987
intro 5988
mp 312 1522 1522
intro 5990
intro 5991
mp 320 1522 5992
intro 5993
dne 5994
mp 312 1522 5995
mp 318 1522 1522
intro 5997
intro 5998
mp 320 1522 5999
intro 6000
dne 6001
+ 567 17
= 6003 5586
imp 6004 89
all 6005
imp 6006 89
= 5781 17
imp 6008 89
all 6009
+ 515 112
+ 4950 127
= 6011 6012
imp 6013 89
all 6014
imp 6015 89
* 8 3224
+ 6017 112
= 6003 6018
spec 6014 8 1522
* 18 4945
+ 6021 127
= 2600 6022
* 5 3224
+ 6024 112
= 1 515
refl 567
law 6027
subst 6026 567 6025 1522 6028
* 17 4945
+ 6030 127
+ 6031 1
= 6032 6022
* 4945 5
= 1 6034
refl 5781
law 6036
subst 6035 5781 17 1522 6037
subst 3535 17 5781 6038 3537
+ 6031 6034
= 6040 1
* 127 225
* 1 6042
* 1 225
* 5 6042
* 5 225
+ 6046 112
+ 6045 6047
+ 5 6048
+ 6044 6049
+ 6043 6050
+ 1 6051
= 1 6022
= 6022 1
+ 6045 6046
+ 5 6055
+ 6044 6056
+ 6043 6057
+ 1 6058
+ 6059 112
* 225 567
* 5 6061
* 5 567
* 17 6061
* 17 567
+ 6064 6065
+ 17 6066
+ 6063 6067
+ 6062 6068
+ 5 6069
+ 6070 127
= 6071 1
+ 6058 112
+ 1 6073
+ 6069 127
+ 5 6075
= 6076 8
= 6075 1
+ 6057 112
+ 6043 6079
+ 6068 127
+ 6062 6081
+ 6062 1
= 6082 6083
= 6081 1
+ 6056 112
+ 6044 6086
+ 6067 127
+ 6063 6088
+ 6063 1
= 6089 6090
= 6088 1
+ 6055 112
+ 5 6093
+ 6066 127
+ 17 6095
= 6096 25
+ 6066 1
+ 6065 1
+ 6064 6099
= 6098 6100
* 567 515
* 112 6102
+ 6103 5
+ 6104 1
+ 6103 8
= 6105 6106
all 6107
spec 23 6045 1522
spec 6108 6046 6109
spec 6101 112 6110
refl 6094
law 6112
subst 6097 6093 6048 6111 6113
+ 6067 1
+ 17 6098
= 6115 6116
+ 112 8
= 159 6118
all 6119
spec 23 5 1522
spec 6120 6055 6121
spec 6117 112 6122
subst 6092 6094 6049 6114 6123
refl 6087
law 6125
subst 6091 6086 6049 6124 6126
+ 6068 1
+ 6063 6115
= 6128 6129
* 17 515
+ 6131 5
+ 6132 1
+ 6131 8
= 6133 6134
all 6135
spec 23 6044 1522
spec 6136 6056 6137
spec 6130 112 6138
subst 6085 6087 6050 6127 6139
refl 6080
law 6141
subst 6084 6079 6050 6140 6142
+ 6069 1
+ 6062 6128
= 6144 6145
* 17 6102
+ 6147 5
+ 6148 1
+ 6147 8
= 6149 6150
all 6151
spec 23 6043 1522
spec 6152 6057 6153
spec 6146 112 6154
subst 6078 6080 6051 6143 6155
refl 6074
law 6157
subst 6077 6073 6051 6156 6158
+ 6070 1
+ 5 6144
= 6160 6161
spec 23 1 1522
spec 22 6058 6163
spec 6162 112 6164
subst 6072 6074 6052 6159 6165
+ 1 127
= 6022 6167
= 6021 1
+ 6042 225
+ 51 6170
* 13 6171
+ 6061 567
+ 51 6173
* 3539 6174
= 6175 1
+ 6043 6044
+ 1 6177
+ 6178 6056
+ 6062 6063
+ 5 6180
+ 6181 6067
= 6182 1
+ 6177 6056
+ 1 6184
+ 6180 6067
+ 5 6186
= 6187 8
+ 6180 1
+ 6062 6090
= 6189 6190
spec 6152 6044 6153
spec 6191 6056 6192
refl 6185
law 6194
subst 6188 6184 6058 6193 6195
+ 6181 1
+ 5 6189
= 6197 6198
spec 22 6177 6163
spec 6199 6056 6200
subst 6183 6185 6059 6196 6201
* 1 6171
* 5 6171
+ 6203 6204
* 5 6174
* 17 6174
+ 6206 6207
= 6208 1
+ 6178 6204
+ 6181 6207
= 6211 6197
= 6207 1
* 5 51
* 5 6170
+ 6214 6215
* 17 51
* 17 6173
+ 6217 6218
= 6219 1
+ 5 6215
+ 17 6218
= 6222 25
+ 6061 1
* 17 6224
+ 6064 70
= 6225 6226
* 112 8
+ 148 817
= 6228 6229
all 6230
spec 74 5 1522
spec 6231 6042 6232
spec 6227 225 6233
refl 6221
law 6235
subst 6223 6215 6055 6234 6236
+ 1 6218
= 6219 6238
spec 53 5 1522
refl 6216
law 6241
subst 6239 6214 5 6240 6242
subst 6220 6221 6056 6237 6243
* 17 341
+ 6217 70
= 6245 6246
spec 6231 51 6232
spec 6247 6170 6248
subst 6213 6216 6056 6244 6249
refl 6210
law 6251
subst 6212 6204 6056 6250 6252
+ 1 6207
= 6208 6254
= 6206 1
* 1 6170
+ 52 6257
* 5 6173
+ 6214 6259
= 6260 1
+ 1 6257
+ 5 6259
= 6263 8
* 5 6224
+ 6062 59
= 6265 6266
spec 74 1 1522
spec 73 6042 6268
spec 6267 225 6269
refl 6262
law 6271
subst 6264 6257 6177 6270 6272
+ 1 6259
= 6260 6274
spec 53 1 1522
refl 6258
law 6277
subst 6275 52 1 6276 6278
subst 6261 6262 6178 6273 6279
* 5 341
+ 6214 59
= 6281 6282
spec 73 51 6268
spec 6283 6170 6284
subst 6256 6258 6178 6280 6285
refl 6205
law 6287
subst 6255 6203 6178 6286 6288
subst 6209 6210 6179 6253 6289
* 3539 1
+ 59 70
= 6291 6292
spec 80 1 1522
spec 79 5 6294
spec 6293 6171 6295
subst 6176 6205 6179 6290 6296
subst 6176 6179 6059 6202 6297
* 13 3224
* 3539 4945
= 6300 6291
= 4945 1
+ 6170 51
+ 6173 51
= 6304 1
+ 51 225
+ 6042 6306
+ 6061 341
+ 51 6224
= 6308 6309
+ 6102 8
+ 6102 1
+ 5 6312
= 6311 6313
all 6314
spec 34 6042 1522
spec 6315 51 6316
spec 6310 225 6317
+ 225 51
+ 6042 6319
+ 567 51
+ 6061 6321
= 6322 6224
+ 1 567
= 4303 6324
spec 15 225 1522
spec 6325 51 6326
refl 6320
law 6328
subst 6323 6319 6306 6327 6329
+ 6173 1
+ 6061 4303
= 6331 6332
+ 6102 5
+ 6334 1
= 6335 6311
all 6336
spec 23 6042 1522
spec 6337 225 6338
spec 6333 51 6339
subst 6305 6320 6307 6330 6340
subst 6305 6307 6171 6318 6341
s 6170
= 1 6304
+ 6170 0
s 6345
+ 6173 0
s 6347
= 6348 193
add0 6170
law 6350
refl 6346
law 6352
subst 6349 6345 6170 6351 6353
addS 6170 0
law 6355
subst 6305 6346 6343 6354 6356
refl 6303
law 6358
subst 6344 6303 6343 6357 6359
= 4945 193
= 4944 1
+ 51 127
* 6363 225
* 6306 567
= 6365 1
+ 225 6042
spec 6325 6042 6326
+ 2801 6042
* 51 567
+ 6370 6061
+ 1 6061
= 6371 6372
spec 56 225 1522
refl 6369
law 6375
subst 6373 2801 225 6374 6376
* 6306 1
* 225 1
+ 55 6379
= 6378 6380
+ 51 5
* 6382 1
+ 55 59
= 6383 6384
all 6385
spec 80 51 1522
spec 6386 127 6387
spec 6381 225 6388
subst 6366 6369 6367 6377 6389
subst 6366 6367 6170 6368 6390
* 1 567
= 4944 6392
= 226 1
+ 127 51
+ 1 225
= 4291 6396
spec 15 127 1522
spec 6397 51 6398
= 1 6319
= 6319 1
+ 127 0
s 6402
+ 225 0
s 6404
= 6405 193
add0 127
law 6407
refl 6403
law 6409
subst 6406 6402 127 6408 6410
addS 127 0
law 6412
subst 6401 6403 223 6411 6413
refl 6395
law 6415
subst 6400 6395 223 6414 6416
subst 6394 6395 6363 6399 6417
refl 3223
law 6419
subst 6393 223 6363 6418 6420
subst 6362 6364 6170 6391 6421
refl 3224
law 6423
subst 6361 3223 6170 6422 6424
subst 6302 6343 6303 6360 6425
subst 6302 6303 6171 6342 6426
refl 6299
law 6428
subst 6301 3224 6171 6427 6429
= 6021 4950
spec 5525 1 5526
refl 6017
law 6433
subst 6431 8 13 6432 6434
subst 6169 6299 6172 6430 6435
subst 6169 6172 6059 6298 6436
refl 6018
law 6438
subst 6168 6017 6059 6437 6439
subst 6054 6060 6052 6166 6440
subst 6053 6018 6052 6441 6439
+ 6049 6178
+ 6065 127
+ 6064 6444
+ 17 6445
+ 6446 6181
= 6447 1
+ 6044 6048
+ 6043 6449
+ 1 6450
+ 5 6451
+ 6063 6445
+ 6062 6453
+ 5 6454
+ 17 6455
= 6456 1
+ 5 6450
+ 1 6458
+ 17 6454
+ 5 6460
= 6461 8
= 6460 1
+ 5 6449
+ 6043 6464
+ 17 6453
+ 6062 6466
= 6467 6083
+ 17 6090
+ 6063 25
= 6469 6470
+ 5 113
= 6118 6472
all 6473
spec 34 5 1522
spec 6474 6044 6475
spec 6471 6048 6476
refl 6465
law 6478
subst 6468 6464 6050 6477 6479
+ 17 6083
+ 6062 25
= 6481 6482
spec 6474 6043 6475
spec 6483 6449 6484
subst 6463 6465 6051 6480 6485
refl 6459
law 6487
subst 6462 6458 6051 6486 6488
spec 6474 1 6475
spec 32 6450 6490
subst 6457 6459 6052 6489 6491
+ 6048 6178
+ 5 6493
+ 6445 6181
+ 17 6495
= 6496 25
= 6495 1
+ 6044 6047
+ 6043 6499
+ 1 6500
+ 6045 6501
+ 6063 6444
+ 6062 6503
+ 5 6504
+ 6064 6505
= 6506 1
+ 6045 6500
+ 1 6508
+ 6064 6504
+ 5 6510
= 6511 8
= 6510 1
+ 6045 6499
+ 6043 6514
+ 6064 6503
+ 6062 6516
= 6517 6083
+ 6064 6090
+ 6064 1
+ 6063 6520
= 6519 6521
+ 6103 1
+ 5 6523
= 6106 6524
all 6525
spec 34 6045 1522
spec 6526 6044 6527
spec 6522 6047 6528
refl 6515
law 6530
subst 6518 6514 6449 6529 6531
+ 6064 6083
+ 6062 6520
= 6533 6534
spec 6526 6043 6527
spec 6535 6499 6536
subst 6513 6515 6450 6532 6537
refl 6509
law 6539
subst 6512 6508 6450 6538 6540
+ 6064 8
+ 5 6520
= 6542 6543
spec 6526 1 6527
spec 6544 6500 6545
subst 6507 6509 6451 6541 6546
+ 6047 6178
+ 6045 6548
+ 6444 6181
+ 6064 6550
= 6551 6520
= 6550 1
+ 6044 112
+ 6043 6554
+ 1 6555
+ 6046 6556
+ 6063 127
+ 6062 6558
+ 5 6559
+ 6065 6560
= 6561 1
+ 6046 6555
+ 1 6563
+ 6065 6559
+ 5 6565
= 6566 8
= 6565 1
+ 6046 6554
+ 6043 6569
+ 6065 6558
+ 6062 6571
= 6572 6083
+ 6065 6090
+ 6063 6099
= 6574 6575
* 112 515
+ 6577 8
+ 6577 1
+ 5 6579
= 6578 6580
all 6581
spec 34 6046 1522
spec 6582 6044 6583
spec 6576 112 6584
refl 6570
law 6586
subst 6573 6569 6499 6585 6587
+ 6065 6083
+ 6062 6099
= 6589 6590
spec 6582 6043 6583
spec 6591 6554 6592
subst 6568 6570 6500 6588 6593
refl 6564
law 6595
subst 6567 6563 6500 6594 6596
+ 6065 8
+ 5 6099
= 6598 6599
spec 6582 1 6583
spec 6600 6555 6601
subst 6562 6564 6501 6597 6602
+ 112 6178
+ 6046 6604
+ 127 6181
+ 6065 6606
= 6607 6099
= 6606 1
+ 112 6177
+ 1 6610
+ 127 6180
+ 5 6612
= 6613 8
= 6612 1
+ 112 6044
+ 6043 6616
+ 127 6063
+ 6062 6618
= 6619 6083
= 128 6167
spec 15 112 1522
spec 6621 6044 6622
refl 6617
law 6624
subst 6620 6616 6554 6623 6625
+ 127 6083
+ 6062 128
= 6627 6628
+ 225 8
+ 5 4291
= 6630 6631
all 6632
spec 34 112 1522
spec 6633 6043 6634
spec 6629 6044 6635
subst 6615 6617 6555 6626 6636
refl 6611
law 6638
subst 6614 6610 6555 6637 6639
+ 127 8
+ 5 128
= 6641 6642
spec 6633 1 6634
spec 6643 6177 6644
subst 6609 6611 6556 6640 6645
refl 6605
law 6647
subst 6608 6604 6556 6646 6648
+ 6444 1
+ 6065 128
= 6650 6651
+ 6577 5
+ 6653 1
= 6654 6578
all 6655
spec 23 6046 1522
spec 6656 112 6657
spec 6652 6178 6658
subst 6553 6605 6557 6649 6659
subst 6553 6557 6501 6603 6660
refl 6549
law 6662
subst 6552 6548 6501 6661 6663
+ 6445 1
+ 6064 6650
= 6665 6666
spec 6108 6047 6109
spec 6667 6178 6668
subst 6498 6549 6502 6664 6669
subst 6498 6502 6451 6547 6670
refl 6494
law 6672
subst 6497 6493 6451 6671 6673
+ 6446 1
+ 17 6665
= 6675 6676
spec 6120 6048 6121
spec 6677 6178 6678
subst 6448 6494 6452 6674 6679
subst 6448 6452 6052 6492 6680
+ 6049 5781
+ 6446 6034
= 6683 6675
= 6034 1
* 6171 1
* 6174 5
= 6687 1
* 6170 1
+ 55 6689
* 6173 5
+ 342 6691
= 6692 1
+ 1 6689
+ 5 6691
= 6695 8
= 6691 1
* 6042 1
+ 6698 6379
* 6061 5
* 567 5
+ 6700 6701
= 6702 1
+ 6043 6379
+ 6062 6701
= 6705 6083
* 567 1
= 6707 6392
spec 66 225 1522
spec 6708 1 6709
refl 6704
law 6711
subst 6706 6379 6044 6710 6712
+ 1 6701
= 6702 6714
= 6700 1
* 127 6044
* 225 6063
= 6718 1
* 1 127
* 6720 225
* 6046 1
* 5 6379
= 6722 6723
spec 86 1 1522
spec 85 127 6725
spec 6724 225 6726
* 127 1
* 6728 225
* 225 5
* 6730 567
= 6731 6392
= 6379 6044
spec 66 127 1522
spec 6733 1 6734
refl 6729
law 6736
subst 6732 6728 6720 6735 6737
= 1 6731
* 6730 1
* 225 59
= 6740 6741
* 6701 1
* 567 59
= 6743 6744
all 6745
spec 86 127 1522
spec 6746 1 6747
spec 6742 225 6748
subst 6739 6729 6717 6749 6737
subst 6719 6729 6721 6738 6750
subst 6719 6721 6043 6727 6751
* 127 6379
* 225 6701
= 6754 6379
refl 6753
law 6756
subst 6755 6379 6044 6710 6757
* 6061 1
* 225 6707
= 6759 6760
spec 6746 225 6747
spec 6761 1 6762
subst 6716 6753 6717 6758 6763
subst 6716 6717 6043 6752 6764
refl 6699
law 6766
subst 6715 6698 6043 6765 6767
subst 6703 6704 6177 6713 6768
* 6173 1
+ 6759 6707
= 6770 6771
* 6334 1
* 6102 1
+ 6774 59
= 6773 6775
all 6776
spec 80 6042 1522
spec 6777 225 6778
spec 6772 1 6779
subst 6697 6699 6177 6769 6780
refl 6694
law 6782
subst 6696 6689 6177 6781 6783
+ 1 6691
= 6692 6785
spec 56 1 1522
refl 6690
law 6788
subst 6786 55 1 6787 6789
subst 6693 6694 6178 6784 6790
* 6174 1
+ 55 6770
= 6792 6793
spec 6386 6170 6387
spec 6794 1 6795
subst 6688 6690 6178 6791 6796
= 6034 64
subst 6798 3224 6171 6427 6037
subst 6685 6686 6178 6797 6799
refl 6682
law 6801
subst 6684 5781 6178 6800 6802
+ 1 6034
= 6040 6804
= 6031 1
= 6031 6167
= 6030 1
= 6030 70
refl 6024
law 6810
subst 6809 3224 6171 6427 6811
subst 6808 6204 6056 6250 6812
refl 6025
law 6814
subst 6807 6024 6056 6813 6815
subst 6806 6086 6049 6124 6816
+ 6025 5781
refl 6818
law 6819
subst 6805 6025 6049 6817 6820
subst 6041 6682 6443 6803 6821
subst 6041 6443 6052 6681 6822
subst 6041 6052 6018 6442 6823
subst 6033 5781 17 6039 6824
subst 6023 6025 567 6029 6825
mp 6019 6020 6826
intro 6827
mp 6016 1522 6828
intro 6829
gen 6830
mp 6010 1522 6831
intro 6832
dne 6833
mp 6007 1522 6834
intro 6835
gen 6836
mp 317 6002 6837
intro 6838
dne 6839
mp 984 5996 6840
intro 6841
intro 6842
intro 6843
gen 6844
gen 6845
gen 6846
gen 6847
gen 6848
mp 994 5989 6849
intro 6850
* 127 112
+ 6852 17
* 1094 6853
+ 112 6854
= 6855 1
* 5 112
* 1 6857
* 17 112
* 1 6859
* 112 112
* 17 6861
* 1 6862
+ 17 6859
+ 5 6864
+ 6863 6865
+ 6860 6866
+ 6858 6867
+ 64 6868
* 5 6853
+ 6870 112
* 6871 223
+ 6872 17
= 1 6873
= 6873 1
+ 6863 6864
+ 6860 6876
+ 6858 6877
+ 64 6878
+ 6879 5
* 5 17
* 17 127
* 5 6882
* 112 127
* 5 6884
* 127 127
* 112 6886
* 5 6887
+ 112 6884
+ 6888 6889
+ 6885 6890
+ 6883 6891
+ 6881 6892
+ 6893 17
= 6894 1
+ 6878 5
+ 64 6896
+ 6892 17
+ 6881 6898
+ 6881 1
= 6899 6900
= 6898 1
+ 6877 5
+ 6858 6903
+ 6891 17
+ 6883 6905
+ 6883 1
= 6906 6907
= 6905 1
+ 6876 5
+ 6860 6910
+ 6890 17
+ 6885 6912
+ 6885 1
= 6913 6914
= 6912 1
+ 6864 5
+ 6863 6917
+ 6889 17
+ 6888 6919
+ 6888 1
= 6920 6921
= 6919 1
+ 5 6859
+ 17 6924
+ 112 25
+ 17 113
= 6926 6927
all 6643
spec 34 17 1522
spec 6929 5 6930
spec 6928 6859 6931
+ 6859 5
+ 17 6933
+ 6884 17
+ 112 6935
= 6936 113
+ 6884 1
+ 1 6884
= 6938 6939
spec 15 6859 1522
spec 6940 5 6941
refl 6934
law 6943
subst 6937 6933 6924 6942 6944
+ 6889 1
+ 112 6938
= 6946 6947
+ 4373 1
= 6949 6641
all 6950
spec 23 17 1522
spec 6951 6859 6952
spec 6948 5 6953
subst 6923 6934 6925 6945 6954
subst 6923 6925 6865 6932 6955
refl 6918
law 6957
subst 6922 6917 6865 6956 6958
+ 6890 1
+ 6888 6946
= 6960 6961
* 225 225
* 127 6963
* 17 6964
+ 6965 5
+ 6966 1
+ 6965 8
= 6967 6968
all 6969
spec 23 6863 1522
spec 6970 6864 6971
spec 6962 5 6972
subst 6916 6918 6866 6959 6973
refl 6911
law 6975
subst 6915 6910 6866 6974 6976
+ 6891 1
+ 6885 6960
= 6978 6979
* 17 6042
+ 6981 5
+ 6982 1
+ 6981 8
= 6983 6984
all 6985
spec 23 6860 1522
spec 6986 6876 6987
spec 6980 5 6988
subst 6909 6911 6867 6977 6989
refl 6904
law 6991
subst 6908 6903 6867 6990 6992
+ 6892 1
+ 6883 6978
= 6994 6995
* 112 225
* 17 6997
+ 6998 5
+ 6999 1
+ 6998 8
= 7000 7001
all 7002
spec 23 6858 1522
spec 7003 6877 7004
spec 6996 5 7005
subst 6902 6904 6868 6993 7006
refl 6897
law 7008
subst 6901 6896 6868 7007 7009
+ 6893 1
+ 6881 6994
= 7011 7012
+ 6933 1
+ 6859 8
= 7014 7015
all 7016
spec 23 64 1522
spec 7017 6878 7018
spec 7013 5 7019
subst 6895 6897 6869 7010 7020
= 6873 42
= 6872 1
+ 6860 17
+ 64 7024
+ 51 112
* 7025 7026
+ 6885 112
+ 6881 7028
* 7029 6363
= 7030 1
+ 64 6858
+ 7032 6877
+ 6881 6883
+ 7034 1
+ 6881 6907
= 7035 7036
spec 7017 6858 7018
spec 7037 6877 7038
* 64 7026
* 7024 7026
+ 7040 7041
* 6881 6363
* 7028 6363
+ 7043 7044
= 7045 1
+ 7032 7041
+ 7034 7044
= 7048 7035
= 7044 1
+ 6860 6863
+ 7051 6864
+ 6885 6888
+ 7053 1
+ 6885 6921
= 7054 7055
spec 6986 6863 6987
spec 7056 6864 7057
* 6860 7026
* 17 7026
+ 7059 7060
* 6885 6363
* 112 6363
+ 7062 7063
= 7064 1
+ 7051 7060
+ 7053 7063
= 7067 7054
= 7063 1
+ 6217 6859
* 112 51
+ 7071 6884
= 7072 6939
spec 53 17 1522
refl 7070
law 7075
subst 7073 6217 17 7074 7076
* 112 341
+ 7071 817
= 7078 7079
* 127 8
* 127 5
+ 7082 6728
= 7081 7083
all 7084
spec 74 17 1522
spec 7085 51 7086
spec 7080 112 7087
subst 7069 7070 6864 7077 7088
refl 7066
law 7090
subst 7068 7060 6864 7089 7091
+ 1 7063
= 7064 7093
= 7062 1
* 6860 51
* 6860 112
+ 7096 7097
* 6885 51
* 6885 127
+ 7099 7100
= 7101 1
+ 6860 7097
+ 6885 7100
= 7104 6914
= 7100 1
* 6859 112
* 1 7107
* 6884 127
* 5 7109
= 7110 59
* 6884 1
* 112 6728
= 7112 7113
* 7082 1
* 127 59
= 7115 7116
all 7117
spec 86 17 1522
spec 7118 112 7119
spec 7114 112 7120
refl 7108
law 7122
subst 7111 7107 6862 7121 7123
* 6885 1
* 5 7112
= 7125 7126
spec 85 6859 6725
spec 7127 112 7128
subst 7106 7108 6863 7124 7129
refl 7103
law 7131
subst 7105 7097 6863 7130 7132
+ 1 7100
= 7101 7134
spec 53 6860 1522
refl 7098
law 7137
subst 7135 7096 6860 7136 7138
subst 7102 7103 7051 7133 7139
* 6885 341
+ 7099 7125
= 7141 7142
* 6981 8
* 6981 5
* 6981 1
+ 7145 7146
= 7144 7147
all 7148
spec 74 6860 1522
spec 7149 51 7150
spec 7143 112 7151
subst 7095 7098 7051 7140 7152
refl 7061
law 7154
subst 7094 7059 7051 7153 7155
subst 7065 7066 7052 7092 7156
* 7028 1
+ 7125 817
= 7158 7159
* 6982 1
+ 7146 59
= 7161 7162
all 7163
spec 80 6860 1522
spec 7164 17 7165
spec 7160 7026 7166
subst 7050 7061 7052 7157 7167
subst 7050 7052 6877 7058 7168
refl 7047
law 7170
subst 7049 7041 6877 7169 7171
+ 1 7044
= 7045 7173
= 7043 1
* 64 51
* 64 112
+ 7176 7177
* 6881 51
* 6881 127
+ 7179 7180
= 7181 1
+ 64 7177
+ 6881 7180
= 7184 6900
* 6881 1
* 5 70
= 7186 7187
spec 85 5 6725
spec 7188 112 7189
refl 7183
law 7191
subst 7185 7177 6858 7190 7192
+ 1 7180
= 7181 7194
spec 53 64 1522
refl 7178
law 7197
subst 7195 7176 64 7196 7198
subst 7182 7183 7032 7193 7199
* 6881 341
+ 7179 7186
= 7201 7202
* 6859 8
* 6859 5
* 6859 1
+ 7205 7206
= 7204 7207
all 7208
spec 74 64 1522
spec 7209 51 7210
spec 7203 112 7211
subst 7175 7178 7032 7200 7212
refl 7042
law 7214
subst 7174 7040 7032 7213 7215
subst 7046 7047 7033 7172 7216
* 7029 1
+ 7186 7158
= 7218 7219
* 6933 1
+ 7206 59
= 7221 7222
all 7223
spec 80 64 1522
spec 7224 7024 7225
spec 7220 7026 7226
subst 7031 7042 7033 7217 7227
subst 7031 7033 6879 7039 7228
* 7025 246
* 7029 223
= 7231 7218
= 223 1
+ 112 51
spec 6621 51 6622
= 1 6395
= 6395 1
+ 112 0
s 7238
= 6403 193
add0 112
law 7241
refl 7239
law 7243
subst 7240 7238 112 7242 7244
addS 112 0
law 7246
subst 7237 7239 246 7245 7247
refl 7234
law 7249
subst 7236 7234 246 7248 7250
subst 7233 7234 7026 7235 7251
refl 7230
law 7253
subst 7232 246 7026 7252 7254
* 1 223
= 6872 7256
= 6871 1
+ 64 6860
+ 7259 17
+ 6881 6885
+ 7261 1
+ 6881 6914
= 7262 7263
spec 7017 6860 7018
spec 7264 17 7265
= 6871 2600
= 6870 1
* 1 6924
* 5 25
+ 6881 59
= 7270 7271
spec 73 5 6268
spec 7272 6859 7273
= 6870 59
= 6853 1
= 6853 42
= 6728 6720
spec 66 112 1522
spec 7278 17 7279
refl 963
law 7281
subst 7277 873 6859 7280 7282
subst 7276 6933 6924 6942 7283
refl 966
law 7285
subst 7275 963 6924 7284 7286
subst 7268 7269 7259 7274 7287
refl 967
law 7289
subst 7267 966 7259 7288 7290
subst 7258 7260 7025 7266 7291
refl 968
law 7293
subst 7257 967 7025 7292 7294
subst 7023 7230 7027 7255 7295
subst 7023 7027 6879 7229 7296
refl 969
law 7298
subst 7022 968 6879 7297 7299
subst 6875 6880 6869 7021 7300
subst 6874 969 6869 7301 7299
+ 6863 6924
+ 6860 7303
+ 6858 7304
+ 64 7305
+ 17 7306
+ 17 6884
+ 6888 7308
+ 6885 7309
+ 6883 7310
+ 6881 7311
+ 112 7312
= 7313 1
+ 17 7305
+ 64 7315
+ 112 7311
+ 6881 7317
= 7318 6900
= 7317 1
+ 17 7304
+ 6858 7321
+ 112 7310
+ 6883 7323
= 7324 6907
= 7323 1
+ 17 7303
+ 6860 7327
+ 112 7309
+ 6885 7329
= 7330 6914
= 7329 1
+ 6863 6925
+ 112 7308
+ 6888 7334
= 7335 6921
refl 7333
law 7337
subst 7336 6925 6865 6932 7338
+ 112 6921
+ 6888 113
= 7340 7341
spec 6929 6863 6930
spec 7342 6924 7343
subst 7332 7333 6866 7339 7344
refl 7328
law 7346
subst 7331 7327 6866 7345 7347
+ 112 6914
+ 6885 113
= 7349 7350
spec 6929 6860 6930
spec 7351 7303 7352
subst 7326 7328 6867 7348 7353
refl 7322
law 7355
subst 7325 7321 6867 7354 7356
+ 112 6907
+ 6883 113
= 7358 7359
spec 6929 6858 6930
spec 7360 7304 7361
subst 7320 7322 6868 7357 7362
refl 7316
law 7364
subst 7319 7315 6868 7363 7365
+ 112 6900
+ 6881 113
= 7367 7368
spec 6929 64 6930
spec 7369 7305 7370
subst 7314 7316 6869 7366 7371
= 6855 113
= 6854 1
* 1 112
+ 1 7375
+ 51 7376
* 7377 6924
* 5 127
+ 5 7379
+ 51 7380
* 7381 7308
= 7382 1
+ 6858 7051
+ 64 7384
+ 6924 7385
+ 6883 7053
+ 6881 7387
+ 7308 7388
= 7389 1
+ 6863 6859
+ 6860 7391
+ 6858 7392
+ 64 7393
+ 5 7394
+ 6888 6884
+ 6885 7396
+ 6883 7397
+ 6881 7398
+ 17 7399
= 7400 1
+ 5 7393
+ 64 7402
+ 17 7398
+ 6881 7404
= 7405 6900
= 7404 1
+ 5 7392
+ 6858 7408
+ 17 7397
+ 6883 7410
= 7411 6907
= 7410 1
+ 5 7391
+ 6860 7414
+ 17 7396
+ 6885 7416
= 7417 6914
+ 17 6921
+ 6888 25
= 7419 7420
spec 6474 6863 6475
spec 7421 6859 7422
refl 7415
law 7424
subst 7418 7414 7303 7423 7425
+ 17 6914
+ 6885 25
= 7427 7428
spec 6474 6860 6475
spec 7429 7391 7430
subst 7413 7415 7304 7426 7431
refl 7409
law 7433
subst 7412 7408 7304 7432 7434
+ 17 6907
+ 6883 25
= 7436 7437
spec 6474 6858 6475
spec 7438 7392 7439
subst 7407 7409 7305 7435 7440
refl 7403
law 7442
subst 7406 7402 7305 7441 7443
+ 17 6900
+ 6881 25
= 7445 7446
spec 6474 64 6475
spec 7447 7393 7448
subst 7401 7403 7306 7444 7449
+ 6859 7385
+ 5 7451
+ 6884 7388
+ 17 7453
= 7454 25
= 7453 1
+ 6859 7384
+ 64 7457
+ 6884 7387
+ 6881 7459
= 7460 6900
= 7459 1
+ 6859 7051
+ 6858 7463
+ 6884 7053
+ 6883 7465
= 7466 6907
= 7465 1
+ 6859 6863
+ 6860 7469
+ 6884 6888
+ 6885 7471
= 7472 6914
spec 6940 6863 6941
refl 7470
law 7475
subst 7473 7469 7391 7474 7476
+ 6884 6914
+ 6885 6938
= 7478 7479
+ 6042 8
+ 6042 1
+ 5 7482
= 7481 7483
all 7484
spec 34 6859 1522
spec 7485 6860 7486
spec 7480 6863 7487
subst 7468 7470 7392 7477 7488
refl 7464
law 7490
subst 7467 7463 7392 7489 7491
+ 6884 6907
+ 6883 6938
= 7493 7494
spec 7485 6858 7486
spec 7495 7051 7496
subst 7462 7464 7393 7492 7497
refl 7458
law 7499
subst 7461 7457 7393 7498 7500
+ 6884 6900
+ 6881 6938
= 7502 7503
spec 7485 64 7486
spec 7504 7384 7505
subst 7456 7458 7394 7501 7506
refl 7452
law 7508
subst 7455 7451 7394 7507 7509
+ 7308 1
+ 17 6938
= 7511 7512
spec 6120 6859 6121
spec 7513 7385 7514
subst 7390 7452 7395 7510 7515
subst 7390 7395 7306 7450 7516
* 51 6924
* 7376 6924
+ 7518 7519
* 51 7308
* 7380 7308
+ 7521 7522
= 7523 1
+ 6924 7519
+ 7308 7522
= 7526 7511
= 7522 1
+ 6858 6863
+ 7259 7529
+ 6883 6888
+ 7261 7531
= 7532 1
+ 6860 7529
+ 64 7534
+ 6885 7531
+ 6881 7536
= 7537 6900
+ 6885 6907
+ 6883 6914
= 7539 7540
+ 6981 1
+ 5 7542
= 6984 7543
all 7544
spec 34 6860 1522
spec 7545 6858 7546
spec 7541 6863 7547
refl 7535
law 7549
subst 7538 7534 7384 7548 7550
spec 7264 7529 7265
subst 7533 7535 7385 7551 7552
* 7375 6924
+ 7269 7554
* 5 7308
* 7379 7308
+ 7556 7557
= 7558 1
+ 7259 7554
+ 7261 7557
= 7561 7262
= 7557 1
* 7375 5
* 7375 6859
+ 7564 7565
* 7379 17
* 7379 6884
+ 7567 7568
= 7569 1
+ 6858 7565
+ 6883 7568
= 7572 6907
= 7568 1
* 112 6859
* 1 7575
* 127 6884
* 5 7577
= 7578 59
= 7577 1
* 873 112
* 6852 127
= 7582 6720
refl 7581
law 7584
subst 7583 873 6859 7280 7585
= 1 7582
* 6852 1
* 127 817
= 7588 7589
all 6742
spec 86 112 1522
spec 7591 17 7592
spec 7590 112 7593
subst 7587 7581 7575 7594 7585
subst 7580 7581 7107 7586 7595
subst 7580 7107 6862 7121 7596
refl 7576
law 7598
subst 7579 7575 6862 7597 7599
* 7379 1
* 5 6728
= 7601 7602
spec 85 112 6725
spec 7603 6859 7604
subst 7574 7576 6863 7600 7605
refl 7571
law 7607
subst 7573 7565 6863 7606 7608
+ 1 7568
= 7569 7610
= 7567 1
* 1 148
* 5 146
= 7614 59
spec 7278 5 7279
refl 7613
law 7617
subst 7615 148 6857 7616 7618
spec 7603 5 7604
subst 7612 7613 6858 7619 7620
refl 7566
law 7622
subst 7611 7564 6858 7621 7623
subst 7570 7571 7529 7609 7624
* 7379 25
+ 7567 7601
= 7626 7627
* 17 225
* 7629 8
* 7629 5
* 7629 1
+ 7631 7632
= 7630 7633
all 7634
spec 74 7375 1522
spec 7635 5 7636
spec 7628 6859 7637
subst 7563 7566 7529 7625 7638
refl 7560
law 7640
subst 7562 7554 7529 7639 7641
+ 1 7557
= 7558 7643
refl 7555
law 7645
subst 7644 7269 7259 7274 7646
subst 7559 7560 7530 7642 7647
* 7380 1
+ 59 7601
= 7649 7650
spec 79 7375 6294
spec 7651 6924 7652
subst 7528 7555 7530 7648 7653
subst 7528 7530 7385 7553 7654
refl 7525
law 7656
subst 7527 7519 7385 7655 7657
+ 1 7522
= 7523 7659
= 7521 1
* 51 6859
+ 342 7662
* 51 6884
+ 2257 7664
= 7665 1
+ 5 7662
+ 17 7664
= 7668 25
spec 56 6859 1522
refl 7667
law 7671
subst 7669 7662 6859 7670 7672
+ 1 7664
= 7665 7674
spec 56 5 1522
refl 7663
law 7677
subst 7675 342 5 7676 7678
subst 7666 7667 6924 7673 7679
* 51 25
+ 2257 55
= 7681 7682
* 51 8
+ 342 55
= 7684 7685
all 7686
spec 74 51 1522
spec 7687 5 7688
spec 7683 6859 7689
subst 7661 7663 6924 7680 7690
refl 7520
law 7692
subst 7660 7518 6924 7691 7693
subst 7524 7525 7386 7658 7694
* 7381 1
+ 55 7649
= 7696 7697
spec 6386 7376 6387
spec 7698 6924 7699
subst 7383 7520 7386 7695 7700
subst 7383 7386 7306 7517 7701
* 7377 963
* 7381 6853
= 7704 7696
refl 7703
law 7706
subst 7705 963 6924 7284 7707
* 1 6853
= 6854 7709
= 1094 1
+ 7376 51
+ 7380 51
= 7713 1
+ 51 7375
+ 1 7715
+ 5 341
+ 51 8
= 7717 7718
spec 34 1 1522
spec 33 51 7720
spec 7719 7375 7721
+ 7375 51
+ 1 7723
+ 7379 51
+ 5 7725
= 7726 8
+ 7379 1
+ 1 7379
= 7728 7729
spec 15 7375 1522
spec 7730 51 7731
refl 7724
law 7733
subst 7727 7723 7715 7732 7734
+ 7380 1
+ 5 7728
= 7736 7737
spec 22 7375 6163
spec 7738 51 7739
subst 7714 7724 7716 7735 7740
subst 7714 7716 7377 7722 7741
s 7376
= 1 7713
+ 7376 0
s 7745
+ 7380 0
s 7747
= 7748 193
add0 7376
law 7750
refl 7746
law 7752
subst 7749 7745 7376 7751 7753
addS 7376 0
law 7755
subst 7714 7746 7743 7754 7756
refl 7712
law 7758
subst 7744 7712 7743 7757 7759
= 1094 193
= 231 1
* 7026 1
* 6363 5
= 7764 1
+ 55 817
+ 342 7082
= 7767 1
+ 1 817
+ 5 7082
= 7770 8
spec 7278 1 7279
refl 7769
law 7773
subst 7771 817 7375 7772 7774
+ 1 7082
= 7767 7776
refl 7766
law 7778
subst 7777 55 1 6787 7779
subst 7768 7769 7376 7775 7780
* 6363 1
+ 55 6728
= 7782 7783
spec 6386 112 6387
spec 7784 1 7785
subst 7765 7766 7376 7781 7786
= 231 64
refl 251
law 7789
subst 7788 246 7026 7252 7790
subst 7762 7763 7376 7787 7791
refl 962
law 7793
subst 7761 251 7376 7792 7794
subst 7711 7743 7712 7760 7795
subst 7711 7712 7377 7742 7796
refl 964
law 7798
subst 7710 962 7377 7797 7799
subst 7374 7703 7378 7708 7800
subst 7374 7378 7306 7702 7801
refl 965
law 7803
subst 7373 964 7306 7802 7804
subst 6856 7307 6869 7372 7805
subst 6856 6869 969 7302 7806
gen 7807
gen 7808
gen 7809
gen 7810
mp 974 6851 7811
intro 7812
imp 943 5554
all 7814
imp 7815 89
all 7816
imp 7817 89
imp 204 7818
all 7819
spec 7819 1 1522
spec 92 1 1522
mp 92 7821 7822
intro 7823
imp 263 5554
all 7825
imp 7826 89
all 7827
imp 7828 89
imp 219 7829
imp 7819 7830
all 7831
= 7 0
imp 7833 89
all 7834
imp 7835 89
imp 7836 952
all 7837
imp 7838 89
all 7839
imp 7840 89
imp 97 7841
ind 7819
* 6 112
s 7844
* 7845 1
* 279 0
s 7847
= 7846 7848
imp 7849 89
all 7850
imp 7851 89
imp 7836 7852
all 7853
spec 7839 0 1522
spec 181 1 1522
imp 97 186
imp 4796 7857
= 419 17
imp 7859 89
all 7860
imp 7861 89
imp 108 4836
imp 7862 7863
all 7864
spec 125 193 1522
spec 7865 0 7866
spec 7858 1 7867
mp 7836 7868 1522
spec 97 1 1522
mp 97 7869 7870
mp 180 7856 7871
intro 7872
dne 7873
intro 7874
gen 7875
mp 7854 7855 7876
intro 7877
intro 7878
mp 7842 7843 7879
spec 5488 5 5489
mp 102 7881 5491
mp 219 7882 1522
mp 204 1522 7883
= 7 223
imp 7885 89
all 7886
imp 7887 89
* 4945 17
s 7889
= 5564 7890
imp 7891 89
all 7892
imp 7893 89
imp 7888 7894
all 7895
imp 7896 89
all 7897
imp 7898 89
* 904 5
= 7900 5782
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
all 7905
= 113 112
imp 7907 89
all 7908
imp 7909 89
* 1018 5
= 7911 5794
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 5547 7918
imp 5720 7919
imp 4943 7920
imp 4936 7921
imp 4453 4993
imp 808 7923
all 7924
* 1113 5
s 5820
= 7926 7927
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 219 7934
imp 5074 7935
imp 7925 7936
imp 4989 7937
all 7938
= 341 515
imp 7940 89
all 7941
imp 7942 89
= 59 655
imp 7944 89
all 7945
imp 7946 89
imp 888 7947
imp 808 7948
all 7949
* 1145 5
* 2457 1
s 7952
= 7951 7953
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 219 7960
imp 899 7961
imp 7950 7962
imp 7943 7963
all 7964
all 7965
spec 920 112 1522
spec 7966 17 7967
spec 7939 17 7968
spec 7922 5 7969
mp 884 7970 1522
mp 895 7971 1522
spec 92 17 1522
mp 7910 7972 7973
mp 1166 7974 1522
= 7 226
imp 7976 89
all 7977
imp 7978 89
* 5925 17
s 7980
= 5957 7981
imp 7982 89
all 7983
imp 7984 89
imp 7979 7985
all 7986
imp 7987 89
all 7988
imp 7989 89
= 7 568
imp 7991 89
all 7992
imp 7993 89
* 5234 1
* 5268 17
s 7996
= 7995 7997
imp 7998 89
all 7999
imp 8000 89
imp 7994 8001
all 8002
imp 8003 89
all 8004
imp 8005 89
* 127 7981
+ 8007 17
* 5925 8008
s 8009
= 5957 8010
imp 8011 89
all 8012
imp 8013 89
imp 7979 8014
all 8015
* 17 5782
+ 8017 1
spec 8004 8018 1522
* 1145 1
= 8020 5
imp 8021 89
all 8022
imp 8023 89
s 6034
* 5618 8025
* 112 8025
+ 8027 5
* 4945 8028
s 8029
= 1 8010
* 5925 1
s 8032
* 127 8033
+ 8034 1
* 5925 8035
s 8036
* 5927 8033
= 8037 8038
* 5268 1
s 8040
* 5 8041
+ 8042 1
* 5268 8043
s 8044
* 5268 5
s 8046
* 8047 8041
= 8045 8048
all 8049
spec 931 4945 1522
spec 8050 112 8051
spec 8039 5 8052
refl 8030
law 8054
subst 8031 8030 8026 8053 8055
= 1 127
imp 8057 89
* 5927 7981
= 5957 8059
imp 8060 89
all 8061
imp 8062 89
* 5268 225
s 8064
= 8020 8065
imp 8066 89
all 8067
imp 8068 89
* 8065 5
= 8020 8070
imp 8071 89
all 8072
imp 8073 89
imp 8069 8074
= 5877 17
imp 8076 89
all 8077
imp 8078 89
= 5877 69
imp 8080 89
all 8081
imp 8082 89
imp 8079 8083
all 8084
* 193 567
s 8086
spec 828 8087 1522
spec 8085 5618 8088
spec 8075 8025 8089
= 7 225
imp 8091 89
all 8092
imp 8093 89
= 7995 8065
imp 8095 89
all 8096
imp 8097 89
imp 5954 8098
spec 8099 1 1522
spec 210 1 1522
spec 209 127 8101
spec 831 1 1522
spec 830 127 8103
mp 7979 8104 1522
mp 4299 8102 8105
mp 8058 8106 1522
mp 8094 8100 8107
mp 5961 8090 8108
mp 8063 1522 8109
intro 8110
* 5268 112
s 8112
* 8065 8113
= 7995 8114
imp 8115 89
all 8116
imp 8117 89
= 1 5
refl 1
law 8120
subst 8119 1 127 1522 8121
* 568 655
s 8123
* 8124 1
= 8125 5
imp 8126 89
all 8127
imp 8128 89
* 8025 5618
= 1 8059
* 5927 1
* 1 5927
= 8132 8133
spec 66 5618 1522
spec 8134 8025 8135
refl 8026
law 8137
subst 8131 8026 8130 8136 8138
* 2408 1
= 8140 7981
imp 8141 89
all 8142
imp 8143 89
= 8125 8113
imp 8145 89
all 8146
imp 8147 89
* 8113 5
= 8125 8149
imp 8150 89
all 8151
imp 8152 89
imp 8148 8153
* 516 558
s 8155
* 8156 1
= 8157 17
imp 8158 89
all 8159
imp 8160 89
= 8157 69
imp 8162 89
all 8163
imp 8164 89
imp 8161 8165
all 8166
spec 828 2353 1522
spec 8167 8025 8168
spec 8154 5618 8169
* 2353 17
= 8171 8025
spec 8142 17 1522
mp 8172 8173 1522
intro 8174
mp 8144 8170 8175
subst 8129 8130 8026 8139 8176
subst 8118 127 1 8122 8177
mp 8063 1522 8178
intro 8179
mp 8058 8111 8180
intro 8181
dne 8182
subst 8024 8026 8030 8056 8183
intro 8184
gen 8185
mp 8016 8019 8186
intro 8187
mp 8006 1522 8188
intro 8189
gen 8190
mp 7903 1522 8191
intro 8192
dne 8193
mp 7990 1522 8194
intro 8195
gen 8196
mp 7906 7975 8197
intro 8198
dne 8199
mp 7899 1522 8200
intro 8201
gen 8202
mp 7817 7884 8203
intro 8204
dne 8205
intro 8206
intro 8207
gen 8208
mp 7832 7880 8209
mp 7820 7824 8210
intro 8211
intro 8212
gen 8213
gen 8214
mp 961 7813 8215
intro 8216
s 148
* 17 8218
+ 8219 5
* 112 8220
s 8221
= 8222 1
* 17 17
* 5 8224
* 1 8225
* 1 17
+ 8227 6881
+ 8226 8228
+ 51 8229
s 873
* 8231 8218
= 1 8232
= 8232 1
+ 51 6881
+ 51 8227
* 8235 8236
+ 51 6859
+ 51 6857
* 8238 8239
= 8240 1
+ 8226 6881
+ 8236 8242
* 5 6862
+ 8244 6859
+ 8239 8245
= 8246 1
+ 8227 8242
+ 51 8248
+ 6857 8245
+ 51 8250
= 8251 341
+ 8244 1
+ 6857 8253
+ 6857 1
+ 8244 8255
= 8254 8256
+ 6882 8
+ 6882 1
+ 5 8259
= 8258 8260
all 8261
spec 34 8227 1522
spec 8262 8226 8263
spec 8257 6881 8264
refl 8249
law 8266
subst 8252 8248 8229 8265 8267
+ 8239 1
+ 51 8255
= 8269 8270
+ 6382 1
= 8272 7718
all 8273
spec 23 51 1522
spec 8274 8227 8275
spec 8271 8242 8276
subst 8247 8249 8230 8268 8277
* 51 8236
* 6881 8236
+ 8279 8280
* 51 8239
* 6859 8239
+ 8282 8283
= 8284 1
+ 8236 8280
+ 8239 8283
= 8287 8269
= 8283 1
+ 6881 8226
+ 6859 1
+ 1 6859
= 8291 8292
spec 15 6881 1522
spec 8293 8226 8294
* 6881 8227
+ 7179 8296
* 6859 51
* 6859 6857
+ 8298 8299
= 8300 1
+ 6881 8296
+ 6859 8299
= 8303 8291
= 8299 1
* 1 8224
* 5 8306
* 5 6861
* 17 8308
= 8309 1
* 64 8224
spec 7188 8224 7189
* 59 8224
* 69 6861
* 1 6861
= 8314 8315
= 70 8227
spec 66 5 1522
spec 8317 1 8318
refl 8313
law 8320
subst 8316 59 64 8319 8321
= 1 8314
* 148 1
* 112 59
= 8324 8325
all 8326
spec 86 5 1522
spec 8327 1 8328
spec 84 8224 8329
subst 8323 8313 8307 8330 8321
subst 8310 8313 8311 8322 8331
subst 8310 8311 8226 8312 8332
* 17 8227
* 5 8334
* 112 6857
* 17 8336
= 8337 70
= 8336 1
* 8227 17
* 6857 1
* 5 817
= 8341 8342
spec 85 17 6725
spec 8343 17 8344
* 70 17
* 148 112
= 8347 7375
= 817 7375
spec 66 17 1522
spec 8349 1 8350
refl 8346
law 8352
subst 8348 70 8227 8351 8353
= 1 8347
spec 7118 1 7119
spec 8326 17 8356
subst 8355 8346 8334 8357 8353
subst 8339 8346 8340 8354 8358
subst 8339 8340 8306 8345 8359
refl 8335
law 8361
subst 8338 8334 8306 8360 8362
* 17 817
= 7206 8364
spec 8327 17 8328
spec 8365 8227 8366
subst 8305 8335 8307 8363 8367
subst 8305 8307 8226 8333 8368
refl 8302
law 8370
subst 8304 8296 8226 8369 8371
+ 1 8299
= 8300 8373
spec 53 6881 1522
refl 8297
law 8376
subst 8374 7179 6881 8375 8377
subst 8301 8302 8290 8372 8378
* 6859 341
+ 8298 7206
= 8380 8381
* 6884 8
* 6884 5
+ 8384 7112
= 8383 8385
all 8386
spec 74 6881 1522
spec 8387 51 8388
spec 8382 8227 8389
subst 8289 8297 8290 8379 8390
subst 8289 8290 8242 8295 8391
refl 8286
law 8393
subst 8288 8280 8242 8392 8394
+ 1 8283
= 8284 8396
= 8282 1
* 51 51
* 51 8227
+ 8399 8400
* 51 6857
+ 8399 8402
= 8403 1
+ 51 8400
+ 51 8402
= 8406 341
spec 56 8227 1522
refl 8405
law 8409
subst 8407 8400 8227 8408 8410
+ 1 8402
= 8403 8412
spec 56 51 1522
refl 8401
law 8415
subst 8413 8399 51 8414 8416
subst 8404 8405 8236 8411 8417
* 51 341
+ 8399 55
= 8419 8420
spec 7687 51 7688
spec 8421 8227 8422
subst 8398 8401 8236 8418 8423
refl 8281
law 8425
subst 8397 8279 8236 8424 8426
subst 8285 8286 8243 8395 8427
* 8238 1
+ 55 7206
= 8429 8430
spec 6386 6881 6387
spec 8431 8236 8432
subst 8241 8281 8243 8428 8433
subst 8241 8243 8230 8278 8434
* 8235 922
* 8238 8218
= 8437 8429
= 8218 1
+ 8227 51
+ 1 6857
= 8255 8441
spec 15 8227 1522
spec 8442 51 8443
s 8227
+ 6857 51
= 1 8446
= 8446 1
+ 8227 0
s 8449
+ 6857 0
s 8451
= 8452 193
add0 8227
law 8454
refl 8450
law 8456
subst 8453 8449 8227 8455 8457
addS 8227 0
law 8459
subst 8448 8450 8445 8458 8460
refl 8440
law 8462
subst 8447 8440 8445 8461 8463
= 8218 193
refl 922
law 8466
subst 8465 70 8227 8351 8467
subst 8439 8445 8440 8464 8468
subst 8439 8440 8236 8444 8469
refl 8436
law 8471
subst 8438 922 8236 8470 8472
* 1 8218
= 8232 8474
= 8231 1
+ 6881 51
spec 8293 51 8294
s 6881
+ 6859 51
= 1 8480
= 8480 1
+ 6881 0
s 8483
+ 6859 0
s 8485
= 8486 193
add0 6881
law 8488
refl 8484
law 8490
subst 8487 8483 6881 8489 8491
addS 6881 0
law 8493
subst 8482 8484 8479 8492 8494
refl 8477
law 8496
subst 8481 8477 8479 8495 8497
= 8231 193
spec 8349 5 8350
refl 927
law 8501
subst 8499 69 6881 8500 8502
subst 8476 8479 8477 8498 8503
subst 8476 8477 8235 8478 8504
refl 928
law 8506
subst 8475 927 8235 8505 8507
subst 8234 8436 8237 8473 8508
subst 8234 8237 8230 8435 8509
subst 8233 928 8230 8510 8507
+ 8229 51
+ 6857 6859
+ 8244 8513
+ 8514 51
= 8515 1
+ 51 8228
+ 8226 8517
+ 8244 341
+ 51 8253
= 8519 8520
* 17 6887
+ 8522 8
+ 8522 1
+ 5 8524
= 8523 8525
all 8526
spec 34 8226 1522
spec 8527 51 8528
spec 8521 8228 8529
+ 8228 51
+ 8226 8531
+ 8513 51
+ 8244 8533
= 8534 8253
= 8533 1
+ 8227 8235
+ 6857 341
= 8538 8270
spec 8262 51 8263
spec 8539 6881 8540
+ 8227 8477
+ 6857 8480
= 8543 8255
refl 8542
law 8545
subst 8544 8477 8235 8478 8546
+ 8513 1
+ 6857 8291
= 8548 8549
+ 6882 5
+ 8551 1
= 8552 8258
all 8553
spec 23 8227 1522
spec 8554 6881 8555
spec 8550 51 8556
subst 8536 8542 8537 8547 8557
subst 8536 8537 8517 8541 8558
refl 8532
law 8560
subst 8535 8531 8517 8559 8561
+ 8514 1
+ 8244 8548
= 8563 8564
+ 8522 5
+ 8566 1
= 8567 8523
all 8568
spec 23 8226 1522
spec 8569 8228 8570
spec 8565 51 8571
subst 8516 8532 8518 8562 8572
subst 8516 8518 8230 8530 8573
s 8229
= 1 8515
+ 8229 0
s 8577
+ 8514 0
s 8579
= 8580 193
add0 8229
law 8582
refl 8578
law 8584
subst 8581 8577 8229 8583 8585
addS 8229 0
law 8587
subst 8516 8578 8575 8586 8588
refl 8512
law 8590
subst 8576 8512 8575 8589 8591
= 8222 193
= 8221 1
* 1 6881
+ 8595 5
+ 1 8596
* 17 8597
* 5 6859
+ 8599 17
+ 5 8600
* 112 8601
= 8602 1
* 17 8596
+ 70 8604
* 112 8600
+ 148 8606
= 8607 1
+ 8227 8604
+ 6857 8606
= 8610 8255
= 8606 1
* 17 8595
+ 8613 69
* 112 8599
+ 8615 873
= 8616 1
+ 8226 69
+ 8244 873
= 8619 8253
refl 8618
law 8621
subst 8620 69 6881 8500 8622
+ 1 873
= 8616 8624
= 8615 1
* 17 6881
* 1 8627
* 5 7575
= 8629 59
= 7575 1
* 6881 17
spec 8365 17 8366
* 69 17
= 7581 7375
refl 8634
law 8636
subst 8635 69 6881 8500 8637
= 1 7581
* 873 1
* 112 70
= 8640 8641
spec 7118 5 7119
spec 8642 17 8643
subst 8639 8634 8627 8644 8637
subst 8631 8634 8632 8638 8645
subst 8631 8632 8225 8633 8646
refl 8628
law 8648
subst 8630 8627 8225 8647 8649
* 8227 6881
spec 8343 6881 8344
* 70 6881
* 148 6859
= 8654 6860
refl 8653
law 8656
subst 8655 70 8227 8351 8657
= 1 8654
spec 8326 6881 8356
subst 8659 8653 8613 8660 8657
subst 8626 8653 8651 8658 8661
subst 8626 8651 8628 8652 8662
subst 8626 8628 8226 8650 8663
refl 8614
law 8665
subst 8625 8613 8226 8664 8666
subst 8617 8618 8242 8623 8667
+ 8599 1
* 112 8669
+ 8615 817
= 8670 8671
spec 7085 8595 7086
spec 8672 5 8673
subst 8612 8614 8242 8668 8674
refl 8609
law 8676
subst 8611 8604 8242 8675 8677
+ 1 8606
= 8607 8679
refl 8605
law 8681
subst 8680 70 8227 8351 8682
subst 8608 8609 8248 8678 8683
spec 7085 1 7086
spec 6230 8596 8685
subst 8603 8605 8248 8684 8686
subst 8603 8248 8229 8265 8687
= 8221 817
= 8220 1
+ 8596 1
+ 8600 5
= 8692 1
+ 8595 13
+ 8599 8
+ 5 8669
= 8695 8696
* 17 6884
+ 8698 8
+ 8698 1
+ 5 8700
= 8699 8701
all 8702
spec 34 8595 1522
spec 8703 1 8704
spec 8697 5 8705
+ 8595 8
+ 8599 18
= 8708 8669
refl 8707
law 8710
subst 8709 8 13 6432 8711
+ 8600 1
+ 8599 25
= 8713 8714
+ 8698 5
+ 8716 1
= 8717 8699
all 8718
spec 23 8595 1522
spec 8719 5 8720
spec 8715 1 8721
subst 8693 8707 8694 8712 8722
subst 8693 8694 8597 8706 8723
= 8220 13
= 8219 1
* 5 8236
* 17 8239
= 8728 1
+ 5 8595
spec 5525 8595 5526
* 5 8227
+ 6214 8732
* 17 6857
+ 6217 8734
= 8735 1
+ 5 8732
+ 17 8734
= 8738 25
= 8734 1
* 64 17
spec 7188 17 7189
* 59 17
* 69 112
= 8744 7375
refl 8743
law 8746
subst 8745 59 64 8319 8747
= 1 8744
spec 84 17 8329
subst 8749 8743 8732 8750 8747
subst 8740 8743 8741 8748 8751
subst 8740 8741 8595 8742 8752
refl 8737
law 8754
subst 8739 8732 8595 8753 8755
+ 1 8734
= 8735 8757
refl 8733
law 8759
subst 8758 6214 5 6240 8760
subst 8736 8737 8730 8756 8761
spec 6247 8227 6248
subst 8729 8733 8730 8762 8763
subst 8729 8730 8596 8731 8764
= 8219 70
refl 923
law 8767
subst 8766 922 8236 8470 8768
subst 8726 8727 8596 8765 8769
refl 924
law 8771
subst 8725 923 8596 8770 8772
subst 8690 8691 8597 8724 8773
refl 925
law 8775
subst 8689 924 8597 8774 8776
subst 8594 8598 8229 8688 8777
refl 926
law 8779
subst 8593 925 8229 8778 8780
subst 8223 8575 8512 8592 8781
subst 8223 8512 8230 8574 8782
subst 8223 8230 928 8511 8783
gen 8784
gen 8785
gen 8786
mp 932 8217 8787
intro 8788
* 4609 5
* 2353 1
s 8791
= 8790 8792
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
= 58 225
imp 8800 89
all 8801
spec 4942 193 1522
spec 490 1 1522
mp 490 8803 8804
= 113 127
imp 8806 89
all 8807
imp 8808 89
imp 1064 186
imp 4758 8810
spec 7865 17 7866
spec 8811 112 8812
+ 193 5
= 8814 17
spec 941 5 1522
+ 6 17
= 8817 1
+ 51 13
+ 168 5
= 1 8820
= 8820 1
+ 51 17
+ 8823 5
= 8824 1
+ 51 18
= 8826 341
refl 7718
law 8828
subst 8827 8 13 6432 8829
+ 8823 1
+ 51 25
= 8831 8832
spec 8274 5 8275
spec 8833 1 8834
subst 8825 7718 8819 8830 8835
= 8820 13
= 168 1
+ 5 51
spec 5525 51 5526
+ 17 51
= 1 8841
= 8841 1
+ 5 0
s 8844
+ 17 0
s 8846
= 8847 193
add0 5
law 8849
refl 8845
law 8851
subst 8848 8844 5 8850 8852
addS 5 0
law 8854
subst 8843 8845 6 8853 8855
refl 8839
law 8857
subst 8842 8839 6 8856 8858
subst 8838 8839 6382 8840 8859
refl 7
law 8861
subst 8837 6 6382 8860 8862
subst 8822 8272 8819 8836 8863
subst 8821 7 8819 8864 8862
+ 341 5
spec 8274 1 8275
spec 8273 5 8867
= 8817 42
= 6 1
+ 1 51
spec 15 1 1522
spec 14 51 8872
= 1 8839
= 8839 1
+ 1 0
s 8876
= 8845 193
add0 1
law 8879
refl 8877
law 8881
subst 8878 8876 1 8880 8882
addS 1 0
law 8884
subst 8875 8877 193 8883 8885
refl 8871
law 8887
subst 8874 8871 193 8886 8888
subst 8870 8871 341 8873 8889
refl 8814
law 8891
subst 8869 193 341 8890 8892
subst 8818 8866 8819 8868 8893
subst 8818 8819 7 8865 8894
subst 8818 7 17 1522 8895
mp 8815 8816 8896
intro 8897
mp 943 8813 8898
mp 8809 8899 1522
mp 5547 8805 8900
* 5100 5
s 8140
= 8902 8903
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
all 8908
imp 8909 89
* 4609 1
* 4608 4608
* 4608 8912
s 8913
= 8911 8914
imp 8915 89
all 8916
= 341 4608
imp 8918 89
all 8919
imp 8920 89
spec 871 900 1522
= 341 231
imp 8923 89
all 8924
imp 8925 89
imp 808 8926
imp 5728 8927
spec 815 168 1522
spec 8928 225 8929
mp 5724 8930 5759
mp 4989 8931 1522
mp 8921 8922 8932
* 226 655
s 8934
* 8935 5
s 8125
= 8936 8937
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
* 223 17
* 223 5099
* 8945 8946
+ 8947 5
* 5100 8948
= 8949 8903
imp 8950 89
all 8951
imp 8952 89
* 246 5
* 246 4608
* 8954 8955
+ 8956 1
spec 8942 8957 1522
* 4609 8957
* 2353 8956
s 8960
= 8959 8961
spec 8951 8956 1522
= 8949 1
* 4609 8956
+ 8965 8911
* 5100 8947
+ 8967 8902
= 8968 1
+ 8965 8914
* 5099 5099
* 5099 8971
s 8972
+ 8967 8973
= 8974 1
* 1017 8956
s 8976
+ 8965 8977
* 3013 8947
s 8979
+ 8967 8980
= 8981 1
+ 4609 1017
* 8983 8956
s 8984
+ 5100 3013
* 8986 8947
s 8987
* 1 8947
s 8989
= 8988 8990
= 1 2408
= 2408 1
+ 246 168
* 8994 567
s 8995
+ 223 246
* 8997 515
s 8998
= 8999 1
+ 4608 1017
s 9001
= 1 8986
+ 5100 1
+ 5099 1
s 9005
= 9004 9006
spec 11 4608 1522
spec 9007 1017 9008
refl 8983
law 9010
subst 9003 8983 9002 9009 9011
= 8999 193
* 8997 1
+ 234 251
= 9014 9015
+ 226 5
* 9017 1
* 226 1
+ 9019 59
= 9018 9020
all 9021
spec 80 246 1522
spec 9022 168 9023
spec 9016 567 9024
refl 8996
law 9026
subst 9013 8995 9001 9025 9027
subst 9000 9002 8983 9012 9028
* 1 515
s 9030
= 2408 9031
+ 246 17
s 9033
= 1 8997
addS 246 17
law 9036
refl 8994
law 9038
subst 9035 8994 9034 9037 9039
= 226 193
+ 223 112
= 1 9042
refl 9033
law 9044
subst 9043 9033 127 1522 9045
refl 223
law 9047
subst 9041 127 9033 9046 9048
subst 6394 9034 8994 9040 9049
refl 2353
law 9051
subst 9032 223 8994 9050 9052
subst 8993 8996 8983 9029 9053
subst 8992 2353 8983 9054 9052
refl 8985
law 9056
subst 8991 8983 2353 9055 9057
+ 8965 8976
s 9059
+ 8967 8979
s 9061
= 9062 193
= 1 8987
* 8986 1
* 5100 1
* 3013 1
+ 9066 9067
= 9065 9068
+ 8935 5
* 9070 1
* 8935 1
+ 9072 59
= 9071 9073
all 9074
spec 80 4609 1522
spec 9075 1017 9076
spec 9069 8956 9077
refl 8984
law 9079
subst 9064 8984 9059 9078 9080
refl 9060
law 9082
subst 9063 9059 8984 9081 9083
addS 8965 8976
law 9085
subst 8982 9060 8985 9084 9086
subst 8982 8985 8961 9058 9087
+ 8967 193
= 8974 9089
= 1 8979
= 8979 1
* 168 8954
* 567 8955
* 9093 9094
* 515 8946
* 1 9096
= 9097 8972
* 246 8945
= 1 9099
= 9099 1
* 168 5
* 246 9102
* 246 17
* 223 9104
= 9105 234
refl 9103
law 9107
subst 9106 9102 567 1522 9108
+ 8599 6857
+ 6881 9110
+ 5 9111
= 1 9105
= 9105 1
+ 5 6881
* 7026 9115
* 6363 6864
= 9117 1
+ 9115 9110
+ 6864 1
+ 17 8291
= 9120 9121
spec 6120 6881 6121
spec 9122 9110 9123
* 51 9115
* 112 9115
+ 9125 9126
* 51 6864
* 127 6864
+ 9128 9129
= 9130 1
+ 9115 9126
+ 6864 9129
= 9133 9120
= 9129 1
+ 6857 8599
+ 1 6882
= 8259 9137
spec 15 6857 1522
spec 9138 8599 9139
* 112 6881
+ 148 9141
* 127 6859
+ 146 9143
= 9144 1
+ 6857 9141
+ 6882 9143
= 9147 8259
= 9143 1
* 5 873
* 17 6852
= 9151 70
refl 9150
law 9153
subst 9152 873 6859 7280 9154
* 6857 17
* 6882 1
* 17 6728
= 9157 9158
spec 8327 112 8328
spec 9159 17 9160
* 148 17
* 146 112
= 9163 7375
refl 9162
law 9165
subst 9164 148 6857 7616 9166
= 1 9163
* 146 1
* 127 70
= 9169 9170
spec 7591 5 7592
spec 9171 17 9172
subst 9168 9162 9141 9173 9166
subst 9149 9162 9156 9167 9174
subst 9149 9156 9150 9161 9175
subst 9149 9150 8599 9155 9176
refl 9146
law 9178
subst 9148 9141 8599 9177 9179
+ 1 9143
= 9144 9181
refl 9142
law 9183
subst 9182 148 6857 7616 9184
subst 9145 9146 9136 9180 9185
* 127 25
+ 146 6728
= 9187 9188
* 225 8
+ 6730 6379
= 9190 9191
all 9192
spec 74 112 1522
spec 9193 5 9194
spec 9189 6881 9195
subst 9135 9142 9136 9186 9196
subst 9135 9136 9110 9140 9197
refl 9132
law 9199
subst 9134 9126 9110 9198 9200
+ 1 9129
= 9130 9202
= 9128 1
* 51 6881
+ 342 9205
+ 2257 7662
= 9207 1
+ 5 9205
+ 17 7662
= 9210 25
spec 56 6881 1522
refl 9209
law 9213
subst 9211 9205 6881 9212 9214
+ 1 7662
= 9207 9216
refl 9206
law 9218
subst 9217 342 5 7676 9219
subst 9208 9209 9115 9215 9220
spec 7683 6881 7689
subst 9204 9206 9115 9221 9222
refl 9127
law 9224
subst 9203 9125 9115 9223 9225
subst 9131 9132 9119 9201 9226
spec 7784 9115 7785
subst 9118 9127 9119 9227 9228
subst 9118 9119 9112 9124 9229
* 7026 9102
* 6363 9104
= 9232 7782
= 9104 1
* 8823 5
* 7026 17
= 9236 1
+ 342 69
+ 2257 873
= 9239 1
+ 5 69
+ 17 873
= 9242 25
refl 9241
law 9244
subst 9243 69 6881 8500 9245
= 9239 8624
refl 9238
law 9248
subst 9247 342 5 7676 9249
subst 9240 9241 9115 9246 9250
= 7763 7766
spec 6386 17 6387
spec 9252 5 9253
subst 9237 9238 9115 9251 9254
= 9104 8227
= 246 1
spec 4569 51 4570
= 1 7234
= 7234 1
= 7239 193
add0 17
law 9262
refl 8847
law 9264
subst 9261 8846 17 9263 9265
addS 17 0
law 9267
subst 9260 8847 168 9266 9268
refl 8841
law 9270
subst 9259 8841 168 9269 9271
subst 9257 8841 8823 9258 9272
refl 9102
law 9274
subst 9256 168 8823 9273 9275
subst 9234 9235 9115 9255 9276
refl 9231
law 9278
subst 9233 9102 9115 9277 9279
* 1 9104
= 9105 9281
subst 9282 246 7026 7252 9108
subst 9114 9231 9116 9280 9283
subst 9114 9116 9112 9230 9284
subst 9113 9103 9112 9285 9108
+ 5 6857
* 8823 9287
+ 17 6882
* 7026 9289
= 9290 1
+ 6881 8599
+ 9287 9292
+ 6859 8698
+ 9289 9294
= 9295 1
+ 6857 9292
+ 5 9297
+ 6882 9294
+ 17 9299
= 9300 25
= 9299 1
+ 6881 9136
+ 6882 8698
+ 6859 9304
= 9305 8291
refl 9303
law 9307
subst 9306 9136 9110 9140 9308
+ 6882 8291
+ 6859 8259
= 9310 9311
+ 6997 8
+ 6997 1
+ 5 9314
= 9313 9315
all 9316
spec 34 6857 1522
spec 9317 6881 9318
spec 9312 8599 9319
subst 9302 9303 9111 9309 9320
refl 9298
law 9322
subst 9301 9297 9111 9321 9323
+ 9289 1
+ 17 8259
= 9325 9326
spec 6120 6857 6121
spec 9327 9292 9328
subst 9296 9298 9112 9324 9329
* 51 9287
* 17 9287
+ 9331 9332
* 51 9289
* 112 9289
+ 9334 9335
= 9336 1
+ 9287 9332
+ 9289 9335
= 9339 9325
= 9335 1
+ 69 8734
* 112 6882
+ 873 9343
= 9344 1
+ 6881 8734
+ 6859 9343
= 9347 8291
= 9343 1
* 6881 112
spec 8365 112 8366
* 873 127
= 9352 6720
refl 8744
law 9354
subst 9353 69 6881 8500 9355
= 1 9352
spec 8642 112 8643
subst 9357 8744 8734 9358 9355
subst 9349 8744 9350 9356 9359
subst 9349 9350 8599 9351 9360
refl 9346
law 9362
subst 9348 8734 8599 9361 9363
+ 1 9343
= 9344 9365
refl 9342
law 9367
subst 9366 69 6881 8500 9368
subst 9345 9346 9292 9364 9369
* 112 25
+ 873 817
= 9371 9372
spec 7085 5 7086
spec 9373 6857 9374
subst 9341 9342 9292 9370 9375
refl 9338
law 9377
subst 9340 9332 9292 9376 9378
+ 1 9335
= 9336 9380
= 9334 1
+ 342 8402
* 51 6882
+ 2257 9384
= 9385 1
+ 5 8402
+ 17 9384
= 9388 25
spec 56 6857 1522
refl 9387
law 9391
subst 9389 8402 6857 9390 9392
+ 1 9384
= 9385 9394
refl 9383
law 9396
subst 9395 342 5 7676 9397
subst 9386 9387 9287 9393 9398
spec 7683 6857 7689
subst 9382 9383 9287 9399 9400
refl 9333
law 9402
subst 9381 9331 9287 9401 9403
subst 9337 9338 9293 9379 9404
spec 9252 9287 9253
subst 9291 9333 9293 9405 9406
subst 9291 9293 9112 9330 9407
* 8823 8954
* 7026 8945
= 9410 7763
= 8945 1
* 7026 5
* 6363 17
= 9414 1
+ 342 148
+ 2257 146
= 9417 1
+ 5 148
+ 17 146
= 9420 25
refl 9419
law 9422
subst 9421 148 6857 7616 9423
+ 1 146
= 9417 9425
refl 9416
law 9427
subst 9426 342 5 7676 9428
subst 9418 9419 9287 9424 9429
spec 7784 5 7785
subst 9415 9416 9287 9430 9431
= 8945 8227
refl 8954
law 9434
subst 9433 246 7026 7252 9435
subst 9412 9413 9287 9432 9436
refl 9409
law 9438
subst 9411 8954 9287 9437 9439
* 1 8945
= 9099 9441
refl 9093
law 9443
subst 9442 168 8823 9273 9444
subst 9101 9409 9288 9440 9445
subst 9101 9288 9112 9408 9446
subst 9101 9112 9103 9286 9447
subst 9101 9103 4608 9109 9448
subst 9100 9093 4608 9449 9444
* 5099 1
= 9451 8972
= 1 9096
= 9096 1
* 567 246
* 9455 4608
* 515 223
* 9457 5099
* 1 5099
= 9458 9459
* 515 1
= 9461 9030
spec 66 567 1522
spec 9462 246 9463
refl 9456
law 9465
subst 9460 9455 4608 9464 9466
= 1 9458
* 9457 1
* 515 234
= 9469 9470
* 655 5
* 9472 1
* 655 59
= 9473 9474
all 9475
spec 86 567 1522
spec 9476 246 9477
spec 9471 4608 9478
subst 9468 9456 9094 9479 9466
subst 9454 9456 8912 9467 9480
refl 9094
law 9482
subst 9453 9094 8912 9481 9483
refl 8913
law 9485
subst 9452 8912 9094 9484 9486
subst 9098 4608 9093 9450 9487
* 8945 1
* 3013 9489
* 9099 9461
= 9490 9491
* 3032 59
* 655 1
* 231 9494
= 9493 9495
all 9496
* 2123 59
* 664 70
= 9498 9499
all 9500
all 9501
spec 879 168 1522
spec 9502 567 9503
spec 9497 8954 9504
spec 9492 8955 9505
subst 9092 9095 8913 9488 9506
refl 8976
law 9508
subst 9091 8976 8913 9507 9509
refl 8970
law 9511
subst 9090 8913 8976 9510 9512
subst 8975 8978 8961 9088 9513
+ 8967 1
= 8968 9515
refl 8966
law 9517
subst 9516 8911 8914 1522 9518
subst 8969 8970 8961 9514 9519
+ 8947 1
* 5100 9521
+ 8967 9066
= 9522 9523
* 8935 8
+ 8936 9072
= 9525 9526
all 9527
spec 74 4609 1522
spec 9528 8956 9529
spec 9524 1 9530
subst 8964 8966 8961 9520 9531
mp 8962 8963 9532
intro 9533
mp 8953 8958 9534
intro 9535
mp 8944 1522 9536
intro 9537
gen 9538
mp 8917 8933 9539
intro 9540
dne 9541
mp 8910 1522 9542
intro 9543
gen 9544
mp 8802 8901 9545
intro 9546
dne 9547
mp 8799 1522 9548
intro 9549
gen 9550
mp 218 1522 9551
intro 9552
dne 9553
intro 9554
intro 9555
intro 9556
intro 9557
gen 9558
gen 9559
gen 9560
gen 9561
mp 921 8789 9562
intro 9563
* 6852 69
= 9565 1
* 112 83
* 112 69
* 127 9568
= 9569 1
* 112 7187
* 146 148
= 1 9572
spec 9171 70 9172
refl 875
law 9575
subst 9573 875 9571 9574 9576
= 9569 6728
= 9568 1
* 17 148
= 1 9580
= 9580 1
= 9580 70
refl 7187
law 9584
subst 9583 70 8227 8351 9585
subst 9582 8732 8595 8753 9586
subst 9581 7187 8595 9587 9585
* 17 64
= 9141 1
* 1 69
= 9150 59
refl 9591
law 9593
subst 9592 69 6881 8500 9594
* 8227 5
spec 8343 5 8344
* 70 5
= 9162 8227
refl 9598
law 9600
subst 9599 70 8227 8351 9601
= 1 9162
spec 8326 5 8356
subst 9603 9598 9589 9604 9601
subst 9590 9598 9596 9602 9605
subst 9590 9596 9591 9597 9606
subst 9590 9591 8595 9595 9607
= 9568 817
refl 83
law 9610
subst 9609 59 64 8319 9611
subst 9579 9589 8595 9608 9612
subst 9579 8595 7187 9588 9613
refl 9567
law 9615
subst 9578 83 7187 9614 9616
subst 9570 9571 875 9577 9617
spec 7590 59 7593
subst 9566 9567 875 9618 9619
gen 9620
gen 9621
gen 9622
gen 9623
mp 880 9564 9624
intro 9625
spec 862 1 1522
mp 808 9627 1522
* 168 1
* 17 8224
s 9630
= 9629 9631
imp 9632 89
all 9633
imp 9634 89
s 59
* 6 9636
= 9637 866
spec 9633 9636 1522
s 64
* 193 9640
* 1 1
* 1 9642
s 9643
= 9641 9644
subst 5248 5 193 1522 5250
* 6 5
s 9647
* 3518 9648
= 9649 1
+ 9642 9643
+ 9642 9651
+ 9642 9652
+ 1 9653
+ 1 9654
+ 1 9655
+ 51 9656
+ 51 9657
* 193 193
* 193 9659
s 9660
* 6 6
* 6 9662
s 9663
= 1 9664
= 9664 1
+ 9657 51
+ 864 865
+ 864 9668
+ 864 9669
+ 5 9670
+ 5 9671
+ 5 9672
+ 51 9673
+ 9674 51
= 9675 1
+ 9656 51
+ 51 9677
+ 9673 51
+ 51 9679
= 9680 341
= 9679 1
+ 51 9655
+ 1 9683
spec 7719 9655 7721
+ 9655 51
+ 1 9686
+ 9672 51
+ 5 9688
= 9689 8
= 9688 1
+ 51 9654
+ 1 9692
spec 7719 9654 7721
+ 9654 51
+ 1 9695
+ 9671 51
+ 5 9697
= 9698 8
= 9697 1
+ 51 9653
+ 1 9701
spec 7719 9653 7721
+ 9653 51
+ 1 9704
+ 9670 51
+ 5 9706
= 9707 8
= 9706 1
+ 51 9652
+ 9642 9710
+ 864 341
+ 864 1
+ 51 9713
= 9712 9714
+ 8224 8
+ 8224 1
+ 5 9717
= 9716 9718
all 9719
spec 34 9642 1522
spec 9720 51 9721
spec 9715 9652 9722
+ 9652 51
+ 9642 9724
+ 9669 51
+ 864 9726
= 9727 9713
= 9726 1
+ 51 9651
+ 9642 9730
spec 9715 9651 9722
+ 9651 51
+ 9642 9733
+ 9668 51
+ 864 9735
= 9736 9713
= 9735 1
+ 51 9643
+ 9642 9739
spec 9715 9643 9722
+ 9643 51
+ 9642 9742
+ 865 51
+ 864 9744
= 9745 9713
+ 865 1
+ 1 865
= 9747 9748
spec 15 9643 1522
spec 9749 51 9750
refl 9743
law 9752
subst 9746 9742 9739 9751 9753
+ 9668 1
+ 864 9747
= 9755 9756
+ 8224 5
+ 9758 1
= 9759 9716
all 9760
spec 23 9642 1522
spec 9761 9643 9762
spec 9757 51 9763
subst 9738 9743 9740 9754 9764
subst 9738 9740 9730 9741 9765
refl 9734
law 9767
subst 9737 9733 9730 9766 9768
+ 9669 1
+ 864 9755
= 9770 9771
spec 9761 9651 9762
spec 9772 51 9773
subst 9729 9734 9731 9769 9774
subst 9729 9731 9710 9732 9775
refl 9725
law 9777
subst 9728 9724 9710 9776 9778
+ 9670 1
+ 864 9770
= 9780 9781
spec 9761 9652 9762
spec 9782 51 9783
subst 9709 9725 9711 9779 9784
subst 9709 9711 9701 9723 9785
refl 9705
law 9787
subst 9708 9704 9701 9786 9788
+ 9671 1
+ 5 9780
= 9790 9791
spec 22 9653 6163
spec 9792 51 9793
subst 9700 9705 9702 9789 9794
subst 9700 9702 9692 9703 9795
refl 9696
law 9797
subst 9699 9695 9692 9796 9798
+ 9672 1
+ 5 9790
= 9800 9801
spec 22 9654 6163
spec 9802 51 9803
subst 9691 9696 9693 9799 9804
subst 9691 9693 9683 9694 9805
refl 9687
law 9807
subst 9690 9686 9683 9806 9808
+ 9673 1
+ 5 9800
= 9810 9811
spec 22 9655 6163
spec 9812 51 9813
subst 9682 9687 9684 9809 9814
subst 9682 9684 9657 9685 9815
refl 9678
law 9817
subst 9681 9677 9657 9816 9818
+ 9674 1
+ 51 9810
= 9820 9821
spec 8274 9656 8275
spec 9822 51 9823
subst 9676 9678 9658 9819 9824
s 9657
= 1 9675
+ 9657 0
s 9828
+ 9674 0
s 9830
= 9831 193
add0 9657
law 9833
refl 9829
law 9835
subst 9832 9828 9657 9834 9836
addS 9657 0
law 9838
subst 9676 9829 9826 9837 9839
refl 9667
law 9841
subst 9827 9667 9826 9840 9842
= 9664 193
= 9663 1
+ 1 9642
+ 1 9846
+ 51 9847
* 341 9848
+ 5 864
+ 5 9850
+ 51 9851
* 6382 9852
= 9853 1
+ 1 9652
+ 9848 9855
+ 5 9669
+ 9852 9857
= 9858 1
+ 9847 9855
+ 51 9860
+ 9851 9857
+ 51 9862
= 9863 341
= 9862 1
+ 9846 9855
+ 1 9866
+ 9850 9857
+ 5 9868
= 9869 8
= 9868 1
+ 9642 9855
+ 1 9872
+ 864 9857
+ 5 9874
= 9875 8
+ 864 8
+ 5 9713
= 9877 9878
spec 9720 1 9721
spec 9879 9652 9880
refl 9873
law 9882
subst 9876 9872 9654 9881 9883
+ 9850 1
= 9885 9878
spec 22 9642 6163
spec 9886 9855 9887
subst 9871 9873 9655 9884 9888
refl 9867
law 9890
subst 9870 9866 9655 9889 9891
+ 9851 1
+ 5 9885
= 9893 9894
spec 22 9846 6163
spec 9895 9855 9896
subst 9865 9867 9656 9892 9897
refl 9861
law 9899
subst 9864 9860 9656 9898 9900
+ 9852 1
+ 51 9893
= 9902 9903
spec 8274 9847 8275
spec 9904 9855 9905
subst 9859 9861 9657 9901 9906
* 51 9848
* 1 9848
+ 9908 9909
* 51 9852
* 5 9852
+ 9911 9912
= 9913 1
+ 9848 9909
+ 9852 9912
= 9916 9902
= 9912 1
* 1 9847
+ 52 9919
* 5 9851
+ 6214 9921
= 9922 1
+ 1 9919
+ 5 9921
= 9925 8
= 9921 1
* 1 9846
+ 9642 9928
* 5 9850
+ 864 9930
= 9931 9713
* 5 8
+ 864 59
= 9933 9934
spec 73 1 6268
spec 9935 9642 9936
refl 9929
law 9938
subst 9932 9928 9651 9937 9939
spec 9935 9846 9936
subst 9927 9929 9652 9940 9941
refl 9924
law 9943
subst 9926 9919 9652 9942 9944
+ 1 9921
= 9922 9946
refl 9920
law 9948
subst 9947 52 1 6276 9949
subst 9923 9924 9855 9945 9950
spec 6283 9847 6284
subst 9918 9920 9855 9951 9952
refl 9915
law 9954
subst 9917 9909 9855 9953 9955
+ 1 9912
= 9913 9957
= 9911 1
* 51 9847
+ 8399 9960
* 51 9851
+ 8399 9962
= 9963 1
+ 51 9960
+ 51 9962
= 9966 341
= 9962 1
* 51 9846
+ 55 9969
* 51 9850
+ 342 9971
= 9972 1
+ 1 9969
+ 5 9971
= 9975 8
= 9971 1
* 51 9642
+ 55 9978
* 51 864
+ 342 9980
= 9981 1
+ 1 9978
+ 5 9980
= 9984 8
spec 56 9642 1522
refl 9983
law 9987
subst 9985 9978 9642 9986 9988
+ 1 9980
= 9981 9990
refl 9979
law 9992
subst 9991 55 1 6787 9993
subst 9982 9983 9846 9989 9994
spec 7687 1 7688
spec 7686 9642 9996
subst 9977 9979 9846 9995 9997
refl 9974
law 9999
subst 9976 9969 9846 9998 10000
+ 1 9971
= 9972 10002
refl 9970
law 10004
subst 10003 55 1 6787 10005
subst 9973 9974 9847 10001 10006
spec 7686 9846 9996
subst 9968 9970 9847 10007 10008
refl 9965
law 10010
subst 9967 9960 9847 10009 10011
+ 1 9962
= 9963 10013
refl 9961
law 10015
subst 10014 8399 51 8414 10016
subst 9964 9965 9848 10012 10017
spec 8421 9847 8422
subst 9959 9961 9848 10018 10019
refl 9910
law 10021
subst 9958 9908 9848 10020 10022
subst 9914 9915 9856 9956 10023
spec 6386 1 6387
spec 6385 9848 10025
subst 9854 9910 9856 10024 10026
subst 9854 9856 9657 9907 10027
* 341 9659
* 6382 9662
= 10030 6383
= 9662 1
* 341 341
* 6382 6382
= 10034 1
+ 341 9846
spec 8273 9846 8867
* 1 341
+ 8419 10038
* 51 6382
* 5 6382
+ 10040 10041
= 10042 1
+ 341 10038
+ 6382 10041
= 10045 8272
= 10041 1
+ 52 9642
+ 6214 864
+ 1 864
= 10049 10050
refl 10048
law 10052
subst 10051 52 1 6276 10053
spec 6283 1 6284
subst 10047 10048 9846 10054 10055
refl 10044
law 10057
subst 10046 10038 9846 10056 10058
+ 1 10041
= 10042 10060
= 10040 1
+ 8399 342
= 10063 1
+ 51 55
+ 51 342
= 10066 341
refl 10065
law 10068
subst 10067 55 1 6787 10069
+ 1 342
= 10063 10071
refl 8420
law 10073
subst 10072 8399 51 8414 10074
subst 10064 10065 341 10070 10075
spec 8421 1 8422
subst 10062 8420 341 10076 10077
refl 10039
law 10079
subst 10061 8419 341 10078 10080
subst 10043 10044 10036 10059 10081
spec 6385 341 10025
subst 10035 10039 10036 10082 10083
subst 10035 10036 9848 10037 10084
* 341 193
* 6382 6
= 10087 6383
refl 10086
law 10089
subst 10088 193 341 8890 10090
* 1 6
= 9662 10092
refl 9659
law 10094
subst 10093 193 341 8890 10095
subst 10032 10086 10033 10091 10096
subst 10032 10033 9848 10085 10097
refl 10029
law 10099
subst 10031 9659 9848 10098 10100
* 1 9662
= 9663 10102
refl 9660
law 10104
subst 10103 193 341 8890 10105
subst 9845 10029 9849 10101 10106
subst 9845 9849 9657 10028 10107
refl 9661
law 10109
subst 9844 9660 9657 10108 10110
subst 9666 9826 9667 9843 10111
subst 9666 9667 9658 9825 10112
subst 9665 9661 9658 10113 10110
+ 51 341
+ 51 9846
* 10115 10116
+ 51 6382
+ 51 9850
* 10118 10119
= 10120 1
+ 1 9855
+ 51 10122
+ 10116 10123
+ 5 9857
+ 51 10125
+ 10119 10126
= 10127 1
+ 9846 10123
+ 51 10129
+ 9850 10126
+ 51 10131
= 10132 341
= 10131 1
+ 9642 10123
+ 1 10135
+ 864 10126
+ 5 10137
= 10138 8
= 10137 1
+ 9642 10122
+ 51 10141
+ 864 10125
+ 51 10143
= 10144 341
= 10143 1
spec 9879 9855 9880
subst 10146 9873 9655 9884 10147
refl 10142
law 10149
subst 10145 10141 9655 10148 10150
spec 9715 10122 9722
subst 10140 10142 9683 10151 10152
refl 10136
law 10154
subst 10139 10135 9683 10153 10155
spec 9886 10123 9887
subst 10134 10136 9684 10156 10157
subst 10134 9684 9657 9685 10158
refl 10130
law 10160
subst 10133 10129 9657 10159 10161
+ 10119 1
+ 51 9885
= 10163 10164
spec 8274 9846 8275
spec 10165 10123 10166
subst 10128 10130 9658 10162 10167
* 51 10116
* 341 10116
+ 10169 10170
* 51 10119
* 6382 10119
+ 10172 10173
= 10174 1
+ 10116 10170
+ 10119 10173
= 10177 10163
= 10173 1
+ 1 9651
+ 10116 10180
+ 5 9668
+ 10119 10182
= 10183 1
+ 9846 10180
+ 51 10185
+ 9850 10182
+ 51 10187
= 10188 341
= 10187 1
+ 9642 10180
+ 1 10191
+ 864 10182
+ 5 10193
= 10194 8
spec 9879 9651 9880
refl 10192
law 10197
subst 10195 10191 9855 10196 10198
spec 9886 10180 9887
subst 10190 10192 10122 10199 10200
refl 10186
law 10202
subst 10189 10185 10122 10201 10203
spec 10165 10180 10166
subst 10184 10186 10123 10204 10205
* 1 10116
+ 10169 10207
* 5 10119
+ 10172 10209
= 10210 1
+ 10116 10207
+ 10119 10209
= 10213 10163
= 10209 1
+ 52 9928
+ 6214 9930
= 10217 1
+ 1 9928
+ 5 9930
= 10220 8
refl 10219
law 10222
subst 10221 9928 9651 9937 10223
+ 1 9930
= 10217 10225
refl 10216
law 10227
subst 10226 52 1 6276 10228
subst 10218 10219 10180 10224 10229
spec 6283 9846 6284
subst 10215 10216 10180 10230 10231
refl 10212
law 10233
subst 10214 10207 10180 10232 10234
+ 1 10209
= 10210 10236
= 10172 1
+ 8399 9969
+ 8399 9971
= 10240 1
+ 51 9969
+ 51 9971
= 10243 341
refl 10242
law 10245
subst 10244 9969 9846 9998 10246
= 10240 10002
refl 10239
law 10249
subst 10248 8399 51 8414 10250
subst 10241 10242 10116 10247 10251
spec 8421 9846 8422
subst 10238 10239 10116 10252 10253
refl 10208
law 10255
subst 10237 10169 10116 10254 10256
subst 10211 10212 10181 10235 10257
spec 6385 10116 10025
subst 10179 10208 10181 10258 10259
subst 10179 10181 10123 10206 10260
refl 10176
law 10262
subst 10178 10170 10123 10261 10263
+ 1 10173
= 10174 10265
refl 10171
law 10267
subst 10266 10169 10116 10254 10268
subst 10175 10176 10124 10264 10269
* 10118 1
+ 55 6383
= 10271 10272
spec 6386 341 6387
spec 10273 10116 10274
subst 10121 10171 10124 10270 10275
subst 10121 10124 9658 10168 10276
* 193 1
s 10278
* 10115 10279
* 10118 9648
= 10281 10271
= 9648 1
+ 9846 51
+ 9850 51
= 10285 1
+ 51 9642
+ 1 10287
spec 7719 9642 7721
+ 9642 51
+ 1 10290
+ 864 51
+ 5 10292
= 10293 8
= 9713 10050
spec 15 9642 1522
spec 10295 51 10296
refl 10291
law 10298
subst 10294 10290 10287 10297 10299
spec 9886 51 9887
subst 10286 10291 10288 10300 10301
subst 10286 10288 10116 10289 10302
s 9846
= 1 10285
+ 9846 0
s 10306
+ 9850 0
s 10308
= 10309 193
add0 9846
law 10311
refl 10307
law 10313
subst 10310 10306 9846 10312 10314
addS 9846 0
law 10316
subst 10286 10307 10304 10315 10317
refl 10284
law 10319
subst 10305 10284 10304 10318 10320
= 9648 193
= 9647 1
* 341 1
* 6382 5
= 10325 1
+ 55 9642
+ 342 864
= 10328 10050
refl 10327
law 10330
subst 10329 55 1 6787 10331
spec 6385 1 10025
subst 10326 10327 9846 10332 10333
= 9647 64
refl 10278
law 10336
subst 10335 193 341 8890 10337
subst 10323 10324 9846 10334 10338
refl 10279
law 10340
subst 10322 10278 9846 10339 10341
subst 10283 10304 10284 10321 10342
subst 10283 10284 10116 10303 10343
refl 10280
law 10345
subst 10282 10279 10116 10344 10346
* 1 9648
= 9649 10348
s 193
= 3518 1
+ 341 51
+ 6382 51
= 10353 1
+ 51 8871
+ 51 8839
= 10356 341
refl 10355
law 10358
subst 10357 8871 341 8873 10359
spec 8273 51 8867
subst 10354 10355 10115 10360 10361
s 341
= 1 10353
+ 341 0
s 10365
+ 6382 0
s 10367
= 10368 193
add0 341
law 10370
refl 10366
law 10372
subst 10369 10365 341 10371 10373
addS 341 0
law 10375
subst 10354 10366 10363 10374 10376
refl 10352
law 10378
subst 10364 10352 10363 10377 10379
= 3518 193
refl 10350
law 10382
subst 10381 193 341 8890 10383
subst 10351 10363 10352 10380 10384
subst 10351 10352 10115 10362 10385
* 10350 10279
refl 10387
law 10388
subst 10349 10350 10115 10386 10389
subst 9650 10280 10117 10347 10390
subst 9650 10117 9658 10277 10391
subst 9650 9658 9661 10114 10392
subst 9645 193 5 9646 10393
mp 9638 9639 10394
intro 10395
mp 9635 1522 10396
intro 10397
gen 10398
mp 196 9628 10399
intro 10400
dne 10401
intro 10402
gen 10403
mp 872 9626 10404
intro 10405
spec 198 1 1522
= 0 1
imp 10408 89
imp 808 10409
spec 189 0 1522
spec 10410 1 10411
mp 808 10412 1522
subst 8119 1 0 1522 8121
mp 10408 10413 10414
intro 10415
mp 192 10407 10416
intro 10417
gen 10418
mp 863 10406 10419
intro 10420
= 8 246
imp 10422 89
all 10423
imp 10424 89
imp 10425 847
imp 808 10426
all 10427
imp 10428 851
imp 10429 89
imp 10430 89
imp 808 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 859 10436
all 10437
= 8 0
imp 10439 89
all 10440
imp 10441 89
imp 10442 847
imp 808 10443
all 10444
imp 10445 200
imp 10446 89
imp 10447 89
imp 808 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
ind 859
= 59 168
imp 10455 89
all 10456
imp 10457 89
imp 10442 10458
imp 808 10459
all 10460
imp 102 89
imp 10461 10462
imp 10463 89
imp 10464 89
imp 490 10465
imp 10466 89
spec 10451 193 1522
mp 490 1522 8804
= 341 0
imp 10470 89
all 10471
imp 10472 89
spec 181 0 1522
imp 108 808
imp 804 10475
all 10476
spec 125 51 1522
spec 10477 1 10478
spec 10476 0 10479
mp 808 10480 1522
mp 10442 10481 1522
mp 10473 10474 10482
intro 10483
dne 10484
intro 10485
intro 10486
gen 10487
mp 10461 1522 10488
mp 102 10489 5491
intro 10490
mp 10464 10469 10491
intro 10492
mp 10467 10468 10493
intro 10494
mp 10453 10454 10495
= 8 223
imp 10497 89
all 10498
imp 10499 89
imp 10500 847
imp 808 10501
all 10502
imp 1064 89
imp 10503 10504
imp 10505 89
imp 10506 89
imp 808 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
* 5 168
= 341 10513
imp 10514 89
all 10515
imp 10516 89
* 17 246
= 59 10518
imp 10519 89
all 10520
imp 10521 89
imp 10425 10522
imp 808 10523
all 10524
= 113 10513
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
imp 10525 10530
imp 10531 89
imp 10532 89
imp 10517 10533
imp 10534 89
spec 10510 10092 1522
= 341 168
imp 10537 89
all 10538
imp 10539 89
spec 815 1 1522
spec 814 6 10541
mp 808 10542 1522
spec 490 5 1522
mp 10540 10543 10544
mp 10517 1522 10545
= 1 168
imp 10547 89
= 70 112
imp 10549 89
all 10550
imp 10551 89
= 70 148
imp 10553 89
all 10554
imp 10555 89
imp 10552 10556
spec 828 1 1522
spec 827 5 10558
spec 10557 168 10559
imp 888 936
imp 808 10561
spec 10562 1 1522
mp 808 10563 1522
spec 830 17 8103
spec 209 168 8101
mp 10425 10566 1522
mp 10548 10567 1522
mp 263 10565 10568
mp 843 10564 10569
mp 847 10560 10570
mp 10522 1522 10571
intro 10572
= 64 10513
spec 10520 5 1522
= 8227 10518
subst 8119 1 168 1522 8121
* 1 246
= 251 10578
spec 66 168 1522
spec 10579 5 10580
subst 10576 168 1 10577 10581
mp 10574 10575 10582
intro 10583
mp 10522 1522 10584
intro 10585
mp 10548 10573 10586
intro 10587
dne 10588
intro 10589
intro 10590
gen 10591
mp 10525 1522 10592
= 8 10513
imp 10594 89
all 10595
imp 10596 89
spec 4562 1 4563
spec 5669 10092 10598
mp 121 10599 1522
spec 838 1 1522
spec 837 6 10601
mp 10540 10602 10544
mp 10597 10600 10603
mp 10529 10593 10604
intro 10605
mp 10532 10546 10606
intro 10607
mp 10535 10536 10608
intro 10609
intro 10610
mp 121 1522 1522
intro 10612
intro 10613
mp 852 1522 10614
intro 10615
dne 10616
mp 121 10611 10617
intro 10618
mp 850 1522 1522
intro 10620
intro 10621
mp 852 1522 10622
intro 10623
dne 10624
mp 850 10619 10625
intro 10626
mp 853 1522 1522
intro 10628
intro 10629
mp 855 1522 10630
intro 10631
dne 10632
mp 853 10627 10633
intro 10634
mp 855 1522 4736
intro 10636
dne 10637
mp 808 10635 10638
intro 10639
mp 856 10640 1522
mp 10512 1522 10641
intro 10642
gen 10643
mp 858 1522 10644
intro 10645
dne 10646
intro 10647
gen 10648
mp 10438 10496 10649
gen 10650
mp 861 10421 10651
intro 10652
+ 6217 1
= 10654 69
imp 10655 89
all 10656
imp 10657 89
= 25 6217
imp 10659 89
all 10660
imp 10661 89
= 113 7071
imp 10663 89
all 10664
imp 10665 89
+ 7071 1
= 10667 5
imp 10668 89
all 10669
imp 10670 89
imp 10671 121
imp 10666 10672
spec 5670 6214 5671
spec 10673 59 10674
= 5 6214
imp 5214 121
spec 110 5 1522
spec 10677 6214 10678
= 1 6217
refl 6214
law 10681
subst 10680 6214 5 6240 10682
mp 10676 10679 10683
mp 10662 10675 10684
= 10667 148
imp 10686 89
all 10687
imp 10688 89
imp 808 10689
imp 7910 10690
= 147 7082
imp 10692 89
all 10693
imp 10694 89
imp 108 10695
imp 5720 10696
all 10697
= 4291 112
imp 10699 89
all 10700
imp 10701 89
* 225 17
+ 10703 1
= 10704 148
imp 10705 89
all 10706
imp 10707 89
imp 108 10708
imp 10702 10709
all 10710
all 10711
spec 157 5 1522
spec 10712 5 10713
spec 10698 51 10714
spec 10691 1 10715
mp 4771 10716 4773
mp 808 10717 1522
mp 10658 10685 10718
intro 10719
gen 10720
gen 10721
mp 839 10653 10722
intro 10723
+ 8841 1
= 10725 8839
imp 10726 89
all 10727
imp 10728 89
= 6949 18
imp 10730 89
all 10731
imp 10732 89
imp 10733 5667
all 10734
spec 166 5 1522
spec 10735 1 10736
spec 164 51 10737
= 169 8839
imp 10739 89
all 10740
imp 10741 89
= 10725 168
imp 10743 89
all 10744
imp 10745 89
+ 7234 1
= 10747 246
imp 10748 89
all 10749
imp 10750 89
= 10747 5
imp 10752 89
all 10753
imp 10754 89
imp 4836 10755
imp 10751 10756
+ 6395 1
= 10758 17
imp 10759 89
all 10760
imp 10761 89
= 10758 5
imp 10763 89
all 10764
imp 10765 89
imp 108 10766
imp 10762 10767
all 10768
spec 125 8839 1522
spec 10769 6 10770
spec 10757 8871 10771
= 8839 6
imp 8843 10755
spec 110 8839 1522
spec 10774 6 10775
refl 6
law 10777
subst 10547 6 6382 8860 10778
subst 8843 6382 6 10779 8840
mp 10773 10776 10780
mp 10746 10772 10781
= 7 8839
imp 10783 89
all 10784
imp 10785 89
= 419 168
imp 10787 89
all 10788
imp 10789 89
imp 186 4836
imp 10790 10791
spec 4845 193 4846
spec 10792 8871 10793
mp 173 10794 1522
= 193 8871
imp 8870 186
spec 110 193 1522
spec 10797 8871 10798
subst 8874 8871 341 8873 8888
subst 8870 341 8871 10800 8890
mp 10796 10799 10801
mp 10786 10795 10802
mp 10742 10782 10803
mp 10729 10738 10804
intro 10805
gen 10806
gen 10807
mp 832 10724 10808
intro 10809
= 6728 873
imp 10811 89
all 10812
imp 10813 89
* 112 64
= 10815 69
spec 10812 64 1522
* 127 6881
= 10818 1
* 817 5
* 7082 17
= 10821 8227
refl 10820
law 10823
subst 10822 817 17 1522 10824
= 1 10821
spec 7591 1 7592
spec 7117 5 10827
subst 10826 10820 10815 10828 10824
subst 10819 10820 69 10825 10829
mp 10816 10817 10830
intro 10831
mp 10814 1522 10832
intro 10833
gen 10834
mp 820 1522 10835
intro 10836
dne 10837
intro 10838
gen 10839
gen 10840
gen 10841
mp 829 10810 10842
intro 10843
+ 8399 1
= 10845 69
imp 10846 89
all 10847
imp 10848 89
= 341 8399
imp 10850 89
all 10851
imp 10852 89
= 10845 5
imp 10854 89
all 10855
imp 10856 89
imp 10857 808
imp 10853 10858
spec 10477 8399 10478
spec 10859 59 10860
= 51 8399
= 51 1
imp 10863 808
spec 110 51 1522
spec 10864 8399 10865
= 1 8399
refl 8399
law 10868
subst 10867 8399 51 8414 10869
mp 10862 10866 10870
mp 10853 10861 10871
= 10845 148
imp 10873 89
all 10874
imp 10875 89
imp 808 10876
imp 998 10877
= 5739 7082
imp 10879 89
all 10880
imp 10881 89
imp 108 10882
imp 884 10883
all 10884
spec 5754 5 5755
spec 10885 51 10886
spec 10878 1 10887
mp 804 10888 1522
mp 808 10889 1522
mp 10849 10872 10890
intro 10891
intro 10892
gen 10893
gen 10894
mp 816 10844 10895
intro 10896
spec 798 1 1522
mp 724 1522 1522
intro 10899
intro 10900
mp 797 10898 10901
intro 10902
dne 10903
gen 10904
mp 800 10897 10905
intro 10906
= 224 1236
imp 10908 89
all 10909
imp 10910 89
+ 1241 127
= 17 10912
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 10911 10917
imp 10918 89
imp 10919 89
imp 1230 10920
imp 10921 89
imp 10922 89
imp 373 10923
imp 10924 89
imp 10925 89
imp 356 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
= 419 1236
imp 10935 89
all 10936
imp 10937 89
+ 1241 112
= 17 10939
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
imp 10938 10944
imp 10945 89
imp 10946 89
imp 1230 10947
imp 10948 89
imp 10949 89
imp 373 10950
imp 10951 89
imp 10952 89
imp 356 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
imp 10961 104
imp 10934 10962
all 10963
all 10964
imp 10965 89
imp 795 10966
imp 10967 89
imp 798 10968
all 10969
= 224 343
imp 10971 89
all 10972
imp 10973 89
+ 348 127
= 17 10975
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
imp 10974 10980
imp 10981 89
imp 10982 89
imp 418 10983
imp 10984 89
imp 10985 89
imp 373 10986
imp 10987 89
imp 10988 89
imp 356 10989
imp 10990 89
imp 10991 89
all 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
imp 446 104
imp 10997 10998
all 10999
all 11000
= 224 360
imp 11002 89
all 11003
imp 11004 89
+ 365 127
= 17 11006
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
imp 11005 11011
imp 11012 89
imp 11013 89
imp 456 11014
imp 11015 89
imp 11016 89
imp 373 11017
imp 11018 89
imp 11019 89
imp 356 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
imp 483 104
imp 11028 11029
all 11030
all 11031
imp 11032 89
imp 11001 11033
imp 11034 89
ind 798
spec 447 1 1522
mp 446 11037 1522
subst 8119 1 0 11038 8121
spec 447 5 1522
mp 10997 11040 1522
subst 5214 0 1 11039 11041
intro 11042
intro 11043
gen 11044
gen 11045
mp 11001 1522 11046
spec 485 1 1522
mp 483 11048 1522
subst 8119 1 51 11049 8121
spec 485 5 1522
mp 11028 11051 1522
subst 5214 51 1 11050 11052
intro 11053
intro 11054
gen 11055
gen 11056
mp 11032 11047 11057
intro 11058
mp 11035 11036 11059
mp 795 1522 1522
intro 11061
intro 11062
mp 797 1522 11063
intro 11064
dne 11065
mp 795 1522 11066
= 112 8
imp 11068 89
imp 1658 11069
imp 11070 89
imp 11071 89
imp 1990 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
all 11078
imp 1766 640
imp 11080 89
imp 11081 89
imp 1728 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
imp 1378 11090
spec 653 17 1522
spec 11091 5 11092
mp 10934 11093 1522
= 112 17
= 375 2671
imp 11096 89
all 11097
imp 11098 89
imp 11099 414
all 11100
all 11101
all 11102
* 599 5
s 11104
= 224 11105
imp 11106 89
all 11107
imp 11108 89
* 1 11105
+ 11110 127
= 17 11111
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
imp 11109 11116
imp 11117 89
imp 11118 89
imp 11103 11119
imp 11120 89
imp 11121 89
imp 373 11122
imp 11123 89
imp 11124 89
imp 356 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
= 375 2672
imp 11134 89
all 11135
imp 11136 89
imp 11137 414
all 11138
all 11139
all 11140
* 1309 5
s 11142
= 419 11143
imp 11144 89
all 11145
imp 11146 89
* 1 11143
+ 11148 112
= 17 11149
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
imp 11147 11154
imp 11155 89
imp 11156 89
imp 11141 11157
imp 11158 89
imp 11159 89
imp 373 11160
imp 11161 89
imp 11162 89
imp 356 11163
imp 11164 89
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
= 127 8
imp 11172 89
imp 11171 11173
imp 11174 89
imp 11175 89
imp 11133 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
all 11182
= 1554 1392
imp 11184 89
all 11185
imp 11186 89
+ 1397 225
= 17 11188
imp 11189 89
all 11190
imp 11191 89
imp 11192 89
imp 11187 11193
imp 11194 89
imp 11195 89
imp 1389 11196
imp 11197 89
imp 11198 89
imp 373 11199
imp 11200 89
imp 11201 89
imp 356 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
all 11208
imp 11209 89
= 375 3130
imp 11211 89
all 11212
imp 11213 89
imp 11214 414
all 11215
all 11216
all 11217
* 1380 5
s 11219
= 224 11220
imp 11221 89
all 11222
imp 11223 89
* 1 11220
+ 11225 127
= 17 11226
imp 11227 89
all 11228
imp 11229 89
imp 11230 89
imp 11224 11231
imp 11232 89
imp 11233 89
imp 11218 11234
imp 11235 89
imp 11236 89
imp 373 11237
imp 11238 89
imp 11239 89
imp 356 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 3135 414
all 11249
all 11250
all 11251
* 1381 5
s 11253
= 419 11254
imp 11255 89
all 11256
imp 11257 89
* 1 11254
+ 11259 112
= 17 11260
imp 11261 89
all 11262
imp 11263 89
imp 11264 89
imp 11258 11265
imp 11266 89
imp 11267 89
imp 11252 11268
imp 11269 89
imp 11270 89
imp 373 11271
imp 11272 89
imp 11273 89
imp 356 11274
imp 11275 89
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 11282 640
imp 11283 89
imp 11284 89
imp 11248 11285
imp 11286 89
imp 11287 89
all 11288
imp 11289 89
imp 11290 89
all 11291
imp 11292 89
imp 1518 11293
spec 653 127 1522
spec 11294 17 11295
mp 11210 11296 1522
= 127 112
= 225 127
= 1274 1
subst 5521 127 8 1522 5523
= 2600 18
= 1590 11105
imp 11303 89
all 11304
imp 11305 89
+ 11110 567
= 17 11307
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
imp 11306 11312
imp 11313 89
imp 11314 89
imp 11103 11315
imp 11316 89
imp 11317 89
imp 373 11318
imp 11319 89
imp 11320 89
imp 356 11321
imp 11322 89
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
= 3585 11220
imp 11330 89
all 11331
imp 11332 89
+ 11225 515
= 17 11334
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
imp 11333 11339
imp 11340 89
imp 11341 89
imp 11218 11342
imp 11343 89
imp 11344 89
imp 373 11345
imp 11346 89
imp 11347 89
imp 356 11348
imp 11349 89
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
= 419 11220
imp 11357 89
all 11358
imp 11359 89
+ 11225 112
= 17 11361
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
imp 11360 11366
imp 11367 89
imp 11368 89
imp 11218 11369
imp 11370 89
imp 11371 89
imp 373 11372
imp 11373 89
imp 11374 89
imp 356 11375
imp 11376 89
imp 11377 89
all 11378
imp 11379 89
imp 11380 89
all 11381
imp 11382 89
imp 11383 5321
imp 11356 11384
= 375 3253
imp 11386 89
all 11387
imp 11388 89
imp 11389 414
all 11390
all 11391
all 11392
* 1451 5
s 11394
= 224 11395
imp 11396 89
all 11397
imp 11398 89
* 1 11395
+ 11400 127
= 17 11401
imp 11402 89
all 11403
imp 11404 89
imp 11405 89
imp 11399 11406
imp 11407 89
imp 11408 89
imp 11393 11409
imp 11410 89
imp 11411 89
imp 373 11412
imp 11413 89
imp 11414 89
imp 356 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
= 419 11395
imp 11424 89
all 11425
imp 11426 89
+ 11400 112
= 17 11428
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
imp 11427 11433
imp 11434 89
imp 11435 89
imp 11393 11436
imp 11437 89
imp 11438 89
imp 373 11439
imp 11440 89
imp 11441 89
imp 356 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 11450 104
imp 11423 11451
all 11452
all 11453
= 375 3254
imp 11455 89
all 11456
imp 11457 89
imp 11458 414
all 11459
all 11460
all 11461
* 1452 5
s 11463
= 224 11464
imp 11465 89
all 11466
imp 11467 89
* 1 11464
+ 11469 127
= 17 11470
imp 11471 89
all 11472
imp 11473 89
imp 11474 89
imp 11468 11475
imp 11476 89
imp 11477 89
imp 11462 11478
imp 11479 89
imp 11480 89
imp 373 11481
imp 11482 89
imp 11483 89
imp 356 11484
imp 11485 89
imp 11486 89
all 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
= 419 11464
imp 11493 89
all 11494
imp 11495 89
+ 11469 112
= 17 11497
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
imp 11496 11502
imp 11503 89
imp 11504 89
imp 11462 11505
imp 11506 89
imp 11507 89
imp 373 11508
imp 11509 89
imp 11510 89
imp 356 11511
imp 11512 89
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
imp 11519 104
imp 11492 11520
all 11521
all 11522
imp 11523 89
imp 11454 11524
mp 11454 1522 1522
intro 11526
intro 11527
mp 11525 1522 11528
intro 11529
dne 11530
spec 11453 112 11531
spec 11385 5 11532
mp 11329 11533 1522
mp 11133 11534 1522
refl 112
law 11536
subst 8057 112 5 11535 11537
= 25 18
= 1554 11143
imp 11540 89
all 11541
imp 11542 89
+ 11148 225
= 17 11544
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
imp 11543 11549
imp 11550 89
imp 11551 89
imp 11141 11552
imp 11553 89
imp 11554 89
imp 373 11555
imp 11556 89
imp 11557 89
imp 356 11558
imp 11559 89
imp 11560 89
all 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
= 1590 11254
imp 11567 89
all 11568
imp 11569 89
+ 11259 567
= 17 11571
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
imp 11570 11576
imp 11577 89
imp 11578 89
imp 11252 11579
imp 11580 89
imp 11581 89
imp 373 11582
imp 11583 89
imp 11584 89
imp 356 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
imp 11282 3487
imp 11593 11594
mp 11523 1522 1522
intro 11596
intro 11597
mp 11525 1522 11598
intro 11599
dne 11600
spec 11522 17 11601
spec 11595 1 11602
mp 11566 11603 1522
mp 11171 11604 1522
subst 3535 17 1 11605 3537
refl 8
law 11607
subst 11539 1 17 11606 11608
subst 11302 5 112 11538 11609
subst 11300 8 127 11301 11610
subst 3613 3515 127 11611 1522
intro 11612
mp 11172 1522 1522
intro 11614
intro 11615
mp 11174 1522 11616
intro 11617
dne 11618
mp 11172 11613 11619
intro 11620
mp 11171 1522 1522
intro 11622
intro 11623
mp 11174 1522 11624
intro 11625
dne 11626
mp 11171 11621 11627
intro 11628
mp 11175 1522 1522
intro 11630
intro 11631
mp 11177 1522 11632
intro 11633
dne 11634
mp 11175 11629 11635
intro 11636
mp 11133 1522 1522
intro 11638
intro 11639
mp 11177 1522 11640
intro 11641
dne 11642
mp 11133 11637 11643
intro 11644
mp 11178 11645 1522
mp 11299 1522 11646
intro 11647
gen 11648
mp 11180 1522 11649
intro 11650
dne 11651
mp 11298 1522 11652
intro 11653
gen 11654
mp 11183 11297 11655
intro 11656
dne 11657
intro 11658
mp 11068 1522 1522
intro 11660
intro 11661
mp 11070 1522 11662
intro 11663
dne 11664
mp 11068 11659 11665
intro 11666
mp 1658 1522 1522
intro 11668
intro 11669
mp 11070 1522 11670
intro 11671
dne 11672
mp 1658 11667 11673
intro 11674
mp 11071 1522 1522
intro 11676
intro 11677
mp 11073 1522 11678
intro 11679
dne 11680
mp 11071 11675 11681
intro 11682
mp 1990 1522 1522
intro 11684
intro 11685
mp 11073 1522 11686
intro 11687
dne 11688
mp 1990 11683 11689
intro 11690
mp 11074 11691 1522
mp 11095 1522 11692
intro 11693
gen 11694
mp 11076 1522 11695
intro 11696
dne 11697
mp 37 1522 11698
intro 11699
gen 11700
mp 11079 11094 11701
intro 11702
dne 11703
intro 11704
intro 11705
gen 11706
gen 11707
mp 10965 11067 11708
intro 11709
intro 11710
gen 11711
mp 10970 11060 11712
mp 799 10907 11713
intro 11714
imp 11079 89
imp 1766 11173
imp 11717 89
imp 11718 89
imp 1728 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
imp 11724 89
all 11725
imp 11726 89
= 225 8
imp 11728 89
imp 11171 11729
imp 11730 89
imp 11731 89
imp 11133 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
* 608 112
s 11741
= 7 11742
imp 11743 89
all 11744
imp 11745 89
* 1 11742
+ 11747 5
= 127 11748
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
imp 11746 11753
imp 11754 89
imp 11755 89
all 11756
imp 1173 89
all 11758
imp 11759 89
= 567 285
imp 11761 89
all 11762
imp 11763 89
imp 11764 89
imp 283 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
all 11770
spec 513 17 1522
spec 11771 5 11772
spec 11760 223 11773
= 567 8
imp 11775 89
imp 11282 11776
imp 11777 89
imp 11778 89
imp 11248 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
= 1554 11105
imp 11788 89
all 11789
imp 11790 89
+ 11110 225
= 17 11792
imp 11793 89
all 11794
imp 11795 89
imp 11796 89
imp 11791 11797
imp 11798 89
imp 11799 89
imp 11103 11800
imp 11801 89
imp 11802 89
imp 373 11803
imp 11804 89
imp 11805 89
imp 356 11806
imp 11807 89
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
all 11812
imp 11813 89
= 225 25
imp 11815 89
imp 11171 11816
imp 11817 89
imp 11818 89
imp 11814 11819
imp 11820 89
imp 11821 89
all 11822
imp 11823 89
spec 11785 5 1522
spec 11822 1 1522
= 225 349
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
imp 347 11831
imp 11832 89
= 225 366
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
imp 364 11838
imp 11839 89
= 655 314
imp 11841 89
all 11842
imp 11843 89
imp 11844 89
imp 312 11845
imp 11846 89
= 655 387
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
imp 385 11852
imp 11853 89
= 655 405
imp 11855 89
all 11856
imp 11857 89
imp 11858 89
imp 403 11859
imp 11860 89
imp 11854 11861
imp 11847 11862
imp 1585 11863
all 11864
all 11865
all 11866
= 225 1874
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
imp 1873 11872
imp 11873 89
imp 11874 89
imp 11867 11875
imp 11876 89
imp 11877 89
imp 11840 11878
imp 11879 89
imp 11880 89
imp 11833 11881
imp 11882 89
imp 11883 89
all 11884
imp 11885 89
spec 1726 112 1522
s 5702
= 341 11888
imp 11889 89
all 11890
imp 11891 89
* 1 11888
+ 11893 0
= 127 11894
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
imp 11892 11899
imp 11900 89
* 357 112
s 11902
= 358 11903
imp 11904 89
all 11905
imp 11906 89
* 1 11903
+ 11908 51
= 127 11909
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
imp 11907 11914
imp 11915 89
= 169 4609
imp 11917 89
all 11918
imp 11919 89
+ 4614 17
= 515 11921
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
imp 11920 11926
imp 11927 89
* 374 567
s 11929
= 7 11930
imp 11931 89
all 11932
imp 11933 89
* 1 11930
+ 11935 5
= 515 11936
imp 11937 89
all 11938
imp 11939 89
imp 11940 89
imp 11934 11941
imp 11942 89
* 397 567
s 11944
= 396 11945
imp 11946 89
all 11947
imp 11948 89
* 1 11945
+ 11950 18
= 515 11951
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
imp 11949 11956
imp 11957 89
imp 11943 11958
imp 11928 11959
imp 562 11960
all 11961
all 11962
all 11963
* 568 112
s 11965
= 169 11966
imp 11967 89
all 11968
imp 11969 89
* 1 11966
+ 11971 17
= 127 11972
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
imp 11970 11977
imp 11978 89
imp 11979 89
imp 11964 11980
imp 11981 89
imp 11982 89
imp 11916 11983
imp 11984 89
imp 11985 89
imp 11901 11986
imp 11987 89
spec 11884 17 1522
mp 11901 1522 1522
mp 11916 1522 1522
= 2347 1381
imp 11992 89
all 11993
imp 11994 89
= 419 5100
imp 11996 89
all 11997
imp 11998 89
+ 5105 112
= 655 12000
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
imp 11999 12005
imp 12006 89
* 526 515
s 12008
= 7 12009
imp 12010 89
all 12011
imp 12012 89
* 1 12009
+ 12014 5
= 655 12015
imp 12016 89
all 12017
imp 12018 89
imp 12019 89
imp 12013 12020
imp 12021 89
* 527 515
s 12023
= 2383 12024
imp 12025 89
all 12026
imp 12027 89
* 1 12024
+ 12029 135
= 655 12030
imp 12031 89
all 12032
imp 12033 89
imp 12034 89
imp 12028 12035
imp 12036 89
imp 12022 12037
imp 12007 12038
imp 11995 12039
= 2402 1452
imp 12041 89
all 12042
imp 12043 89
= 169 8935
imp 12045 89
all 12046
imp 12047 89
* 1 8935
+ 12049 17
= 558 12050
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
imp 12048 12055
imp 12056 89
* 734 655
s 12058
= 7 12059
imp 12060 89
all 12061
imp 12062 89
* 1 12059
+ 12064 5
= 558 12065
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
imp 12063 12070
imp 12071 89
* 1234 655
s 12073
= 396 12074
imp 12075 89
all 12076
imp 12077 89
* 1 12074
+ 12079 18
= 558 12080
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
imp 12078 12085
imp 12086 89
imp 12072 12087
imp 12057 12088
imp 12044 12089
all 12090
* 374 558
s 12092
= 7 12093
imp 12094 89
all 12095
imp 12096 89
* 1 12093
+ 12098 5
= 1379 12099
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
imp 12097 12104
imp 12105 89
* 397 558
s 12107
= 396 12108
imp 12109 89
all 12110
imp 12111 89
* 1 12108
+ 12113 18
= 1379 12114
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
imp 12112 12119
imp 12120 89
imp 12106 12121
imp 5876 12122
imp 2677 12123
all 12124
all 12125
spec 12126 17 1522
spec 12091 5 12127
spec 12040 1 12128
= 2518 1309
imp 12130 89
all 12131
imp 12132 89
= 2347 1379
imp 12134 89
all 12135
imp 12136 89
+ 1379 1
= 12138 5
imp 12139 89
all 12140
imp 12141 89
imp 12142 2526
imp 12137 12143
spec 2539 655 2541
spec 12144 1222 12145
mp 562 12146 1522
= 3813 1309
imp 12148 89
all 12149
imp 12150 89
= 2518 599
imp 12152 89
all 12153
imp 12154 89
= 12138 1380
imp 12156 89
all 12157
imp 12158 89
= 3701 5
imp 12160 89
all 12161
imp 12162 89
imp 12163 12142
imp 12159 12164
+ 1450 1
= 12166 17
imp 12167 89
all 12168
imp 12169 89
= 12166 5
imp 12171 89
all 12172
imp 12173 89
imp 108 12174
imp 12170 12175
all 12176
spec 125 655 1522
spec 12177 725 12178
spec 12165 1222 12179
spec 102 655 1522
mp 12155 12180 12181
= 3813 599
imp 12183 89
all 12184
imp 12185 89
imp 12163 12163
imp 3733 12187
= 3706 17
imp 12189 89
all 12190
imp 12191 89
imp 108 3741
imp 12192 12193
all 12194
spec 125 725 1522
spec 12195 725 12196
spec 12188 1222 12197
spec 92 725 1522
mp 12186 12198 12199
spec 102 725 1522
mp 12151 12200 12201
mp 12151 12182 12202
mp 12133 12147 12203
mp 1313 12129 12204
mp 11928 12205 1522
mp 11943 12206 1522
intro 12207
intro 12208
intro 12209
gen 12210
gen 12211
gen 12212
mp 11964 1522 12213
mp 11979 12214 1522
intro 12215
mp 11982 11991 12216
intro 12217
mp 11985 11990 12218
intro 12219
mp 11988 11989 12220
intro 12221
mp 11886 11887 12222
intro 12223
mp 1728 1522 12224
imp 1624 11863
all 12226
all 12227
all 12228
= 169 1630
imp 12230 89
all 12231
imp 12232 89
+ 1635 17
= 225 12234
imp 12235 89
all 12236
imp 12237 89
imp 12238 89
imp 12233 12239
imp 12240 89
imp 12241 89
imp 12229 12242
imp 12243 89
imp 12244 89
imp 11840 12245
imp 12246 89
imp 12247 89
imp 11833 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
spec 1764 112 1522
imp 603 11960
all 12255
all 12256
all 12257
imp 12258 11756
imp 12259 89
imp 12260 89
imp 11916 12261
imp 12262 89
imp 12263 89
imp 11901 12264
imp 12265 89
spec 12251 17 1522
= 2347 1380
imp 12268 89
all 12269
imp 12270 89
imp 12163 2526
imp 12271 12272
spec 2539 725 2541
spec 12273 1222 12274
mp 603 12275 1522
mp 12151 12276 12201
mp 1313 12129 12277
mp 11928 12278 1522
mp 11943 12279 1522
intro 12280
intro 12281
intro 12282
gen 12283
gen 12284
gen 12285
mp 12258 1522 12286
mp 11755 12287 1522
intro 12288
mp 12260 11991 12289
intro 12290
mp 12263 11990 12291
intro 12292
mp 12266 12267 12293
intro 12294
mp 12253 12254 12295
intro 12296
mp 1766 1522 12297
* 1321 112
s 12299
= 396 12300
imp 12301 89
all 12302
imp 12303 89
* 1 12300
+ 12305 18
= 127 12306
imp 12307 89
all 12308
imp 12309 89
imp 12310 89
imp 12304 12311
imp 12312 89
= 1554 12300
imp 12314 89
all 12315
imp 12316 89
+ 12305 225
= 127 12318
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
imp 12317 12323
imp 12324 89
* 1390 127
s 12326
= 1590 12327
imp 12328 89
all 12329
imp 12330 89
* 1 12327
+ 12332 567
= 225 12333
imp 12334 89
all 12335
imp 12336 89
imp 12337 89
imp 12331 12338
imp 12339 89
= 7 12327
imp 12341 89
all 12342
imp 12343 89
+ 12332 5
= 225 12345
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
imp 12344 12350
imp 12351 89
= 225 1
imp 12352 12353
imp 12340 12354
* 1461 225
s 12356
= 169 12357
imp 12358 89
all 12359
imp 12360 89
* 1 12357
+ 12362 17
= 567 12363
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
imp 12361 12368
imp 12369 89
= 7 12357
imp 12371 89
all 12372
imp 12373 89
+ 12362 5
= 567 12375
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
imp 12374 12380
imp 12381 89
imp 12382 104
imp 12370 12383
all 12384
imp 4881 104
imp 11928 12386
all 12387
all 12388
= 655 326
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
imp 325 12394
imp 12395 89
imp 12396 104
imp 11847 12397
all 12398
all 12399
all 12400
spec 339 112 1522
spec 12401 17 12402
spec 12389 734 12403
spec 12385 127 12404
spec 12355 8 12405
mp 12325 12406 1522
+ 608 1
= 12408 608
imp 12409 89
all 12410
imp 12411 89
+ 517 1
= 12413 517
imp 12414 89
all 12415
imp 12416 89
* 516 127
s 12418
= 419 12419
imp 12420 89
all 12421
imp 12422 89
* 1 12419
+ 12424 112
= 225 12425
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
imp 12423 12430
imp 12431 89
* 517 127
s 12433
= 7 12434
imp 12435 89
all 12436
imp 12437 89
* 1 12434
+ 12439 5
= 225 12440
imp 12441 89
all 12442
imp 12443 89
imp 12444 89
imp 12438 12445
imp 12446 89
= 2383 12327
imp 12448 89
all 12449
imp 12450 89
+ 12332 135
= 225 12452
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
imp 12451 12457
imp 12458 89
imp 12447 12459
imp 12432 12460
imp 12417 12461
+ 1222 1
= 12463 1222
imp 12464 89
all 12465
imp 12466 89
* 725 225
s 12468
= 169 12469
imp 12470 89
all 12471
imp 12472 89
* 1 12469
+ 12474 17
= 567 12475
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 12473 12480
imp 12481 89
* 1222 225
s 12483
= 7 12484
imp 12485 89
all 12486
imp 12487 89
* 1 12484
+ 12489 5
= 567 12490
imp 12491 89
all 12492
imp 12493 89
imp 12494 89
imp 12488 12495
imp 12496 89
= 396 12357
imp 12498 89
all 12499
imp 12500 89
+ 12362 18
= 567 12502
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
imp 12501 12507
imp 12508 89
imp 12497 12509
imp 12482 12510
imp 12467 12511
all 12512
imp 1313 11960
all 12514
all 12515
spec 12516 225 1522
spec 12513 5 12517
spec 12462 1 12518
spec 92 734 1522
mp 12412 12519 12520
mp 11979 12521 1522
mp 11755 12522 1522
mp 12313 12407 12523
mp 11172 12298 12524
intro 12525
mp 11718 12225 12526
intro 12527
mp 11721 11826 12528
intro 12529
mp 11824 11825 12530
intro 12531
mp 11787 1522 12532
intro 12533
gen 12534
mp 11757 11774 12535
intro 12536
dne 12537
mp 11740 1522 12538
intro 12539
gen 12540
mp 2139 2153 12541
intro 12542
dne 12543
intro 12544
mp 542 1522 1522
intro 12546
intro 12547
mp 544 1522 12548
intro 12549
dne 12550
mp 542 12545 12551
intro 12552
mp 525 1522 1522
intro 12554
intro 12555
mp 544 1522 12556
intro 12557
dne 12558
mp 525 12553 12559
intro 12560
mp 545 1522 1522
intro 12562
intro 12563
mp 547 1522 12564
intro 12565
dne 12566
mp 545 12561 12567
intro 12568
mp 547 1522 4046
intro 12570
dne 12571
mp 373 12569 12572
intro 12573
mp 548 1522 1522
intro 12575
intro 12576
mp 550 1522 12577
intro 12578
dne 12579
mp 548 12574 12580
intro 12581
mp 550 1522 4062
intro 12583
dne 12584
mp 356 12582 12585
intro 12586
mp 551 12587 1522
mp 11727 1522 12588
intro 12589
gen 12590
mp 553 1522 12591
intro 12592
dne 12593
mp 11716 1522 12594
intro 12595
gen 12596
mp 556 1522 12597
intro 12598
dne 12599
intro 12600
gen 12601
gen 12602
mp 654 11715 12603
intro 12604
imp 301 89
all 12606
+ 975 5
= 12608 17
imp 12609 89
all 12610
imp 12611 89
imp 12612 89
imp 325 12613
imp 12614 89
imp 12615 89
all 12616
imp 12617 89
* 193 5
spec 502 12619 1522
spec 12618 17 12620
imp 333 89
all 12622
imp 12623 89
spec 12622 1 1522
= 12608 225
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
imp 325 12630
imp 12631 89
imp 12632 333
* 901 1
+ 12634 5
= 12635 567
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
imp 4421 12640
imp 12641 89
imp 12642 4811
all 12643
= 294 515
imp 12645 89
all 12646
imp 12647 89
imp 12648 89
imp 283 12649
imp 12650 89
= 515 285
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
imp 283 12656
imp 12657 89
imp 12651 12658
all 12659
all 12660
spec 507 112 1522
spec 12661 17 12662
spec 12644 5 12663
spec 12633 1 12664
mp 301 12665 1522
mp 292 12625 12666
intro 12667
mp 12624 1522 12668
intro 12669
gen 12670
mp 12607 12621 12671
intro 12672
dne 12673
gen 12674
gen 12675
gen 12676
mp 514 12605 12677
intro 12678
mp 283 1522 1522
intro 12680
intro 12681
mp 300 1522 12682
intro 12683
dne 12684
mp 283 1522 12685
mp 298 1522 1522
intro 12687
intro 12688
mp 300 1522 12689
intro 12690
dne 12691
spec 316 1 1522
+ 5604 17
= 12694 42
= 975 313
spec 66 279 1522
spec 12696 1 12697
refl 294
law 12699
subst 12695 293 284 12698 12700
= 1 12694
subst 12702 294 127 1522 12700
subst 12353 294 285 12701 12703
mp 286 12693 12704
intro 12705
mp 318 1522 12706
intro 12707
gen 12708
mp 297 12692 12709
intro 12710
dne 12711
mp 289 12686 12712
intro 12713
intro 12714
gen 12715
gen 12716
gen 12717
gen 12718
mp 508 12679 12719
intro 12720
= 264 168
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
imp 263 12726
imp 12727 89
imp 12728 89
all 12729
imp 12730 89
imp 501 12731
all 12732
= 7 168
imp 12734 89
all 12735
imp 12736 89
+ 9629 5
= 12738 0
imp 12739 89
all 12740
imp 12741 89
imp 12742 89
imp 12737 12743
imp 12744 89
imp 12745 89
all 12746
imp 12747 89
ind 501
+ 58 0
= 12750 0
imp 12751 89
all 12752
imp 12753 89
imp 12754 89
imp 490 12755
imp 12756 89
spec 12746 0 1522
* 193 0
+ 12759 0
= 12760 0
spec 12752 0 1522
* 6 0
+ 12763 0
= 12764 1
mul0 193
law 12766
add0 12759
law 12768
subst 12765 12759 0 12767 12769
mp 12761 12762 12770
intro 12771
mp 12754 10469 12772
intro 12773
mp 12757 12758 12774
intro 12775
mp 12748 12749 12776
+ 234 5
= 12778 246
imp 12779 89
all 12780
imp 12781 89
imp 12782 89
imp 7888 12783
imp 12784 89
imp 12785 89
all 12786
imp 12787 89
mp 495 1522 1522
intro 12789
intro 12790
mp 497 1522 12791
intro 12792
dne 12793
+ 9019 5
= 12795 223
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
imp 7979 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
= 6 246
imp 12806 89
+ 2540 1
= 12808 223
imp 12809 89
all 12810
imp 12811 89
+ 234 168
= 12813 246
imp 12814 89
all 12815
imp 12816 89
imp 12817 89
imp 12812 12818
imp 12819 89
spec 12803 6 1522
imp 8838 89
= 375 5
imp 12823 89
all 12824
imp 12825 89
imp 12822 12826
imp 4836 12827
spec 210 6 1522
spec 12828 246 12829
mp 4779 12830 1522
mp 12807 12831 1522
mp 12812 1522 12832
+ 251 6
= 12834 168
spec 12815 1 1522
+ 231 168
= 12837 1
s 264
+ 231 17
s 12840
= 12841 193
refl 12839
law 12843
subst 12842 264 17 1522 12844
addS 251 5
law 12846
subst 12838 12839 168 12845 12847
mp 12835 12836 12848
intro 12849
mp 12817 12833 12850
intro 12851
mp 12820 12821 12852
intro 12853
mp 12805 1522 12854
intro 12855
+ 234 0
= 12857 246
imp 12858 89
all 12859
imp 12860 89
imp 12861 89
imp 5728 12862
imp 12863 89
spec 12803 0 1522
spec 490 112 1522
mp 5728 1522 12866
* 246 193
+ 12868 0
= 12869 168
spec 12859 193 1522
* 223 6
+ 12872 0
= 12873 1
+ 251 246
+ 231 223
= 12876 1
+ 64 1
+ 64 168
= 12878 12879
= 1 223
subst 10547 6 246 1522 10778
refl 246
law 12883
subst 12881 246 6 12882 12884
+ 58 6
refl 12886
law 12887
subst 12880 6 246 12885 12888
subst 12877 12834 168 12848 12889
mulS 246 1
law 12891
add0 12868
law 12893
subst 12874 12868 12875 12892 12894
subst 12874 12875 168 12890 12895
mp 12870 12871 12896
intro 12897
mp 12861 12867 12898
intro 12899
mp 12864 12865 12900
intro 12901
mp 12805 1522 12902
intro 12903
mp 12807 12856 12904
intro 12905
dne 12906
mp 12805 1522 12907
intro 12908
gen 12909
mp 494 12794 12910
intro 12911
dne 12912
intro 12913
mp 263 1522 1522
intro 12915
intro 12916
mp 497 1522 12917
intro 12918
dne 12919
mp 263 12914 12920
mp 12788 1522 12921
intro 12922
gen 12923
mp 500 1522 12924
intro 12925
dne 12926
intro 12927
gen 12928
mp 12733 12777 12929
gen 12930
mp 503 12721 12931
intro 12932
imp 97 490
spec 175 0 1522
spec 12934 1 12935
mp 97 12936 7870
gen 12937
mp 491 12933 12938
intro 12939
= 5 51
= 17 51
= 224 2273
imp 12943 89
all 12944
imp 12945 89
+ 2278 127
= 112 12947
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
imp 12946 12952
imp 12953 89
imp 2885 3487
imp 12954 12955
= 169 11903
imp 12957 89
all 12958
imp 12959 89
+ 11908 17
= 127 12961
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
imp 12960 12966
imp 12967 89
= 7 11903
imp 12969 89
all 12970
imp 12971 89
+ 11908 5
= 127 12973
imp 12974 89
all 12975
imp 12976 89
imp 12977 89
imp 12972 12978
imp 12979 89
imp 12980 104
imp 12968 12981
all 12982
= 567 326
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
imp 325 12988
imp 12989 89
imp 12990 104
imp 2736 12991
all 12992
all 12993
all 12994
spec 339 5 1522
spec 12995 1 12996
spec 337 51 12997
spec 12983 17 12998
spec 12956 51 12999
mp 468 13000 1522
mp 373 13001 1522
intro 13002
mp 468 1522 1522
intro 13004
intro 13005
mp 470 1522 13006
intro 13007
dne 13008
mp 468 13003 13009
intro 13010
mp 456 1522 1522
intro 13012
intro 13013
mp 470 1522 13014
intro 13015
dne 13016
mp 456 13011 13017
intro 13018
mp 471 1522 1522
intro 13020
intro 13021
mp 473 1522 13022
intro 13023
dne 13024
mp 471 13019 13025
intro 13026
mp 473 1522 4046
intro 13028
dne 13029
mp 373 13027 13030
intro 13031
mp 474 1522 1522
intro 13033
intro 13034
mp 476 1522 13035
intro 13036
dne 13037
mp 474 13032 13038
intro 13039
mp 476 1522 4062
intro 13041
dne 13042
mp 356 13040 13043
intro 13044
mp 477 13045 1522
mp 12942 1522 13046
intro 13047
gen 13048
mp 479 1522 13049
intro 13050
dne 13051
mp 12941 1522 13052
intro 13053
gen 13054
mp 482 1522 13055
intro 13056
dne 13057
intro 13058
gen 13059
mp 486 12940 13060
intro 13061
= 5 0
= 17 0
= 224 2258
imp 13065 89
all 13066
imp 13067 89
+ 2263 127
= 112 13069
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
imp 13068 13074
imp 13075 89
imp 2827 3487
imp 13076 13077
= 169 11888
imp 13079 89
all 13080
imp 13081 89
+ 11893 17
= 127 13083
imp 13084 89
all 13085
imp 13086 89
imp 13087 89
imp 13082 13088
imp 13089 89
= 7 11888
imp 13091 89
all 13092
imp 13093 89
+ 11893 5
= 127 13095
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
imp 13094 13100
imp 13101 89
imp 13102 104
imp 13090 13103
all 13104
spec 337 0 12997
spec 13105 17 13106
spec 13078 0 13107
mp 431 13108 1522
mp 356 13109 1522
intro 13110
mp 431 1522 1522
intro 13112
intro 13113
mp 433 1522 13114
intro 13115
dne 13116
mp 431 13111 13117
intro 13118
mp 418 1522 1522
intro 13120
intro 13121
mp 433 1522 13122
intro 13123
dne 13124
mp 418 13119 13125
intro 13126
mp 434 1522 1522
intro 13128
intro 13129
mp 436 1522 13130
intro 13131
dne 13132
mp 434 13127 13133
intro 13134
mp 436 1522 4046
intro 13136
dne 13137
mp 373 13135 13138
intro 13139
mp 437 1522 1522
intro 13141
intro 13142
mp 439 1522 13143
intro 13144
dne 13145
mp 437 13140 13146
intro 13147
mp 439 1522 4062
intro 13149
dne 13150
mp 356 13148 13151
intro 13152
mp 440 13153 1522
mp 13064 1522 13154
intro 13155
gen 13156
mp 442 1522 13157
intro 13158
dne 13159
mp 13063 1522 13160
intro 13161
gen 13162
mp 445 1522 13163
intro 13164
dne 13165
intro 13166
gen 13167
mp 448 13062 13168
intro 13169
+ 975 17
= 13171 225
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
imp 312 13176
imp 13177 89
+ 5781 112
= 13179 567
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
imp 5585 13184
imp 13185 89
+ 5781 5
= 13187 567
imp 13188 89
all 13189
imp 13190 89
imp 13191 89
imp 3228 13192
imp 13193 89
imp 13194 5214
imp 13186 13195
+ 5793 17
= 13197 515
imp 13198 89
all 13199
imp 13200 89
imp 13201 89
imp 4949 13202
imp 13203 89
= 7 4945
imp 13205 89
all 13206
imp 13207 89
+ 5793 5
= 13209 515
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
imp 13208 13214
imp 13215 89
imp 13216 104
imp 13204 13217
all 13218
= 252 655
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
imp 250 13224
imp 13225 89
= 264 655
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
imp 263 13231
imp 13232 89
imp 13233 104
imp 13226 13234
all 13235
all 13236
spec 276 127 1522
spec 13237 278 13238
spec 13219 5 13239
spec 13196 1 13240
imp 3237 13194
+ 5815 5
= 13243 515
imp 13244 89
all 13245
imp 13246 89
imp 13247 89
imp 1022 13248
imp 13249 89
imp 1031 13250
all 13251
= 655 285
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
imp 283 13257
imp 13258 89
= 294 655
imp 13260 89
all 13261
imp 13262 89
imp 13263 89
imp 283 13264
imp 13265 89
imp 13259 13266
all 13267
all 13268
spec 305 127 1522
spec 13269 112 13270
spec 13252 17 13271
spec 13242 5 13272
mp 321 13273 1522
mp 13178 13241 13274
spec 13242 1 13272
mp 333 13276 1522
mp 12632 13275 13277
intro 13278
intro 13279
gen 13280
gen 13281
gen 13282
gen 13283
gen 13284
mp 340 13170 13285
intro 13286
mp 291 1522 12682
intro 13288
dne 13289
mp 283 1522 13290
spec 13173 1 1522
= 12694 1
subst 13293 285 127 5524 12701
mp 295 13292 13294
intro 13295
mp 13175 1522 13296
intro 13297
gen 13298
mp 288 5514 13299
intro 13300
dne 13301
mp 298 13291 13302
intro 13303
intro 13304
gen 13305
gen 13306
gen 13307
gen 13308
mp 306 13287 13309
intro 13310
imp 236 89
all 13312
= 232 12840
= 6167 2600
imp 13315 11298
= 6396 13
= 225 5
imp 13317 13318
all 13319
spec 46 112 1522
spec 13320 17 13321
spec 13316 231 13322
+ 2123 127
= 13324 1
+ 9019 112
+ 2123 112
= 13326 13327
imp 843 5214
imp 121 13329
spec 214 5 1522
spec 13330 1 13331
= 419 226
imp 13333 89
all 13334
imp 13335 89
= 224 568
imp 13337 89
all 13338
imp 13339 89
+ 664 112
= 13341 567
+ 9019 127
= 13343 567
imp 13344 204
imp 13342 13345
imp 13340 13346
= 1554 516
imp 13348 89
all 13349
imp 13350 89
+ 569 127
= 13352 515
* 568 1
+ 13354 225
= 13355 515
imp 13356 204
imp 13353 13357
imp 13351 13358
all 13359
= 1590 725
imp 13361 89
all 13362
imp 13363 89
+ 1591 225
= 13365 655
* 516 1
+ 13367 17
= 13368 655
imp 13369 204
imp 13366 13370
imp 13364 13371
all 13372
all 13373
= 224 599
imp 13375 89
all 13376
imp 13377 89
+ 1699 112
= 13379 558
* 725 1
+ 13381 17
= 13382 558
imp 13383 204
imp 13380 13384
imp 13378 13385
all 13386
all 13387
all 13388
= 232 1379
= 235 1379
imp 13391 204
imp 13390 13392
imp 230 13393
all 13394
all 13395
all 13396
all 13397
spec 244 225 1522
spec 13398 127 13399
spec 13389 17 13400
spec 13374 112 13401
spec 13360 1 13402
spec 13347 5 13403
mp 13336 13404 1522
mp 236 13405 1522
mp 233 13406 1522
mp 108 13332 13407
= 1554 568
imp 13409 89
all 13410
imp 13411 89
= 13324 567
= 13326 567
imp 13414 843
imp 13413 13415
imp 13412 13416
= 1590 516
imp 13418 89
all 13419
imp 13420 89
+ 569 225
= 13422 515
+ 13354 127
= 13424 515
imp 13425 204
imp 13423 13426
imp 13421 13427
all 13428
= 3585 725
imp 13430 89
all 13431
imp 13432 89
+ 1591 567
= 13434 655
imp 13435 13370
imp 13433 13436
all 13437
all 13438
spec 13389 112 13400
spec 13439 17 13440
spec 13429 5 13441
spec 13417 1 13442
mp 230 13443 1522
mp 233 13444 1522
mp 236 13445 1522
mp 204 13408 13446
subst 5248 5 1 13447 5250
subst 8119 1 5 13448 8121
refl 12840
law 13450
subst 13328 5 1 13449 13451
= 1 13341
refl 235
law 13454
subst 13453 235 225 1522 13455
subst 3613 235 12840 13452 13456
subst 13325 225 12840 13457 1522
mp 13314 13323 13458
mp 11095 1522 13459
intro 13460
gen 13461
mp 13313 1522 13462
intro 13463
dne 13464
mp 37 1522 13465
intro 13466
gen 13467
mp 255 1522 13468
intro 13469
dne 13470
intro 13471
mp 268 1522 1522
intro 13473
intro 13474
mp 270 1522 13475
intro 13476
dne 13477
mp 268 13472 13478
intro 13479
mp 270 1522 12917
intro 13481
dne 13482
mp 263 13480 13483
intro 13484
mp 271 13485 1522
intro 13486
mp 256 1522 1522
intro 13488
intro 13489
mp 258 1522 13490
intro 13491
dne 13492
mp 256 13487 13493
intro 13494
mp 250 1522 1522
intro 13496
intro 13497
mp 258 1522 13498
intro 13499
dne 13500
mp 250 13495 13501
intro 13502
mp 259 13503 1522
intro 13504
intro 13505
gen 13506
gen 13507
gen 13508
gen 13509
mp 277 13311 13510
intro 13511
s 13324
+ 13513 1
= 13514 13324
imp 13515 89
all 13516
imp 13517 89
spec 181 232 1522
+ 13341 1
= 13520 13324
imp 13521 89
all 13522
imp 13523 89
= 13514 13341
imp 13525 89
all 13526
imp 13527 89
+ 11965 225
s 13529
+ 13530 1
* 568 17
+ 13532 127
= 13531 13533
imp 13534 89
all 13535
imp 13536 89
+ 13533 1
= 13538 5
imp 13539 89
all 13540
imp 13541 89
= 13531 5
imp 13543 89
all 13544
imp 13545 89
imp 13542 13546
imp 13537 13547
+ 12418 567
s 13549
+ 13550 1
= 13551 17
imp 13552 89
all 13553
imp 13554 89
= 13551 5
imp 13556 89
all 13557
imp 13558 89
imp 108 13559
imp 13555 13560
all 13561
s 232
spec 125 13563 1522
spec 13562 235 13564
spec 13548 232 13565
+ 2123 226
+ 13567 1
= 13568 13341
imp 13569 89
all 13570
imp 13571 89
= 13514 13567
imp 13573 89
all 13574
imp 13575 89
+ 11965 568
= 13531 13577
imp 13578 89
all 13579
imp 13580 89
+ 13577 1
= 13582 5
imp 13583 89
all 13584
imp 13585 89
imp 13586 13546
imp 13581 13587
spec 13562 12876 13564
spec 13588 235 13589
+ 2123 223
+ 13591 1
= 13592 13567
imp 13593 89
all 13594
imp 13595 89
= 13514 13591
imp 13597 89
all 13598
imp 13599 89
+ 11965 226
= 13531 13601
imp 13602 89
all 13603
imp 13604 89
+ 13601 1
= 13606 5
imp 13607 89
all 13608
imp 13609 89
imp 13610 13546
imp 13605 13611
+ 231 246
spec 13562 13613 13564
spec 13612 12876 13614
= 13563 13613
= 13513 1
imp 13617 13546
spec 110 13563 1522
spec 13618 13613 13619
= 1 13591
addS 231 112
law 13622
refl 13613
law 13624
subst 13621 13613 13563 13623 13625
mp 13616 13620 13626
mp 13600 13615 13627
+ 2123 1
= 13629 2123
imp 13630 89
all 13631
imp 13632 89
+ 11965 1
= 13634 11965
imp 13635 89
all 13636
imp 13637 89
+ 11965 5
= 13606 13639
imp 13640 89
all 13641
imp 13642 89
imp 3429 13643
imp 13638 13644
+ 12418 1
= 13646 12418
imp 13647 89
all 13648
imp 13649 89
+ 12418 17
+ 13651 1
+ 12418 5
= 13652 13653
imp 13654 89
all 13655
imp 13656 89
imp 108 13657
imp 13650 13658
all 13659
+ 12468 1
= 13661 112
imp 13662 89
all 13663
imp 13664 89
+ 12468 17
+ 13666 1
= 13667 135
imp 13668 89
all 13669
imp 13670 89
imp 108 13671
imp 13665 13672
all 13673
all 13674
spec 144 231 1522
spec 13675 231 13676
spec 13660 246 13677
spec 13645 223 13678
spec 92 231 1522
mp 13633 13679 13680
mp 230 13681 1522
mp 13596 13628 13682
mp 13576 13590 13683
+ 664 1
= 13685 13341
imp 13686 89
all 13687
imp 13688 89
= 13568 664
imp 13690 89
all 13691
imp 13692 89
= 13582 13532
imp 13694 89
all 13695
imp 13696 89
+ 13532 1
= 13698 5
imp 13699 89
all 13700
imp 13701 89
imp 13702 13586
imp 13697 13703
+ 12418 516
+ 13705 1
= 13706 17
imp 13707 89
all 13708
imp 13709 89
= 13706 5
imp 13711 89
all 13712
imp 13713 89
imp 108 13714
imp 13710 13715
all 13716
spec 125 12876 1522
spec 13717 234 13718
spec 13704 235 13719
* 226 168
+ 13721 1
= 13722 664
imp 13723 89
all 13724
imp 13725 89
= 13568 13721
imp 13727 89
all 13728
imp 13729 89
* 568 246
= 13582 13731
imp 13732 89
all 13733
imp 13734 89
+ 13731 1
= 13736 5
imp 13737 89
all 13738
imp 13739 89
imp 13740 13586
imp 13735 13741
spec 13717 12872 13718
spec 13742 234 13743
= 12876 12872
= 13567 1
imp 13746 13586
spec 110 12876 1522
spec 13747 12872 13748
= 1 13721
mulS 223 5
law 13751
refl 12872
law 13753
subst 13750 12872 12876 13752 13754
mp 13745 13749 13755
mp 13730 13744 13756
= 1554 226
imp 13758 89
all 13759
imp 13760 89
= 1590 568
imp 13762 89
all 13763
imp 13764 89
= 13736 569
imp 13766 89
all 13767
imp 13768 89
imp 4836 13769
imp 13765 13770
= 3585 516
imp 13772 89
all 13773
imp 13774 89
* 516 17
+ 13776 1
= 13777 1591
imp 13778 89
all 13779
imp 13780 89
imp 108 13781
imp 13775 13782
all 13783
+ 725 1
= 13785 112
imp 13786 89
all 13787
imp 13788 89
* 725 17
+ 13790 1
= 13791 148
imp 13792 89
all 13793
imp 13794 89
imp 108 13795
imp 13789 13796
all 13797
all 13798
spec 157 223 1522
spec 13799 223 13800
spec 13784 6 13801
spec 13771 1 13802
spec 92 223 1522
mp 13761 13803 13804
mp 186 13805 1522
mp 13726 13757 13806
mp 13693 13720 13807
= 235 235
spec 13687 17 1522
mp 13809 13810 13455
intro 13811
mp 13689 13808 13812
mp 13572 13684 13813
mp 13528 13566 13814
= 235 232
= 13341 1
imp 13817 13542
spec 110 235 1522
spec 13818 232 13819
= 1 13324
refl 232
law 13822
subst 13821 232 225 1522 13823
subst 13817 225 232 13824 1522
mp 13816 13820 13825
mp 13524 13815 13826
mp 13518 13519 13827
intro 13828
imp 204 89
spec 221 1 1522
spec 220 5 13831
mp 13830 13832 1522
mp 186 13829 13833
intro 13834
dne 13835
intro 13836
intro 13837
intro 13838
gen 13839
gen 13840
gen 13841
gen 13842
gen 13843
gen 13844
mp 245 13512 13845
intro 13846
imp 8119 89
spec 209 5 8101
imp 851 843
spec 206 5 1522
spec 13850 1 13851
mp 200 13852 1522
mp 204 13849 13853
spec 10677 1 10678
subst 8119 1 5 1522 8121
mp 104 13855 13856
mp 108 1522 13857
intro 13858
mp 13848 13854 13859
intro 13860
gen 13861
gen 13862
mp 222 13847 13863
intro 13864
spec 4845 1 4846
spec 7864 5 13866
spec 5217 1 5218
mp 108 13868 1522
mp 187 13869 1522
mp 186 13867 13870
mp 204 13871 1522
mp 4827 4828 13872
intro 13873
dne 13874
intro 13875
intro 13876
gen 13877
gen 13878
mp 215 13865 13879
intro 13880
mp 192 10407 1522
= 224 112
imp 13883 89
all 13884
imp 13885 89
spec 13884 1 1522
+ 223 5
= 13888 1
= 1 133
refl 135
law 13891
subst 13890 135 17 1522 13892
subst 3535 17 135 13893 3537
= 13888 128
+ 51 2600
+ 112 193
+ 127 6
= 1 13898
= 13898 1
+ 112 341
+ 127 6382
= 13902 1
+ 51 113
+ 51 4373
= 13905 341
spec 6621 1 6622
refl 13904
law 13908
subst 13906 113 2600 13907 13909
+ 127 341
+ 51 128
= 13911 13912
spec 6633 51 6634
spec 13913 1 13914
subst 13903 13904 13896 13910 13915
= 13898 128
refl 13897
law 13918
subst 13917 193 341 8890 13919
subst 13900 13901 13896 13916 13920
subst 13899 13897 13896 13921 13919
+ 7026 1
+ 6363 5
= 13924 1
+ 6363 1
= 13926 13912
spec 8274 112 8275
spec 13927 1 13928
subst 13925 13904 13896 13910 13929
= 13888 13
refl 419
law 13932
subst 13931 246 7026 7252 13933
subst 13889 13923 13896 13930 13934
subst 13889 13896 13897 13922 13935
subst 13895 193 5 9646 13936
subst 13889 135 17 13894 13937
mp 7859 13887 13938
intro 13939
mp 13886 1522 13940
intro 13941
gen 13942
mp 196 13882 13943
intro 13944
dne 13945
mp 7862 1522 13946
intro 13947
= 112 113
= 1 7238
refl 8846
law 13951
subst 13950 8846 17 9263 13952
subst 13949 0 1 10414 13953
subst 3487 25 5 1522 13954
mp 37 1522 13955
intro 13956
dne 13957
mp 7862 1522 13958
intro 13959
mp 192 13948 13960
intro 13961
dne 13962
mp 7862 1522 13963
intro 13964
gen 13965
mp 107 1522 13966
intro 13967
dne 13968
intro 13969
intro 13970
gen 13971
gen 13972
mp 211 13881 13973
intro 13974
imp 186 89
= 8 168
imp 13977 89
all 13978
imp 13979 89
imp 13976 13980
all 13981
imp 206 13982
all 13983
imp 97 89
imp 13985 10442
all 13986
ind 206
mp 97 1522 7870
intro 13989
dne 13990
intro 13991
gen 13992
mp 13987 13988 13993
= 25 246
imp 13995 89
all 13996
imp 13997 89
spec 175 1 1522
spec 174 17 13999
imp 10504 888
spec 14001 1 1522
imp 1064 3500
spec 175 17 1522
spec 14003 1 14004
mp 121 14005 1522
subst 3419 193 5 9646 14006
mp 7862 1522 14007
intro 14008
mp 851 14002 14009
mp 843 14000 14010
subst 10500 193 5 9646 14011
mp 13998 1522 14012
intro 14013
gen 14014
mp 196 13882 14015
intro 14016
dne 14017
mp 13980 1522 14018
intro 14019
spec 97 6 1522
subst 10425 0 1 10414 14021
mp 13980 1522 14022
intro 14023
mp 192 14020 14024
intro 14025
dne 14026
intro 14027
gen 14028
intro 14029
gen 14030
mp 13984 13994 14031
mp 207 13975 14032
intro 14033
= 193 0
imp 14035 89
= 6 193
imp 14037 89
all 14038
imp 14039 89
imp 14036 14040
imp 198 14041
all 14042
= 0 0
imp 14044 89
= 0 193
imp 14046 89
all 14047
imp 14048 89
imp 14045 14049
ind 198
refl 0
law 14052
mp 14044 1522 14053
intro 14054
dne 14055
intro 14056
mp 14050 14051 14057
= 193 193
spec 14038 1 1522
refl 193
law 14061
mp 14059 14060 14062
intro 14063
intro 14064
intro 14065
gen 14066
mp 14043 14058 14067
mp 199 14034 14068
intro 14069
mp 186 13867 1522
spec 110 1 1522
spec 109 5 14072
subst 5248 5 1 1522 5250
mp 8119 14073 14074
mp 204 14071 14075
mp 4827 4828 14076
intro 14077
intro 14078
gen 14079
gen 14080
mp 190 14070 14081
intro 14082
nz 1
law 14084
+ 5 193
= 14086 8844
+ 1 6
= 14088 8876
= 6 0
imp 14089 14090
+ 1 168
= 14092 13
= 168 5
imp 14093 14094
all 14095
spec 46 193 1522
spec 14096 0 14097
spec 14091 5 14098
+ 17 6
= 14100 1
= 1 8846
refl 8844
law 14103
subst 14102 8844 5 8850 14104
subst 8822 5 8844 14105 1522
+ 17 6382
= 14107 1
+ 17 341
= 14109 8832
spec 6474 51 6475
spec 14110 1 14111
subst 14108 7718 8819 8830 14112
= 14100 25
refl 14086
law 14115
subst 14114 193 341 8890 14116
subst 14101 7717 8819 14113 14117
subst 14101 8819 7 8865 14118
subst 14101 7 8844 14106 14119
mp 14087 14099 14120
mp 14035 14085 14121
mp 89 1522 14122
intro 14123
gen 14124
mp 179 1522 14125
intro 14126
dne 14127
intro 14128
gen 14129
mp 182 14083 14130
intro 14131
spec 10788 1 1522
+ 246 5
= 14134 193
= 1 135
refl 25
law 14137
subst 14136 25 5 1522 14138
subst 5248 5 25 14139 5250
= 14134 1
+ 51 42
s 25
= 1 2382
= 2382 1
+ 42 51
+ 5 112
+ 14147 51
= 14148 1
+ 1 8823
spec 7719 17 7721
+ 1 8841
+ 5 7234
= 14153 8
refl 14152
law 14155
subst 14154 8841 8823 9258 14156
+ 14147 1
= 14158 6472
spec 22 17 6163
spec 14159 51 14160
subst 14149 14152 14150 14157 14161
subst 14149 14150 14142 14151 14162
s 42
= 1 14148
+ 42 0
s 14166
+ 14147 0
s 14168
= 14169 193
add0 42
law 14171
refl 14167
law 14173
subst 14170 14166 42 14172 14174
addS 42 0
law 14176
subst 14149 14167 14164 14175 14177
refl 14146
law 14179
subst 14165 14146 14164 14178 14180
= 2382 193
spec 4569 1 4570
refl 14143
law 14184
subst 14182 25 42 14183 14185
subst 14145 14164 14146 14181 14186
subst 14145 14146 14142 14163 14187
subst 14144 14143 14142 14188 14185
+ 7026 5
= 14190 1
+ 51 135
= 14192 341
refl 8832
law 14194
subst 14193 25 42 14183 14195
= 13923 13904
spec 8274 17 8275
spec 14197 1 14198
subst 14191 8832 14142 14196 14199
= 14134 13
refl 169
law 14202
subst 14201 168 8823 9273 14203
subst 14141 8831 14142 14200 14204
subst 14141 14142 14143 14189 14205
subst 14135 25 5 14140 14206
mp 170 14133 14207
intro 14208
mp 10790 1522 14209
intro 14210
gen 14211
mp 107 1522 14212
intro 14213
dne 14214
intro 14215
gen 14216
gen 14217
mp 176 14132 14218
intro 14219
spec 130 1 1522
+ 113 5
= 14222 18
= 6949 113
= 4373 112
imp 14224 14225
= 4240 8
= 4239 5
imp 14227 14228
all 14229
spec 40 113 1522
spec 14230 17 14231
spec 14226 5 14232
+ 4373 17
= 14234 1
+ 1 14147
+ 133 5
= 1 14237
= 14237 1
+ 17 127
+ 14240 5
= 14241 1
+ 5 2600
spec 32 112 6490
+ 17 4373
= 14245 25
refl 6472
law 14247
subst 14246 113 2600 13907 14248
+ 14240 1
+ 17 128
= 14250 14251
spec 6120 112 6121
spec 14252 1 14253
subst 14242 6472 14243 14249 14254
subst 14242 14243 14236 14244 14255
= 14237 13
spec 6621 5 6622
refl 159
law 14259
subst 14257 135 14147 14258 14260
subst 14239 14158 14236 14256 14261
subst 14238 159 14236 14262 14260
+ 2600 5
+ 5 127
+ 14265 17
= 14266 1
+ 1 135
+ 5 133
= 14269 8
refl 14268
law 14271
subst 14270 135 14147 14258 14272
+ 14265 1
= 14274 6642
spec 22 112 6163
spec 14275 5 14276
subst 14267 14268 14236 14273 14277
= 14234 42
refl 14222
law 14280
subst 14279 113 2600 13907 14281
subst 14235 14264 14236 14278 14282
subst 14235 14236 159 14263 14283
subst 14235 159 18 1522 14284
mp 14223 14233 14285
mp 114 14221 14286
intro 14287
mp 132 1522 14288
intro 14289
gen 14290
mp 162 1522 14291
intro 14292
dne 14293
intro 14294
gen 14295
gen 14296
gen 14297
mp 167 14220 14298
intro 14299
* 225 112
+ 14301 1
= 14302 146
imp 14303 89
all 14304
imp 14305 89
* 567 127
+ 14307 1
= 14308 14301
imp 14309 89
all 14310
imp 14311 89
+ 6857 6728
+ 14301 14313
= 14314 146
spec 14310 14313 1522
+ 6882 64
+ 14307 14317
= 14318 7375
= 1 6003
refl 980
law 14321
subst 14320 980 127 1522 14322
subst 5521 127 980 14323 5523
* 6003 5
+ 6882 14325
+ 14307 14326
* 6003 1
= 14327 14328
= 1 4373
refl 113
law 14331
subst 14330 113 17 1522 14332
subst 3535 17 113 14333 3537
= 14327 1
+ 6857 6997
+ 6044 14336
+ 64 14337
* 980 113
* 6003 4373
= 1 14340
= 14340 1
+ 5 225
* 14343 2600
+ 17 567
* 14345 14265
= 14346 1
+ 64 6857
+ 6044 6997
+ 14348 14349
+ 6881 6882
* 127 567
+ 6063 14352
+ 14351 14353
= 14354 1
+ 6857 14349
+ 64 14356
+ 6882 14353
+ 6881 14358
= 14359 6900
+ 6882 6090
+ 6063 8259
= 14361 14362
spec 9317 6044 9318
spec 14363 6997 14364
refl 14357
law 14366
subst 14360 14356 14337 14365 14367
+ 14351 1
+ 6881 8259
= 14369 14370
spec 7017 6857 7018
spec 14371 14349 14372
subst 14355 14357 14338 14368 14373
* 5 2600
* 225 2600
+ 14375 14376
* 17 14265
* 567 14265
+ 14378 14379
= 14380 1
+ 14348 14376
+ 14351 14379
= 14383 14369
= 14379 1
+ 6379 14301
+ 6701 14307
= 14387 1
+ 6044 14301
+ 6063 14307
= 14390 6090
spec 6708 112 6709
refl 14389
law 14393
subst 14391 14301 6997 14392 14394
+ 1 14307
= 14387 14396
refl 14386
law 14398
subst 14397 6379 6044 6710 14399
subst 14388 14389 14349 14395 14400
* 567 8
+ 6701 6707
= 14402 14403
* 515 8
* 515 5
+ 14406 9461
= 14405 14407
all 14408
spec 74 225 1522
spec 14409 1 14410
spec 14404 112 14411
subst 14385 14386 14349 14401 14412
refl 14382
law 14414
subst 14384 14376 14349 14413 14415
+ 1 14379
= 14380 14417
= 14378 1
+ 59 6857
+ 69 6882
= 14421 9137
refl 14420
law 14423
subst 14422 59 64 8319 14424
spec 6231 1 6232
spec 72 112 14426
subst 14419 14420 14348 14425 14427
refl 14377
law 14429
subst 14418 14375 14348 14428 14430
subst 14381 14382 14350 14416 14431
* 14345 1
+ 70 6707
= 14433 14434
* 135 1
+ 817 59
= 14436 14437
all 14438
spec 80 5 1522
spec 14439 225 14440
spec 14435 2600 14441
subst 14347 14377 14350 14432 14442
subst 14347 14350 14338 14374 14443
* 14343 113
* 14345 4373
= 14446 14433
refl 14445
law 14448
subst 14447 113 2600 13907 14449
* 1 4373
= 14340 14451
spec 6325 5 6326
refl 14339
law 14454
subst 14452 980 14343 14453 14455
subst 14342 14445 14344 14450 14456
subst 14342 14344 14338 14444 14457
subst 14341 14339 14338 14458 14455
+ 6044 6857
+ 64 14460
+ 6997 14461
+ 6063 6882
+ 6881 14463
+ 14352 14464
= 14465 1
+ 6997 14460
+ 64 14467
+ 14352 14463
+ 6881 14469
= 14470 6900
= 14469 1
+ 6997 6857
+ 6044 14473
+ 14352 6882
+ 6063 14475
= 14476 6090
+ 14352 1
+ 1 14352
= 14478 14479
spec 15 6997 1522
spec 14480 6857 14481
refl 14474
law 14483
subst 14477 14473 14336 14482 14484
+ 14352 6090
+ 6063 14478
= 14486 14487
* 225 515
+ 14489 8
+ 14489 1
+ 5 14491
= 14490 14492
all 14493
spec 34 6997 1522
spec 14494 6044 14495
spec 14488 6857 14496
subst 14472 14474 14337 14485 14497
refl 14468
law 14499
subst 14471 14467 14337 14498 14500
+ 14352 6900
+ 6881 14478
= 14502 14503
spec 14494 64 14495
spec 14504 14460 14505
subst 14466 14468 14338 14501 14506
* 980 1
+ 6857 14508
+ 6997 14509
+ 14352 14326
= 14511 14478
= 14326 1
+ 64 6044
+ 6857 14514
+ 6881 6063
+ 6882 14516
= 14517 1
+ 6857 6044
+ 64 14519
+ 6882 6063
+ 6881 14521
= 14522 6900
spec 9138 6044 9139
refl 14520
law 14525
subst 14523 14519 14460 14524 14526
+ 6882 6900
= 14528 14370
spec 9317 64 9318
spec 14529 6044 14530
subst 14518 14520 14461 14527 14531
= 14326 8259
= 14325 1
* 14343 1
* 14345 5
= 14536 1
+ 59 6379
+ 69 6701
= 14539 1
+ 64 6379
+ 6881 6701
= 14542 6900
refl 14541
law 14544
subst 14543 6379 6044 6710 14545
= 14539 6714
refl 14538
law 14548
subst 14547 59 64 8319 14549
subst 14540 14541 14514 14546 14550
spec 14435 1 14441
subst 14537 14538 14514 14551 14552
= 14325 64
refl 14508
law 14555
subst 14554 980 14343 14453 14556
subst 14534 14535 14514 14553 14557
refl 14509
law 14559
subst 14533 14508 14514 14558 14560
subst 14513 14515 14461 14532 14561
refl 14510
law 14563
subst 14512 14509 14461 14562 14564
+ 1 14326
= 14327 14566
+ 14301 14509
refl 14568
law 14569
subst 14567 14301 6997 14392 14570
subst 14335 14510 14462 14565 14571
subst 14335 14462 14338 14507 14572
subst 14335 14338 14339 14459 14573
subst 14329 113 17 14334 14574
subst 14319 980 127 14324 14575
mp 14315 14316 14576
intro 14577
mp 14312 1522 14578
intro 14579
gen 14580
mp 116 1522 14581
intro 14582
dne 14583
mp 14306 1522 14584
intro 14585
gen 14586
mp 131 1522 14587
intro 14588
dne 14589
intro 14590
intro 14591
gen 14592
gen 14593
gen 14594
gen 14595
mp 158 14300 14596
intro 14597
+ 225 112
+ 14599 1
= 14600 133
imp 14601 89
all 14602
imp 14603 89
+ 567 127
+ 14605 1
= 14606 14599
imp 14607 89
all 14608
imp 14609 89
+ 14599 8
= 14611 133
spec 14608 8 1522
+ 14605 18
= 14614 2600
+ 6003 1
= 14614 14616
= 14614 1
+ 5 1934
+ 1 14619
+ 980 113
+ 6003 4373
= 1 14622
= 14622 1
+ 14343 2600
+ 14345 14265
= 14626 1
+ 1 1934
+ 5 14628
spec 32 1934 6490
+ 225 2600
+ 5 14631
+ 567 14265
+ 17 14633
= 14634 25
= 14633 1
+ 1 14599
+ 5 14605
= 14638 8
spec 6325 112 6326
refl 14637
law 14641
subst 14639 14599 1934 14640 14642
+ 567 8
+ 5 4303
= 14644 14645
+ 515 8
+ 5 4318
= 14647 14648
all 14649
spec 34 225 1522
spec 14650 1 14651
spec 14646 112 14652
subst 14636 14637 14628 14643 14653
refl 14632
law 14655
subst 14635 14631 14628 14654 14656
+ 14345 1
+ 17 4303
= 14658 14659
spec 6120 225 6121
spec 14660 2600 14661
subst 14627 14632 14629 14657 14662
subst 14627 14629 14620 14630 14663
+ 14343 113
+ 14345 4373
= 14666 14658
refl 14665
law 14668
subst 14667 113 2600 13907 14669
+ 1 4373
= 14622 14671
refl 14621
law 14673
subst 14672 980 14343 14453 14674
subst 14624 14665 14625 14670 14675
subst 14624 14625 14620 14664 14676
subst 14623 14621 14620 14677 14674
+ 1934 13
+ 127 567
+ 14680 3539
= 14681 1
+ 1 14343
+ 112 14683
+ 5 14345
+ 127 14685
= 14686 1
+ 112 14343
+ 1 14688
+ 127 14345
+ 5 14690
= 14691 8
+ 127 25
= 14693 14251
spec 6633 5 6634
spec 14694 225 14695
refl 14689
law 14697
subst 14692 14688 14619 14696 14698
spec 6643 14343 6644
subst 14687 14689 14620 14699 14700
+ 225 13
+ 112 14702
+ 567 3539
+ 127 14704
= 14705 128
= 14704 1
+ 1 980
+ 5 6003
= 14709 8
refl 14708
law 14711
subst 14710 980 14343 14453 14712
spec 14646 5 14652
subst 14707 14708 14683 14713 14714
refl 14703
law 14716
subst 14706 14702 14683 14715 14717
+ 14680 1
+ 127 4303
= 14719 14720
+ 980 1
= 14722 6630
all 14723
spec 23 112 1522
spec 14724 225 14725
spec 14721 13 14726
subst 14682 14703 14684 14718 14727
subst 14682 14684 14620 14701 14728
+ 1934 8
+ 14680 18
= 14731 14719
refl 14730
law 14733
subst 14732 8 13 6432 14734
+ 1 18
= 14614 14736
refl 14611
law 14738
subst 14737 14599 1934 14640 14739
subst 14618 14730 14679 14735 14740
subst 14618 14679 14620 14729 14741
subst 14618 14620 14621 14678 14742
subst 14617 113 17 14334 14743
subst 14615 980 127 14324 14744
mp 14612 14613 14745
intro 14746
mp 14610 1522 14747
intro 14748
gen 14749
mp 116 1522 14750
intro 14751
dne 14752
mp 14604 1522 14753
intro 14754
gen 14755
mp 131 1522 14756
intro 14757
dne 14758
intro 14759
intro 14760
gen 14761
gen 14762
gen 14763
gen 14764
mp 145 14598 14765
intro 14766
= 6641 17
spec 10700 8 1522
+ 225 18
= 14770 1
= 14770 13
= 1 4239
subst 14773 4373 112 1522 4380
subst 8057 112 4373 14774 11537
+ 1 14265
+ 4239 5
= 1 14777
= 14777 1
+ 4566 5
= 14780 1
+ 5 6167
spec 32 127 6490
+ 17 980
= 14784 25
spec 6397 1 6398
refl 6642
law 14787
subst 14785 128 6167 14786 14788
+ 4566 1
+ 17 4291
= 14790 14791
spec 6120 127 6121
spec 14792 1 14793
subst 14781 6642 14782 14789 14794
subst 14781 14782 14776 14783 14795
= 14777 13
spec 6397 5 6398
refl 6949
law 14799
subst 14797 4373 14265 14798 14800
subst 14779 14274 14776 14796 14801
subst 14778 6949 14776 14802 14800
+ 127 13
+ 225 3539
= 14805 1
+ 5 4239
= 14807 8
refl 14671
law 14809
subst 14808 4373 14265 14798 14810
all 14646
spec 34 127 1522
spec 14812 1 14813
spec 6632 5 14814
subst 14806 14671 14776 14811 14815
= 14770 4291
refl 6641
law 14818
subst 14817 8 13 6432 14819
subst 14771 14804 14776 14816 14820
subst 14771 14776 6949 14803 14821
subst 14772 4373 112 14775 14822
subst 14771 113 17 14334 14823
mp 14768 14769 14824
intro 14825
mp 10702 1522 14826
intro 14827
gen 14828
mp 116 1522 14829
intro 14830
dne 14831
mp 5667 1522 14832
intro 14833
gen 14834
mp 116 1522 14835
intro 14836
dne 14837
intro 14838
intro 14839
gen 14840
gen 14841
gen 14842
mp 126 14767 14843
intro 14844
= 8844 1
spec 106 0 1522
= 8846 1
subst 14848 5 1 1522 8850
mp 14846 14847 14849
intro 14850
intro 14851
gen 14852
gen 14853
mp 111 14845 14854
intro 14855
= 8871 193
spec 100 51 1522
= 1 6
subst 14859 193 341 8890 14062
subst 8875 341 193 14860 8873
mp 14857 14858 14861
intro 14862
gen 14863
mp 103 14856 14864
intro 14865
spec 95 1 1522
spec 3 1 1522
mp 3 14867 14868
intro 14869
gen 14870
mp 98 14866 14871
intro 14872
= 8876 1
spec 90 0 1522
mp 14874 14875 8880
intro 14876
gen 14877
mp 93 14873 14878
intro 14879
* 69 193
* 5 193
* 17 14882
= 14881 14883
imp 84 14884
all 14885
* 59 0
* 1 0
* 5 14888
= 14887 14889
ind 84
* 69 0
= 14892 1
* 5 0
* 17 0
= 14895 70
= 1 14894
mul0 1
law 14898
refl 14888
law 14900
subst 14897 14888 0 14899 14901
refl 14894
law 14903
subst 14896 0 14888 14902 14904
= 1 14895
mul0 5
law 14907
subst 14906 14894 0 14908 14904
subst 10408 14894 14889 14905 14909
mul0 59
law 14911
subst 14893 0 14889 14910 14912
mp 14890 14891 14913
* 873 6
= 14915 1
+ 82 69
* 873 5
+ 14918 873
= 14919 1
+ 83 69
+ 9568 873
= 14922 1
+ 59 5
* 17 14924
+ 69 17
* 112 14926
= 14927 817
* 17 6
= 1 14929
mulS 5 1
law 14931
refl 14882
law 14933
subst 14930 14882 14924 14932 14934
refl 14925
law 14936
subst 14928 14924 14882 14935 14937
= 1 14927
+ 69 1
* 112 14940
+ 9568 817
= 14941 14942
spec 7085 59 7086
spec 14943 5 14944
subst 14939 14925 14921 14945 14937
subst 14923 14925 14883 14938 14946
= 14919 8624
refl 14917
law 14949
subst 14948 82 83 1522 14950
subst 14920 14921 14883 14947 14951
mulS 69 1
law 14953
subst 14916 14917 14883 14952 14954
intro 14955
gen 14956
mp 14886 14914 14957
gen 14958
gen 14959
mp 87 14880 14960
intro 14961
* 3515 5
= 14963 1
* 1 18
* 5 3515
= 14966 1
+ 8227 64
+ 6857 6881
= 14969 1
+ 70 64
+ 148 6881
+ 148 1
= 14972 14973
spec 66 1 1522
spec 65 5 14975
refl 14971
law 14977
subst 14974 64 59 14976 14978
+ 1 6881
= 14969 14980
spec 65 17 14975
refl 14968
law 14983
subst 14981 8227 70 14982 14984
subst 14970 14971 77 14979 14985
* 5 113
+ 6857 59
= 14987 14988
spec 73 17 6268
spec 14989 5 14990
subst 14967 14968 77 14986 14991
* 3515 1
* 1 3515
= 14993 14994
spec 66 18 1522
spec 14995 1 14996
subst 14964 14965 77 14992 14997
gen 14998
gen 14999
gen 15000
mp 81 14962 15001
intro 15002
* 17 14086
* 17 193
+ 69 15005
= 15004 15006
imp 72 15007
all 15008
* 5 8876
+ 59 14894
= 15010 15011
ind 72
* 17 8844
= 15014 1
= 69 1
+ 59 0
+ 69 0
= 15018 14940
refl 15017
law 15020
subst 15019 0 14894 14909 15021
= 1 15018
add0 59
law 15024
subst 15023 15017 59 15025 15021
subst 15016 15017 15011 15022 15026
= 15014 70
refl 15010
law 15029
subst 15028 8876 1 8880 15030
subst 15015 59 15011 15027 15031
mp 15012 15013 15032
* 112 14100
= 15034 1
* 17 9
* 112 395
= 15037 1
+ 68 17
* 112 18
+ 15040 112
= 15041 1
+ 71 17
+ 873 148
+ 15044 112
= 15045 1
+ 70 17
+ 69 15047
+ 148 112
+ 873 15049
+ 873 1
= 15050 15051
* 112 6
= 1 15053
mulS 17 1
law 15055
refl 15005
law 15057
subst 15054 15005 15047 15056 15058
refl 15048
law 15060
subst 15052 15047 15005 15059 15061
+ 15044 1
+ 873 14973
= 15063 15064
+ 6852 5
+ 15066 1
+ 6852 8
= 15067 15068
all 15069
spec 23 69 1522
spec 15070 70 15071
spec 15065 17 15072
subst 15046 15048 15006 15062 15073
= 15041 2600
refl 15039
law 15076
subst 15075 68 71 1522 15077
subst 15042 15043 15006 15074 15078
mulS 17 8
law 15080
subst 15038 15039 15006 15079 15081
= 15034 817
addS 5 1
law 15084
refl 15004
law 15086
subst 15083 14086 9 15085 15087
subst 15035 15036 15006 15082 15088
intro 15089
gen 15090
mp 15009 15033 15091
gen 15092
gen 15093
mp 75 15003 15094
intro 15095
= 14882 12619
imp 65 15097
all 15098
= 14888 48
ind 65
= 14894 1
* 0 5
= 1 15103
spec 49 1 1522
refl 48
law 15106
subst 15104 48 0 15105 15107
subst 15102 0 48 15108 14899
mp 15100 15101 15109
= 14929 1
= 14926 1
+ 64 5
* 6 17
= 1 15114
spec 62 1 1522
spec 61 5 15116
refl 12619
law 15118
subst 15115 12619 15113 15117 15119
= 14926 42
refl 14924
law 15122
subst 15121 59 64 1522 15123
subst 15112 15113 12619 15120 15124
subst 15111 14924 12619 15125 14932
intro 15126
gen 15127
mp 15099 15110 15128
gen 15129
mp 67 15096 15130
intro 15131
* 6 193
+ 14882 193
= 15133 15134
imp 61 15135
all 15136
+ 14888 0
= 12759 15138
ind 61
= 12763 1
+ 14894 0
= 1 15142
add0 14888
law 15144
refl 15138
law 15146
subst 15143 15138 14888 15145 15147
subst 10408 14888 15138 15148 14902
subst 15141 0 15138 15149 12767
mp 15139 15140 15150
* 168 6
= 15152 1
+ 9102 168
= 15154 1
+ 60 6
+ 69 5
+ 15157 168
= 15158 1
+ 60 5
s 15160
+ 15157 17
s 15162
= 15163 1
+ 14924 1
s 15165
+ 14926 5
s 15167
= 15168 1
+ 14924 193
+ 14926 6
= 15171 14088
refl 15170
law 15173
subst 15172 14924 14882 14935 15174
= 1 15171
addS 14924 1
law 15177
subst 15176 15170 15166 15178 15174
subst 15169 15170 15134 15175 15179
= 15163 193
+ 15157 1
+ 14940 5
= 15182 15183
+ 963 1
+ 15051 5
= 15185 15186
all 15187
spec 29 59 1522
spec 15188 1 15189
spec 15184 5 15190
refl 15161
law 15192
subst 15181 15160 15165 15191 15193
subst 15164 15166 15134 15180 15194
addS 60 5
law 15196
subst 15159 15161 15134 15195 15197
= 15154 14092
subst 15199 58 60 1522 12888
subst 15155 15156 15134 15198 15200
mulS 6 1
law 15202
subst 15153 12886 15134 15201 15203
intro 15204
gen 15205
mp 15137 15151 15206
gen 15207
mp 63 15132 15208
intro 15209
* 51 193
= 15211 193
imp 56 15212
all 15213
* 51 0
= 15215 0
ind 56
mul0 51
law 15218
mp 15216 15217 15219
* 51 6
= 15221 1
+ 55 51
+ 342 51
= 15224 1
+ 55 0
s 15226
+ 342 0
s 15228
= 15229 1
s 55
= 343 193
refl 15231
law 15233
subst 15232 55 1 1522 15234
= 15229 193
add0 55
law 15237
refl 15227
law 15239
subst 15236 15226 55 15238 15240
subst 15230 15231 193 15235 15241
addS 55 0
law 15243
subst 15225 15227 193 15242 15244
mulS 51 1
law 15246
subst 15222 15223 193 15245 15247
intro 15248
gen 15249
mp 15214 15220 15250
mp 57 15210 15251
intro 15252
= 6214 1
+ 14888 1
+ 14894 5
= 15256 1
= 15256 13
refl 15255
law 15259
subst 15258 14888 0 14899 15260
subst 15257 2 1 14868 15261
mulS 1 0
law 15263
subst 15254 15255 1 15262 15264
gen 15265
mp 54 15253 15266
intro 15267
* 0 193
= 15269 0
imp 49 15270
all 15271
* 0 0
= 15273 0
ind 49
mul0 0
law 15276
mp 15274 15275 15277
* 0 6
= 15279 1
+ 48 0
+ 15103 0
= 15282 1
add0 48
law 15284
subst 15283 48 0 1522 15285
mulS 0 1
law 15287
subst 15280 15281 0 15286 15288
intro 15289
gen 15290
mp 15272 15278 15291
mp 50 15268 15292
intro 15293
= 113 25
imp 15295 11095
= 128 8
= 127 5
imp 15297 15298
all 15299
spec 40 17 1522
spec 15300 5 15301
spec 15296 1 15302
= 135 1
= 14147 1
spec 14 5 8872
subst 15305 13 8 15306 1522
subst 15304 42 8 15307 14183
mp 36 15303 15308
intro 15309
gen 15310
gen 15311
gen 15312
mp 47 15294 15313
intro 15314
+ 17 193
= 15316 14086
imp 15317 37
imp 38 15318
all 15319
= 8844 8876
imp 15321 104
ind 38
subst 14848 8876 1 8880 1522
subst 5214 8844 1 15324 14105
intro 15325
mp 15322 15323 15326
= 14143 9
inj 25 8
law 15329
+ 112 6
= 15331 1
subst 15332 14086 9 15085 1522
= 1 15331
addS 17 1
law 15335
refl 15316
law 15337
subst 15334 15316 14143 15336 15338
subst 14145 15316 9 15333 15339
mp 15328 15330 15340
mp 36 1522 15341
intro 15342
intro 15343
gen 15344
mp 15320 15327 15345
gen 15346
gen 15347
mp 41 15315 15348
intro 15349
+ 112 18
= 15351 1
+ 3515 5
= 15353 1
+ 3539 1
+ 17 112
+ 15356 1
= 15357 6927
spec 6120 17 6121
spec 15358 1 15359
= 15353 13
spec 4569 5 4570
refl 19
law 15363
subst 15361 18 3539 15362 15364
subst 15354 15355 31 15360 15365
= 1 15353
+ 3515 1
= 15368 6926
spec 6951 5 6952
spec 15369 1 15370
subst 15367 19 20 15371 15364
subst 15352 19 31 15366 15372
gen 15373
gen 15374
gen 15375
mp 35 15350 15376
intro 15377
+ 17 13
+ 135 17
= 1 15380
spec 6951 1 6952
spec 6119 5 15382
refl 26
law 15384
subst 15381 26 15379 15383 15385
= 15351 113
refl 20
law 15388
subst 15387 8 13 6432 15389
subst 15352 15379 26 15386 15390
subst 15354 20 26 15391 15371
gen 15392
gen 15393
gen 15394
mp 30 15378 15395
intro 15396
+ 18 193
+ 17 14086
= 15398 15399
imp 21 15400
all 15401
+ 8 0
+ 5 8876
= 15403 15404
ind 21
+ 18 0
= 15407 1
= 18 25
= 1 8844
refl 8876
law 15411
subst 15410 8876 1 8880 15412
subst 15409 1 8876 15413 11608
add0 8
law 15415
subst 15408 8 15404 15414 15416
mp 15405 15406 15417
+ 3515 6
= 15419 1
s 19
s 15353
= 15422 1
s 20
s 15351
= 15425 1
+ 17 9
+ 112 395
= 15428 113
= 1 14100
subst 15430 14086 9 15085 14116
refl 15427
law 15432
subst 15429 9 14086 15431 15433
= 1 15428
addS 17 8
law 15436
subst 15435 15427 15424 15437 15433
subst 15426 15427 15399 15434 15438
= 15422 193
refl 15421
law 15441
subst 15440 19 20 1522 15442
subst 15423 15424 15399 15439 15443
addS 18 1
law 15445
subst 15420 15421 15399 15444 15446
intro 15447
gen 15448
mp 15402 15418 15449
gen 15450
gen 15451
mp 24 15397 15452
intro 15453
= 14086 8814
imp 14 15455
all 15456
= 8876 2
ind 14
+ 0 5
= 1 15460
refl 2
law 15462
subst 15461 2 1 14868 15463
subst 14846 1 2 15464 8880
mp 15458 15459 15465
= 395 1
s 13
= 1 8817
spec 11 1 1522
spec 10 5 15470
subst 15469 8814 15468 15471 8892
= 395 193
refl 9
law 15474
subst 15473 8 13 1522 15475
subst 15467 15468 8814 15472 15476
subst 14101 9 8814 15477 15085
intro 15478
gen 15479
mp 15457 15466 15480
gen 15481
mp 16 15454 15482
intro 15483
+ 6 193
s 14086
= 15485 15486
imp 10 15487
all 15488
+ 193 0
= 15490 8877
ind 10
+ 6 0
= 15493 1
subst 14037 1 8876 15413 14062
add0 193
law 15496
subst 15494 193 8877 15495 15497
mp 15491 15492 15498
+ 168 6
= 15500 1
s 7
s 8820
= 15503 1
s 9
s 395
= 15506 193
refl 15505
law 15508
subst 15507 9 14086 15431 15509
= 15503 193
refl 15502
law 15512
subst 15511 7 9 1522 15513
subst 15504 15505 15486 15510 15514
addS 6 1
law 15516
subst 15501 15502 15486 15515 15517
intro 15518
gen 15519
mp 15489 15499 15520
gen 15521
mp 12 15484 15522
intro 15523
+ 0 193
= 15525 193
imp 3 15526
all 15527
+ 0 0
= 15529 0
ind 3
add0 0
law 15532
mp 15530 15531 15533
+ 0 6
= 15535 1
s 2
s 15460
= 15538 193
refl 15537
law 15540
subst 15539 2 1 1522 15541
addS 0 1
law 15543
subst 15536 15537 193 15542 15544
intro 15545
gen 15546
mp 15528 15534 15547
mp 4 15524 15548"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = (Nat.succ n0)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n1 + n2))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = (Nat.succ n0))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n2))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = (Nat.succ (Nat.succ n0)))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n5))) + n3))))))))) → (n3 = (n1 + n2))))))))) :=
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
