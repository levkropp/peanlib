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
* 4 2
= 183 39
imp 184 8
all 185
imp 186 8
= 183 12
imp 188 8
all 189
imp 190 8
= 2 1
imp 191 192
imp 187 193
all 194
imp 182 195
imp 141 196
all 197
all 198
all 199"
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
= 55 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 7 17
imp 226 89
all 227
imp 228 89
imp 210 229
all 230
all 231
s 137
+ 233 1
v n5
s 235
= 234 236
imp 237 89
all 238
imp 239 89
* 233 5
+ 241 122
= 242 235
* 233 1
+ 244 17
= 245 235
imp 246 214
imp 243 247
imp 240 248
all 249
all 250
all 251
all 252
all 253
all 254
s 122
= 179 256
imp 257 89
all 258
imp 259 89
* 256 1
+ 261 17
= 262 137
imp 263 89
all 264
imp 265 89
imp 266 89
imp 260 267
imp 268 89
= 7 256
imp 270 89
all 271
imp 272 89
+ 261 5
= 274 137
imp 275 89
all 276
imp 277 89
imp 278 89
imp 273 279
imp 280 89
imp 281 114
imp 269 282
all 283
all 284
all 285
all 286
* 178 122
s 288
= 7 289
imp 290 89
all 291
imp 292 89
* 1 289
+ 294 5
= 137 295
imp 296 89
all 297
imp 298 89
imp 299 89
imp 293 300
imp 301 89
* 289 1
+ 303 5
= 304 137
imp 305 89
all 306
imp 307 89
imp 308 89
imp 293 309
imp 310 89
imp 302 311
all 312
all 313
all 314
all 315
* 256 137
s 317
= 179 318
imp 319 89
all 320
imp 321 89
* 1 318
+ 323 17
= 235 324
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
= 7 318
imp 332 89
all 333
imp 334 89
+ 323 5
= 235 336
imp 337 89
all 338
imp 339 89
imp 340 89
imp 335 341
imp 342 89
imp 343 114
imp 331 344
all 345
all 346
all 347
all 348
all 349
+ 51 1
* 51 5
s 352
= 351 353
imp 354 89
all 355
imp 356 89
* 1 353
+ 358 0
= 17 359
imp 360 89
all 361
imp 362 89
imp 363 89
imp 357 364
imp 365 89
s 51
+ 367 1
* 367 5
s 369
= 368 370
imp 371 89
all 372
imp 373 89
* 1 370
+ 375 51
= 17 376
imp 377 89
all 378
imp 379 89
imp 380 89
imp 374 381
imp 382 89
s 256
+ 384 1
= 385 51
imp 386 89
all 387
imp 388 89
* 384 137
s 390
= 7 391
imp 392 89
all 393
imp 394 89
* 1 391
+ 396 5
= 235 397
imp 398 89
all 399
imp 400 89
imp 401 89
imp 395 402
imp 403 89
s 18
+ 405 1
s 384
* 407 137
s 408
= 406 409
imp 410 89
all 411
imp 412 89
* 1 409
+ 414 18
= 235 415
imp 416 89
all 417
imp 418 89
imp 419 89
imp 413 420
imp 421 89
imp 404 422
imp 331 423
imp 389 424
all 425
all 426
all 427
+ 256 1
= 429 370
imp 430 89
all 431
imp 432 89
+ 375 122
= 17 434
imp 435 89
all 436
imp 437 89
imp 438 89
imp 433 439
imp 440 89
imp 441 89
imp 428 442
imp 443 89
imp 444 89
imp 383 445
imp 446 89
imp 447 89
imp 366 448
imp 449 89
imp 450 89
all 451
imp 452 89
imp 453 89
all 454
imp 455 89
= 1 51
imp 456 457
all 458
= 351 5
imp 460 89
all 461
imp 462 89
= 25 69
imp 464 89
all 465
imp 466 89
imp 463 467
all 468
all 469
= 70 5
imp 471 89
all 472
imp 473 89
imp 202 118
imp 474 475
all 476
all 477
= 48 5
imp 479 89
all 480
imp 481 89
imp 482 201
all 483
= 59 17
imp 485 89
all 486
imp 487 89
imp 488 114
imp 474 489
all 490
all 491
= 59 51
imp 493 89
all 494
imp 495 89
imp 496 457
all 497
= 385 0
imp 499 89
all 500
imp 501 89
imp 502 424
all 503
all 504
all 505
imp 366 89
imp 506 507
imp 508 89
imp 509 89
imp 383 510
imp 511 89
imp 512 89
imp 366 513
imp 514 89
imp 515 89
all 516
imp 517 89
imp 518 89
all 519
imp 520 89
= 351 6
imp 522 89
all 523
imp 524 89
all 525
imp 383 89
imp 428 527
imp 528 89
imp 529 89
imp 383 530
imp 531 89
imp 532 89
imp 366 533
imp 534 89
imp 535 89
all 536
imp 537 89
imp 538 89
all 539
imp 540 89
= 274 17
imp 542 89
all 543
imp 544 89
imp 545 89
imp 273 546
imp 547 89
imp 548 89
all 549
imp 550 89
all 551
all 552
imp 311 302
all 554
all 555
all 556
all 557
imp 302 89
all 559
imp 560 89
all 561
all 562
all 563
= 351 17
imp 565 89
all 566
imp 567 89
= 351 69
imp 569 89
all 570
imp 571 89
imp 463 572
imp 568 573
all 574
all 575
* 122 1
= 577 17
imp 578 89
all 579
imp 580 89
= 577 69
imp 582 89
all 583
imp 584 89
imp 581 585
all 586
all 587
all 588
imp 183 118
all 590
all 591
= 8 122
imp 593 89
all 594
imp 595 89
imp 596 488
imp 463 597
all 598
imp 131 89
imp 599 600
imp 601 89
imp 602 89
imp 463 603
imp 604 89
imp 605 89
all 606
imp 607 89
all 608
all 609
imp 463 207
all 611
* 5 5
* 5 613
s 614
= 58 615
imp 616 89
all 617
imp 618 89
imp 463 619
all 620
* 122 17
* 622 59
* 158 70
= 623 624
all 625
all 626
all 627
all 628
= 351 137
imp 630 89
all 631
imp 632 89
= 8 137
imp 634 89
all 635
imp 636 89
= 59 235
imp 638 89
all 639
imp 640 89
imp 637 641
imp 463 642
all 643
= 25 122
imp 645 89
all 646
imp 647 89
* 178 235
s 649
* 650 5
* 256 235
s 652
* 653 1
s 654
= 651 655
imp 656 89
all 657
imp 658 89
imp 659 89
all 660
imp 661 89
imp 229 662
imp 648 663
imp 644 664
imp 633 665
all 666
all 667
all 668
all 669
s 70
* 5 671
+ 672 1
* 17 673
s 674
s 69
* 676 671
= 675 677
all 678
all 679
all 680
= 59 122
imp 682 89
all 683
imp 684 89
imp 214 685
imp 463 686
all 687
= 7 122
imp 689 89
all 690
imp 691 89
* 6 137
s 693
* 694 1
* 318 17
s 696
= 695 697
imp 698 89
all 699
imp 700 89
imp 692 701
all 702
imp 703 89
all 704
imp 705 89
imp 688 706
imp 568 707
all 708
all 709
s 261
+ 622 5
* 711 712
+ 17 713
* 1 712
+ 715 17
* 716 256
+ 717 5
= 714 718
all 719
all 720
all 721
all 722
* 318 1
= 724 5
imp 725 89
all 726
imp 727 89
+ 235 5
= 729 324
imp 730 89
all 731
imp 732 89
imp 733 89
imp 322 734
imp 735 89
imp 728 736
imp 331 737
all 738
all 739
all 740
all 741
all 742
= 351 122
imp 744 89
all 745
imp 746 89
= 59 137
imp 748 89
all 749
imp 750 89
imp 596 751
imp 463 752
all 753
= 5 324
imp 755 89
all 756
imp 757 89
imp 758 89
imp 322 759
imp 760 89
= 179 235
imp 762 89
all 763
imp 764 89
v n6
* 178 766
s 767
= 7 768
imp 769 89
all 770
imp 771 89
v n7
* 1 768
+ 774 5
= 773 775
imp 776 89
all 777
imp 778 89
imp 779 89
imp 772 780
imp 781 89
= 122 775
imp 783 89
all 784
imp 785 89
imp 786 89
imp 772 787
imp 788 89
imp 782 789
imp 765 790
all 791
all 792
imp 793 89
imp 761 794
imp 795 89
imp 796 89
all 797
imp 798 89
imp 596 799
imp 754 800
imp 747 801
all 802
all 803
all 804
all 805
imp 302 637
all 807
all 808
all 809
all 810
= 138 5
imp 812 89
all 813
imp 814 89
* 178 137
s 816
= 7 817
imp 818 89
all 819
imp 820 89
* 1 817
+ 822 5
= 122 823
imp 824 89
all 825
imp 826 89
imp 827 89
imp 821 828
imp 829 89
imp 782 830
imp 765 831
all 832
all 833
imp 834 89
all 835
imp 836 89
imp 815 837
imp 599 838
imp 463 839
all 840
all 841
all 842
all 843
s 241
= 429 845
imp 846 89
all 847
imp 848 89
* 1 845
+ 850 122
= 17 851
imp 852 89
all 853
imp 854 89
imp 855 89
imp 849 856
imp 857 89
= 179 766
imp 859 89
all 860
imp 861 89
* 178 773
s 863
= 7 864
imp 865 89
all 866
imp 867 89
v n8
* 1 864
+ 870 5
= 869 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 868 876
imp 877 89
imp 878 302
imp 862 879
all 880
all 881
imp 882 89
imp 858 883
imp 884 89
imp 885 89
all 886
imp 887 89
imp 888 89
all 889
imp 890 89
all 891
all 892
all 893
all 894
* 178 869
s 896
= 7 897
imp 898 89
all 899
imp 900 89
v n9
* 1 897
+ 903 5
= 902 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 901 909
imp 910 89
imp 911 782
imp 765 912
all 913
all 914
= 179 122
imp 916 89
all 917
imp 918 89
= 235 823
imp 920 89
all 921
imp 922 89
imp 923 89
imp 821 924
imp 925 89
imp 926 782
imp 919 927
imp 915 928
all 929
all 930
all 931
all 932
all 933
all 934
all 935
s 773
= 385 937
imp 938 89
all 939
imp 940 89
imp 941 424
all 942
all 943
all 944
s 233
* 946 5
s 947
= 429 948
imp 949 89
all 950
imp 951 89
* 1 948
+ 953 122
= 17 954
imp 955 89
all 956
imp 957 89
imp 958 89
imp 952 959
imp 960 89
imp 961 89
imp 945 962
imp 963 89
imp 964 89
imp 383 965
imp 966 89
imp 967 89
imp 366 968
imp 969 89
imp 970 89
all 971
imp 972 89
imp 973 89
all 974
imp 975 89
= 385 869
imp 977 89
all 978
imp 979 89
imp 980 424
all 981
all 982
all 983
* 236 5
s 985
= 429 986
imp 987 89
all 988
imp 989 89
* 1 986
+ 991 122
= 17 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 990 997
imp 998 89
imp 999 89
imp 984 1000
imp 1001 89
imp 1002 89
imp 383 1003
imp 1004 89
imp 1005 89
imp 366 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
s 869
s 1015
= 385 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 424
all 1021
all 1022
all 1023
+ 122 137
s 1025
+ 1026 1
s 236
s 1028
* 1029 5
s 1030
= 1027 1031
imp 1032 89
all 1033
imp 1034 89
* 1 1031
+ 1036 1025
= 17 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1035 1042
imp 1043 89
imp 1044 89
imp 1024 1045
imp 1046 89
imp 1047 89
imp 383 1048
imp 1049 89
imp 1050 89
imp 366 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1014 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 976 1065
all 1066
all 1067
imp 976 89
all 1069
imp 1070 89
all 1071
= 385 773
imp 1073 89
all 1074
imp 1075 89
imp 1076 424
all 1077
all 1078
all 1079
imp 858 89
imp 1080 1081
imp 1082 89
imp 1083 89
imp 383 1084
imp 1085 89
imp 1086 89
imp 366 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
all 1098
imp 488 457
imp 685 1100
all 1101
imp 685 457
imp 488 1103
all 1104
imp 1102 1105
all 1106
all 1107
= 8 0
imp 1109 89
all 1110
imp 1111 89
imp 1112 201
all 1113
= 577 18
imp 1115 89
all 1116
imp 1117 89
= 577 5
imp 1119 89
all 1120
imp 1121 89
imp 1118 1122
imp 581 1123
all 1124
all 1125
all 1126
imp 1118 581
imp 1122 1128
all 1129
all 1130
all 1131
+ 17 158
+ 0 577
= 1133 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 474
all 1142
all 1143
* 235 5
+ 137 1145
* 235 1
+ 122 1147
= 1146 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
+ 122 1145
+ 17 1147
= 1156 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
= 1146 1157
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1164 1171
imp 1155 1172
all 1173
all 1174
all 1175
all 1176
* 137 5
+ 122 1178
* 137 1
+ 17 1180
= 1179 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
+ 17 1178
+ 122 1180
= 1189 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1188 1197
all 1198
all 1199
all 1200
= 1180 122
imp 1202 89
all 1203
imp 1204 89
imp 1188 1164
imp 1205 1206
all 1207
all 1208
all 1209
all 1210
imp 474 1141
all 1212
all 1213
imp 751 457
imp 685 1215
all 1216
imp 488 1215
all 1218
imp 1217 1219
imp 1188 1220
all 1221
all 1222
all 1223
= 429 353
imp 1225 89
all 1226
imp 1227 89
+ 358 122
= 17 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1228 1234
imp 1235 89
imp 1236 89
imp 506 1237
imp 1238 89
imp 1239 89
imp 383 1240
imp 1241 89
imp 1242 89
imp 366 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1251 201
all 1252
s 937
= 385 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 424
all 1259
all 1260
all 1261
s 946
* 1263 5
s 1264
= 429 1265
imp 1266 89
all 1267
imp 1268 89
* 1 1265
+ 1270 122
= 17 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1269 1276
imp 1277 89
imp 1278 89
imp 1262 1279
imp 1280 89
imp 1281 89
imp 383 1282
imp 1283 89
imp 1284 89
imp 366 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
= 385 902
imp 1294 89
all 1295
imp 1296 89
imp 1297 424
all 1298
all 1299
all 1300
s 766
* 1302 5
s 1303
= 234 1304
imp 1305 89
all 1306
imp 1307 89
* 1 1304
+ 1309 137
= 17 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1308 1315
imp 1316 89
imp 1317 89
imp 1301 1318
imp 1319 89
imp 1320 89
imp 383 1321
imp 1322 89
imp 1323 89
imp 366 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
s 902
= 385 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 424
all 1338
all 1339
all 1340
s 1302
* 1342 5
s 1343
= 429 1344
imp 1345 89
all 1346
imp 1347 89
* 1 1344
+ 1349 122
= 17 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 1348 1355
imp 1356 89
imp 1357 89
imp 1341 1358
imp 1359 89
imp 1360 89
imp 383 1361
imp 1362 89
imp 1363 89
imp 366 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
= 17 8
imp 1373 89
imp 1372 1374
imp 1375 89
imp 1376 89
imp 1332 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1293 1385
all 1386
all 1387
= 234 986
imp 1389 89
all 1390
imp 1391 89
+ 991 137
= 17 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1392 1398
imp 1399 89
imp 1400 89
imp 984 1401
imp 1402 89
imp 1403 89
imp 383 1404
imp 1405 89
imp 1406 89
imp 366 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1014 114
imp 1415 1416
all 1417
all 1418
= 385 1015
imp 1420 89
all 1421
imp 1422 89
imp 1423 424
all 1424
all 1425
all 1426
* 1028 5
s 1428
= 234 1429
imp 1430 89
all 1431
imp 1432 89
* 1 1429
+ 1434 137
= 17 1435
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
imp 1433 1440
imp 1441 89
imp 1442 89
imp 1427 1443
imp 1444 89
imp 1445 89
imp 383 1446
imp 1447 89
imp 1448 89
imp 366 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
= 429 1429
imp 1458 89
all 1459
imp 1460 89
+ 1434 122
= 17 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 1461 1467
imp 1468 89
imp 1469 89
imp 1427 1470
imp 1471 89
imp 1472 89
imp 383 1473
imp 1474 89
imp 1475 89
imp 366 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 114
imp 1457 1485
all 1486
all 1487
imp 1488 89
imp 1419 1489
imp 1490 89
all 1491
all 1419
+ 137 122
s 1494
+ 1495 1
= 1496 1031
imp 1497 89
all 1498
imp 1499 89
+ 1036 1494
= 17 1501
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1500 1506
imp 1507 89
imp 1508 89
imp 1024 1509
imp 1510 89
imp 1511 89
imp 383 1512
imp 1513 89
imp 1514 89
imp 366 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1484 1523
imp 1415 1524
all 1525
all 1526
all 1527
+ 236 1
= 1529 1304
imp 1530 89
all 1531
imp 1532 89
+ 1309 235
= 17 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1533 1539
imp 1540 89
imp 1541 89
imp 1301 1542
imp 1543 89
imp 1544 89
imp 383 1545
imp 1546 89
imp 1547 89
imp 366 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
= 234 1344
imp 1557 89
all 1558
imp 1559 89
+ 1349 137
= 17 1561
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 1560 1566
imp 1567 89
imp 1568 89
imp 1341 1569
imp 1570 89
imp 1571 89
imp 383 1572
imp 1573 89
imp 1574 89
imp 366 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
s 1333
= 385 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 424
all 1589
all 1590
all 1591
s 1342
* 1593 5
s 1594
= 429 1595
imp 1596 89
all 1597
imp 1598 89
* 1 1595
+ 1600 122
= 17 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1599 1606
imp 1607 89
imp 1608 89
imp 1592 1609
imp 1610 89
imp 1611 89
imp 383 1612
imp 1613 89
imp 1614 89
imp 366 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
= 1 18
imp 1623 1624
imp 1583 1625
imp 1556 1626
all 1627
all 1628
all 1629
all 1630
imp 1484 1102
imp 1415 1632
all 1633
all 1634
= 429 1031
imp 1636 89
all 1637
imp 1638 89
+ 1036 122
= 17 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 1639 1645
imp 1646 89
imp 1647 89
imp 1024 1648
imp 1649 89
imp 1650 89
imp 383 1651
imp 1652 89
imp 1653 89
imp 366 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 1102
imp 1457 1663
all 1664
all 1665
imp 1635 1666
all 1667
= 234 353
imp 1669 89
all 1670
imp 1671 89
+ 358 137
= 17 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
imp 1672 1678
imp 1679 89
imp 1680 89
imp 506 1681
imp 1682 89
imp 1683 89
imp 383 1684
imp 1685 89
imp 1686 89
imp 366 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 456 1102
imp 1695 1696
all 1697
all 1698
ind 1635
imp 751 1100
all 1701
= 1 5
hyp
spec 458 1 1704
mp 456 1705 1704
refl 1
law 1707
subst 1703 1 51 1706 1708
spec 497 1 1704
mp 496 1710 1704
intro 1711
intro 1712
gen 1713
subst 1702 51 1 1709 1714
intro 1715
intro 1716
gen 1717
gen 1718
mp 1699 1700 1719
= 429 1304
imp 1721 89
all 1722
imp 1723 89
+ 1309 122
= 17 1725
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
imp 1724 1730
imp 1731 89
imp 1732 89
imp 1301 1733
imp 1734 89
imp 1735 89
imp 383 1736
imp 1737 89
imp 1738 89
imp 366 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
spec 1098 17 1704
imp 751 1103
all 1751
imp 1702 1219
spec 1107 5 1704
spec 1753 17 1754
imp 641 457
imp 685 1756
all 1757
imp 488 1756
all 1759
imp 1758 1760
imp 1164 1761
* 766 5
+ 122 1763
* 766 1
+ 17 1765
= 1764 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
= 59 766
imp 1774 89
all 1775
imp 1776 89
imp 1777 457
imp 685 1778
all 1779
imp 488 1778
all 1781
imp 1780 1782
imp 1773 1783
all 1784
spec 1223 17 1704
spec 1785 1 1786
spec 1762 5 1787
* 122 51
+ 5 1789
+ 17 577
= 1790 1791
imp 1792 89
all 1793
imp 1794 89
spec 1195 51 1704
* 17 51
+ 1 1797
* 17 0
+ 5 1799
= 1798 1800
spec 1793 0 1704
= 1790 1
+ 5 122
= 1804 1
* 122 0
+ 17 1806
= 1 1807
= 1807 1
+ 5 0
add0 5
law 1811
= 1807 25
mul0 17
law 1814
refl 1800
law 1816
subst 1813 1799 0 1815 1817
subst 1809 1810 5 1812 1818
subst 1808 1800 5 1819 1817
= 1 17
= 234 1595
imp 1822 89
all 1823
imp 1824 89
+ 1600 137
= 17 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1825 1831
imp 1832 89
imp 1833 89
imp 1592 1834
imp 1835 89
imp 1836 89
imp 383 1837
imp 1838 89
imp 1839 89
imp 366 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
= 1529 1344
imp 1849 89
all 1850
imp 1851 89
+ 1349 235
= 17 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1852 1858
imp 1859 89
imp 1860 89
imp 1341 1861
imp 1862 89
imp 1863 89
imp 383 1864
imp 1865 89
imp 1866 89
imp 366 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
v n10
= 385 1876
imp 1877 89
all 1878
imp 1879 89
imp 1880 424
all 1881
all 1882
all 1883
* 937 5
s 1885
= 234 1886
imp 1887 89
all 1888
imp 1889 89
* 1 1886
+ 1891 137
= 17 1892
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
imp 1890 1897
imp 1898 89
imp 1899 89
imp 1884 1900
imp 1901 89
imp 1902 89
imp 383 1903
imp 1904 89
imp 1905 89
imp 366 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
s 1876
= 385 1915
imp 1916 89
all 1917
imp 1918 89
imp 1919 424
all 1920
all 1921
all 1922
+ 1302 1
* 1254 5
s 1925
= 1924 1926
imp 1927 89
all 1928
imp 1929 89
* 1 1926
+ 1931 766
= 17 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1930 1937
imp 1938 89
imp 1939 89
imp 1923 1940
imp 1941 89
imp 1942 89
imp 383 1943
imp 1944 89
imp 1945 89
imp 366 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
s 1915
= 385 1955
imp 1956 89
all 1957
imp 1958 89
imp 1959 424
all 1960
all 1961
all 1962
s 1254
* 1964 5
s 1965
= 429 1966
imp 1967 89
all 1968
imp 1969 89
* 1 1966
+ 1971 122
= 17 1972
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 1970 1977
imp 1978 89
imp 1979 89
imp 1963 1980
imp 1981 89
imp 1982 89
imp 383 1983
imp 1984 89
imp 1985 89
imp 366 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
= 1 1804
imp 1994 1995
imp 1954 1996
imp 1914 1997
v n11
= 385 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 424
all 2004
all 2005
all 2006
* 1015 5
s 2008
= 1529 2009
imp 2010 89
all 2011
imp 2012 89
* 1 2009
+ 2014 235
= 17 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 2013 2020
imp 2021 89
imp 2022 89
imp 2007 2023
imp 2024 89
imp 2025 89
imp 383 2026
imp 2027 89
imp 2028 89
imp 366 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
s 1999
= 385 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 424
all 2043
all 2044
all 2045
* 1016 5
s 2047
= 234 2048
imp 2049 89
all 2050
imp 2051 89
* 1 2048
+ 2053 137
= 17 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2052 2059
imp 2060 89
imp 2061 89
imp 2046 2062
imp 2063 89
imp 2064 89
imp 383 2065
imp 2066 89
imp 2067 89
imp 366 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
s 2038
= 385 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 424
all 2082
all 2083
all 2084
s 1016
* 2086 5
s 2087
= 429 2088
imp 2089 89
all 2090
imp 2091 89
* 1 2088
+ 2093 122
= 17 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2092 2099
imp 2100 89
imp 2101 89
imp 2085 2102
imp 2103 89
imp 2104 89
imp 383 2105
imp 2106 89
imp 2107 89
imp 366 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 1624
imp 2076 2117
imp 2037 2118
all 2119
v n12
= 385 2121
imp 2122 89
all 2123
imp 2124 89
imp 2125 424
all 2126
all 2127
all 2128
* 1333 5
s 2130
= 1529 2131
imp 2132 89
all 2133
imp 2134 89
* 1 2131
+ 2136 235
= 17 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2135 2142
imp 2143 89
imp 2144 89
imp 2129 2145
imp 2146 89
imp 2147 89
imp 383 2148
imp 2149 89
imp 2150 89
imp 366 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
s 2121
= 385 2160
imp 2161 89
all 2162
imp 2163 89
imp 2164 424
all 2165
all 2166
all 2167
* 1584 5
s 2169
= 234 2170
imp 2171 89
all 2172
imp 2173 89
* 1 2170
+ 2175 137
= 17 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2174 2181
imp 2182 89
imp 2183 89
imp 2168 2184
imp 2185 89
imp 2186 89
imp 383 2187
imp 2188 89
imp 2189 89
imp 366 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
s 2160
= 385 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 424
all 2204
all 2205
all 2206
s 1584
* 2208 5
s 2209
= 429 2210
imp 2211 89
all 2212
imp 2213 89
* 1 2210
+ 2215 122
= 17 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
imp 2214 2221
imp 2222 89
imp 2223 89
imp 2207 2224
imp 2225 89
imp 2226 89
imp 383 2227
imp 2228 89
imp 2229 89
imp 366 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 1624
imp 2198 2239
imp 2159 2240
all 2241
all 2242
spec 1630 122 1704
spec 2243 1 2244
spec 2120 17 2245
spec 1998 5 2246
mp 1747 2247 1704
mp 1875 2248 1704
mp 1848 2249 1704
refl 5
law 2251
subst 1821 5 42 2250 2252
subst 1805 5 1800 1820 2253
= 1790 8
spec 53 17 1704
refl 1798
law 2257
subst 2255 1797 17 2256 2258
subst 1803 42 1800 2254 2259
mp 1801 1802 2260
intro 2261
mp 1795 1796 2262
intro 2263
mp 1197 1788 2264
= 429 1926
imp 2266 89
all 2267
imp 2268 89
+ 1931 122
= 17 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2269 2275
imp 2276 89
imp 2277 89
imp 1923 2278
imp 2279 89
imp 2280 89
imp 383 2281
imp 2282 89
imp 2283 89
imp 366 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 1102
imp 1914 2293
= 234 2009
imp 2295 89
all 2296
imp 2297 89
+ 2014 137
= 17 2299
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 2298 2304
imp 2305 89
imp 2306 89
imp 2007 2307
imp 2308 89
imp 2309 89
imp 383 2310
imp 2311 89
imp 2312 89
imp 366 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
= 429 2048
imp 2322 89
all 2323
imp 2324 89
+ 2053 122
= 17 2326
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
imp 2325 2331
imp 2332 89
imp 2333 89
imp 2046 2334
imp 2335 89
imp 2336 89
imp 383 2337
imp 2338 89
imp 2339 89
imp 366 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 1102
imp 2321 2349
all 2350
spec 2351 1 1704
spec 2294 17 2352
mp 1747 2353 1704
mp 1875 2354 1704
mp 1219 2265 2355
mp 1217 1755 2356
mp 1752 1704 2357
intro 2358
gen 2359
mp 1749 1750 2360
intro 2361
dne 2362
intro 2363
intro 2364
gen 2365
gen 2366
intro 2367
gen 2368
mp 1668 1720 2369
intro 2370
+ 235 137
s 2372
+ 2373 1
= 2374 1595
imp 2375 89
all 2376
imp 2377 89
+ 1600 2372
= 17 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2378 2384
imp 2385 89
imp 2386 89
imp 1592 2387
imp 2388 89
imp 2389 89
imp 383 2390
imp 2391 89
imp 2392 89
imp 366 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
= 234 1966
imp 2402 89
all 2403
imp 2404 89
+ 1971 137
= 17 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2405 2411
imp 2412 89
imp 2413 89
imp 1963 2414
imp 2415 89
imp 2416 89
imp 383 2417
imp 2418 89
imp 2419 89
imp 366 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 1994 114
imp 2428 2429
= 234 2088
imp 2431 89
all 2432
imp 2433 89
+ 2093 137
= 17 2435
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 2434 2440
imp 2441 89
imp 2442 89
imp 2085 2443
imp 2444 89
imp 2445 89
imp 383 2446
imp 2447 89
imp 2448 89
imp 366 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2116 114
imp 2457 2458
all 2459
spec 1419 384 1704
spec 2460 1 2461
spec 2430 18 2462
mp 1623 2463 1704
= 1924 1886
imp 2465 89
all 2466
imp 2467 89
+ 1891 766
= 17 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 2468 2474
imp 2475 89
imp 2476 89
imp 1884 2477
imp 2478 89
imp 2479 89
imp 383 2480
imp 2481 89
imp 2482 89
imp 366 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
+ 766 122
s 2492
+ 2493 1
= 2494 1966
imp 2495 89
all 2496
imp 2497 89
+ 1971 2492
= 17 2499
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
imp 2498 2504
imp 2505 89
imp 2506 89
imp 1963 2507
imp 2508 89
imp 2509 89
imp 383 2510
imp 2511 89
imp 2512 89
imp 366 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2292 2521
imp 2491 2522
= 1496 2088
imp 2524 89
all 2525
imp 2526 89
+ 2093 1494
= 17 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2527 2533
imp 2534 89
imp 2535 89
imp 2085 2536
imp 2537 89
imp 2538 89
imp 383 2539
imp 2540 89
imp 2541 89
imp 366 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2348 2550
imp 2321 2551
all 2552
spec 1527 122 1704
spec 2553 17 2554
spec 2523 5 2555
mp 1556 2556 1704
mp 1583 2557 1704
mp 2401 2464 2558
intro 2559
intro 2560
intro 2561
gen 2562
gen 2563
gen 2564
gen 2565
mp 1631 2371 2566
intro 2567
= 1027 1595
imp 2569 89
all 2570
imp 2571 89
+ 1600 1025
= 17 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 2572 2578
imp 2579 89
imp 2580 89
imp 1592 2581
imp 2582 89
imp 2583 89
imp 383 2584
imp 2585 89
imp 2586 89
imp 366 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 1747 2596
imp 2597 89
imp 2598 89
all 2599
= 429 1886
imp 2601 89
all 2602
imp 2603 89
+ 1891 122
= 17 2605
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 2604 2610
imp 2611 89
imp 2612 89
imp 1884 2613
imp 2614 89
imp 2615 89
imp 383 2616
imp 2617 89
imp 2618 89
imp 366 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
= 1027 1966
imp 2628 89
all 2629
imp 2630 89
+ 1971 1025
= 17 2632
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
imp 2631 2637
imp 2638 89
imp 2639 89
imp 1963 2640
imp 2641 89
imp 2642 89
imp 383 2643
imp 2644 89
imp 2645 89
imp 366 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
imp 2627 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 1372 2660
spec 1067 17 1704
spec 2661 1 2662
mp 1484 2663 1704
+ 122 235
s 2665
+ 2666 1
= 2667 1966
imp 2668 89
all 2669
imp 2670 89
+ 1971 2665
= 17 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 2671 2677
imp 2678 89
imp 2679 89
imp 1963 2680
imp 2681 89
imp 2682 89
imp 383 2683
imp 2684 89
imp 2685 89
imp 366 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2627 114
imp 1914 2695
= 429 2009
imp 2697 89
all 2698
imp 2699 89
+ 2014 122
= 17 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2700 2706
imp 2707 89
imp 2708 89
imp 2007 2709
imp 2710 89
imp 2711 89
imp 383 2712
imp 2713 89
imp 2714 89
imp 366 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 114
imp 2321 2724
all 2725
spec 1419 122 1704
spec 2726 1 2727
spec 2696 17 2728
mp 1747 1704 1704
intro 2730
intro 2731
mp 2597 1704 2732
intro 2733
dne 2734
mp 1747 2729 2735
mp 1556 2736 1704
mp 2595 1704 1704
intro 2738
intro 2739
mp 2597 1704 2740
intro 2741
dne 2742
subst 2694 1 17 2737 2743
mp 2401 1704 2744
intro 2745
gen 2746
mp 2600 2664 2747
intro 2748
dne 2749
intro 2750
intro 2751
gen 2752
gen 2753
gen 2754
mp 1528 2568 2755
intro 2756
spec 1491 1 1704
mp 1419 1704 1704
intro 2759
intro 2760
mp 1490 2758 2761
intro 2762
dne 2763
gen 2764
mp 1493 2757 2765
intro 2766
= 234 1031
imp 2768 89
all 2769
imp 2770 89
+ 1036 137
= 17 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 2771 2777
imp 2778 89
imp 2779 89
imp 1024 2780
imp 2781 89
imp 2782 89
imp 383 2783
imp 2784 89
imp 2785 89
imp 366 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 1662 114
imp 2794 2795
all 2796
all 2797
imp 2798 89
imp 1488 2799
imp 2800 89
imp 1491 2801
all 2802
imp 1251 114
imp 1695 2804
all 2805
all 2806
= 234 370
imp 2808 89
all 2809
imp 2810 89
+ 375 137
= 17 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 2811 2817
imp 2818 89
imp 2819 89
imp 428 2820
imp 2821 89
imp 2822 89
imp 383 2823
imp 2824 89
imp 2825 89
imp 366 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 456 114
imp 2834 2835
all 2836
all 2837
imp 2838 89
imp 2807 2839
imp 2840 89
ind 1491
= 17 1
spec 1252 1 1704
mp 1251 2844 1704
subst 1703 1 0 2845 1708
spec 1252 5 1704
mp 1695 2847 1704
subst 2843 0 1 2846 2848
intro 2849
intro 2850
gen 2851
gen 2852
mp 2807 1704 2853
spec 458 5 1704
mp 2834 2855 1704
subst 2843 51 1 1709 2856
intro 2857
intro 2858
gen 2859
gen 2860
mp 2838 2854 2861
intro 2862
mp 2841 2842 2863
mp 1488 1704 1704
intro 2865
intro 2866
mp 1490 1704 2867
intro 2868
dne 2869
mp 1488 1704 2870
= 122 8
imp 2872 89
imp 2292 2873
imp 2874 89
imp 2875 89
imp 1914 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2348 1374
imp 2884 89
imp 2885 89
imp 2321 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 1623 2894
spec 1387 17 1704
spec 2895 5 2896
mp 2794 2897 1704
= 122 17
= 234 2131
imp 2900 89
all 2901
imp 2902 89
+ 2136 137
= 17 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2903 2909
imp 2910 89
imp 2911 89
imp 2129 2912
imp 2913 89
imp 2914 89
imp 383 2915
imp 2916 89
imp 2917 89
imp 366 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
= 429 2170
imp 2927 89
all 2928
imp 2929 89
+ 2175 122
= 17 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 2930 2936
imp 2937 89
imp 2938 89
imp 2168 2939
imp 2940 89
imp 2941 89
imp 383 2942
imp 2943 89
imp 2944 89
imp 366 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
= 137 8
imp 2954 89
imp 2953 2955
imp 2956 89
imp 2957 89
imp 2926 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
= 1529 1966
imp 2966 89
all 2967
imp 2968 89
+ 1971 235
= 17 2970
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2969 2975
imp 2976 89
imp 2977 89
imp 1963 2978
imp 2979 89
imp 2980 89
imp 383 2981
imp 2982 89
imp 2983 89
imp 366 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
v n13
= 385 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 424
all 2998
all 2999
all 3000
* 1915 5
s 3002
= 234 3003
imp 3004 89
all 3005
imp 3006 89
* 1 3003
+ 3008 137
= 17 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
imp 3007 3014
imp 3015 89
imp 3016 89
imp 3001 3017
imp 3018 89
imp 3019 89
imp 383 3020
imp 3021 89
imp 3022 89
imp 366 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
s 2993
= 385 3032
imp 3033 89
all 3034
imp 3035 89
imp 3036 424
all 3037
all 3038
all 3039
* 1955 5
s 3041
= 429 3042
imp 3043 89
all 3044
imp 3045 89
* 1 3042
+ 3047 122
= 17 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 3046 3053
imp 3054 89
imp 3055 89
imp 3040 3056
imp 3057 89
imp 3058 89
imp 383 3059
imp 3060 89
imp 3061 89
imp 366 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 1374
imp 3071 89
imp 3072 89
imp 3031 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 2116 3081
spec 1387 137 1704
spec 3082 17 3083
mp 2992 3084 1704
= 137 122
= 235 137
= 766 1
+ 122 17
= 1494 1
= 1 235
refl 137
law 3092
subst 3091 137 8 1704 3093
+ 1 122
= 3095 18
= 1 137
= 1924 2131
imp 3098 89
all 3099
imp 3100 89
+ 2136 766
= 17 3102
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
imp 3101 3107
imp 3108 89
imp 3109 89
imp 2129 3110
imp 3111 89
imp 3112 89
imp 383 3113
imp 3114 89
imp 3115 89
imp 366 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
+ 937 1
= 3125 3003
imp 3126 89
all 3127
imp 3128 89
+ 3008 773
= 17 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3129 3135
imp 3136 89
imp 3137 89
imp 3001 3138
imp 3139 89
imp 3140 89
imp 383 3141
imp 3142 89
imp 3143 89
imp 366 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
= 429 3003
imp 3153 89
all 3154
imp 3155 89
+ 3008 122
= 17 3157
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
imp 3156 3162
imp 3163 89
imp 3164 89
imp 3001 3165
imp 3166 89
imp 3167 89
imp 383 3168
imp 3169 89
imp 3170 89
imp 366 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
= 137 1
imp 3179 3180
imp 3152 3181
v n14
= 385 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 424
all 3188
all 3189
all 3190
* 2038 5
s 3192
= 234 3193
imp 3194 89
all 3195
imp 3196 89
* 1 3193
+ 3198 137
= 17 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3197 3204
imp 3205 89
imp 3206 89
imp 3191 3207
imp 3208 89
imp 3209 89
imp 383 3210
imp 3211 89
imp 3212 89
imp 366 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
= 429 3193
imp 3222 89
all 3223
imp 3224 89
+ 3198 122
= 17 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3225 3231
imp 3232 89
imp 3233 89
imp 3191 3234
imp 3235 89
imp 3236 89
imp 383 3237
imp 3238 89
imp 3239 89
imp 366 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 114
imp 3221 3249
all 3250
all 3251
s 3183
= 385 3253
imp 3254 89
all 3255
imp 3256 89
imp 3257 424
all 3258
all 3259
all 3260
* 2077 5
s 3262
= 234 3263
imp 3264 89
all 3265
imp 3266 89
* 1 3263
+ 3268 137
= 17 3269
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 3267 3274
imp 3275 89
imp 3276 89
imp 3261 3277
imp 3278 89
imp 3279 89
imp 383 3280
imp 3281 89
imp 3282 89
imp 366 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
= 429 3263
imp 3292 89
all 3293
imp 3294 89
+ 3268 122
= 17 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3295 3301
imp 3302 89
imp 3303 89
imp 3261 3304
imp 3305 89
imp 3306 89
imp 383 3307
imp 3308 89
imp 3309 89
imp 366 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3318 114
imp 3291 3319
all 3320
all 3321
imp 3322 89
imp 3252 3323
mp 3252 1704 1704
intro 3325
intro 3326
mp 3324 1704 3327
intro 3328
dne 3329
spec 3251 122 3330
spec 3182 5 3331
mp 3124 3332 1704
mp 2926 3333 1704
refl 122
law 3335
subst 3097 122 5 3334 3336
= 25 18
= 1 122
= 1529 2170
imp 3340 89
all 3341
imp 3342 89
+ 2175 235
= 17 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
imp 3343 3349
imp 3350 89
imp 3351 89
imp 2168 3352
imp 3353 89
imp 3354 89
imp 383 3355
imp 3356 89
imp 3357 89
imp 366 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
= 1924 3042
imp 3367 89
all 3368
imp 3369 89
+ 3047 766
= 17 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
imp 3370 3376
imp 3377 89
imp 3378 89
imp 3040 3379
imp 3380 89
imp 3381 89
imp 383 3382
imp 3383 89
imp 3384 89
imp 366 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
= 122 1
imp 3070 3394
imp 3393 3395
mp 3322 1704 1704
intro 3397
intro 3398
mp 3324 1704 3399
intro 3400
dne 3401
spec 3321 17 3402
spec 3396 1 3403
mp 3366 3404 1704
mp 2953 3405 1704
refl 17
law 3407
subst 3339 17 1 3406 3408
refl 8
law 3410
subst 3338 1 17 3409 3411
subst 3096 5 122 3337 3412
subst 3090 8 137 3094 3413
subst 3088 3089 137 3414 1704
intro 3415
mp 2954 1704 1704
intro 3417
intro 3418
mp 2956 1704 3419
intro 3420
dne 3421
mp 2954 3416 3422
intro 3423
mp 2953 1704 1704
intro 3425
intro 3426
mp 2956 1704 3427
intro 3428
dne 3429
mp 2953 3424 3430
intro 3431
mp 2957 1704 1704
intro 3433
intro 3434
mp 2959 1704 3435
intro 3436
dne 3437
mp 2957 3432 3438
intro 3439
mp 2926 1704 1704
intro 3441
intro 3442
mp 2959 1704 3443
intro 3444
dne 3445
mp 2926 3440 3446
intro 3447
mp 2960 3448 1704
mp 3087 1704 3449
intro 3450
gen 3451
mp 2962 1704 3452
intro 3453
dne 3454
mp 3086 1704 3455
intro 3456
gen 3457
mp 2965 3085 3458
intro 3459
dne 3460
intro 3461
mp 2872 1704 1704
intro 3463
intro 3464
mp 2874 1704 3465
intro 3466
dne 3467
mp 2872 3462 3468
intro 3469
mp 2292 1704 1704
intro 3471
intro 3472
mp 2874 1704 3473
intro 3474
dne 3475
mp 2292 3470 3476
intro 3477
mp 2875 1704 1704
intro 3479
intro 3480
mp 2877 1704 3481
intro 3482
dne 3483
mp 2875 3478 3484
intro 3485
mp 1914 1704 1704
intro 3487
intro 3488
mp 2877 1704 3489
intro 3490
dne 3491
mp 1914 3486 3492
intro 3493
mp 2878 3494 1704
mp 2899 1704 3495
intro 3496
gen 3497
mp 2880 1704 3498
intro 3499
dne 3500
mp 37 1704 3501
intro 3502
gen 3503
mp 2883 2898 3504
intro 3505
dne 3506
intro 3507
intro 3508
gen 3509
gen 3510
mp 2798 2871 3511
intro 3512
intro 3513
gen 3514
mp 2803 2864 3515
mp 1492 2767 3516
intro 3517
imp 2883 89
imp 2348 2955
imp 3520 89
imp 3521 89
imp 2321 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
* 236 17
s 3531
= 7 3532
imp 3533 89
all 3534
imp 3535 89
* 1 3532
+ 3537 5
= 122 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3536 3543
imp 3544 89
imp 3545 89
all 3546
= 235 295
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
imp 293 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
all 3557
spec 563 5 1704
spec 3558 1 3559
spec 561 122 3560
= 235 8
imp 3562 89
imp 2953 3563
imp 3564 89
imp 3565 89
imp 2926 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
* 1342 122
s 3575
= 7 3576
imp 3577 89
all 3578
imp 3579 89
* 1 3576
+ 3581 5
= 137 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 3580 3587
imp 3588 89
imp 3589 89
all 3590
imp 926 89
all 3592
imp 3593 89
= 766 295
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 293 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
all 3604
spec 563 17 1704
spec 3605 5 3606
spec 3594 233 3607
= 766 8
imp 3609 89
imp 3070 3610
imp 3611 89
imp 3612 89
imp 3031 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
= 235 25
imp 3622 89
imp 2953 3623
imp 3624 89
imp 3625 89
imp 2159 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
spec 3619 5 1704
spec 3629 1 1704
= 235 359
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 357 3638
imp 3639 89
= 235 376
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 374 3645
imp 3646 89
= 869 324
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 322 3652
imp 3653 89
= 869 397
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 395 3659
imp 3660 89
= 869 415
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 413 3666
imp 3667 89
imp 3661 3668
imp 3654 3669
imp 1880 3670
all 3671
all 3672
all 3673
= 235 2605
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 2604 3679
imp 3680 89
imp 3681 89
imp 3674 3682
imp 3683 89
imp 3684 89
imp 3647 3685
imp 3686 89
imp 3687 89
imp 3640 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
spec 2319 122 1704
* 51 122
s 3695
= 351 3696
imp 3697 89
all 3698
imp 3699 89
* 1 3696
+ 3701 0
= 137 3702
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 3700 3707
imp 3708 89
* 367 122
s 3710
= 368 3711
imp 3712 89
all 3713
imp 3714 89
* 1 3711
+ 3716 51
= 137 3717
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
imp 3715 3722
imp 3723 89
* 256 766
s 3725
= 179 3726
imp 3727 89
all 3728
imp 3729 89
* 1 3726
+ 3731 17
= 773 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3730 3737
imp 3738 89
* 384 766
s 3740
= 7 3741
imp 3742 89
all 3743
imp 3744 89
* 1 3741
+ 3746 5
= 773 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3745 3752
imp 3753 89
* 407 766
s 3755
= 406 3756
imp 3757 89
all 3758
imp 3759 89
* 1 3756
+ 3761 18
= 773 3762
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 3760 3767
imp 3768 89
imp 3754 3769
imp 3739 3770
imp 1297 3771
all 3772
all 3773
all 3774
* 1302 122
s 3776
= 179 3777
imp 3778 89
all 3779
imp 3780 89
* 1 3777
+ 3782 17
= 137 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3781 3788
imp 3789 89
imp 3790 89
imp 3775 3791
imp 3792 89
imp 3793 89
imp 3724 3794
imp 3795 89
imp 3796 89
imp 3709 3797
imp 3798 89
spec 3691 17 1704
mp 3709 1704 1704
mp 3724 1704 1704
+ 946 1
= 3803 1955
imp 3804 89
all 3805
imp 3806 89
* 233 773
s 3808
= 429 3809
imp 3810 89
all 3811
imp 3812 89
* 1 3809
+ 3814 122
= 869 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3813 3820
imp 3821 89
* 946 773
s 3823
= 7 3824
imp 3825 89
all 3826
imp 3827 89
* 1 3824
+ 3829 5
= 869 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3828 3835
imp 3836 89
s 145
+ 3838 1
* 1263 773
s 3840
= 3839 3841
imp 3842 89
all 3843
imp 3844 89
* 1 3841
+ 3846 145
= 869 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3845 3852
imp 3853 89
imp 3837 3854
imp 3822 3855
imp 3807 3856
+ 1028 1
= 3858 2077
imp 3859 89
all 3860
imp 3861 89
* 236 869
s 3863
= 179 3864
imp 3865 89
all 3866
imp 3867 89
* 1 3864
+ 3869 17
= 902 3870
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
imp 3868 3875
imp 3876 89
* 1028 869
s 3878
= 7 3879
imp 3880 89
all 3881
imp 3882 89
* 1 3879
+ 3884 5
= 902 3885
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
imp 3883 3890
imp 3891 89
* 1029 869
s 3893
= 406 3894
imp 3895 89
all 3896
imp 3897 89
* 1 3894
+ 3899 18
= 902 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3898 3905
imp 3906 89
imp 3892 3907
imp 3877 3908
imp 3862 3909
all 3910
* 256 902
s 3912
= 179 3913
imp 3914 89
all 3915
imp 3916 89
* 1 3913
+ 3918 17
= 1876 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3917 3924
imp 3925 89
* 384 902
s 3927
= 7 3928
imp 3929 89
all 3930
imp 3931 89
* 1 3928
+ 3933 5
= 1876 3934
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 3932 3939
imp 3940 89
* 407 902
s 3942
= 406 3943
imp 3944 89
all 3945
imp 3946 89
* 1 3943
+ 3948 18
= 1876 3949
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
imp 3947 3954
imp 3955 89
imp 3941 3956
imp 3926 3957
imp 2203 3958
all 3959
all 3960
spec 3961 17 1704
spec 3911 5 3962
spec 3857 1 3963
+ 902 1
= 3965 1584
imp 3966 89
all 3967
imp 3968 89
= 3803 1876
imp 3970 89
all 3971
imp 3972 89
+ 1876 1
= 3974 5
imp 3975 89
all 3976
imp 3977 89
= 3803 5
imp 3979 89
all 3980
imp 3981 89
imp 3978 3982
imp 3973 3983
= 3858 17
imp 3985 89
all 3986
imp 3987 89
= 3858 5
imp 3989 89
all 3990
imp 3991 89
imp 118 3992
imp 3988 3993
all 3994
s 178
spec 135 3996 1704
spec 3995 869 3997
spec 3984 1016 3998
mp 1297 3999 1704
+ 1333 1
= 4001 1584
imp 4002 89
all 4003
imp 4004 89
= 3965 1333
imp 4006 89
all 4007
imp 4008 89
= 3974 1915
imp 4010 89
all 4011
imp 4012 89
+ 1915 1
= 4014 5
imp 4015 89
all 4016
imp 4017 89
imp 4018 3978
imp 4013 4019
+ 1999 1
= 4021 17
imp 4022 89
all 4023
imp 4024 89
= 4021 5
imp 4026 89
all 4027
imp 4028 89
imp 118 4029
imp 4025 4030
all 4031
spec 135 869 1704
spec 4032 1015 4033
spec 4020 1016 4034
spec 112 869 1704
mp 4009 4035 4036
= 4001 1333
imp 4038 89
all 4039
imp 4040 89
= 4014 1915
imp 4042 89
all 4043
imp 4044 89
imp 4018 4018
imp 4045 4046
+ 2038 1
= 4048 17
imp 4049 89
all 4050
imp 4051 89
= 4048 5
imp 4053 89
all 4054
imp 4055 89
imp 118 4056
imp 4052 4057
all 4058
spec 135 1015 1704
spec 4059 1015 4060
spec 4047 1016 4061
spec 102 1015 1704
mp 4041 4062 4063
spec 112 1015 1704
mp 4005 4064 4065
mp 4005 4037 4066
mp 3969 4000 4067
mp 1588 3964 4068
mp 3739 4069 1704
mp 3754 4070 1704
intro 4071
intro 4072
intro 4073
gen 4074
gen 4075
gen 4076
mp 3775 1704 4077
mp 3790 4078 1704
intro 4079
mp 3793 3802 4080
intro 4081
mp 3796 3801 4082
intro 4083
mp 3799 3800 4084
intro 4085
mp 3693 3694 4086
intro 4087
mp 2321 1704 4088
imp 1919 3670
all 4090
all 4091
all 4092
= 179 1926
imp 4094 89
all 4095
imp 4096 89
+ 1931 17
= 235 4098
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 4097 4103
imp 4104 89
imp 4105 89
imp 4093 4106
imp 4107 89
imp 4108 89
imp 3647 4109
imp 4110 89
imp 4111 89
imp 3640 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
spec 2346 122 1704
imp 1337 3771
all 4119
all 4120
all 4121
imp 4122 3590
imp 4123 89
imp 4124 89
imp 3724 4125
imp 4126 89
imp 4127 89
imp 3709 4128
imp 4129 89
spec 4115 17 1704
= 3803 1915
imp 4132 89
all 4133
imp 4134 89
imp 4018 3982
imp 4135 4136
spec 3995 1015 3997
spec 4137 1016 4138
mp 1337 4139 1704
mp 4005 4140 4065
mp 1588 3964 4141
mp 3739 4142 1704
mp 3754 4143 1704
intro 4144
intro 4145
intro 4146
gen 4147
gen 4148
gen 4149
mp 4122 1704 4150
mp 3589 4151 1704
intro 4152
mp 4124 3802 4153
intro 4154
mp 4127 3801 4155
intro 4156
mp 4130 4131 4157
intro 4158
mp 4117 4118 4159
intro 4160
mp 2348 1704 4161
* 1593 122
s 4163
= 406 4164
imp 4165 89
all 4166
imp 4167 89
* 1 4164
+ 4169 18
= 137 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 4168 4175
imp 4176 89
= 1529 4164
imp 4178 89
all 4179
imp 4180 89
+ 4169 235
= 137 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4181 4187
imp 4188 89
* 1964 137
s 4190
= 1924 4191
imp 4192 89
all 4193
imp 4194 89
* 1 4191
+ 4196 766
= 235 4197
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
imp 4195 4202
imp 4203 89
= 7 4191
imp 4205 89
all 4206
imp 4207 89
+ 4196 5
= 235 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 4208 4214
imp 4215 89
= 235 1
imp 4216 4217
imp 4204 4218
* 2086 235
s 4220
= 179 4221
imp 4222 89
all 4223
imp 4224 89
* 1 4221
+ 4226 17
= 766 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 4225 4232
imp 4233 89
= 7 4221
imp 4235 89
all 4236
imp 4237 89
+ 4226 5
= 766 4239
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 4238 4244
imp 4245 89
imp 4246 114
imp 4234 4247
all 4248
= 7 3726
imp 4250 89
all 4251
imp 4252 89
+ 3731 5
= 773 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 4253 4259
imp 4260 89
imp 4261 114
imp 3739 4262
all 4263
all 4264
= 869 336
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 335 4270
imp 4271 89
imp 4272 114
imp 3654 4273
all 4274
all 4275
all 4276
spec 349 122 1704
spec 4277 17 4278
spec 4265 1028 4279
spec 4249 137 4280
spec 4219 8 4281
mp 4189 4282 1704
+ 1342 1
= 4284 1342
imp 4285 89
all 4286
imp 4287 89
+ 1254 1
= 4289 1254
imp 4290 89
all 4291
imp 4292 89
* 937 137
s 4294
= 429 4295
imp 4296 89
all 4297
imp 4298 89
* 1 4295
+ 4300 122
= 235 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 4299 4306
imp 4307 89
* 1254 137
s 4309
= 7 4310
imp 4311 89
all 4312
imp 4313 89
* 1 4310
+ 4315 5
= 235 4316
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 4314 4321
imp 4322 89
= 3839 4191
imp 4324 89
all 4325
imp 4326 89
+ 4196 145
= 235 4328
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 4327 4333
imp 4334 89
imp 4323 4335
imp 4308 4336
imp 4293 4337
+ 1016 1
= 4339 1016
imp 4340 89
all 4341
imp 4342 89
* 1015 235
s 4344
= 179 4345
imp 4346 89
all 4347
imp 4348 89
* 1 4345
+ 4350 17
= 766 4351
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
imp 4349 4356
imp 4357 89
* 1016 235
s 4359
= 7 4360
imp 4361 89
all 4362
imp 4363 89
* 1 4360
+ 4365 5
= 766 4366
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 4364 4371
imp 4372 89
= 406 4221
imp 4374 89
all 4375
imp 4376 89
+ 4226 18
= 766 4378
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
imp 4377 4383
imp 4384 89
imp 4373 4385
imp 4358 4386
imp 4343 4387
all 4388
imp 1588 3771
all 4390
all 4391
spec 4392 235 1704
spec 4389 5 4393
spec 4338 1 4394
spec 102 1028 1704
mp 4288 4395 4396
mp 3790 4397 1704
mp 3589 4398 1704
mp 4177 4283 4399
mp 2954 4162 4400
intro 4401
mp 3521 4089 4402
intro 4403
mp 3524 3633 4404
intro 4405
mp 3631 3632 4406
intro 4407
mp 3621 1704 4408
intro 4409
gen 4410
mp 3591 3608 4411
intro 4412
dne 4413
mp 3574 1704 4414
intro 4415
gen 4416
mp 3547 3561 4417
intro 4418
dne 4419
intro 4420
mp 1278 1704 1704
intro 4422
intro 4423
mp 1280 1704 4424
intro 4425
dne 4426
mp 1278 4421 4427
intro 4428
mp 1262 1704 1704
intro 4430
intro 4431
mp 1280 1704 4432
intro 4433
dne 4434
mp 1262 4429 4435
intro 4436
mp 1281 1704 1704
intro 4438
intro 4439
mp 1283 1704 4440
intro 4441
dne 4442
mp 1281 4437 4443
intro 4444
mp 383 1704 1704
intro 4446
intro 4447
mp 1283 1704 4448
intro 4449
dne 4450
mp 383 4445 4451
intro 4452
mp 1284 1704 1704
intro 4454
intro 4455
mp 1286 1704 4456
intro 4457
dne 4458
mp 1284 4453 4459
intro 4460
mp 366 1704 1704
intro 4462
intro 4463
mp 1286 1704 4464
intro 4465
dne 4466
mp 366 4461 4467
intro 4468
mp 1287 4469 1704
mp 3530 1704 4470
intro 4471
gen 4472
mp 1289 1704 4473
intro 4474
dne 4475
mp 3519 1704 4476
intro 4477
gen 4478
mp 1292 1704 4479
intro 4480
dne 4481
intro 4482
gen 4483
gen 4484
mp 1388 3518 4485
intro 4486
= 5 0
= 17 0
* 51 17
s 4490
= 234 4491
imp 4492 89
all 4493
imp 4494 89
* 1 4491
+ 4496 137
= 122 4497
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 4495 4502
imp 4503 89
= 7 4491
imp 4505 89
all 4506
imp 4507 89
+ 4496 5
= 122 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 4508 4514
imp 4515 89
imp 4516 3394
imp 4504 4517
= 179 3696
imp 4519 89
all 4520
imp 4521 89
+ 3701 17
= 137 4523
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
imp 4522 4528
imp 4529 89
= 7 3696
imp 4531 89
all 4532
imp 4533 89
+ 3701 5
= 137 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4534 4540
imp 4541 89
imp 4542 114
imp 4530 4543
all 4544
= 766 324
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
imp 322 4550
imp 4551 89
= 766 336
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
imp 335 4557
imp 4558 89
imp 4559 114
imp 4552 4560
all 4561
all 4562
all 4563
spec 349 5 1704
spec 4564 1 4565
spec 347 0 4566
spec 4545 17 4567
spec 4518 0 4568
mp 1236 4569 1704
mp 366 4570 1704
intro 4571
mp 1236 1704 1704
intro 4573
intro 4574
mp 1238 1704 4575
intro 4576
dne 4577
mp 1236 4572 4578
intro 4579
mp 506 1704 1704
intro 4581
intro 4582
mp 1238 1704 4583
intro 4584
dne 4585
mp 506 4580 4586
intro 4587
mp 1239 1704 1704
intro 4589
intro 4590
mp 1241 1704 4591
intro 4592
dne 4593
mp 1239 4588 4594
intro 4595
mp 1241 1704 4448
intro 4597
dne 4598
mp 383 4596 4599
intro 4600
mp 1242 1704 1704
intro 4602
intro 4603
mp 1244 1704 4604
intro 4605
dne 4606
mp 1242 4601 4607
intro 4608
mp 1244 1704 4464
intro 4610
dne 4611
mp 366 4609 4612
intro 4613
mp 1245 4614 1704
mp 4489 1704 4615
intro 4616
gen 4617
mp 1247 1704 4618
intro 4619
dne 4620
mp 4488 1704 4621
intro 4622
gen 4623
mp 1250 1704 4624
intro 4625
dne 4626
intro 4627
gen 4628
mp 1253 4487 4629
intro 4630
imp 751 1756
spec 4632 1 1704
+ 137 69
+ 0 70
= 4634 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
spec 1143 1 1704
spec 1142 17 4643
+ 122 69
= 4645 4635
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
+ 122 70
= 4634 4653
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
+ 235 158
+ 137 577
= 4661 4662
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
+ 137 158
= 4670 1791
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
= 4661 1791
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4677 4684
imp 4669 4685
+ 766 1178
= 4687 1190
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
= 4687 1181
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 1188 4701
imp 4694 4702
all 4703
spec 1176 1 1704
spec 1175 17 4705
spec 4704 5 4706
spec 4686 0 4707
+ 137 70
= 4645 4709
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
= 1133 4662
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4677 4723
spec 1200 1 1704
spec 1199 5 4725
spec 4724 17 4726
+ 137 1147
= 1156 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
= 70 235
imp 4736 89
all 4737
imp 4738 89
+ 137 1763
= 4740 1766
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 4677
imp 4739 4748
= 577 766
imp 4750 89
all 4751
imp 4752 89
* 773 5
+ 122 4754
* 773 1
+ 17 4756
= 4755 4757
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 1188
imp 4753 4765
all 4766
spec 1210 1 1704
spec 1209 122 4768
spec 4767 5 4769
spec 4749 17 4770
mp 751 4771 1704
+ 235 1763
= 4773 1766
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
+ 17 1763
+ 235 1765
= 4781 4782
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4780 4789
+ 17 4754
+ 122 4756
= 4791 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4764 4799
all 4800
spec 1200 122 1704
spec 4801 17 4802
spec 4790 5 4803
mp 1155 4804 1704
mp 4735 4772 4805
mp 4716 4727 4806
mp 4660 4708 4807
spec 1213 1 1704
spec 1212 5 4809
mp 488 4810 1704
mp 4652 4808 4811
mp 4642 4644 4812
mp 685 4633 4813
mp 751 4814 1704
intro 4815
intro 4816
gen 4817
intro 4818
intro 4819
gen 4820
gen 4821
gen 4822
mp 1224 4631 4823
intro 4824
+ 0 1180
= 1179 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
= 1807 1134
imp 4834 89
all 4835
imp 4836 89
spec 4831 0 1704
= 1800 4635
spec 4835 1 1704
= 158 1
* 1 17
+ 0 158
= 1 4843
= 4843 1
+ 0 4842
spec 3 4842 1704
= 4843 2
* 1 122
= 577 4849
spec 66 17 1704
spec 4850 1 4851
refl 4635
law 4853
subst 4848 70 4842 4852 4854
subst 4845 4846 4842 4847 4855
subst 4844 4635 4842 4856 4854
subst 4841 4842 4635 4857 4852
= 1 158
refl 70
law 4860
subst 4859 70 5 1704 4861
subst 2843 70 4635 4858 4862
subst 1809 5 4635 4863 1819
mp 4839 4840 4864
intro 4865
mp 4837 4838 4866
intro 4867
mp 4833 1704 4868
intro 4869
gen 4870
mp 473 1704 4871
intro 4872
dne 4873
intro 4874
gen 4875
gen 4876
mp 1214 4825 4877
intro 4878
+ 122 1765
= 4740 4880
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
+ 235 4754
+ 137 4756
= 4888 4889
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
* 869 5
+ 766 4897
* 869 1
+ 235 4899
= 4898 4900
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
* 773 622
+ 235 4908
= 4909 4889
imp 4910 89
all 4911
imp 4912 89
spec 4905 69 1704
* 766 69
+ 137 4915
* 766 70
+ 122 4917
= 4916 4918
spec 4911 70 1704
= 4909 1
* 766 17
* 4922 5
+ 137 4923
* 773 122
* 4925 17
+ 235 4926
= 4927 1
+ 235 4922
= 4929 1
= 4740 1
* 4922 1
+ 122 4932
* 4925 5
+ 137 4934
= 4935 1
* 17 766
* 1 4937
+ 4938 122
* 773 158
+ 137 4940
= 1 4941
= 4941 1
+ 122 4938
+ 1 137
= 138 4945
spec 15 122 1704
spec 4946 4938 4947
= 4941 138
= 4940 1
* 766 4842
* 5 122
* 773 4952
= 4953 1
* 1 4922
* 5 4925
= 4956 59
* 1 773
= 4756 4958
spec 66 766 1704
spec 4959 17 4960
refl 4955
law 4962
subst 4957 4922 4937 4961 4963
* 1 766
* 4965 17
* 5 773
* 4967 1
* 5 4756
= 4968 4969
spec 86 1 1704
spec 85 766 4971
spec 4970 17 4972
* 1765 17
* 4754 122
= 4975 4849
spec 4959 1 4960
refl 4974
law 4978
subst 4976 1765 4965 4977 4979
= 1 4975
* 4754 1
* 773 59
= 4982 4983
* 4897 1
* 869 59
= 4985 4986
all 4987
spec 86 766 1704
spec 4988 1 4989
spec 4984 17 4990
subst 4981 4974 4951 4991 4979
subst 4954 4974 4966 4980 4992
subst 4954 4966 4955 4973 4993
subst 4954 4955 4938 4964 4994
= 4940 4756
refl 4917
law 4997
subst 4996 70 4842 4852 4998
subst 4950 4951 4938 4995 4999
refl 4918
law 5001
subst 4949 4917 4938 5000 5002
subst 4943 4944 4939 4948 5003
subst 4942 4918 4939 5004 5002
= 4935 138
= 4934 1
* 4937 1
* 122 773
* 5009 5
= 5010 1
* 17 4965
* 122 4967
= 5013 1
* 4842 766
* 4952 1
* 5 577
= 5016 5017
spec 85 17 4971
spec 5018 766 5019
* 70 766
* 158 773
= 5022 4958
refl 5021
law 5024
subst 5023 70 4842 4852 5025
= 1 5022
* 158 1
* 122 59
= 5028 5029
* 1178 1
* 137 59
= 5031 5032
all 5033
spec 86 17 1704
spec 5034 1 5035
spec 5030 766 5036
subst 5027 5021 5012 5037 5025
subst 5014 5021 5015 5026 5038
subst 5014 5015 4938 5020 5039
* 17 1765
* 122 4754
= 5042 577
refl 5041
law 5044
subst 5043 1765 4965 4977 5045
* 5009 1
* 122 4756
= 5047 5048
spec 5034 766 5035
spec 5049 1 5050
subst 5011 5041 5012 5046 5051
subst 5011 5012 4938 5040 5052
= 4934 64
refl 4932
law 5055
subst 5054 4922 4937 4961 5056
subst 5007 5008 4938 5053 5057
refl 4933
law 5059
subst 5006 4932 4938 5058 5060
subst 4936 4944 4939 4948 5061
subst 4936 4939 4918 5005 5062
+ 137 64
= 4740 5064
= 1 4925
refl 4922
law 5067
subst 5066 4922 235 1704 5068
refl 1148
law 5070
subst 5065 235 4922 5069 5071
subst 4931 4933 4918 5063 5072
subst 4930 1148 4918 5073 1704
+ 235 4842
= 4927 5075
refl 4924
law 5077
subst 5076 4922 235 1704 5078
subst 4928 1146 4918 5074 5079
* 5 4937
+ 5081 137
= 1 4927
+ 137 5081
+ 235 1
+ 1 235
= 5085 5086
spec 15 137 1704
spec 5087 5081 5088
= 4927 5085
= 4926 1
* 4937 5
* 5009 17
= 5093 1
* 5 766
* 17 5095
* 17 773
* 122 5097
= 5098 1
* 5 17
* 5100 766
* 17 122
* 5102 1
* 17 577
= 5103 5104
all 5030
spec 86 5 1704
spec 5106 17 5107
spec 5105 766 5108
* 69 766
* 622 773
= 5111 4958
spec 4850 5 4851
refl 5110
law 5114
subst 5112 69 5100 5113 5115
= 1 5111
* 622 1
* 122 70
= 5118 5119
spec 5034 5 5035
spec 5120 766 5121
subst 5117 5110 5096 5122 5115
subst 5099 5110 5101 5116 5123
subst 5099 5101 5081 5109 5124
* 17 1763
* 773 17
* 122 5127
= 5128 577
spec 4959 5 4960
refl 5126
law 5131
subst 5129 1763 5095 5130 5132
spec 5049 5 5050
subst 5094 5126 5096 5133 5134
subst 5094 5096 5081 5125 5135
= 4926 4842
refl 4923
law 5138
subst 5137 4922 4937 4961 5139
subst 5091 5092 5081 5136 5140
subst 5090 4923 5081 5141 5078
subst 4928 5084 5082 5089 5142
subst 5083 4924 5082 5143 5078
= 4909 5085
= 4908 1
* 766 5100
* 773 5102
= 5148 1
* 5 4922
* 17 4925
= 5151 70
refl 5150
law 5153
subst 5152 4922 4937 4961 5154
* 5095 17
* 5097 1
* 17 4756
= 5157 5158
spec 5106 766 5107
spec 5159 17 5160
* 1763 17
* 5127 122
= 5163 4849
refl 5162
law 5165
subst 5164 1763 5095 5130 5166
= 1 5163
* 5127 1
* 773 70
= 5169 5170
spec 4988 5 4989
spec 5171 17 5172
subst 5168 5162 5147 5173 5166
subst 5149 5162 5156 5167 5174
subst 5149 5156 5150 5161 5175
subst 5149 5150 5081 5155 5176
= 4908 4756
refl 4915
law 5179
subst 5178 69 5100 5113 5180
subst 5146 5147 5081 5177 5181
refl 4916
law 5183
subst 5145 4915 5081 5182 5184
subst 4921 5084 5082 5089 5185
subst 4921 5082 4924 5144 5186
subst 4921 4924 4918 5080 5187
mp 4919 4920 5188
intro 5189
mp 4913 4914 5190
intro 5191
mp 4907 1704 5192
intro 5193
gen 5194
mp 1151 1704 5195
intro 5196
dne 5197
mp 4896 1704 5198
intro 5199
gen 5200
mp 1154 1704 5201
intro 5202
dne 5203
mp 4887 1704 5204
intro 5205
gen 5206
mp 1204 1704 5207
intro 5208
dne 5209
intro 5210
intro 5211
gen 5212
gen 5213
gen 5214
gen 5215
mp 1211 4879 5216
intro 5217
= 4740 4782
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
spec 5223 1 1704
= 1181 1179
spec 4730 5 1704
* 235 17
+ 137 5229
= 1 5230
refl 1179
law 5232
subst 5231 1179 1181 1704 5233
mp 5227 5228 5234
intro 5235
mp 4732 5226 5236
intro 5237
mp 5225 1704 5238
intro 5239
gen 5240
mp 1184 1704 5241
intro 5242
dne 5243
mp 4735 1704 5244
intro 5245
gen 5246
mp 1187 1704 5247
intro 5248
dne 5249
intro 5250
gen 5251
gen 5252
gen 5253
mp 1201 5218 5254
intro 5255
= 4773 4880
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
+ 766 4754
= 5264 4889
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
+ 773 4897
= 5272 4900
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
* 902 5
+ 869 5280
* 902 1
+ 766 5282
= 5281 5283
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
* 869 143
+ 773 5291
= 5292 4900
imp 5293 89
all 5294
imp 5295 89
spec 5288 145 1704
* 773 145
+ 766 5298
* 773 25
+ 137 5300
= 5299 5301
spec 5294 25 1704
= 5292 1
+ 766 4925
+ 5305 4754
* 869 137
+ 773 5307
* 869 17
+ 5308 5309
= 5310 1
+ 235 5127
+ 5312 4754
* 869 122
+ 766 5314
+ 5315 5309
= 5316 1
+ 4888 5127
+ 766 5309
+ 5319 5314
= 5320 1
+ 4889 5127
+ 235 4897
+ 5323 5314
= 5324 1
+ 5097 137
+ 4958 5326
* 869 145
+ 235 5328
= 1 5329
= 5329 1
+ 4958 5097
+ 137 5332
* 5 869
* 122 869
+ 5334 5335
+ 235 5336
= 5337 1
+ 137 5097
+ 4958 5339
+ 235 5335
+ 5334 5341
+ 5334 1
= 5342 5343
spec 5087 5097 5088
refl 5340
law 5346
subst 5344 5339 5326 5345 5347
+ 235 5343
+ 5334 5085
= 5349 5350
+ 766 8
+ 766 1
+ 5 5353
= 5352 5354
all 5355
spec 34 137 1704
spec 5356 4958 5357
spec 5351 5097 5358
subst 5338 5340 5327 5348 5359
= 5329 5085
= 5328 1
* 773 42
* 869 1804
= 5364 1
+ 4756 5127
+ 4897 5314
= 5367 1
+ 4958 5127
+ 5334 5314
= 5370 5343
* 1 869
= 4899 5372
spec 66 773 1704
spec 5373 17 5374
refl 5369
law 5376
subst 5371 5127 5097 5375 5377
+ 1 5314
= 5367 5379
spec 5373 1 5374
refl 5366
law 5382
subst 5380 4756 4958 5381 5383
subst 5368 5369 5332 5378 5384
* 869 8
+ 4897 4899
= 5386 5387
* 902 8
+ 5280 5282
= 5389 5390
all 5391
spec 74 773 1704
spec 5392 1 5393
spec 5388 17 5394
subst 5365 5366 5332 5385 5395
= 5328 4899
= 123 3095
spec 15 17 1704
spec 5398 1 5399
refl 5300
law 5401
subst 5397 25 42 5400 5402
subst 5362 5363 5332 5396 5403
refl 5301
law 5405
subst 5361 5300 5332 5404 5406
subst 5331 5333 5327 5360 5407
subst 5330 5301 5327 5408 5406
+ 4958 137
+ 5410 5097
+ 5334 235
+ 5412 5335
= 5413 1
+ 5412 1
= 5415 5350
* 17 902
+ 5417 5
+ 5418 1
+ 5417 8
= 5419 5420
all 5421
spec 23 4958 1704
spec 5422 137 5423
spec 5416 5097 5424
subst 5414 5340 5327 5348 5425
+ 5410 5127
+ 5412 5314
= 5428 5415
refl 5427
law 5430
subst 5429 5127 5097 5375 5431
= 5324 5379
= 5323 1
+ 137 4958
spec 5087 4958 5088
= 5323 5085
refl 4889
law 5438
subst 5437 4756 4958 5381 5439
subst 5434 5435 5410 5436 5440
refl 5322
law 5442
subst 5433 4889 5410 5441 5443
subst 5325 5427 5411 5432 5444
subst 5325 5411 5327 5426 5445
subst 5325 5327 5301 5409 5446
= 5320 5379
refl 5318
law 5449
subst 5448 4888 4889 1704 5450
subst 5321 5322 5301 5447 5451
+ 5097 235
+ 4967 5453
= 1 5320
+ 4967 235
+ 5456 5097
* 17 869
+ 5458 766
+ 5459 5335
= 5460 1
+ 235 5097
+ 4967 5462
+ 766 5335
+ 5458 5464
+ 5458 1
= 5465 5466
+ 1 766
= 5353 5468
spec 15 235 1704
spec 5469 5097 5470
refl 5463
law 5472
subst 5467 5462 5453 5471 5473
+ 5459 1
+ 5458 5353
= 5475 5476
* 122 902
+ 5478 5
+ 5479 1
+ 5478 8
= 5480 5481
all 5482
spec 23 4967 1704
spec 5483 235 5484
spec 5477 5097 5485
subst 5461 5463 5454 5474 5486
+ 5456 5127
+ 5459 5314
= 5489 5475
refl 5488
law 5491
subst 5490 5127 5097 5375 5492
= 5319 1
+ 235 4967
spec 5469 4967 5470
= 5319 5353
spec 5373 5 5374
refl 4888
law 5499
subst 5497 4754 4967 5498 5500
subst 5494 5495 5456 5496 5501
subst 5448 4888 5456 5502 5450
subst 5321 5488 5457 5493 5503
subst 5321 5457 5454 5487 5504
subst 5455 5318 5454 5505 5450
+ 5453 4967
+ 5335 766
+ 5508 5458
= 5509 1
+ 5097 5456
+ 5335 5466
+ 5335 1
+ 5458 5513
= 5512 5514
* 137 902
+ 5516 8
+ 5516 1
+ 5 5518
= 5517 5519
all 5520
spec 34 5097 1704
spec 5521 4967 5522
spec 5515 235 5523
+ 5097 5495
+ 766 5458
+ 5335 5526
= 5527 5513
refl 5525
law 5529
subst 5528 5495 5456 5496 5530
+ 5508 1
+ 5335 5353
= 5532 5533
+ 5516 5
+ 5535 1
= 5536 5517
all 5537
spec 23 5097 1704
spec 5538 235 5539
spec 5534 4967 5540
subst 5510 5525 5511 5531 5541
subst 5510 5511 5454 5524 5542
+ 5453 4754
+ 5508 5309
= 5545 5532
refl 5544
law 5547
subst 5546 4754 4967 5498 5548
+ 1 5309
= 5316 5550
= 5315 1
= 5315 5353
refl 5312
law 5554
subst 5553 5127 5097 5375 5555
subst 5552 5462 5453 5471 5556
refl 5313
law 5558
subst 5551 5312 5453 5557 5559
subst 5317 5544 5507 5549 5560
subst 5317 5507 5454 5543 5561
subst 5317 5454 5318 5506 5562
subst 5317 5318 5301 5452 5563
= 5310 5550
refl 5306
law 5566
subst 5565 5305 5312 1704 5567
subst 5311 5313 5301 5564 5568
+ 5009 766
+ 4967 5570
= 1 5310
+ 5570 4967
* 137 869
+ 5574 773
+ 5575 5458
= 5576 1
+ 4967 766
+ 5009 5578
+ 5574 5466
+ 5574 1
+ 5458 5581
= 5580 5582
* 235 902
+ 5584 8
+ 5584 1
+ 5 5586
= 5585 5587
all 5588
spec 34 5009 1704
spec 5589 4967 5590
spec 5583 766 5591
+ 766 4967
+ 5009 5593
+ 773 5458
+ 5574 5595
= 5596 5581
+ 773 1
+ 1 773
= 5598 5599
spec 15 766 1704
spec 5600 4967 5601
refl 5594
law 5603
subst 5597 5593 5578 5602 5604
+ 5575 1
+ 5574 5598
= 5606 5607
+ 5584 5
+ 5609 1
= 5610 5585
all 5611
spec 23 5009 1704
spec 5612 766 5613
spec 5608 4967 5614
subst 5577 5594 5579 5605 5615
subst 5577 5579 5571 5592 5616
+ 5570 4754
+ 5575 5309
= 5619 5606
refl 5618
law 5621
subst 5620 4754 4967 5498 5622
= 5308 1
+ 766 5009
spec 5600 5009 5601
= 5308 5598
spec 5373 122 5374
refl 5305
law 5629
subst 5627 4925 5009 5628 5630
subst 5624 5625 5570 5626 5631
subst 5565 5305 5570 5632 5567
subst 5311 5618 5573 5623 5633
subst 5311 5573 5571 5617 5634
subst 5572 5306 5571 5635 5567
+ 4967 5009
+ 766 5637
+ 5458 5574
+ 773 5639
= 5640 1
+ 4967 5625
+ 773 5574
+ 5458 5643
= 5644 5466
refl 5642
law 5646
subst 5645 5625 5570 5626 5647
+ 773 5466
+ 5458 5598
= 5649 5650
+ 869 8
+ 869 1
+ 5 5653
= 5652 5654
all 5655
spec 34 766 1704
spec 5656 4967 5657
spec 5651 5009 5658
subst 5641 5642 5571 5648 5659
= 5292 5598
= 5291 1
* 773 1804
+ 17 137
* 869 5664
= 5665 1
+ 4754 4925
+ 5309 5307
= 5668 1
+ 4967 4925
+ 5458 5307
= 5671 5466
refl 5670
law 5673
subst 5672 4925 5009 5628 5674
+ 1 5307
= 5668 5676
refl 5667
law 5678
subst 5677 4754 4967 5498 5679
subst 5669 5670 5637 5675 5680
* 869 25
+ 5309 4899
= 5682 5683
spec 5392 5 5393
spec 5684 122 5685
subst 5666 5667 5637 5681 5686
= 5291 4899
spec 4946 5 4947
refl 5298
law 5690
subst 5688 145 1804 5689 5691
subst 5662 5663 5637 5687 5692
refl 5299
law 5694
subst 5661 5298 5637 5693 5695
subst 5304 5638 5571 5660 5696
subst 5304 5571 5306 5636 5697
subst 5304 5306 5301 5569 5698
mp 5302 5303 5699
intro 5700
mp 5296 5297 5701
intro 5702
mp 5290 1704 5703
intro 5704
gen 5705
mp 4892 1704 5706
intro 5707
dne 5708
mp 5279 1704 5709
intro 5710
gen 5711
mp 4895 1704 5712
intro 5713
dne 5714
mp 5271 1704 5715
intro 5716
gen 5717
mp 1151 1704 5718
intro 5719
dne 5720
mp 5263 1704 5721
intro 5722
gen 5723
mp 1154 1704 5724
intro 5725
dne 5726
intro 5727
intro 5728
gen 5729
gen 5730
gen 5731
gen 5732
mp 1177 5256 5733
intro 5734
+ 122 156
= 1180 5736
imp 5737 89
all 5738
imp 5739 89
= 1180 156
imp 5741 89
all 5742
imp 5743 89
= 1147 5
imp 5745 89
all 5746
imp 5747 89
+ 137 5
= 1147 5749
imp 5750 89
all 5751
imp 5752 89
= 1147 137
imp 5754 89
all 5755
imp 5756 89
imp 5753 5757
imp 5748 5758
= 1765 5
imp 5760 89
all 5761
imp 5762 89
= 1765 18
imp 5764 89
all 5765
imp 5766 89
= 1765 17
imp 5768 89
all 5769
imp 5770 89
imp 5767 5771
imp 5763 5772
all 5773
spec 1131 122 1704
spec 5774 17 5775
spec 5759 158 5776
= 158 158
spec 5742 5 1704
refl 158
law 5780
mp 5778 5779 5781
intro 5782
mp 5744 5777 5783
= 577 1133
spec 5738 1 1704
= 1178 1
= 1 5736
refl 1133
law 5789
subst 5788 1133 1134 1704 5790
+ 0 1178
= 1 5792
= 5792 1
+ 0 4849
spec 3 4849 1704
= 5792 2
* 1 137
= 1180 5798
spec 66 122 1704
spec 5799 1 5800
refl 1134
law 5802
subst 5797 577 4849 5801 5803
subst 5794 5795 4849 5796 5804
subst 5793 1134 4849 5805 5803
subst 5787 4849 1134 5806 5801
subst 5787 1134 1133 5791 5807
mp 5785 5786 5808
intro 5809
mp 5740 5784 5810
mp 1205 1704 5811
intro 5812
gen 5813
mp 1137 1704 5814
intro 5815
dne 5816
mp 581 1704 5817
intro 5818
gen 5819
mp 1140 1704 5820
intro 5821
dne 5822
intro 5823
gen 5824
gen 5825
mp 1144 5735 5826
intro 5827
+ 5 17
= 577 5829
imp 5830 89
all 5831
imp 5832 89
= 1180 17
imp 5834 89
all 5835
imp 5836 89
= 1180 18
imp 5838 89
all 5839
imp 5840 89
= 1180 5
imp 5842 89
all 5843
imp 5844 89
imp 5841 5845
imp 5837 5846
= 1147 17
imp 5848 89
all 5849
imp 5850 89
= 1147 18
imp 5852 89
all 5853
imp 5854 89
imp 5855 5748
imp 5851 5856
all 5857
spec 1126 17 1704
spec 5858 1 5859
spec 5847 5 5860
mp 1122 5861 1704
= 25 42
spec 15 5 1704
spec 5863 1 5864
subst 5845 8 13 5865 1704
mp 5833 5862 5866
intro 5867
intro 5868
gen 5869
gen 5870
gen 5871
mp 1132 5828 5872
intro 5873
= 1180 3089
imp 5875 89
all 5876
= 1147 122
imp 5878 89
all 5879
imp 5880 89
+ 1494 1
= 5882 137
imp 5883 89
all 5884
imp 5885 89
subst 3339 17 0 1704 3408
spec 97 137 1704
subst 5763 0 17 5887 5888
intro 5889
= 123 0
imp 5891 89
all 5892
imp 5893 89
spec 1113 17 1704
+ 1025 1
+ 0 137
= 5896 5897
imp 5898 89
all 5899
imp 5900 89
+ 5749 1
+ 0 5
= 5902 5903
imp 5904 89
all 5905
imp 5906 89
= 138 0
imp 5908 89
all 5909
imp 5910 89
imp 5907 5911
+ 729 1
= 5913 18
imp 5914 89
all 5915
imp 5916 89
= 5085 17
imp 5918 89
all 5919
imp 5920 89
imp 5917 5921
all 5922
spec 176 17 1704
spec 5923 0 5924
spec 5912 122 5925
= 5882 5897
imp 5927 89
all 5928
imp 5929 89
= 5896 1494
imp 5931 89
all 5932
imp 5933 89
+ 137 235
+ 5935 1
= 5936 2372
imp 5937 89
all 5938
imp 5939 89
+ 2372 1
= 5941 5
imp 5942 89
all 5943
imp 5944 89
= 5936 5
imp 5946 89
all 5947
imp 5948 89
imp 5945 5949
imp 5940 5950
+ 0 122
+ 235 766
+ 5953 1
= 5954 17
imp 5955 89
all 5956
imp 5957 89
= 5954 5
imp 5959 89
all 5960
imp 5961 89
imp 118 5962
imp 5958 5963
all 5964
+ 17 122
spec 135 5966 1704
spec 5965 3089 5967
spec 5951 5952 5968
= 5966 3089
= 1025 1
imp 5971 5949
spec 120 5966 1704
spec 5972 3089 5973
= 1 1494
spec 4946 17 4947
refl 3089
law 5977
subst 5975 3089 5966 5976 5978
mp 5970 5974 5979
mp 5934 5969 5980
= 138 5897
imp 5982 89
all 5983
imp 5984 89
= 5941 235
imp 5986 89
all 5987
imp 5988 89
= 5085 5
imp 5990 89
all 5991
imp 5992 89
imp 5993 5945
imp 5989 5994
+ 766 235
+ 5996 1
= 5997 17
imp 5998 89
all 5999
imp 6000 89
= 5997 5
imp 6002 89
all 6003
imp 6004 89
imp 118 6005
imp 6001 6006
all 6007
spec 135 3089 1704
spec 6008 122 6009
spec 5995 5952 6010
mp 5886 6011 1704
= 122 5952
imp 3180 5993
spec 120 122 1704
spec 6014 5952 6015
= 1 5897
spec 3 122 1704
refl 5952
law 6019
subst 6017 5952 122 6018 6020
mp 6013 6016 6021
mp 5985 6012 6022
mp 5930 5981 6023
mp 5901 5926 6024
mp 5894 5895 6025
mp 4489 5890 6026
intro 6027
+ 1145 1
= 6029 137
imp 6030 89
all 6031
imp 6032 89
= 5882 1145
imp 6034 89
all 6035
imp 6036 89
= 5941 4922
imp 6038 89
all 6039
imp 6040 89
+ 4922 1
= 6042 5
imp 6043 89
all 6044
imp 6045 89
imp 6046 5945
imp 6041 6047
spec 6008 1180 6009
spec 6048 122 6049
= 3089 1180
imp 3090 5945
spec 120 3089 1704
spec 6052 1180 6053
= 1 1145
refl 1180
law 6056
subst 6055 1180 3089 1704 6057
mp 6051 6054 6058
mp 6037 6050 6059
+ 5229 1
= 6061 137
imp 6062 89
all 6063
imp 6064 89
= 6029 5229
imp 6066 89
all 6067
imp 6068 89
* 766 122
= 6042 6070
imp 6071 89
all 6072
imp 6073 89
+ 6070 1
= 6075 5
imp 6076 89
all 6077
imp 6078 89
imp 6079 6046
imp 6074 6080
+ 4925 1
= 6082 17
imp 6083 89
all 6084
imp 6085 89
= 6082 5
imp 6087 89
all 6088
imp 6089 89
imp 118 6090
imp 6086 6091
all 6092
spec 135 1180 1704
spec 6093 1178 6094
spec 6081 122 6095
= 5085 235
imp 6097 89
all 6098
imp 6099 89
= 5353 766
imp 6101 89
all 6102
imp 6103 89
= 6042 1763
imp 6105 89
all 6106
imp 6107 89
imp 118 6108
imp 6104 6109
= 5598 773
imp 6111 89
all 6112
imp 6113 89
+ 5127 1
= 6115 4754
imp 6116 89
all 6117
imp 6118 89
imp 118 6119
imp 6114 6120
all 6121
= 5653 122
imp 6123 89
all 6124
imp 6125 89
+ 5309 1
= 6127 158
imp 6128 89
all 6129
imp 6130 89
imp 118 6131
imp 6126 6132
all 6133
all 6134
spec 167 137 1704
spec 6135 137 6136
spec 6122 1 6137
spec 6110 5 6138
spec 102 137 1704
mp 6100 6139 6140
imp 600 596
spec 216 5 1704
spec 6142 1 6143
mp 210 6144 1704
mp 214 6141 6145
mp 6069 6096 6146
= 1178 122
= 5229 1
imp 6149 6079
spec 120 1178 1704
spec 6150 122 6151
mp 6148 6152 1704
mp 6065 6147 6153
mp 6033 6060 6154
mp 5886 6028 6155
mp 5881 1704 6156
intro 6157
= 1765 137
imp 6159 89
all 6160
imp 6161 89
spec 6160 1 1704
= 4728 1494
+ 1 1763
= 6165 4945
= 1763 137
imp 6166 6167
+ 1 5127
= 6169 13
= 5127 5
imp 6170 6171
all 6172
spec 46 1147 1704
spec 6173 122 6174
spec 6168 137 6175
= 4773 1
+ 5229 1147
+ 6070 1763
= 6179 1
* 235 25
* 766 145
= 6182 1
= 6182 1765
refl 6181
law 6185
subst 6184 25 5 1704 6186
subst 6183 1145 1494 1704 6187
= 1 6182
* 766 123
+ 6070 1765
= 6190 6191
* 773 8
+ 4754 4756
= 6193 6194
all 6195
spec 74 235 1704
spec 6196 17 6197
spec 6192 1 6198
subst 6189 6181 6178 6199 6186
subst 6180 6181 1494 6188 6200
= 4773 6165
= 1 6070
refl 5229
law 6204
subst 6203 5229 137 1704 6205
refl 4728
law 6207
subst 6202 137 5229 6206 6208
subst 6177 6178 1494 6201 6209
mp 6164 6176 6210
mp 5878 6163 6211
intro 6212
mp 6162 1704 6213
intro 6214
gen 6215
mp 117 1704 6216
intro 6217
dne 6218
mp 5881 1704 6219
intro 6220
mp 210 6158 6221
intro 6222
dne 6223
mp 5881 1704 6224
intro 6225
gen 6226
mp 5877 1704 6227
intro 6228
dne 6229
mp 5837 1704 6230
intro 6231
gen 6232
mp 580 1704 6233
intro 6234
dne 6235
intro 6236
intro 6237
gen 6238
gen 6239
gen 6240
mp 1127 5874 6241
intro 6242
spec 224 1 1704
spec 223 0 6244
mp 1112 6245 1704
spec 107 1 1704
mp 107 6246 6247
intro 6248
gen 6249
mp 1114 6243 6250
intro 6251
spec 1751 1 1704
mp 685 6253 1704
mp 488 6254 1704
intro 6255
intro 6256
gen 6257
intro 6258
gen 6259
gen 6260
mp 1108 6252 6261
intro 6262
imp 1098 1071
all 6264
imp 1251 89
all 6266
imp 6267 89
ind 1098
spec 6266 0 1704
mp 521 6270 1704
intro 6271
mp 6268 6269 6272
spec 1071 1 1704
intro 6274
gen 6275
mp 6265 6273 6276
mp 1099 6263 6277
intro 6278
imp 1293 89
all 6280
imp 6281 89
imp 1071 6282
all 6283
imp 456 89
all 6285
imp 6286 89
ind 1071
spec 6285 51 1704
mp 541 6289 1704
intro 6290
mp 6287 6288 6291
imp 1662 89
all 6293
imp 6294 89
imp 2600 89
imp 1484 6296
spec 1067 5 1704
spec 6297 1 6298
mp 976 6299 1704
imp 1623 89
all 6301
imp 6302 89
spec 6301 13 1704
mp 1059 1704 1704
intro 6305
intro 6306
mp 1061 1704 6307
intro 6308
dne 6309
mp 1059 6304 6310
intro 6311
mp 6303 1704 6312
intro 6313
gen 6314
mp 1064 6300 6315
intro 6316
dne 6317
mp 6295 1704 6318
intro 6319
gen 6320
mp 1070 1704 6321
intro 6322
dne 6323
intro 6324
gen 6325
mp 6284 6292 6326
mp 1072 6279 6327
intro 6328
= 2667 1595
imp 6330 89
all 6331
imp 6332 89
+ 1600 2665
= 17 6334
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
imp 6333 6339
imp 6340 89
imp 6341 89
imp 1592 6342
imp 6343 89
imp 6344 89
imp 383 6345
imp 6346 89
imp 6347 89
imp 366 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 1747 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
+ 122 766
s 6363
+ 6364 1
= 6365 1966
imp 6366 89
all 6367
imp 6368 89
+ 1971 6363
= 17 6370
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 6369 6375
imp 6376 89
imp 6377 89
imp 1963 6378
imp 6379 89
imp 6380 89
imp 383 6381
imp 6382 89
imp 6383 89
imp 366 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
imp 2627 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
+ 122 773
s 6399
+ 6400 1
= 6401 2088
imp 6402 89
all 6403
imp 6404 89
+ 2093 6399
= 17 6406
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 6405 6411
imp 6412 89
imp 6413 89
imp 2085 6414
imp 6415 89
imp 6416 89
imp 383 6417
imp 6418 89
imp 6419 89
imp 366 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 2723 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
spec 6432 1 1704
= 137 359
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
imp 357 6440
imp 6441 89
= 137 376
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
imp 374 6447
imp 6448 89
= 773 324
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
imp 322 6454
imp 6455 89
= 773 397
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
imp 395 6461
imp 6462 89
= 773 415
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
imp 413 6468
imp 6469 89
imp 6463 6470
imp 6456 6471
imp 1297 6472
all 6473
all 6474
all 6475
= 179 1304
imp 6477 89
all 6478
imp 6479 89
+ 1309 17
= 137 6481
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 6480 6486
imp 6487 89
imp 6488 89
imp 6476 6489
imp 6490 89
imp 6491 89
imp 6449 6492
imp 6493 89
imp 6494 89
imp 6442 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
spec 2625 17 1704
= 351 4491
imp 6502 89
all 6503
imp 6504 89
+ 4496 0
= 122 6506
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 6505 6511
imp 6512 89
* 367 17
s 6514
= 368 6515
imp 6516 89
all 6517
imp 6518 89
* 1 6515
+ 6520 51
= 122 6521
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
imp 6519 6526
imp 6527 89
= 179 653
imp 6529 89
all 6530
imp 6531 89
* 1 653
+ 6533 17
= 766 6534
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
imp 6532 6539
imp 6540 89
* 384 235
s 6542
= 7 6543
imp 6544 89
all 6545
imp 6546 89
* 1 6543
+ 6548 5
= 766 6549
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
imp 6547 6554
imp 6555 89
* 407 235
s 6557
= 406 6558
imp 6559 89
all 6560
imp 6561 89
* 1 6558
+ 6563 18
= 766 6564
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 6562 6569
imp 6570 89
imp 6556 6571
imp 6541 6572
imp 980 6573
all 6574
all 6575
all 6576
imp 6577 3546
imp 6578 89
imp 6579 89
imp 6528 6580
imp 6581 89
imp 6582 89
imp 6513 6583
imp 6584 89
spec 6498 5 1704
mp 6513 1704 1704
mp 6528 1704 1704
= 3803 1333
imp 6589 89
all 6590
imp 6591 89
* 233 766
s 6593
= 429 6594
imp 6595 89
all 6596
imp 6597 89
* 1 6594
+ 6599 122
= 773 6600
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 6598 6605
imp 6606 89
* 946 766
s 6608
= 7 6609
imp 6610 89
all 6611
imp 6612 89
* 1 6609
+ 6614 5
= 773 6615
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
imp 6613 6620
imp 6621 89
* 1263 766
s 6623
= 3839 6624
imp 6625 89
all 6626
imp 6627 89
* 1 6624
+ 6629 145
= 773 6630
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 6628 6635
imp 6636 89
imp 6622 6637
imp 6607 6638
imp 6592 6639
= 3858 1915
imp 6641 89
all 6642
imp 6643 89
* 236 773
s 6645
= 179 6646
imp 6647 89
all 6648
imp 6649 89
* 1 6646
+ 6651 17
= 869 6652
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
imp 6650 6657
imp 6658 89
* 1028 773
s 6660
= 7 6661
imp 6662 89
all 6663
imp 6664 89
* 1 6661
+ 6666 5
= 869 6667
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
imp 6665 6672
imp 6673 89
* 1029 773
s 6675
= 406 6676
imp 6677 89
all 6678
imp 6679 89
* 1 6676
+ 6681 18
= 869 6682
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
imp 6680 6687
imp 6688 89
imp 6674 6689
imp 6659 6690
imp 6644 6691
all 6692
* 256 869
s 6694
= 179 6695
imp 6696 89
all 6697
imp 6698 89
* 1 6695
+ 6700 17
= 902 6701
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
imp 6699 6706
imp 6707 89
* 384 869
s 6709
= 7 6710
imp 6711 89
all 6712
imp 6713 89
* 1 6710
+ 6715 5
= 902 6716
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
imp 6714 6721
imp 6722 89
* 407 869
s 6724
= 406 6725
imp 6726 89
all 6727
imp 6728 89
* 1 6725
+ 6730 18
= 902 6731
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 6729 6736
imp 6737 89
imp 6723 6738
imp 6708 6739
imp 2042 6740
all 6741
all 6742
spec 6743 17 1704
spec 6693 5 6744
spec 6640 1 6745
= 5653 1015
imp 6747 89
all 6748
imp 6749 89
= 3803 902
imp 6751 89
all 6752
imp 6753 89
= 3965 5
imp 6755 89
all 6756
imp 6757 89
imp 6758 3982
imp 6754 6759
spec 3995 773 3997
spec 6760 937 6761
mp 980 6762 1704
spec 112 773 1704
mp 6750 6763 6764
mp 1423 6746 6765
mp 6541 6766 1704
mp 6556 6767 1704
intro 6768
intro 6769
intro 6770
gen 6771
gen 6772
gen 6773
mp 6577 1704 6774
mp 3545 6775 1704
intro 6776
mp 6579 6588 6777
intro 6778
mp 6582 6587 6779
intro 6780
mp 6585 6586 6781
intro 6782
mp 6500 6501 6783
intro 6784
mp 2627 1704 6785
= 179 1584
imp 6787 89
all 6788
imp 6789 89
imp 782 302
imp 6790 6791
all 6792
all 6793
imp 6794 89
imp 6377 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
all 6801
= 179 1955
imp 6803 89
all 6804
imp 6805 89
imp 6806 879
all 6807
all 6808
imp 6809 89
imp 2101 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 911 302
imp 862 6819
all 6820
all 6821
imp 6822 89
imp 858 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
all 6831
= 1876 871
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
imp 868 6837
imp 6838 89
imp 6839 302
imp 862 6840
all 6841
all 6842
imp 6843 89
imp 858 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
all 6852
all 6853
spec 894 17 1704
spec 6854 5 6855
spec 6832 946 6856
spec 6818 3095 6857
+ 137 773
s 6859
+ 6860 1
= 6861 2088
imp 6862 89
all 6863
imp 6864 89
+ 2093 6859
= 17 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6865 6871
imp 6872 89
imp 6873 89
imp 2085 6874
imp 6875 89
imp 6876 89
imp 383 6877
imp 6878 89
imp 6879 89
imp 366 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
+ 235 869
s 6889
+ 6890 1
= 6891 2210
imp 6892 89
all 6893
imp 6894 89
+ 2215 6889
= 17 6896
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
imp 6895 6901
imp 6902 89
imp 6903 89
imp 2207 6904
imp 6905 89
imp 6906 89
imp 383 6907
imp 6908 89
imp 6909 89
imp 366 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
= 122 359
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 357 6923
imp 6924 89
= 122 376
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 374 6930
imp 6931 89
= 766 397
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
imp 395 6937
imp 6938 89
= 766 415
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 413 6944
imp 6945 89
imp 6939 6946
imp 4552 6947
imp 2081 6948
all 6949
all 6950
all 6951
= 122 6866
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
imp 6865 6957
imp 6958 89
imp 6959 89
imp 6952 6960
imp 6961 89
imp 6962 89
imp 6932 6963
imp 6964 89
imp 6965 89
imp 6925 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
spec 6916 5 1704
spec 6969 1 1704
* 51 137
s 6974
= 351 6975
imp 6976 89
all 6977
imp 6978 89
* 1 6975
+ 6980 0
= 235 6981
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 6979 6986
imp 6987 89
= 351 1254
imp 6989 89
all 6990
imp 6991 89
= 351 1016
imp 6993 89
all 6994
imp 6995 89
* 51 235
s 6997
= 7 6998
imp 6999 89
all 7000
imp 7001 89
* 1 6998
+ 7003 5
= 766 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7002 7009
imp 7010 89
imp 7011 4516
imp 6996 7012
spec 6793 0 1704
spec 7013 0 7014
spec 525 1302 1704
mp 6992 7015 7016
mp 6988 7017 1704
mp 366 1704 7018
* 367 137
s 7020
= 368 7021
imp 7022 89
all 7023
imp 7024 89
* 1 7021
+ 7026 51
= 235 7027
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 7025 7032
imp 7033 89
= 368 1254
imp 7035 89
all 7036
imp 7037 89
= 368 1016
imp 7039 89
all 7040
imp 7041 89
* 367 235
s 7043
= 7 7044
imp 7045 89
all 7046
imp 7047 89
* 1 7044
+ 7049 5
= 766 7050
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 7048 7055
imp 7056 89
= 7 6515
imp 7058 89
all 7059
imp 7060 89
+ 6520 5
= 122 7062
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
imp 7061 7067
imp 7068 89
imp 7057 7069
imp 7042 7070
spec 6793 51 1704
spec 7071 51 7072
= 351 937
imp 7074 89
all 7075
imp 7076 89
= 368 6
imp 7078 89
all 7079
imp 7080 89
imp 463 7081
spec 185 51 1704
spec 7082 1302 7083
spec 525 766 1704
mp 7077 7084 7085
mp 7038 7073 7086
mp 7034 7087 1704
mp 383 1704 7088
= 17 902
imp 7090 89
* 407 773
s 7092
= 406 7093
imp 7094 89
all 7095
imp 7096 89
* 1 7093
+ 7098 18
= 869 7099
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 7097 7104
imp 7105 89
+ 407 1
= 7107 1955
imp 7108 89
all 7109
imp 7110 89
+ 1263 1
= 7112 2077
imp 7113 89
all 7114
imp 7115 89
* 1263 869
s 7117
= 7 7118
imp 7119 89
all 7120
imp 7121 89
* 1 7118
+ 7123 5
= 902 7124
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
imp 7122 7129
imp 7130 89
* 1263 235
s 7132
= 7 7133
imp 7134 89
all 7135
imp 7136 89
* 1 7133
+ 7138 5
= 766 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 7137 7144
imp 7145 89
imp 7131 7146
imp 7116 7147
= 179 2199
imp 7149 89
all 7150
imp 7151 89
* 178 902
s 7153
= 7 7154
imp 7155 89
all 7156
imp 7157 89
* 1 7154
+ 7159 5
= 1876 7160
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 7158 7165
imp 7166 89
imp 7167 782
imp 7152 7168
all 7169
spec 7170 3996 1704
spec 7148 8 7171
= 7112 6
imp 7173 89
all 7174
imp 7175 89
imp 3982 7176
spec 185 3996 1704
spec 7177 1333 7178
mp 1919 7179 1704
mp 7111 7172 7180
* 384 773
s 7182
= 7 7183
imp 7184 89
all 7185
imp 7186 89
* 1 7183
+ 7188 5
= 869 7189
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 7187 7194
imp 7195 89
* 256 773
s 7197
= 179 7198
imp 7199 89
all 7200
imp 7201 89
* 1 7198
+ 7203 17
= 869 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 7202 7209
imp 7210 89
= 3803 2038
imp 7212 89
all 7213
imp 7214 89
* 233 869
s 7216
= 429 7217
imp 7218 89
all 7219
imp 7220 89
* 1 7217
+ 7222 122
= 902 7223
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 7221 7228
imp 7229 89
* 946 869
s 7231
= 7 7232
imp 7233 89
all 7234
imp 7235 89
* 1 7232
+ 7237 5
= 902 7238
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
imp 7236 7243
imp 7244 89
= 3839 7118
imp 7246 89
all 7247
imp 7248 89
+ 7123 145
= 902 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 7249 7255
imp 7256 89
imp 7245 7257
imp 7230 7258
imp 7215 7259
= 3858 2160
imp 7261 89
all 7262
imp 7263 89
* 236 902
s 7265
= 179 7266
imp 7267 89
all 7268
imp 7269 89
* 1 7266
+ 7271 17
= 1876 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 7270 7277
imp 7278 89
* 1028 902
s 7280
= 7 7281
imp 7282 89
all 7283
imp 7284 89
* 1 7281
+ 7286 5
= 1876 7287
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 7285 7292
imp 7293 89
* 1029 902
s 7295
= 406 7296
imp 7297 89
all 7298
imp 7299 89
* 1 7296
+ 7301 18
= 1876 7302
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 7300 7307
imp 7308 89
imp 7294 7309
imp 7279 7310
imp 7264 7311
all 7312
* 256 1876
s 7314
= 179 7315
imp 7316 89
all 7317
imp 7318 89
* 1 7315
+ 7320 17
= 1999 7321
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 7319 7326
imp 7327 89
* 384 1876
s 7329
= 7 7330
imp 7331 89
all 7332
imp 7333 89
* 1 7330
+ 7335 5
= 1999 7336
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
imp 7334 7341
imp 7342 89
* 407 1876
s 7344
= 406 7345
imp 7346 89
all 7347
imp 7348 89
* 1 7345
+ 7350 18
= 1999 7351
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 7349 7356
imp 7357 89
imp 7343 7358
imp 7328 7359
imp 3036 7360
all 7361
all 7362
spec 7363 17 1704
spec 7313 5 7364
spec 7260 1 7365
mp 1919 7366 1704
= 429 1955
imp 7368 89
all 7369
imp 7370 89
all 7170
s 3032
= 179 7373
imp 7374 89
all 7375
imp 7376 89
* 178 1876
s 7378
= 7 7379
imp 7380 89
all 7381
imp 7382 89
* 1 7379
+ 7384 5
= 1999 7385
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
imp 7383 7390
imp 7391 89
imp 7392 878
imp 7377 7393
all 7394
all 7395
= 234 2077
imp 7397 89
all 7398
imp 7399 89
* 233 235
s 7401
= 7 7402
imp 7403 89
all 7404
imp 7405 89
* 1 7402
+ 7407 5
= 766 7408
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
imp 7406 7413
imp 7414 89
= 7 7217
imp 7416 89
all 7417
imp 7418 89
+ 7222 5
= 902 7420
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
imp 7419 7425
imp 7426 89
imp 7415 7427
imp 7400 7428
imp 7396 7429
s 3253
= 179 7431
imp 7432 89
all 7433
imp 7434 89
* 178 1999
s 7436
= 7 7437
imp 7438 89
all 7439
imp 7440 89
* 1 7437
+ 7442 5
= 2121 7443
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
imp 7441 7448
imp 7449 89
imp 7450 911
imp 7435 7451
all 7452
all 7453
imp 782 7167
imp 7152 7455
imp 7454 7456
all 7457
* 178 2121
s 7459
= 7 7460
imp 7461 89
all 7462
imp 7463 89
* 1 7460
+ 7465 5
= 2993 7466
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
imp 7464 7471
imp 7472 89
imp 7473 7167
imp 765 7474
all 7475
all 7476
imp 878 7392
imp 919 7478
imp 7477 7479
all 7480
all 7481
* 178 2993
s 7483
= 7 7484
imp 7485 89
all 7486
imp 7487 89
* 1 7484
+ 7489 5
= 3183 7490
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 7488 7495
imp 7496 89
= 1999 775
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 772 7502
imp 7503 89
imp 7497 7504
imp 765 7505
all 7506
all 7507
= 902 823
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
imp 821 7513
imp 7514 89
imp 7515 7450
imp 919 7516
imp 7508 7517
all 7518
all 7519
all 7520
* 178 3183
s 7522
= 7 7523
imp 7524 89
all 7525
imp 7526 89
v n15
* 1 7523
+ 7529 5
= 7528 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7527 7535
imp 7536 89
imp 7537 782
imp 765 7538
all 7539
all 7540
imp 926 7473
imp 919 7542
imp 7541 7543
all 7544
all 7545
all 7546
all 7547
v n16
= 7549 904
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
imp 901 7554
imp 7555 89
imp 7556 782
imp 765 7557
all 7558
all 7559
= 3183 775
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 772 7565
imp 7566 89
imp 926 7567
imp 919 7568
imp 7560 7569
all 7570
all 7571
all 7572
all 7573
all 7574
spec 935 773 1704
spec 7575 766 7576
spec 7548 137 7577
spec 7521 122 7578
spec 7482 1584 7579
spec 7458 17 7580
spec 7430 5 7581
mp 7372 7582 1704
= 429 384
imp 7584 89
all 7585
imp 7586 89
= 234 946
imp 7588 89
all 7589
imp 7590 89
= 234 5
imp 7592 89
all 7593
imp 7594 89
imp 3982 7595
imp 7591 7596
= 1529 17
imp 7598 89
all 7599
imp 7600 89
= 1529 5
imp 7602 89
all 7603
imp 7604 89
imp 118 7605
imp 7601 7606
all 7607
spec 135 178 1704
spec 7608 3996 7609
spec 7597 1584 7610
spec 112 178 1704
mp 7587 7611 7612
mp 1959 7613 1704
mp 7371 7583 7614
mp 331 7615 1704
mp 7211 7367 7616
= 3803 2077
imp 7618 89
all 7619
imp 7620 89
* 946 235
s 7622
= 7 7623
imp 7624 89
all 7625
imp 7626 89
* 1 7623
+ 7628 5
= 766 7629
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
imp 7627 7634
imp 7635 89
imp 7636 7245
imp 7621 7637
imp 7396 7638
spec 7458 178 7580
spec 7639 1 7640
mp 7372 7641 1704
mp 1959 7642 1704
mp 404 7643 1704
mp 7196 7617 7644
mp 7106 7181 7645
intro 7646
= 429 1876
imp 7648 89
all 7649
imp 7650 89
= 3803 6
imp 7652 89
all 7653
imp 7654 89
imp 7595 7655
spec 185 178 1704
spec 7656 902 7657
= 123 1876
imp 7659 89
all 7660
imp 7661 89
imp 3394 89
imp 7663 7595
imp 815 7664
spec 220 17 1704
spec 7665 902 7666
= 429 1915
imp 7668 89
all 7669
imp 7670 89
= 234 6
imp 7672 89
all 7673
imp 7674 89
imp 7675 815
spec 591 17 1704
spec 7676 902 7677
imp 7655 7595
spec 591 178 1704
spec 7679 1333 7680
mp 1959 7681 1704
mp 7671 7678 7682
mp 7662 7667 7683
mp 7091 7684 1704
mp 7651 7658 7685
mp 1919 7647 7686
mp 422 1704 7687
intro 7688
s 3089
+ 7690 1
s 6
s 7692
* 7693 235
s 7694
= 7691 7695
imp 7696 89
all 7697
imp 7698 89
* 1 7695
+ 7700 3089
= 766 7701
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 7699 7706
imp 7707 89
subst 3339 17 902 1704 3408
s 5829
+ 7710 1
s 2077
* 7712 235
s 7713
= 7711 7714
imp 7715 89
all 7716
imp 7717 89
* 1 7714
+ 7719 5829
= 766 7720
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
imp 7718 7725
imp 7726 89
* 1915 137
s 7728
= 179 7729
imp 7730 89
all 7731
imp 7732 89
* 1 7729
+ 7734 17
= 235 7735
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
imp 7733 7740
imp 7741 89
= 1924 7729
imp 7743 89
all 7744
imp 7745 89
+ 7734 766
= 235 7747
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
imp 7746 7752
imp 7753 89
* 2038 235
s 7755
= 3125 7756
imp 7757 89
all 7758
imp 7759 89
* 1 7756
+ 7761 773
= 766 7762
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 7760 7767
imp 7768 89
= 7 7756
imp 7770 89
all 7771
imp 7772 89
+ 7761 5
= 766 7774
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
imp 7773 7779
imp 7780 89
imp 7781 3088
imp 7769 7782
* 2160 766
s 7784
= 179 7785
imp 7786 89
all 7787
imp 7788 89
* 1 7785
+ 7790 17
= 773 7791
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
imp 7789 7796
imp 7797 89
= 7 7785
imp 7799 89
all 7800
imp 7801 89
+ 7790 5
= 773 7803
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
imp 7802 7808
imp 7809 89
imp 7810 114
imp 7798 7811
all 7812
= 7 7198
imp 7814 89
all 7815
imp 7816 89
+ 7203 5
= 869 7818
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 7817 7823
imp 7824 89
imp 7825 114
imp 7211 7826
all 7827
all 7828
= 902 324
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
imp 322 7834
imp 7835 89
= 902 336
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
imp 335 7841
imp 7842 89
imp 7843 114
imp 7836 7844
all 7845
all 7846
all 7847
spec 349 137 1704
spec 7848 122 7849
spec 7829 902 7850
spec 7813 235 7851
spec 7783 5 7852
* 1915 773
s 7854
= 1924 7855
imp 7856 89
all 7857
imp 7858 89
* 1 7855
+ 7860 766
= 869 7861
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
imp 7859 7866
imp 7867 89
= 4014 1955
imp 7869 89
all 7870
imp 7871 89
= 4048 2077
imp 7873 89
all 7874
imp 7875 89
* 2038 869
s 7877
= 7 7878
imp 7879 89
all 7880
imp 7881 89
* 1 7878
+ 7883 5
= 902 7884
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
imp 7882 7889
imp 7890 89
imp 7891 7781
imp 7876 7892
spec 7170 902 1704
spec 7893 235 7894
= 4048 2038
imp 7896 89
all 7897
imp 7898 89
imp 4056 4056
imp 7899 7900
+ 2160 1
= 7902 17
imp 7903 89
all 7904
imp 7905 89
= 7902 5
imp 7907 89
all 7908
imp 7909 89
imp 118 7910
imp 7906 7911
all 7912
spec 135 1333 1704
spec 7913 1333 7914
spec 7901 1584 7915
spec 102 1333 1704
mp 4045 7916 7917
spec 112 1333 1704
mp 7872 7918 7919
mp 7872 7895 7920
mp 7868 7921 1704
mp 7754 7853 7922
* 6 235
s 7924
= 429 7925
imp 7926 89
all 7927
imp 7928 89
* 1 7925
+ 7930 122
= 766 7931
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 7929 7936
imp 7937 89
subst 7938 17 902 1704 1704
mp 7742 7923 7939
+ 773 5
s 7941
+ 7942 1
= 7943 7714
imp 7944 89
all 7945
imp 7946 89
+ 7719 7941
= 766 7948
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
imp 7947 7953
imp 7954 89
* 1955 137
s 7956
= 7 7957
imp 7958 89
all 7959
imp 7960 89
* 1 7957
+ 7962 5
= 235 7963
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
imp 7961 7968
imp 7969 89
= 4001 7957
imp 7971 89
all 7972
imp 7973 89
+ 7962 902
= 235 7975
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
imp 7974 7980
imp 7981 89
* 2077 235
s 7983
= 4014 7984
imp 7985 89
all 7986
imp 7987 89
* 1 7984
+ 7989 1876
= 766 7990
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
imp 7988 7995
imp 7996 89
= 7 7984
imp 7998 89
all 7999
imp 8000 89
+ 7989 5
= 766 8002
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 8001 8007
imp 8008 89
= 902 1
imp 8009 8010
imp 7997 8011
* 2199 766
s 8013
= 179 8014
imp 8015 89
all 8016
imp 8017 89
* 1 8014
+ 8019 17
= 773 8020
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 8018 8025
imp 8026 89
= 7 8014
imp 8028 89
all 8029
imp 8030 89
+ 8019 5
= 773 8032
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 8031 8037
imp 8038 89
imp 8039 114
imp 8027 8040
all 8041
spec 7829 1333 7850
spec 8042 869 8043
spec 8012 1 8044
* 1955 773
s 8046
= 4001 8047
imp 8048 89
all 8049
imp 8050 89
* 1 8047
+ 8052 902
= 869 8053
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
imp 8051 8058
imp 8059 89
+ 1955 1
= 8061 1955
imp 8062 89
all 8063
imp 8064 89
+ 2077 1
= 8066 2077
imp 8067 89
all 8068
imp 8069 89
* 2077 869
s 8071
= 7 8072
imp 8073 89
all 8074
imp 8075 89
* 1 8072
+ 8077 5
= 902 8078
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
imp 8076 8083
imp 8084 89
imp 8085 8009
imp 8070 8086
spec 7170 1333 1704
spec 8087 869 8088
spec 102 1584 1704
mp 8065 8089 8090
mp 8060 8091 1704
mp 7982 8045 8092
* 7692 235
s 8094
= 179 8095
imp 8096 89
all 8097
imp 8098 89
* 1 8095
+ 8100 17
= 766 8101
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 8099 8106
imp 8107 89
subst 8108 17 902 1704 1704
mp 7970 8093 8109
subst 7955 869 1 8110 1704
subst 7727 235 5 7940 8111
subst 7708 902 17 7709 8112
mp 422 1704 8113
intro 8114
mp 7091 7689 8115
intro 8116
dne 8117
intro 8118
intro 8119
intro 8120
gen 8121
gen 8122
gen 8123
mp 1963 1704 8124
mp 6377 8125 1704
intro 8126
mp 6380 7089 8127
intro 8128
mp 6383 7019 8129
intro 8130
mp 6386 6973 8131
intro 8132
mp 6971 6972 8133
intro 8134
intro 8135
mp 6794 1704 1704
intro 8137
intro 8138
mp 6796 1704 8139
intro 8140
dne 8141
mp 6794 8136 8142
intro 8143
mp 6377 1704 1704
intro 8145
intro 8146
mp 6796 1704 8147
intro 8148
dne 8149
mp 6377 8144 8150
intro 8151
mp 6797 8152 1704
mp 6918 1704 8153
intro 8154
gen 8155
mp 6799 1704 8156
intro 8157
dne 8158
mp 6888 1704 8159
intro 8160
gen 8161
mp 6802 6858 8162
intro 8163
dne 8164
mp 6392 6786 8165
intro 8166
mp 6395 6435 8167
intro 8168
mp 6434 1704 8169
intro 8170
gen 8171
mp 3547 3561 8172
intro 8173
dne 8174
intro 8175
mp 961 1704 1704
intro 8177
intro 8178
mp 963 1704 8179
intro 8180
dne 8181
mp 961 8176 8182
intro 8183
mp 945 1704 1704
intro 8185
intro 8186
mp 963 1704 8187
intro 8188
dne 8189
mp 945 8184 8190
intro 8191
mp 964 1704 1704
intro 8193
intro 8194
mp 966 1704 8195
intro 8196
dne 8197
mp 964 8192 8198
intro 8199
mp 966 1704 4448
intro 8201
dne 8202
mp 383 8200 8203
intro 8204
mp 967 1704 1704
intro 8206
intro 8207
mp 969 1704 8208
intro 8209
dne 8210
mp 967 8205 8211
intro 8212
mp 969 1704 4464
intro 8214
dne 8215
mp 366 8213 8216
intro 8217
mp 970 8218 1704
mp 6398 1704 8219
intro 8220
gen 8221
mp 972 1704 8222
intro 8223
dne 8224
mp 6362 1704 8225
intro 8226
gen 8227
mp 975 1704 8228
intro 8229
dne 8230
intro 8231
gen 8232
gen 8233
mp 1068 6329 8234
intro 8235
imp 7825 89
all 8237
imp 911 89
all 8239
imp 8240 89
= 1876 295
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 293 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
all 8251
spec 563 766 1704
spec 8252 235 8253
spec 8241 5 8254
= 7 653
imp 8256 89
all 8257
imp 8258 89
+ 6533 5
= 766 8260
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
imp 8259 8265
imp 8266 89
= 179 6594
imp 8268 89
all 8269
imp 8270 89
+ 6599 17
= 773 8272
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
imp 8271 8277
imp 8278 89
= 7 6594
imp 8280 89
all 8281
imp 8282 89
+ 6599 5
= 773 8284
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
imp 8283 8289
imp 8290 89
imp 8291 114
imp 8279 8292
= 7 6646
imp 8294 89
all 8295
imp 8296 89
+ 6651 5
= 869 8298
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
imp 8297 8303
imp 8304 89
imp 8305 114
imp 6659 8306
all 8307
= 7 6695
imp 8309 89
all 8310
imp 8311 89
+ 6700 5
= 902 8313
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 8312 8318
imp 8319 89
imp 8320 114
imp 6708 8321
all 8322
all 8323
= 1876 324
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 322 8329
imp 8330 89
= 1876 336
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 335 8336
imp 8337 89
imp 8338 114
imp 8331 8339
all 8340
all 8341
all 8342
spec 349 235 1704
spec 8343 137 8344
spec 8324 17 8345
spec 8308 1 8346
spec 8293 5 8347
= 429 137
imp 8349 89
all 8350
imp 8351 89
= 234 235
imp 8353 89
all 8354
imp 8355 89
imp 7427 8291
imp 8356 8357
imp 7167 878
imp 862 8359
all 8360
spec 8361 17 1704
spec 8358 1 8362
mp 8352 8363 1704
mp 7825 8364 1704
mp 8267 8348 8365
mp 6541 8366 1704
subst 7427 1 5 8367 1704
mp 7211 1704 8368
intro 8369
gen 8370
mp 8238 8255 8371
intro 8372
dne 8373
intro 8374
intro 8375
intro 8376
gen 8377
gen 8378
gen 8379
gen 8380
gen 8381
gen 8382
gen 8383
mp 936 8236 8384
intro 8385
imp 637 488
imp 463 8387
all 8388
+ 235 17
+ 8390 1
= 8391 5
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
imp 8389 8396
imp 8397 89
imp 8398 89
imp 463 8399
imp 8400 89
imp 8401 89
all 8402
+ 2492 1
= 8404 5
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
imp 599 8409
imp 8410 89
imp 8411 89
imp 463 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
spec 609 123 1704
spec 8417 5 8418
= 179 773
imp 8420 89
all 8421
imp 8422 89
imp 8423 6819
all 8424
all 8425
imp 8426 89
imp 1400 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 878 830
imp 862 8436
all 8437
all 8438
imp 8439 89
all 8440
= 8 235
imp 8442 89
all 8443
imp 8444 89
imp 8445 488
imp 463 8446
all 8447
= 5353 5
imp 8449 89
all 8450
imp 8451 89
imp 911 830
imp 8423 8453
all 8454
all 8455
imp 8456 89
all 8457
imp 8458 89
imp 8452 8459
imp 8448 8460
imp 463 8461
= 5598 5
imp 8463 89
all 8464
imp 8465 89
imp 7167 830
imp 765 8467
all 8468
all 8469
imp 8470 89
all 8471
imp 8472 89
imp 8466 8473
imp 599 8474
imp 463 8475
all 8476
= 5653 5
imp 8478 89
all 8479
imp 8480 89
imp 7504 830
imp 765 8482
all 8483
all 8484
imp 8485 89
all 8486
imp 8487 89
imp 8481 8488
imp 599 8489
imp 463 8490
all 8491
all 8492
spec 843 137 1704
spec 8493 122 8494
spec 8477 17 8495
spec 8462 1 8496
mp 463 8497 1704
mp 8389 8498 1704
= 5085 8390
imp 8500 89
all 8501
imp 8502 89
= 5353 2492
imp 8504 89
all 8505
imp 8506 89
imp 8408 8452
imp 8507 8508
= 5598 17
imp 8510 89
all 8511
imp 8512 89
imp 118 8466
imp 8513 8514
all 8515
spec 135 137 1704
spec 8516 5749 8517
spec 8509 1 8518
= 5749 5749
spec 8501 5 1704
refl 5749
law 8522
mp 8520 8521 8523
intro 8524
mp 8503 8519 8525
mp 8395 8526 1704
mp 5993 8499 8527
= 179 869
imp 8529 89
all 8530
imp 8531 89
imp 7167 302
imp 8532 8533
all 8534
all 8535
imp 8536 89
imp 1541 8537
imp 8538 89
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
* 236 122
s 8546
= 234 8547
imp 8548 89
all 8549
imp 8550 89
* 1 8547
+ 8552 137
= 5 8553
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 8551 8558
imp 8559 89
= 7 650
imp 8561 89
all 8562
imp 8563 89
* 1 650
+ 8565 5
= 137 8566
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
imp 8564 8571
imp 8572 89
= 122 8566
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
imp 8564 8578
imp 8579 89
imp 8573 8580
imp 8423 8581
all 8582
all 8583
imp 8584 89
imp 8560 8585
imp 8586 89
imp 8587 89
all 8588
imp 8445 685
imp 463 8590
all 8591
= 8 766
imp 8593 89
all 8594
imp 8595 89
imp 8596 751
imp 463 8597
all 8598
* 1302 137
s 8600
= 179 8601
imp 8602 89
all 8603
imp 8604 89
* 1 8601
+ 8606 17
= 5 8607
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
imp 8605 8612
imp 8613 89
= 235 775
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
imp 772 8619
imp 8620 89
imp 8621 789
imp 8532 8622
all 8623
all 8624
imp 8625 89
imp 8614 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 596 8631
imp 8599 8632
imp 747 8633
imp 596 641
imp 463 8635
all 8636
= 5 6534
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
imp 6532 8642
imp 8643 89
= 766 871
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
imp 868 8649
imp 8650 89
= 122 871
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
imp 868 8656
imp 8657 89
imp 8651 8658
imp 765 8659
all 8660
all 8661
imp 8662 89
imp 8644 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 637 8668
imp 8637 8669
imp 633 8670
all 8671
spec 805 1 1704
spec 804 5 8673
spec 8672 122 8674
spec 8634 17 8675
mp 568 8676 1704
mp 8592 8677 1704
= 8404 17
imp 8679 89
all 8680
imp 8681 89
= 123 2492
imp 8683 89
all 8684
imp 8685 89
+ 773 137
= 138 8687
imp 8688 89
all 8689
imp 8690 89
+ 8687 1
= 8692 5
imp 8693 89
all 8694
imp 8695 89
imp 8696 815
imp 8691 8697
imp 118 5993
imp 5921 8699
all 8700
spec 135 17 1704
spec 8701 8390 8702
spec 8698 5 8703
+ 17 235
= 8705 8390
spec 8684 235 1704
spec 5398 235 5399
mp 8706 8707 8708
intro 8709
mp 8686 8704 8710
mp 8682 8711 1704
mp 127 8678 8712
= 179 902
imp 8714 89
all 8715
imp 8716 89
imp 7392 302
imp 8717 8718
all 8719
all 8720
imp 8721 89
imp 2476 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
spec 8728 1 1704
imp 911 8580
imp 8423 8732
all 8733
all 8734
imp 8735 89
imp 8560 8736
imp 8737 89
spec 8540 17 1704
mp 8560 1704 1704
= 429 869
imp 8741 89
all 8742
imp 8743 89
= 235 4254
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
imp 4253 8749
imp 8750 89
= 137 4254
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
imp 4253 8756
imp 8757 89
imp 8751 8758
imp 8744 8759
= 235 871
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 868 8765
imp 8766 89
imp 8651 8767
imp 8717 8768
all 8769
spec 8770 5 1704
spec 8760 1 8771
mp 8423 8772 1704
= 7 3913
imp 8774 89
all 8775
imp 8776 89
+ 3918 5
= 1876 8778
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 8777 8783
imp 8784 89
imp 8785 8751
imp 8744 8786
imp 7392 8651
imp 8717 8788
all 8789
spec 8790 5 1704
spec 8787 1 8791
mp 8423 8792 1704
mp 911 8793 1704
mp 8573 8773 8794
intro 8795
intro 8796
gen 8797
gen 8798
mp 8735 8740 8799
intro 8800
mp 8738 8739 8801
intro 8802
mp 8542 8731 8803
intro 8804
intro 8805
mp 8584 1704 1704
intro 8807
intro 8808
mp 8586 1704 8809
intro 8810
dne 8811
mp 8584 8806 8812
intro 8813
intro 8740
intro 8815
mp 8586 1704 8816
intro 8817
dne 8818
mp 8560 8814 8819
intro 8820
mp 8587 8821 1704
mp 8730 1704 8822
intro 8823
gen 8824
mp 8589 8713 8825
intro 8826
dne 8827
mp 8545 1704 8828
intro 8829
gen 8830
mp 8441 8528 8831
intro 8832
dne 8833
intro 8834
mp 8395 1704 1704
intro 8836
intro 8837
mp 8397 1704 8838
intro 8839
dne 8840
mp 8395 8835 8841
intro 8842
mp 8389 1704 1704
intro 8844
intro 8845
mp 8397 1704 8846
intro 8847
dne 8848
mp 8389 8843 8849
intro 8850
mp 8398 1704 1704
intro 8852
intro 8853
mp 8400 1704 8854
intro 8855
dne 8856
mp 8398 8851 8857
intro 8858
mp 463 1704 1704
intro 8860
intro 8861
mp 8400 1704 8862
intro 8863
dne 8864
mp 463 8859 8865
intro 8866
mp 8401 8867 1704
mp 8435 1704 8868
intro 8869
gen 8870
mp 8403 8419 8871
intro 8872
dne 8873
gen 8874
gen 8875
gen 8876
gen 8877
mp 895 8386 8878
intro 8879
= 179 137
imp 8881 89
all 8882
imp 8883 89
imp 878 8580
imp 8884 8885
all 8886
all 8887
imp 8888 89
all 8889
imp 8890 89
imp 596 8891
all 8892
= 25 17
imp 8894 89
all 8895
imp 8896 89
spec 8892 5 1704
spec 102 5 1704
mp 8897 8898 8899
intro 8900
= 179 233
imp 8902 89
all 8903
imp 8904 89
imp 8905 8885
all 8906
all 8907
imp 8908 89
all 8909
imp 8910 89
imp 692 8911
imp 8892 8912
all 8913
= 2 17
imp 8915 89
all 8916
imp 8917 89
= 179 0
imp 8919 89
all 8920
imp 8921 89
imp 8922 831
all 8923
all 8924
imp 8925 89
all 8926
imp 8927 89
imp 8918 8928
ind 8892
= 766 8566
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
imp 8564 8935
imp 8936 89
= 0 295
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
imp 293 8942
imp 8943 89
imp 8937 8944
imp 8922 8945
all 8946
all 8947
spec 8926 0 1704
= 179 17
imp 8950 89
all 8951
imp 8952 89
spec 191 5 1704
= 429 0
imp 8955 89
all 8956
imp 8957 89
= 429 5
imp 8959 89
all 8960
imp 8961 89
imp 107 8962
imp 8958 8963
= 234 17
imp 8965 89
all 8966
imp 8967 89
imp 118 7595
imp 8968 8969
all 8970
spec 135 6 1704
spec 8971 0 8972
spec 8964 5 8973
mp 8922 8974 1704
spec 107 5 1704
mp 8918 8975 8976
mp 8953 8954 8977
intro 8978
dne 8979
intro 8980
intro 8981
gen 8982
gen 8983
mp 8948 8949 8984
intro 8985
intro 8986
mp 8929 8930 8987
mp 596 1704 1704
= 179 236
imp 8990 89
all 8991
imp 8992 89
imp 911 789
imp 8993 8994
all 8995
all 8996
imp 8997 89
all 8998
imp 8999 89
imp 4261 89
all 9001
imp 878 89
all 9003
imp 9004 89
= 902 295
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
imp 293 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
all 9015
spec 563 235 1704
spec 9016 137 9017
spec 9005 5 9018
= 179 1302
imp 9020 89
all 9021
imp 9022 89
imp 7167 8658
imp 9023 9024
all 9025
all 9026
imp 9027 89
all 9028
imp 9029 89
= 179 7402
imp 9031 89
all 9032
imp 9033 89
+ 7407 17
= 5 9035
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
imp 9034 9040
imp 9041 89
imp 8767 8658
imp 862 9043
all 9044
all 9045
imp 9046 89
imp 9042 9047
imp 9048 89
imp 9049 89
all 9050
= 351 235
imp 9052 89
all 9053
imp 9054 89
imp 8445 1777
imp 463 9056
all 9057
* 236 766
s 9059
= 179 9060
imp 9061 89
all 9062
imp 9063 89
* 1 9060
+ 9065 17
= 5 9066
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
imp 9064 9071
imp 9072 89
= 766 904
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
imp 901 9078
imp 9079 89
= 122 904
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
imp 901 9085
imp 9086 89
imp 9080 9087
imp 8423 9088
all 9089
all 9090
imp 9091 89
imp 9073 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 8445 9097
imp 9058 9098
imp 9055 9099
= 351 766
imp 9101 89
all 9102
imp 9103 89
= 59 773
imp 9105 89
all 9106
imp 9107 89
imp 596 9108
imp 463 9109
all 9110
= 5 7204
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
imp 7202 9116
imp 9117 89
= 773 7160
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
imp 7158 9123
imp 9124 89
= 122 7160
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
imp 7158 9130
imp 9131 89
imp 9125 9132
imp 765 9133
all 9134
all 9135
imp 9136 89
imp 9118 9137
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
imp 8596 9142
imp 9111 9143
imp 9104 9144
all 9145
= 869 775
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
imp 772 9151
imp 9152 89
imp 9153 789
imp 765 9154
all 9155
all 9156
imp 9157 89
imp 761 9158
imp 9159 89
imp 9160 89
all 9161
imp 9162 89
imp 596 9163
imp 754 9164
imp 747 9165
all 9166
all 9167
spec 805 5 1704
spec 9168 122 9169
spec 9146 17 9170
spec 9100 1 9171
mp 633 9172 1704
= 8 773
imp 9174 89
all 9175
imp 9176 89
imp 9177 1777
imp 463 9178
spec 9179 1 1704
mp 463 9180 1704
= 138 766
imp 9182 89
all 9183
imp 9184 89
= 25 235
imp 9186 89
all 9187
imp 9188 89
imp 5993 118
imp 9189 9190
spec 135 1 1704
spec 134 122 9192
spec 9191 235 9193
mp 637 9194 1704
mp 9185 9195 1704
mp 8596 9181 9196
intro 9197
intro 9198
gen 9199
mp 644 9173 9200
= 5598 137
imp 9202 89
all 9203
imp 9204 89
= 25 869
imp 9206 89
all 9207
imp 9208 89
imp 8481 118
imp 9209 9210
spec 134 766 9192
spec 9211 122 9212
= 7 3809
imp 9214 89
all 9215
imp 9216 89
+ 3814 5
= 869 9218
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
imp 9217 9223
imp 9224 89
= 8 869
imp 9226 89
all 9227
imp 9228 89
imp 9225 9229
= 8 902
imp 9231 89
all 9232
imp 9233 89
imp 911 9234
all 9235
= 8 1876
imp 9237 89
all 9238
imp 9239 89
imp 8248 9240
all 9241
all 9242
spec 810 766 1704
spec 9243 235 9244
spec 9236 17 9245
spec 9230 1 9246
mp 4261 9247 1704
mp 9177 9213 9248
mp 9205 9249 1704
mp 637 9201 9250
= 179 937
imp 9252 89
all 9253
imp 9254 89
imp 7392 9087
imp 9255 9256
all 9257
all 9258
imp 9259 89
all 9260
imp 9261 89
spec 9260 1 1704
= 5 235
imp 9264 89
= 429 773
imp 9266 89
all 9267
imp 9268 89
= 766 8313
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
imp 8312 9274
imp 9275 89
= 137 8313
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
imp 8312 9281
imp 9282 89
imp 9276 9283
imp 9269 9284
= 235 7160
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
imp 7158 9290
imp 9291 89
imp 9125 9292
imp 8532 9293
all 9294
spec 9295 5 1704
spec 9285 1 9296
mp 862 9297 1704
= 7 7315
imp 9299 89
all 9300
imp 9301 89
+ 7320 5
= 1999 9303
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
imp 9302 9308
imp 9309 89
imp 9310 9276
imp 9269 9311
imp 7450 9125
imp 8532 9313
all 9314
spec 9315 5 1704
spec 9312 1 9316
mp 862 9317 1704
mp 7167 9318 1704
mp 8767 9298 9319
intro 9320
= 25 766
imp 9322 89
all 9323
imp 9324 89
imp 2843 89
imp 9326 8962
imp 131 9327
spec 220 5 1704
spec 9328 235 9329
= 429 6
imp 9331 89
all 9332
imp 9333 89
imp 9334 131
spec 591 5 1704
spec 9335 235 9336
mp 9023 9337 1704
mp 9325 9330 9338
mp 9265 9339 1704
mp 862 9321 9340
mp 8658 1704 9341
intro 9342
* 6 869
s 9344
= 179 9345
imp 9346 89
all 9347
imp 9348 89
* 1 9345
+ 9350 17
= 137 9351
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
imp 9349 9356
imp 9357 89
subst 1821 5 235 1704 2252
* 1302 902
s 9360
= 7 9361
imp 9362 89
all 9363
imp 9364 89
* 1 9361
+ 9366 5
= 1876 9367
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
imp 9365 9372
imp 9373 89
* 937 869
s 9375
= 7 9376
imp 9377 89
all 9378
imp 9379 89
* 1 9376
+ 9381 5
= 137 9382
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
imp 9380 9387
imp 9388 89
= 234 9361
imp 9390 89
all 9391
imp 9392 89
+ 9366 137
= 1876 9394
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
imp 9393 9399
imp 9400 89
* 937 1876
s 9402
= 1529 9403
imp 9404 89
all 9405
imp 9406 89
* 1 9403
+ 9408 235
= 1999 9409
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
imp 9407 9414
imp 9415 89
= 7 9403
imp 9417 89
all 9418
imp 9419 89
+ 9408 5
= 1999 9421
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
imp 9420 9426
imp 9427 89
imp 9428 3180
imp 9416 9429
* 1015 1999
s 9431
= 179 9432
imp 9433 89
all 9434
imp 9435 89
* 1 9432
+ 9437 17
= 2121 9438
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
imp 9436 9443
imp 9444 89
= 7 9432
imp 9446 89
all 9447
imp 9448 89
+ 9437 5
= 2121 9450
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
imp 9449 9455
imp 9456 89
imp 9457 114
imp 9445 9458
all 9459
* 256 2121
s 9461
= 179 9462
imp 9463 89
all 9464
imp 9465 89
* 1 9462
+ 9467 17
= 2993 9468
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
imp 9466 9473
imp 9474 89
= 7 9462
imp 9476 89
all 9477
imp 9478 89
+ 9467 5
= 2993 9480
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
imp 9479 9485
imp 9486 89
imp 9487 114
imp 9475 9488
all 9489
all 9490
= 3183 324
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
imp 322 9496
imp 9497 89
= 3183 336
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
imp 335 9503
imp 9504 89
imp 9505 114
imp 9498 9506
all 9507
all 9508
all 9509
spec 349 902 1704
spec 9510 869 9511
spec 9491 235 9512
spec 9460 122 9513
spec 9430 1 9514
mp 9401 9515 1704
mp 9374 9516 1704
subst 9389 122 1 9517 1704
intro 9518
* 6 1876
s 9520
= 179 9521
imp 9522 89
all 9523
imp 9524 89
* 1 9521
+ 9526 17
= 1999 9527
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
imp 9525 9532
imp 9533 89
= 1 766
refl 235
law 9536
subst 9535 235 5 9359 9537
subst 9534 5 235 9538 1704
mp 9374 9519 9539
subst 9358 235 5 9359 9540
mp 8658 1704 9541
intro 9542
mp 9265 9343 9543
intro 9544
dne 9545
intro 9546
intro 9547
gen 9548
gen 9549
mp 9027 9263 9550
intro 9551
intro 9552
mp 9046 1704 1704
intro 9554
intro 9555
mp 9048 1704 9556
intro 9557
dne 9558
mp 9046 9553 9559
intro 9560
mp 9042 1704 1704
intro 9562
intro 9563
mp 9048 1704 9564
intro 9565
dne 9566
mp 9042 9561 9567
intro 9568
mp 9049 9569 1704
mp 9262 1704 9570
intro 9571
gen 9572
mp 9051 9251 9573
intro 9574
dne 9575
mp 9030 1704 9576
intro 9577
gen 9578
mp 9002 9019 9579
intro 9580
dne 9581
mp 9000 1704 9582
intro 9583
gen 9584
mp 8890 8989 9585
intro 9586
dne 9587
intro 9588
= 25 178
imp 9590 89
all 9591
imp 9592 89
imp 196 118
imp 9593 9594
spec 134 203 9192
spec 9595 17 9596
spec 112 1 1704
mp 112 9597 9598
mp 692 9599 1704
mp 596 9589 9600
intro 9601
intro 9602
gen 9603
mp 8914 8988 9604
mp 8893 8901 9605
intro 9606
intro 9607
intro 9608
gen 9609
gen 9610
gen 9611
gen 9612
mp 844 8880 9613
intro 9614
mp 299 1704 1704
intro 9616
intro 9617
mp 301 1704 9618
intro 9619
dne 9620
+ 5 294
= 9622 137
spec 9187 294 1704
* 5 318
+ 17 9625
= 9626 1
subst 3091 137 295 1704 3093
spec 5863 294 5864
subst 9627 295 137 9628 9629
mp 9623 9624 9630
intro 9631
mp 9189 1704 9632
intro 9633
gen 9634
mp 298 9621 9635
intro 9636
dne 9637
intro 9638
gen 9639
gen 9640
gen 9641
gen 9642
mp 811 9615 9643
intro 9644
= 7 137
imp 9646 89
all 9647
imp 9648 89
* 7925 1
* 7402 17
s 9651
= 9650 9652
imp 9653 89
all 9654
imp 9655 89
imp 9649 9656
all 9657
imp 9658 89
all 9659
imp 214 641
imp 463 9661
all 9662
* 6 766
s 9664
* 9665 1
* 3726 17
s 9667
= 9666 9668
imp 9669 89
all 9670
imp 9671 89
imp 692 9672
all 9673
imp 9674 89
all 9675
imp 9676 89
imp 9663 9677
imp 633 9678
spec 709 17 1704
spec 9679 5 9680
mp 747 9681 1704
mp 754 9682 1704
= 429 7402
imp 9684 89
all 9685
imp 9686 89
+ 7407 122
= 5 9688
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
imp 9687 9693
imp 9694 89
imp 878 8658
imp 862 9696
all 9697
all 9698
imp 9699 89
imp 9695 9700
imp 9701 89
imp 9702 89
all 9703
imp 9704 89
* 318 5
s 9706
* 317 235
+ 9708 17
* 9707 9709
+ 235 9710
= 9711 324
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
imp 322 9716
imp 9717 89
* 9060 122
s 9719
* 9059 773
+ 9721 137
* 9720 9722
+ 773 9723
= 9724 775
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
imp 772 9729
imp 9730 89
imp 782 9731
imp 765 9732
all 9733
all 9734
imp 9735 89
imp 9718 9736
imp 9737 89
s 303
* 288 137
+ 9740 5
* 9739 9741
+ 137 9742
spec 9703 9743 1704
= 25 317
imp 9745 89
all 9746
imp 9747 89
imp 131 9334
spec 185 5 1704
spec 9749 288 9750
= 138 317
imp 9752 89
all 9753
imp 9754 89
= 25 137
imp 9756 89
all 9757
imp 9758 89
= 123 235
imp 9760 89
all 9761
imp 9762 89
imp 5993 131
imp 9763 9764
= 138 17
imp 9766 89
all 9767
imp 9768 89
imp 118 815
imp 9769 9770
all 9771
spec 135 5 1704
spec 9772 122 9773
spec 9765 288 9774
mp 9759 9775 1704
+ 6974 1
= 9777 317
imp 9778 89
all 9779
imp 9780 89
= 138 6974
imp 9782 89
all 9783
imp 9784 89
= 5085 6997
imp 9786 89
all 9787
imp 9788 89
+ 6997 1
= 9790 5
imp 9791 89
all 9792
imp 9793 89
imp 9794 5993
imp 9789 9795
= 5353 17
imp 9797 89
all 9798
imp 9799 89
imp 118 8452
imp 9800 9801
all 9802
spec 135 122 1704
spec 9803 3695 9804
spec 9796 288 9805
= 122 3695
spec 6014 3695 6015
= 1 6974
spec 56 122 1704
refl 3695
law 9811
subst 9809 3695 122 9810 9812
mp 9807 9808 9813
mp 9785 9806 9814
= 138 137
imp 9816 89
all 9817
imp 9818 89
= 351 256
imp 9820 89
all 9821
imp 9822 89
= 351 233
imp 9824 89
all 9825
imp 9826 89
= 9790 241
imp 9828 89
all 9829
imp 9830 89
imp 5993 9831
imp 9827 9832
= 351 236
imp 9834 89
all 9835
imp 9836 89
+ 4490 1
= 9838 985
imp 9839 89
all 9840
imp 9841 89
imp 118 9842
imp 9837 9843
all 9844
= 9838 158
imp 9846 89
all 9847
imp 9848 89
imp 118 9849
imp 747 9850
all 9851
all 9852
spec 167 51 1704
spec 9853 178 9854
spec 9845 122 9855
spec 9833 122 9856
spec 525 17 1704
mp 9823 9857 9858
spec 102 122 1704
mp 9819 9859 9860
mp 9781 9815 9861
mp 9755 9776 9862
mp 9748 9751 9863
mp 322 1704 9864
* 1 9741
+ 9866 137
* 9867 289
+ 9868 5
= 9743 9869
spec 9713 9867 1704
s 724
* 9872 9709
+ 235 9873
* 1 9709
+ 9875 235
* 9876 318
+ 9877 17
= 9874 9878
* 7402 1
s 9880
* 7401 766
+ 9882 5
* 9881 9883
+ 766 9884
* 1 9883
+ 9886 766
* 9887 7402
+ 9888 5
= 9885 9889
all 9890
* 9060 1
s 9892
* 9059 17
+ 9894 5
* 9893 9895
+ 17 9896
* 1 9895
+ 9898 17
* 9899 9060
+ 9900 5
= 9897 9901
all 9902
all 9903
spec 722 288 1704
spec 9904 137 9905
spec 9891 5 9906
spec 9879 1 9907
mp 9870 9871 9908
intro 9909
mp 9715 9865 9910
intro 9911
mp 9718 1704 9912
* 768 1
= 9914 9723
imp 9915 89
all 9916
imp 9917 89
* 7198 1
= 9919 5
imp 9920 89
all 9921
imp 9922 89
+ 869 5
= 9924 7204
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
imp 7202 9929
imp 9930 89
imp 9923 9931
imp 7211 9932
+ 9882 122
* 9652 9934
= 179 7217
imp 9936 89
all 9937
imp 9938 89
+ 7222 17
= 902 9940
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 9939 9945
imp 9946 89
* 7217 1
= 9948 5
imp 9949 89
all 9950
imp 9951 89
+ 902 5
= 9953 9940
imp 9954 89
all 9955
imp 9956 89
imp 9957 89
imp 9939 9958
imp 9959 89
imp 9952 9960
imp 9947 9961
all 9962
* 3913 1
= 9964 5
imp 9965 89
all 9966
imp 9967 89
+ 1876 5
= 9969 3919
imp 9970 89
all 9971
imp 9972 89
imp 9973 89
imp 3917 9974
imp 9975 89
imp 9968 9976
imp 3926 9977
all 9978
all 9979
= 1999 324
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
imp 322 9985
imp 9986 89
+ 1999 5
= 9988 324
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
imp 322 9993
imp 9994 89
imp 728 9995
imp 9987 9996
all 9997
all 9998
all 9999
spec 742 766 1704
spec 10000 235 10001
spec 9980 5 10002
spec 9963 1 10003
spec 9933 9935 10004
mp 782 10005 1704
= 9914 9720
imp 10007 89
all 10008
imp 10009 89
* 1302 773
s 10011
* 10012 137
s 10013
= 9919 10014
imp 10015 89
all 10016
imp 10017 89
* 10014 5
= 9919 10019
imp 10020 89
all 10021
imp 10022 89
imp 10018 10023
= 9948 17
imp 10025 89
all 10026
imp 10027 89
= 9948 69
imp 10029 89
all 10030
imp 10031 89
imp 10028 10032
all 10033
spec 588 7925 1704
spec 10034 9652 10035
spec 10024 9934 10036
= 7 766
imp 10038 89
all 10039
imp 10040 89
* 6 773
s 10042
* 10043 1
= 10044 10014
imp 10045 89
all 10046
imp 10047 89
imp 10041 10048
spec 10049 5 1704
mp 765 10050 1704
mp 10010 10037 10051
mp 9918 10006 10052
intro 10053
intro 10054
gen 10055
gen 10056
mp 9735 9913 10057
intro 10058
mp 9738 9744 10059
intro 10060
mp 9705 1704 10061
intro 10062
gen 10063
mp 9660 9683 10064
intro 10065
dne 10066
intro 10067
intro 10068
intro 10069
gen 10070
gen 10071
gen 10072
gen 10073
mp 806 9645 10074
intro 10075
mp 322 1704 1704
intro 10077
intro 10078
mp 330 1704 10079
intro 10080
dne 10081
mp 322 1704 10082
mp 328 1704 1704
intro 10084
intro 10085
mp 330 1704 10086
intro 10087
dne 10088
+ 766 17
= 10090 9688
imp 10091 89
all 10092
imp 10093 89
= 9880 17
imp 10095 89
all 10096
+ 773 122
+ 9065 137
= 10098 10099
imp 10100 89
all 10101
imp 10102 89
* 8 7402
+ 10104 122
= 10090 10105
spec 10101 8 1704
* 18 9060
+ 10108 137
= 3095 10109
* 5 7402
+ 10111 122
= 1 773
refl 766
law 10114
subst 10113 766 10112 1704 10115
* 17 9060
+ 10117 137
+ 10118 1
= 10119 10109
* 9060 5
= 1 10121
refl 9880
law 10123
subst 10122 9880 17 1704 10124
subst 3339 17 9880 10125 3408
+ 10118 10121
= 10127 1
* 137 235
* 1 10129
* 1 235
* 5 10129
* 5 235
+ 10133 122
+ 10132 10134
+ 5 10135
+ 10131 10136
+ 10130 10137
+ 1 10138
= 1 10109
= 10109 1
+ 10132 10133
+ 5 10142
+ 10131 10143
+ 10130 10144
+ 1 10145
+ 10146 122
* 235 766
* 5 10148
* 17 10148
+ 10150 4937
+ 17 10151
+ 5095 10152
+ 10149 10153
+ 5 10154
+ 10155 137
= 10156 1
+ 10145 122
+ 1 10158
+ 10154 137
+ 5 10160
= 10161 8
= 10160 1
+ 10144 122
+ 10130 10164
+ 10153 137
+ 10149 10166
+ 10149 1
= 10167 10168
= 10166 1
+ 10143 122
+ 10131 10171
+ 10152 137
+ 5095 10173
+ 5095 1
= 10174 10175
= 10173 1
+ 10142 122
+ 5 10178
+ 10151 137
+ 17 10180
= 10181 25
+ 10151 1
+ 4937 1
+ 10150 10184
= 10183 10185
* 766 773
* 122 10187
+ 10188 5
+ 10189 1
+ 10188 8
= 10190 10191
all 10192
spec 23 10132 1704
spec 10193 10133 10194
spec 10186 122 10195
refl 10179
law 10197
subst 10182 10178 10135 10196 10198
+ 10152 1
+ 17 10183
= 10200 10201
+ 122 8
= 169 10203
all 10204
spec 23 5 1704
spec 10205 10142 10206
spec 10202 122 10207
subst 10177 10179 10136 10199 10208
refl 10172
law 10210
subst 10176 10171 10136 10209 10211
+ 10153 1
+ 5095 10200
= 10213 10214
+ 5097 5
+ 10216 1
+ 5097 8
= 10217 10218
all 10219
spec 23 10131 1704
spec 10220 10143 10221
spec 10215 122 10222
subst 10170 10172 10137 10212 10223
refl 10165
law 10225
subst 10169 10164 10137 10224 10226
+ 10154 1
+ 10149 10213
= 10228 10229
* 17 10187
+ 10231 5
+ 10232 1
+ 10231 8
= 10233 10234
all 10235
spec 23 10130 1704
spec 10236 10144 10237
spec 10230 122 10238
subst 10163 10165 10138 10227 10239
refl 10159
law 10241
subst 10162 10158 10138 10240 10242
+ 10155 1
+ 5 10228
= 10244 10245
spec 23 1 1704
spec 22 10145 10247
spec 10246 122 10248
subst 10157 10159 10139 10243 10249
= 10109 4945
= 10108 1
+ 10129 235
+ 51 10253
* 13 10254
+ 10148 766
+ 51 10256
* 5829 10257
= 10258 1
+ 10130 10131
+ 1 10260
+ 10261 10143
+ 10149 5095
+ 5 10263
+ 10264 10152
= 10265 1
+ 10260 10143
+ 1 10267
+ 10263 10152
+ 5 10269
= 10270 8
+ 10263 1
+ 10149 10175
= 10272 10273
spec 10236 10131 10237
spec 10274 10143 10275
refl 10268
law 10277
subst 10271 10267 10145 10276 10278
+ 10264 1
+ 5 10272
= 10280 10281
spec 22 10260 10247
spec 10282 10143 10283
subst 10266 10268 10146 10279 10284
* 1 10254
* 5 10254
+ 10286 10287
* 5 10257
* 17 10257
+ 10289 10290
= 10291 1
+ 10261 10287
+ 10264 10290
= 10294 10280
= 10290 1
* 5 51
* 5 10253
+ 10297 10298
* 17 10256
+ 1797 10300
= 10301 1
+ 5 10298
+ 17 10300
= 10304 25
+ 10148 1
* 17 10306
+ 10150 70
= 10307 10308
* 122 8
+ 158 577
= 10310 10311
all 10312
spec 74 5 1704
spec 10313 10129 10314
spec 10309 235 10315
refl 10303
law 10317
subst 10305 10298 10142 10316 10318
+ 1 10300
= 10301 10320
spec 53 5 1704
refl 10299
law 10323
subst 10321 10297 5 10322 10324
subst 10302 10303 10143 10319 10325
* 17 351
+ 1797 70
= 10327 10328
spec 10313 51 10314
spec 10329 10253 10330
subst 10296 10299 10143 10326 10331
refl 10293
law 10333
subst 10295 10287 10143 10332 10334
+ 1 10290
= 10291 10336
= 10289 1
* 1 10253
+ 52 10339
* 5 10256
+ 10297 10341
= 10342 1
+ 1 10339
+ 5 10341
= 10345 8
* 5 10306
+ 10149 59
= 10347 10348
spec 74 1 1704
spec 73 10129 10350
spec 10349 235 10351
refl 10344
law 10353
subst 10346 10339 10260 10352 10354
+ 1 10341
= 10342 10356
spec 53 1 1704
refl 10340
law 10359
subst 10357 52 1 10358 10360
subst 10343 10344 10261 10355 10361
* 5 351
+ 10297 59
= 10363 10364
spec 73 51 10350
spec 10365 10253 10366
subst 10338 10340 10261 10362 10367
refl 10288
law 10369
subst 10337 10286 10261 10368 10370
subst 10292 10293 10262 10335 10371
* 5829 1
+ 59 70
= 10373 10374
spec 80 1 1704
spec 79 5 10376
spec 10375 10254 10377
subst 10259 10288 10262 10372 10378
subst 10259 10262 10146 10285 10379
* 13 7402
* 5829 9060
= 10382 10373
= 9060 1
+ 10253 51
+ 10256 51
= 10386 1
+ 51 235
+ 10129 10388
+ 10148 351
+ 51 10306
= 10390 10391
+ 10187 8
+ 10187 1
+ 5 10394
= 10393 10395
all 10396
spec 34 10129 1704
spec 10397 51 10398
spec 10392 235 10399
+ 235 51
+ 10129 10401
+ 766 51
+ 10148 10403
= 10404 10306
spec 5469 51 5470
refl 10402
law 10407
subst 10405 10401 10388 10406 10408
+ 10256 1
+ 10148 5353
= 10410 10411
+ 10187 5
+ 10413 1
= 10414 10393
all 10415
spec 23 10129 1704
spec 10416 235 10417
spec 10412 51 10418
subst 10387 10402 10389 10409 10419
subst 10387 10389 10254 10400 10420
s 10253
= 1 10386
+ 10253 0
s 10424
+ 10256 0
s 10426
= 10427 203
add0 10253
law 10429
refl 10425
law 10431
subst 10428 10424 10253 10430 10432
addS 10253 0
law 10434
subst 10387 10425 10422 10433 10435
refl 10385
law 10437
subst 10423 10385 10422 10436 10438
= 9060 203
= 9059 1
+ 51 137
* 10442 235
* 10388 766
= 10444 1
+ 235 10129
spec 5469 10129 5470
+ 6997 10129
* 51 766
+ 10449 10148
+ 1 10148
= 10450 10451
spec 56 235 1704
refl 10448
law 10454
subst 10452 6997 235 10453 10455
* 10388 1
+ 55 1147
= 10457 10458
+ 51 5
* 10460 1
+ 55 59
= 10461 10462
all 10463
spec 80 51 1704
spec 10464 137 10465
spec 10459 235 10466
subst 10445 10448 10446 10456 10467
subst 10445 10446 10253 10447 10468
= 9059 4965
= 236 1
+ 137 51
spec 5087 51 5088
= 1 10401
= 10401 1
+ 137 0
s 10476
+ 235 0
s 10478
= 10479 203
add0 137
law 10481
refl 10477
law 10483
subst 10480 10476 137 10482 10484
addS 137 0
law 10486
subst 10475 10477 233 10485 10487
refl 10472
law 10489
subst 10474 10472 233 10488 10490
subst 10471 10472 10442 10473 10491
refl 7401
law 10493
subst 10470 233 10442 10492 10494
subst 10441 10443 10253 10469 10495
refl 7402
law 10497
subst 10440 7401 10253 10496 10498
subst 10384 10422 10385 10439 10499
subst 10384 10385 10254 10421 10500
refl 10381
law 10502
subst 10383 7402 10254 10501 10503
= 10108 9065
refl 10104
law 10506
subst 10505 8 13 5865 10507
subst 10252 10381 10255 10504 10508
subst 10252 10255 10146 10380 10509
refl 10105
law 10511
subst 10251 10104 10146 10510 10512
subst 10141 10147 10139 10250 10513
subst 10140 10105 10139 10514 10512
+ 10136 10261
+ 4937 137
+ 10150 10517
+ 17 10518
+ 10519 10264
= 10520 1
+ 10131 10135
+ 10130 10522
+ 1 10523
+ 5 10524
+ 5095 10518
+ 10149 10526
+ 5 10527
+ 17 10528
= 10529 1
+ 5 10523
+ 1 10531
+ 17 10527
+ 5 10533
= 10534 8
= 10533 1
+ 5 10522
+ 10130 10537
+ 17 10526
+ 10149 10539
= 10540 10168
+ 17 10175
+ 5095 25
= 10542 10543
+ 5 123
= 10203 10545
all 10546
spec 34 5 1704
spec 10547 10131 10548
spec 10544 10135 10549
refl 10538
law 10551
subst 10541 10537 10137 10550 10552
+ 17 10168
+ 10149 25
= 10554 10555
spec 10547 10130 10548
spec 10556 10522 10557
subst 10536 10538 10138 10553 10558
refl 10532
law 10560
subst 10535 10531 10138 10559 10561
spec 10547 1 10548
spec 32 10523 10563
subst 10530 10532 10139 10562 10564
+ 10135 10261
+ 5 10566
+ 10518 10264
+ 17 10568
= 10569 25
= 10568 1
+ 10131 10134
+ 10130 10572
+ 1 10573
+ 10132 10574
+ 5095 10517
+ 10149 10576
+ 5 10577
+ 10150 10578
= 10579 1
+ 10132 10573
+ 1 10581
+ 10150 10577
+ 5 10583
= 10584 8
= 10583 1
+ 10132 10572
+ 10130 10587
+ 10150 10576
+ 10149 10589
= 10590 10168
+ 10150 10175
+ 10150 1
+ 5095 10593
= 10592 10594
+ 10188 1
+ 5 10596
= 10191 10597
all 10598
spec 34 10132 1704
spec 10599 10131 10600
spec 10595 10134 10601
refl 10588
law 10603
subst 10591 10587 10522 10602 10604
+ 10150 10168
+ 10149 10593
= 10606 10607
spec 10599 10130 10600
spec 10608 10572 10609
subst 10586 10588 10523 10605 10610
refl 10582
law 10612
subst 10585 10581 10523 10611 10613
+ 10150 8
+ 5 10593
= 10615 10616
spec 10599 1 10600
spec 10617 10573 10618
subst 10580 10582 10524 10614 10619
+ 10134 10261
+ 10132 10621
+ 10517 10264
+ 10150 10623
= 10624 10593
= 10623 1
+ 10131 122
+ 10130 10627
+ 1 10628
+ 10133 10629
+ 5095 137
+ 10149 10631
+ 5 10632
+ 4937 10633
= 10634 1
+ 10133 10628
+ 1 10636
+ 4937 10632
+ 5 10638
= 10639 8
= 10638 1
+ 10133 10627
+ 10130 10642
+ 4937 10631
+ 10149 10644
= 10645 10168
+ 4937 10175
+ 5095 10184
= 10647 10648
+ 5009 8
+ 5009 1
+ 5 10651
= 10650 10652
all 10653
spec 34 10133 1704
spec 10654 10131 10655
spec 10649 122 10656
refl 10643
law 10658
subst 10646 10642 10572 10657 10659
+ 4937 10168
+ 10149 10184
= 10661 10662
spec 10654 10130 10655
spec 10663 10627 10664
subst 10641 10643 10573 10660 10665
refl 10637
law 10667
subst 10640 10636 10573 10666 10668
+ 4937 8
+ 5 10184
= 10670 10671
spec 10654 1 10655
spec 10672 10628 10673
subst 10635 10637 10574 10669 10674
+ 122 10261
+ 10133 10676
+ 137 10264
+ 4937 10678
= 10679 10184
= 10678 1
+ 122 10260
+ 1 10682
+ 137 10263
+ 5 10684
= 10685 8
= 10684 1
+ 122 10131
+ 10130 10688
+ 137 5095
+ 10149 10690
= 10691 10168
spec 4946 10131 4947
refl 10689
law 10694
subst 10692 10688 10627 10693 10695
+ 137 10168
+ 10149 138
= 10697 10698
+ 235 8
+ 5 5085
= 10700 10701
all 10702
spec 34 122 1704
spec 10703 10130 10704
spec 10699 10131 10705
subst 10687 10689 10628 10696 10706
refl 10683
law 10708
subst 10686 10682 10628 10707 10709
+ 137 8
+ 5 138
= 10711 10712
spec 10703 1 10704
spec 10713 10260 10714
subst 10681 10683 10629 10710 10715
refl 10677
law 10717
subst 10680 10676 10629 10716 10718
+ 10517 1
+ 4937 138
= 10720 10721
+ 5009 5
+ 10723 1
= 10724 10650
all 10725
spec 23 10133 1704
spec 10726 122 10727
spec 10722 10261 10728
subst 10626 10677 10630 10719 10729
subst 10626 10630 10574 10675 10730
refl 10622
law 10732
subst 10625 10621 10574 10731 10733
+ 10518 1
+ 10150 10720
= 10735 10736
spec 10193 10134 10194
spec 10737 10261 10738
subst 10571 10622 10575 10734 10739
subst 10571 10575 10524 10620 10740
refl 10567
law 10742
subst 10570 10566 10524 10741 10743
+ 10519 1
+ 17 10735
= 10745 10746
spec 10205 10135 10206
spec 10747 10261 10748
subst 10521 10567 10525 10744 10749
subst 10521 10525 10139 10565 10750
+ 10136 9880
+ 10519 10121
= 10753 10745
= 10121 1
* 10254 1
* 10257 5
= 10757 1
* 10253 1
+ 55 10759
* 10256 5
+ 352 10761
= 10762 1
+ 1 10759
+ 5 10761
= 10765 8
= 10761 1
* 10129 1
+ 10768 1147
* 10148 5
+ 10770 1763
= 10771 1
+ 10130 1147
+ 10149 1763
= 10774 10168
= 1765 4965
spec 66 235 1704
spec 10776 1 10777
refl 10773
law 10779
subst 10775 1147 10131 10778 10780
= 10771 6165
= 10770 1
* 137 10131
* 235 5095
= 10785 1
* 5798 235
* 10133 1
* 5 1147
= 10788 10789
spec 85 137 4971
spec 10790 235 10791
* 1180 235
* 1145 766
= 10794 4965
= 1147 10131
spec 66 137 1704
spec 10796 1 10797
refl 10793
law 10799
subst 10795 1180 5798 10798 10800
= 1 10794
* 1145 1
* 235 59
= 10803 10804
* 1763 1
* 766 59
= 10806 10807
all 10808
spec 86 137 1704
spec 10809 1 10810
spec 10805 235 10811
subst 10802 10793 10784 10812 10800
subst 10786 10793 10787 10801 10813
subst 10786 10787 10130 10792 10814
* 137 1147
* 235 1763
= 10817 1147
refl 10816
law 10819
subst 10818 1147 10131 10778 10820
* 10148 1
* 235 1765
= 10822 10823
spec 10809 235 10810
spec 10824 1 10825
subst 10783 10816 10784 10821 10826
subst 10783 10784 10130 10815 10827
refl 10769
law 10829
subst 10782 10768 10130 10828 10830
subst 10772 10773 10260 10781 10831
* 10256 1
+ 10822 1765
= 10833 10834
* 10413 1
* 10187 1
+ 10837 59
= 10836 10838
all 10839
spec 80 10129 1704
spec 10840 235 10841
spec 10835 1 10842
subst 10767 10769 10260 10832 10843
refl 10764
law 10845
subst 10766 10759 10260 10844 10846
+ 1 10761
= 10762 10848
spec 56 1 1704
refl 10760
law 10851
subst 10849 55 1 10850 10852
subst 10763 10764 10261 10847 10853
* 10257 1
+ 55 10833
= 10855 10856
spec 10464 10253 10465
spec 10857 1 10858
subst 10758 10760 10261 10854 10859
= 10121 64
subst 10861 7402 10254 10501 10124
subst 10755 10756 10261 10860 10862
refl 10752
law 10864
subst 10754 9880 10261 10863 10865
+ 1 10121
= 10127 10867
= 10118 1
= 10118 4945
= 10117 1
= 10117 70
refl 10111
law 10873
subst 10872 7402 10254 10501 10874
subst 10871 10287 10143 10332 10875
refl 10112
law 10877
subst 10870 10111 10143 10876 10878
subst 10869 10171 10136 10209 10879
+ 10112 9880
refl 10881
law 10882
subst 10868 10112 10136 10880 10883
subst 10128 10752 10516 10866 10884
subst 10128 10516 10139 10751 10885
subst 10128 10139 10105 10515 10886
subst 10120 9880 17 10126 10887
subst 10110 10112 766 10116 10888
mp 10106 10107 10889
intro 10890
mp 10103 1704 10891
intro 10892
gen 10893
mp 10097 1704 10894
intro 10895
dne 10896
mp 10094 1704 10897
intro 10898
gen 10899
mp 327 10089 10900
intro 10901
dne 10902
mp 733 10083 10903
intro 10904
intro 10905
intro 10906
gen 10907
gen 10908
gen 10909
gen 10910
gen 10911
mp 743 10076 10912
intro 10913
* 137 122
+ 10915 17
* 845 10916
+ 122 10917
= 10918 1
* 1 4952
* 1 5102
* 122 122
* 17 10922
* 1 10923
+ 17 5102
+ 5 10925
+ 10924 10926
+ 10921 10927
+ 10920 10928
+ 64 10929
* 5 10916
+ 10931 122
* 10932 233
+ 10933 17
= 1 10934
= 10934 1
+ 10924 10925
+ 10921 10937
+ 10920 10938
+ 64 10939
+ 10940 5
* 17 137
* 5 10942
* 122 137
* 5 10944
* 137 137
* 122 10946
* 5 10947
+ 122 10944
+ 10948 10949
+ 10945 10950
+ 10943 10951
+ 5100 10952
+ 10953 17
= 10954 1
+ 10939 5
+ 64 10956
+ 10952 17
+ 5100 10958
+ 5100 1
= 10959 10960
= 10958 1
+ 10938 5
+ 10920 10963
+ 10951 17
+ 10943 10965
+ 10943 1
= 10966 10967
= 10965 1
+ 10937 5
+ 10921 10970
+ 10950 17
+ 10945 10972
+ 10945 1
= 10973 10974
= 10972 1
+ 10925 5
+ 10924 10977
+ 10949 17
+ 10948 10979
+ 10948 1
= 10980 10981
= 10979 1
+ 5 5102
+ 17 10984
+ 122 25
+ 17 123
= 10986 10987
all 10713
spec 34 17 1704
spec 10989 5 10990
spec 10988 5102 10991
+ 5102 5
+ 17 10993
+ 10944 17
+ 122 10995
= 10996 123
+ 10944 1
+ 1 10944
= 10998 10999
spec 15 5102 1704
spec 11000 5 11001
refl 10994
law 11003
subst 10997 10993 10984 11002 11004
+ 10949 1
+ 122 10998
= 11006 11007
= 5902 10711
all 11009
spec 23 17 1704
spec 11010 5102 11011
spec 11008 5 11012
subst 10983 10994 10985 11005 11013
subst 10983 10985 10926 10992 11014
refl 10978
law 11016
subst 10982 10977 10926 11015 11017
+ 10950 1
+ 10948 11006
= 11019 11020
* 235 235
* 137 11022
* 17 11023
+ 11024 5
+ 11025 1
+ 11024 8
= 11026 11027
all 11028
spec 23 10924 1704
spec 11029 10925 11030
spec 11021 5 11031
subst 10976 10978 10927 11018 11032
refl 10971
law 11034
subst 10975 10970 10927 11033 11035
+ 10951 1
+ 10945 11019
= 11037 11038
* 17 10129
+ 11040 5
+ 11041 1
+ 11040 8
= 11042 11043
all 11044
spec 23 10921 1704
spec 11045 10937 11046
spec 11039 5 11047
subst 10969 10971 10928 11036 11048
refl 10964
law 11050
subst 10968 10963 10928 11049 11051
+ 10952 1
+ 10943 11037
= 11053 11054
* 122 235
* 17 11056
+ 11057 5
+ 11058 1
+ 11057 8
= 11059 11060
all 11061
spec 23 10920 1704
spec 11062 10938 11063
spec 11055 5 11064
subst 10962 10964 10929 11052 11065
refl 10957
law 11067
subst 10961 10956 10929 11066 11068
+ 10953 1
+ 5100 11053
= 11070 11071
+ 10993 1
+ 5102 8
= 11073 11074
all 11075
spec 23 64 1704
spec 11076 10939 11077
spec 11072 5 11078
subst 10955 10957 10930 11069 11079
= 10934 42
= 10933 1
+ 10921 17
+ 64 11083
+ 51 122
* 11084 11085
+ 10945 122
+ 5100 11087
* 11088 10442
= 11089 1
+ 64 10920
+ 11091 10938
+ 5100 10943
+ 11093 1
+ 5100 10967
= 11094 11095
spec 11076 10920 11077
spec 11096 10938 11097
* 64 11085
* 11083 11085
+ 11099 11100
* 5100 10442
* 11087 10442
+ 11102 11103
= 11104 1
+ 11091 11100
+ 11093 11103
= 11107 11094
= 11103 1
+ 10921 10924
+ 11110 10925
+ 10945 10948
+ 11112 1
+ 10945 10981
= 11113 11114
spec 11045 10924 11046
spec 11115 10925 11116
* 10921 11085
* 17 11085
+ 11118 11119
* 10945 10442
* 122 10442
+ 11121 11122
= 11123 1
+ 11110 11119
+ 11112 11122
= 11126 11113
= 11122 1
+ 1797 5102
+ 1789 10944
= 11130 10999
refl 11129
law 11132
subst 11131 1797 17 2256 11133
* 122 351
+ 1789 577
= 11135 11136
* 137 8
+ 1178 1180
= 11138 11139
all 11140
spec 74 17 1704
spec 11141 51 11142
spec 11137 122 11143
subst 11128 11129 10925 11134 11144
refl 11125
law 11146
subst 11127 11119 10925 11145 11147
+ 1 11122
= 11123 11149
= 11121 1
* 10921 51
* 10921 122
+ 11152 11153
* 10945 51
* 10945 137
+ 11155 11156
= 11157 1
+ 10921 11153
+ 10945 11156
= 11160 10974
= 11156 1
* 5102 122
* 1 11163
* 10944 137
* 5 11165
= 11166 59
* 10944 1
* 122 1180
= 11168 11169
spec 5034 122 5035
spec 11170 122 11171
refl 11164
law 11173
subst 11167 11163 10923 11172 11174
* 10945 1
* 5 11168
= 11176 11177
spec 85 5102 4971
spec 11178 122 11179
subst 11162 11164 10924 11175 11180
refl 11159
law 11182
subst 11161 11153 10924 11181 11183
+ 1 11156
= 11157 11185
spec 53 10921 1704
refl 11154
law 11188
subst 11186 11152 10921 11187 11189
subst 11158 11159 11110 11184 11190
* 10945 351
+ 11155 11176
= 11192 11193
* 11040 8
* 11040 5
* 11040 1
+ 11196 11197
= 11195 11198
all 11199
spec 74 10921 1704
spec 11200 51 11201
spec 11194 122 11202
subst 11151 11154 11110 11191 11203
refl 11120
law 11205
subst 11150 11118 11110 11204 11206
subst 11124 11125 11111 11148 11207
* 11087 1
+ 11176 577
= 11209 11210
* 11041 1
+ 11197 59
= 11212 11213
all 11214
spec 80 10921 1704
spec 11215 17 11216
spec 11211 11085 11217
subst 11109 11120 11111 11208 11218
subst 11109 11111 10938 11117 11219
refl 11106
law 11221
subst 11108 11100 10938 11220 11222
+ 1 11103
= 11104 11224
= 11102 1
* 64 51
* 64 122
+ 11227 11228
* 5100 51
* 5100 137
+ 11230 11231
= 11232 1
+ 64 11228
+ 5100 11231
= 11235 10960
* 5100 1
* 5 70
= 11237 11238
spec 85 5 4971
spec 11239 122 11240
refl 11234
law 11242
subst 11236 11228 10920 11241 11243
+ 1 11231
= 11232 11245
spec 53 64 1704
refl 11229
law 11248
subst 11246 11227 64 11247 11249
subst 11233 11234 11091 11244 11250
* 5100 351
+ 11230 11237
= 11252 11253
* 5102 8
* 5102 5
+ 11256 5103
= 11255 11257
all 11258
spec 74 64 1704
spec 11259 51 11260
spec 11254 122 11261
subst 11226 11229 11091 11251 11262
refl 11101
law 11264
subst 11225 11099 11091 11263 11265
subst 11105 11106 11092 11223 11266
* 11088 1
+ 11237 11209
= 11268 11269
* 10993 1
+ 5103 59
= 11271 11272
all 11273
spec 80 64 1704
spec 11274 11083 11275
spec 11270 11085 11276
subst 11090 11101 11092 11267 11277
subst 11090 11092 10940 11098 11278
* 11084 256
* 11088 233
= 11281 11268
= 233 1
+ 122 51
spec 4946 51 4947
= 1 10472
= 10472 1
+ 122 0
s 11288
= 10477 203
add0 122
law 11291
refl 11289
law 11293
subst 11290 11288 122 11292 11294
addS 122 0
law 11296
subst 11287 11289 256 11295 11297
refl 11284
law 11299
subst 11286 11284 256 11298 11300
subst 11283 11284 11085 11285 11301
refl 11280
law 11303
subst 11282 256 11085 11302 11304
* 1 233
= 10933 11306
= 10932 1
+ 64 10921
+ 11309 17
+ 5100 10945
+ 11311 1
+ 5100 10974
= 11312 11313
spec 11076 10921 11077
spec 11314 17 11315
= 10932 3095
= 10931 1
* 1 10984
* 5 25
+ 5100 59
= 11320 11321
spec 73 5 10350
spec 11322 5102 11323
= 10931 59
= 10916 1
= 10916 42
spec 5799 17 5800
refl 712
law 11329
subst 11327 622 5102 11328 11330
subst 11326 10993 10984 11002 11331
refl 715
law 11333
subst 11325 712 10984 11332 11334
subst 11318 11319 11309 11324 11335
refl 716
law 11337
subst 11317 715 11309 11336 11338
subst 11308 11310 11084 11316 11339
refl 717
law 11341
subst 11307 716 11084 11340 11342
subst 11082 11280 11086 11305 11343
subst 11082 11086 10940 11279 11344
refl 718
law 11346
subst 11081 717 10940 11345 11347
subst 10936 10941 10930 11080 11348
subst 10935 718 10930 11349 11347
+ 10924 10984
+ 10921 11351
+ 10920 11352
+ 64 11353
+ 17 11354
+ 17 10944
+ 10948 11356
+ 10945 11357
+ 10943 11358
+ 5100 11359
+ 122 11360
= 11361 1
+ 17 11353
+ 64 11363
+ 122 11359
+ 5100 11365
= 11366 10960
= 11365 1
+ 17 11352
+ 10920 11369
+ 122 11358
+ 10943 11371
= 11372 10967
= 11371 1
+ 17 11351
+ 10921 11375
+ 122 11357
+ 10945 11377
= 11378 10974
= 11377 1
+ 10924 10985
+ 122 11356
+ 10948 11382
= 11383 10981
refl 11381
law 11385
subst 11384 10985 10926 10992 11386
+ 122 10981
+ 10948 123
= 11388 11389
spec 10989 10924 10990
spec 11390 10984 11391
subst 11380 11381 10927 11387 11392
refl 11376
law 11394
subst 11379 11375 10927 11393 11395
+ 122 10974
+ 10945 123
= 11397 11398
spec 10989 10921 10990
spec 11399 11351 11400
subst 11374 11376 10928 11396 11401
refl 11370
law 11403
subst 11373 11369 10928 11402 11404
+ 122 10967
+ 10943 123
= 11406 11407
spec 10989 10920 10990
spec 11408 11352 11409
subst 11368 11370 10929 11405 11410
refl 11364
law 11412
subst 11367 11363 10929 11411 11413
+ 122 10960
+ 5100 123
= 11415 11416
spec 10989 64 10990
spec 11417 11353 11418
subst 11362 11364 10930 11414 11419
= 10918 123
= 10917 1
+ 1 4849
+ 51 11423
* 11424 10984
* 5 137
+ 5 11426
+ 51 11427
* 11428 11356
= 11429 1
+ 10920 11110
+ 64 11431
+ 10984 11432
+ 10943 11112
+ 5100 11434
+ 11356 11435
= 11436 1
+ 10924 5102
+ 10921 11438
+ 10920 11439
+ 64 11440
+ 5 11441
+ 10948 10944
+ 10945 11443
+ 10943 11444
+ 5100 11445
+ 17 11446
= 11447 1
+ 5 11440
+ 64 11449
+ 17 11445
+ 5100 11451
= 11452 10960
= 11451 1
+ 5 11439
+ 10920 11455
+ 17 11444
+ 10943 11457
= 11458 10967
= 11457 1
+ 5 11438
+ 10921 11461
+ 17 11443
+ 10945 11463
= 11464 10974
+ 17 10981
+ 10948 25
= 11466 11467
spec 10547 10924 10548
spec 11468 5102 11469
refl 11462
law 11471
subst 11465 11461 11351 11470 11472
+ 17 10974
+ 10945 25
= 11474 11475
spec 10547 10921 10548
spec 11476 11438 11477
subst 11460 11462 11352 11473 11478
refl 11456
law 11480
subst 11459 11455 11352 11479 11481
+ 17 10967
+ 10943 25
= 11483 11484
spec 10547 10920 10548
spec 11485 11439 11486
subst 11454 11456 11353 11482 11487
refl 11450
law 11489
subst 11453 11449 11353 11488 11490
+ 17 10960
+ 5100 25
= 11492 11493
spec 10547 64 10548
spec 11494 11440 11495
subst 11448 11450 11354 11491 11496
+ 5102 11432
+ 5 11498
+ 10944 11435
+ 17 11500
= 11501 25
= 11500 1
+ 5102 11431
+ 64 11504
+ 10944 11434
+ 5100 11506
= 11507 10960
= 11506 1
+ 5102 11110
+ 10920 11510
+ 10944 11112
+ 10943 11512
= 11513 10967
= 11512 1
+ 5102 10924
+ 10921 11516
+ 10944 10948
+ 10945 11518
= 11519 10974
spec 11000 10924 11001
refl 11517
law 11522
subst 11520 11516 11438 11521 11523
+ 10944 10974
+ 10945 10998
= 11525 11526
+ 10129 8
+ 10129 1
+ 5 11529
= 11528 11530
all 11531
spec 34 5102 1704
spec 11532 10921 11533
spec 11527 10924 11534
subst 11515 11517 11439 11524 11535
refl 11511
law 11537
subst 11514 11510 11439 11536 11538
+ 10944 10967
+ 10943 10998
= 11540 11541
spec 11532 10920 11533
spec 11542 11110 11543
subst 11509 11511 11440 11539 11544
refl 11505
law 11546
subst 11508 11504 11440 11545 11547
+ 10944 10960
+ 5100 10998
= 11549 11550
spec 11532 64 11533
spec 11551 11431 11552
subst 11503 11505 11441 11548 11553
refl 11499
law 11555
subst 11502 11498 11441 11554 11556
+ 11356 1
+ 17 10998
= 11558 11559
spec 10205 5102 10206
spec 11560 11432 11561
subst 11437 11499 11442 11557 11562
subst 11437 11442 11354 11497 11563
* 51 10984
* 11423 10984
+ 11565 11566
* 51 11356
* 11427 11356
+ 11568 11569
= 11570 1
+ 10984 11566
+ 11356 11569
= 11573 11558
= 11569 1
+ 10920 10924
+ 11309 11576
+ 10943 10948
+ 11311 11578
= 11579 1
+ 10921 11576
+ 64 11581
+ 10945 11578
+ 5100 11583
= 11584 10960
+ 10945 10967
+ 10943 10974
= 11586 11587
+ 11040 1
+ 5 11589
= 11043 11590
all 11591
spec 34 10921 1704
spec 11592 10920 11593
spec 11588 10924 11594
refl 11582
law 11596
subst 11585 11581 11431 11595 11597
spec 11314 11576 11315
subst 11580 11582 11432 11598 11599
* 4849 10984
+ 11319 11601
* 5 11356
* 11426 11356
+ 11603 11604
= 11605 1
+ 11309 11601
+ 11311 11604
= 11608 11312
= 11604 1
* 4849 5
* 4849 5102
+ 11611 11612
* 11426 17
* 11426 10944
+ 11614 11615
= 11616 1
+ 10920 11612
+ 10943 11615
= 11619 10967
= 11615 1
* 122 5102
* 1 11622
* 137 10944
* 5 11624
= 11625 59
= 11624 1
* 622 122
* 10915 137
= 11629 5798
refl 11628
law 11631
subst 11630 622 5102 11328 11632
= 1 11629
* 10915 1
* 137 577
= 11635 11636
all 10805
spec 86 122 1704
spec 11638 17 11639
spec 11637 122 11640
subst 11634 11628 11622 11641 11632
subst 11627 11628 11163 11633 11642
subst 11627 11163 10923 11172 11643
refl 11623
law 11645
subst 11626 11622 10923 11644 11646
* 11426 1
* 5 1180
= 11648 11649
spec 85 122 4971
spec 11650 5102 11651
subst 11621 11623 10924 11647 11652
refl 11618
law 11654
subst 11620 11612 10924 11653 11655
+ 1 11615
= 11616 11657
= 11614 1
* 1 158
* 5 156
= 11661 59
spec 5799 5 5800
refl 11660
law 11664
subst 11662 158 4952 11663 11665
spec 11650 5 11651
subst 11659 11660 10920 11666 11667
refl 11613
law 11669
subst 11658 11611 10920 11668 11670
subst 11617 11618 11576 11656 11671
* 11426 25
+ 11614 11648
= 11673 11674
* 17 235
* 11676 8
* 11676 5
* 11676 1
+ 11678 11679
= 11677 11680
all 11681
spec 74 4849 1704
spec 11682 5 11683
spec 11675 5102 11684
subst 11610 11613 11576 11672 11685
refl 11607
law 11687
subst 11609 11601 11576 11686 11688
+ 1 11604
= 11605 11690
refl 11602
law 11692
subst 11691 11319 11309 11324 11693
subst 11606 11607 11577 11689 11694
* 11427 1
+ 59 11648
= 11696 11697
spec 79 4849 10376
spec 11698 10984 11699
subst 11575 11602 11577 11695 11700
subst 11575 11577 11432 11600 11701
refl 11572
law 11703
subst 11574 11566 11432 11702 11704
+ 1 11569
= 11570 11706
= 11568 1
* 51 5102
+ 352 11709
* 51 10944
+ 4490 11711
= 11712 1
+ 5 11709
+ 17 11711
= 11715 25
spec 56 5102 1704
refl 11714
law 11718
subst 11716 11709 5102 11717 11719
+ 1 11711
= 11712 11721
spec 56 5 1704
refl 11710
law 11724
subst 11722 352 5 11723 11725
subst 11713 11714 10984 11720 11726
* 51 25
+ 4490 55
= 11728 11729
* 51 8
+ 352 55
= 11731 11732
all 11733
spec 74 51 1704
spec 11734 5 11735
spec 11730 5102 11736
subst 11708 11710 10984 11727 11737
refl 11567
law 11739
subst 11707 11565 10984 11738 11740
subst 11571 11572 11433 11705 11741
* 11428 1
+ 55 11696
= 11743 11744
spec 10464 11423 10465
spec 11745 10984 11746
subst 11430 11567 11433 11742 11747
subst 11430 11433 11354 11564 11748
* 11424 712
* 11428 10916
= 11751 11743
refl 11750
law 11753
subst 11752 712 10984 11332 11754
* 1 10916
= 10917 11756
= 845 1
+ 11423 51
+ 11427 51
= 11760 1
+ 51 4849
+ 1 11762
+ 5 351
+ 51 8
= 11764 11765
spec 34 1 1704
spec 33 51 11767
spec 11766 4849 11768
+ 4849 51
+ 1 11770
+ 11426 51
+ 5 11772
= 11773 8
+ 11426 1
+ 1 11426
= 11775 11776
spec 15 4849 1704
spec 11777 51 11778
refl 11771
law 11780
subst 11774 11770 11762 11779 11781
+ 11427 1
+ 5 11775
= 11783 11784
spec 22 4849 10247
spec 11785 51 11786
subst 11761 11771 11763 11782 11787
subst 11761 11763 11424 11769 11788
s 11423
= 1 11760
+ 11423 0
s 11792
+ 11427 0
s 11794
= 11795 203
add0 11423
law 11797
refl 11793
law 11799
subst 11796 11792 11423 11798 11800
addS 11423 0
law 11802
subst 11761 11793 11790 11801 11803
refl 11759
law 11805
subst 11791 11759 11790 11804 11806
= 845 203
= 241 1
* 11085 1
* 10442 5
= 11811 1
+ 55 577
+ 352 1178
= 11814 1
+ 1 577
+ 5 1178
= 11817 8
refl 11816
law 11819
subst 11818 577 4849 5801 11820
+ 1 1178
= 11814 11822
refl 11813
law 11824
subst 11823 55 1 10850 11825
subst 11815 11816 11423 11821 11826
* 10442 1
+ 55 1180
= 11828 11829
spec 10464 122 10465
spec 11830 1 11831
subst 11812 11813 11423 11827 11832
= 241 64
refl 261
law 11835
subst 11834 256 11085 11302 11836
subst 11809 11810 11423 11833 11837
refl 711
law 11839
subst 11808 261 11423 11838 11840
subst 11758 11790 11759 11807 11841
subst 11758 11759 11424 11789 11842
refl 713
law 11844
subst 11757 711 11424 11843 11845
subst 11422 11750 11425 11755 11846
subst 11422 11425 11354 11749 11847
refl 714
law 11849
subst 11421 713 11354 11848 11850
subst 10919 11355 10930 11420 11851
subst 10919 10930 718 11350 11852
gen 11853
gen 11854
gen 11855
gen 11856
mp 723 10914 11857
intro 11858
imp 692 9656
all 11860
imp 11861 89
all 11862
imp 11863 89
imp 214 11864
all 11865
spec 11865 1 1704
spec 102 1 1704
mp 102 11867 11868
intro 11869
imp 273 9656
all 11871
imp 11872 89
all 11873
imp 11874 89
imp 229 11875
imp 11865 11876
all 11877
= 7 0
imp 11879 89
all 11880
imp 11881 89
imp 11882 701
all 11883
imp 11884 89
all 11885
imp 11886 89
imp 107 11887
ind 11865
* 6 122
s 11890
* 11891 1
* 289 0
s 11893
= 11892 11894
imp 11895 89
all 11896
imp 11897 89
imp 11882 11898
all 11899
spec 11885 0 1704
spec 191 1 1704
imp 107 196
imp 8922 11903
= 429 17
imp 11905 89
all 11906
imp 11907 89
imp 118 8962
imp 11908 11909
all 11910
spec 135 203 1704
spec 11911 0 11912
spec 11904 1 11913
mp 11882 11914 1704
mp 107 11915 6247
mp 190 11902 11916
intro 11917
dne 11918
intro 11919
gen 11920
mp 11900 11901 11921
intro 11922
intro 11923
mp 11888 11889 11924
spec 9595 5 9596
mp 112 11926 9598
mp 229 11927 1704
mp 214 1704 11928
= 7 233
imp 11930 89
all 11931
imp 11932 89
* 9060 17
s 11934
= 9666 11935
imp 11936 89
all 11937
imp 11938 89
imp 11933 11939
all 11940
imp 11941 89
all 11942
imp 11943 89
* 653 5
= 11945 9881
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
all 11950
= 123 122
imp 11952 89
all 11953
imp 11954 89
* 768 5
= 11956 9893
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
all 11961
imp 11962 89
imp 9649 11963
imp 9819 11964
imp 9058 11965
imp 9055 11966
imp 8596 9108
imp 463 11968
all 11969
* 864 5
s 9919
= 11971 11972
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
imp 229 11979
imp 9189 11980
imp 11970 11981
imp 9104 11982
all 11983
= 351 773
imp 11985 89
all 11986
imp 11987 89
= 59 869
imp 11989 89
all 11990
imp 11991 89
imp 637 11992
imp 463 11993
all 11994
* 897 5
* 6695 1
s 11997
= 11996 11998
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 229 12005
imp 648 12006
imp 11995 12007
imp 11988 12008
all 12009
all 12010
spec 669 122 1704
spec 12011 17 12012
spec 11984 17 12013
spec 11967 5 12014
mp 633 12015 1704
mp 644 12016 1704
spec 102 17 1704
mp 11955 12017 12018
mp 919 12019 1704
= 7 236
imp 12021 89
all 12022
imp 12023 89
* 10012 17
s 12025
= 10044 12026
imp 12027 89
all 12028
imp 12029 89
imp 12024 12030
all 12031
imp 12032 89
all 12033
imp 12034 89
= 7 1302
imp 12036 89
all 12037
imp 12038 89
* 9345 1
* 9376 17
s 12041
= 12040 12042
imp 12043 89
all 12044
imp 12045 89
imp 12039 12046
all 12047
imp 12048 89
all 12049
imp 12050 89
* 137 12026
+ 12052 17
* 10012 12053
s 12054
= 10044 12055
imp 12056 89
all 12057
imp 12058 89
imp 12024 12059
all 12060
* 17 9881
+ 12062 1
spec 12049 12063 1704
* 897 1
= 12065 5
imp 12066 89
all 12067
imp 12068 89
s 10121
* 9720 12070
* 122 12070
+ 12072 5
* 9060 12073
s 12074
= 1 12055
* 10012 1
s 12077
* 137 12078
+ 12079 1
* 10012 12080
s 12081
* 10014 12078
= 12082 12083
* 9376 1
s 12085
* 5 12086
+ 12087 1
* 9376 12088
s 12089
* 9376 5
s 12091
* 12092 12086
= 12090 12093
all 12094
spec 680 9060 1704
spec 12095 122 12096
spec 12084 5 12097
refl 12075
law 12099
subst 12076 12075 12071 12098 12100
imp 3097 89
* 10014 12026
= 10044 12103
imp 12104 89
all 12105
imp 12106 89
* 9376 235
s 12108
= 12065 12109
imp 12110 89
all 12111
imp 12112 89
* 12109 5
= 12065 12114
imp 12115 89
all 12116
imp 12117 89
imp 12113 12118
= 9964 17
imp 12120 89
all 12121
imp 12122 89
= 9964 69
imp 12124 89
all 12125
imp 12126 89
imp 12123 12127
all 12128
* 203 766
s 12130
spec 588 12131 1704
spec 12129 9720 12132
spec 12119 12070 12133
= 7 235
imp 12135 89
all 12136
imp 12137 89
= 12040 12109
imp 12139 89
all 12140
imp 12141 89
imp 10041 12142
spec 12143 1 1704
spec 220 1 1704
spec 219 137 12145
spec 591 1 1704
spec 590 137 12147
mp 12024 12148 1704
mp 8445 12146 12149
mp 12102 12150 1704
mp 12138 12144 12151
mp 10048 12134 12152
mp 12107 1704 12153
intro 12154
* 9376 122
s 12156
* 12109 12157
= 12040 12158
imp 12159 89
all 12160
imp 12161 89
subst 1703 1 137 1704 1708
* 1302 869
s 12164
* 12165 1
= 12166 5
imp 12167 89
all 12168
imp 12169 89
* 12070 9720
= 1 12103
* 10014 1
* 1 10014
= 12173 12174
spec 66 9720 1704
spec 12175 12070 12176
refl 12071
law 12178
subst 12172 12071 12171 12177 12179
* 6646 1
= 12181 12026
imp 12182 89
all 12183
imp 12184 89
= 12166 12157
imp 12186 89
all 12187
imp 12188 89
* 12157 5
= 12166 12190
imp 12191 89
all 12192
imp 12193 89
imp 12189 12194
* 937 902
s 12196
* 12197 1
= 12198 17
imp 12199 89
all 12200
imp 12201 89
= 12198 69
imp 12203 89
all 12204
imp 12205 89
imp 12202 12206
all 12207
spec 588 6594 1704
spec 12208 12070 12209
spec 12195 9720 12210
* 6594 17
= 12212 12070
spec 12183 17 1704
mp 12213 12214 1704
intro 12215
mp 12185 12211 12216
subst 12170 12171 12071 12180 12217
subst 12162 137 1 12163 12218
mp 12107 1704 12219
intro 12220
mp 12102 12155 12221
intro 12222
dne 12223
subst 12069 12071 12075 12101 12224
intro 12225
gen 12226
mp 12061 12064 12227
intro 12228
mp 12051 1704 12229
intro 12230
gen 12231
mp 11948 1704 12232
intro 12233
dne 12234
mp 12035 1704 12235
intro 12236
gen 12237
mp 11951 12020 12238
intro 12239
dne 12240
mp 11944 1704 12241
intro 12242
gen 12243
mp 11863 11929 12244
intro 12245
dne 12246
intro 12247
intro 12248
gen 12249
mp 11878 11925 12250
mp 11866 11870 12251
intro 12252
intro 12253
gen 12254
gen 12255
mp 710 11859 12256
intro 12257
s 158
* 17 12259
+ 12260 5
* 122 12261
s 12262
= 12263 1
* 17 17
* 5 12265
* 1 12266
+ 4842 5100
+ 12267 12268
+ 51 12269
s 622
* 12271 12259
= 1 12272
= 12272 1
+ 51 5100
+ 51 4842
* 12275 12276
+ 51 5102
+ 51 4952
* 12278 12279
= 12280 1
+ 12267 5100
+ 12276 12282
* 5 10923
+ 12284 5102
+ 12279 12285
= 12286 1
+ 4842 12282
+ 51 12288
+ 4952 12285
+ 51 12290
= 12291 351
+ 12284 1
+ 4952 12293
+ 4952 1
+ 12284 12295
= 12294 12296
+ 10942 8
+ 10942 1
+ 5 12299
= 12298 12300
all 12301
spec 34 4842 1704
spec 12302 12267 12303
spec 12297 5100 12304
refl 12289
law 12306
subst 12292 12288 12269 12305 12307
+ 12279 1
+ 51 12295
= 12309 12310
+ 10460 1
= 12312 11765
all 12313
spec 23 51 1704
spec 12314 4842 12315
spec 12311 12282 12316
subst 12287 12289 12270 12308 12317
* 51 12276
* 5100 12276
+ 12319 12320
* 51 12279
* 5102 12279
+ 12322 12323
= 12324 1
+ 12276 12320
+ 12279 12323
= 12327 12309
= 12323 1
+ 5100 12267
+ 5102 1
+ 1 5102
= 12331 12332
spec 15 5100 1704
spec 12333 12267 12334
* 5100 4842
+ 11230 12336
* 5102 51
* 5102 4952
+ 12338 12339
= 12340 1
+ 5100 12336
+ 5102 12339
= 12343 12331
= 12339 1
* 1 12265
* 5 12346
* 5 10922
* 17 12348
= 12349 1
* 64 12265
spec 11239 12265 11240
* 59 12265
* 69 10922
* 1 10922
= 12354 12355
= 70 4842
spec 66 5 1704
spec 12357 1 12358
refl 12353
law 12360
subst 12356 59 64 12359 12361
= 1 12354
spec 5106 1 5107
spec 84 12265 12364
subst 12363 12353 12347 12365 12361
subst 12350 12353 12351 12362 12366
subst 12350 12351 12267 12352 12367
* 17 4842
* 5 12369
* 122 4952
* 17 12371
= 12372 70
= 12371 1
* 4842 17
spec 5018 17 5019
* 70 17
* 158 122
= 12378 4849
refl 12377
law 12380
subst 12379 70 4842 4852 12381
= 1 12378
spec 5030 17 5036
subst 12383 12377 12369 12384 12381
subst 12374 12377 12375 12382 12385
subst 12374 12375 12346 12376 12386
refl 12370
law 12388
subst 12373 12369 12346 12387 12389
spec 5105 4842 5108
subst 12345 12370 12347 12390 12391
subst 12345 12347 12267 12368 12392
refl 12342
law 12394
subst 12344 12336 12267 12393 12395
+ 1 12339
= 12340 12397
spec 53 5100 1704
refl 12337
law 12400
subst 12398 11230 5100 12399 12401
subst 12341 12342 12330 12396 12402
* 5102 351
+ 12338 5103
= 12404 12405
* 10944 8
* 10944 5
+ 12408 11168
= 12407 12409
all 12410
spec 74 5100 1704
spec 12411 51 12412
spec 12406 4842 12413
subst 12329 12337 12330 12403 12414
subst 12329 12330 12282 12335 12415
refl 12326
law 12417
subst 12328 12320 12282 12416 12418
+ 1 12323
= 12324 12420
= 12322 1
* 51 51
* 51 4842
+ 12423 12424
* 51 4952
+ 12423 12426
= 12427 1
+ 51 12424
+ 51 12426
= 12430 351
spec 56 4842 1704
refl 12429
law 12433
subst 12431 12424 4842 12432 12434
+ 1 12426
= 12427 12436
spec 56 51 1704
refl 12425
law 12439
subst 12437 12423 51 12438 12440
subst 12428 12429 12276 12435 12441
* 51 351
+ 12423 55
= 12443 12444
spec 11734 51 11735
spec 12445 4842 12446
subst 12422 12425 12276 12442 12447
refl 12321
law 12449
subst 12421 12319 12276 12448 12450
subst 12325 12326 12283 12419 12451
* 12278 1
+ 55 5103
= 12453 12454
spec 10464 5100 10465
spec 12455 12276 12456
subst 12281 12321 12283 12452 12457
subst 12281 12283 12270 12318 12458
* 12275 671
* 12278 12259
= 12461 12453
= 12259 1
+ 4842 51
+ 1 4952
= 12295 12465
spec 15 4842 1704
spec 12466 51 12467
s 4842
+ 4952 51
= 1 12470
= 12470 1
+ 4842 0
s 12473
+ 4952 0
s 12475
= 12476 203
add0 4842
law 12478
refl 12474
law 12480
subst 12477 12473 4842 12479 12481
addS 4842 0
law 12483
subst 12472 12474 12469 12482 12484
refl 12464
law 12486
subst 12471 12464 12469 12485 12487
= 12259 203
refl 671
law 12490
subst 12489 70 4842 4852 12491
subst 12463 12469 12464 12488 12492
subst 12463 12464 12276 12468 12493
refl 12460
law 12495
subst 12462 671 12276 12494 12496
* 1 12259
= 12272 12498
= 12271 1
+ 5100 51
spec 12333 51 12334
s 5100
+ 5102 51
= 1 12504
= 12504 1
+ 5100 0
s 12507
+ 5102 0
s 12509
= 12510 203
add0 5100
law 12512
refl 12508
law 12514
subst 12511 12507 5100 12513 12515
addS 5100 0
law 12517
subst 12506 12508 12503 12516 12518
refl 12501
law 12520
subst 12505 12501 12503 12519 12521
= 12271 203
refl 676
law 12524
subst 12523 69 5100 5113 12525
subst 12500 12503 12501 12522 12526
subst 12500 12501 12275 12502 12527
refl 677
law 12529
subst 12499 676 12275 12528 12530
subst 12274 12460 12277 12497 12531
subst 12274 12277 12270 12459 12532
subst 12273 677 12270 12533 12530
+ 12269 51
+ 4952 5102
+ 12284 12536
+ 12537 51
= 12538 1
+ 51 12268
+ 12267 12540
+ 12284 351
+ 51 12293
= 12542 12543
* 17 10947
+ 12545 8
+ 12545 1
+ 5 12547
= 12546 12548
all 12549
spec 34 12267 1704
spec 12550 51 12551
spec 12544 12268 12552
+ 12268 51
+ 12267 12554
+ 12536 51
+ 12284 12556
= 12557 12293
= 12556 1
+ 4842 12275
+ 4952 351
= 12561 12310
spec 12302 51 12303
spec 12562 5100 12563
+ 4842 12501
+ 4952 12504
= 12566 12295
refl 12565
law 12568
subst 12567 12501 12275 12502 12569
+ 12536 1
+ 4952 12331
= 12571 12572
+ 10942 5
+ 12574 1
= 12575 12298
all 12576
spec 23 4842 1704
spec 12577 5100 12578
spec 12573 51 12579
subst 12559 12565 12560 12570 12580
subst 12559 12560 12540 12564 12581
refl 12555
law 12583
subst 12558 12554 12540 12582 12584
+ 12537 1
+ 12284 12571
= 12586 12587
+ 12545 5
+ 12589 1
= 12590 12546
all 12591
spec 23 12267 1704
spec 12592 12268 12593
spec 12588 51 12594
subst 12539 12555 12541 12585 12595
subst 12539 12541 12270 12553 12596
s 12269
= 1 12538
+ 12269 0
s 12600
+ 12537 0
s 12602
= 12603 203
add0 12269
law 12605
refl 12601
law 12607
subst 12604 12600 12269 12606 12608
addS 12269 0
law 12610
subst 12539 12601 12598 12609 12611
refl 12535
law 12613
subst 12599 12535 12598 12612 12614
= 12263 203
= 12262 1
* 1 5100
+ 12618 5
+ 1 12619
* 17 12620
* 5 5102
+ 12622 17
+ 5 12623
* 122 12624
= 12625 1
* 17 12619
+ 70 12627
* 122 12623
+ 158 12629
= 12630 1
+ 4842 12627
+ 4952 12629
= 12633 12295
= 12629 1
* 17 12618
+ 12636 69
* 122 12622
+ 12638 622
= 12639 1
+ 12267 69
+ 12284 622
= 12642 12293
refl 12641
law 12644
subst 12643 69 5100 5113 12645
+ 1 622
= 12639 12647
= 12638 1
* 17 5100
* 1 12650
* 5 11622
= 12652 59
= 11622 1
* 5100 17
spec 5105 17 5108
* 69 17
= 11628 4849
refl 12657
law 12659
subst 12658 69 5100 5113 12660
= 1 11628
spec 5120 17 5121
subst 12662 12657 12650 12663 12660
subst 12654 12657 12655 12661 12664
subst 12654 12655 12266 12656 12665
refl 12651
law 12667
subst 12653 12650 12266 12666 12668
* 4842 5100
spec 5018 5100 5019
* 70 5100
* 158 5102
= 12673 10921
refl 12672
law 12675
subst 12674 70 4842 4852 12676
= 1 12673
spec 5030 5100 5036
subst 12678 12672 12636 12679 12676
subst 12649 12672 12670 12677 12680
subst 12649 12670 12651 12671 12681
subst 12649 12651 12267 12669 12682
refl 12637
law 12684
subst 12648 12636 12267 12683 12685
subst 12640 12641 12282 12646 12686
+ 12622 1
* 122 12688
+ 12638 577
= 12689 12690
spec 11141 12618 11142
spec 12691 5 12692
subst 12635 12637 12282 12687 12693
refl 12632
law 12695
subst 12634 12627 12282 12694 12696
+ 1 12629
= 12630 12698
refl 12628
law 12700
subst 12699 70 4842 4852 12701
subst 12631 12632 12288 12697 12702
spec 11141 1 11142
spec 10312 12619 12704
subst 12626 12628 12288 12703 12705
subst 12626 12288 12269 12305 12706
= 12262 577
= 12261 1
+ 12619 1
+ 12623 5
= 12711 1
+ 12618 13
+ 12622 8
+ 5 12688
= 12714 12715
* 17 10944
+ 12717 8
+ 12717 1
+ 5 12719
= 12718 12720
all 12721
spec 34 12618 1704
spec 12722 1 12723
spec 12716 5 12724
+ 12618 8
+ 12622 18
= 12727 12688
refl 12726
law 12729
subst 12728 8 13 5865 12730
+ 12623 1
+ 12622 25
= 12732 12733
+ 12717 5
+ 12735 1
= 12736 12718
all 12737
spec 23 12618 1704
spec 12738 5 12739
spec 12734 1 12740
subst 12712 12726 12713 12731 12741
subst 12712 12713 12620 12725 12742
= 12261 13
= 12260 1
* 5 12276
* 17 12279
= 12747 1
+ 5 12618
spec 5863 12618 5864
* 5 4842
+ 10297 12751
* 17 4952
+ 1797 12753
= 12754 1
+ 5 12751
+ 17 12753
= 12757 25
= 12753 1
* 64 17
spec 11239 17 11240
* 59 17
* 69 122
= 12763 4849
refl 12762
law 12765
subst 12764 59 64 12359 12766
= 1 12763
spec 84 17 12364
subst 12768 12762 12751 12769 12766
subst 12759 12762 12760 12767 12770
subst 12759 12760 12618 12761 12771
refl 12756
law 12773
subst 12758 12751 12618 12772 12774
+ 1 12753
= 12754 12776
refl 12752
law 12778
subst 12777 10297 5 10322 12779
subst 12755 12756 12749 12775 12780
spec 10329 4842 10330
subst 12748 12752 12749 12781 12782
subst 12748 12749 12619 12750 12783
= 12260 70
refl 672
law 12786
subst 12785 671 12276 12494 12787
subst 12745 12746 12619 12784 12788
refl 673
law 12790
subst 12744 672 12619 12789 12791
subst 12709 12710 12620 12743 12792
refl 674
law 12794
subst 12708 673 12620 12793 12795
subst 12617 12621 12269 12707 12796
refl 675
law 12798
subst 12616 674 12269 12797 12799
subst 12264 12598 12535 12615 12800
subst 12264 12535 12270 12597 12801
subst 12264 12270 677 12534 12802
gen 12803
gen 12804
gen 12805
mp 681 12258 12806
intro 12807
* 3726 5
* 6594 1
s 12810
= 12809 12811
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
= 58 235
imp 12819 89
all 12820
spec 9057 203 1704
spec 525 1 1704
mp 525 12822 12823
= 123 137
imp 12825 89
all 12826
imp 12827 89
imp 815 196
imp 8884 12829
spec 11911 17 11912
spec 12830 122 12831
+ 203 5
= 12833 17
spec 690 5 1704
+ 6 17
= 12836 1
+ 51 13
+ 178 5
= 1 12839
= 12839 1
+ 51 17
+ 12842 5
= 12843 1
+ 51 18
= 12845 351
refl 11765
law 12847
subst 12846 8 13 5865 12848
+ 12842 1
+ 51 25
= 12850 12851
spec 12314 5 12315
spec 12852 1 12853
subst 12844 11765 12838 12849 12854
= 12839 13
= 178 1
+ 5 51
spec 5863 51 5864
+ 17 51
= 1 12860
= 12860 1
s 1810
+ 17 0
s 12864
= 12865 203
refl 12863
law 12867
subst 12866 1810 5 1812 12868
addS 5 0
law 12870
subst 12862 12863 6 12869 12871
refl 12858
law 12873
subst 12861 12858 6 12872 12874
subst 12857 12858 10460 12859 12875
refl 7
law 12877
subst 12856 6 10460 12876 12878
subst 12841 12312 12838 12855 12879
subst 12840 7 12838 12880 12878
+ 351 5
spec 12314 1 12315
spec 12313 5 12883
= 12836 42
= 6 1
+ 1 51
spec 15 1 1704
spec 14 51 12888
= 1 12858
= 12858 1
+ 1 0
s 12892
= 12863 203
add0 1
law 12895
refl 12893
law 12897
subst 12894 12892 1 12896 12898
addS 1 0
law 12900
subst 12891 12893 203 12899 12901
refl 12887
law 12903
subst 12890 12887 203 12902 12904
subst 12886 12887 351 12889 12905
refl 12833
law 12907
subst 12885 203 351 12906 12908
subst 12837 12882 12838 12884 12909
subst 12837 12838 7 12881 12910
subst 12837 7 17 1704 12911
mp 12834 12835 12912
intro 12913
mp 692 12832 12914
mp 12828 12915 1704
mp 9649 12824 12916
* 3809 5
s 12181
= 12918 12919
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
* 3726 1
* 3725 3725
* 3725 12928
s 12929
= 12927 12930
imp 12931 89
all 12932
= 351 3725
imp 12934 89
all 12935
imp 12936 89
spec 620 649 1704
= 351 241
imp 12939 89
all 12940
imp 12941 89
imp 463 12942
imp 9827 12943
spec 575 178 1704
spec 12944 235 12945
mp 9823 12946 9858
mp 9104 12947 1704
mp 12937 12938 12948
* 3864 5
s 12166
= 12950 12951
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
all 12956
imp 12957 89
* 233 17
* 233 3808
* 12959 12960
+ 12961 5
* 3809 12962
= 12963 12919
imp 12964 89
all 12965
imp 12966 89
* 256 5
* 256 3725
* 12968 12969
+ 12970 1
spec 12956 12971 1704
* 3726 12971
* 6594 12970
s 12974
= 12973 12975
spec 12965 12970 1704
= 12963 1
* 3726 12970
+ 12979 12927
* 3809 12961
+ 12981 12918
= 12982 1
+ 12979 12930
* 3808 3808
* 3808 12985
s 12986
+ 12981 12987
= 12988 1
* 767 12970
s 12990
+ 12979 12991
* 7197 12961
s 12993
+ 12981 12994
= 12995 1
+ 3726 767
* 12997 12970
s 12998
+ 3809 7197
* 13000 12961
s 13001
* 1 12961
s 13003
= 13002 13004
= 1 6646
= 6646 1
+ 256 178
* 13008 766
s 13009
+ 233 256
* 13011 773
s 13012
= 13013 1
+ 3725 767
s 13015
= 1 13000
+ 3809 1
+ 3808 1
s 13019
= 13018 13020
spec 11 3725 1704
spec 13021 767 13022
refl 12997
law 13024
subst 13017 12997 13016 13023 13025
= 13013 203
* 13011 1
+ 244 261
= 13028 13029
+ 236 5
* 13031 1
* 236 1
+ 13033 59
= 13032 13034
all 13035
spec 80 256 1704
spec 13036 178 13037
spec 13030 766 13038
refl 13010
law 13040
subst 13027 13009 13015 13039 13041
subst 13014 13016 12997 13026 13042
s 4958
= 6646 13044
+ 256 17
s 13046
= 1 13011
addS 256 17
law 13049
refl 13008
law 13051
subst 13048 13008 13047 13050 13052
= 236 203
+ 233 122
= 1 13055
refl 13046
law 13057
subst 13056 13046 137 1704 13058
refl 233
law 13060
subst 13054 137 13046 13059 13061
subst 10471 13047 13008 13053 13062
refl 6594
law 13064
subst 13045 233 13008 13063 13065
subst 13007 13010 12997 13043 13066
subst 13006 6594 12997 13067 13065
refl 12999
law 13069
subst 13005 12997 6594 13068 13070
+ 12979 12990
s 13072
+ 12981 12993
s 13074
= 13075 203
= 1 13001
* 13000 1
* 3809 1
* 7197 1
+ 13079 13080
= 13078 13081
+ 3864 5
* 13083 1
* 3864 1
+ 13085 59
= 13084 13086
all 13087
spec 80 3726 1704
spec 13088 767 13089
spec 13082 12970 13090
refl 12998
law 13092
subst 13077 12998 13072 13091 13093
refl 13073
law 13095
subst 13076 13072 12998 13094 13096
addS 12979 12990
law 13098
subst 12996 13073 12999 13097 13099
subst 12996 12999 12975 13071 13100
+ 12981 203
= 12988 13102
= 1 12993
= 12993 1
* 178 12968
* 766 12969
* 13106 13107
* 773 12960
* 1 13109
= 13110 12986
* 256 12959
= 1 13112
= 13112 1
* 178 5
* 256 13115
* 256 17
* 233 13117
= 13118 244
refl 13116
law 13120
subst 13119 13115 766 1704 13121
+ 12622 4952
+ 5100 13123
+ 5 13124
= 1 13118
= 13118 1
+ 5 5100
* 11085 13128
* 10442 10925
= 13130 1
+ 13128 13123
+ 10925 1
+ 17 12331
= 13133 13134
spec 10205 5100 10206
spec 13135 13123 13136
* 51 13128
* 122 13128
+ 13138 13139
* 51 10925
* 137 10925
+ 13141 13142
= 13143 1
+ 13128 13139
+ 10925 13142
= 13146 13133
= 13142 1
+ 4952 12622
+ 1 10942
= 12299 13150
spec 15 4952 1704
spec 13151 12622 13152
* 122 5100
+ 158 13154
* 137 5102
+ 156 13156
= 13157 1
+ 4952 13154
+ 10942 13156
= 13160 12299
= 13156 1
* 5 622
* 17 10915
= 13164 70
refl 13163
law 13166
subst 13165 622 5102 11328 13167
* 4952 17
* 10942 1
* 17 1180
= 13170 13171
spec 5106 122 5107
spec 13172 17 13173
* 158 17
* 156 122
= 13176 4849
refl 13175
law 13178
subst 13177 158 4952 11663 13179
= 1 13176
* 156 1
* 137 70
= 13182 13183
spec 11638 5 11639
spec 13184 17 13185
subst 13181 13175 13154 13186 13179
subst 13162 13175 13169 13180 13187
subst 13162 13169 13163 13174 13188
subst 13162 13163 12622 13168 13189
refl 13159
law 13191
subst 13161 13154 12622 13190 13192
+ 1 13156
= 13157 13194
refl 13155
law 13196
subst 13195 158 4952 11663 13197
subst 13158 13159 13149 13193 13198
* 137 25
+ 156 1180
= 13200 13201
* 235 8
+ 1145 1147
= 13203 13204
all 13205
spec 74 122 1704
spec 13206 5 13207
spec 13202 5100 13208
subst 13148 13155 13149 13199 13209
subst 13148 13149 13123 13153 13210
refl 13145
law 13212
subst 13147 13139 13123 13211 13213
+ 1 13142
= 13143 13215
= 13141 1
* 51 5100
+ 352 13218
+ 4490 11709
= 13220 1
+ 5 13218
+ 17 11709
= 13223 25
spec 56 5100 1704
refl 13222
law 13226
subst 13224 13218 5100 13225 13227
+ 1 11709
= 13220 13229
refl 13219
law 13231
subst 13230 352 5 11723 13232
subst 13221 13222 13128 13228 13233
spec 11730 5100 11736
subst 13217 13219 13128 13234 13235
refl 13140
law 13237
subst 13216 13138 13128 13236 13238
subst 13144 13145 13132 13214 13239
spec 11830 13128 11831
subst 13131 13140 13132 13240 13241
subst 13131 13132 13125 13137 13242
* 11085 13115
* 10442 13117
= 13245 11828
= 13117 1
* 12842 5
* 11085 17
= 13249 1
+ 352 69
+ 4490 622
= 13252 1
+ 5 69
+ 17 622
= 13255 25
refl 13254
law 13257
subst 13256 69 5100 5113 13258
= 13252 12647
refl 13251
law 13261
subst 13260 352 5 11723 13262
subst 13253 13254 13128 13259 13263
= 11810 11813
spec 10464 17 10465
spec 13265 5 13266
subst 13250 13251 13128 13264 13267
= 13117 4842
= 256 1
spec 5398 51 5399
= 1 11284
= 11284 1
= 11289 203
add0 17
law 13275
refl 12865
law 13277
subst 13274 12864 17 13276 13278
addS 17 0
law 13280
subst 13273 12865 178 13279 13281
refl 12860
law 13283
subst 13272 12860 178 13282 13284
subst 13270 12860 12842 13271 13285
refl 13115
law 13287
subst 13269 178 12842 13286 13288
subst 13247 13248 13128 13268 13289
refl 13244
law 13291
subst 13246 13115 13128 13290 13292
* 1 13117
= 13118 13294
subst 13295 256 11085 11302 13121
subst 13127 13244 13129 13293 13296
subst 13127 13129 13125 13243 13297
subst 13126 13116 13125 13298 13121
+ 5 4952
* 12842 13300
+ 17 10942
* 11085 13302
= 13303 1
+ 5100 12622
+ 13300 13305
+ 5102 12717
+ 13302 13307
= 13308 1
+ 4952 13305
+ 5 13310
+ 10942 13307
+ 17 13312
= 13313 25
= 13312 1
+ 5100 13149
+ 10942 12717
+ 5102 13317
= 13318 12331
refl 13316
law 13320
subst 13319 13149 13123 13153 13321
+ 10942 12331
+ 5102 12299
= 13323 13324
+ 11056 8
+ 11056 1
+ 5 13327
= 13326 13328
all 13329
spec 34 4952 1704
spec 13330 5100 13331
spec 13325 12622 13332
subst 13315 13316 13124 13322 13333
refl 13311
law 13335
subst 13314 13310 13124 13334 13336
+ 13302 1
+ 17 12299
= 13338 13339
spec 10205 4952 10206
spec 13340 13305 13341
subst 13309 13311 13125 13337 13342
* 51 13300
* 17 13300
+ 13344 13345
* 51 13302
* 122 13302
+ 13347 13348
= 13349 1
+ 13300 13345
+ 13302 13348
= 13352 13338
= 13348 1
+ 69 12753
* 122 10942
+ 622 13356
= 13357 1
+ 5100 12753
+ 5102 13356
= 13360 12331
= 13356 1
* 5100 122
spec 5105 122 5108
* 622 137
= 13365 5798
refl 12763
law 13367
subst 13366 69 5100 5113 13368
= 1 13365
spec 5120 122 5121
subst 13370 12763 12753 13371 13368
subst 13362 12763 13363 13369 13372
subst 13362 13363 12622 13364 13373
refl 13359
law 13375
subst 13361 12753 12622 13374 13376
+ 1 13356
= 13357 13378
refl 13355
law 13380
subst 13379 69 5100 5113 13381
subst 13358 13359 13305 13377 13382
* 122 25
+ 622 577
= 13384 13385
spec 11141 5 11142
spec 13386 4952 13387
subst 13354 13355 13305 13383 13388
refl 13351
law 13390
subst 13353 13345 13305 13389 13391
+ 1 13348
= 13349 13393
= 13347 1
+ 352 12426
* 51 10942
+ 4490 13397
= 13398 1
+ 5 12426
+ 17 13397
= 13401 25
spec 56 4952 1704
refl 13400
law 13404
subst 13402 12426 4952 13403 13405
+ 1 13397
= 13398 13407
refl 13396
law 13409
subst 13408 352 5 11723 13410
subst 13399 13400 13300 13406 13411
spec 11730 4952 11736
subst 13395 13396 13300 13412 13413
refl 13346
law 13415
subst 13394 13344 13300 13414 13416
subst 13350 13351 13306 13392 13417
spec 13265 13300 13266
subst 13304 13346 13306 13418 13419
subst 13304 13306 13125 13343 13420
* 12842 12968
* 11085 12959
= 13423 11810
= 12959 1
* 11085 5
* 10442 17
= 13427 1
+ 352 158
+ 4490 156
= 13430 1
+ 5 158
+ 17 156
= 13433 25
refl 13432
law 13435
subst 13434 158 4952 11663 13436
+ 1 156
= 13430 13438
refl 13429
law 13440
subst 13439 352 5 11723 13441
subst 13431 13432 13300 13437 13442
spec 11830 5 11831
subst 13428 13429 13300 13443 13444
= 12959 4842
refl 12968
law 13447
subst 13446 256 11085 11302 13448
subst 13425 13426 13300 13445 13449
refl 13422
law 13451
subst 13424 12968 13300 13450 13452
* 1 12959
= 13112 13454
refl 13106
law 13456
subst 13455 178 12842 13286 13457
subst 13114 13422 13301 13453 13458
subst 13114 13301 13125 13421 13459
subst 13114 13125 13116 13299 13460
subst 13114 13116 3725 13122 13461
subst 13113 13106 3725 13462 13457
* 3808 1
= 13464 12986
= 1 13109
= 13109 1
* 766 256
* 13468 3725
* 773 233
* 13470 3808
* 1 3808
= 13471 13472
spec 4959 256 4960
refl 13469
law 13475
subst 13473 13468 3725 13474 13476
= 1 13471
* 13470 1
* 773 244
= 13479 13480
spec 4988 256 4989
spec 13481 3725 13482
subst 13478 13469 13107 13483 13476
subst 13467 13469 12928 13477 13484
refl 13107
law 13486
subst 13466 13107 12928 13485 13487
refl 12929
law 13489
subst 13465 12928 13107 13488 13490
subst 13111 3725 13106 13463 13491
* 12959 1
* 7197 13493
* 13112 4756
= 13494 13495
* 7216 59
* 241 4899
= 13497 13498
all 13499
* 3531 59
* 985 70
= 13501 13502
all 13503
all 13504
spec 628 178 1704
spec 13505 766 13506
spec 13500 12968 13507
spec 13496 12969 13508
subst 13105 13108 12929 13492 13509
refl 12990
law 13511
subst 13104 12990 12929 13510 13512
refl 12984
law 13514
subst 13103 12929 12990 13513 13515
subst 12989 12992 12975 13101 13516
+ 12981 1
= 12982 13518
refl 12980
law 13520
subst 13519 12927 12930 1704 13521
subst 12983 12984 12975 13517 13522
+ 12961 1
* 3809 13524
+ 12981 13079
= 13525 13526
* 3864 8
+ 12950 13085
= 13528 13529
all 13530
spec 74 3726 1704
spec 13531 12970 13532
spec 13527 1 13533
subst 12978 12980 12975 13523 13534
mp 12976 12977 13535
intro 13536
mp 12967 12972 13537
intro 13538
mp 12958 1704 13539
intro 13540
gen 13541
mp 12933 12949 13542
intro 13543
dne 13544
mp 12926 1704 13545
intro 13546
gen 13547
mp 12821 12917 13548
intro 13549
dne 13550
mp 12818 1704 13551
intro 13552
gen 13553
mp 228 1704 13554
intro 13555
dne 13556
intro 13557
intro 13558
intro 13559
intro 13560
gen 13561
gen 13562
gen 13563
gen 13564
mp 670 12808 13565
intro 13566
* 10915 69
= 13568 1
* 122 83
* 122 69
* 137 13571
= 13572 1
* 122 11238
* 156 158
= 1 13575
spec 13184 70 13185
refl 624
law 13578
subst 13576 624 13574 13577 13579
= 13572 1180
= 13571 1
* 17 158
= 1 13583
= 13583 1
= 13583 70
refl 11238
law 13587
subst 13586 70 4842 4852 13588
subst 13585 12751 12618 12772 13589
subst 13584 11238 12618 13590 13588
* 17 64
= 13154 1
* 1 69
= 13163 59
refl 13594
law 13596
subst 13595 69 5100 5113 13597
* 4842 5
spec 5018 5 5019
* 70 5
= 13175 4842
refl 13601
law 13603
subst 13602 70 4842 4852 13604
= 1 13175
spec 5030 5 5036
subst 13606 13601 13592 13607 13604
subst 13593 13601 13599 13605 13608
subst 13593 13599 13594 13600 13609
subst 13593 13594 12618 13598 13610
= 13571 577
refl 83
law 13613
subst 13612 59 64 12359 13614
subst 13582 13592 12618 13611 13615
subst 13582 12618 11238 13591 13616
refl 13570
law 13618
subst 13581 83 11238 13617 13619
subst 13573 13574 624 13580 13620
spec 11637 59 11640
subst 13569 13570 624 13621 13622
gen 13623
gen 13624
gen 13625
gen 13626
mp 629 13567 13627
intro 13628
spec 611 1 1704
mp 463 13630 1704
* 178 1
* 17 12265
s 13633
= 13632 13634
imp 13635 89
all 13636
imp 13637 89
s 59
* 6 13639
= 13640 615
spec 13636 13639 1704
s 64
* 203 13643
* 1 1
* 1 13645
s 13646
= 13644 13647
subst 1821 5 203 1704 2252
* 6 5
s 13650
* 7692 13651
= 13652 1
+ 13645 13646
+ 13645 13654
+ 13645 13655
+ 1 13656
+ 1 13657
+ 1 13658
+ 51 13659
+ 51 13660
* 203 203
* 203 13662
s 13663
* 6 6
* 6 13665
s 13666
= 1 13667
= 13667 1
+ 13660 51
+ 613 614
+ 613 13671
+ 613 13672
+ 5 13673
+ 5 13674
+ 5 13675
+ 51 13676
+ 13677 51
= 13678 1
+ 13659 51
+ 51 13680
+ 13676 51
+ 51 13682
= 13683 351
= 13682 1
+ 51 13658
+ 1 13686
spec 11766 13658 11768
+ 13658 51
+ 1 13689
+ 13675 51
+ 5 13691
= 13692 8
= 13691 1
+ 51 13657
+ 1 13695
spec 11766 13657 11768
+ 13657 51
+ 1 13698
+ 13674 51
+ 5 13700
= 13701 8
= 13700 1
+ 51 13656
+ 1 13704
spec 11766 13656 11768
+ 13656 51
+ 1 13707
+ 13673 51
+ 5 13709
= 13710 8
= 13709 1
+ 51 13655
+ 13645 13713
+ 613 351
+ 613 1
+ 51 13716
= 13715 13717
+ 12265 8
+ 12265 1
+ 5 13720
= 13719 13721
all 13722
spec 34 13645 1704
spec 13723 51 13724
spec 13718 13655 13725
+ 13655 51
+ 13645 13727
+ 13672 51
+ 613 13729
= 13730 13716
= 13729 1
+ 51 13654
+ 13645 13733
spec 13718 13654 13725
+ 13654 51
+ 13645 13736
+ 13671 51
+ 613 13738
= 13739 13716
= 13738 1
+ 51 13646
+ 13645 13742
spec 13718 13646 13725
+ 13646 51
+ 13645 13745
+ 614 51
+ 613 13747
= 13748 13716
+ 614 1
+ 1 614
= 13750 13751
spec 15 13646 1704
spec 13752 51 13753
refl 13746
law 13755
subst 13749 13745 13742 13754 13756
+ 13671 1
+ 613 13750
= 13758 13759
+ 12265 5
+ 13761 1
= 13762 13719
all 13763
spec 23 13645 1704
spec 13764 13646 13765
spec 13760 51 13766
subst 13741 13746 13743 13757 13767
subst 13741 13743 13733 13744 13768
refl 13737
law 13770
subst 13740 13736 13733 13769 13771
+ 13672 1
+ 613 13758
= 13773 13774
spec 13764 13654 13765
spec 13775 51 13776
subst 13732 13737 13734 13772 13777
subst 13732 13734 13713 13735 13778
refl 13728
law 13780
subst 13731 13727 13713 13779 13781
+ 13673 1
+ 613 13773
= 13783 13784
spec 13764 13655 13765
spec 13785 51 13786
subst 13712 13728 13714 13782 13787
subst 13712 13714 13704 13726 13788
refl 13708
law 13790
subst 13711 13707 13704 13789 13791
+ 13674 1
+ 5 13783
= 13793 13794
spec 22 13656 10247
spec 13795 51 13796
subst 13703 13708 13705 13792 13797
subst 13703 13705 13695 13706 13798
refl 13699
law 13800
subst 13702 13698 13695 13799 13801
+ 13675 1
+ 5 13793
= 13803 13804
spec 22 13657 10247
spec 13805 51 13806
subst 13694 13699 13696 13802 13807
subst 13694 13696 13686 13697 13808
refl 13690
law 13810
subst 13693 13689 13686 13809 13811
+ 13676 1
+ 5 13803
= 13813 13814
spec 22 13658 10247
spec 13815 51 13816
subst 13685 13690 13687 13812 13817
subst 13685 13687 13660 13688 13818
refl 13681
law 13820
subst 13684 13680 13660 13819 13821
+ 13677 1
+ 51 13813
= 13823 13824
spec 12314 13659 12315
spec 13825 51 13826
subst 13679 13681 13661 13822 13827
s 13660
= 1 13678
+ 13660 0
s 13831
+ 13677 0
s 13833
= 13834 203
add0 13660
law 13836
refl 13832
law 13838
subst 13835 13831 13660 13837 13839
addS 13660 0
law 13841
subst 13679 13832 13829 13840 13842
refl 13670
law 13844
subst 13830 13670 13829 13843 13845
= 13667 203
= 13666 1
+ 1 13645
+ 1 13849
+ 51 13850
* 351 13851
+ 5 613
+ 5 13853
+ 51 13854
* 10460 13855
= 13856 1
+ 1 13655
+ 13851 13858
+ 5 13672
+ 13855 13860
= 13861 1
+ 13850 13858
+ 51 13863
+ 13854 13860
+ 51 13865
= 13866 351
= 13865 1
+ 13849 13858
+ 1 13869
+ 13853 13860
+ 5 13871
= 13872 8
= 13871 1
+ 13645 13858
+ 1 13875
+ 613 13860
+ 5 13877
= 13878 8
+ 613 8
+ 5 13716
= 13880 13881
spec 13723 1 13724
spec 13882 13655 13883
refl 13876
law 13885
subst 13879 13875 13657 13884 13886
+ 13853 1
= 13888 13881
spec 22 13645 10247
spec 13889 13858 13890
subst 13874 13876 13658 13887 13891
refl 13870
law 13893
subst 13873 13869 13658 13892 13894
+ 13854 1
+ 5 13888
= 13896 13897
spec 22 13849 10247
spec 13898 13858 13899
subst 13868 13870 13659 13895 13900
refl 13864
law 13902
subst 13867 13863 13659 13901 13903
+ 13855 1
+ 51 13896
= 13905 13906
spec 12314 13850 12315
spec 13907 13858 13908
subst 13862 13864 13660 13904 13909
* 51 13851
* 1 13851
+ 13911 13912
* 51 13855
* 5 13855
+ 13914 13915
= 13916 1
+ 13851 13912
+ 13855 13915
= 13919 13905
= 13915 1
* 1 13850
+ 52 13922
* 5 13854
+ 10297 13924
= 13925 1
+ 1 13922
+ 5 13924
= 13928 8
= 13924 1
* 1 13849
+ 13645 13931
* 5 13853
+ 613 13933
= 13934 13716
* 5 8
+ 613 59
= 13936 13937
spec 73 1 10350
spec 13938 13645 13939
refl 13932
law 13941
subst 13935 13931 13654 13940 13942
spec 13938 13849 13939
subst 13930 13932 13655 13943 13944
refl 13927
law 13946
subst 13929 13922 13655 13945 13947
+ 1 13924
= 13925 13949
refl 13923
law 13951
subst 13950 52 1 10358 13952
subst 13926 13927 13858 13948 13953
spec 10365 13850 10366
subst 13921 13923 13858 13954 13955
refl 13918
law 13957
subst 13920 13912 13858 13956 13958
+ 1 13915
= 13916 13960
= 13914 1
* 51 13850
+ 12423 13963
* 51 13854
+ 12423 13965
= 13966 1
+ 51 13963
+ 51 13965
= 13969 351
= 13965 1
* 51 13849
+ 55 13972
* 51 13853
+ 352 13974
= 13975 1
+ 1 13972
+ 5 13974
= 13978 8
= 13974 1
* 51 13645
+ 55 13981
* 51 613
+ 352 13983
= 13984 1
+ 1 13981
+ 5 13983
= 13987 8
spec 56 13645 1704
refl 13986
law 13990
subst 13988 13981 13645 13989 13991
+ 1 13983
= 13984 13993
refl 13982
law 13995
subst 13994 55 1 10850 13996
subst 13985 13986 13849 13992 13997
spec 11734 1 11735
spec 11733 13645 13999
subst 13980 13982 13849 13998 14000
refl 13977
law 14002
subst 13979 13972 13849 14001 14003
+ 1 13974
= 13975 14005
refl 13973
law 14007
subst 14006 55 1 10850 14008
subst 13976 13977 13850 14004 14009
spec 11733 13849 13999
subst 13971 13973 13850 14010 14011
refl 13968
law 14013
subst 13970 13963 13850 14012 14014
+ 1 13965
= 13966 14016
refl 13964
law 14018
subst 14017 12423 51 12438 14019
subst 13967 13968 13851 14015 14020
spec 12445 13850 12446
subst 13962 13964 13851 14021 14022
refl 13913
law 14024
subst 13961 13911 13851 14023 14025
subst 13917 13918 13859 13959 14026
spec 10464 1 10465
spec 10463 13851 14028
subst 13857 13913 13859 14027 14029
subst 13857 13859 13660 13910 14030
* 351 13662
* 10460 13665
= 14033 10461
= 13665 1
* 351 351
* 10460 10460
= 14037 1
+ 351 13849
spec 12313 13849 12883
* 1 351
+ 12443 14041
* 51 10460
* 5 10460
+ 14043 14044
= 14045 1
+ 351 14041
+ 10460 14044
= 14048 12312
= 14044 1
+ 52 13645
+ 10297 613
+ 1 613
= 14052 14053
refl 14051
law 14055
subst 14054 52 1 10358 14056
spec 10365 1 10366
subst 14050 14051 13849 14057 14058
refl 14047
law 14060
subst 14049 14041 13849 14059 14061
+ 1 14044
= 14045 14063
= 14043 1
+ 12423 352
= 14066 1
+ 51 55
+ 51 352
= 14069 351
refl 14068
law 14071
subst 14070 55 1 10850 14072
+ 1 352
= 14066 14074
refl 12444
law 14076
subst 14075 12423 51 12438 14077
subst 14067 14068 351 14073 14078
spec 12445 1 12446
subst 14065 12444 351 14079 14080
refl 14042
law 14082
subst 14064 12443 351 14081 14083
subst 14046 14047 14039 14062 14084
spec 10463 351 14028
subst 14038 14042 14039 14085 14086
subst 14038 14039 13851 14040 14087
* 351 203
* 10460 6
= 14090 10461
refl 14089
law 14092
subst 14091 203 351 12906 14093
* 1 6
= 13665 14095
refl 13662
law 14097
subst 14096 203 351 12906 14098
subst 14035 14089 14036 14094 14099
subst 14035 14036 13851 14088 14100
refl 14032
law 14102
subst 14034 13662 13851 14101 14103
* 1 13665
= 13666 14105
refl 13663
law 14107
subst 14106 203 351 12906 14108
subst 13848 14032 13852 14104 14109
subst 13848 13852 13660 14031 14110
refl 13664
law 14112
subst 13847 13663 13660 14111 14113
subst 13669 13829 13670 13846 14114
subst 13669 13670 13661 13828 14115
subst 13668 13664 13661 14116 14113
+ 51 351
+ 51 13849
* 14118 14119
+ 51 10460
+ 51 13853
* 14121 14122
= 14123 1
+ 1 13858
+ 51 14125
+ 14119 14126
+ 5 13860
+ 51 14128
+ 14122 14129
= 14130 1
+ 13849 14126
+ 51 14132
+ 13853 14129
+ 51 14134
= 14135 351
= 14134 1
+ 13645 14126
+ 1 14138
+ 613 14129
+ 5 14140
= 14141 8
= 14140 1
+ 13645 14125
+ 51 14144
+ 613 14128
+ 51 14146
= 14147 351
= 14146 1
spec 13882 13858 13883
subst 14149 13876 13658 13887 14150
refl 14145
law 14152
subst 14148 14144 13658 14151 14153
spec 13718 14125 13725
subst 14143 14145 13686 14154 14155
refl 14139
law 14157
subst 14142 14138 13686 14156 14158
spec 13889 14126 13890
subst 14137 14139 13687 14159 14160
subst 14137 13687 13660 13688 14161
refl 14133
law 14163
subst 14136 14132 13660 14162 14164
+ 14122 1
+ 51 13888
= 14166 14167
spec 12314 13849 12315
spec 14168 14126 14169
subst 14131 14133 13661 14165 14170
* 51 14119
* 351 14119
+ 14172 14173
* 51 14122
* 10460 14122
+ 14175 14176
= 14177 1
+ 14119 14173
+ 14122 14176
= 14180 14166
= 14176 1
+ 1 13654
+ 14119 14183
+ 5 13671
+ 14122 14185
= 14186 1
+ 13849 14183
+ 51 14188
+ 13853 14185
+ 51 14190
= 14191 351
= 14190 1
+ 13645 14183
+ 1 14194
+ 613 14185
+ 5 14196
= 14197 8
spec 13882 13654 13883
refl 14195
law 14200
subst 14198 14194 13858 14199 14201
spec 13889 14183 13890
subst 14193 14195 14125 14202 14203
refl 14189
law 14205
subst 14192 14188 14125 14204 14206
spec 14168 14183 14169
subst 14187 14189 14126 14207 14208
* 1 14119
+ 14172 14210
* 5 14122
+ 14175 14212
= 14213 1
+ 14119 14210
+ 14122 14212
= 14216 14166
= 14212 1
+ 52 13931
+ 10297 13933
= 14220 1
+ 1 13931
+ 5 13933
= 14223 8
refl 14222
law 14225
subst 14224 13931 13654 13940 14226
+ 1 13933
= 14220 14228
refl 14219
law 14230
subst 14229 52 1 10358 14231
subst 14221 14222 14183 14227 14232
spec 10365 13849 10366
subst 14218 14219 14183 14233 14234
refl 14215
law 14236
subst 14217 14210 14183 14235 14237
+ 1 14212
= 14213 14239
= 14175 1
+ 12423 13972
+ 12423 13974
= 14243 1
+ 51 13972
+ 51 13974
= 14246 351
refl 14245
law 14248
subst 14247 13972 13849 14001 14249
= 14243 14005
refl 14242
law 14252
subst 14251 12423 51 12438 14253
subst 14244 14245 14119 14250 14254
spec 12445 13849 12446
subst 14241 14242 14119 14255 14256
refl 14211
law 14258
subst 14240 14172 14119 14257 14259
subst 14214 14215 14184 14238 14260
spec 10463 14119 14028
subst 14182 14211 14184 14261 14262
subst 14182 14184 14126 14209 14263
refl 14179
law 14265
subst 14181 14173 14126 14264 14266
+ 1 14176
= 14177 14268
refl 14174
law 14270
subst 14269 14172 14119 14257 14271
subst 14178 14179 14127 14267 14272
* 14121 1
+ 55 10461
= 14274 14275
spec 10464 351 10465
spec 14276 14119 14277
subst 14124 14174 14127 14273 14278
subst 14124 14127 13661 14171 14279
* 203 1
s 14281
* 14118 14282
* 14121 13651
= 14284 14274
= 13651 1
+ 13849 51
+ 13853 51
= 14288 1
+ 51 13645
+ 1 14290
spec 11766 13645 11768
+ 13645 51
+ 1 14293
+ 613 51
+ 5 14295
= 14296 8
= 13716 14053
spec 15 13645 1704
spec 14298 51 14299
refl 14294
law 14301
subst 14297 14293 14290 14300 14302
spec 13889 51 13890
subst 14289 14294 14291 14303 14304
subst 14289 14291 14119 14292 14305
s 13849
= 1 14288
+ 13849 0
s 14309
+ 13853 0
s 14311
= 14312 203
add0 13849
law 14314
refl 14310
law 14316
subst 14313 14309 13849 14315 14317
addS 13849 0
law 14319
subst 14289 14310 14307 14318 14320
refl 14287
law 14322
subst 14308 14287 14307 14321 14323
= 13651 203
= 13650 1
* 351 1
* 10460 5
= 14328 1
+ 55 13645
+ 352 613
= 14331 14053
refl 14330
law 14333
subst 14332 55 1 10850 14334
spec 10463 1 14028
subst 14329 14330 13849 14335 14336
= 13650 64
refl 14281
law 14339
subst 14338 203 351 12906 14340
subst 14326 14327 13849 14337 14341
refl 14282
law 14343
subst 14325 14281 13849 14342 14344
subst 14286 14307 14287 14324 14345
subst 14286 14287 14119 14306 14346
refl 14283
law 14348
subst 14285 14282 14119 14347 14349
* 1 13651
= 13652 14351
s 203
= 7692 1
+ 351 51
+ 10460 51
= 14356 1
+ 51 12887
+ 51 12858
= 14359 351
refl 14358
law 14361
subst 14360 12887 351 12889 14362
spec 12313 51 12883
subst 14357 14358 14118 14363 14364
s 351
= 1 14356
+ 351 0
s 14368
+ 10460 0
s 14370
= 14371 203
add0 351
law 14373
refl 14369
law 14375
subst 14372 14368 351 14374 14376
addS 351 0
law 14378
subst 14357 14369 14366 14377 14379
refl 14355
law 14381
subst 14367 14355 14366 14380 14382
= 7692 203
refl 14353
law 14385
subst 14384 203 351 12906 14386
subst 14354 14366 14355 14383 14387
subst 14354 14355 14118 14365 14388
* 14353 14282
refl 14390
law 14391
subst 14352 14353 14118 14389 14392
subst 13653 14283 14120 14350 14393
subst 13653 14120 13661 14280 14394
subst 13653 13661 13664 14117 14395
subst 13648 203 5 13649 14396
mp 13641 13642 14397
intro 14398
mp 13638 1704 14399
intro 14400
gen 14401
mp 206 13631 14402
intro 14403
dne 14404
intro 14405
gen 14406
mp 621 13629 14407
intro 14408
spec 208 1 1704
= 0 1
imp 14411 89
imp 463 14412
spec 199 0 1704
spec 14413 1 14414
mp 463 14415 1704
subst 1703 1 0 1704 1708
mp 14411 14416 14417
intro 14418
mp 202 14410 14419
intro 14420
gen 14421
mp 612 14409 14422
intro 14423
= 8 256
imp 14425 89
all 14426
imp 14427 89
imp 14428 488
imp 463 14429
all 14430
imp 14431 600
imp 14432 89
imp 14433 89
imp 463 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
imp 608 14439
all 14440
imp 1112 488
imp 463 14442
all 14443
imp 14444 210
imp 14445 89
imp 14446 89
imp 463 14447
imp 14448 89
imp 14449 89
all 14450
imp 14451 89
ind 608
= 59 178
imp 14454 89
all 14455
imp 14456 89
imp 1112 14457
imp 463 14458
all 14459
imp 112 89
imp 14460 14461
imp 14462 89
imp 14463 89
imp 525 14464
imp 14465 89
spec 14450 203 1704
mp 525 1704 12823
= 351 0
imp 14469 89
all 14470
imp 14471 89
spec 191 0 1704
imp 118 463
imp 568 14474
all 14475
spec 135 51 1704
spec 14476 1 14477
spec 14475 0 14478
mp 463 14479 1704
mp 1112 14480 1704
mp 14472 14473 14481
intro 14482
dne 14483
intro 14484
intro 14485
gen 14486
mp 14460 1704 14487
mp 112 14488 9598
intro 14489
mp 14463 14468 14490
intro 14491
mp 14466 14467 14492
intro 14493
mp 14452 14453 14494
= 8 233
imp 14496 89
all 14497
imp 14498 89
imp 14499 488
imp 463 14500
all 14501
imp 815 89
imp 14502 14503
imp 14504 89
imp 14505 89
imp 463 14506
imp 14507 89
imp 14508 89
all 14509
imp 14510 89
* 5 178
= 351 14512
imp 14513 89
all 14514
imp 14515 89
* 17 256
= 59 14517
imp 14518 89
all 14519
imp 14520 89
imp 14428 14521
imp 463 14522
all 14523
= 123 14512
imp 14525 89
all 14526
imp 14527 89
imp 14528 89
imp 14524 14529
imp 14530 89
imp 14531 89
imp 14516 14532
imp 14533 89
spec 14509 14095 1704
= 351 178
imp 14536 89
all 14537
imp 14538 89
spec 575 1 1704
spec 574 6 14540
mp 463 14541 1704
spec 525 5 1704
mp 14539 14542 14543
mp 14516 1704 14544
= 1 178
imp 14546 89
= 70 122
imp 14548 89
all 14549
imp 14550 89
= 70 158
imp 14552 89
all 14553
imp 14554 89
imp 14551 14555
spec 588 1 1704
spec 587 5 14557
spec 14556 178 14558
imp 637 685
imp 463 14560
spec 14561 1 1704
mp 463 14562 1704
spec 590 17 12147
spec 219 178 12145
mp 14428 14565 1704
mp 14547 14566 1704
mp 273 14564 14567
mp 596 14563 14568
mp 488 14559 14569
mp 14521 1704 14570
intro 14571
= 64 14512
spec 14519 5 1704
= 4842 14517
subst 1703 1 178 1704 1708
* 1 256
= 261 14577
spec 66 178 1704
spec 14578 5 14579
subst 14575 178 1 14576 14580
mp 14573 14574 14581
intro 14582
mp 14521 1704 14583
intro 14584
mp 14547 14572 14585
intro 14586
dne 14587
intro 14588
intro 14589
gen 14590
mp 14524 1704 14591
= 8 14512
imp 14593 89
all 14594
imp 14595 89
spec 8701 1 8702
spec 9771 14095 14597
mp 131 14598 1704
spec 469 1 1704
spec 468 6 14600
mp 14539 14601 14543
mp 14596 14599 14602
mp 14528 14592 14603
intro 14604
mp 14531 14545 14605
intro 14606
mp 14534 14535 14607
intro 14608
intro 14609
mp 131 1704 1704
intro 14611
intro 14612
mp 601 1704 14613
intro 14614
dne 14615
mp 131 14610 14616
intro 14617
mp 599 1704 1704
intro 14619
intro 14620
mp 601 1704 14621
intro 14622
dne 14623
mp 599 14618 14624
intro 14625
mp 602 1704 1704
intro 14627
intro 14628
mp 604 1704 14629
intro 14630
dne 14631
mp 602 14626 14632
intro 14633
mp 604 1704 8862
intro 14635
dne 14636
mp 463 14634 14637
intro 14638
mp 605 14639 1704
mp 14511 1704 14640
intro 14641
gen 14642
mp 607 1704 14643
intro 14644
dne 14645
intro 14646
gen 14647
mp 14441 14495 14648
gen 14649
mp 610 14424 14650
intro 14651
+ 12860 1
= 14653 12858
imp 14654 89
all 14655
imp 14656 89
= 5902 18
imp 14658 89
all 14659
imp 14660 89
imp 14661 9769
all 14662
spec 176 5 1704
spec 14663 1 14664
spec 174 51 14665
= 179 12858
imp 14667 89
all 14668
imp 14669 89
= 14653 178
imp 14671 89
all 14672
imp 14673 89
+ 11284 1
= 14675 256
imp 14676 89
all 14677
imp 14678 89
= 14675 5
imp 14680 89
all 14681
imp 14682 89
imp 8962 14683
imp 14679 14684
+ 10472 1
= 14686 17
imp 14687 89
all 14688
imp 14689 89
= 14686 5
imp 14691 89
all 14692
imp 14693 89
imp 118 14694
imp 14690 14695
all 14696
spec 135 12858 1704
spec 14697 6 14698
spec 14685 12887 14699
= 12858 6
imp 12862 14683
spec 120 12858 1704
spec 14702 6 14703
refl 6
law 14705
subst 14546 6 10460 12876 14706
subst 12862 10460 6 14707 12859
mp 14701 14704 14708
mp 14674 14700 14709
= 7 12858
imp 14711 89
all 14712
imp 14713 89
= 429 178
imp 14715 89
all 14716
imp 14717 89
imp 196 8962
imp 14718 14719
spec 8971 203 8972
spec 14720 12887 14721
mp 183 14722 1704
= 203 12887
imp 12886 196
spec 120 203 1704
spec 14725 12887 14726
subst 12890 12887 351 12889 12904
subst 12886 351 12887 14728 12906
mp 14724 14727 14729
mp 14714 14723 14730
mp 14670 14710 14731
mp 14657 14666 14732
intro 14733
gen 14734
gen 14735
mp 592 14652 14736
intro 14737
= 1180 622
imp 14739 89
all 14740
imp 14741 89
* 122 64
= 14743 69
spec 14740 64 1704
* 137 5100
= 14746 1
* 577 5
* 1178 17
= 14749 4842
refl 14748
law 14751
subst 14750 577 17 1704 14752
= 1 14749
spec 11638 1 11639
spec 5033 5 14755
subst 14754 14748 14743 14756 14752
subst 14747 14748 69 14753 14757
mp 14744 14745 14758
intro 14759
mp 14742 1704 14760
intro 14761
gen 14762
mp 580 1704 14763
intro 14764
dne 14765
intro 14766
gen 14767
gen 14768
gen 14769
mp 589 14738 14770
intro 14771
+ 12423 1
= 14773 69
imp 14774 89
all 14775
imp 14776 89
= 351 12423
imp 14778 89
all 14779
imp 14780 89
= 14773 5
imp 14782 89
all 14783
imp 14784 89
imp 14785 463
imp 14781 14786
spec 14476 12423 14477
spec 14787 59 14788
= 51 12423
= 51 1
imp 14791 463
spec 120 51 1704
spec 14792 12423 14793
= 1 12423
refl 12423
law 14796
subst 14795 12423 51 12438 14797
mp 14790 14794 14798
mp 14781 14789 14799
= 14773 158
imp 14801 89
all 14802
imp 14803 89
imp 463 14804
imp 747 14805
= 9838 1178
imp 14807 89
all 14808
imp 14809 89
imp 118 14810
imp 633 14811
all 14812
spec 9853 5 9854
spec 14813 51 14814
spec 14806 1 14815
mp 568 14816 1704
mp 463 14817 1704
mp 14777 14800 14818
intro 14819
intro 14820
gen 14821
gen 14822
mp 576 14772 14823
intro 14824
imp 311 89
all 14826
+ 724 5
= 14828 17
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
imp 335 14833
imp 14834 89
imp 14835 89
all 14836
imp 14837 89
* 203 5
spec 552 14839 1704
spec 14838 17 14840
imp 343 89
all 14842
imp 14843 89
spec 14842 1 1704
= 14828 235
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
imp 335 14850
imp 14851 89
imp 14852 343
* 650 1
+ 14854 5
= 14855 766
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
imp 8564 14860
imp 14861 89
imp 14862 8937
all 14863
= 304 773
imp 14865 89
all 14866
imp 14867 89
imp 14868 89
imp 293 14869
imp 14870 89
= 773 295
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
imp 293 14876
imp 14877 89
imp 14871 14878
all 14879
all 14880
spec 557 122 1704
spec 14881 17 14882
spec 14864 5 14883
spec 14853 1 14884
mp 311 14885 1704
mp 302 14845 14886
intro 14887
mp 14844 1704 14888
intro 14889
gen 14890
mp 14827 14841 14891
intro 14892
dne 14893
gen 14894
gen 14895
gen 14896
mp 564 14825 14897
intro 14898
mp 293 1704 1704
intro 14900
intro 14901
mp 310 1704 14902
intro 14903
dne 14904
mp 293 1704 14905
mp 308 1704 1704
intro 14907
intro 14908
mp 310 1704 14909
intro 14910
dne 14911
spec 326 1 1704
+ 9706 17
= 14914 42
= 724 323
spec 66 289 1704
spec 14916 1 14917
refl 304
law 14919
subst 14915 303 294 14918 14920
= 1 14914
subst 14922 304 137 1704 14920
subst 4217 304 295 14921 14923
mp 296 14913 14924
intro 14925
mp 328 1704 14926
intro 14927
gen 14928
mp 307 14912 14929
intro 14930
dne 14931
mp 299 14906 14932
intro 14933
intro 14934
gen 14935
gen 14936
gen 14937
gen 14938
mp 558 14899 14939
intro 14940
= 274 178
imp 14942 89
all 14943
imp 14944 89
imp 14945 89
imp 273 14946
imp 14947 89
imp 14948 89
all 14949
imp 14950 89
imp 551 14951
all 14952
= 7 178
imp 14954 89
all 14955
imp 14956 89
+ 13632 5
= 14958 0
imp 14959 89
all 14960
imp 14961 89
imp 14962 89
imp 14957 14963
imp 14964 89
imp 14965 89
all 14966
imp 14967 89
ind 551
+ 58 0
= 14970 0
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
imp 525 14975
imp 14976 89
spec 14966 0 1704
* 203 0
+ 14979 0
= 14980 0
spec 14972 0 1704
* 6 0
+ 14983 0
= 14984 1
mul0 203
law 14986
add0 14979
law 14988
subst 14985 14979 0 14987 14989
mp 14981 14982 14990
intro 14991
mp 14974 14468 14992
intro 14993
mp 14977 14978 14994
intro 14995
mp 14968 14969 14996
+ 244 5
= 14998 256
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
imp 11933 15003
imp 15004 89
imp 15005 89
all 15006
imp 15007 89
mp 545 1704 1704
intro 15009
intro 15010
mp 547 1704 15011
intro 15012
dne 15013
+ 13033 5
= 15015 233
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
imp 12024 15020
imp 15021 89
imp 15022 89
all 15023
imp 15024 89
= 6 256
imp 15026 89
+ 3996 1
= 15028 233
imp 15029 89
all 15030
imp 15031 89
+ 244 178
= 15033 256
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
imp 15032 15038
imp 15039 89
spec 15023 6 1704
imp 12857 89
= 385 5
imp 15043 89
all 15044
imp 15045 89
imp 15042 15046
imp 8962 15047
spec 220 6 1704
spec 15048 256 15049
mp 8905 15050 1704
mp 15027 15051 1704
mp 15032 1704 15052
+ 261 6
= 15054 178
spec 15035 1 1704
+ 241 178
= 15057 1
s 274
+ 241 17
s 15060
= 15061 203
refl 15059
law 15063
subst 15062 274 17 1704 15064
addS 261 5
law 15066
subst 15058 15059 178 15065 15067
mp 15055 15056 15068
intro 15069
mp 15037 15053 15070
intro 15071
mp 15040 15041 15072
intro 15073
mp 15025 1704 15074
intro 15075
+ 244 0
= 15077 256
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
imp 9827 15082
imp 15083 89
spec 15023 0 1704
spec 525 122 1704
mp 9827 1704 15086
* 256 203
+ 15088 0
= 15089 178
spec 15079 203 1704
* 233 6
+ 15092 0
= 15093 1
+ 261 256
+ 241 233
= 15096 1
+ 64 1
+ 64 178
= 15098 15099
= 1 233
subst 14546 6 256 1704 14706
refl 256
law 15103
subst 15101 256 6 15102 15104
+ 58 6
refl 15106
law 15107
subst 15100 6 256 15105 15108
subst 15097 15054 178 15068 15109
mulS 256 1
law 15111
add0 15088
law 15113
subst 15094 15088 15095 15112 15114
subst 15094 15095 178 15110 15115
mp 15090 15091 15116
intro 15117
mp 15081 15087 15118
intro 15119
mp 15084 15085 15120
intro 15121
mp 15025 1704 15122
intro 15123
mp 15027 15076 15124
intro 15125
dne 15126
mp 15025 1704 15127
intro 15128
gen 15129
mp 544 15014 15130
intro 15131
dne 15132
intro 15133
mp 273 1704 1704
intro 15135
intro 15136
mp 547 1704 15137
intro 15138
dne 15139
mp 273 15134 15140
mp 15008 1704 15141
intro 15142
gen 15143
mp 550 1704 15144
intro 15145
dne 15146
intro 15147
gen 15148
mp 14953 14997 15149
gen 15150
mp 553 14941 15151
intro 15152
s 367
s 15154
= 15155 359
imp 15156 89
all 15157
imp 15158 89
imp 15159 89
imp 357 15160
imp 15161 89
= 15155 376
imp 15163 89
all 15164
imp 15165 89
imp 15166 89
imp 374 15167
imp 15168 89
= 15155 324
imp 15170 89
all 15171
imp 15172 89
imp 15173 89
imp 322 15174
imp 15175 89
= 15155 397
imp 15177 89
all 15178
imp 15179 89
imp 15180 89
imp 395 15181
imp 15182 89
= 15155 415
imp 15184 89
all 15185
imp 15186 89
imp 15187 89
imp 413 15188
imp 15189 89
imp 15183 15190
imp 15176 15191
imp 389 15192
all 15193
all 15194
all 15195
imp 15169 89
imp 15196 15197
imp 15198 89
imp 15199 89
imp 15169 15200
imp 15201 89
imp 15202 89
imp 15162 15203
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
spec 539 15155 1704
s 12423
= 351 15210
imp 15211 89
all 15212
imp 15213 89
* 1 15210
+ 15215 0
= 15155 15216
imp 15217 89
all 15218
imp 15219 89
imp 15220 89
imp 15214 15221
imp 15222 89
* 367 51
s 15224
= 368 15225
imp 15226 89
all 15227
imp 15228 89
* 1 15225
+ 15230 51
= 15155 15231
imp 15232 89
all 15233
imp 15234 89
imp 15235 89
imp 15229 15236
imp 15237 89
* 256 51
s 15239
= 179 15240
imp 15241 89
all 15242
imp 15243 89
* 1 15240
+ 15245 17
= 15155 15246
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
imp 15244 15251
imp 15252 89
* 384 51
s 15254
= 7 15255
imp 15256 89
all 15257
imp 15258 89
* 1 15255
+ 15260 5
= 15155 15261
imp 15262 89
all 15263
imp 15264 89
imp 15265 89
imp 15259 15266
imp 15267 89
* 407 51
s 15269
= 406 15270
imp 15271 89
all 15272
imp 15273 89
* 1 15270
+ 15275 18
= 15155 15276
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
imp 15274 15281
imp 15282 89
imp 15268 15283
imp 15253 15284
imp 389 15285
all 15286
all 15287
all 15288
imp 15238 89
imp 15289 15290
imp 15291 89
imp 15292 89
imp 15238 15293
imp 15294 89
imp 15295 89
imp 15223 15296
imp 15297 89
spec 15206 51 1704
+ 51 51
= 15300 15210
spec 15212 51 1704
= 1 15210
= 15210 1
= 1 15300
= 15300 1
+ 51 0
s 15307
= 15308 203
add0 51
law 15310
refl 15308
law 15312
subst 15309 15307 51 15311 15313
addS 51 0
law 15315
subst 15306 15308 367 15314 15316
refl 15300
law 15318
subst 15305 15300 367 15317 15319
= 15210 203
refl 15210
law 15322
subst 15321 12423 51 12438 15323
subst 15304 367 15300 15320 15324
subst 15303 15210 15300 15325 15323
mp 15301 15302 15326
intro 15327
mp 15214 1704 15328
* 367 15210
+ 15330 0
= 15155 15331
spec 15218 367 1704
= 15155 1
+ 51 15300
+ 51 15335
= 1 15331
= 15331 1
+ 15336 0
add0 15336
law 15340
= 15331 12892
= 15330 1
* 15300 15300
= 15344 1
+ 15300 15300
+ 15300 1
= 15347 14118
spec 12314 51 12315
spec 15348 15300 15349
* 51 15300
+ 15351 15351
= 15352 1
+ 15300 15351
= 15354 15347
= 15351 1
+ 12423 12423
= 15357 1
+ 51 12423
= 15359 351
refl 15359
law 15361
subst 15360 12423 51 12438 15362
+ 1 12423
= 15357 15364
refl 15357
law 15366
subst 15365 12423 51 12438 15367
subst 15358 15359 15300 15363 15368
spec 12445 51 12446
subst 15356 15357 15300 15369 15370
refl 15354
law 15372
subst 15355 15351 15300 15371 15373
+ 1 15351
= 15352 15375
refl 15352
law 15377
subst 15376 15351 15300 15371 15378
subst 15353 15354 15346 15374 15379
* 15300 1
+ 55 55
= 15381 15382
spec 10464 51 10465
spec 15383 15300 15384
subst 15345 15352 15346 15380 15385
subst 15345 15346 15336 15350 15386
* 15300 15210
= 15388 15381
refl 15388
law 15390
subst 15389 15210 15300 15325 15391
= 15330 15215
refl 15330
law 15394
subst 15393 367 15300 15320 15395
subst 15343 15388 15344 15392 15396
subst 15343 15344 15336 15387 15397
refl 15331
law 15399
subst 15342 15330 15336 15398 15400
subst 15338 15339 15336 15341 15401
subst 15337 15331 15336 15402 15400
+ 15335 51
= 15404 1
+ 15300 51
+ 51 15406
= 15407 351
spec 15348 51 15349
refl 15407
law 15410
subst 15408 15406 15335 15409 15411
+ 15335 1
+ 51 15347
= 15413 15414
spec 12314 15300 12315
spec 15415 51 15416
subst 15405 15407 15336 15412 15417
s 15335
= 1 15404
+ 15335 0
s 15421
= 15422 203
add0 15335
law 15424
refl 15422
law 15426
subst 15423 15421 15335 15425 15427
addS 15335 0
law 15429
subst 15405 15422 15419 15428 15430
refl 15404
law 15432
subst 15420 15404 15419 15431 15433
= 15155 203
= 15154 1
s 15300
= 1 15406
= 15406 1
+ 15300 0
s 15440
= 15441 203
add0 15300
law 15443
refl 15441
law 15445
subst 15442 15440 15300 15444 15446
addS 15300 0
law 15448
subst 15439 15441 15437 15447 15449
refl 15406
law 15451
subst 15438 15406 15437 15450 15452
= 15154 203
refl 15154
law 15455
subst 15454 367 15300 15320 15456
subst 15436 15437 15406 15453 15457
subst 15436 15406 15335 15409 15458
refl 15155
law 15460
subst 15435 15154 15335 15459 15461
subst 15334 15419 15404 15434 15462
subst 15334 15404 15336 15418 15463
subst 15334 15336 15331 15403 15464
mp 15332 15333 15465
intro 15466
mp 15220 15329 15467
intro 15468
mp 15223 1704 15469
+ 367 51
= 15471 15225
spec 15227 51 1704
= 15471 1
= 1 15225
= 15225 1
= 15225 203
= 15224 1
* 15300 51
= 15479 1
spec 15383 51 15384
subst 15480 15357 15300 15369 15481
= 15224 52
refl 15224
law 15484
subst 15483 367 15300 15320 15485
subst 15478 15479 15300 15482 15486
refl 15225
law 15488
subst 15477 15224 15300 15487 15489
subst 15476 15437 15406 15453 15490
subst 15476 15406 15335 15409 15491
subst 15475 15225 15335 15492 15489
= 15471 12887
refl 15471
law 15495
subst 15494 367 15300 15320 15496
subst 15474 15406 15335 15409 15497
subst 15474 15335 15225 15493 15498
mp 15472 15473 15499
intro 15500
mp 15229 1704 15501
* 51 15225
+ 15503 51
= 15155 15504
spec 15233 51 1704
= 1 15504
= 15504 1
= 15504 12887
= 15503 1
* 51 15335
= 15511 1
+ 12423 15351
= 15513 1
+ 51 15351
= 15515 351
refl 15515
law 15517
subst 15516 15351 15300 15371 15518
= 15513 15375
refl 15513
law 15521
subst 15520 12423 51 12438 15522
subst 15514 15515 15335 15519 15523
spec 12445 15300 12446
subst 15512 15513 15335 15524 15525
= 15503 55
refl 15503
law 15528
subst 15527 15225 15335 15492 15529
subst 15510 15511 15335 15526 15530
refl 15504
law 15532
subst 15509 15503 15335 15531 15533
subst 15508 15404 15336 15418 15534
subst 15507 15504 15336 15535 15533
subst 15334 15336 15504 15536 15464
mp 15505 15506 15537
intro 15538
mp 15235 15502 15539
intro 15540
mp 15238 1704 15541
= 385 256
imp 15543 89
all 15544
imp 15545 89
spec 191 178 1704
= 3803 51
imp 15548 89
all 15549
imp 15550 89
imp 463 3982
imp 15551 15552
spec 3995 51 3997
spec 15553 178 15554
mp 389 15555 1704
mp 9823 15556 9858
mp 15546 15547 15557
intro 15558
dne 15559
intro 15560
intro 15561
intro 15562
gen 15563
gen 15564
gen 15565
mp 15289 1704 15566
mp 15238 15567 15541
intro 15568
mp 15292 15542 15569
intro 15570
mp 15295 15470 15571
intro 15572
mp 15298 15299 15573
intro 15574
mp 15208 15209 15575
intro 15576
mp 541 15153 15577
intro 15578
imp 107 525
spec 185 0 1704
spec 15580 1 15581
mp 107 15582 6247
gen 15583
mp 526 15579 15584
intro 15585
imp 502 15192
all 15587
all 15588
all 15589
imp 15162 89
imp 15590 15591
imp 15592 89
imp 15593 89
imp 15169 15594
imp 15595 89
imp 15596 89
imp 15162 15597
imp 15598 89
imp 15599 89
all 15600
imp 15601 89
spec 519 15155 1704
imp 502 15285
all 15604
all 15605
all 15606
imp 15223 89
imp 15607 15608
imp 15609 89
imp 15610 89
imp 15238 15611
imp 15612 89
imp 15613 89
imp 15223 15614
imp 15615 89
spec 15600 51 1704
= 2 256
imp 15618 89
all 15619
imp 15620 89
= 3803 0
imp 15622 89
all 15623
imp 15624 89
imp 107 3982
imp 15625 15626
spec 3995 0 3997
spec 15627 178 15628
mp 502 15629 1704
spec 107 178 1704
mp 15621 15630 15631
mp 15546 15547 15632
intro 15633
dne 15634
intro 15635
intro 15636
intro 15637
gen 15638
gen 15639
gen 15640
mp 15607 1704 15641
mp 15223 15642 15469
intro 15643
mp 15610 15542 15644
intro 15645
mp 15613 15470 15646
intro 15647
mp 15616 15617 15648
intro 15649
mp 15602 15603 15650
intro 15651
mp 521 15586 15652
intro 15653
spec 491 1 1704
spec 490 51 15655
mp 496 15656 1704
spec 92 1 1704
mp 92 15657 15658
intro 15659
gen 15660
mp 498 15654 15661
intro 15662
imp 4488 89
imp 596 2843
imp 131 15665
spec 224 5 1704
spec 15666 1 15667
imp 202 131
imp 1122 15669
spec 477 5 1704
spec 15670 1 15671
mp 474 15672 1704
mp 202 15673 1704
mp 118 15668 15674
spec 477 1 1704
spec 476 5 15676
mp 488 15677 1704
mp 15664 15678 1704
mp 214 15675 15679
mp 114 1704 15680
intro 15681
subst 1821 5 0 1704 2252
subst 114 0 5 15683 1704
intro 15684
= 48 17
imp 15686 89
all 15687
imp 15688 89
spec 483 5 1704
subst 685 1 0 1704 1704
mp 15689 15690 15691
mp 4488 15685 15692
subst 1703 1 5 15693 1708
mp 114 1704 15694
intro 15695
mp 202 15682 15696
intro 15697
dne 15698
mp 114 1704 15699
intro 15700
subst 2843 0 1 14417 1704
intro 15702
spec 483 1 1704
subst 488 5 0 1704 1704
mp 482 15704 15705
mp 201 15703 15706
mp 114 1704 15707
intro 15708
mp 15664 15701 15709
intro 15710
dne 15711
intro 15712
intro 15713
gen 15714
gen 15715
mp 492 15663 15716
intro 15717
spec 49 1 1704
* 0 5
= 1 15720
refl 48
law 15722
subst 15721 48 5 1704 15723
subst 2843 48 0 15719 15724
mp 4488 1704 15725
intro 15726
gen 15727
mp 481 1704 15728
intro 15729
dne 15730
intro 15731
gen 15732
mp 484 15718 15733
intro 15734
+ 158 1
= 15736 17
imp 15737 89
all 15738
imp 15739 89
= 123 158
imp 15741 89
all 15742
imp 15743 89
= 138 156
imp 15745 89
all 15746
imp 15747 89
= 157 5
imp 15749 89
all 15750
imp 15751 89
imp 15752 815
imp 15748 15753
spec 8701 70 8702
spec 15754 5 15755
= 138 1178
imp 15757 89
all 15758
imp 15759 89
imp 463 15760
spec 469 17 1704
spec 15761 1 15762
imp 14412 463
imp 107 15764
spec 220 0 1704
spec 15765 1 15766
mp 107 15767 6247
refl 0
law 15769
subst 201 0 1 1704 15770
mp 201 1704 15771
intro 15772
mp 14412 15768 15773
mp 463 15763 15774
mp 15744 15756 15775
imp 4841 15752
spec 120 70 1704
spec 15777 5 15778
mp 471 15779 1704
mp 15740 15776 15780
intro 15781
= 158 577
subst 15783 1 0 1704 4861
subst 4841 1799 0 1815 15784
subst 2843 70 0 15785 4862
mp 4488 1704 15786
intro 15787
mp 202 15782 15788
mp 127 1704 15789
intro 15790
gen 15791
mp 473 1704 15792
intro 15793
dne 15794
intro 15795
intro 15796
gen 15797
gen 15798
mp 478 15735 15799
intro 15800
+ 1797 1
= 15802 69
imp 15803 89
all 15804
imp 15805 89
= 25 1797
imp 15807 89
all 15808
imp 15809 89
= 123 1789
imp 15811 89
all 15812
imp 15813 89
+ 1789 1
= 15815 5
imp 15816 89
all 15817
imp 15818 89
imp 15819 131
imp 15814 15820
spec 9772 10297 9773
spec 15821 59 15822
= 5 10297
imp 2843 131
spec 120 5 1704
spec 15825 10297 15826
= 1 1797
refl 10297
law 15829
subst 15828 10297 5 10322 15830
mp 15824 15827 15831
mp 15810 15823 15832
= 15815 158
imp 15834 89
all 15835
imp 15836 89
imp 463 15837
imp 11955 15838
= 157 1178
imp 15840 89
all 15841
imp 15842 89
imp 118 15843
imp 9819 15844
all 15845
= 5085 122
imp 15847 89
all 15848
imp 15849 89
= 6061 158
imp 15851 89
all 15852
imp 15853 89
imp 118 15854
imp 15850 15855
all 15856
all 15857
spec 167 5 1704
spec 15858 5 15859
spec 15846 51 15860
spec 15839 1 15861
mp 8897 15862 8899
mp 463 15863 1704
mp 15806 15833 15864
intro 15865
gen 15866
gen 15867
mp 470 15801 15868
intro 15869
= 5 51
= 17 51
= 234 6515
imp 15873 89
all 15874
imp 15875 89
+ 6520 137
= 122 15877
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
imp 15876 15882
imp 15883 89
imp 7069 3394
imp 15884 15885
= 179 3711
imp 15887 89
all 15888
imp 15889 89
+ 3716 17
= 137 15891
imp 15892 89
all 15893
imp 15894 89
imp 15895 89
imp 15890 15896
imp 15897 89
= 7 3711
imp 15899 89
all 15900
imp 15901 89
+ 3716 5
= 137 15903
imp 15904 89
all 15905
imp 15906 89
imp 15907 89
imp 15902 15908
imp 15909 89
imp 15910 114
imp 15898 15911
all 15912
spec 347 51 4566
spec 15913 17 15914
spec 15886 51 15915
mp 441 15916 1704
mp 383 15917 1704
intro 15918
mp 441 1704 1704
intro 15920
intro 15921
mp 443 1704 15922
intro 15923
dne 15924
mp 441 15919 15925
intro 15926
mp 428 1704 1704
intro 15928
intro 15929
mp 443 1704 15930
intro 15931
dne 15932
mp 428 15927 15933
intro 15934
mp 444 1704 1704
intro 15936
intro 15937
mp 446 1704 15938
intro 15939
dne 15940
mp 444 15935 15941
intro 15942
mp 446 1704 4448
intro 15944
dne 15945
mp 383 15943 15946
intro 15947
mp 447 1704 1704
intro 15949
intro 15950
mp 449 1704 15951
intro 15952
dne 15953
mp 447 15948 15954
intro 15955
mp 449 1704 4464
intro 15957
dne 15958
mp 366 15956 15959
intro 15960
mp 450 15961 1704
mp 15872 1704 15962
intro 15963
gen 15964
mp 452 1704 15965
intro 15966
dne 15967
mp 15871 1704 15968
intro 15969
gen 15970
mp 455 1704 15971
intro 15972
dne 15973
intro 15974
gen 15975
mp 459 15870 15976
intro 15977
+ 724 17
= 15979 235
imp 15980 89
all 15981
imp 15982 89
imp 15983 89
imp 322 15984
imp 15985 89
+ 9880 122
= 15987 766
imp 15988 89
all 15989
imp 15990 89
imp 15991 89
imp 9687 15992
imp 15993 89
+ 9880 5
= 15995 766
imp 15996 89
all 15997
imp 15998 89
imp 15999 89
imp 7406 16000
imp 16001 89
imp 16002 2843
imp 15994 16003
+ 9892 17
= 16005 773
imp 16006 89
all 16007
imp 16008 89
imp 16009 89
imp 9064 16010
imp 16011 89
= 7 9060
imp 16013 89
all 16014
imp 16015 89
+ 9892 5
= 16017 773
imp 16018 89
all 16019
imp 16020 89
imp 16021 89
imp 16016 16022
imp 16023 89
imp 16024 114
imp 16012 16025
all 16026
= 262 869
imp 16028 89
all 16029
imp 16030 89
imp 16031 89
imp 260 16032
imp 16033 89
= 274 869
imp 16035 89
all 16036
imp 16037 89
imp 16038 89
imp 273 16039
imp 16040 89
imp 16041 114
imp 16034 16042
all 16043
all 16044
spec 286 137 1704
spec 16045 288 16046
spec 16027 5 16047
spec 16004 1 16048
imp 7415 16002
+ 9914 5
= 16051 773
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
imp 772 16056
imp 16057 89
imp 782 16058
all 16059
= 869 295
imp 16061 89
all 16062
imp 16063 89
imp 16064 89
imp 293 16065
imp 16066 89
= 304 869
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
imp 293 16072
imp 16073 89
imp 16067 16074
all 16075
all 16076
spec 315 137 1704
spec 16077 122 16078
spec 16060 17 16079
spec 16050 5 16080
mp 331 16081 1704
mp 15986 16049 16082
spec 16050 1 16080
mp 343 16084 1704
mp 14852 16083 16085
intro 16086
intro 16087
gen 16088
gen 16089
gen 16090
gen 16091
gen 16092
mp 350 15978 16093
intro 16094
mp 301 1704 14902
intro 16096
dne 16097
mp 293 1704 16098
spec 15981 1 1704
= 14914 1
subst 16101 295 137 9628 14921
mp 305 16100 16102
intro 16103
mp 15983 1704 16104
intro 16105
gen 16106
mp 298 9621 16107
intro 16108
dne 16109
mp 308 16099 16110
intro 16111
intro 16112
gen 16113
gen 16114
gen 16115
gen 16116
mp 316 16095 16117
intro 16118
imp 246 89
all 16120
= 242 15060
= 4945 3095
imp 16123 3086
= 5086 13
= 235 5
imp 16125 16126
all 16127
spec 46 122 1704
spec 16128 17 16129
spec 16124 241 16130
+ 3531 137
= 16132 1
+ 13033 122
+ 3531 122
= 16134 16135
= 429 236
imp 16137 89
all 16138
imp 16139 89
= 234 1302
imp 16141 89
all 16142
imp 16143 89
+ 985 122
= 16145 766
+ 13033 137
= 16147 766
imp 16148 214
imp 16146 16149
imp 16144 16150
= 1529 937
imp 16152 89
all 16153
imp 16154 89
+ 1303 137
= 16156 773
* 1302 1
+ 16158 235
= 16159 773
imp 16160 214
imp 16157 16161
imp 16155 16162
all 16163
= 1924 1015
imp 16165 89
all 16166
imp 16167 89
+ 1885 235
= 16169 869
* 937 1
+ 16171 17
= 16172 869
imp 16173 214
imp 16170 16174
imp 16168 16175
all 16176
all 16177
= 234 1333
imp 16179 89
all 16180
imp 16181 89
+ 2008 122
= 16183 902
* 1015 1
+ 16185 17
= 16186 902
imp 16187 214
imp 16184 16188
imp 16182 16189
all 16190
all 16191
all 16192
= 242 1876
= 245 1876
imp 16195 214
imp 16194 16196
imp 240 16197
all 16198
all 16199
all 16200
all 16201
spec 254 235 1704
spec 16202 137 16203
spec 16193 17 16204
spec 16178 122 16205
spec 16164 1 16206
spec 16151 5 16207
mp 16140 16208 1704
mp 246 16209 1704
mp 243 16210 1704
mp 118 15668 16211
= 1529 1302
imp 16213 89
all 16214
imp 16215 89
= 16132 766
= 16134 766
imp 16218 596
imp 16217 16219
imp 16216 16220
= 1924 937
imp 16222 89
all 16223
imp 16224 89
+ 1303 235
= 16226 773
+ 16158 137
= 16228 773
imp 16229 214
imp 16227 16230
imp 16225 16231
all 16232
= 3125 1015
imp 16234 89
all 16235
imp 16236 89
+ 1885 766
= 16238 869
imp 16239 16174
imp 16237 16240
all 16241
all 16242
spec 16193 122 16204
spec 16243 17 16244
spec 16233 5 16245
spec 16221 1 16246
mp 240 16247 1704
mp 243 16248 1704
mp 246 16249 1704
mp 214 16212 16250
subst 1821 5 1 16251 2252
subst 1703 1 5 16252 1708
refl 15060
law 16254
subst 16136 5 1 16253 16255
= 1 16145
refl 245
law 16258
subst 16257 245 235 1704 16259
subst 3088 245 15060 16256 16260
subst 16133 235 15060 16261 1704
mp 16122 16131 16262
mp 2899 1704 16263
intro 16264
gen 16265
mp 16121 1704 16266
intro 16267
dne 16268
mp 37 1704 16269
intro 16270
gen 16271
mp 265 1704 16272
intro 16273
dne 16274
intro 16275
mp 278 1704 1704
intro 16277
intro 16278
mp 280 1704 16279
intro 16280
dne 16281
mp 278 16276 16282
intro 16283
mp 280 1704 15137
intro 16285
dne 16286
mp 273 16284 16287
intro 16288
mp 281 16289 1704
intro 16290
mp 266 1704 1704
intro 16292
intro 16293
mp 268 1704 16294
intro 16295
dne 16296
mp 266 16291 16297
intro 16298
mp 260 1704 1704
intro 16300
intro 16301
mp 268 1704 16302
intro 16303
dne 16304
mp 260 16299 16305
intro 16306
mp 269 16307 1704
intro 16308
intro 16309
gen 16310
gen 16311
gen 16312
gen 16313
mp 287 16119 16314
intro 16315
s 16132
+ 16317 1
= 16318 16132
imp 16319 89
all 16320
imp 16321 89
spec 191 242 1704
+ 16145 1
= 16324 16132
imp 16325 89
all 16326
imp 16327 89
= 16318 16145
imp 16329 89
all 16330
imp 16331 89
+ 3776 235
s 16333
+ 16334 1
* 1302 17
+ 16336 137
= 16335 16337
imp 16338 89
all 16339
imp 16340 89
+ 16337 1
= 16342 5
imp 16343 89
all 16344
imp 16345 89
= 16335 5
imp 16347 89
all 16348
imp 16349 89
imp 16346 16350
imp 16341 16351
+ 4294 766
s 16353
+ 16354 1
= 16355 17
imp 16356 89
all 16357
imp 16358 89
= 16355 5
imp 16360 89
all 16361
imp 16362 89
imp 118 16363
imp 16359 16364
all 16365
s 242
spec 135 16367 1704
spec 16366 245 16368
spec 16352 242 16369
+ 3531 236
+ 16371 1
= 16372 16145
imp 16373 89
all 16374
imp 16375 89
= 16318 16371
imp 16377 89
all 16378
imp 16379 89
+ 3776 1302
= 16335 16381
imp 16382 89
all 16383
imp 16384 89
+ 16381 1
= 16386 5
imp 16387 89
all 16388
imp 16389 89
imp 16390 16350
imp 16385 16391
spec 16366 15096 16368
spec 16392 245 16393
+ 3531 233
+ 16395 1
= 16396 16371
imp 16397 89
all 16398
imp 16399 89
= 16318 16395
imp 16401 89
all 16402
imp 16403 89
+ 3776 236
= 16335 16405
imp 16406 89
all 16407
imp 16408 89
+ 16405 1
= 16410 5
imp 16411 89
all 16412
imp 16413 89
imp 16414 16350
imp 16409 16415
+ 241 256
spec 16366 16417 16368
spec 16416 15096 16418
= 16367 16417
= 16317 1
imp 16421 16350
spec 120 16367 1704
spec 16422 16417 16423
= 1 16395
addS 241 122
law 16426
refl 16417
law 16428
subst 16425 16417 16367 16427 16429
mp 16420 16424 16430
mp 16404 16419 16431
+ 3531 1
= 16433 3531
imp 16434 89
all 16435
imp 16436 89
+ 3776 1
= 16438 3776
imp 16439 89
all 16440
imp 16441 89
+ 3776 5
= 16410 16443
imp 16444 89
all 16445
imp 16446 89
imp 7605 16447
imp 16442 16448
+ 4294 1
= 16450 4294
imp 16451 89
all 16452
imp 16453 89
+ 4294 17
+ 16455 1
+ 4294 5
= 16456 16457
imp 16458 89
all 16459
imp 16460 89
imp 118 16461
imp 16454 16462
all 16463
+ 4344 1
= 16465 122
imp 16466 89
all 16467
imp 16468 89
+ 4344 17
+ 16470 1
= 16471 145
imp 16472 89
all 16473
imp 16474 89
imp 118 16475
imp 16469 16476
all 16477
all 16478
spec 154 241 1704
spec 16479 241 16480
spec 16464 256 16481
spec 16449 233 16482
spec 102 241 1704
mp 16437 16483 16484
mp 240 16485 1704
mp 16400 16432 16486
mp 16380 16394 16487
+ 985 1
= 16489 16145
imp 16490 89
all 16491
imp 16492 89
= 16372 985
imp 16494 89
all 16495
imp 16496 89
= 16386 16336
imp 16498 89
all 16499
imp 16500 89
+ 16336 1
= 16502 5
imp 16503 89
all 16504
imp 16505 89
imp 16506 16390
imp 16501 16507
+ 4294 937
+ 16509 1
= 16510 17
imp 16511 89
all 16512
imp 16513 89
= 16510 5
imp 16515 89
all 16516
imp 16517 89
imp 118 16518
imp 16514 16519
all 16520
spec 135 15096 1704
spec 16521 244 16522
spec 16508 245 16523
* 236 178
+ 16525 1
= 16526 985
imp 16527 89
all 16528
imp 16529 89
= 16372 16525
imp 16531 89
all 16532
imp 16533 89
* 1302 256
= 16386 16535
imp 16536 89
all 16537
imp 16538 89
+ 16535 1
= 16540 5
imp 16541 89
all 16542
imp 16543 89
imp 16544 16390
imp 16539 16545
spec 16521 15092 16522
spec 16546 244 16547
= 15096 15092
= 16371 1
imp 16550 16390
spec 120 15096 1704
spec 16551 15092 16552
= 1 16525
mulS 233 5
law 16555
refl 15092
law 16557
subst 16554 15092 15096 16556 16558
mp 16549 16553 16559
mp 16534 16548 16560
= 1529 236
imp 16562 89
all 16563
imp 16564 89
= 1924 1302
imp 16566 89
all 16567
imp 16568 89
= 16540 1303
imp 16570 89
all 16571
imp 16572 89
imp 8962 16573
imp 16569 16574
= 3125 937
imp 16576 89
all 16577
imp 16578 89
* 937 17
+ 16580 1
= 16581 1885
imp 16582 89
all 16583
imp 16584 89
imp 118 16585
imp 16579 16586
all 16587
+ 1015 1
= 16589 122
imp 16590 89
all 16591
imp 16592 89
* 1015 17
+ 16594 1
= 16595 158
imp 16596 89
all 16597
imp 16598 89
imp 118 16599
imp 16593 16600
all 16601
all 16602
spec 167 233 1704
spec 16603 233 16604
spec 16588 6 16605
spec 16575 1 16606
spec 102 233 1704
mp 16565 16607 16608
mp 196 16609 1704
mp 16530 16561 16610
mp 16497 16524 16611
= 245 245
spec 16491 17 1704
mp 16613 16614 16259
intro 16615
mp 16493 16612 16616
mp 16376 16488 16617
mp 16332 16370 16618
= 245 242
= 16145 1
imp 16621 16346
spec 120 245 1704
spec 16622 242 16623
= 1 16132
refl 242
law 16626
subst 16625 242 235 1704 16627
subst 16621 235 242 16628 1704
mp 16620 16624 16629
mp 16328 16619 16630
mp 16322 16323 16631
intro 16632
imp 214 89
spec 231 1 1704
spec 230 5 16635
mp 16634 16636 1704
mp 196 16633 16637
intro 16638
dne 16639
intro 16640
intro 16641
intro 16642
gen 16643
gen 16644
gen 16645
gen 16646
gen 16647
gen 16648
mp 255 16316 16649
intro 16650
imp 1703 89
spec 219 5 12145
mp 214 16653 6145
spec 15825 1 15826
subst 1703 1 5 1704 1708
mp 114 16655 16656
mp 118 1704 16657
intro 16658
mp 16652 16654 16659
intro 16660
gen 16661
gen 16662
mp 232 16651 16663
intro 16664
spec 8971 1 8972
spec 11910 5 16666
spec 9328 1 9329
mp 118 16668 1704
mp 197 16669 1704
mp 196 16667 16670
mp 214 16671 1704
mp 8953 8954 16672
intro 16673
dne 16674
intro 16675
intro 16676
gen 16677
gen 16678
mp 225 16665 16679
intro 16680
mp 202 14410 1704
= 234 122
imp 16683 89
all 16684
imp 16685 89
spec 16684 1 1704
+ 233 5
= 16688 1
= 1 143
refl 145
law 16691
subst 16690 145 17 1704 16692
subst 3339 17 145 16693 3408
= 16688 138
+ 51 3095
+ 122 203
+ 137 6
= 1 16698
= 16698 1
+ 122 351
+ 137 10460
= 16702 1
+ 51 123
+ 51 5749
= 16705 351
spec 4946 1 4947
refl 16704
law 16708
subst 16706 123 3095 16707 16709
+ 137 351
+ 51 138
= 16711 16712
spec 10703 51 10704
spec 16713 1 16714
subst 16703 16704 16696 16710 16715
= 16698 138
refl 16697
law 16718
subst 16717 203 351 12906 16719
subst 16700 16701 16696 16716 16720
subst 16699 16697 16696 16721 16719
+ 11085 1
+ 10442 5
= 16724 1
+ 10442 1
= 16726 16712
spec 12314 122 12315
spec 16727 1 16728
subst 16725 16704 16696 16710 16729
= 16688 13
refl 429
law 16732
subst 16731 256 11085 11302 16733
subst 16689 16723 16696 16730 16734
subst 16689 16696 16697 16722 16735
subst 16695 203 5 13649 16736
subst 16689 145 17 16694 16737
mp 11905 16687 16738
intro 16739
mp 16686 1704 16740
intro 16741
gen 16742
mp 206 16682 16743
intro 16744
dne 16745
mp 11908 1704 16746
intro 16747
= 122 123
= 1 11288
refl 12864
law 16751
subst 16750 12864 17 13276 16752
subst 16749 0 1 14417 16753
subst 3394 25 5 1704 16754
mp 37 1704 16755
intro 16756
dne 16757
mp 11908 1704 16758
intro 16759
mp 202 16748 16760
intro 16761
dne 16762
mp 11908 1704 16763
intro 16764
gen 16765
mp 117 1704 16766
intro 16767
dne 16768
intro 16769
intro 16770
gen 16771
gen 16772
mp 221 16681 16773
intro 16774
imp 196 89
= 8 178
imp 16777 89
all 16778
imp 16779 89
imp 16776 16780
all 16781
imp 216 16782
all 16783
imp 107 89
imp 16785 1112
all 16786
ind 216
mp 107 1704 6247
intro 16789
dne 16790
intro 16791
gen 16792
mp 16787 16788 16793
= 25 256
imp 16795 89
all 16796
imp 16797 89
spec 185 1 1704
spec 184 17 16799
imp 14503 637
spec 16801 1 1704
imp 815 7675
spec 185 17 1704
spec 16803 1 16804
mp 131 16805 1704
subst 7595 203 5 13649 16806
mp 11908 1704 16807
intro 16808
mp 600 16802 16809
mp 596 16800 16810
subst 14499 203 5 13649 16811
mp 16798 1704 16812
intro 16813
gen 16814
mp 206 16682 16815
intro 16816
dne 16817
mp 16780 1704 16818
intro 16819
spec 107 6 1704
subst 14428 0 1 14417 16821
mp 16780 1704 16822
intro 16823
mp 202 16820 16824
intro 16825
dne 16826
intro 16827
gen 16828
intro 16829
gen 16830
mp 16784 16794 16831
mp 217 16775 16832
intro 16833
= 203 0
imp 16835 89
= 6 203
imp 16837 89
all 16838
imp 16839 89
imp 16836 16840
imp 208 16841
all 16842
= 0 0
imp 16844 89
= 0 203
imp 16846 89
all 16847
imp 16848 89
imp 16845 16849
ind 208
mp 16844 1704 15770
intro 16852
dne 16853
intro 16854
mp 16850 16851 16855
= 203 203
spec 16838 1 1704
refl 203
law 16859
mp 16857 16858 16860
intro 16861
intro 16862
intro 16863
gen 16864
mp 16843 16856 16865
mp 209 16834 16866
intro 16867
mp 196 16667 1704
spec 120 1 1704
spec 119 5 16870
subst 1821 5 1 1704 2252
mp 1703 16871 16872
mp 214 16869 16873
mp 8953 8954 16874
intro 16875
intro 16876
gen 16877
gen 16878
mp 200 16868 16879
intro 16880
nz 1
law 16882
+ 5 203
= 16884 1810
+ 1 6
= 16886 12892
= 6 0
imp 16887 16888
+ 1 178
= 16890 13
= 178 5
imp 16891 16892
all 16893
spec 46 203 1704
spec 16894 0 16895
spec 16889 5 16896
+ 17 6
= 16898 1
= 1 12864
refl 1810
law 16901
subst 16900 1810 5 1812 16902
subst 12841 5 1810 16903 1704
+ 17 10460
= 16905 1
+ 17 351
= 16907 12851
spec 10547 51 10548
spec 16908 1 16909
subst 16906 11765 12838 12849 16910
= 16898 25
refl 16884
law 16913
subst 16912 203 351 12906 16914
subst 16899 11764 12838 16911 16915
subst 16899 12838 7 12881 16916
subst 16899 7 1810 16904 16917
mp 16885 16897 16918
mp 16835 16883 16919
mp 89 1704 16920
intro 16921
gen 16922
mp 189 1704 16923
intro 16924
dne 16925
intro 16926
gen 16927
mp 192 16881 16928
intro 16929
spec 14716 1 1704
+ 256 5
= 16932 203
= 1 145
refl 25
law 16935
subst 16934 25 5 1704 16936
subst 1821 5 25 16937 2252
= 16932 1
+ 51 42
s 25
= 1 3838
= 3838 1
+ 42 51
+ 1804 51
= 16945 1
+ 1 12842
spec 11766 17 11768
+ 1 12860
+ 5 11284
= 16950 8
refl 16949
law 16952
subst 16951 12860 12842 13271 16953
+ 1804 1
= 16955 10545
spec 22 17 10247
spec 16956 51 16957
subst 16946 16949 16947 16954 16958
subst 16946 16947 16940 16948 16959
s 42
= 1 16945
+ 42 0
s 16963
+ 1804 0
s 16965
= 16966 203
add0 42
law 16968
refl 16964
law 16970
subst 16967 16963 42 16969 16971
addS 42 0
law 16973
subst 16946 16964 16961 16972 16974
refl 16944
law 16976
subst 16962 16944 16961 16975 16977
= 3838 203
refl 16941
law 16980
subst 16979 25 42 5400 16981
subst 16943 16961 16944 16978 16982
subst 16943 16944 16940 16960 16983
subst 16942 16941 16940 16984 16981
+ 11085 5
= 16986 1
+ 51 145
= 16988 351
refl 12851
law 16990
subst 16989 25 42 5400 16991
= 16723 16704
spec 12314 17 12315
spec 16993 1 16994
subst 16987 12851 16940 16992 16995
= 16932 13
refl 179
law 16998
subst 16997 178 12842 13286 16999
subst 16939 12850 16940 16996 17000
subst 16939 16940 16941 16985 17001
subst 16933 25 5 16938 17002
mp 180 16931 17003
intro 17004
mp 14718 1704 17005
intro 17006
gen 17007
mp 117 1704 17008
intro 17009
dne 17010
intro 17011
gen 17012
gen 17013
mp 186 16930 17014
intro 17015
spec 140 1 1704
+ 123 5
= 17018 18
= 5902 123
= 5749 122
imp 17020 17021
= 8391 8
= 8390 5
imp 17023 17024
all 17025
spec 40 123 1704
spec 17026 17 17027
spec 17022 5 17028
+ 5749 17
= 17030 1
+ 1 1804
+ 143 5
= 1 17033
= 17033 1
+ 5664 5
= 17036 1
+ 5 3095
spec 32 122 10563
+ 17 5749
= 17040 25
refl 10545
law 17042
subst 17041 123 3095 16707 17043
+ 5664 1
+ 17 138
= 17045 17046
spec 10205 122 10206
spec 17047 1 17048
subst 17037 10545 17038 17044 17049
subst 17037 17038 17032 17039 17050
= 17033 13
refl 169
law 17053
subst 17052 145 1804 5689 17054
subst 17035 16955 17032 17051 17055
subst 17034 169 17032 17056 17054
+ 3095 5
+ 5 137
+ 17059 17
= 17060 1
+ 1 145
+ 5 143
= 17063 8
refl 17062
law 17065
subst 17064 145 1804 5689 17066
+ 17059 1
= 17068 10712
spec 22 122 10247
spec 17069 5 17070
subst 17061 17062 17032 17067 17071
= 17030 42
refl 17018
law 17074
subst 17073 123 3095 16707 17075
subst 17031 17058 17032 17072 17076
subst 17031 17032 169 17057 17077
subst 17031 169 18 1704 17078
mp 17019 17029 17079
mp 124 17017 17080
intro 17081
mp 142 1704 17082
intro 17083
gen 17084
mp 172 1704 17085
intro 17086
dne 17087
intro 17088
gen 17089
gen 17090
gen 17091
mp 177 17016 17092
intro 17093
* 235 122
+ 17095 1
= 17096 156
imp 17097 89
all 17098
imp 17099 89
* 766 137
+ 17101 1
= 17102 17095
imp 17103 89
all 17104
imp 17105 89
+ 4952 1180
+ 17095 17107
= 17108 156
spec 17104 17107 1704
+ 10942 64
+ 17101 17111
= 17112 4849
= 1 10090
refl 729
law 17115
subst 17114 729 137 1704 17116
subst 3091 137 729 17117 3093
* 10090 5
+ 10942 17119
+ 17101 17120
* 10090 1
= 17121 17122
= 1 5749
refl 123
law 17125
subst 17124 123 17 1704 17126
subst 3339 17 123 17127 3408
= 17121 1
+ 4952 11056
+ 10131 17130
+ 64 17131
* 729 123
* 10090 5749
= 1 17134
= 17134 1
+ 5 235
* 17137 3095
+ 17 766
* 17139 17059
= 17140 1
+ 64 4952
+ 10131 11056
+ 17142 17143
+ 5100 10942
* 137 766
+ 5095 17146
+ 17145 17147
= 17148 1
+ 4952 17143
+ 64 17150
+ 10942 17147
+ 5100 17152
= 17153 10960
+ 10942 10175
+ 5095 12299
= 17155 17156
spec 13330 10131 13331
spec 17157 11056 17158
refl 17151
law 17160
subst 17154 17150 17131 17159 17161
+ 17145 1
+ 5100 12299
= 17163 17164
spec 11076 4952 11077
spec 17165 17143 17166
subst 17149 17151 17132 17162 17167
* 5 3095
* 235 3095
+ 17169 17170
* 17 17059
* 766 17059
+ 17172 17173
= 17174 1
+ 17142 17170
+ 17145 17173
= 17177 17163
= 17173 1
+ 1147 17095
+ 1763 17101
= 17181 1
+ 10131 17095
+ 5095 17101
= 17184 10175
spec 10776 122 10777
refl 17183
law 17187
subst 17185 17095 11056 17186 17188
+ 1 17101
= 17181 17190
refl 17180
law 17192
subst 17191 1147 10131 10778 17193
subst 17182 17183 17143 17189 17194
* 766 8
+ 1763 1765
= 17196 17197
spec 6196 1 6197
spec 17198 122 17199
subst 17179 17180 17143 17195 17200
refl 17176
law 17202
subst 17178 17170 17143 17201 17203
+ 1 17173
= 17174 17205
= 17172 1
+ 59 4952
+ 69 10942
= 17209 13150
refl 17208
law 17211
subst 17210 59 64 12359 17212
spec 10313 1 10314
spec 72 122 17214
subst 17207 17208 17142 17213 17215
refl 17171
law 17217
subst 17206 17169 17142 17216 17218
subst 17175 17176 17144 17204 17219
* 17139 1
+ 70 1765
= 17221 17222
* 145 1
+ 577 59
= 17224 17225
all 17226
spec 80 5 1704
spec 17227 235 17228
spec 17223 3095 17229
subst 17141 17171 17144 17220 17230
subst 17141 17144 17132 17168 17231
* 17137 123
* 17139 5749
= 17234 17221
refl 17233
law 17236
subst 17235 123 3095 16707 17237
* 1 5749
= 17134 17239
spec 5469 5 5470
refl 17133
law 17242
subst 17240 729 17137 17241 17243
subst 17136 17233 17138 17238 17244
subst 17136 17138 17132 17232 17245
subst 17135 17133 17132 17246 17243
+ 10131 4952
+ 64 17248
+ 11056 17249
+ 5095 10942
+ 5100 17251
+ 17146 17252
= 17253 1
+ 11056 17248
+ 64 17255
+ 17146 17251
+ 5100 17257
= 17258 10960
= 17257 1
+ 11056 4952
+ 10131 17261
+ 17146 10942
+ 5095 17263
= 17264 10175
+ 17146 1
+ 1 17146
= 17266 17267
spec 15 11056 1704
spec 17268 4952 17269
refl 17262
law 17271
subst 17265 17261 17130 17270 17272
+ 17146 10175
+ 5095 17266
= 17274 17275
* 235 773
+ 17277 8
+ 17277 1
+ 5 17279
= 17278 17280
all 17281
spec 34 11056 1704
spec 17282 10131 17283
spec 17276 4952 17284
subst 17260 17262 17131 17273 17285
refl 17256
law 17287
subst 17259 17255 17131 17286 17288
+ 17146 10960
+ 5100 17266
= 17290 17291
spec 17282 64 17283
spec 17292 17248 17293
subst 17254 17256 17132 17289 17294
* 729 1
+ 4952 17296
+ 11056 17297
+ 17146 17120
= 17299 17266
= 17120 1
+ 64 10131
+ 4952 17302
+ 5100 5095
+ 10942 17304
= 17305 1
+ 4952 10131
+ 64 17307
+ 10942 5095
+ 5100 17309
= 17310 10960
spec 13151 10131 13152
refl 17308
law 17313
subst 17311 17307 17248 17312 17314
+ 10942 10960
= 17316 17164
spec 13330 64 13331
spec 17317 10131 17318
subst 17306 17308 17249 17315 17319
= 17120 12299
= 17119 1
* 17137 1
* 17139 5
= 17324 1
+ 59 1147
+ 69 1763
= 17327 1
+ 64 1147
+ 5100 1763
= 17330 10960
refl 17329
law 17332
subst 17331 1147 10131 10778 17333
= 17327 6165
refl 17326
law 17336
subst 17335 59 64 12359 17337
subst 17328 17329 17302 17334 17338
spec 17223 1 17229
subst 17325 17326 17302 17339 17340
= 17119 64
refl 17296
law 17343
subst 17342 729 17137 17241 17344
subst 17322 17323 17302 17341 17345
refl 17297
law 17347
subst 17321 17296 17302 17346 17348
subst 17301 17303 17249 17320 17349
refl 17298
law 17351
subst 17300 17297 17249 17350 17352
+ 1 17120
= 17121 17354
+ 17095 17297
refl 17356
law 17357
subst 17355 17095 11056 17186 17358
subst 17129 17298 17250 17353 17359
subst 17129 17250 17132 17295 17360
subst 17129 17132 17133 17247 17361
subst 17123 123 17 17128 17362
subst 17113 729 137 17118 17363
mp 17109 17110 17364
intro 17365
mp 17106 1704 17366
intro 17367
gen 17368
mp 126 1704 17369
intro 17370
dne 17371
mp 17100 1704 17372
intro 17373
gen 17374
mp 141 1704 17375
intro 17376
dne 17377
intro 17378
intro 17379
gen 17380
gen 17381
gen 17382
gen 17383
mp 168 17094 17384
intro 17385
+ 235 122
+ 17387 1
= 17388 143
imp 17389 89
all 17390
imp 17391 89
+ 766 137
+ 17393 1
= 17394 17387
imp 17395 89
all 17396
imp 17397 89
+ 17387 8
= 17399 143
spec 17396 8 1704
+ 17393 18
= 17402 3095
+ 10090 1
= 17402 17404
= 17402 1
+ 5 2665
+ 1 17407
+ 729 123
+ 10090 5749
= 1 17410
= 17410 1
+ 17137 3095
+ 17139 17059
= 17414 1
+ 1 2665
+ 5 17416
spec 32 2665 10563
+ 235 3095
+ 5 17419
+ 766 17059
+ 17 17421
= 17422 25
= 17421 1
+ 1 17387
+ 5 17393
= 17426 8
spec 5469 122 5470
refl 17425
law 17429
subst 17427 17387 2665 17428 17430
+ 773 8
+ 5 5598
= 17432 17433
all 17434
spec 34 235 1704
spec 17435 1 17436
spec 5355 122 17437
subst 17424 17425 17416 17431 17438
refl 17420
law 17440
subst 17423 17419 17416 17439 17441
+ 17139 1
+ 17 5353
= 17443 17444
spec 10205 235 10206
spec 17445 3095 17446
subst 17415 17420 17417 17442 17447
subst 17415 17417 17408 17418 17448
+ 17137 123
+ 17139 5749
= 17451 17443
refl 17450
law 17453
subst 17452 123 3095 16707 17454
+ 1 5749
= 17410 17456
refl 17409
law 17458
subst 17457 729 17137 17241 17459
subst 17412 17450 17413 17455 17460
subst 17412 17413 17408 17449 17461
subst 17411 17409 17408 17462 17459
+ 2665 13
+ 137 766
+ 17465 5829
= 17466 1
+ 1 17137
+ 122 17468
+ 5 17139
+ 137 17470
= 17471 1
+ 122 17137
+ 1 17473
+ 137 17139
+ 5 17475
= 17476 8
+ 137 25
= 17478 17046
spec 10703 5 10704
spec 17479 235 17480
refl 17474
law 17482
subst 17477 17473 17407 17481 17483
spec 10713 17137 10714
subst 17472 17474 17408 17484 17485
+ 235 13
+ 122 17487
+ 766 5829
+ 137 17489
= 17490 138
= 17489 1
+ 1 729
+ 5 10090
= 17494 8
refl 17493
law 17496
subst 17495 729 17137 17241 17497
spec 5355 5 17437
subst 17492 17493 17468 17498 17499
refl 17488
law 17501
subst 17491 17487 17468 17500 17502
+ 17465 1
+ 137 5353
= 17504 17505
= 5913 10700
all 17507
spec 23 122 1704
spec 17508 235 17509
spec 17506 13 17510
subst 17467 17488 17469 17503 17511
subst 17467 17469 17408 17486 17512
+ 2665 8
+ 17465 18
= 17515 17504
refl 17514
law 17517
subst 17516 8 13 5865 17518
+ 1 18
= 17402 17520
refl 17399
law 17522
subst 17521 17387 2665 17428 17523
subst 17406 17514 17464 17519 17524
subst 17406 17464 17408 17513 17525
subst 17406 17408 17409 17463 17526
subst 17405 123 17 17128 17527
subst 17403 729 137 17118 17528
mp 17400 17401 17529
intro 17530
mp 17398 1704 17531
intro 17532
gen 17533
mp 126 1704 17534
intro 17535
dne 17536
mp 17392 1704 17537
intro 17538
gen 17539
mp 141 1704 17540
intro 17541
dne 17542
intro 17543
intro 17544
gen 17545
gen 17546
gen 17547
gen 17548
mp 155 17386 17549
intro 17550
= 10711 17
spec 15848 8 1704
+ 235 18
= 17554 1
= 17554 13
= 1 8390
subst 17557 5749 122 1704 8523
subst 3097 122 5749 17558 3336
+ 1 17059
+ 8390 5
= 1 17561
= 17561 1
+ 8705 5
= 17564 1
+ 5 4945
spec 32 137 10563
+ 17 729
= 17568 25
spec 5087 1 5088
refl 10712
law 17571
subst 17569 138 4945 17570 17572
+ 8705 1
+ 17 5085
= 17574 17575
spec 10205 137 10206
spec 17576 1 17577
subst 17565 10712 17566 17573 17578
subst 17565 17566 17560 17567 17579
= 17561 13
spec 5087 5 5088
refl 5902
law 17583
subst 17581 5749 17059 17582 17584
subst 17563 17068 17560 17580 17585
subst 17562 5902 17560 17586 17584
+ 137 13
+ 235 5829
= 17589 1
+ 5 8390
= 17591 8
refl 17456
law 17593
subst 17592 5749 17059 17582 17594
spec 5356 1 5357
spec 10702 5 17596
subst 17590 17456 17560 17595 17597
= 17554 5085
refl 10711
law 17600
subst 17599 8 13 5865 17601
subst 17555 17588 17560 17598 17602
subst 17555 17560 5902 17587 17603
subst 17556 5749 122 17559 17604
subst 17555 123 17 17128 17605
mp 17552 17553 17606
intro 17607
mp 15850 1704 17608
intro 17609
gen 17610
mp 126 1704 17611
intro 17612
dne 17613
mp 9769 1704 17614
intro 17615
gen 17616
mp 126 1704 17617
intro 17618
dne 17619
intro 17620
intro 17621
gen 17622
gen 17623
gen 17624
mp 136 17551 17625
intro 17626
= 1810 1
spec 116 0 1704
= 12864 1
subst 17630 5 1 1704 1812
mp 17628 17629 17631
intro 17632
intro 17633
gen 17634
gen 17635
mp 121 17627 17636
intro 17637
= 12887 203
spec 110 51 1704
= 1 6
subst 17641 203 351 12906 16860
subst 12891 351 203 17642 12889
mp 17639 17640 17643
intro 17644
gen 17645
mp 113 17638 17646
intro 17647
spec 105 1 1704
spec 3 1 1704
mp 3 17649 17650
intro 17651
gen 17652
mp 108 17648 17653
intro 17654
= 12892 1
spec 100 0 1704
mp 17656 17657 12896
intro 17658
gen 17659
mp 103 17655 17660
intro 17661
* 1 0
= 17663 0
spec 95 0 1704
mul0 1
law 17666
mp 17664 17665 17667
intro 17668
gen 17669
mp 98 17662 17670
intro 17671
spec 90 1 1704
mp 56 17673 10850
intro 17674
gen 17675
mp 93 17672 17676
intro 17677
* 69 203
* 5 203
* 17 17680
= 17679 17681
imp 84 17682
all 17683
* 59 0
* 5 17663
= 17685 17686
ind 84
* 69 0
= 17689 1
* 5 0
= 1799 70
= 1 17691
refl 17663
law 17694
subst 17693 17663 0 17667 17695
refl 17691
law 17697
subst 17692 0 17663 17696 17698
= 1 1799
mul0 5
law 17701
subst 17700 17691 0 17702 17698
subst 14411 17691 17686 17699 17703
mul0 59
law 17705
subst 17690 0 17686 17704 17706
mp 17687 17688 17707
* 622 6
= 17709 1
+ 82 69
* 622 5
+ 17712 622
= 17713 1
+ 83 69
+ 13571 622
= 17716 1
+ 59 5
* 17 17718
+ 69 17
* 122 17720
= 17721 577
* 17 6
= 1 17723
mulS 5 1
law 17725
refl 17680
law 17727
subst 17724 17680 17718 17726 17728
refl 17719
law 17730
subst 17722 17718 17680 17729 17731
= 1 17721
+ 69 1
* 122 17734
+ 13571 577
= 17735 17736
spec 11141 59 11142
spec 17737 5 17738
subst 17733 17719 17715 17739 17731
subst 17717 17719 17681 17732 17740
= 17713 12647
refl 17711
law 17743
subst 17742 82 83 1704 17744
subst 17714 17715 17681 17741 17745
mulS 69 1
law 17747
subst 17710 17711 17681 17746 17748
intro 17749
gen 17750
mp 17684 17708 17751
gen 17752
gen 17753
mp 87 17678 17754
intro 17755
* 3089 5
= 17757 1
* 1 18
* 5 3089
= 17760 1
+ 4842 64
+ 4952 5100
= 17763 1
+ 70 64
+ 158 5100
= 17766 15736
spec 66 1 1704
spec 65 5 17768
refl 17765
law 17770
subst 17767 64 59 17769 17771
+ 1 5100
= 17763 17773
spec 65 17 17768
refl 17762
law 17776
subst 17774 4842 70 17775 17777
subst 17764 17765 77 17772 17778
* 5 123
+ 4952 59
= 17780 17781
spec 73 17 10350
spec 17782 5 17783
subst 17761 17762 77 17779 17784
* 3089 1
* 1 3089
= 17786 17787
spec 66 18 1704
spec 17788 1 17789
subst 17758 17759 77 17785 17790
gen 17791
gen 17792
gen 17793
mp 81 17756 17794
intro 17795
* 17 16884
* 17 203
+ 69 17798
= 17797 17799
imp 72 17800
all 17801
* 5 12892
+ 59 17691
= 17803 17804
ind 72
* 17 1810
= 17807 1
= 69 1
+ 59 0
+ 69 0
= 17811 17734
refl 17810
law 17813
subst 17812 0 17691 17703 17814
= 1 17811
add0 59
law 17817
subst 17816 17810 59 17818 17814
subst 17809 17810 17804 17815 17819
= 17807 70
refl 17803
law 17822
subst 17821 12892 1 12896 17823
subst 17808 59 17804 17820 17824
mp 17805 17806 17825
* 122 16898
= 17827 1
* 17 9
* 122 405
= 17830 1
+ 68 17
* 122 18
+ 17833 122
= 17834 1
+ 71 17
+ 622 158
+ 17837 122
= 17838 1
+ 70 17
+ 69 17840
+ 158 122
+ 622 17842
+ 622 1
= 17843 17844
* 122 6
= 1 17846
mulS 17 1
law 17848
refl 17798
law 17850
subst 17847 17798 17840 17849 17851
refl 17841
law 17853
subst 17845 17840 17798 17852 17854
+ 17837 1
+ 622 15736
= 17856 17857
+ 10915 5
+ 17859 1
+ 10915 8
= 17860 17861
all 17862
spec 23 69 1704
spec 17863 70 17864
spec 17858 17 17865
subst 17839 17841 17799 17855 17866
= 17834 3095
refl 17832
law 17869
subst 17868 68 71 1704 17870
subst 17835 17836 17799 17867 17871
mulS 17 8
law 17873
subst 17831 17832 17799 17872 17874
= 17827 577
addS 5 1
law 17877
refl 17797
law 17879
subst 17876 16884 9 17878 17880
subst 17828 17829 17799 17875 17881
intro 17882
gen 17883
mp 17802 17826 17884
gen 17885
gen 17886
mp 75 17796 17887
intro 17888
= 17680 14839
imp 65 17890
all 17891
= 17663 48
ind 65
= 17691 1
subst 15721 48 0 15719 15723
subst 17895 0 48 17896 17667
mp 17893 17894 17897
= 17723 1
= 17720 1
+ 64 5
* 6 17
= 1 17902
spec 62 1 1704
spec 61 5 17904
refl 14839
law 17906
subst 17903 14839 17901 17905 17907
= 17720 42
refl 17718
law 17910
subst 17909 59 64 1704 17911
subst 17900 17901 14839 17908 17912
subst 17899 17718 14839 17913 17726
intro 17914
gen 17915
mp 17892 17898 17916
gen 17917
mp 67 17889 17918
intro 17919
* 6 203
+ 17680 203
= 17921 17922
imp 61 17923
all 17924
+ 17663 0
= 14979 17926
ind 61
= 14983 1
+ 17691 0
= 1 17930
add0 17663
law 17932
refl 17926
law 17934
subst 17931 17926 17663 17933 17935
subst 14411 17663 17926 17936 17696
subst 17929 0 17926 17937 14987
mp 17927 17928 17938
* 178 6
= 17940 1
+ 13115 178
= 17942 1
+ 60 6
+ 69 5
+ 17945 178
= 17946 1
+ 60 5
s 17948
+ 17945 17
s 17950
= 17951 1
+ 17718 1
s 17953
+ 17720 5
s 17955
= 17956 1
+ 17718 203
+ 17720 6
= 17959 16886
refl 17958
law 17961
subst 17960 17718 17680 17729 17962
= 1 17959
addS 17718 1
law 17965
subst 17964 17958 17954 17966 17962
subst 17957 17958 17922 17963 17967
= 17951 203
+ 17945 1
+ 17734 5
= 17970 17971
+ 712 1
+ 17844 5
= 17973 17974
all 17975
spec 29 59 1704
spec 17976 1 17977
spec 17972 5 17978
refl 17949
law 17980
subst 17969 17948 17953 17979 17981
subst 17952 17954 17922 17968 17982
addS 60 5
law 17984
subst 17947 17949 17922 17983 17985
= 17942 16890
subst 17987 58 60 1704 15108
subst 17943 17944 17922 17986 17988
mulS 6 1
law 17990
subst 17941 15106 17922 17989 17991
intro 17992
gen 17993
mp 17925 17939 17994
gen 17995
mp 63 17920 17996
intro 17997
* 51 203
= 17999 203
imp 56 18000
all 18001
* 51 0
= 18003 0
ind 56
mul0 51
law 18006
mp 18004 18005 18007
* 51 6
= 18009 1
+ 55 51
+ 352 51
= 18012 1
+ 55 0
s 18014
+ 352 0
s 18016
= 18017 1
s 55
= 353 203
refl 18019
law 18021
subst 18020 55 1 1704 18022
= 18017 203
add0 55
law 18025
refl 18015
law 18027
subst 18024 18014 55 18026 18028
subst 18018 18019 203 18023 18029
addS 55 0
law 18031
subst 18013 18015 203 18030 18032
mulS 51 1
law 18034
subst 18010 18011 203 18033 18035
intro 18036
gen 18037
mp 18002 18008 18038
mp 57 17998 18039
intro 18040
= 10297 1
+ 17663 1
+ 17691 5
= 18044 1
= 18044 13
refl 18043
law 18047
subst 18046 17663 0 17667 18048
subst 18045 2 1 17650 18049
mulS 1 0
law 18051
subst 18042 18043 1 18050 18052
gen 18053
mp 54 18041 18054
intro 18055
* 0 203
= 18057 0
imp 49 18058
all 18059
* 0 0
= 18061 0
ind 49
mul0 0
law 18064
mp 18062 18063 18065
* 0 6
= 18067 1
+ 48 0
+ 15720 0
= 18070 1
add0 48
law 18072
subst 18071 48 0 1704 18073
mulS 0 1
law 18075
subst 18068 18069 0 18074 18076
intro 18077
gen 18078
mp 18060 18066 18079
mp 50 18056 18080
intro 18081
= 123 25
imp 18083 2899
= 138 8
= 137 5
imp 18085 18086
all 18087
spec 40 17 1704
spec 18088 5 18089
spec 18084 1 18090
= 145 1
spec 14 5 12888
subst 1805 13 8 18093 1704
subst 18092 42 8 18094 5400
mp 36 18091 18095
intro 18096
gen 18097
gen 18098
gen 18099
mp 47 18082 18100
intro 18101
+ 17 203
= 18103 16884
imp 18104 37
imp 38 18105
all 18106
= 1810 12892
imp 18108 114
ind 38
subst 17630 12892 1 12896 1704
subst 2843 1810 1 18111 16903
intro 18112
mp 18109 18110 18113
= 16941 9
inj 25 8
law 18116
+ 122 6
= 18118 1
subst 18119 16884 9 17878 1704
= 1 18118
addS 17 1
law 18122
refl 18103
law 18124
subst 18121 18103 16941 18123 18125
subst 16943 18103 9 18120 18126
mp 18115 18117 18127
mp 36 1704 18128
intro 18129
intro 18130
gen 18131
mp 18107 18114 18132
gen 18133
gen 18134
mp 41 18102 18135
intro 18136
+ 122 18
= 18138 1
+ 3089 5
= 18140 1
+ 5829 1
+ 5966 1
= 18143 10987
spec 10205 17 10206
spec 18144 1 18145
= 18140 13
spec 5398 5 5399
refl 19
law 18149
subst 18147 18 5829 18148 18150
subst 18141 18142 31 18146 18151
= 1 18140
+ 3089 1
= 18154 10986
spec 11010 5 11011
spec 18155 1 18156
subst 18153 19 20 18157 18150
subst 18139 19 31 18152 18158
gen 18159
gen 18160
gen 18161
mp 35 18137 18162
intro 18163
+ 17 13
+ 145 17
= 1 18166
spec 11010 1 11011
spec 10204 5 18168
refl 26
law 18170
subst 18167 26 18165 18169 18171
= 18138 123
refl 20
law 18174
subst 18173 8 13 5865 18175
subst 18139 18165 26 18172 18176
subst 18141 20 26 18177 18157
gen 18178
gen 18179
gen 18180
mp 30 18164 18181
intro 18182
+ 18 203
+ 17 16884
= 18184 18185
imp 21 18186
all 18187
+ 8 0
+ 5 12892
= 18189 18190
ind 21
+ 18 0
= 18193 1
= 18 25
= 1 1810
refl 12892
law 18197
subst 18196 12892 1 12896 18198
subst 18195 1 12892 18199 3411
add0 8
law 18201
subst 18194 8 18190 18200 18202
mp 18191 18192 18203
+ 3089 6
= 18205 1
s 19
s 18140
= 18208 1
s 20
s 18138
= 18211 1
+ 17 9
+ 122 405
= 18214 123
= 1 16898
subst 18216 16884 9 17878 16914
refl 18213
law 18218
subst 18215 9 16884 18217 18219
= 1 18214
addS 17 8
law 18222
subst 18221 18213 18210 18223 18219
subst 18212 18213 18185 18220 18224
= 18208 203
refl 18207
law 18227
subst 18226 19 20 1704 18228
subst 18209 18210 18185 18225 18229
addS 18 1
law 18231
subst 18206 18207 18185 18230 18232
intro 18233
gen 18234
mp 18188 18204 18235
gen 18236
gen 18237
mp 24 18183 18238
intro 18239
= 16884 12833
imp 14 18241
all 18242
= 12892 2
ind 14
= 1 5903
refl 2
law 18247
subst 18246 2 1 17650 18248
subst 17628 1 2 18249 12896
mp 18244 18245 18250
= 405 1
s 13
= 1 12836
spec 11 1 1704
spec 10 5 18255
subst 18254 12833 18253 18256 12908
= 405 203
refl 9
law 18259
subst 18258 8 13 1704 18260
subst 18252 18253 12833 18257 18261
subst 16899 9 12833 18262 17878
intro 18263
gen 18264
mp 18243 18251 18265
gen 18266
mp 16 18240 18267
intro 18268
+ 6 203
s 16884
= 18270 18271
imp 10 18272
all 18273
+ 203 0
= 18275 12893
ind 10
+ 6 0
= 18278 1
subst 16837 1 12892 18199 16860
add0 203
law 18281
subst 18279 203 12893 18280 18282
mp 18276 18277 18283
+ 178 6
= 18285 1
s 7
s 12839
= 18288 1
s 9
s 405
= 18291 203
refl 18290
law 18293
subst 18292 9 16884 18217 18294
= 18288 203
refl 18287
law 18297
subst 18296 7 9 1704 18298
subst 18289 18290 18271 18295 18299
addS 6 1
law 18301
subst 18286 18287 18271 18300 18302
intro 18303
gen 18304
mp 18274 18284 18305
gen 18306
mp 12 18269 18307
intro 18308
+ 0 203
= 18310 203
imp 3 18311
all 18312
+ 0 0
= 18314 0
ind 3
add0 0
law 18317
mp 18315 18316 18318
+ 0 6
= 18320 1
s 2
s 5903
= 18323 203
refl 18322
law 18325
subst 18324 2 1 1704 18326
addS 0 1
law 18328
subst 18321 18322 203 18327 18329
intro 18330
gen 18331
mp 18313 18319 18332
mp 4 18309 18333"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 4 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 3 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 5 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n0))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2))))))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))))))) :=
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
