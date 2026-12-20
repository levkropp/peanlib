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
* 22 43
s 183
= 42 184
imp 185 8
all 186
imp 187 8
imp 188 104
all 189
all 190
all 191
* 50 50
* 39 39
+ 193 194
s 195
+ 196 2
* 22 57
s 198
s 199
* 200 4
s 201
= 197 202
imp 203 8
all 204
imp 205 8
* 2 202
+ 207 195
= 12 208
imp 209 8
all 210
imp 211 8
imp 212 8
imp 206 213
imp 214 8
imp 215 8
imp 192 216
imp 217 8
imp 218 8
imp 38 219
imp 220 8
imp 221 8
imp 21 222
imp 223 8
imp 224 8
all 225
imp 226 8
imp 227 8
all 228
imp 229 8
s 184
= 42 231
imp 232 8
all 233
imp 234 8
imp 235 104
all 236
all 237
all 238
* 50 39
+ 50 39
* 39 241
+ 240 242
s 243
+ 244 2
s 200
* 246 4
s 247
= 245 248
imp 249 8
all 250
imp 251 8
* 2 248
+ 253 243
= 12 254
imp 255 8
all 256
imp 257 8
imp 258 8
imp 252 259
imp 260 8
imp 261 8
imp 239 262
imp 263 8
imp 264 8
imp 38 265
imp 266 8
imp 267 8
imp 21 268
imp 269 8
imp 270 8
all 271
imp 272 8
imp 273 8
all 274
imp 275 8
imp 276 8
imp 230 277
imp 278 8
imp 182 279
imp 141 280
all 281
all 282
all 283"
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
all 1573
imp 1264 1574
imp 1195 1575
all 1576
all 1577
all 1578
* 357 834
s 1580
s 1581
= 375 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 414
all 1587
all 1588
all 1589
* 127 112
* 112 1274
+ 1591 1592
s 1593
+ 1594 1
* 357 225
s 1596
s 1597
s 1598
* 1599 5
s 1600
= 1595 1601
imp 1602 89
all 1603
imp 1604 89
* 1 1601
+ 1606 1593
= 17 1607
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 1605 1612
imp 1613 89
imp 1614 89
imp 1590 1615
imp 1616 89
imp 1617 89
imp 373 1618
imp 1619 89
imp 1620 89
imp 356 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
= 375 1581
imp 1630 89
all 1631
imp 1632 89
imp 1633 414
all 1634
all 1635
all 1636
* 127 127
* 112 112
+ 1638 1639
s 1640
+ 1641 1
* 1598 5
s 1643
= 1642 1644
imp 1645 89
all 1646
imp 1647 89
* 1 1644
+ 1649 1640
= 17 1650
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
imp 1648 1655
imp 1656 89
imp 1657 89
imp 1637 1658
imp 1659 89
imp 1660 89
imp 373 1661
imp 1662 89
imp 1663 89
imp 356 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
hyp
= 375 731
imp 1674 89
all 1675
imp 1676 89
imp 1677 414
all 1678
all 1679
all 1680
* 225 225
+ 1682 1638
s 1683
+ 1684 1
* 246 5
s 1686
= 1685 1687
imp 1688 89
all 1689
imp 1690 89
* 1 1687
+ 1692 1683
= 17 1693
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1691 1698
imp 1699 89
imp 1700 89
imp 1681 1701
imp 1702 89
imp 1703 89
imp 373 1704
imp 1705 89
imp 1706 89
imp 356 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
+ 17 17
s 1716
* 357 17
s 1718
+ 112 112
s 1720
= 1721 1
+ 51 1716
* 357 112
s 1724
= 1 1725
= 1725 1
+ 1716 51
+ 1720 51
= 1729 1
+ 51 17
+ 17 1731
+ 112 341
+ 51 113
= 1733 1734
+ 127 8
+ 5 128
= 1736 1737
all 1738
spec 34 17 1673
spec 1739 51 1740
spec 1735 17 1741
+ 17 51
+ 17 1743
+ 112 51
+ 112 1745
= 1746 113
+ 1 112
= 113 1748
spec 15 17 1673
spec 1749 51 1750
refl 1744
law 1752
subst 1747 1743 1731 1751 1753
+ 1720 1
+ 112 113
= 1755 1756
+ 127 5
+ 1758 1
= 1759 1736
all 1760
spec 23 17 1673
spec 1761 17 1762
spec 1757 51 1763
subst 1730 1744 1732 1754 1764
subst 1730 1732 1723 1742 1765
= 1 1729
+ 1716 0
s 1768
+ 1720 0
s 1770
= 1771 193
add0 1716
law 1773
refl 1769
law 1775
subst 1772 1768 1716 1774 1776
addS 1716 0
law 1778
subst 1730 1769 1717 1777 1779
refl 1728
law 1781
subst 1767 1728 1717 1780 1782
= 1725 193
= 1724 1
+ 51 51
* 1786 17
* 1786 112
= 1788 1
* 51 17
+ 1790 1790
* 51 112
+ 1792 1792
= 1793 1
+ 17 1790
+ 112 1792
= 1796 113
spec 56 17 1673
refl 1795
law 1799
subst 1797 1790 17 1798 1800
+ 1 1792
= 1793 1802
refl 1791
law 1804
subst 1803 1790 17 1798 1805
subst 1794 1795 1716 1801 1806
* 1786 1
+ 55 55
= 1808 1809
+ 51 5
* 1811 1
+ 55 59
= 1812 1813
all 1814
spec 80 51 1673
spec 1815 51 1816
spec 1810 17 1817
subst 1789 1791 1716 1807 1818
* 1 112
= 1724 1820
= 1 1786
= 1786 1
+ 51 0
s 1824
= 1825 193
add0 51
law 1827
refl 1825
law 1829
subst 1826 1824 51 1828 1830
addS 51 0
law 1832
subst 1823 1825 357 1831 1833
refl 1786
law 1835
subst 1822 1786 357 1834 1836
refl 1718
law 1838
subst 1821 357 1786 1837 1839
subst 1785 1787 1716 1819 1840
refl 1719
law 1842
subst 1784 1718 1716 1841 1843
subst 1727 1717 1728 1783 1844
subst 1727 1728 1723 1766 1845
subst 1726 1719 1723 1846 1843
subst 1722 1728 1723 1766 1783
subst 1722 1723 1719 1847 1848
+ 834 834
s 1850
= 375 1851
imp 1852 89
all 1853
imp 1854 89
imp 1855 414
all 1856
all 1857
all 1858
+ 225 225
s 1860
s 1861
* 1862 5
s 1863
= 1642 1864
imp 1865 89
all 1866
imp 1867 89
* 1 1864
+ 1869 1640
= 17 1870
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 1868 1875
imp 1876 89
imp 1877 89
imp 1859 1878
imp 1879 89
imp 1880 89
imp 373 1881
imp 1882 89
imp 1883 89
imp 356 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
s 1851
= 375 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 414
all 1898
all 1899
all 1900
s 1862
* 1902 5
s 1903
= 1595 1904
imp 1905 89
all 1906
imp 1907 89
* 1 1904
+ 1909 1593
= 17 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1908 1915
imp 1916 89
imp 1917 89
imp 1901 1918
imp 1919 89
imp 1920 89
imp 373 1921
imp 1922 89
imp 1923 89
imp 356 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1892 1933
+ 867 867
s 1935
= 375 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 414
all 1941
all 1942
all 1943
+ 1682 1591
s 1945
+ 1946 1
+ 731 731
s 1948
s 1949
* 1950 5
s 1951
= 1947 1952
imp 1953 89
all 1954
imp 1955 89
* 1 1952
+ 1957 1945
= 17 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1956 1963
imp 1964 89
imp 1965 89
imp 1944 1966
imp 1967 89
imp 1968 89
imp 373 1969
imp 1970 89
imp 1971 89
imp 356 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
s 1936
= 375 1981
imp 1982 89
all 1983
imp 1984 89
imp 1985 414
all 1986
all 1987
all 1988
* 225 112
+ 225 112
* 127 1991
+ 1990 1992
s 1993
+ 1994 1
s 1950
* 1996 5
s 1997
= 1995 1998
imp 1999 89
all 2000
imp 2001 89
* 1 1998
+ 2003 1993
= 17 2004
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
imp 2002 2009
imp 2010 89
imp 2011 89
imp 1989 2012
imp 2013 89
imp 2014 89
imp 373 2015
imp 2016 89
imp 2017 89
imp 356 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 1980 2027
imp 2028 89
imp 1152 2029
imp 1397 2030
v n10
= 375 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 414
all 2037
all 2038
all 2039
* 902 5
s 2041
= 224 2042
imp 2043 89
all 2044
imp 2045 89
* 1 2042
+ 2047 127
= 17 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2046 2053
imp 2054 89
imp 2055 89
imp 2040 2056
imp 2057 89
imp 2058 89
imp 373 2059
imp 2060 89
imp 2061 89
imp 356 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
s 2032
= 375 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 414
all 2076
all 2077
all 2078
* 1034 5
s 2080
= 419 2081
imp 2082 89
all 2083
imp 2084 89
* 1 2081
+ 2086 112
= 17 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2085 2092
imp 2093 89
imp 2094 89
imp 2079 2095
imp 2096 89
imp 2097 89
imp 373 2098
imp 2099 89
imp 2100 89
imp 356 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
+ 2032 2032
s 2110
= 375 2111
imp 2112 89
all 2113
imp 2114 89
imp 2115 414
all 2116
all 2117
all 2118
* 731 127
+ 2120 1990
s 2121
+ 2122 1
+ 738 738
s 2124
s 2125
* 2126 5
s 2127
= 2123 2128
imp 2129 89
all 2130
imp 2131 89
* 1 2128
+ 2133 2121
= 17 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 2132 2139
imp 2140 89
imp 2141 89
imp 2119 2142
imp 2143 89
imp 2144 89
imp 373 2145
imp 2146 89
imp 2147 89
imp 356 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
s 2111
= 375 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 414
all 2162
all 2163
all 2164
* 225 1274
+ 1485 2166
s 2167
+ 2168 1
s 2126
* 2170 5
s 2171
= 2169 2172
imp 2173 89
all 2174
imp 2175 89
* 1 2172
+ 2177 2167
= 17 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 2176 2183
imp 2184 89
imp 2185 89
imp 2165 2186
imp 2187 89
imp 2188 89
imp 373 2189
imp 2190 89
imp 2191 89
imp 356 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 2156 2201
imp 2202 89
imp 2109 2203
imp 2070 2204
all 2205
v n12
+ 2207 834
s 2208
= 375 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 414
all 2214
all 2215
all 2216
* 834 127
+ 2218 1485
s 2219
+ 2220 1
+ 867 225
s 2222
s 2223
* 2224 5
s 2225
= 2221 2226
imp 2227 89
all 2228
imp 2229 89
* 1 2226
+ 2231 2219
= 17 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 2230 2237
imp 2238 89
imp 2239 89
imp 2217 2240
imp 2241 89
imp 2242 89
imp 373 2243
imp 2244 89
imp 2245 89
imp 356 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
s 2209
= 375 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 414
all 2260
all 2261
all 2262
* 834 112
+ 2264 1532
s 2265
+ 2266 1
s 2224
* 2268 5
s 2269
= 2267 2270
imp 2271 89
all 2272
imp 2273 89
* 1 2270
+ 2275 2265
= 17 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 2274 2281
imp 2282 89
imp 2283 89
imp 2263 2284
imp 2285 89
imp 2286 89
imp 373 2287
imp 2288 89
imp 2289 89
imp 356 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 2254 2299
imp 2300 89
imp 1264 2301
imp 1195 2302
all 2303
all 2304
all 2305
imp 1152 2306
imp 1397 2307
v n13
+ 2309 834
s 2310
= 375 2311
imp 2312 89
all 2313
imp 2314 89
imp 2315 414
all 2316
all 2317
all 2318
+ 2032 225
s 2320
s 2321
* 2322 5
s 2323
= 1488 2324
imp 2325 89
all 2326
imp 2327 89
* 1 2324
+ 2329 1486
= 17 2330
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 2328 2335
imp 2336 89
imp 2337 89
imp 2319 2338
imp 2339 89
imp 2340 89
imp 373 2341
imp 2342 89
imp 2343 89
imp 356 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
s 2311
= 375 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 414
all 2358
all 2359
all 2360
s 2322
* 2362 5
s 2363
= 1535 2364
imp 2365 89
all 2366
imp 2367 89
* 1 2364
+ 2369 1533
= 17 2370
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
imp 2368 2375
imp 2376 89
imp 2377 89
imp 2361 2378
imp 2379 89
imp 2380 89
imp 373 2381
imp 2382 89
imp 2383 89
imp 356 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2352 2393
imp 2394 89
imp 1264 2395
imp 1195 2396
all 2397
all 2398
all 2399
imp 2109 2400
imp 2070 2401
all 2402
spec 1578 17 1673
spec 2403 5 2404
spec 2308 1 2405
mp 1195 2406 1673
mp 1264 2407 1673
spec 1573 17 2408
spec 2206 5 2409
spec 2031 1 2410
mp 1195 2411 1673
mp 1264 2412 1673
mp 1892 1673 1673
intro 2414
intro 2415
mp 1934 2413 2416
intro 2417
dne 2418
subst 1715 1717 1719 1849 2419
mp 1672 1673 2420
* 225 127
+ 225 127
* 127 2423
+ 2422 2424
s 2425
+ 2426 1
= 2427 1687
imp 2428 89
all 2429
imp 2430 89
+ 1692 2425
= 17 2432
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 2431 2437
imp 2438 89
imp 2439 89
imp 1681 2440
imp 2441 89
imp 2442 89
imp 373 2443
imp 2444 89
imp 2445 89
imp 356 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
s 1717
s 1719
s 1721
= 2457 1
+ 51 1723
s 1725
= 1 2460
= 2460 1
+ 1723 51
+ 51 1720
+ 2464 51
= 2465 1
+ 51 1728
+ 51 1729
= 2468 341
refl 2467
law 2470
subst 2469 1728 1723 1766 2471
+ 2464 1
+ 51 1755
= 2473 2474
+ 1811 1
+ 51 8
= 2476 2477
all 2478
spec 23 51 1673
spec 2479 1716 2480
spec 2475 51 2481
subst 2466 2467 2459 2472 2482
s 1723
= 1 2465
+ 1723 0
s 2486
+ 2464 0
s 2488
= 2489 193
add0 1723
law 2491
refl 2487
law 2493
subst 2490 2486 1723 2492 2494
addS 1723 0
law 2496
subst 2466 2487 2484 2495 2497
refl 2463
law 2499
subst 2485 2463 2484 2498 2500
= 2460 193
refl 2456
law 2503
subst 2502 1719 1723 1846 2504
subst 2462 2484 2463 2501 2505
subst 2462 2463 2459 2483 2506
subst 2461 2456 2459 2507 2504
= 2457 193
refl 2455
law 2510
subst 2509 1717 1723 1848 2511
subst 2458 2484 2463 2501 2512
subst 2458 2463 2459 2483 2513
subst 2458 2459 2456 2508 2514
mp 1932 1673 1673
intro 2516
intro 2517
mp 1934 2413 2518
intro 2519
dne 2520
subst 2454 2455 2456 2515 2521
mp 1629 2421 2522
intro 2523
intro 2524
intro 2525
gen 2526
gen 2527
gen 2528
intro 2529
= 419 996
imp 2531 89
all 2532
imp 2533 89
+ 1001 112
= 17 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2534 2540
imp 2541 89
imp 2542 89
imp 989 2543
imp 2544 89
imp 2545 89
imp 373 2546
imp 2547 89
imp 2548 89
imp 356 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
+ 1473 980
s 2558
= 375 2559
imp 2560 89
all 2561
imp 2562 89
imp 2563 414
all 2564
all 2565
all 2566
+ 834 226
s 2568
s 2569
* 2570 5
s 2571
= 1488 2572
imp 2573 89
all 2574
imp 2575 89
* 1 2572
+ 2577 1486
= 17 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 2576 2583
imp 2584 89
imp 2585 89
imp 2567 2586
imp 2587 89
imp 2588 89
imp 373 2589
imp 2590 89
imp 2591 89
imp 356 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
s 2559
= 375 2601
imp 2602 89
all 2603
imp 2604 89
imp 2605 414
all 2606
all 2607
all 2608
s 2570
* 2610 5
s 2611
= 1535 2612
imp 2613 89
all 2614
imp 2615 89
* 1 2612
+ 2617 1533
= 17 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2616 2623
imp 2624 89
imp 2625 89
imp 2609 2626
imp 2627 89
imp 2628 89
imp 373 2629
imp 2630 89
imp 2631 89
imp 356 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 2600 2641
imp 2642 89
imp 2557 2643
imp 1237 2644
all 2645
all 2646
imp 1573 2647
all 2648
= 224 343
imp 2650 89
all 2651
imp 2652 89
+ 348 127
= 17 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2653 2659
imp 2660 89
imp 2661 89
imp 418 2662
imp 2663 89
imp 2664 89
imp 373 2665
imp 2666 89
imp 2667 89
imp 356 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
+ 2032 0
s 2677
= 375 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 414
all 2683
all 2684
all 2685
+ 738 0
s 2687
s 2688
* 2689 5
s 2690
= 2123 2691
imp 2692 89
all 2693
imp 2694 89
* 1 2691
+ 2696 2121
= 17 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2695 2702
imp 2703 89
imp 2704 89
imp 2686 2705
imp 2706 89
imp 2707 89
imp 373 2708
imp 2709 89
imp 2710 89
imp 356 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
s 2678
= 375 2720
imp 2721 89
all 2722
imp 2723 89
imp 2724 414
all 2725
all 2726
all 2727
s 2689
* 2729 5
s 2730
= 2169 2731
imp 2732 89
all 2733
imp 2734 89
* 1 2731
+ 2736 2167
= 17 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 2735 2742
imp 2743 89
imp 2744 89
imp 2728 2745
imp 2746 89
imp 2747 89
imp 373 2748
imp 2749 89
imp 2750 89
imp 356 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 2719 2760
imp 2761 89
imp 483 2762
imp 2676 2763
all 2764
all 2765
ind 1573
+ 1473 0
s 2768
= 375 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 414
all 2774
all 2775
all 2776
+ 834 0
s 2778
s 2779
* 2780 5
s 2781
= 419 2782
imp 2783 89
all 2784
imp 2785 89
* 1 2782
+ 2787 112
= 17 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2786 2793
imp 2794 89
imp 2795 89
imp 2777 2796
imp 2797 89
imp 2798 89
imp 373 2799
imp 2800 89
imp 2801 89
imp 356 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
+ 148 70
+ 146 148
= 1 2812
* 127 1
+ 2814 148
= 2815 112
= 1 17
spec 447 5 1673
mp 2676 2818 1673
refl 5
law 2820
subst 2817 5 0 2819 2821
* 127 0
+ 2823 531
= 2824 112
= 1 5
spec 485 1 1673
mp 483 2827 1673
refl 1
law 2829
subst 2826 1 51 2828 2830
* 112 51
+ 2823 2832
= 2833 1
+ 0 17
spec 3 17 1673
* 17 51
+ 0 2837
+ 0 2832
= 2839 2
spec 53 17 1673
refl 2838
law 2842
subst 2840 2837 17 2841 2843
+ 1 2832
= 2833 2845
* 112 0
mul0 112
law 2848
+ 2847 2837
refl 2850
law 2851
subst 2846 2847 0 2849 2852
subst 2834 2838 2835 2844 2853
subst 2834 2835 17 2836 2854
subst 2825 51 1 2831 2855
subst 2816 0 5 2822 2856
refl 2811
law 2858
subst 2813 2811 17 2857 2859
+ 1082 1
= 2861 1687
imp 2862 89
all 2863
imp 2864 89
+ 1692 731
= 17 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 2865 2871
imp 2872 89
imp 2873 89
imp 1681 2874
imp 2875 89
imp 2876 89
imp 373 2877
imp 2878 89
imp 2879 89
imp 356 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
+ 127 0
s 2889
= 226 1
+ 51 127
+ 225 0
s 2893
= 1 2894
= 2894 1
+ 127 51
+ 225 1
+ 1 225
= 2898 2899
spec 15 127 1673
spec 2900 51 2901
+ 225 51
= 1 2903
= 2903 1
= 2894 193
add0 127
law 2907
refl 2890
law 2909
subst 2906 2889 127 2908 2910
addS 127 0
law 2912
subst 2905 2890 223 2911 2913
refl 2897
law 2915
subst 2904 2897 223 2914 2916
subst 2896 223 2897 2917 2911
subst 2896 2897 2892 2902 2918
subst 2895 2890 2892 2919 2910
subst 2891 2897 2892 2902 2917
subst 2891 2892 2890 2920 2921
subst 2888 223 2890 2922 1673
subst 2810 17 2811 2860 2923
mp 2719 1673 2924
s 2769
= 375 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 414
all 2931
all 2932
all 2933
s 2780
* 2935 5
s 2936
= 419 2937
imp 2938 89
all 2939
imp 2940 89
* 1 2937
+ 2942 112
= 17 2943
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 2941 2948
imp 2949 89
imp 2950 89
imp 2934 2951
imp 2952 89
imp 2953 89
imp 373 2954
imp 2955 89
imp 2956 89
imp 356 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
+ 112 17
+ 531 68
* 127 5
* 112 18
+ 2968 2969
= 1 2970
* 112 13
+ 2968 2972
= 2973 1274
* 112 2
+ 2814 2975
= 2976 1274
* 127 51
+ 0 51
* 112 2979
+ 2978 2980
= 2981 1
+ 17 112
= 1 1274
+ 1 127
= 128 2985
spec 15 112 1673
spec 2986 17 2987
refl 2966
law 2989
subst 2984 2966 2983 2988 2990
* 17 2979
+ 112 2992
+ 127 2980
= 2994 128
= 2980 1
= 2980 531
spec 3 51 1673
refl 2992
law 2999
subst 2997 2979 51 2998 3000
subst 2996 2837 17 2841 3001
refl 2993
law 3003
subst 2995 2992 17 3002 3004
+ 1 2980
= 2981 3006
spec 53 112 1673
+ 2832 2992
refl 3009
law 3010
subst 3007 2832 112 3008 3011
subst 2982 2993 2966 3005 3012
subst 2982 2966 2983 2988 3013
subst 2982 2983 2966 2991 3014
subst 2977 51 1 2831 3015
subst 2974 0 5 2822 3016
refl 2967
law 3018
subst 2971 2967 2966 3017 3019
+ 738 731
s 3021
+ 3022 1
= 3023 1687
imp 3024 89
all 3025
imp 3026 89
+ 1692 3021
= 17 3028
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
imp 3027 3033
imp 3034 89
imp 3035 89
imp 1681 3036
imp 3037 89
imp 3038 89
imp 373 3039
imp 3040 89
imp 3041 89
imp 356 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
s 2890
= 993 1
+ 51 2892
s 2894
= 1 3054
= 3054 1
+ 2892 51
+ 51 225
+ 3058 51
= 3059 1
+ 51 2897
+ 51 2903
= 3062 341
refl 3061
law 3064
subst 3063 2897 2892 2902 3065
+ 3058 1
+ 51 2898
= 3067 3068
spec 2479 127 2480
spec 3069 51 3070
subst 3060 3061 3053 3066 3071
s 2892
= 1 3059
+ 2892 0
s 3075
+ 3058 0
s 3077
= 3078 193
add0 2892
law 3080
refl 3076
law 3082
subst 3079 3075 2892 3081 3083
addS 2892 0
law 3085
subst 3060 3076 3073 3084 3086
refl 3057
law 3088
subst 3074 3057 3073 3087 3089
= 3054 193
refl 3051
law 3092
subst 3091 2890 2892 2919 3093
subst 3056 3073 3057 3090 3094
subst 3056 3057 3053 3072 3095
subst 3055 3051 3053 3096 3093
= 993 193
refl 911
law 3099
subst 3098 223 2892 2921 3100
subst 3052 3073 3057 3090 3101
subst 3052 3057 3053 3072 3102
subst 3052 3053 3051 3097 3103
= 1370 2081
imp 3105 89
all 3106
imp 3107 89
+ 2086 225
= 17 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 3108 3114
imp 3115 89
imp 3116 89
imp 2079 3117
imp 3118 89
imp 3119 89
imp 373 3120
imp 3121 89
imp 3122 89
imp 356 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
= 2861 2042
imp 3132 89
all 3133
imp 3134 89
+ 2047 731
= 17 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 3135 3141
imp 3142 89
imp 3143 89
imp 2040 3144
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
= 375 1473
imp 3159 89
all 3160
imp 3161 89
imp 3162 414
all 3163
all 3164
all 3165
+ 902 1
* 980 5
s 3168
= 3167 3169
imp 3170 89
all 3171
imp 3172 89
* 1 3169
+ 3174 738
= 17 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 3173 3180
imp 3181 89
imp 3182 89
imp 3166 3183
imp 3184 89
imp 3185 89
imp 373 3186
imp 3187 89
imp 3188 89
imp 356 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
s 1473
= 375 3198
imp 3199 89
all 3200
imp 3201 89
imp 3202 414
all 3203
all 3204
all 3205
* 981 5
s 3207
= 419 3208
imp 3209 89
all 3210
imp 3211 89
* 1 3208
+ 3213 112
= 17 3214
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 3212 3219
imp 3220 89
imp 3221 89
imp 3206 3222
imp 3223 89
imp 3224 89
imp 373 3225
imp 3226 89
imp 3227 89
imp 356 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
s 3198
= 375 3237
imp 3238 89
all 3239
imp 3240 89
imp 3241 414
all 3242
all 3243
all 3244
+ 738 112
s 3246
+ 3247 1
s 981
* 3249 5
s 3250
= 3248 3251
imp 3252 89
all 3253
imp 3254 89
* 1 3251
+ 3256 3246
= 17 3257
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
imp 3255 3262
imp 3263 89
imp 3264 89
imp 3245 3265
imp 3266 89
imp 3267 89
imp 373 3268
imp 3269 89
imp 3270 89
imp 356 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3236 3279
imp 3197 3280
= 375 2207
imp 3282 89
all 3283
imp 3284 89
imp 3285 414
all 3286
all 3287
all 3288
* 1113 5
s 3290
= 224 3291
imp 3292 89
all 3293
imp 3294 89
* 1 3291
+ 3296 127
= 17 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3295 3302
imp 3303 89
imp 3304 89
imp 3289 3305
imp 3306 89
imp 3307 89
imp 373 3308
imp 3309 89
imp 3310 89
imp 356 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
s 2207
= 375 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 414
all 3325
all 3326
all 3327
* 1425 5
s 3329
= 419 3330
imp 3331 89
all 3332
imp 3333 89
* 1 3330
+ 3335 112
= 17 3336
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
imp 3334 3341
imp 3342 89
imp 3343 89
imp 3328 3344
imp 3345 89
imp 3346 89
imp 373 3347
imp 3348 89
imp 3349 89
imp 356 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
s 3320
= 375 3359
imp 3360 89
all 3361
imp 3362 89
imp 3363 414
all 3364
all 3365
all 3366
s 1425
* 3368 5
s 3369
= 1276 3370
imp 3371 89
all 3372
imp 3373 89
* 1 3370
+ 3375 1274
= 17 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3374 3381
imp 3382 89
imp 3383 89
imp 3367 3384
imp 3385 89
imp 3386 89
imp 373 3387
imp 3388 89
imp 3389 89
imp 356 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3358 3398
imp 3319 3399
all 3400
spec 1307 127 1673
spec 3401 112 3402
spec 3281 17 3403
mp 3158 3404 1673
mp 3131 3405 1673
subst 3050 911 3051 3104 3406
subst 2965 2966 2967 3020 3407
mp 2759 2925 3408
intro 3409
intro 3410
intro 3411
gen 3412
gen 3413
mp 2766 2767 3414
= 419 1084
imp 3416 89
all 3417
imp 3418 89
+ 1089 112
= 17 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3419 3425
imp 3426 89
imp 3427 89
imp 1081 3428
imp 3429 89
imp 3430 89
imp 373 3431
imp 3432 89
imp 3433 89
imp 356 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
spec 1368 17 1673
+ 2207 1113
s 3446
= 375 3447
imp 3448 89
all 3449
imp 3450 89
imp 3451 414
all 3452
all 3453
all 3454
* 834 225
+ 3456 1484
s 3457
+ 3458 1
+ 867 1082
s 3460
s 3461
* 3462 5
s 3463
= 3459 3464
imp 3465 89
all 3466
imp 3467 89
* 1 3464
+ 3469 3457
= 17 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3468 3475
imp 3476 89
imp 3477 89
imp 3455 3478
imp 3479 89
imp 3480 89
imp 373 3481
imp 3482 89
imp 3483 89
imp 356 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
s 3447
= 375 3493
imp 3494 89
all 3495
imp 3496 89
imp 3497 414
all 3498
all 3499
all 3500
* 738 2423
+ 2218 3502
s 3503
+ 3504 1
s 3462
* 3506 5
s 3507
= 3505 3508
imp 3509 89
all 3510
imp 3511 89
* 1 3508
+ 3513 3503
= 17 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3512 3519
imp 3520 89
imp 3521 89
imp 3501 3522
imp 3523 89
imp 3524 89
imp 373 3525
imp 3526 89
imp 3527 89
imp 356 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 3492 3537
imp 3538 89
+ 2207 867
s 3540
= 375 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 414
all 3546
all 3547
all 3548
* 738 225
+ 2264 3550
s 3551
+ 3552 1
+ 867 731
s 3554
s 3555
* 3556 5
s 3557
= 3553 3558
imp 3559 89
all 3560
imp 3561 89
* 1 3558
+ 3563 3551
= 17 3564
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 3562 3569
imp 3570 89
imp 3571 89
imp 3549 3572
imp 3573 89
imp 3574 89
imp 373 3575
imp 3576 89
imp 3577 89
imp 356 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
s 3541
= 375 3587
imp 3588 89
all 3589
imp 3590 89
imp 3591 414
all 3592
all 3593
all 3594
+ 112 225
* 738 3596
+ 3456 3597
s 3598
+ 3599 1
s 3556
* 3601 5
s 3602
= 3600 3603
imp 3604 89
all 3605
imp 3606 89
* 1 3603
+ 3608 3598
= 17 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 3607 3614
imp 3615 89
imp 3616 89
imp 3595 3617
imp 3618 89
imp 3619 89
imp 373 3620
imp 3621 89
imp 3622 89
imp 356 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 3586 3632
imp 3633 89
+ 2309 2071
s 3635
= 375 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 414
all 3641
all 3642
all 3643
+ 2032 902
s 3645
s 3646
* 3647 5
s 3648
= 419 3649
imp 3650 89
all 3651
imp 3652 89
* 1 3649
+ 3654 112
= 17 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
imp 3653 3660
imp 3661 89
imp 3662 89
imp 3644 3663
imp 3664 89
imp 3665 89
imp 373 3666
imp 3667 89
imp 3668 89
imp 356 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
* 225 17
* 127 42
+ 3678 3679
+ 3678 2968
+ 1485 3678
= 1 3682
* 225 1
+ 1485 3684
+ 5 112
* 225 3686
+ 1485 3687
= 3685 3688
= 224 1436
imp 3690 89
all 3691
imp 3692 89
+ 1441 127
= 17 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 3693 3699
imp 3700 89
imp 3701 89
imp 1433 3702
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
= 1370 1124
imp 3717 89
all 3718
imp 3719 89
+ 1129 225
= 17 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3720 3726
imp 3727 89
imp 3728 89
imp 1121 3729
imp 3730 89
imp 3731 89
imp 373 3732
imp 3733 89
imp 3734 89
imp 356 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
= 2861 2081
imp 3744 89
all 3745
imp 3746 89
+ 2086 731
= 17 3748
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
imp 3747 3753
imp 3754 89
imp 3755 89
imp 2079 3756
imp 3757 89
imp 3758 89
imp 373 3759
imp 3760 89
imp 3761 89
imp 356 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
s 2071
= 375 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 414
all 3776
all 3777
all 3778
s 1034
* 3780 5
s 3781
= 419 3782
imp 3783 89
all 3784
imp 3785 89
* 1 3782
+ 3787 112
= 17 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3786 3793
imp 3794 89
imp 3795 89
imp 3779 3796
imp 3797 89
imp 3798 89
imp 373 3799
imp 3800 89
imp 3801 89
imp 356 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
= 1 3686
imp 3810 3811
imp 3770 3812
imp 2070 3813
= 1370 3169
imp 3815 89
all 3816
imp 3817 89
+ 3174 225
= 17 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 3818 3824
imp 3825 89
imp 3826 89
imp 3166 3827
imp 3828 89
imp 3829 89
imp 373 3830
imp 3831 89
imp 3832 89
imp 356 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
= 224 3208
imp 3842 89
all 3843
imp 3844 89
+ 3213 127
= 17 3846
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 3845 3851
imp 3852 89
imp 3853 89
imp 3206 3854
imp 3855 89
imp 3856 89
imp 373 3857
imp 3858 89
imp 3859 89
imp 356 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
= 419 3251
imp 3869 89
all 3870
imp 3871 89
+ 3256 112
= 17 3873
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
imp 3872 3878
imp 3879 89
imp 3880 89
imp 3245 3881
imp 3882 89
imp 3883 89
imp 373 3884
imp 3885 89
imp 3886 89
imp 356 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 1465
imp 3868 3896
imp 3841 3897
all 3898
= 1370 3291
imp 3900 89
all 3901
imp 3902 89
+ 3296 225
= 17 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
imp 3903 3909
imp 3910 89
imp 3911 89
imp 3289 3912
imp 3913 89
imp 3914 89
imp 373 3915
imp 3916 89
imp 3917 89
imp 356 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
= 224 3330
imp 3927 89
all 3928
imp 3929 89
+ 3335 127
= 17 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 3930 3936
imp 3937 89
imp 3938 89
imp 3328 3939
imp 3940 89
imp 3941 89
imp 373 3942
imp 3943 89
imp 3944 89
imp 356 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
= 419 3370
imp 3954 89
all 3955
imp 3956 89
+ 3375 112
= 17 3958
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
imp 3957 3963
imp 3964 89
imp 3965 89
imp 3367 3966
imp 3967 89
imp 3968 89
imp 373 3969
imp 3970 89
imp 3971 89
imp 356 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3980 1465
imp 3953 3981
imp 3926 3982
all 3983
all 3984
spec 1471 112 1673
spec 3985 1 3986
spec 3899 17 3987
spec 3814 5 3988
mp 3442 3989 1673
mp 3743 3990 1673
mp 3716 3991 1673
subst 2817 5 42 3992 2821
refl 3680
law 3994
subst 3689 42 5 3993 3995
refl 3681
law 3997
subst 3683 3681 3680 3996 3998
* 867 731
+ 127 731
* 834 4001
+ 4000 4002
s 4003
+ 4004 1
= 4005 1687
imp 4006 89
all 4007
imp 4008 89
+ 1692 4003
= 17 4010
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
imp 4009 4015
imp 4016 89
imp 4017 89
imp 1681 4018
imp 4019 89
imp 4020 89
imp 373 4021
imp 4022 89
imp 4023 89
imp 356 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
+ 731 112
s 4033
s 4034
+ 731 246
s 4036
+ 738 127
s 4038
s 4039
= 4040 1
+ 112 731
+ 51 4042
+ 51 4043
+ 738 223
s 4045
= 1 4046
= 4046 1
+ 4043 51
+ 127 738
+ 51 4050
+ 4051 51
= 4052 1
+ 4042 51
+ 51 4054
+ 4050 51
+ 51 4056
= 4057 341
= 4056 1
+ 51 731
+ 112 4060
+ 127 341
+ 51 128
= 4062 4063
+ 225 8
+ 5 2898
= 4065 4066
all 4067
spec 34 112 1673
spec 4068 51 4069
spec 4064 731 4070
+ 731 51
+ 112 4072
+ 738 51
+ 127 4074
= 4075 128
+ 738 1
+ 1 738
= 4077 4078
spec 15 731 1673
spec 4079 51 4080
refl 4073
law 4082
subst 4076 4072 4060 4081 4083
+ 4050 1
+ 127 4077
= 4085 4086
+ 694 1
= 4088 4065
all 4089
spec 23 112 1673
spec 4090 731 4091
spec 4087 51 4092
subst 4059 4073 4061 4084 4093
subst 4059 4061 4043 4071 4094
refl 4055
law 4096
subst 4058 4054 4043 4095 4097
+ 4051 1
+ 51 4085
= 4099 4100
spec 2479 4042 2480
spec 4101 51 4102
subst 4053 4055 4044 4098 4103
s 4043
= 1 4052
+ 4043 0
s 4107
+ 4051 0
s 4109
= 4110 193
add0 4043
law 4112
refl 4108
law 4114
subst 4111 4107 4043 4113 4115
addS 4043 0
law 4117
subst 4053 4108 4105 4116 4118
refl 4049
law 4120
subst 4106 4049 4105 4119 4121
= 4046 193
= 4045 1
+ 51 112
+ 731 4125
+ 738 2892
= 4127 1
+ 51 4033
+ 51 4038
= 4130 341
spec 4079 112 4080
refl 4129
law 4133
subst 4131 4033 4042 4132 4134
+ 738 341
+ 51 4077
= 4136 4137
+ 834 8
+ 834 1
+ 5 4140
= 4139 4141
all 4142
spec 34 731 1673
spec 4143 51 4144
spec 4138 112 4145
subst 4128 4129 4043 4135 4146
= 4045 4077
= 223 1
spec 2986 51 2987
= 1 2897
= 2897 1
+ 112 0
s 4153
= 2890 193
add0 112
law 4156
refl 4154
law 4158
subst 4155 4153 112 4157 4159
addS 112 0
law 4161
subst 4152 4154 246 4160 4162
refl 1745
law 4164
subst 4151 1745 246 4163 4165
subst 4149 1745 4125 4150 4166
refl 4036
law 4168
subst 4148 246 4125 4167 4169
subst 4124 4126 4043 4147 4170
refl 4037
law 4172
subst 4123 4036 4043 4171 4173
subst 4048 4105 4049 4122 4174
subst 4048 4049 4044 4104 4175
subst 4047 4037 4044 4176 4173
= 4040 193
= 4039 1
s 4042
= 1 4056
+ 4042 0
s 4182
+ 4050 0
s 4184
= 4185 193
add0 4042
law 4187
refl 4183
law 4189
subst 4186 4182 4042 4188 4190
addS 4042 0
law 4192
subst 4059 4183 4180 4191 4193
refl 4054
law 4195
subst 4181 4054 4180 4194 4196
= 4039 193
refl 4034
law 4199
subst 4198 4033 4042 4132 4200
subst 4179 4180 4054 4197 4201
subst 4179 4054 4043 4095 4202
refl 4035
law 4204
subst 4178 4034 4043 4203 4205
subst 4041 4105 4049 4122 4206
subst 4041 4049 4044 4104 4207
subst 4041 4044 4037 4177 4208
mp 3631 1673 1673
intro 4210
intro 4211
mp 3633 1673 4212
intro 4213
dne 4214
subst 4032 4035 4037 4209 4215
subst 3677 3680 3681 3999 4216
mp 3492 1673 4217
s 3636
= 375 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 414
all 4224
all 4225
all 4226
s 3647
* 4228 5
s 4229
= 419 4230
imp 4231 89
all 4232
imp 4233 89
* 1 4230
+ 4235 112
= 17 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 4234 4241
imp 4242 89
imp 4243 89
imp 4227 4244
imp 4245 89
imp 4246 89
imp 373 4247
imp 4248 89
imp 4249 89
imp 356 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
+ 3684 146
+ 4259 3680
* 225 5
* 127 18
+ 4261 4262
* 731 17
* 225 2966
+ 4264 4265
= 1 4266
* 731 1
* 225 113
+ 4268 4269
* 731 5
+ 4271 1990
+ 4272 3688
= 4270 4273
* 731 3686
+ 112 3686
* 225 4276
+ 4275 4277
= 4278 1
* 1 127
* 1 225
* 17 127
* 17 225
+ 4282 4283
+ 4282 4284
+ 4281 4285
+ 4280 4286
= 1 4273
= 4273 1
+ 4281 4282
+ 4280 4284
+ 4290 4291
* 5 731
* 112 225
+ 4293 4294
* 5 225
* 112 731
+ 4294 4297
+ 4296 4298
+ 4295 4299
= 4300 1
+ 4280 4285
+ 4281 4302
+ 4296 1
+ 4293 4304
+ 4293 1
+ 4296 4306
= 4305 4307
* 17 738
+ 4309 8
+ 4309 1
+ 5 4311
= 4310 4312
all 4313
spec 34 4281 1673
spec 4314 4280 4315
spec 4308 4285 4316
+ 4282 4291
+ 4281 4318
+ 4294 4299
+ 4293 4320
= 4321 4306
+ 4294 4304
+ 4294 1
+ 4296 4324
= 4323 4325
* 127 731
+ 4327 8
+ 4327 1
+ 5 4329
= 4328 4330
all 4331
spec 34 4282 1673
spec 4332 4280 4333
spec 4326 4284 4334
refl 4319
law 4336
subst 4322 4318 4302 4335 4337
+ 4295 1
+ 4293 4324
= 4339 4340
+ 4309 5
+ 4342 1
= 4343 4310
all 4344
spec 23 4281 1673
spec 4345 4282 4346
spec 4341 4291 4347
subst 4301 4319 4303 4338 4348
subst 4301 4303 4287 4317 4349
+ 4290 3680
+ 4295 3688
= 4352 4339
= 3688 1
+ 4280 4282
+ 4283 4355
+ 4296 4294
+ 4297 4357
= 4358 1
+ 4283 4282
+ 4280 4360
+ 4297 4294
+ 4296 4362
= 4363 4304
+ 4297 1
+ 1 4297
= 4365 4366
spec 15 4283 1673
spec 4367 4282 4368
refl 4361
law 4370
subst 4364 4360 4284 4369 4371
+ 4297 4304
+ 4296 4365
= 4373 4374
* 127 738
+ 4376 8
+ 4376 1
+ 5 4378
= 4377 4379
all 4380
spec 34 4283 1673
spec 4381 4280 4382
spec 4375 4282 4383
subst 4359 4361 4291 4372 4384
+ 4283 3679
+ 4297 3687
= 4387 4365
= 3687 1
+ 2814 146
+ 4261 1990
= 4391 1
+ 4280 146
+ 4296 1990
= 4394 4304
= 3684 4281
spec 66 127 1673
spec 4396 17 4397
refl 4393
law 4399
subst 4395 146 4282 4398 4400
+ 1 1990
= 4391 4402
spec 4396 1 4397
refl 4390
law 4405
subst 4403 2814 4280 4404 4406
subst 4392 4393 4355 4401 4407
* 225 8
+ 4261 3684
= 4409 4410
* 731 8
+ 4271 4268
= 4412 4413
all 4414
spec 74 127 1673
spec 4415 1 4416
spec 4411 17 4417
subst 4389 4390 4355 4408 4418
refl 4386
law 4420
subst 4388 3679 4355 4419 4421
+ 1 3687
= 3688 4423
* 1 731
= 4268 4425
spec 66 225 1673
spec 4426 17 4427
subst 4424 3678 4283 4428 3995
subst 4354 4386 4356 4422 4429
subst 4354 4356 4291 4385 4430
refl 4351
law 4432
subst 4353 3680 4291 4431 4433
+ 1 3688
= 4273 4435
= 4272 1
+ 4281 146
+ 4293 1990
= 4439 4306
refl 4438
law 4441
subst 4440 146 4282 4398 4442
= 4272 4402
spec 4426 1 4427
refl 4259
law 4446
subst 4444 3684 4281 4445 4447
subst 4437 4438 4290 4443 4448
refl 4260
law 4450
subst 4436 4259 4290 4449 4451
subst 4289 4351 4292 4434 4452
subst 4289 4292 4287 4350 4453
subst 4288 4260 4287 4454 4451
+ 4281 4283
+ 4282 4282
+ 4280 4457
+ 4456 4458
+ 4293 4297
+ 4294 4294
+ 4296 4461
+ 4460 4462
= 4463 1
+ 4283 4458
+ 4281 4465
+ 4297 4462
+ 4293 4467
= 4468 4306
= 4467 1
+ 4283 4457
+ 4280 4471
+ 4297 4461
+ 4296 4473
= 4474 4304
= 4473 1
+ 4282 4360
+ 4294 4362
= 4478 4324
refl 4477
law 4480
subst 4479 4360 4284 4369 4481
+ 4297 4324
+ 4294 4365
= 4483 4484
spec 4381 4282 4382
spec 4485 4282 4486
subst 4476 4477 4285 4482 4487
refl 4472
law 4489
subst 4475 4471 4285 4488 4490
spec 4375 4457 4383
subst 4470 4472 4302 4491 4492
refl 4466
law 4494
subst 4469 4465 4302 4493 4495
+ 4460 1
+ 4293 4365
= 4497 4498
spec 4345 4283 4346
spec 4499 4458 4500
subst 4464 4466 4303 4496 4501
subst 4464 4303 4287 4317 4502
+ 17 42
* 127 4504
+ 4456 4505
+ 4460 4277
= 4507 4497
= 4277 1
+ 1 1716
* 127 4510
+ 5 1720
* 225 4512
= 4513 1
* 127 1716
+ 2814 4515
* 225 1720
+ 4261 4517
= 4518 1
+ 4280 4515
+ 4296 4517
= 4521 4304
= 4517 1
+ 146 146
+ 1990 1990
= 4525 1
+ 4282 146
+ 4294 1990
= 4528 4324
refl 4527
law 4530
subst 4529 146 4282 4398 4531
= 4525 4402
refl 4524
law 4534
subst 4533 146 4282 4398 4535
subst 4526 4527 4457 4532 4536
+ 1990 3684
= 4269 4538
spec 4415 17 4416
spec 4539 17 4540
subst 4523 4524 4457 4537 4541
refl 4520
law 4543
subst 4522 4515 4457 4542 4544
+ 1 4517
= 4518 4546
refl 4516
law 4548
subst 4547 2814 4280 4404 4549
subst 4519 4520 4458 4545 4550
spec 4411 1716 4417
subst 4514 4516 4458 4551 4552
= 4277 3684
+ 112 8
+ 5 113
= 4555 4556
spec 1739 1 1740
spec 4557 17 4558
refl 4505
law 4560
subst 4554 4504 4510 4559 4561
subst 4509 4511 4458 4553 4562
refl 4506
law 4564
subst 4508 4505 4458 4563 4565
+ 1 4277
= 4278 4567
* 225 42
= 4275 1
+ 3684 3678
+ 4271 1485
= 4572 1
+ 4281 3678
+ 4293 1485
= 4575 4306
refl 4574
law 4577
subst 4576 3678 4283 4428 4578
+ 1 1485
= 4572 4580
refl 4571
law 4582
subst 4581 3684 4281 4445 4583
subst 4573 4574 4456 4579 4584
* 738 8
* 738 5
* 738 1
+ 4587 4588
= 4586 4589
all 4590
spec 74 225 1673
spec 4591 1 4592
spec 4414 17 4593
subst 4570 4571 4456 4585 4594
+ 4569 4505
refl 4596
law 4597
subst 4568 4569 4456 4595 4598
subst 4279 4506 4459 4566 4599
subst 4279 4459 4287 4503 4600
subst 4279 4287 4260 4455 4601
subst 4274 42 5 3993 4602
refl 4263
law 4604
subst 4267 4263 4260 4603 4605
* 867 127
* 834 731
+ 4607 4608
+ 4609 4003
s 4610
+ 4611 1
= 4612 1687
imp 4613 89
all 4614
imp 4615 89
+ 1692 4610
= 17 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
imp 4616 4622
imp 4623 89
imp 4624 89
imp 1681 4625
imp 4626 89
imp 4627 89
imp 373 4628
imp 4629 89
imp 4630 89
imp 356 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
s 4035
s 4037
s 4040
= 4642 1
+ 51 4044
s 4046
= 1 4645
= 4645 1
+ 4044 51
+ 51 4051
+ 4649 51
= 4650 1
+ 51 4049
+ 51 4052
= 4653 341
refl 4652
law 4655
subst 4654 4049 4044 4104 4656
+ 4649 1
+ 51 4099
= 4658 4659
spec 2479 4043 2480
spec 4660 51 4661
subst 4651 4652 4644 4657 4662
s 4044
= 1 4650
+ 4044 0
s 4666
+ 4649 0
s 4668
= 4669 193
add0 4044
law 4671
refl 4667
law 4673
subst 4670 4666 4044 4672 4674
addS 4044 0
law 4676
subst 4651 4667 4664 4675 4677
refl 4648
law 4679
subst 4665 4648 4664 4678 4680
= 4645 193
refl 4641
law 4683
subst 4682 4037 4044 4176 4684
subst 4647 4664 4648 4681 4685
subst 4647 4648 4644 4663 4686
subst 4646 4641 4644 4687 4684
= 4642 193
refl 4640
law 4690
subst 4689 4035 4044 4208 4691
subst 4643 4664 4648 4681 4692
subst 4643 4648 4644 4663 4693
subst 4643 4644 4641 4688 4694
+ 2309 2032
s 4696
= 375 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 414
all 4702
all 4703
all 4704
s 4609
+ 4706 1
+ 2032 738
s 4708
s 4709
* 4710 5
s 4711
= 4707 4712
imp 4713 89
all 4714
imp 4715 89
* 1 4712
+ 4717 4609
= 17 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 4716 4723
imp 4724 89
imp 4725 89
imp 4705 4726
imp 4727 89
imp 4728 89
imp 373 4729
imp 4730 89
imp 4731 89
imp 356 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
s 4697
= 375 4741
imp 4742 89
all 4743
imp 4744 89
imp 4745 414
all 4746
all 4747
all 4748
s 4710
* 4750 5
s 4751
= 419 4752
imp 4753 89
all 4754
imp 4755 89
* 1 4752
+ 4757 112
= 17 4758
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
imp 4756 4763
imp 4764 89
imp 4765 89
imp 4749 4766
imp 4767 89
imp 4768 89
imp 373 4769
imp 4770 89
imp 4771 89
imp 356 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
s 4741
= 375 4781
imp 4782 89
all 4783
imp 4784 89
imp 4785 414
all 4786
all 4787
all 4788
+ 4609 112
s 4790
+ 4791 1
s 4750
* 4793 5
s 4794
= 4792 4795
imp 4796 89
all 4797
imp 4798 89
* 1 4795
+ 4800 4790
= 17 4801
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 4799 4806
imp 4807 89
imp 4808 89
imp 4789 4809
imp 4810 89
imp 4811 89
imp 373 4812
imp 4813 89
imp 4814 89
imp 356 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4780 4823
imp 4740 4824
v n14
+ 4826 1473
s 4827
= 375 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 414
all 4833
all 4834
all 4835
* 1522 5
s 4837
= 224 4838
imp 4839 89
all 4840
imp 4841 89
* 1 4838
+ 4843 127
= 17 4844
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
imp 4842 4849
imp 4850 89
imp 4851 89
imp 4836 4852
imp 4853 89
imp 4854 89
imp 373 4855
imp 4856 89
imp 4857 89
imp 356 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
s 4828
= 375 4867
imp 4868 89
all 4869
imp 4870 89
imp 4871 414
all 4872
all 4873
all 4874
s 1522
* 4876 5
s 4877
= 419 4878
imp 4879 89
all 4880
imp 4881 89
* 1 4878
+ 4883 112
= 17 4884
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 4882 4889
imp 4890 89
imp 4891 89
imp 4875 4892
imp 4893 89
imp 4894 89
imp 373 4895
imp 4896 89
imp 4897 89
imp 356 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
s 4867
= 375 4907
imp 4908 89
all 4909
imp 4910 89
imp 4911 414
all 4912
all 4913
all 4914
s 4876
* 4916 5
s 4917
= 1276 4918
imp 4919 89
all 4920
imp 4921 89
* 1 4918
+ 4923 1274
= 17 4924
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 4922 4929
imp 4930 89
imp 4931 89
imp 4915 4932
imp 4933 89
imp 4934 89
imp 373 4935
imp 4936 89
imp 4937 89
imp 356 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4906 4946
imp 4866 4947
all 4948
spec 1307 4034 1673
spec 4949 4259 4950
spec 4825 3680 4951
mp 3586 1673 1673
intro 4953
intro 4954
mp 3633 1673 4955
intro 4956
dne 4957
mp 3586 4952 4958
mp 3631 4959 4215
subst 4639 4640 4641 4695 4960
subst 4258 4260 4263 4606 4961
mp 3536 4218 4962
intro 4963
intro 4964
+ 4607 2264
s 4966
+ 4967 1
= 4968 4712
imp 4969 89
all 4970
imp 4971 89
+ 4717 4966
= 17 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4972 4978
imp 4979 89
imp 4980 89
imp 4705 4981
imp 4982 89
imp 4983 89
imp 373 4984
imp 4985 89
imp 4986 89
imp 356 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
* 867 112
* 834 1274
+ 4996 4997
s 4998
+ 4999 1
= 5000 4752
imp 5001 89
all 5002
imp 5003 89
+ 4757 4998
= 17 5005
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 5004 5010
imp 5011 89
imp 5012 89
imp 4749 5013
imp 5014 89
imp 5015 89
imp 373 5016
imp 5017 89
imp 5018 89
imp 356 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
imp 4995 5028
imp 5029 89
imp 2109 5030
imp 2070 5031
= 224 3169
imp 5033 89
all 5034
imp 5035 89
+ 3174 127
= 17 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 5036 5042
imp 5043 89
imp 5044 89
imp 3166 5045
imp 5046 89
imp 5047 89
imp 373 5048
imp 5049 89
imp 5050 89
imp 356 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
* 2032 127
+ 5060 4996
s 5061
+ 5062 1
= 5063 4838
imp 5064 89
all 5065
imp 5066 89
+ 4843 5061
= 17 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 5067 5073
imp 5074 89
imp 5075 89
imp 4836 5076
imp 5077 89
imp 5078 89
imp 373 5079
imp 5080 89
imp 5081 89
imp 356 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
* 2032 112
* 867 1274
+ 5091 5092
s 5093
+ 5094 1
= 5095 4878
imp 5096 89
all 5097
imp 5098 89
+ 4883 5093
= 17 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 5099 5105
imp 5106 89
imp 5107 89
imp 4875 5108
imp 5109 89
imp 5110 89
imp 373 5111
imp 5112 89
imp 5113 89
imp 356 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 5090 5123
imp 5124 89
imp 3236 5125
imp 5059 5126
all 5127
spec 5128 1 1673
spec 5032 17 5129
mp 3442 5130 1673
mp 3743 5131 1673
mp 3634 4965 5132
mp 3539 1673 5133
intro 5134
gen 5135
mp 3444 3445 5136
intro 5137
dne 5138
intro 5139
intro 5140
gen 5141
gen 5142
intro 5143
gen 5144
mp 2649 3415 5145
intro 5146
intro 5147
gen 5148
gen 5149
gen 5150
mp 1579 2530 5151
intro 5152
s 2423
+ 5154 1
= 5155 1436
imp 5156 89
all 5157
imp 5158 89
+ 1441 2423
= 17 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
imp 5159 5165
imp 5166 89
imp 5167 89
imp 1433 5168
imp 5169 89
imp 5170 89
imp 373 5171
imp 5172 89
imp 5173 89
imp 356 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
= 224 3782
imp 5183 89
all 5184
imp 5185 89
+ 3787 127
= 17 5187
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
imp 5186 5192
imp 5193 89
imp 5194 89
imp 3779 5195
imp 5196 89
imp 5197 89
imp 373 5198
imp 5199 89
imp 5200 89
imp 356 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 3810 104
imp 5209 5210
= 224 3251
imp 5212 89
all 5213
imp 5214 89
+ 3256 127
= 17 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5215 5221
imp 5222 89
imp 5223 89
imp 3245 5224
imp 5225 89
imp 5226 89
imp 373 5227
imp 5228 89
imp 5229 89
imp 356 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 3895 104
imp 5238 5239
all 5240
spec 1199 374 1673
spec 5241 1 5242
spec 5211 18 5243
mp 1464 5244 1673
+ 4034 1
= 5246 3782
imp 5247 89
all 5248
imp 5249 89
+ 3787 4033
= 17 5251
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
imp 5250 5256
imp 5257 89
imp 5258 89
imp 3779 5259
imp 5260 89
imp 5261 89
imp 373 5262
imp 5263 89
imp 5264 89
imp 356 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 2109 5273
imp 3158 5274
= 1276 3251
imp 5276 89
all 5277
imp 5278 89
+ 3256 1274
= 17 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5279 5285
imp 5286 89
imp 5287 89
imp 3245 5288
imp 5289 89
imp 5290 89
imp 373 5291
imp 5292 89
imp 5293 89
imp 356 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 3236 5302
imp 5059 5303
all 5304
spec 1307 112 1673
spec 5305 17 5306
spec 5275 5 5307
mp 1397 5308 1673
mp 1424 5309 1673
mp 5182 5245 5310
intro 5311
intro 5312
intro 5313
gen 5314
gen 5315
gen 5316
gen 5317
mp 1472 5153 5318
intro 5319
imp 1368 1341
all 5321
imp 446 89
all 5323
imp 5324 89
ind 1368
spec 5323 0 1673
mp 1323 5327 1673
intro 5328
mp 5325 5326 5329
spec 1341 1 1673
intro 5331
gen 5332
mp 5322 5330 5333
mp 1369 5320 5334
intro 5335
imp 1073 89
all 5337
imp 5338 89
imp 1341 5339
all 5340
imp 483 89
all 5342
imp 5343 89
ind 1341
spec 5342 51 1673
mp 1338 5346 1673
intro 5347
mp 5344 5345 5348
imp 2557 89
all 5350
imp 5351 89
= 992 1436
imp 5353 89
all 5354
imp 5355 89
+ 1441 990
= 17 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 5356 5362
imp 5363 89
imp 5364 89
imp 1433 5365
imp 5366 89
imp 5367 89
imp 373 5368
imp 5369 89
imp 5370 89
imp 356 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
imp 3442 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 1264 5385
spec 1032 5 1673
spec 5386 1 5387
mp 941 5388 1673
imp 1464 89
all 5390
imp 5391 89
spec 5390 13 1673
mp 1024 1673 1673
intro 5394
intro 5395
mp 1026 1673 5396
intro 5397
dne 5398
mp 1024 5393 5399
intro 5400
mp 5392 1673 5401
intro 5402
gen 5403
mp 1029 5389 5404
intro 5405
dne 5406
mp 5352 1673 5407
intro 5408
gen 5409
mp 1340 1673 5410
intro 5411
dne 5412
intro 5413
gen 5414
mp 5341 5349 5415
mp 1342 5336 5416
intro 5417
s 357
s 5419
= 5420 349
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 347 5425
imp 5426 89
= 5420 366
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
imp 364 5432
imp 5433 89
= 5420 314
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
imp 312 5439
imp 5440 89
= 5420 387
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
imp 385 5446
imp 5447 89
= 5420 405
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 403 5453
imp 5454 89
imp 5448 5455
imp 5441 5456
imp 452 5457
all 5458
all 5459
all 5460
imp 5434 89
imp 5461 5462
imp 5463 89
imp 5464 89
imp 5434 5465
imp 5466 89
imp 5467 89
imp 5427 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
spec 1336 5420 1673
* 51 51
s 5475
= 341 5476
imp 5477 89
all 5478
imp 5479 89
* 1 5476
+ 5481 0
= 5420 5482
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 5480 5487
imp 5488 89
* 357 51
s 5490
= 358 5491
imp 5492 89
all 5493
imp 5494 89
* 1 5491
+ 5496 51
= 5420 5497
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 5495 5502
imp 5503 89
* 246 51
s 5505
= 169 5506
imp 5507 89
all 5508
imp 5509 89
* 1 5506
+ 5511 17
= 5420 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 5510 5517
imp 5518 89
* 374 51
s 5520
= 7 5521
imp 5522 89
all 5523
imp 5524 89
* 1 5521
+ 5526 5
= 5420 5527
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 5525 5532
imp 5533 89
* 397 51
s 5535
= 396 5536
imp 5537 89
all 5538
imp 5539 89
* 1 5536
+ 5541 18
= 5420 5542
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 5540 5547
imp 5548 89
imp 5534 5549
imp 5519 5550
imp 452 5551
all 5552
all 5553
all 5554
imp 5504 89
imp 5555 5556
imp 5557 89
imp 5558 89
imp 5504 5559
imp 5560 89
imp 5561 89
imp 5489 5562
imp 5563 89
spec 5471 51 1673
= 1786 5476
spec 5478 51 1673
= 1 5476
= 5476 1
= 5476 193
spec 56 51 1673
refl 5476
law 5572
subst 5570 5475 51 5571 5573
subst 5569 357 1786 1837 5574
subst 5568 5476 1786 5575 5573
mp 5566 5567 5576
intro 5577
mp 5480 1673 5578
* 357 5476
+ 5580 0
= 5420 5581
spec 5484 357 1673
= 5420 1
+ 51 1786
+ 51 5585
= 1 5581
= 5581 1
+ 5586 0
add0 5586
law 5590
+ 1 0
= 5581 5592
= 5580 1
* 1786 1786
= 5595 1
+ 1786 1786
+ 1786 1
+ 51 341
= 5598 5599
spec 2479 51 2480
spec 5600 1786 5601
* 51 1786
+ 5603 5603
= 5604 1
+ 1786 5603
= 5606 5598
= 5603 1
+ 5475 5475
= 5609 1
+ 51 5475
= 5611 341
refl 5611
law 5613
subst 5612 5475 51 5571 5614
+ 1 5475
= 5609 5616
refl 5609
law 5618
subst 5617 5475 51 5571 5619
subst 5610 5611 1786 5615 5620
* 51 341
+ 5475 55
= 5622 5623
* 51 8
+ 342 55
= 5625 5626
all 5627
spec 74 51 1673
spec 5628 51 5629
spec 5624 51 5630
subst 5608 5609 1786 5621 5631
refl 5606
law 5633
subst 5607 5603 1786 5632 5634
+ 1 5603
= 5604 5636
refl 5604
law 5638
subst 5637 5603 1786 5632 5639
subst 5605 5606 5597 5635 5640
spec 1810 1786 1817
subst 5596 5604 5597 5641 5642
subst 5596 5597 5586 5602 5643
* 1786 5476
= 5645 1808
refl 5645
law 5647
subst 5646 5476 1786 5575 5648
= 5580 5481
refl 5580
law 5651
subst 5650 357 1786 1837 5652
subst 5594 5645 5595 5649 5653
subst 5594 5595 5586 5644 5654
refl 5581
law 5656
subst 5593 5580 5586 5655 5657
subst 5588 5589 5586 5591 5658
subst 5587 5581 5586 5659 5657
+ 5585 51
= 5661 1
+ 1786 51
+ 51 5663
= 5664 341
spec 5600 51 5601
refl 5664
law 5667
subst 5665 5663 5585 5666 5668
+ 5585 1
+ 51 5598
= 5670 5671
spec 2479 1786 2480
spec 5672 51 5673
subst 5662 5664 5586 5669 5674
s 5585
= 1 5661
+ 5585 0
s 5678
= 5679 193
add0 5585
law 5681
refl 5679
law 5683
subst 5680 5678 5585 5682 5684
addS 5585 0
law 5686
subst 5662 5679 5676 5685 5687
refl 5661
law 5689
subst 5677 5661 5676 5688 5690
= 5420 193
= 5419 1
s 1786
= 1 5663
= 5663 1
+ 1786 0
s 5697
= 5698 193
add0 1786
law 5700
refl 5698
law 5702
subst 5699 5697 1786 5701 5703
addS 1786 0
law 5705
subst 5696 5698 5694 5704 5706
refl 5663
law 5708
subst 5695 5663 5694 5707 5709
= 5419 193
refl 5419
law 5712
subst 5711 357 1786 1837 5713
subst 5693 5694 5663 5710 5714
subst 5693 5663 5585 5666 5715
refl 5420
law 5717
subst 5692 5419 5585 5716 5718
subst 5584 5676 5661 5691 5719
subst 5584 5661 5586 5675 5720
subst 5584 5586 5581 5660 5721
mp 5582 5583 5722
intro 5723
mp 5486 5579 5724
intro 5725
mp 5489 1673 5726
+ 357 51
= 5728 5491
spec 5493 51 1673
= 5728 1
= 1 5491
= 5491 1
= 5491 193
= 5490 1
* 1786 51
= 5736 1
spec 1810 51 1817
subst 5737 5609 1786 5621 5738
= 5490 52
refl 5490
law 5741
subst 5740 357 1786 1837 5742
subst 5735 5736 1786 5739 5743
refl 5491
law 5745
subst 5734 5490 1786 5744 5746
subst 5733 5694 5663 5710 5747
subst 5733 5663 5585 5666 5748
subst 5732 5491 5585 5749 5746
+ 1 51
= 5728 5751
refl 5728
law 5753
subst 5752 357 1786 1837 5754
subst 5731 5663 5585 5666 5755
subst 5731 5585 5491 5750 5756
mp 5729 5730 5757
intro 5758
mp 5495 1673 5759
* 51 5491
+ 5761 51
= 5420 5762
spec 5499 51 1673
= 1 5762
= 5762 1
= 5762 5751
= 5761 1
* 51 5585
= 5769 1
+ 5475 5603
= 5771 1
+ 51 5603
= 5773 341
refl 5773
law 5775
subst 5774 5603 1786 5632 5776
= 5771 5636
refl 5771
law 5779
subst 5778 5475 51 5571 5780
subst 5772 5773 5585 5777 5781
spec 5624 1786 5630
subst 5770 5771 5585 5782 5783
= 5761 55
refl 5761
law 5786
subst 5785 5491 5585 5749 5787
subst 5768 5769 5585 5784 5788
refl 5762
law 5790
subst 5767 5761 5585 5789 5791
subst 5766 5661 5586 5675 5792
subst 5765 5762 5586 5793 5791
subst 5584 5586 5762 5794 5721
mp 5763 5764 5795
intro 5796
mp 5501 5760 5797
intro 5798
mp 5504 1673 5799
= 375 246
imp 5801 89
all 5802
imp 5803 89
spec 181 168 1673
= 341 246
imp 5806 89
all 5807
imp 5808 89
+ 911 1
= 5810 51
imp 5811 89
all 5812
imp 5813 89
= 5810 5
imp 5815 89
all 5816
imp 5817 89
imp 522 5818
imp 5814 5819
+ 993 1
= 5821 17
imp 5822 89
all 5823
imp 5824 89
= 5821 5
imp 5826 89
all 5827
imp 5828 89
imp 108 5829
imp 5825 5830
all 5831
s 168
spec 125 5833 1673
spec 5832 51 5834
spec 5820 168 5835
mp 452 5836 1673
spec 490 17 1673
mp 5809 5837 5838
mp 5804 5805 5839
intro 5840
dne 5841
intro 5842
intro 5843
intro 5844
gen 5845
gen 5846
gen 5847
mp 5555 1673 5848
mp 5504 5849 5799
intro 5850
mp 5558 5800 5851
intro 5852
mp 5561 5727 5853
intro 5854
mp 5564 5565 5855
intro 5856
mp 5473 5474 5857
intro 5858
mp 1338 5418 5859
intro 5860
imp 379 5457
all 5862
all 5863
all 5864
imp 5427 89
imp 5865 5866
imp 5867 89
imp 5868 89
imp 5434 5869
imp 5870 89
imp 5871 89
imp 5427 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
spec 1321 5420 1673
imp 379 5551
all 5879
all 5880
all 5881
imp 5489 89
imp 5882 5883
imp 5884 89
imp 5885 89
imp 5504 5886
imp 5887 89
imp 5888 89
imp 5489 5889
imp 5890 89
spec 5875 51 1673
= 2 246
imp 5893 89
all 5894
imp 5895 89
= 5810 0
imp 5897 89
all 5898
imp 5899 89
imp 97 5818
imp 5900 5901
spec 5832 0 5834
spec 5902 168 5903
mp 379 5904 1673
spec 97 168 1673
mp 5896 5905 5906
mp 5804 5805 5907
intro 5908
dne 5909
intro 5910
intro 5911
intro 5912
gen 5913
gen 5914
gen 5915
mp 5882 1673 5916
mp 5489 5917 5726
intro 5918
mp 5885 5800 5919
intro 5920
mp 5888 5727 5921
intro 5922
mp 5891 5892 5923
intro 5924
mp 5877 5878 5925
intro 5926
mp 1323 5861 5927
intro 5928
= 419 2042
imp 5930 89
all 5931
imp 5932 89
+ 2047 112
= 17 5934
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
imp 5933 5939
imp 5940 89
imp 5941 89
imp 2040 5942
imp 5943 89
imp 5944 89
imp 373 5945
imp 5946 89
imp 5947 89
imp 356 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
= 992 3782
imp 5957 89
all 5958
imp 5959 89
+ 3787 990
= 17 5961
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 5960 5966
imp 5967 89
imp 5968 89
imp 3779 5969
imp 5970 89
imp 5971 89
imp 373 5972
imp 5973 89
imp 5974 89
imp 356 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
imp 5956 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 1152 5989
spec 1032 17 1673
spec 5990 1 5991
mp 1264 5992 1673
s 3596
+ 5994 1
= 5995 3782
imp 5996 89
all 5997
imp 5998 89
+ 3787 3596
= 17 6000
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
imp 5999 6005
imp 6006 89
imp 6007 89
imp 3779 6008
imp 6009 89
imp 6010 89
imp 373 6011
imp 6012 89
imp 6013 89
imp 356 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 5956 104
imp 2070 6023
= 419 3169
imp 6025 89
all 6026
imp 6027 89
+ 3174 112
= 17 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6028 6034
imp 6035 89
imp 6036 89
imp 3166 6037
imp 6038 89
imp 6039 89
imp 373 6040
imp 6041 89
imp 6042 89
imp 356 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 104
imp 5059 6052
all 6053
spec 1199 112 1673
spec 6054 1 6055
spec 6024 17 6056
mp 3442 1673 1673
intro 6058
intro 6059
mp 5381 1673 6060
intro 6061
dne 6062
mp 3442 6057 6063
mp 1397 6064 1673
mp 5379 1673 1673
intro 6066
intro 6067
mp 5381 1673 6068
intro 6069
dne 6070
subst 6022 1 17 6065 6071
mp 5182 1673 6072
intro 6073
gen 6074
mp 5384 5993 6075
intro 6076
dne 6077
intro 6078
intro 6079
gen 6080
gen 6081
gen 6082
mp 1308 5929 6083
intro 6084
spec 1271 1 1673
mp 1199 1673 1673
intro 6087
intro 6088
mp 1270 6086 6089
intro 6090
dne 6091
gen 6092
mp 1273 6085 6093
intro 6094
= 224 996
imp 6096 89
all 6097
imp 6098 89
+ 1001 127
= 17 6100
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 6099 6105
imp 6106 89
imp 6107 89
imp 989 6108
imp 6109 89
imp 6110 89
imp 373 6111
imp 6112 89
imp 6113 89
imp 356 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 2557 104
imp 6122 6123
all 6124
all 6125
imp 6126 89
imp 1268 6127
imp 6128 89
imp 1271 6129
all 6130
imp 446 104
imp 2676 6132
all 6133
all 6134
= 224 360
imp 6136 89
all 6137
imp 6138 89
+ 365 127
= 17 6140
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
imp 6139 6145
imp 6146 89
imp 6147 89
imp 456 6148
imp 6149 89
imp 6150 89
imp 373 6151
imp 6152 89
imp 6153 89
imp 356 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 483 104
imp 6162 6163
all 6164
all 6165
imp 6166 89
imp 6135 6167
imp 6168 89
ind 1271
= 17 1
spec 447 1 1673
mp 446 6172 1673
subst 2826 1 0 6173 2830
subst 6171 0 1 6174 2819
intro 6175
intro 6176
gen 6177
gen 6178
mp 6135 1673 6179
spec 485 5 1673
mp 6162 6181 1673
subst 6171 51 1 2831 6182
intro 6183
intro 6184
gen 6185
gen 6186
mp 6166 6180 6187
intro 6188
mp 6169 6170 6189
mp 1268 1673 1673
intro 6191
intro 6192
mp 1270 1673 6193
intro 6194
dne 6195
mp 1268 1673 6196
= 112 8
imp 6198 89
imp 2109 6199
imp 6200 89
imp 6201 89
imp 2070 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 3236 1154
imp 6210 89
imp 6211 89
imp 5059 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 1464 6220
spec 1167 17 1673
spec 6221 5 6222
mp 6122 6223 1673
= 112 17
= 127 8
imp 6226 89
imp 3358 6227
imp 6228 89
imp 6229 89
imp 3319 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
= 1370 3782
imp 6238 89
all 6239
imp 6240 89
+ 3787 225
= 17 6242
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 6241 6247
imp 6248 89
imp 6249 89
imp 3779 6250
imp 6251 89
imp 6252 89
imp 373 6253
imp 6254 89
imp 6255 89
imp 356 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
= 375 2309
imp 6265 89
all 6266
imp 6267 89
imp 6268 414
all 6269
all 6270
all 6271
* 2071 5
s 6273
= 224 6274
imp 6275 89
all 6276
imp 6277 89
* 1 6274
+ 6279 127
= 17 6280
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
imp 6278 6285
imp 6286 89
imp 6287 89
imp 6272 6288
imp 6289 89
imp 6290 89
imp 373 6291
imp 6292 89
imp 6293 89
imp 356 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
s 2309
= 375 6303
imp 6304 89
all 6305
imp 6306 89
imp 6307 414
all 6308
all 6309
all 6310
* 3771 5
s 6312
= 419 6313
imp 6314 89
all 6315
imp 6316 89
* 1 6313
+ 6318 112
= 17 6319
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
imp 6317 6324
imp 6325 89
imp 6326 89
imp 6311 6327
imp 6328 89
imp 6329 89
imp 373 6330
imp 6331 89
imp 6332 89
imp 356 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 6341 1154
imp 6342 89
imp 6343 89
imp 6302 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 3895 6352
spec 1167 127 1673
spec 6353 17 6354
mp 6264 6355 1673
= 127 112
= 225 127
= 731 1
= 1274 1
= 1 225
refl 127
law 6362
subst 6361 127 8 1673 6363
= 1748 18
= 1 127
= 2861 3291
imp 6367 89
all 6368
imp 6369 89
+ 3296 731
= 17 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6370 6376
imp 6377 89
imp 6378 89
imp 3289 6379
imp 6380 89
imp 6381 89
imp 373 6382
imp 6383 89
imp 6384 89
imp 356 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
= 3167 6274
imp 6394 89
all 6395
imp 6396 89
+ 6279 738
= 17 6398
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 6397 6403
imp 6404 89
imp 6405 89
imp 6272 6406
imp 6407 89
imp 6408 89
imp 373 6409
imp 6410 89
imp 6411 89
imp 356 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
= 419 6274
imp 6421 89
all 6422
imp 6423 89
+ 6279 112
= 17 6425
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
imp 6424 6430
imp 6431 89
imp 6432 89
imp 6272 6433
imp 6434 89
imp 6435 89
imp 373 6436
imp 6437 89
imp 6438 89
imp 356 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
= 127 1
imp 6447 6448
imp 6420 6449
= 375 4826
imp 6451 89
all 6452
imp 6453 89
imp 6454 414
all 6455
all 6456
all 6457
* 3198 5
s 6459
= 224 6460
imp 6461 89
all 6462
imp 6463 89
* 1 6460
+ 6465 127
= 17 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 6464 6471
imp 6472 89
imp 6473 89
imp 6458 6474
imp 6475 89
imp 6476 89
imp 373 6477
imp 6478 89
imp 6479 89
imp 356 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
= 419 6460
imp 6489 89
all 6490
imp 6491 89
+ 6465 112
= 17 6493
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 6492 6498
imp 6499 89
imp 6500 89
imp 6458 6501
imp 6502 89
imp 6503 89
imp 373 6504
imp 6505 89
imp 6506 89
imp 356 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 104
imp 6488 6516
all 6517
all 6518
s 4826
= 375 6520
imp 6521 89
all 6522
imp 6523 89
imp 6524 414
all 6525
all 6526
all 6527
* 3237 5
s 6529
= 224 6530
imp 6531 89
all 6532
imp 6533 89
* 1 6530
+ 6535 127
= 17 6536
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
imp 6534 6541
imp 6542 89
imp 6543 89
imp 6528 6544
imp 6545 89
imp 6546 89
imp 373 6547
imp 6548 89
imp 6549 89
imp 356 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
= 419 6530
imp 6559 89
all 6560
imp 6561 89
+ 6535 112
= 17 6563
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
imp 6562 6568
imp 6569 89
imp 6570 89
imp 6528 6571
imp 6572 89
imp 6573 89
imp 373 6574
imp 6575 89
imp 6576 89
imp 356 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
imp 6585 104
imp 6558 6586
all 6587
all 6588
imp 6589 89
imp 6519 6590
mp 6519 1673 1673
intro 6592
intro 6593
mp 6591 1673 6594
intro 6595
dne 6596
spec 6518 112 6597
spec 6450 5 6598
mp 6393 6599 1673
mp 3319 6600 1673
refl 112
law 6602
subst 6366 112 5 6601 6603
= 25 18
= 1 112
= 1370 3330
imp 6607 89
all 6608
imp 6609 89
+ 3335 225
= 17 6611
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
imp 6610 6616
imp 6617 89
imp 6618 89
imp 3328 6619
imp 6620 89
imp 6621 89
imp 373 6622
imp 6623 89
imp 6624 89
imp 356 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
= 2861 6313
imp 6634 89
all 6635
imp 6636 89
+ 6318 731
= 17 6638
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 6637 6643
imp 6644 89
imp 6645 89
imp 6311 6646
imp 6647 89
imp 6648 89
imp 373 6649
imp 6650 89
imp 6651 89
imp 356 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
= 112 1
imp 6341 6661
imp 6660 6662
mp 6589 1673 1673
intro 6664
intro 6665
mp 6591 1673 6666
intro 6667
dne 6668
spec 6588 17 6669
spec 6663 1 6670
mp 6633 6671 1673
mp 3358 6672 1673
refl 17
law 6674
subst 6606 17 1 6673 6675
refl 8
law 6677
subst 6605 1 17 6676 6678
subst 6365 5 112 6604 6679
subst 6360 8 127 6364 6680
subst 6359 2966 127 6681 1673
intro 6682
mp 6226 1673 1673
intro 6684
intro 6685
mp 6228 1673 6686
intro 6687
dne 6688
mp 6226 6683 6689
intro 6690
mp 3358 1673 1673
intro 6692
intro 6693
mp 6228 1673 6694
intro 6695
dne 6696
mp 3358 6691 6697
intro 6698
mp 6229 1673 1673
intro 6700
intro 6701
mp 6231 1673 6702
intro 6703
dne 6704
mp 6229 6699 6705
intro 6706
mp 3319 1673 1673
intro 6708
intro 6709
mp 6231 1673 6710
intro 6711
dne 6712
mp 3319 6707 6713
intro 6714
mp 6232 6715 1673
mp 6358 1673 6716
intro 6717
gen 6718
mp 6234 1673 6719
intro 6720
dne 6721
mp 6357 1673 6722
intro 6723
gen 6724
mp 6237 6356 6725
intro 6726
dne 6727
intro 6728
mp 6198 1673 1673
intro 6730
intro 6731
mp 6200 1673 6732
intro 6733
dne 6734
mp 6198 6729 6735
intro 6736
mp 2109 1673 1673
intro 6738
intro 6739
mp 6200 1673 6740
intro 6741
dne 6742
mp 2109 6737 6743
intro 6744
mp 6201 1673 1673
intro 6746
intro 6747
mp 6203 1673 6748
intro 6749
dne 6750
mp 6201 6745 6751
intro 6752
mp 2070 1673 1673
intro 6754
intro 6755
mp 6203 1673 6756
intro 6757
dne 6758
mp 2070 6753 6759
intro 6760
mp 6204 6761 1673
mp 6225 1673 6762
intro 6763
gen 6764
mp 6206 1673 6765
intro 6766
dne 6767
mp 37 1673 6768
intro 6769
gen 6770
mp 6209 6224 6771
intro 6772
dne 6773
intro 6774
intro 6775
gen 6776
gen 6777
mp 6126 6197 6778
intro 6779
intro 6780
gen 6781
mp 6131 6190 6782
mp 1272 6095 6783
intro 6784
imp 6209 89
imp 3236 6227
imp 6787 89
imp 6788 89
imp 5059 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
* 226 17
s 6798
= 7 6799
imp 6800 89
all 6801
imp 6802 89
* 1 6799
+ 6804 5
= 112 6805
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
imp 6803 6810
imp 6811 89
imp 6812 89
all 6813
= 225 285
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
imp 283 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
all 6824
spec 513 5 1673
spec 6825 1 6826
spec 511 112 6827
= 225 8
imp 6829 89
imp 3358 6830
imp 6831 89
imp 6832 89
imp 3319 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
* 1122 112
s 6842
= 7 6843
imp 6844 89
all 6845
imp 6846 89
* 1 6843
+ 6848 5
= 127 6849
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
imp 6847 6854
imp 6855 89
imp 6856 89
all 6857
imp 891 89
all 6859
imp 6860 89
= 731 285
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 283 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
all 6871
spec 513 17 1673
spec 6872 5 6873
spec 6861 223 6874
= 731 8
imp 6876 89
imp 6341 6877
imp 6878 89
imp 6879 89
imp 6302 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
= 225 25
imp 6889 89
imp 3358 6890
imp 6891 89
imp 6892 89
imp 3926 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
spec 6886 5 1673
spec 6896 1 1673
= 225 349
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 347 6905
imp 6906 89
= 225 366
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 364 6912
imp 6913 89
= 834 314
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
imp 312 6919
imp 6920 89
= 834 387
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 385 6926
imp 6927 89
= 834 405
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 403 6933
imp 6934 89
imp 6928 6935
imp 6921 6936
imp 2036 6937
all 6938
all 6939
all 6940
= 225 5934
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
imp 5933 6946
imp 6947 89
imp 6948 89
imp 6941 6949
imp 6950 89
imp 6951 89
imp 6914 6952
imp 6953 89
imp 6954 89
imp 6907 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
spec 5057 112 1673
s 1792
= 341 6962
imp 6963 89
all 6964
imp 6965 89
* 1 6962
+ 6967 0
= 127 6968
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 6966 6973
imp 6974 89
= 358 1725
imp 6976 89
all 6977
imp 6978 89
* 1 1725
+ 6980 51
= 127 6981
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 6979 6986
imp 6987 89
* 246 731
s 6989
= 169 6990
imp 6991 89
all 6992
imp 6993 89
* 1 6990
+ 6995 17
= 738 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6994 7001
imp 7002 89
* 374 731
s 7004
= 7 7005
imp 7006 89
all 7007
imp 7008 89
* 1 7005
+ 7010 5
= 738 7011
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
imp 7009 7016
imp 7017 89
* 397 731
s 7019
= 396 7020
imp 7021 89
all 7022
imp 7023 89
* 1 7020
+ 7025 18
= 738 7026
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
imp 7024 7031
imp 7032 89
imp 7018 7033
imp 7003 7034
imp 1077 7035
all 7036
all 7037
all 7038
* 1082 112
s 7040
= 169 7041
imp 7042 89
all 7043
imp 7044 89
* 1 7041
+ 7046 17
= 127 7047
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 7045 7052
imp 7053 89
imp 7054 89
imp 7039 7055
imp 7056 89
imp 7057 89
imp 6988 7058
imp 7059 89
imp 7060 89
imp 6975 7061
imp 7062 89
spec 6958 17 1673
mp 6975 1673 1673
mp 6988 1673 1673
= 5810 3771
imp 7067 89
all 7068
imp 7069 89
* 223 738
s 7071
= 419 7072
imp 7073 89
all 7074
imp 7075 89
* 1 7072
+ 7077 112
= 834 7078
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 7076 7083
imp 7084 89
* 911 738
s 7086
= 7 7087
imp 7088 89
all 7089
imp 7090 89
* 1 7087
+ 7092 5
= 834 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 7091 7098
imp 7099 89
s 135
+ 7101 1
* 1043 738
s 7103
= 7102 7104
imp 7105 89
all 7106
imp 7107 89
* 1 7104
+ 7109 135
= 834 7110
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
imp 7108 7115
imp 7116 89
imp 7100 7117
imp 7085 7118
imp 7070 7119
= 5821 3237
imp 7121 89
all 7122
imp 7123 89
* 226 834
s 7125
= 169 7126
imp 7127 89
all 7128
imp 7129 89
* 1 7126
+ 7131 17
= 867 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 7130 7137
imp 7138 89
* 993 834
s 7140
= 7 7141
imp 7142 89
all 7143
imp 7144 89
* 1 7141
+ 7146 5
= 867 7147
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
imp 7145 7152
imp 7153 89
* 994 834
s 7155
= 396 7156
imp 7157 89
all 7158
imp 7159 89
* 1 7156
+ 7161 18
= 867 7162
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 7160 7167
imp 7168 89
imp 7154 7169
imp 7139 7170
imp 7124 7171
all 7172
* 246 867
s 7174
= 169 7175
imp 7176 89
all 7177
imp 7178 89
* 1 7175
+ 7180 17
= 2032 7181
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 7179 7186
imp 7187 89
* 374 867
s 7189
= 7 7190
imp 7191 89
all 7192
imp 7193 89
* 1 7190
+ 7195 5
= 2032 7196
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 7194 7201
imp 7202 89
* 397 867
s 7204
= 396 7205
imp 7206 89
all 7207
imp 7208 89
* 1 7205
+ 7210 18
= 2032 7211
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
imp 7209 7216
imp 7217 89
imp 7203 7218
imp 7188 7219
imp 3363 7220
all 7221
all 7222
spec 7223 17 1673
spec 7173 5 7224
spec 7120 1 7225
+ 867 1
= 7227 1425
imp 7228 89
all 7229
imp 7230 89
= 5810 2032
imp 7232 89
all 7233
imp 7234 89
+ 2032 1
= 7236 5
imp 7237 89
all 7238
imp 7239 89
imp 7240 5818
imp 7235 7241
spec 5832 834 5834
spec 7242 981 7243
mp 1077 7244 1673
+ 1113 1
= 7246 1425
imp 7247 89
all 7248
imp 7249 89
= 7227 1113
imp 7251 89
all 7252
imp 7253 89
= 7236 2071
imp 7255 89
all 7256
imp 7257 89
+ 2071 1
= 7259 5
imp 7260 89
all 7261
imp 7262 89
imp 7263 7240
imp 7258 7264
+ 1473 1
= 7266 17
imp 7267 89
all 7268
imp 7269 89
= 7266 5
imp 7271 89
all 7272
imp 7273 89
imp 108 7274
imp 7270 7275
all 7276
spec 125 834 1673
spec 7277 980 7278
spec 7265 981 7279
spec 102 834 1673
mp 7254 7280 7281
= 7246 1113
imp 7283 89
all 7284
imp 7285 89
= 7259 2071
imp 7287 89
all 7288
imp 7289 89
imp 7263 7263
imp 7290 7291
+ 3198 1
= 7293 17
imp 7294 89
all 7295
imp 7296 89
= 7293 5
imp 7298 89
all 7299
imp 7300 89
imp 108 7301
imp 7297 7302
all 7303
spec 125 980 1673
spec 7304 980 7305
spec 7292 981 7306
spec 92 980 1673
mp 7286 7307 7308
spec 102 980 1673
mp 7250 7309 7310
mp 7250 7282 7311
mp 7231 7245 7312
mp 1429 7226 7313
mp 7003 7314 1673
mp 7018 7315 1673
intro 7316
intro 7317
intro 7318
gen 7319
gen 7320
gen 7321
mp 7039 1673 7322
mp 7054 7323 1673
intro 7324
mp 7057 7066 7325
intro 7326
mp 7060 7065 7327
intro 7328
mp 7063 7064 7329
intro 7330
mp 6960 6961 7331
intro 7332
mp 5059 1673 7333
imp 2075 6937
all 7335
all 7336
all 7337
= 169 2081
imp 7339 89
all 7340
imp 7341 89
+ 2086 17
= 225 7343
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
imp 7342 7348
imp 7349 89
imp 7350 89
imp 7338 7351
imp 7352 89
imp 7353 89
imp 6914 7354
imp 7355 89
imp 7356 89
imp 6907 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
spec 3234 112 1673
imp 1117 7035
all 7364
all 7365
all 7366
imp 7367 6857
imp 7368 89
imp 7369 89
imp 6988 7370
imp 7371 89
imp 7372 89
imp 6975 7373
imp 7374 89
spec 7360 17 1673
= 5810 2071
imp 7377 89
all 7378
imp 7379 89
imp 7263 5818
imp 7380 7381
spec 5832 980 5834
spec 7382 981 7383
mp 1117 7384 1673
mp 7250 7385 7310
mp 1429 7226 7386
mp 7003 7387 1673
mp 7018 7388 1673
intro 7389
intro 7390
intro 7391
gen 7392
gen 7393
gen 7394
mp 7367 1673 7395
mp 6856 7396 1673
intro 7397
mp 7369 7066 7398
intro 7399
mp 7372 7065 7400
intro 7401
mp 7375 7376 7402
intro 7403
mp 7362 7363 7404
intro 7405
mp 3236 1673 7406
* 1434 112
s 7408
= 396 7409
imp 7410 89
all 7411
imp 7412 89
* 1 7409
+ 7414 18
= 127 7415
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 7413 7420
imp 7421 89
= 1370 7409
imp 7423 89
all 7424
imp 7425 89
+ 7414 225
= 127 7427
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
imp 7426 7432
imp 7433 89
* 3780 127
s 7435
= 2861 7436
imp 7437 89
all 7438
imp 7439 89
* 1 7436
+ 7441 731
= 225 7442
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 7440 7447
imp 7448 89
= 7 7436
imp 7450 89
all 7451
imp 7452 89
+ 7441 5
= 225 7454
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
imp 7453 7459
imp 7460 89
= 225 1
imp 7461 7462
imp 7449 7463
* 3249 225
s 7465
= 169 7466
imp 7467 89
all 7468
imp 7469 89
* 1 7466
+ 7471 17
= 731 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 7470 7477
imp 7478 89
= 7 7466
imp 7480 89
all 7481
imp 7482 89
+ 7471 5
= 731 7484
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
imp 7483 7489
imp 7490 89
imp 7491 104
imp 7479 7492
all 7493
= 7 6990
imp 7495 89
all 7496
imp 7497 89
+ 6995 5
= 738 7499
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 7498 7504
imp 7505 89
imp 7506 104
imp 7003 7507
all 7508
all 7509
= 834 326
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
imp 325 7515
imp 7516 89
imp 7517 104
imp 6921 7518
all 7519
all 7520
all 7521
spec 339 112 1673
spec 7522 17 7523
spec 7510 993 7524
spec 7494 127 7525
spec 7464 8 7526
mp 7434 7527 1673
+ 1122 1
= 7529 1122
imp 7530 89
all 7531
imp 7532 89
+ 1034 1
= 7534 1034
imp 7535 89
all 7536
imp 7537 89
* 902 127
s 7539
= 419 7540
imp 7541 89
all 7542
imp 7543 89
* 1 7540
+ 7545 112
= 225 7546
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
imp 7544 7551
imp 7552 89
* 1034 127
s 7554
= 7 7555
imp 7556 89
all 7557
imp 7558 89
* 1 7555
+ 7560 5
= 225 7561
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 7559 7566
imp 7567 89
= 7102 7436
imp 7569 89
all 7570
imp 7571 89
+ 7441 135
= 225 7573
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 7572 7578
imp 7579 89
imp 7568 7580
imp 7553 7581
imp 7538 7582
+ 981 1
= 7584 981
imp 7585 89
all 7586
imp 7587 89
* 980 225
s 7589
= 169 7590
imp 7591 89
all 7592
imp 7593 89
* 1 7590
+ 7595 17
= 731 7596
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
imp 7594 7601
imp 7602 89
* 981 225
s 7604
= 7 7605
imp 7606 89
all 7607
imp 7608 89
* 1 7605
+ 7610 5
= 731 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7609 7616
imp 7617 89
= 396 7466
imp 7619 89
all 7620
imp 7621 89
+ 7471 18
= 731 7623
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 7622 7628
imp 7629 89
imp 7618 7630
imp 7603 7631
imp 7588 7632
all 7633
imp 1429 7035
all 7635
all 7636
spec 7637 225 1673
spec 7634 5 7638
spec 7583 1 7639
spec 92 993 1673
mp 7533 7640 7641
mp 7054 7642 1673
mp 6856 7643 1673
mp 7422 7528 7644
mp 6226 7407 7645
intro 7646
mp 6788 7334 7647
intro 7648
mp 6791 6900 7649
intro 7650
mp 6898 6899 7651
intro 7652
mp 6888 1673 7653
intro 7654
gen 7655
mp 6858 6875 7656
intro 7657
dne 7658
mp 6841 1673 7659
intro 7660
gen 7661
mp 6814 6828 7662
intro 7663
dne 7664
intro 7665
mp 1058 1673 1673
intro 7667
intro 7668
mp 1060 1673 7669
intro 7670
dne 7671
mp 1058 7666 7672
intro 7673
mp 1042 1673 1673
intro 7675
intro 7676
mp 1060 1673 7677
intro 7678
dne 7679
mp 1042 7674 7680
intro 7681
mp 1061 1673 1673
intro 7683
intro 7684
mp 1063 1673 7685
intro 7686
dne 7687
mp 1061 7682 7688
intro 7689
mp 373 1673 1673
intro 7691
intro 7692
mp 1063 1673 7693
intro 7694
dne 7695
mp 373 7690 7696
intro 7697
mp 1064 1673 1673
intro 7699
intro 7700
mp 1066 1673 7701
intro 7702
dne 7703
mp 1064 7698 7704
intro 7705
mp 356 1673 1673
intro 7707
intro 7708
mp 1066 1673 7709
intro 7710
dne 7711
mp 356 7706 7712
intro 7713
mp 1067 7714 1673
mp 6797 1673 7715
intro 7716
gen 7717
mp 1069 1673 7718
intro 7719
dne 7720
mp 6786 1673 7721
intro 7722
gen 7723
mp 1072 1673 7724
intro 7725
dne 7726
intro 7727
gen 7728
gen 7729
mp 1168 6785 7730
intro 7731
= 5995 1436
imp 7733 89
all 7734
imp 7735 89
+ 1441 3596
= 17 7737
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
imp 7736 7742
imp 7743 89
imp 7744 89
imp 1433 7745
imp 7746 89
imp 7747 89
imp 373 7748
imp 7749 89
imp 7750 89
imp 356 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 3442 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
+ 4180 1
= 7766 3782
imp 7767 89
all 7768
imp 7769 89
+ 3787 4042
= 17 7771
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
imp 7770 7776
imp 7777 89
imp 7778 89
imp 3779 7779
imp 7780 89
imp 7781 89
imp 373 7782
imp 7783 89
imp 7784 89
imp 356 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
imp 5956 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
+ 112 738
s 7800
+ 7801 1
= 7802 3251
imp 7803 89
all 7804
imp 7805 89
+ 3256 7800
= 17 7807
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
imp 7806 7812
imp 7813 89
imp 7814 89
imp 3245 7815
imp 7816 89
imp 7817 89
imp 373 7818
imp 7819 89
imp 7820 89
imp 356 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 6051 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
spec 7833 1 1673
= 127 349
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
imp 347 7841
imp 7842 89
= 127 366
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
imp 364 7848
imp 7849 89
= 738 314
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
imp 312 7855
imp 7856 89
= 738 387
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
imp 385 7862
imp 7863 89
= 738 405
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
imp 403 7869
imp 7870 89
imp 7864 7871
imp 7857 7872
imp 1077 7873
all 7874
all 7875
all 7876
= 169 1084
imp 7878 89
all 7879
imp 7880 89
+ 1089 17
= 127 7882
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
imp 7881 7887
imp 7888 89
imp 7889 89
imp 7877 7890
imp 7891 89
imp 7892 89
imp 7850 7893
imp 7894 89
imp 7895 89
imp 7843 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
spec 5954 17 1673
s 1790
= 341 7903
imp 7904 89
all 7905
imp 7906 89
* 1 7903
+ 7908 0
= 112 7909
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 7907 7914
imp 7915 89
= 358 1719
imp 7917 89
all 7918
imp 7919 89
* 1 1719
+ 7921 51
= 112 7922
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 7920 7927
imp 7928 89
= 169 618
imp 7930 89
all 7931
imp 7932 89
* 1 618
+ 7934 17
= 731 7935
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
imp 7933 7940
imp 7941 89
* 374 225
s 7943
= 7 7944
imp 7945 89
all 7946
imp 7947 89
* 1 7944
+ 7949 5
= 731 7950
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
imp 7948 7955
imp 7956 89
* 397 225
s 7958
= 396 7959
imp 7960 89
all 7961
imp 7962 89
* 1 7959
+ 7964 18
= 731 7965
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
imp 7963 7970
imp 7971 89
imp 7957 7972
imp 7942 7973
imp 945 7974
all 7975
all 7976
all 7977
imp 7978 6813
imp 7979 89
imp 7980 89
imp 7929 7981
imp 7982 89
imp 7983 89
imp 7916 7984
imp 7985 89
spec 7899 5 1673
mp 7916 1673 1673
mp 7929 1673 1673
= 5810 1113
imp 7990 89
all 7991
imp 7992 89
* 223 731
s 7994
= 419 7995
imp 7996 89
all 7997
imp 7998 89
* 1 7995
+ 8000 112
= 738 8001
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
imp 7999 8006
imp 8007 89
* 911 731
s 8009
= 7 8010
imp 8011 89
all 8012
imp 8013 89
* 1 8010
+ 8015 5
= 738 8016
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 8014 8021
imp 8022 89
* 1043 731
s 8024
= 7102 8025
imp 8026 89
all 8027
imp 8028 89
* 1 8025
+ 8030 135
= 738 8031
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
imp 8029 8036
imp 8037 89
imp 8023 8038
imp 8008 8039
imp 7993 8040
= 5821 2071
imp 8042 89
all 8043
imp 8044 89
* 226 738
s 8046
= 169 8047
imp 8048 89
all 8049
imp 8050 89
* 1 8047
+ 8052 17
= 834 8053
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
imp 8051 8058
imp 8059 89
* 993 738
s 8061
= 7 8062
imp 8063 89
all 8064
imp 8065 89
* 1 8062
+ 8067 5
= 834 8068
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 8066 8073
imp 8074 89
* 994 738
s 8076
= 396 8077
imp 8078 89
all 8079
imp 8080 89
* 1 8077
+ 8082 18
= 834 8083
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 8081 8088
imp 8089 89
imp 8075 8090
imp 8060 8091
imp 8045 8092
all 8093
* 246 834
s 8095
= 169 8096
imp 8097 89
all 8098
imp 8099 89
* 1 8096
+ 8101 17
= 867 8102
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
imp 8100 8107
imp 8108 89
* 374 834
s 8110
= 7 8111
imp 8112 89
all 8113
imp 8114 89
* 1 8111
+ 8116 5
= 867 8117
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
imp 8115 8122
imp 8123 89
* 397 834
s 8125
= 396 8126
imp 8127 89
all 8128
imp 8129 89
* 1 8126
+ 8131 18
= 867 8132
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
imp 8130 8137
imp 8138 89
imp 8124 8139
imp 8109 8140
imp 3202 8141
all 8142
all 8143
spec 8144 17 1673
spec 8094 5 8145
spec 8041 1 8146
= 4140 980
imp 8148 89
all 8149
imp 8150 89
= 5810 867
imp 8152 89
all 8153
imp 8154 89
= 7227 5
imp 8156 89
all 8157
imp 8158 89
imp 8159 5818
imp 8155 8160
spec 5832 738 5834
spec 8161 902 8162
mp 945 8163 1673
spec 102 738 1673
mp 8151 8164 8165
mp 1203 8147 8166
mp 7942 8167 1673
mp 7957 8168 1673
intro 8169
intro 8170
intro 8171
gen 8172
gen 8173
gen 8174
mp 7978 1673 8175
mp 6812 8176 1673
intro 8177
mp 7980 7989 8178
intro 8179
mp 7983 7988 8180
intro 8181
mp 7986 7987 8182
intro 8183
mp 7901 7902 8184
intro 8185
mp 5956 1673 8186
= 169 1425
imp 8188 89
all 8189
imp 8190 89
imp 747 292
imp 8191 8192
all 8193
all 8194
imp 8195 89
imp 7778 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
all 8202
= 169 3771
imp 8204 89
all 8205
imp 8206 89
imp 8207 844
all 8208
all 8209
imp 8210 89
imp 3880 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
imp 876 292
imp 827 8220
all 8221
all 8222
imp 8223 89
imp 823 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
all 8232
= 2032 836
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
imp 833 8238
imp 8239 89
imp 8240 292
imp 827 8241
all 8242
all 8243
imp 8244 89
imp 823 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
all 8253
all 8254
spec 859 17 1673
spec 8255 5 8256
spec 8233 911 8257
spec 8219 1748 8258
s 4050
+ 8260 1
= 8261 3251
imp 8262 89
all 8263
imp 8264 89
+ 3256 4050
= 17 8266
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
imp 8265 8271
imp 8272 89
imp 8273 89
imp 3245 8274
imp 8275 89
imp 8276 89
imp 373 8277
imp 8278 89
imp 8279 89
imp 356 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
+ 225 834
s 8289
+ 8290 1
= 8291 3370
imp 8292 89
all 8293
imp 8294 89
+ 3375 8289
= 17 8296
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
imp 8295 8301
imp 8302 89
imp 8303 89
imp 3367 8304
imp 8305 89
imp 8306 89
imp 373 8307
imp 8308 89
imp 8309 89
imp 356 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
= 112 349
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
imp 347 8323
imp 8324 89
= 112 366
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
imp 364 8330
imp 8331 89
= 731 314
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
imp 312 8337
imp 8338 89
= 731 387
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 385 8344
imp 8345 89
= 731 405
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
imp 403 8351
imp 8352 89
imp 8346 8353
imp 8339 8354
imp 3241 8355
all 8356
all 8357
all 8358
= 112 8266
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
imp 8265 8364
imp 8365 89
imp 8366 89
imp 8359 8367
imp 8368 89
imp 8369 89
imp 8332 8370
imp 8371 89
imp 8372 89
imp 8325 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
spec 8316 5 1673
spec 8376 1 1673
* 51 127
s 8381
= 341 8382
imp 8383 89
all 8384
imp 8385 89
* 1 8382
+ 8387 0
= 225 8388
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
imp 8386 8393
imp 8394 89
= 341 1034
imp 8396 89
all 8397
imp 8398 89
= 341 981
imp 8400 89
all 8401
imp 8402 89
* 51 225
s 8404
= 7 8405
imp 8406 89
all 8407
imp 8408 89
* 1 8405
+ 8410 5
= 731 8411
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
imp 8409 8416
imp 8417 89
= 7 7903
imp 8419 89
all 8420
imp 8421 89
+ 7908 5
= 112 8423
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 8422 8428
imp 8429 89
imp 8418 8430
imp 8403 8431
spec 8194 0 1673
spec 8432 0 8433
spec 490 1082 1673
mp 8399 8434 8435
mp 8395 8436 1673
mp 356 1673 8437
* 357 127
s 8439
= 358 8440
imp 8441 89
all 8442
imp 8443 89
* 1 8440
+ 8445 51
= 225 8446
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
imp 8444 8451
imp 8452 89
= 358 1034
imp 8454 89
all 8455
imp 8456 89
= 358 981
imp 8458 89
all 8459
imp 8460 89
= 7 1597
imp 8462 89
all 8463
imp 8464 89
* 1 1597
+ 8466 5
= 731 8467
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
imp 8465 8472
imp 8473 89
= 7 1719
imp 8475 89
all 8476
imp 8477 89
+ 7921 5
= 112 8479
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
imp 8478 8484
imp 8485 89
imp 8474 8486
imp 8461 8487
spec 8194 51 1673
spec 8488 51 8489
= 341 902
imp 8491 89
all 8492
imp 8493 89
= 358 6
imp 8495 89
all 8496
imp 8497 89
imp 522 8498
spec 175 51 1673
spec 8499 1082 8500
spec 490 731 1673
mp 8494 8501 8502
mp 8457 8490 8503
mp 8453 8504 1673
mp 373 1673 8505
= 17 867
imp 8507 89
* 397 738
s 8509
= 396 8510
imp 8511 89
all 8512
imp 8513 89
* 1 8510
+ 8515 18
= 834 8516
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
imp 8514 8521
imp 8522 89
+ 397 1
= 8524 3771
imp 8525 89
all 8526
imp 8527 89
+ 1043 1
= 8529 3237
imp 8530 89
all 8531
imp 8532 89
* 1043 834
s 8534
= 7 8535
imp 8536 89
all 8537
imp 8538 89
* 1 8535
+ 8540 5
= 867 8541
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
imp 8539 8546
imp 8547 89
* 1043 225
s 8549
= 7 8550
imp 8551 89
all 8552
imp 8553 89
* 1 8550
+ 8555 5
= 731 8556
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
imp 8554 8561
imp 8562 89
imp 8548 8563
imp 8533 8564
= 169 3359
imp 8566 89
all 8567
imp 8568 89
* 168 867
s 8570
= 7 8571
imp 8572 89
all 8573
imp 8574 89
* 1 8571
+ 8576 5
= 2032 8577
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
imp 8575 8582
imp 8583 89
imp 8584 747
imp 8569 8585
all 8586
spec 8587 5833 1673
spec 8565 8 8588
= 8529 6
imp 8590 89
all 8591
imp 8592 89
imp 5818 8593
spec 175 5833 1673
spec 8594 1113 8595
mp 2075 8596 1673
mp 8528 8589 8597
* 374 738
s 8599
= 7 8600
imp 8601 89
all 8602
imp 8603 89
* 1 8600
+ 8605 5
= 834 8606
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 8604 8611
imp 8612 89
* 246 738
s 8614
= 169 8615
imp 8616 89
all 8617
imp 8618 89
* 1 8615
+ 8620 17
= 834 8621
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
imp 8619 8626
imp 8627 89
= 5810 3198
imp 8629 89
all 8630
imp 8631 89
* 223 834
s 8633
= 419 8634
imp 8635 89
all 8636
imp 8637 89
* 1 8634
+ 8639 112
= 867 8640
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
imp 8638 8645
imp 8646 89
* 911 834
s 8648
= 7 8649
imp 8650 89
all 8651
imp 8652 89
* 1 8649
+ 8654 5
= 867 8655
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
imp 8653 8660
imp 8661 89
= 7102 8535
imp 8663 89
all 8664
imp 8665 89
+ 8540 135
= 867 8667
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
imp 8666 8672
imp 8673 89
imp 8662 8674
imp 8647 8675
imp 8632 8676
= 5821 3320
imp 8678 89
all 8679
imp 8680 89
* 226 867
s 8682
= 169 8683
imp 8684 89
all 8685
imp 8686 89
* 1 8683
+ 8688 17
= 2032 8689
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
imp 8687 8694
imp 8695 89
* 993 867
s 8697
= 7 8698
imp 8699 89
all 8700
imp 8701 89
* 1 8698
+ 8703 5
= 2032 8704
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
imp 8702 8709
imp 8710 89
* 994 867
s 8712
= 396 8713
imp 8714 89
all 8715
imp 8716 89
* 1 8713
+ 8718 18
= 2032 8719
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 8717 8724
imp 8725 89
imp 8711 8726
imp 8696 8727
imp 8681 8728
all 8729
* 246 2032
s 8731
= 169 8732
imp 8733 89
all 8734
imp 8735 89
* 1 8732
+ 8737 17
= 1473 8738
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
imp 8736 8743
imp 8744 89
* 374 2032
s 8746
= 7 8747
imp 8748 89
all 8749
imp 8750 89
* 1 8747
+ 8752 5
= 1473 8753
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
imp 8751 8758
imp 8759 89
* 397 2032
s 8761
= 396 8762
imp 8763 89
all 8764
imp 8765 89
* 1 8762
+ 8767 18
= 1473 8768
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 8766 8773
imp 8774 89
imp 8760 8775
imp 8745 8776
imp 6307 8777
all 8778
all 8779
spec 8780 17 1673
spec 8730 5 8781
spec 8677 1 8782
mp 2075 8783 1673
= 419 3771
imp 8785 89
all 8786
imp 8787 89
all 8587
s 6303
= 169 8790
imp 8791 89
all 8792
imp 8793 89
* 168 2032
s 8795
= 7 8796
imp 8797 89
all 8798
imp 8799 89
* 1 8796
+ 8801 5
= 1473 8802
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
imp 8800 8807
imp 8808 89
imp 8809 843
imp 8794 8810
all 8811
all 8812
= 224 3237
imp 8814 89
all 8815
imp 8816 89
* 223 225
s 8818
= 7 8819
imp 8820 89
all 8821
imp 8822 89
* 1 8819
+ 8824 5
= 731 8825
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 8823 8830
imp 8831 89
= 7 8634
imp 8833 89
all 8834
imp 8835 89
+ 8639 5
= 867 8837
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 8836 8842
imp 8843 89
imp 8832 8844
imp 8817 8845
imp 8813 8846
s 6520
= 169 8848
imp 8849 89
all 8850
imp 8851 89
* 168 1473
s 8853
= 7 8854
imp 8855 89
all 8856
imp 8857 89
* 1 8854
+ 8859 5
= 2207 8860
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
imp 8858 8865
imp 8866 89
imp 8867 876
imp 8852 8868
all 8869
all 8870
imp 747 8584
imp 8569 8872
imp 8871 8873
all 8874
* 168 2207
s 8876
= 7 8877
imp 8878 89
all 8879
imp 8880 89
* 1 8877
+ 8882 5
= 2309 8883
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
imp 8881 8888
imp 8889 89
imp 8890 8584
imp 730 8891
all 8892
all 8893
imp 843 8809
imp 884 8895
imp 8894 8896
all 8897
all 8898
* 168 2309
s 8900
= 7 8901
imp 8902 89
all 8903
imp 8904 89
* 1 8901
+ 8906 5
= 4826 8907
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
imp 8905 8912
imp 8913 89
= 1473 740
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
imp 737 8919
imp 8920 89
imp 8914 8921
imp 730 8922
all 8923
all 8924
= 867 788
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
imp 786 8930
imp 8931 89
imp 8932 8867
imp 884 8933
imp 8925 8934
all 8935
all 8936
all 8937
* 168 4826
s 8939
= 7 8940
imp 8941 89
all 8942
imp 8943 89
v n15
* 1 8940
+ 8946 5
= 8945 8947
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
imp 8944 8952
imp 8953 89
imp 8954 747
imp 730 8955
all 8956
all 8957
imp 891 8890
imp 884 8959
imp 8958 8960
all 8961
all 8962
all 8963
all 8964
v n16
= 8966 869
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
imp 866 8971
imp 8972 89
imp 8973 747
imp 730 8974
all 8975
all 8976
= 4826 740
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
imp 737 8982
imp 8983 89
imp 891 8984
imp 884 8985
imp 8977 8986
all 8987
all 8988
all 8989
all 8990
all 8991
spec 900 738 1673
spec 8992 731 8993
spec 8965 127 8994
spec 8938 112 8995
spec 8899 1425 8996
spec 8875 17 8997
spec 8847 5 8998
mp 8789 8999 1673
= 419 374
imp 9001 89
all 9002
imp 9003 89
= 224 911
imp 9005 89
all 9006
imp 9007 89
= 224 5
imp 9009 89
all 9010
imp 9011 89
imp 5818 9012
imp 9008 9013
= 1370 17
imp 9015 89
all 9016
imp 9017 89
= 1370 5
imp 9019 89
all 9020
imp 9021 89
imp 108 9022
imp 9018 9023
all 9024
spec 125 168 1673
spec 9025 5833 9026
spec 9014 1425 9027
spec 102 168 1673
mp 9004 9028 9029
mp 3775 9030 1673
mp 8788 9000 9031
mp 321 9032 1673
mp 8628 8784 9033
= 5810 3237
imp 9035 89
all 9036
imp 9037 89
* 911 225
s 9039
= 7 9040
imp 9041 89
all 9042
imp 9043 89
* 1 9040
+ 9045 5
= 731 9046
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
imp 9044 9051
imp 9052 89
imp 9053 8662
imp 9038 9054
imp 8813 9055
spec 8875 168 8997
spec 9056 1 9057
mp 8789 9058 1673
mp 3775 9059 1673
mp 394 9060 1673
mp 8613 9034 9061
mp 8523 8598 9062
intro 9063
= 419 2032
imp 9065 89
all 9066
imp 9067 89
= 5810 6
imp 9069 89
all 9070
imp 9071 89
imp 9012 9072
spec 175 168 1673
spec 9073 867 9074
= 113 2032
imp 9076 89
all 9077
imp 9078 89
imp 6661 89
imp 9080 9012
imp 780 9081
spec 210 17 1673
spec 9082 867 9083
= 419 2071
imp 9085 89
all 9086
imp 9087 89
= 224 6
imp 9089 89
all 9090
imp 9091 89
imp 9092 780
spec 545 17 1673
spec 9093 867 9094
imp 9072 9012
spec 545 168 1673
spec 9096 1113 9097
mp 3775 9098 1673
mp 9088 9095 9099
mp 9079 9084 9100
mp 8508 9101 1673
mp 9068 9075 9102
mp 2075 9064 9103
mp 412 1673 9104
intro 9105
s 2966
+ 9107 1
s 6
s 9109
* 9110 225
s 9111
= 9108 9112
imp 9113 89
all 9114
imp 9115 89
* 1 9112
+ 9117 2966
= 731 9118
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
imp 9116 9123
imp 9124 89
subst 6606 17 867 1673 6675
+ 5 17
s 9127
+ 9128 1
s 3237
* 9130 225
s 9131
= 9129 9132
imp 9133 89
all 9134
imp 9135 89
* 1 9132
+ 9137 9127
= 731 9138
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 9136 9143
imp 9144 89
* 2071 127
s 9146
= 169 9147
imp 9148 89
all 9149
imp 9150 89
* 1 9147
+ 9152 17
= 225 9153
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
imp 9151 9158
imp 9159 89
= 2861 9147
imp 9161 89
all 9162
imp 9163 89
+ 9152 731
= 225 9165
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
imp 9164 9170
imp 9171 89
* 3198 225
s 9173
= 3167 9174
imp 9175 89
all 9176
imp 9177 89
* 1 9174
+ 9179 738
= 731 9180
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
imp 9178 9185
imp 9186 89
= 7 9174
imp 9188 89
all 9189
imp 9190 89
+ 9179 5
= 731 9192
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
imp 9191 9197
imp 9198 89
imp 9199 6359
imp 9187 9200
* 3320 731
s 9202
= 169 9203
imp 9204 89
all 9205
imp 9206 89
* 1 9203
+ 9208 17
= 738 9209
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
imp 9207 9214
imp 9215 89
= 7 9203
imp 9217 89
all 9218
imp 9219 89
+ 9208 5
= 738 9221
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
imp 9220 9226
imp 9227 89
imp 9228 104
imp 9216 9229
all 9230
= 7 8615
imp 9232 89
all 9233
imp 9234 89
+ 8620 5
= 834 9236
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
imp 9235 9241
imp 9242 89
imp 9243 104
imp 8628 9244
all 9245
all 9246
= 867 314
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
imp 312 9252
imp 9253 89
= 867 326
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
imp 325 9259
imp 9260 89
imp 9261 104
imp 9254 9262
all 9263
all 9264
all 9265
spec 339 127 1673
spec 9266 112 9267
spec 9247 867 9268
spec 9231 225 9269
spec 9201 5 9270
* 2071 738
s 9272
= 2861 9273
imp 9274 89
all 9275
imp 9276 89
* 1 9273
+ 9278 731
= 834 9279
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
imp 9277 9284
imp 9285 89
= 7259 3771
imp 9287 89
all 9288
imp 9289 89
= 7293 3237
imp 9291 89
all 9292
imp 9293 89
* 3198 834
s 9295
= 7 9296
imp 9297 89
all 9298
imp 9299 89
* 1 9296
+ 9301 5
= 867 9302
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 9300 9307
imp 9308 89
imp 9309 9199
imp 9294 9310
spec 8587 867 1673
spec 9311 225 9312
= 7293 3198
imp 9314 89
all 9315
imp 9316 89
imp 7301 7301
imp 9317 9318
+ 3320 1
= 9320 17
imp 9321 89
all 9322
imp 9323 89
= 9320 5
imp 9325 89
all 9326
imp 9327 89
imp 108 9328
imp 9324 9329
all 9330
spec 125 1113 1673
spec 9331 1113 9332
spec 9319 1425 9333
spec 92 1113 1673
mp 7290 9334 9335
spec 102 1113 1673
mp 9290 9336 9337
mp 9290 9313 9338
mp 9286 9339 1673
mp 9172 9271 9340
* 6 225
s 9342
= 419 9343
imp 9344 89
all 9345
imp 9346 89
* 1 9343
+ 9348 112
= 731 9349
imp 9350 89
all 9351
imp 9352 89
imp 9353 89
imp 9347 9354
imp 9355 89
subst 9356 17 867 1673 1673
mp 9160 9341 9357
+ 738 5
s 9359
+ 9360 1
= 9361 9132
imp 9362 89
all 9363
imp 9364 89
+ 9137 9359
= 731 9366
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
imp 9365 9371
imp 9372 89
* 3771 127
s 9374
= 7 9375
imp 9376 89
all 9377
imp 9378 89
* 1 9375
+ 9380 5
= 225 9381
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
imp 9379 9386
imp 9387 89
= 7246 9375
imp 9389 89
all 9390
imp 9391 89
+ 9380 867
= 225 9393
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
imp 9392 9398
imp 9399 89
* 3237 225
s 9401
= 7259 9402
imp 9403 89
all 9404
imp 9405 89
* 1 9402
+ 9407 2032
= 731 9408
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
imp 9406 9413
imp 9414 89
= 7 9402
imp 9416 89
all 9417
imp 9418 89
+ 9407 5
= 731 9420
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
imp 9419 9425
imp 9426 89
= 867 1
imp 9427 9428
imp 9415 9429
* 3359 731
s 9431
= 169 9432
imp 9433 89
all 9434
imp 9435 89
* 1 9432
+ 9437 17
= 738 9438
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
= 738 9450
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
imp 9449 9455
imp 9456 89
imp 9457 104
imp 9445 9458
all 9459
spec 9247 1113 9268
spec 9460 834 9461
spec 9430 1 9462
* 3771 738
s 9464
= 7246 9465
imp 9466 89
all 9467
imp 9468 89
* 1 9465
+ 9470 867
= 834 9471
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
imp 9469 9476
imp 9477 89
+ 3771 1
= 9479 3771
imp 9480 89
all 9481
imp 9482 89
+ 3237 1
= 9484 3237
imp 9485 89
all 9486
imp 9487 89
* 3237 834
s 9489
= 7 9490
imp 9491 89
all 9492
imp 9493 89
* 1 9490
+ 9495 5
= 867 9496
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
imp 9494 9501
imp 9502 89
imp 9503 9427
imp 9488 9504
spec 8587 1113 1673
spec 9505 834 9506
spec 92 1425 1673
mp 9483 9507 9508
mp 9478 9509 1673
mp 9400 9463 9510
* 9109 225
s 9512
= 169 9513
imp 9514 89
all 9515
imp 9516 89
* 1 9513
+ 9518 17
= 731 9519
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
imp 9517 9524
imp 9525 89
subst 9526 17 867 1673 1673
mp 9388 9511 9527
subst 9373 834 1 9528 1673
subst 9145 225 5 9358 9529
subst 9125 867 17 9126 9530
mp 412 1673 9531
intro 9532
mp 8508 9106 9533
intro 9534
dne 9535
intro 9536
intro 9537
intro 9538
gen 9539
gen 9540
gen 9541
mp 3779 1673 9542
mp 7778 9543 1673
intro 9544
mp 7781 8506 9545
intro 9546
mp 7784 8438 9547
intro 9548
mp 7787 8380 9549
intro 9550
mp 8378 8379 9551
intro 9552
intro 9553
mp 8195 1673 1673
intro 9555
intro 9556
mp 8197 1673 9557
intro 9558
dne 9559
mp 8195 9554 9560
intro 9561
mp 7778 1673 1673
intro 9563
intro 9564
mp 8197 1673 9565
intro 9566
dne 9567
mp 7778 9562 9568
intro 9569
mp 8198 9570 1673
mp 8318 1673 9571
intro 9572
gen 9573
mp 8200 1673 9574
intro 9575
dne 9576
mp 8288 1673 9577
intro 9578
gen 9579
mp 8203 8259 9580
intro 9581
dne 9582
mp 7793 8187 9583
intro 9584
mp 7796 7836 9585
intro 9586
mp 7835 1673 9587
intro 9588
gen 9589
mp 6814 6828 9590
intro 9591
dne 9592
intro 9593
mp 926 1673 1673
intro 9595
intro 9596
mp 928 1673 9597
intro 9598
dne 9599
mp 926 9594 9600
intro 9601
mp 910 1673 1673
intro 9603
intro 9604
mp 928 1673 9605
intro 9606
dne 9607
mp 910 9602 9608
intro 9609
mp 929 1673 1673
intro 9611
intro 9612
mp 931 1673 9613
intro 9614
dne 9615
mp 929 9610 9616
intro 9617
mp 931 1673 7693
intro 9619
dne 9620
mp 373 9618 9621
intro 9622
mp 932 1673 1673
intro 9624
intro 9625
mp 934 1673 9626
intro 9627
dne 9628
mp 932 9623 9629
intro 9630
mp 934 1673 7709
intro 9632
dne 9633
mp 356 9631 9634
intro 9635
mp 935 9636 1673
mp 7799 1673 9637
intro 9638
gen 9639
mp 937 1673 9640
intro 9641
dne 9642
mp 7765 1673 9643
intro 9644
gen 9645
mp 940 1673 9646
intro 9647
dne 9648
intro 9649
gen 9650
gen 9651
mp 1033 7732 9652
intro 9653
imp 9243 89
all 9655
imp 876 89
all 9657
imp 9658 89
= 2032 285
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
imp 283 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
all 9669
spec 513 731 1673
spec 9670 225 9671
spec 9659 5 9672
= 7 618
imp 9674 89
all 9675
imp 9676 89
+ 7934 5
= 731 9678
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
imp 9677 9683
imp 9684 89
= 169 7995
imp 9686 89
all 9687
imp 9688 89
+ 8000 17
= 738 9690
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
imp 9689 9695
imp 9696 89
= 7 7995
imp 9698 89
all 9699
imp 9700 89
+ 8000 5
= 738 9702
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
imp 9701 9707
imp 9708 89
imp 9709 104
imp 9697 9710
= 7 8047
imp 9712 89
all 9713
imp 9714 89
+ 8052 5
= 834 9716
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
imp 9715 9721
imp 9722 89
imp 9723 104
imp 8060 9724
all 9725
= 7 8096
imp 9727 89
all 9728
imp 9729 89
+ 8101 5
= 867 9731
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
imp 9730 9736
imp 9737 89
imp 9738 104
imp 8109 9739
all 9740
all 9741
= 2032 314
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
imp 312 9747
imp 9748 89
= 2032 326
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
imp 325 9754
imp 9755 89
imp 9756 104
imp 9749 9757
all 9758
all 9759
all 9760
spec 339 225 1673
spec 9761 127 9762
spec 9742 17 9763
spec 9726 1 9764
spec 9711 5 9765
= 419 127
imp 9767 89
all 9768
imp 9769 89
= 224 225
imp 9771 89
all 9772
imp 9773 89
imp 8844 9709
imp 9774 9775
imp 8584 843
imp 827 9777
all 9778
spec 9779 17 1673
spec 9776 1 9780
mp 9770 9781 1673
mp 9243 9782 1673
mp 9685 9766 9783
mp 7942 9784 1673
subst 8844 1 5 9785 1673
mp 8628 1673 9786
intro 9787
gen 9788
mp 9656 9673 9789
intro 9790
dne 9791
intro 9792
intro 9793
intro 9794
gen 9795
gen 9796
gen 9797
gen 9798
gen 9799
gen 9800
gen 9801
mp 901 9654 9802
intro 9803
imp 602 561
imp 522 9805
all 9806
+ 225 17
+ 9808 1
= 9809 5
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
imp 9807 9814
imp 9815 89
imp 9816 89
imp 522 9817
imp 9818 89
imp 9819 89
all 9820
+ 4033 1
= 9822 5
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
imp 564 9827
imp 9828 89
imp 9829 89
imp 522 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
spec 574 113 1673
spec 9835 5 9836
= 169 738
imp 9838 89
all 9839
imp 9840 89
imp 9841 8220
all 9842
all 9843
imp 9844 89
imp 1180 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 843 795
imp 827 9854
all 9855
all 9856
imp 9857 89
all 9858
= 2898 5
imp 9860 89
all 9861
imp 9862 89
= 8 225
imp 9864 89
all 9865
imp 9866 89
imp 9867 561
imp 522 9868
all 9869
+ 731 1
= 9871 5
imp 9872 89
all 9873
imp 9874 89
imp 876 795
imp 9841 9876
all 9877
all 9878
imp 9879 89
all 9880
imp 9881 89
imp 9875 9882
imp 9870 9883
imp 522 9884
= 4077 5
imp 9886 89
all 9887
imp 9888 89
imp 8584 795
imp 730 9890
all 9891
all 9892
imp 9893 89
all 9894
imp 9895 89
imp 9889 9896
imp 564 9897
imp 522 9898
all 9899
= 4140 5
imp 9901 89
all 9902
imp 9903 89
imp 8921 795
imp 730 9905
all 9906
all 9907
imp 9908 89
all 9909
imp 9910 89
imp 9904 9911
imp 564 9912
imp 522 9913
all 9914
all 9915
spec 808 127 1673
spec 9916 112 9917
spec 9900 17 9918
spec 9885 1 9919
mp 522 9920 1673
mp 9807 9921 1673
= 2898 9808
imp 9923 89
all 9924
imp 9925 89
= 9871 4033
imp 9927 89
all 9928
imp 9929 89
imp 9826 9875
imp 9930 9931
= 4077 17
imp 9933 89
all 9934
imp 9935 89
imp 108 9889
imp 9936 9937
all 9938
spec 125 127 1673
spec 9939 1758 9940
spec 9932 1 9941
= 1758 1758
spec 9924 5 1673
refl 1758
law 9945
mp 9943 9944 9946
intro 9947
mp 9926 9942 9948
mp 9813 9949 1673
mp 9863 9922 9950
= 169 834
imp 9952 89
all 9953
imp 9954 89
imp 8584 292
imp 9955 9956
all 9957
all 9958
imp 9959 89
imp 1382 9960
imp 9961 89
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
* 226 112
s 9969
= 224 9970
imp 9971 89
all 9972
imp 9973 89
* 1 9970
+ 9975 127
= 5 9976
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
imp 9974 9981
imp 9982 89
= 7 615
imp 9984 89
all 9985
imp 9986 89
* 1 615
+ 9988 5
= 127 9989
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
imp 9987 9994
imp 9995 89
= 112 9989
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
imp 9987 10001
imp 10002 89
imp 9996 10003
imp 9841 10004
all 10005
all 10006
imp 10007 89
imp 9983 10008
imp 10009 89
imp 10010 89
all 10011
imp 9867 650
imp 522 10013
all 10014
= 8 731
imp 10016 89
all 10017
imp 10018 89
imp 10019 716
imp 522 10020
all 10021
* 1082 127
s 10023
= 169 10024
imp 10025 89
all 10026
imp 10027 89
* 1 10024
+ 10029 17
= 5 10030
imp 10031 89
all 10032
imp 10033 89
imp 10034 89
imp 10028 10035
imp 10036 89
= 225 740
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
imp 737 10042
imp 10043 89
imp 10044 754
imp 9955 10045
all 10046
all 10047
imp 10048 89
imp 10037 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 557 10054
imp 10022 10055
imp 712 10056
imp 557 606
imp 522 10058
all 10059
= 5 7935
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
imp 7933 10065
imp 10066 89
= 731 836
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
imp 833 10072
imp 10073 89
= 112 836
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
imp 833 10079
imp 10080 89
imp 10074 10081
imp 730 10082
all 10083
all 10084
imp 10085 89
imp 10067 10086
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
imp 602 10091
imp 10060 10092
imp 598 10093
all 10094
spec 770 1 1673
spec 769 5 10096
spec 10095 112 10097
spec 10057 17 10098
mp 518 10099 1673
mp 10015 10100 1673
= 9822 17
imp 10102 89
all 10103
imp 10104 89
= 113 4033
imp 10106 89
all 10107
imp 10108 89
= 128 4038
imp 10110 89
all 10111
imp 10112 89
+ 4038 1
= 10114 5
imp 10115 89
all 10116
imp 10117 89
imp 10118 780
imp 10113 10119
= 2898 17
imp 10121 89
all 10122
imp 10123 89
imp 108 9863
imp 10124 10125
all 10126
spec 125 17 1673
spec 10127 9808 10128
spec 10120 5 10129
+ 17 225
= 10131 9808
spec 10107 225 1673
spec 1749 225 1750
mp 10132 10133 10134
intro 10135
mp 10109 10130 10136
mp 10105 10137 1673
mp 117 10101 10138
= 169 867
imp 10140 89
all 10141
imp 10142 89
imp 8809 292
imp 10143 10144
all 10145
all 10146
imp 10147 89
imp 3143 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
spec 10154 1 1673
imp 876 10003
imp 9841 10158
all 10159
all 10160
imp 10161 89
imp 9983 10162
imp 10163 89
spec 9963 17 1673
mp 9983 1673 1673
= 419 834
imp 10167 89
all 10168
imp 10169 89
= 225 7499
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
imp 7498 10175
imp 10176 89
= 127 7499
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
imp 7498 10182
imp 10183 89
imp 10177 10184
imp 10170 10185
= 225 836
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
imp 833 10191
imp 10192 89
imp 10074 10193
imp 10143 10194
all 10195
spec 10196 5 1673
spec 10186 1 10197
mp 9841 10198 1673
= 7 7175
imp 10200 89
all 10201
imp 10202 89
+ 7180 5
= 2032 10204
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
imp 10203 10209
imp 10210 89
imp 10211 10177
imp 10170 10212
imp 8809 10074
imp 10143 10214
all 10215
spec 10216 5 1673
spec 10213 1 10217
mp 9841 10218 1673
mp 876 10219 1673
mp 9996 10199 10220
intro 10221
intro 10222
gen 10223
gen 10224
mp 10161 10166 10225
intro 10226
mp 10164 10165 10227
intro 10228
mp 9965 10157 10229
intro 10230
intro 10231
mp 10007 1673 1673
intro 10233
intro 10234
mp 10009 1673 10235
intro 10236
dne 10237
mp 10007 10232 10238
intro 10239
intro 10166
intro 10241
mp 10009 1673 10242
intro 10243
dne 10244
mp 9983 10240 10245
intro 10246
mp 10010 10247 1673
mp 10156 1673 10248
intro 10249
gen 10250
mp 10012 10139 10251
intro 10252
dne 10253
mp 9968 1673 10254
intro 10255
gen 10256
mp 9859 9951 10257
intro 10258
dne 10259
intro 10260
mp 9813 1673 1673
intro 10262
intro 10263
mp 9815 1673 10264
intro 10265
dne 10266
mp 9813 10261 10267
intro 10268
mp 9807 1673 1673
intro 10270
intro 10271
mp 9815 1673 10272
intro 10273
dne 10274
mp 9807 10269 10275
intro 10276
mp 9816 1673 1673
intro 10278
intro 10279
mp 9818 1673 10280
intro 10281
dne 10282
mp 9816 10277 10283
intro 10284
mp 522 1673 1673
intro 10286
intro 10287
mp 9818 1673 10288
intro 10289
dne 10290
mp 522 10285 10291
intro 10292
mp 9819 10293 1673
mp 9853 1673 10294
intro 10295
gen 10296
mp 9821 9837 10297
intro 10298
dne 10299
gen 10300
gen 10301
gen 10302
gen 10303
mp 860 9804 10304
intro 10305
= 169 127
imp 10307 89
all 10308
imp 10309 89
imp 843 10003
imp 10310 10311
all 10312
all 10313
imp 10314 89
all 10315
imp 10316 89
imp 557 10317
all 10318
= 25 17
imp 10320 89
all 10321
imp 10322 89
spec 10318 5 1673
spec 92 5 1673
mp 10323 10324 10325
intro 10326
= 169 223
imp 10328 89
all 10329
imp 10330 89
imp 10331 10311
all 10332
all 10333
imp 10334 89
all 10335
imp 10336 89
imp 657 10337
imp 10318 10338
all 10339
= 2 17
imp 10341 89
all 10342
imp 10343 89
= 169 0
imp 10345 89
all 10346
imp 10347 89
imp 10348 796
all 10349
all 10350
imp 10351 89
all 10352
imp 10353 89
imp 10344 10354
ind 10318
= 731 9989
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
imp 9987 10361
imp 10362 89
= 0 285
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
imp 283 10368
imp 10369 89
imp 10363 10370
imp 10348 10371
all 10372
all 10373
spec 10352 0 1673
= 169 17
imp 10376 89
all 10377
imp 10378 89
spec 181 5 1673
= 419 0
imp 10381 89
all 10382
imp 10383 89
= 419 5
imp 10385 89
all 10386
imp 10387 89
imp 97 10388
imp 10384 10389
= 224 17
imp 10391 89
all 10392
imp 10393 89
imp 108 9012
imp 10394 10395
all 10396
spec 125 6 1673
spec 10397 0 10398
spec 10390 5 10399
mp 10348 10400 1673
spec 97 5 1673
mp 10344 10401 10402
mp 10379 10380 10403
intro 10404
dne 10405
intro 10406
intro 10407
gen 10408
gen 10409
mp 10374 10375 10410
intro 10411
intro 10412
mp 10355 10356 10413
mp 557 1673 1673
= 169 226
imp 10416 89
all 10417
imp 10418 89
imp 876 754
imp 10419 10420
all 10421
all 10422
imp 10423 89
all 10424
imp 10425 89
imp 7506 89
all 10427
imp 843 89
all 10429
imp 10430 89
= 867 285
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
imp 283 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
all 10441
spec 513 225 1673
spec 10442 127 10443
spec 10431 5 10444
= 169 1082
imp 10446 89
all 10447
imp 10448 89
imp 8584 10081
imp 10449 10450
all 10451
all 10452
imp 10453 89
all 10454
imp 10455 89
= 169 8819
imp 10457 89
all 10458
imp 10459 89
+ 8824 17
= 5 10461
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
imp 10460 10466
imp 10467 89
imp 10193 10081
imp 827 10469
all 10470
all 10471
imp 10472 89
imp 10468 10473
imp 10474 89
imp 10475 89
all 10476
= 341 225
imp 10478 89
all 10479
imp 10480 89
= 59 731
imp 10482 89
all 10483
imp 10484 89
imp 9867 10485
imp 522 10486
all 10487
* 226 731
s 10489
= 169 10490
imp 10491 89
all 10492
imp 10493 89
* 1 10490
+ 10495 17
= 5 10496
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
imp 10494 10501
imp 10502 89
= 731 869
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
imp 866 10508
imp 10509 89
= 112 869
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
imp 866 10515
imp 10516 89
imp 10510 10517
imp 9841 10518
all 10519
all 10520
imp 10521 89
imp 10503 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 9867 10527
imp 10488 10528
imp 10481 10529
= 341 731
imp 10531 89
all 10532
imp 10533 89
= 59 738
imp 10535 89
all 10536
imp 10537 89
imp 557 10538
imp 522 10539
all 10540
= 5 8621
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
imp 8619 10546
imp 10547 89
= 738 8577
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
imp 8575 10553
imp 10554 89
= 112 8577
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 8575 10560
imp 10561 89
imp 10555 10562
imp 730 10563
all 10564
all 10565
imp 10566 89
imp 10548 10567
imp 10568 89
imp 10569 89
all 10570
imp 10571 89
imp 10019 10572
imp 10541 10573
imp 10534 10574
all 10575
= 834 740
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
imp 737 10581
imp 10582 89
imp 10583 754
imp 730 10584
all 10585
all 10586
imp 10587 89
imp 726 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 557 10593
imp 719 10594
imp 712 10595
all 10596
all 10597
spec 770 5 1673
spec 10598 112 10599
spec 10576 17 10600
spec 10530 1 10601
mp 598 10602 1673
= 8 738
imp 10604 89
all 10605
imp 10606 89
imp 10607 10485
imp 522 10608
spec 10609 1 1673
mp 522 10610 1673
= 128 731
imp 10612 89
all 10613
imp 10614 89
= 25 225
imp 10616 89
all 10617
imp 10618 89
imp 9863 108
imp 10619 10620
spec 125 1 1673
spec 124 112 10622
spec 10621 225 10623
mp 602 10624 1673
mp 10615 10625 1673
mp 10019 10611 10626
intro 10627
intro 10628
gen 10629
mp 609 10603 10630
= 4077 127
imp 10632 89
all 10633
imp 10634 89
= 25 834
imp 10636 89
all 10637
imp 10638 89
imp 9904 108
imp 10639 10640
spec 124 731 10622
spec 10641 112 10642
= 7 7072
imp 10644 89
all 10645
imp 10646 89
+ 7077 5
= 834 10648
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
imp 10647 10653
imp 10654 89
= 8 834
imp 10656 89
all 10657
imp 10658 89
imp 10655 10659
= 8 867
imp 10661 89
all 10662
imp 10663 89
imp 876 10664
all 10665
= 8 2032
imp 10667 89
all 10668
imp 10669 89
imp 9666 10670
all 10671
all 10672
spec 775 731 1673
spec 10673 225 10674
spec 10666 17 10675
spec 10660 1 10676
mp 7506 10677 1673
mp 10607 10643 10678
mp 10635 10679 1673
mp 602 10631 10680
= 169 902
imp 10682 89
all 10683
imp 10684 89
imp 8809 10517
imp 10685 10686
all 10687
all 10688
imp 10689 89
all 10690
imp 10691 89
spec 10690 1 1673
= 5 225
imp 10694 89
= 419 738
imp 10696 89
all 10697
imp 10698 89
= 731 9731
imp 10700 89
all 10701
imp 10702 89
imp 10703 89
imp 9730 10704
imp 10705 89
= 127 9731
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
imp 9730 10711
imp 10712 89
imp 10706 10713
imp 10699 10714
= 225 8577
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
imp 8575 10720
imp 10721 89
imp 10555 10722
imp 9955 10723
all 10724
spec 10725 5 1673
spec 10715 1 10726
mp 827 10727 1673
= 7 8732
imp 10729 89
all 10730
imp 10731 89
+ 8737 5
= 1473 10733
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
imp 10732 10738
imp 10739 89
imp 10740 10706
imp 10699 10741
imp 8867 10555
imp 9955 10743
all 10744
spec 10745 5 1673
spec 10742 1 10746
mp 827 10747 1673
mp 8584 10748 1673
mp 10193 10728 10749
intro 10750
= 25 731
imp 10752 89
all 10753
imp 10754 89
imp 6171 89
imp 10756 10388
imp 121 10757
spec 210 5 1673
spec 10758 225 10759
= 419 6
imp 10761 89
all 10762
imp 10763 89
imp 10764 121
spec 545 5 1673
spec 10765 225 10766
mp 10449 10767 1673
mp 10755 10760 10768
mp 10695 10769 1673
mp 827 10751 10770
mp 10081 1673 10771
intro 10772
* 6 834
s 10774
= 169 10775
imp 10776 89
all 10777
imp 10778 89
* 1 10775
+ 10780 17
= 127 10781
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
imp 10779 10786
imp 10787 89
subst 2817 5 225 1673 2821
* 1082 867
s 10790
= 7 10791
imp 10792 89
all 10793
imp 10794 89
* 1 10791
+ 10796 5
= 2032 10797
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
imp 10795 10802
imp 10803 89
* 902 834
s 10805
= 7 10806
imp 10807 89
all 10808
imp 10809 89
* 1 10806
+ 10811 5
= 127 10812
imp 10813 89
all 10814
imp 10815 89
imp 10816 89
imp 10810 10817
imp 10818 89
= 224 10791
imp 10820 89
all 10821
imp 10822 89
+ 10796 127
= 2032 10824
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
imp 10823 10829
imp 10830 89
* 902 2032
s 10832
= 1370 10833
imp 10834 89
all 10835
imp 10836 89
* 1 10833
+ 10838 225
= 1473 10839
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
imp 10837 10844
imp 10845 89
= 7 10833
imp 10847 89
all 10848
imp 10849 89
+ 10838 5
= 1473 10851
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
imp 10850 10856
imp 10857 89
imp 10858 6448
imp 10846 10859
* 980 1473
s 10861
= 169 10862
imp 10863 89
all 10864
imp 10865 89
* 1 10862
+ 10867 17
= 2207 10868
imp 10869 89
all 10870
imp 10871 89
imp 10872 89
imp 10866 10873
imp 10874 89
= 7 10862
imp 10876 89
all 10877
imp 10878 89
+ 10867 5
= 2207 10880
imp 10881 89
all 10882
imp 10883 89
imp 10884 89
imp 10879 10885
imp 10886 89
imp 10887 104
imp 10875 10888
all 10889
* 246 2207
s 10891
= 169 10892
imp 10893 89
all 10894
imp 10895 89
* 1 10892
+ 10897 17
= 2309 10898
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
imp 10896 10903
imp 10904 89
= 7 10892
imp 10906 89
all 10907
imp 10908 89
+ 10897 5
= 2309 10910
imp 10911 89
all 10912
imp 10913 89
imp 10914 89
imp 10909 10915
imp 10916 89
imp 10917 104
imp 10905 10918
all 10919
all 10920
= 4826 314
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
imp 312 10926
imp 10927 89
= 4826 326
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
imp 325 10933
imp 10934 89
imp 10935 104
imp 10928 10936
all 10937
all 10938
all 10939
spec 339 867 1673
spec 10940 834 10941
spec 10921 225 10942
spec 10890 112 10943
spec 10860 1 10944
mp 10831 10945 1673
mp 10804 10946 1673
subst 10819 112 1 10947 1673
intro 10948
* 6 2032
s 10950
= 169 10951
imp 10952 89
all 10953
imp 10954 89
* 1 10951
+ 10956 17
= 1473 10957
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
imp 10955 10962
imp 10963 89
= 1 731
refl 225
law 10966
subst 10965 225 5 10789 10967
subst 10964 5 225 10968 1673
mp 10804 10949 10969
subst 10788 225 5 10789 10970
mp 10081 1673 10971
intro 10972
mp 10695 10773 10973
intro 10974
dne 10975
intro 10976
intro 10977
gen 10978
gen 10979
mp 10453 10693 10980
intro 10981
intro 10982
mp 10472 1673 1673
intro 10984
intro 10985
mp 10474 1673 10986
intro 10987
dne 10988
mp 10472 10983 10989
intro 10990
mp 10468 1673 1673
intro 10992
intro 10993
mp 10474 1673 10994
intro 10995
dne 10996
mp 10468 10991 10997
intro 10998
mp 10475 10999 1673
mp 10692 1673 11000
intro 11001
gen 11002
mp 10477 10681 11003
intro 11004
dne 11005
mp 10456 1673 11006
intro 11007
gen 11008
mp 10428 10445 11009
intro 11010
dne 11011
mp 10426 1673 11012
intro 11013
gen 11014
mp 10316 10415 11015
intro 11016
dne 11017
intro 11018
= 25 168
imp 11020 89
all 11021
imp 11022 89
imp 186 108
imp 11023 11024
spec 124 193 10622
spec 11025 17 11026
spec 102 1 1673
mp 102 11027 11028
mp 657 11029 1673
mp 557 11019 11030
intro 11031
intro 11032
gen 11033
mp 10340 10414 11034
mp 10319 10327 11035
intro 11036
intro 11037
intro 11038
gen 11039
gen 11040
gen 11041
gen 11042
mp 809 10306 11043
intro 11044
mp 289 1673 1673
intro 11046
intro 11047
mp 291 1673 11048
intro 11049
dne 11050
+ 5 284
= 11052 127
spec 10617 284 1673
* 5 308
+ 17 11055
= 11056 1
subst 6361 127 285 1673 6363
= 25 42
spec 15 5 1673
spec 11059 284 11060
subst 11057 285 127 11058 11061
mp 11053 11054 11062
intro 11063
mp 10619 1673 11064
intro 11065
gen 11066
mp 288 11051 11067
intro 11068
dne 11069
intro 11070
gen 11071
gen 11072
gen 11073
gen 11074
mp 776 11045 11075
intro 11076
= 7 127
imp 11078 89
all 11079
imp 11080 89
* 9343 1
* 8819 17
s 11083
= 11082 11084
imp 11085 89
all 11086
imp 11087 89
imp 11081 11088
all 11089
imp 11090 89
all 11091
imp 204 606
imp 522 11093
all 11094
* 6 731
s 11096
* 11097 1
* 6990 17
s 11099
= 11098 11100
imp 11101 89
all 11102
imp 11103 89
imp 657 11104
all 11105
imp 11106 89
all 11107
imp 11108 89
imp 11095 11109
imp 598 11110
spec 674 17 1673
spec 11111 5 11112
mp 712 11113 1673
mp 719 11114 1673
= 419 8819
imp 11116 89
all 11117
imp 11118 89
+ 8824 112
= 5 11120
imp 11121 89
all 11122
imp 11123 89
imp 11124 89
imp 11119 11125
imp 11126 89
imp 843 10081
imp 827 11128
all 11129
all 11130
imp 11131 89
imp 11127 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
* 308 5
s 11138
* 307 225
+ 11140 17
* 11139 11141
+ 225 11142
= 11143 314
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
imp 312 11148
imp 11149 89
* 10490 112
s 11151
* 10489 738
+ 11153 127
* 11152 11154
+ 738 11155
= 11156 740
imp 11157 89
all 11158
imp 11159 89
imp 11160 89
imp 737 11161
imp 11162 89
imp 747 11163
imp 730 11164
all 11165
all 11166
imp 11167 89
imp 11150 11168
imp 11169 89
s 293
* 278 127
+ 11172 5
* 11171 11173
+ 127 11174
spec 11135 11175 1673
= 25 307
imp 11177 89
all 11178
imp 11179 89
imp 121 10764
spec 175 5 1673
spec 11181 278 11182
= 128 307
imp 11184 89
all 11185
imp 11186 89
= 25 127
imp 11188 89
all 11189
imp 11190 89
= 113 225
imp 11192 89
all 11193
imp 11194 89
imp 9863 121
imp 11195 11196
= 128 17
imp 11198 89
all 11199
imp 11200 89
imp 108 780
imp 11201 11202
all 11203
spec 125 5 1673
spec 11204 112 11205
spec 11197 278 11206
mp 11191 11207 1673
+ 8381 1
= 11209 307
imp 11210 89
all 11211
imp 11212 89
= 128 8381
imp 11214 89
all 11215
imp 11216 89
= 2898 8404
imp 11218 89
all 11219
imp 11220 89
+ 8404 1
= 11222 5
imp 11223 89
all 11224
imp 11225 89
imp 11226 9863
imp 11221 11227
= 9871 17
imp 11229 89
all 11230
imp 11231 89
imp 108 9875
imp 11232 11233
all 11234
spec 125 112 1673
spec 11235 1792 11236
spec 11228 278 11237
= 112 1792
imp 6448 9863
spec 110 112 1673
spec 11240 1792 11241
= 1 8381
spec 56 112 1673
refl 1792
law 11245
subst 11243 1792 112 11244 11246
mp 11239 11242 11247
mp 11217 11238 11248
= 128 127
imp 11250 89
all 11251
imp 11252 89
= 341 223
imp 11254 89
all 11255
imp 11256 89
= 11222 231
imp 11258 89
all 11259
imp 11260 89
imp 9863 11261
imp 11257 11262
= 341 226
imp 11264 89
all 11265
imp 11266 89
+ 1790 1
= 11268 950
imp 11269 89
all 11270
imp 11271 89
imp 108 11272
imp 11267 11273
all 11274
= 11268 148
imp 11276 89
all 11277
imp 11278 89
imp 108 11279
imp 712 11280
all 11281
all 11282
spec 157 51 1673
spec 11283 168 11284
spec 11275 112 11285
spec 11263 112 11286
mp 5809 11287 5838
spec 92 112 1673
mp 11253 11288 11289
mp 11213 11249 11290
mp 11187 11208 11291
mp 11180 11183 11292
mp 312 1673 11293
* 1 11173
+ 11295 127
* 11296 279
+ 11297 5
= 11175 11298
spec 11145 11296 1673
s 689
* 11301 11141
+ 225 11302
* 1 11141
+ 11304 225
* 11305 308
+ 11306 17
= 11303 11307
* 8819 1
s 11309
* 8818 731
+ 11311 5
* 11310 11312
+ 731 11313
* 1 11312
+ 11315 731
* 11316 8819
+ 11317 5
= 11314 11318
all 11319
* 10490 1
s 11321
* 10489 17
+ 11323 5
* 11322 11324
+ 17 11325
* 1 11324
+ 11327 17
* 11328 10490
+ 11329 5
= 11326 11330
all 11331
all 11332
spec 687 278 1673
spec 11333 127 11334
spec 11320 5 11335
spec 11308 1 11336
mp 11299 11300 11337
intro 11338
mp 11147 11294 11339
intro 11340
mp 11150 1673 11341
* 733 1
= 11343 11155
imp 11344 89
all 11345
imp 11346 89
* 8615 1
= 11348 5
imp 11349 89
all 11350
imp 11351 89
+ 834 5
= 11353 8621
imp 11354 89
all 11355
imp 11356 89
imp 11357 89
imp 8619 11358
imp 11359 89
imp 11352 11360
imp 8628 11361
+ 11311 112
* 11084 11363
= 169 8634
imp 11365 89
all 11366
imp 11367 89
+ 8639 17
= 867 11369
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
imp 11368 11374
imp 11375 89
* 8634 1
= 11377 5
imp 11378 89
all 11379
imp 11380 89
+ 867 5
= 11382 11369
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
imp 11368 11387
imp 11388 89
imp 11381 11389
imp 11376 11390
all 11391
* 7175 1
= 11393 5
imp 11394 89
all 11395
imp 11396 89
+ 2032 5
= 11398 7181
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
imp 7179 11403
imp 11404 89
imp 11397 11405
imp 7188 11406
all 11407
all 11408
= 1473 314
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
imp 312 11414
imp 11415 89
+ 1473 5
= 11417 314
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
imp 312 11422
imp 11423 89
imp 693 11424
imp 11416 11425
all 11426
all 11427
all 11428
spec 707 731 1673
spec 11429 225 11430
spec 11409 5 11431
spec 11392 1 11432
spec 11362 11364 11433
mp 747 11434 1673
= 11343 11152
imp 11436 89
all 11437
imp 11438 89
* 1082 738
s 11440
* 11441 127
s 11442
= 11348 11443
imp 11444 89
all 11445
imp 11446 89
* 11443 5
= 11348 11448
imp 11449 89
all 11450
imp 11451 89
imp 11447 11452
= 11377 17
imp 11454 89
all 11455
imp 11456 89
= 11377 69
imp 11458 89
all 11459
imp 11460 89
imp 11457 11461
all 11462
spec 542 9343 1673
spec 11463 11084 11464
spec 11453 11363 11465
= 7 731
imp 11467 89
all 11468
imp 11469 89
* 6 738
s 11471
* 11472 1
= 11473 11443
imp 11474 89
all 11475
imp 11476 89
imp 11470 11477
spec 11478 5 1673
mp 730 11479 1673
mp 11439 11466 11480
mp 11347 11435 11481
intro 11482
intro 11483
gen 11484
gen 11485
mp 11167 11342 11486
intro 11487
mp 11170 11176 11488
intro 11489
mp 11137 1673 11490
intro 11491
gen 11492
mp 11092 11115 11493
intro 11494
dne 11495
intro 11496
intro 11497
intro 11498
gen 11499
gen 11500
gen 11501
gen 11502
mp 771 11077 11503
intro 11504
mp 312 1673 1673
intro 11506
intro 11507
mp 320 1673 11508
intro 11509
dne 11510
mp 312 1673 11511
mp 318 1673 1673
intro 11513
intro 11514
mp 320 1673 11515
intro 11516
dne 11517
+ 731 17
= 11519 11120
imp 11520 89
all 11521
imp 11522 89
= 11309 17
imp 11524 89
all 11525
+ 10495 127
= 3246 11527
imp 11528 89
all 11529
imp 11530 89
* 8 8819
+ 11532 112
= 11519 11533
spec 11529 8 1673
* 18 10490
+ 11536 127
= 1748 11537
* 5 8819
+ 11539 112
= 1 738
refl 731
law 11542
subst 11541 731 11540 1673 11543
* 17 10490
+ 11545 127
+ 11546 1
= 11547 11537
* 10490 5
= 1 11549
refl 11309
law 11551
subst 11550 11309 17 1673 11552
subst 6606 17 11309 11553 6675
+ 11546 11549
= 11555 1
* 127 225
* 1 11557
* 5 11557
+ 4296 112
+ 11559 11560
+ 5 11561
+ 4281 11562
+ 11558 11563
+ 1 11564
= 1 11537
= 11537 1
+ 11559 4296
+ 5 11568
+ 4281 11569
+ 11558 11570
+ 1 11571
+ 11572 112
* 225 731
* 5 11574
* 17 11574
* 17 731
+ 11576 11577
+ 17 11578
+ 4293 11579
+ 11575 11580
+ 5 11581
+ 11582 127
= 11583 1
+ 11571 112
+ 1 11585
+ 11581 127
+ 5 11587
= 11588 8
= 11587 1
+ 11570 112
+ 11558 11591
+ 11580 127
+ 11575 11593
+ 11575 1
= 11594 11595
= 11593 1
+ 11569 112
+ 4281 11598
+ 11579 127
+ 4293 11600
= 11601 4306
= 11600 1
+ 11568 112
+ 5 11604
+ 11578 127
+ 17 11606
= 11607 25
+ 11578 1
+ 11577 1
+ 11576 11610
= 11609 11611
* 731 738
* 112 11613
+ 11614 5
+ 11615 1
+ 11614 8
= 11616 11617
all 11618
spec 23 11559 1673
spec 11619 4296 11620
spec 11612 112 11621
refl 11605
law 11623
subst 11608 11604 11561 11622 11624
+ 11579 1
+ 17 11609
= 11626 11627
= 159 4555
all 11629
spec 23 5 1673
spec 11630 11568 11631
spec 11628 112 11632
subst 11603 11605 11562 11625 11633
refl 11599
law 11635
subst 11602 11598 11562 11634 11636
+ 11580 1
+ 4293 11626
= 11638 11639
spec 4345 11569 4346
spec 11640 112 11641
subst 11597 11599 11563 11637 11642
refl 11592
law 11644
subst 11596 11591 11563 11643 11645
+ 11581 1
+ 11575 11638
= 11647 11648
* 17 11613
+ 11650 5
+ 11651 1
+ 11650 8
= 11652 11653
all 11654
spec 23 11558 1673
spec 11655 11570 11656
spec 11649 112 11657
subst 11590 11592 11564 11646 11658
refl 11586
law 11660
subst 11589 11585 11564 11659 11661
+ 11582 1
+ 5 11647
= 11663 11664
spec 23 1 1673
spec 22 11571 11666
spec 11665 112 11667
subst 11584 11586 11565 11662 11668
= 11537 2985
= 11536 1
+ 11557 225
+ 51 11672
* 13 11673
+ 11574 731
+ 51 11675
* 9127 11676
= 11677 1
+ 11558 4281
+ 1 11679
+ 11680 11569
+ 11575 4293
+ 5 11682
+ 11683 11579
= 11684 1
+ 11679 11569
+ 1 11686
+ 11682 11579
+ 5 11688
= 11689 8
+ 11682 1
+ 11575 4306
= 11691 11692
spec 11655 4281 11656
spec 11693 11569 11694
refl 11687
law 11696
subst 11690 11686 11571 11695 11697
+ 11683 1
+ 5 11691
= 11699 11700
spec 22 11679 11666
spec 11701 11569 11702
subst 11685 11687 11572 11698 11703
* 1 11673
* 5 11673
+ 11705 11706
* 5 11676
* 17 11676
+ 11708 11709
= 11710 1
+ 11680 11706
+ 11683 11709
= 11713 11699
= 11709 1
* 5 51
* 5 11672
+ 11716 11717
* 17 11675
+ 2837 11719
= 11720 1
+ 5 11717
+ 17 11719
= 11723 25
+ 11574 1
* 17 11725
+ 11576 70
= 11726 11727
* 112 8
+ 148 531
= 11729 11730
all 11731
spec 74 5 1673
spec 11732 11557 11733
spec 11728 225 11734
refl 11722
law 11736
subst 11724 11717 11568 11735 11737
+ 1 11719
= 11720 11739
spec 53 5 1673
refl 11718
law 11742
subst 11740 11716 5 11741 11743
subst 11721 11722 11569 11738 11744
* 17 341
+ 2837 70
= 11746 11747
spec 11732 51 11733
spec 11748 11672 11749
subst 11715 11718 11569 11745 11750
refl 11712
law 11752
subst 11714 11706 11569 11751 11753
+ 1 11709
= 11710 11755
= 11708 1
* 1 11672
+ 52 11758
* 5 11675
+ 11716 11760
= 11761 1
+ 1 11758
+ 5 11760
= 11764 8
* 5 11725
+ 11575 59
= 11766 11767
spec 74 1 1673
spec 73 11557 11769
spec 11768 225 11770
refl 11763
law 11772
subst 11765 11758 11679 11771 11773
+ 1 11760
= 11761 11775
spec 53 1 1673
refl 11759
law 11778
subst 11776 52 1 11777 11779
subst 11762 11763 11680 11774 11780
* 5 341
+ 11716 59
= 11782 11783
spec 73 51 11769
spec 11784 11672 11785
subst 11757 11759 11680 11781 11786
refl 11707
law 11788
subst 11756 11705 11680 11787 11789
subst 11711 11712 11681 11754 11790
* 9127 1
+ 59 70
= 11792 11793
spec 80 1 1673
spec 79 5 11795
spec 11794 11673 11796
subst 11678 11707 11681 11791 11797
subst 11678 11681 11572 11704 11798
* 13 8819
* 9127 10490
= 11801 11792
= 10490 1
+ 11672 51
+ 11675 51
= 11805 1
+ 11557 3058
+ 11574 341
+ 51 11725
= 11808 11809
+ 11613 8
+ 11613 1
+ 5 11812
= 11811 11813
all 11814
spec 34 11557 1673
spec 11815 51 11816
spec 11810 225 11817
+ 11557 2903
+ 11574 4072
= 11820 11725
+ 1 731
= 9871 11822
spec 15 225 1673
spec 11823 51 11824
refl 11819
law 11826
subst 11821 2903 3058 11825 11827
+ 11675 1
+ 11574 9871
= 11829 11830
+ 11613 5
+ 11832 1
= 11833 11811
all 11834
spec 23 11557 1673
spec 11835 225 11836
spec 11831 51 11837
subst 11806 11819 11807 11828 11838
subst 11806 11807 11673 11818 11839
s 11672
= 1 11805
+ 11672 0
s 11843
+ 11675 0
s 11845
= 11846 193
add0 11672
law 11848
refl 11844
law 11850
subst 11847 11843 11672 11849 11851
addS 11672 0
law 11853
subst 11806 11844 11841 11852 11854
refl 11804
law 11856
subst 11842 11804 11841 11855 11857
= 10490 193
= 10489 1
* 2892 225
* 3058 731
= 11862 1
+ 225 11557
spec 11823 11557 11824
+ 8404 11557
* 51 731
+ 11867 11574
+ 1 11574
= 11868 11869
spec 56 225 1673
refl 11866
law 11872
subst 11870 8404 225 11871 11873
* 3058 1
+ 55 3684
= 11875 11876
spec 1815 127 1816
spec 11877 225 11878
subst 11863 11866 11864 11874 11879
subst 11863 11864 11672 11865 11880
= 10489 4425
refl 8818
law 11883
subst 11882 223 2892 2921 11884
subst 11860 11861 11672 11881 11885
refl 8819
law 11887
subst 11859 8818 11672 11886 11888
subst 11803 11841 11804 11858 11889
subst 11803 11804 11673 11840 11890
refl 11800
law 11892
subst 11802 8819 11673 11891 11893
= 11536 10495
spec 11059 1 11060
refl 11532
law 11897
subst 11895 8 13 11896 11898
subst 11671 11800 11674 11894 11899
subst 11671 11674 11572 11799 11900
refl 11533
law 11902
subst 11670 11532 11572 11901 11903
subst 11567 11573 11565 11669 11904
subst 11566 11533 11565 11905 11903
+ 11562 11680
+ 11577 127
+ 11576 11908
+ 17 11909
+ 11910 11683
= 11911 1
+ 4281 11561
+ 11558 11913
+ 1 11914
+ 5 11915
+ 4293 11909
+ 11575 11917
+ 5 11918
+ 17 11919
= 11920 1
+ 5 11914
+ 1 11922
+ 17 11918
+ 5 11924
= 11925 8
= 11924 1
+ 5 11913
+ 11558 11928
+ 17 11917
+ 11575 11930
= 11931 11595
+ 17 4306
+ 4293 25
= 11933 11934
all 4557
spec 34 5 1673
spec 11936 4281 11937
spec 11935 11561 11938
refl 11929
law 11940
subst 11932 11928 11563 11939 11941
+ 17 11595
+ 11575 25
= 11943 11944
spec 11936 11558 11937
spec 11945 11913 11946
subst 11927 11929 11564 11942 11947
refl 11923
law 11949
subst 11926 11922 11564 11948 11950
spec 11936 1 11937
spec 32 11914 11952
subst 11921 11923 11565 11951 11953
+ 11561 11680
+ 5 11955
+ 11909 11683
+ 17 11957
= 11958 25
= 11957 1
+ 4281 11560
+ 11558 11961
+ 1 11962
+ 11559 11963
+ 4293 11908
+ 11575 11965
+ 5 11966
+ 11576 11967
= 11968 1
+ 11559 11962
+ 1 11970
+ 11576 11966
+ 5 11972
= 11973 8
= 11972 1
+ 11559 11961
+ 11558 11976
+ 11576 11965
+ 11575 11978
= 11979 11595
+ 11576 4306
+ 11576 1
+ 4293 11982
= 11981 11983
+ 11614 1
+ 5 11985
= 11617 11986
all 11987
spec 34 11559 1673
spec 11988 4281 11989
spec 11984 11560 11990
refl 11977
law 11992
subst 11980 11976 11913 11991 11993
+ 11576 11595
+ 11575 11982
= 11995 11996
spec 11988 11558 11989
spec 11997 11961 11998
subst 11975 11977 11914 11994 11999
refl 11971
law 12001
subst 11974 11970 11914 12000 12002
+ 11576 8
+ 5 11982
= 12004 12005
spec 11988 1 11989
spec 12006 11962 12007
subst 11969 11971 11915 12003 12008
+ 11560 11680
+ 11559 12010
+ 11908 11683
+ 11576 12012
= 12013 11982
= 12012 1
+ 4281 112
+ 11558 12016
+ 1 12017
+ 4296 12018
+ 4293 127
+ 11575 12020
+ 5 12021
+ 11577 12022
= 12023 1
+ 4296 12017
+ 1 12025
+ 11577 12021
+ 5 12027
= 12028 8
= 12027 1
+ 4296 12016
+ 11558 12031
+ 11577 12020
+ 11575 12033
= 12034 11595
+ 11577 4306
+ 4293 11610
= 12036 12037
* 112 738
+ 12039 8
+ 12039 1
+ 5 12041
= 12040 12042
all 12043
spec 34 4296 1673
spec 12044 4281 12045
spec 12038 112 12046
refl 12032
law 12048
subst 12035 12031 11961 12047 12049
+ 11577 11595
+ 11575 11610
= 12051 12052
spec 12044 11558 12045
spec 12053 12016 12054
subst 12030 12032 11962 12050 12055
refl 12026
law 12057
subst 12029 12025 11962 12056 12058
+ 11577 8
+ 5 11610
= 12060 12061
spec 12044 1 12045
spec 12062 12017 12063
subst 12024 12026 11963 12059 12064
+ 112 11680
+ 4296 12066
+ 127 11683
+ 11577 12068
= 12069 11610
= 12068 1
+ 112 11679
+ 1 12072
+ 127 11682
+ 5 12074
= 12075 8
= 12074 1
+ 112 4281
+ 11558 12078
+ 127 4293
+ 11575 12080
= 12081 11595
spec 2986 4281 2987
refl 12079
law 12084
subst 12082 12078 12016 12083 12085
+ 127 11595
+ 11575 128
= 12087 12088
spec 4068 11558 4069
spec 12089 4281 12090
subst 12077 12079 12017 12086 12091
refl 12073
law 12093
subst 12076 12072 12017 12092 12094
spec 4068 1 4069
spec 1738 11679 12096
subst 12071 12073 12018 12095 12097
refl 12067
law 12099
subst 12070 12066 12018 12098 12100
+ 11908 1
+ 11577 128
= 12102 12103
+ 12039 5
+ 12105 1
= 12106 12040
all 12107
spec 23 4296 1673
spec 12108 112 12109
spec 12104 11680 12110
subst 12015 12067 12019 12101 12111
subst 12015 12019 11963 12065 12112
refl 12011
law 12114
subst 12014 12010 11963 12113 12115
+ 11909 1
+ 11576 12102
= 12117 12118
spec 11619 11560 11620
spec 12119 11680 12120
subst 11960 12011 11964 12116 12121
subst 11960 11964 11915 12009 12122
refl 11956
law 12124
subst 11959 11955 11915 12123 12125
+ 11910 1
+ 17 12117
= 12127 12128
spec 11630 11561 11631
spec 12129 11680 12130
subst 11912 11956 11916 12126 12131
subst 11912 11916 11565 11954 12132
+ 11562 11309
+ 11910 11549
= 12135 12127
= 11549 1
* 11673 1
* 11676 5
= 12139 1
* 11672 1
+ 55 12141
* 11675 5
+ 342 12143
= 12144 1
+ 1 12141
+ 5 12143
= 12147 8
= 12143 1
* 11557 1
+ 12150 3684
* 11574 5
+ 12152 4271
= 12153 1
+ 11558 3684
+ 11575 4271
= 12156 11595
refl 12155
law 12158
subst 12157 3684 4281 4445 12159
+ 1 4271
= 12153 12161
= 12152 1
* 127 4281
* 225 4293
= 12165 1
* 4280 225
* 4296 1
* 5 3684
= 12168 12169
spec 86 1 1673
spec 85 127 12171
spec 12170 225 12172
* 2814 225
* 4261 731
= 12175 4425
refl 12174
law 12177
subst 12176 2814 4280 4404 12178
= 1 12175
* 4261 1
* 225 59
= 12181 12182
* 4271 1
* 731 59
= 12184 12185
all 12186
spec 86 127 1673
spec 12187 1 12188
spec 12183 225 12189
subst 12180 12174 12164 12190 12178
subst 12166 12174 12167 12179 12191
subst 12166 12167 11558 12173 12192
* 127 3684
* 225 4271
= 12195 3684
refl 12194
law 12197
subst 12196 3684 4281 4445 12198
* 11574 1
* 225 4268
= 12200 12201
spec 12187 225 12188
spec 12202 1 12203
subst 12163 12194 12164 12199 12204
subst 12163 12164 11558 12193 12205
refl 12151
law 12207
subst 12162 12150 11558 12206 12208
subst 12154 12155 11679 12160 12209
* 11675 1
+ 12200 4268
= 12211 12212
* 11832 1
* 11613 1
+ 12215 59
= 12214 12216
all 12217
spec 80 11557 1673
spec 12218 225 12219
spec 12213 1 12220
subst 12149 12151 11679 12210 12221
refl 12146
law 12223
subst 12148 12141 11679 12222 12224
+ 1 12143
= 12144 12226
spec 56 1 1673
refl 12142
law 12229
subst 12227 55 1 12228 12230
subst 12145 12146 11680 12225 12231
* 11676 1
+ 55 12211
= 12233 12234
spec 1815 11672 1816
spec 12235 1 12236
subst 12140 12142 11680 12232 12237
= 11549 64
subst 12239 8819 11673 11891 11552
subst 12137 12138 11680 12238 12240
refl 12134
law 12242
subst 12136 11309 11680 12241 12243
+ 1 11549
= 11555 12245
= 11546 1
= 11546 2985
= 11545 1
= 11545 70
refl 11539
law 12251
subst 12250 8819 11673 11891 12252
subst 12249 11706 11569 11751 12253
refl 11540
law 12255
subst 12248 11539 11569 12254 12256
subst 12247 11598 11562 11634 12257
+ 11540 11309
refl 12259
law 12260
subst 12246 11540 11562 12258 12261
subst 11556 12134 11907 12244 12262
subst 11556 11907 11565 12133 12263
subst 11556 11565 11533 11906 12264
subst 11548 11309 17 11554 12265
subst 11538 11540 731 11544 12266
mp 11534 11535 12267
intro 12268
mp 11531 1673 12269
intro 12270
gen 12271
mp 11526 1673 12272
intro 12273
dne 12274
mp 11523 1673 12275
intro 12276
gen 12277
mp 317 11518 12278
intro 12279
dne 12280
mp 698 11512 12281
intro 12282
intro 12283
intro 12284
gen 12285
gen 12286
gen 12287
gen 12288
gen 12289
mp 708 11505 12290
intro 12291
+ 1591 17
* 810 12293
+ 112 12294
= 12295 1
* 5 112
* 1 12297
* 17 112
* 1 12299
* 17 1639
* 1 12301
+ 17 12299
+ 5 12303
+ 12302 12304
+ 12300 12305
+ 12298 12306
+ 64 12307
* 5 12293
+ 12309 112
* 12310 223
+ 12311 17
= 1 12312
= 12312 1
+ 12302 12303
+ 12300 12315
+ 12298 12316
+ 64 12317
+ 12318 5
* 5 17
* 5 4282
* 112 127
* 5 12322
* 112 1638
* 5 12324
+ 112 12322
+ 12325 12326
+ 12323 12327
+ 12321 12328
+ 12320 12329
+ 12330 17
= 12331 1
+ 12317 5
+ 64 12333
+ 12329 17
+ 12320 12335
+ 12320 1
= 12336 12337
= 12335 1
+ 12316 5
+ 12298 12340
+ 12328 17
+ 12321 12342
+ 12321 1
= 12343 12344
= 12342 1
+ 12315 5
+ 12300 12347
+ 12327 17
+ 12323 12349
+ 12323 1
= 12350 12351
= 12349 1
+ 12303 5
+ 12302 12354
+ 12326 17
+ 12325 12356
+ 12325 1
= 12357 12358
= 12356 1
+ 5 12299
+ 17 12361
+ 112 25
+ 17 113
= 12363 12364
spec 1739 5 1740
spec 12365 12299 12366
+ 12299 5
+ 17 12368
+ 12322 17
+ 112 12370
= 12371 113
+ 12322 1
+ 1 12322
= 12373 12374
spec 15 12299 1673
spec 12375 5 12376
refl 12369
law 12378
subst 12372 12368 12361 12377 12379
+ 12326 1
+ 112 12373
= 12381 12382
spec 1761 12299 1762
spec 12383 5 12384
subst 12360 12369 12362 12380 12385
subst 12360 12362 12304 12367 12386
refl 12355
law 12388
subst 12359 12354 12304 12387 12389
+ 12327 1
+ 12325 12381
= 12391 12392
* 127 1682
* 17 12394
+ 12395 5
+ 12396 1
+ 12395 8
= 12397 12398
all 12399
spec 23 12302 1673
spec 12400 12303 12401
spec 12393 5 12402
subst 12353 12355 12305 12390 12403
refl 12348
law 12405
subst 12352 12347 12305 12404 12406
+ 12328 1
+ 12323 12391
= 12408 12409
* 17 11557
+ 12411 5
+ 12412 1
+ 12411 8
= 12413 12414
all 12415
spec 23 12300 1673
spec 12416 12315 12417
spec 12410 5 12418
subst 12346 12348 12306 12407 12419
refl 12341
law 12421
subst 12345 12340 12306 12420 12422
+ 12329 1
+ 12321 12408
= 12424 12425
* 17 4294
+ 12427 5
+ 12428 1
+ 12427 8
= 12429 12430
all 12431
spec 23 12298 1673
spec 12432 12316 12433
spec 12426 5 12434
subst 12339 12341 12307 12423 12435
refl 12334
law 12437
subst 12338 12333 12307 12436 12438
+ 12330 1
+ 12320 12424
= 12440 12441
+ 12368 1
+ 12299 8
= 12443 12444
all 12445
spec 23 64 1673
spec 12446 12317 12447
spec 12442 5 12448
subst 12332 12334 12308 12439 12449
= 12312 42
= 12311 1
+ 12300 17
+ 64 12453
* 12454 4125
+ 12323 112
+ 12320 12456
* 12457 2892
= 12458 1
+ 64 12298
+ 12460 12316
+ 12320 12321
+ 12462 1
+ 12320 12344
= 12463 12464
spec 12446 12298 12447
spec 12465 12316 12466
* 64 4125
* 12453 4125
+ 12468 12469
* 12320 2892
* 12456 2892
+ 12471 12472
= 12473 1
+ 12460 12469
+ 12462 12472
= 12476 12463
= 12472 1
+ 12300 12302
+ 12479 12303
+ 12323 12325
+ 12481 1
+ 12323 12358
= 12482 12483
spec 12416 12302 12417
spec 12484 12303 12485
* 12300 4125
* 17 4125
+ 12487 12488
* 12323 2892
* 112 2892
+ 12490 12491
= 12492 1
+ 12479 12488
+ 12481 12491
= 12495 12482
= 12491 1
+ 2837 12299
+ 2832 12322
= 12499 12374
refl 12498
law 12501
subst 12500 2837 17 2841 12502
* 112 341
+ 2832 531
= 12504 12505
* 127 8
+ 2968 2814
= 12507 12508
all 12509
spec 74 17 1673
spec 12510 51 12511
spec 12506 112 12512
subst 12497 12498 12303 12503 12513
refl 12494
law 12515
subst 12496 12488 12303 12514 12516
+ 1 12491
= 12492 12518
= 12490 1
* 12300 51
* 12300 112
+ 12521 12522
* 12323 51
* 12323 127
+ 12524 12525
= 12526 1
+ 12300 12522
+ 12323 12525
= 12529 12351
= 12525 1
* 12299 112
* 1 12532
* 12322 127
* 5 12534
= 12535 59
* 12322 1
* 112 2814
= 12537 12538
* 2968 1
* 127 59
= 12540 12541
all 12542
spec 86 17 1673
spec 12543 112 12544
spec 12539 112 12545
refl 12533
law 12547
subst 12536 12532 12301 12546 12548
* 12323 1
* 5 12537
= 12550 12551
spec 85 12299 12171
spec 12552 112 12553
subst 12531 12533 12302 12549 12554
refl 12528
law 12556
subst 12530 12522 12302 12555 12557
+ 1 12525
= 12526 12559
spec 53 12300 1673
refl 12523
law 12562
subst 12560 12521 12300 12561 12563
subst 12527 12528 12479 12558 12564
* 12323 341
+ 12524 12550
= 12566 12567
* 12411 8
* 12411 5
* 12411 1
+ 12570 12571
= 12569 12572
all 12573
spec 74 12300 1673
spec 12574 51 12575
spec 12568 112 12576
subst 12520 12523 12479 12565 12577
refl 12489
law 12579
subst 12519 12487 12479 12578 12580
subst 12493 12494 12480 12517 12581
* 12456 1
+ 12550 531
= 12583 12584
* 12412 1
+ 12571 59
= 12586 12587
all 12588
spec 80 12300 1673
spec 12589 17 12590
spec 12585 4125 12591
subst 12478 12489 12480 12582 12592
subst 12478 12480 12316 12486 12593
refl 12475
law 12595
subst 12477 12469 12316 12594 12596
+ 1 12472
= 12473 12598
= 12471 1
* 64 51
* 64 112
+ 12601 12602
* 12320 51
* 12320 127
+ 12604 12605
= 12606 1
+ 64 12602
+ 12320 12605
= 12609 12337
* 12320 1
* 5 70
= 12611 12612
spec 85 5 12171
spec 12613 112 12614
refl 12608
law 12616
subst 12610 12602 12298 12615 12617
+ 1 12605
= 12606 12619
spec 53 64 1673
refl 12603
law 12622
subst 12620 12601 64 12621 12623
subst 12607 12608 12460 12618 12624
* 12320 341
+ 12604 12611
= 12626 12627
* 12299 8
* 12299 5
* 12299 1
+ 12630 12631
= 12629 12632
all 12633
spec 74 64 1673
spec 12634 51 12635
spec 12628 112 12636
subst 12600 12603 12460 12625 12637
refl 12470
law 12639
subst 12599 12468 12460 12638 12640
subst 12474 12475 12461 12597 12641
* 12457 1
+ 12611 12583
= 12643 12644
* 12368 1
+ 12631 59
= 12646 12647
all 12648
spec 80 64 1673
spec 12649 12453 12650
spec 12645 4125 12651
subst 12459 12470 12461 12642 12652
subst 12459 12461 12318 12467 12653
* 12454 246
* 12457 223
= 12656 12643
refl 12655
law 12658
subst 12657 246 4125 4167 12659
* 1 223
= 12311 12661
= 12310 1
+ 64 12300
+ 12664 17
+ 12320 12323
+ 12666 1
+ 12320 12351
= 12667 12668
spec 12446 12300 12447
spec 12669 17 12670
= 12310 1748
= 12309 1
* 1 12361
* 5 25
+ 12320 59
= 12675 12676
spec 73 5 11769
spec 12677 12299 12678
= 12309 59
= 12293 1
= 12293 42
= 2814 4280
spec 66 112 1673
spec 12683 17 12684
refl 677
law 12686
subst 12682 587 12299 12685 12687
subst 12681 12368 12361 12377 12688
refl 680
law 12690
subst 12680 677 12361 12689 12691
subst 12673 12674 12664 12679 12692
refl 681
law 12694
subst 12672 680 12664 12693 12695
subst 12663 12665 12454 12671 12696
refl 682
law 12698
subst 12662 681 12454 12697 12699
subst 12452 12655 12455 12660 12700
subst 12452 12455 12318 12654 12701
refl 683
law 12703
subst 12451 682 12318 12702 12704
subst 12314 12319 12308 12450 12705
subst 12313 683 12308 12706 12704
+ 12302 12361
+ 12300 12708
+ 12298 12709
+ 64 12710
+ 17 12711
+ 17 12322
+ 12325 12713
+ 12323 12714
+ 12321 12715
+ 12320 12716
+ 112 12717
= 12718 1
+ 17 12710
+ 64 12720
+ 112 12716
+ 12320 12722
= 12723 12337
= 12722 1
+ 17 12709
+ 12298 12726
+ 112 12715
+ 12321 12728
= 12729 12344
= 12728 1
+ 17 12708
+ 12300 12732
+ 112 12714
+ 12323 12734
= 12735 12351
= 12734 1
+ 12302 12362
+ 112 12713
+ 12325 12739
= 12740 12358
refl 12738
law 12742
subst 12741 12362 12304 12367 12743
+ 112 12358
+ 12325 113
= 12745 12746
spec 1739 12302 1740
spec 12747 12361 12748
subst 12737 12738 12305 12744 12749
refl 12733
law 12751
subst 12736 12732 12305 12750 12752
+ 112 12351
+ 12323 113
= 12754 12755
spec 1739 12300 1740
spec 12756 12708 12757
subst 12731 12733 12306 12753 12758
refl 12727
law 12760
subst 12730 12726 12306 12759 12761
+ 112 12344
+ 12321 113
= 12763 12764
spec 1739 12298 1740
spec 12765 12709 12766
subst 12725 12727 12307 12762 12767
refl 12721
law 12769
subst 12724 12720 12307 12768 12770
+ 112 12337
+ 12320 113
= 12772 12773
spec 1739 64 1740
spec 12774 12710 12775
subst 12719 12721 12308 12771 12776
= 12295 113
= 12294 1
+ 1 1820
+ 51 12780
* 12781 12361
* 5 127
+ 5 12783
+ 51 12784
* 12785 12713
= 12786 1
+ 12298 12479
+ 64 12788
+ 12361 12789
+ 12321 12481
+ 12320 12791
+ 12713 12792
= 12793 1
+ 12302 12299
+ 12300 12795
+ 12298 12796
+ 64 12797
+ 5 12798
+ 12325 12322
+ 12323 12800
+ 12321 12801
+ 12320 12802
+ 17 12803
= 12804 1
+ 5 12797
+ 64 12806
+ 17 12802
+ 12320 12808
= 12809 12337
= 12808 1
+ 5 12796
+ 12298 12812
+ 17 12801
+ 12321 12814
= 12815 12344
= 12814 1
+ 5 12795
+ 12300 12818
+ 17 12800
+ 12323 12820
= 12821 12351
+ 17 12358
+ 12325 25
= 12823 12824
spec 11936 12302 11937
spec 12825 12299 12826
refl 12819
law 12828
subst 12822 12818 12708 12827 12829
+ 17 12351
+ 12323 25
= 12831 12832
spec 11936 12300 11937
spec 12833 12795 12834
subst 12817 12819 12709 12830 12835
refl 12813
law 12837
subst 12816 12812 12709 12836 12838
+ 17 12344
+ 12321 25
= 12840 12841
spec 11936 12298 11937
spec 12842 12796 12843
subst 12811 12813 12710 12839 12844
refl 12807
law 12846
subst 12810 12806 12710 12845 12847
+ 17 12337
+ 12320 25
= 12849 12850
spec 11936 64 11937
spec 12851 12797 12852
subst 12805 12807 12711 12848 12853
+ 12299 12789
+ 5 12855
+ 12322 12792
+ 17 12857
= 12858 25
= 12857 1
+ 12299 12788
+ 64 12861
+ 12322 12791
+ 12320 12863
= 12864 12337
= 12863 1
+ 12299 12479
+ 12298 12867
+ 12322 12481
+ 12321 12869
= 12870 12344
= 12869 1
+ 12299 12302
+ 12300 12873
+ 12322 12325
+ 12323 12875
= 12876 12351
spec 12375 12302 12376
refl 12874
law 12879
subst 12877 12873 12795 12878 12880
+ 12322 12351
+ 12323 12373
= 12882 12883
+ 11557 8
+ 11557 1
+ 5 12886
= 12885 12887
all 12888
spec 34 12299 1673
spec 12889 12300 12890
spec 12884 12302 12891
subst 12872 12874 12796 12881 12892
refl 12868
law 12894
subst 12871 12867 12796 12893 12895
+ 12322 12344
+ 12321 12373
= 12897 12898
spec 12889 12298 12890
spec 12899 12479 12900
subst 12866 12868 12797 12896 12901
refl 12862
law 12903
subst 12865 12861 12797 12902 12904
+ 12322 12337
+ 12320 12373
= 12906 12907
spec 12889 64 12890
spec 12908 12788 12909
subst 12860 12862 12798 12905 12910
refl 12856
law 12912
subst 12859 12855 12798 12911 12913
+ 12713 1
+ 17 12373
= 12915 12916
spec 11630 12299 11631
spec 12917 12789 12918
subst 12794 12856 12799 12914 12919
subst 12794 12799 12711 12854 12920
* 51 12361
* 12780 12361
+ 12922 12923
* 51 12713
* 12784 12713
+ 12925 12926
= 12927 1
+ 12361 12923
+ 12713 12926
= 12930 12915
= 12926 1
+ 12298 12302
+ 12664 12933
+ 12321 12325
+ 12666 12935
= 12936 1
+ 12300 12933
+ 64 12938
+ 12323 12935
+ 12320 12940
= 12941 12337
+ 12323 12344
+ 12321 12351
= 12943 12944
+ 12411 1
+ 5 12946
= 12414 12947
all 12948
spec 34 12300 1673
spec 12949 12298 12950
spec 12945 12302 12951
refl 12939
law 12953
subst 12942 12938 12788 12952 12954
spec 12669 12933 12670
subst 12937 12939 12789 12955 12956
* 1820 12361
+ 12674 12958
* 5 12713
* 12783 12713
+ 12960 12961
= 12962 1
+ 12664 12958
+ 12666 12961
= 12965 12667
= 12961 1
* 1820 5
* 1820 12299
+ 12968 12969
* 12783 17
* 12783 12322
+ 12971 12972
= 12973 1
+ 12298 12969
+ 12321 12972
= 12976 12344
= 12972 1
* 112 12299
* 1 12979
* 127 12322
* 5 12981
= 12982 59
= 12981 1
* 587 112
* 1591 127
= 12986 4280
refl 12985
law 12988
subst 12987 587 12299 12685 12989
= 1 12986
* 1591 1
* 127 531
= 12992 12993
all 12183
spec 86 112 1673
spec 12995 17 12996
spec 12994 112 12997
subst 12991 12985 12979 12998 12989
subst 12984 12985 12532 12990 12999
subst 12984 12532 12301 12546 13000
refl 12980
law 13002
subst 12983 12979 12301 13001 13003
* 12783 1
* 5 2814
= 13005 13006
spec 85 112 12171
spec 13007 12299 13008
subst 12978 12980 12302 13004 13009
refl 12975
law 13011
subst 12977 12969 12302 13010 13012
+ 1 12972
= 12973 13014
= 12971 1
* 1 148
* 5 146
= 13018 59
spec 12683 5 12684
refl 13017
law 13021
subst 13019 148 12297 13020 13022
spec 13007 5 13008
subst 13016 13017 12298 13023 13024
refl 12970
law 13026
subst 13015 12968 12298 13025 13027
subst 12974 12975 12933 13013 13028
* 12783 25
+ 12971 13005
= 13030 13031
* 4283 8
* 4283 5
* 4283 1
+ 13034 13035
= 13033 13036
all 13037
spec 74 1820 1673
spec 13038 5 13039
spec 13032 12299 13040
subst 12967 12970 12933 13029 13041
refl 12964
law 13043
subst 12966 12958 12933 13042 13044
+ 1 12961
= 12962 13046
refl 12959
law 13048
subst 13047 12674 12664 12679 13049
subst 12963 12964 12934 13045 13050
* 12784 1
+ 59 13005
= 13052 13053
spec 79 1820 11795
spec 13054 12361 13055
subst 12932 12959 12934 13051 13056
subst 12932 12934 12789 12957 13057
refl 12929
law 13059
subst 12931 12923 12789 13058 13060
+ 1 12926
= 12927 13062
= 12925 1
* 51 12299
+ 342 13065
* 51 12322
+ 1790 13067
= 13068 1
+ 5 13065
+ 17 13067
= 13071 25
spec 56 12299 1673
refl 13070
law 13074
subst 13072 13065 12299 13073 13075
+ 1 13067
= 13068 13077
spec 56 5 1673
refl 13066
law 13080
subst 13078 342 5 13079 13081
subst 13069 13070 12361 13076 13082
* 51 25
+ 1790 55
= 13084 13085
spec 5628 5 5629
spec 13086 12299 13087
subst 13064 13066 12361 13083 13088
refl 12924
law 13090
subst 13063 12922 12361 13089 13091
subst 12928 12929 12790 13061 13092
* 12785 1
+ 55 13052
= 13094 13095
spec 1815 12780 1816
spec 13096 12361 13097
subst 12787 12924 12790 13093 13098
subst 12787 12790 12711 12921 13099
* 12781 677
* 12785 12293
= 13102 13094
refl 13101
law 13104
subst 13103 677 12361 12689 13105
* 1 12293
= 12294 13107
= 810 1
+ 12780 51
+ 12784 51
= 13111 1
+ 51 1820
+ 1 13113
+ 5 341
= 13115 2477
spec 34 1 1673
spec 33 51 13117
spec 13116 1820 13118
+ 1820 51
+ 1 13120
+ 12783 51
+ 5 13122
= 13123 8
+ 12783 1
+ 1 12783
= 13125 13126
spec 15 1820 1673
spec 13127 51 13128
refl 13121
law 13130
subst 13124 13120 13113 13129 13131
+ 12784 1
+ 5 13125
= 13133 13134
spec 22 1820 11666
spec 13135 51 13136
subst 13112 13121 13114 13132 13137
subst 13112 13114 12781 13119 13138
s 12780
= 1 13111
+ 12780 0
s 13142
+ 12784 0
s 13144
= 13145 193
add0 12780
law 13147
refl 13143
law 13149
subst 13146 13142 12780 13148 13150
addS 12780 0
law 13152
subst 13112 13143 13140 13151 13153
refl 13110
law 13155
subst 13141 13110 13140 13154 13156
= 810 193
= 231 1
* 4125 1
* 2892 5
= 13161 1
+ 55 531
+ 342 2968
= 13164 1
+ 1 531
+ 5 2968
= 13167 8
spec 12683 1 12684
refl 13166
law 13170
subst 13168 531 1820 13169 13171
+ 1 2968
= 13164 13173
refl 13163
law 13175
subst 13174 55 1 12228 13176
subst 13165 13166 12780 13172 13177
* 2892 1
+ 55 2814
= 13179 13180
spec 1815 112 1816
spec 13181 1 13182
subst 13162 13163 12780 13178 13183
= 231 64
refl 251
law 13186
subst 13185 246 4125 4167 13187
subst 13159 13160 12780 13184 13188
refl 676
law 13190
subst 13158 251 12780 13189 13191
subst 13109 13140 13110 13157 13192
subst 13109 13110 12781 13139 13193
refl 678
law 13195
subst 13108 676 12781 13194 13196
subst 12779 13101 12782 13106 13197
subst 12779 12782 12711 13100 13198
refl 679
law 13200
subst 12778 678 12711 13199 13201
subst 12296 12712 12308 12777 13202
subst 12296 12308 683 12707 13203
gen 13204
gen 13205
gen 13206
gen 13207
mp 688 12292 13208
intro 13209
imp 657 11088
all 13211
imp 13212 89
all 13213
imp 13214 89
imp 204 13215
all 13216
spec 13216 1 1673
spec 92 1 1673
mp 92 13218 13219
intro 13220
imp 263 11088
all 13222
imp 13223 89
all 13224
imp 13225 89
imp 219 13226
imp 13216 13227
all 13228
= 7 0
imp 13230 89
all 13231
imp 13232 89
imp 13233 666
all 13234
imp 13235 89
all 13236
imp 13237 89
imp 97 13238
ind 13216
* 6 112
s 13241
* 13242 1
* 279 0
s 13244
= 13243 13245
imp 13246 89
all 13247
imp 13248 89
imp 13233 13249
all 13250
spec 13236 0 1673
spec 181 1 1673
imp 97 186
imp 10348 13254
= 419 17
imp 13256 89
all 13257
imp 13258 89
imp 108 10388
imp 13259 13260
all 13261
spec 125 193 1673
spec 13262 0 13263
spec 13255 1 13264
mp 13233 13265 1673
spec 97 1 1673
mp 97 13266 13267
mp 180 13253 13268
intro 13269
dne 13270
intro 13271
gen 13272
mp 13251 13252 13273
intro 13274
intro 13275
mp 13239 13240 13276
spec 11025 5 11026
mp 102 13278 11028
mp 219 13279 1673
mp 204 1673 13280
= 7 223
imp 13282 89
all 13283
imp 13284 89
* 10490 17
s 13286
= 11098 13287
imp 13288 89
all 13289
imp 13290 89
imp 13285 13291
all 13292
imp 13293 89
all 13294
imp 13295 89
* 618 5
= 13297 11310
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
all 13302
= 113 112
imp 13304 89
all 13305
imp 13306 89
* 733 5
= 13308 11322
imp 13309 89
all 13310
imp 13311 89
imp 13312 89
all 13313
imp 13314 89
imp 11081 13315
imp 11253 13316
imp 10488 13317
imp 10481 13318
imp 10019 10538
imp 522 13320
all 13321
* 829 5
s 11348
= 13323 13324
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
all 13329
imp 13330 89
imp 219 13331
imp 10619 13332
imp 13322 13333
imp 10534 13334
all 13335
= 341 738
imp 13337 89
all 13338
imp 13339 89
= 59 834
imp 13341 89
all 13342
imp 13343 89
imp 602 13344
imp 522 13345
all 13346
* 862 5
* 8096 1
s 13349
= 13348 13350
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
all 13355
imp 13356 89
imp 219 13357
imp 613 13358
imp 13347 13359
imp 13340 13360
all 13361
all 13362
spec 634 112 1673
spec 13363 17 13364
spec 13336 17 13365
spec 13319 5 13366
mp 598 13367 1673
mp 609 13368 1673
spec 92 17 1673
mp 13307 13369 13370
mp 884 13371 1673
= 7 226
imp 13373 89
all 13374
imp 13375 89
* 11441 17
s 13377
= 11473 13378
imp 13379 89
all 13380
imp 13381 89
imp 13376 13382
all 13383
imp 13384 89
all 13385
imp 13386 89
= 7 1082
imp 13388 89
all 13389
imp 13390 89
* 10775 1
* 10806 17
s 13393
= 13392 13394
imp 13395 89
all 13396
imp 13397 89
imp 13391 13398
all 13399
imp 13400 89
all 13401
imp 13402 89
* 127 13378
+ 13404 17
* 11441 13405
s 13406
= 11473 13407
imp 13408 89
all 13409
imp 13410 89
imp 13376 13411
all 13412
* 17 11310
+ 13414 1
spec 13401 13415 1673
* 862 1
= 13417 5
imp 13418 89
all 13419
imp 13420 89
s 11549
* 11152 13422
* 112 13422
+ 13424 5
* 10490 13425
s 13426
= 1 13407
* 11441 1
s 13429
* 127 13430
+ 13431 1
* 11441 13432
s 13433
* 11443 13430
= 13434 13435
* 10806 1
s 13437
* 5 13438
+ 13439 1
* 10806 13440
s 13441
* 10806 5
s 13443
* 13444 13438
= 13442 13445
all 13446
spec 645 10490 1673
spec 13447 112 13448
spec 13436 5 13449
refl 13427
law 13451
subst 13428 13427 13423 13450 13452
imp 6366 89
* 11443 13378
= 11473 13455
imp 13456 89
all 13457
imp 13458 89
* 10806 225
s 13460
= 13417 13461
imp 13462 89
all 13463
imp 13464 89
* 13461 5
= 13417 13466
imp 13467 89
all 13468
imp 13469 89
imp 13465 13470
= 11393 17
imp 13472 89
all 13473
imp 13474 89
= 11393 69
imp 13476 89
all 13477
imp 13478 89
imp 13475 13479
all 13480
* 193 731
s 13482
spec 542 13483 1673
spec 13481 11152 13484
spec 13471 13422 13485
= 7 225
imp 13487 89
all 13488
imp 13489 89
= 13392 13461
imp 13491 89
all 13492
imp 13493 89
imp 11470 13494
spec 13495 1 1673
spec 210 1 1673
spec 209 127 13497
spec 545 1 1673
spec 544 127 13499
mp 13376 13500 1673
mp 9867 13498 13501
mp 13454 13502 1673
mp 13490 13496 13503
mp 11477 13486 13504
mp 13459 1673 13505
intro 13506
* 10806 112
s 13508
* 13461 13509
= 13392 13510
imp 13511 89
all 13512
imp 13513 89
subst 2826 1 127 1673 2830
* 1082 834
s 13516
* 13517 1
= 13518 5
imp 13519 89
all 13520
imp 13521 89
* 13422 11152
= 1 13455
* 11443 1
* 1 11443
= 13525 13526
spec 66 11152 1673
spec 13527 13422 13528
refl 13423
law 13530
subst 13524 13423 13523 13529 13531
* 8047 1
= 13533 13378
imp 13534 89
all 13535
imp 13536 89
= 13518 13509
imp 13538 89
all 13539
imp 13540 89
* 13509 5
= 13518 13542
imp 13543 89
all 13544
imp 13545 89
imp 13541 13546
* 902 867
s 13548
* 13549 1
= 13550 17
imp 13551 89
all 13552
imp 13553 89
= 13550 69
imp 13555 89
all 13556
imp 13557 89
imp 13554 13558
all 13559
spec 542 7995 1673
spec 13560 13422 13561
spec 13547 11152 13562
* 7995 17
= 13564 13422
spec 13535 17 1673
mp 13565 13566 1673
intro 13567
mp 13537 13563 13568
subst 13522 13523 13423 13532 13569
subst 13514 127 1 13515 13570
mp 13459 1673 13571
intro 13572
mp 13454 13507 13573
intro 13574
dne 13575
subst 13421 13423 13427 13453 13576
intro 13577
gen 13578
mp 13413 13416 13579
intro 13580
mp 13403 1673 13581
intro 13582
gen 13583
mp 13300 1673 13584
intro 13585
dne 13586
mp 13387 1673 13587
intro 13588
gen 13589
mp 13303 13372 13590
intro 13591
dne 13592
mp 13296 1673 13593
intro 13594
gen 13595
mp 13214 13281 13596
intro 13597
dne 13598
intro 13599
intro 13600
gen 13601
mp 13229 13277 13602
mp 13217 13221 13603
intro 13604
intro 13605
gen 13606
gen 13607
mp 675 13210 13608
intro 13609
s 148
* 17 13611
+ 13612 5
* 112 13613
s 13614
= 13615 1
* 17 17
* 5 13617
* 1 13618
* 1 17
+ 13620 12320
+ 13619 13621
+ 51 13622
s 587
* 13624 13611
= 1 13625
= 13625 1
+ 51 12320
+ 51 13620
* 13628 13629
+ 51 12299
+ 51 12297
* 13631 13632
= 13633 1
+ 13619 12320
+ 13629 13635
* 5 12301
+ 13637 12299
+ 13632 13638
= 13639 1
+ 13620 13635
+ 51 13641
+ 12297 13638
+ 51 13643
= 13644 341
+ 13637 1
+ 12297 13646
+ 12297 1
+ 13637 13648
= 13647 13649
+ 4282 8
+ 4282 1
+ 5 13652
= 13651 13653
all 13654
spec 34 13620 1673
spec 13655 13619 13656
spec 13650 12320 13657
refl 13642
law 13659
subst 13645 13641 13622 13658 13660
+ 13632 1
+ 51 13648
= 13662 13663
spec 2479 13620 2480
spec 13664 13635 13665
subst 13640 13642 13623 13661 13666
* 51 13629
* 12320 13629
+ 13668 13669
* 51 13632
* 12299 13632
+ 13671 13672
= 13673 1
+ 13629 13669
+ 13632 13672
= 13676 13662
= 13672 1
+ 12320 13619
+ 12299 1
+ 1 12299
= 13680 13681
spec 15 12320 1673
spec 13682 13619 13683
* 12320 13620
+ 12604 13685
* 12299 51
* 12299 12297
+ 13687 13688
= 13689 1
+ 12320 13685
+ 12299 13688
= 13692 13680
= 13688 1
* 1 13617
* 5 13695
* 5 1639
* 17 13697
= 13698 1
* 64 13617
spec 12613 13617 12614
* 59 13617
* 69 1639
* 1 1639
= 13703 13704
= 70 13620
spec 66 5 1673
spec 13706 1 13707
refl 13702
law 13709
subst 13705 59 64 13708 13710
= 1 13703
* 148 1
* 112 59
= 13713 13714
all 13715
spec 86 5 1673
spec 13716 1 13717
spec 84 13617 13718
subst 13712 13702 13696 13719 13710
subst 13699 13702 13700 13711 13720
subst 13699 13700 13619 13701 13721
* 17 13620
* 5 13723
* 112 12297
* 17 13725
= 13726 70
= 13725 1
* 13620 17
* 12297 1
* 5 531
= 13730 13731
spec 85 17 12171
spec 13732 17 13733
* 70 17
* 148 112
= 13736 1820
= 531 1820
spec 66 17 1673
spec 13738 1 13739
refl 13735
law 13741
subst 13737 70 13620 13740 13742
= 1 13736
spec 12543 1 12544
spec 13715 17 13745
subst 13744 13735 13723 13746 13742
subst 13728 13735 13729 13743 13747
subst 13728 13729 13695 13734 13748
refl 13724
law 13750
subst 13727 13723 13695 13749 13751
* 17 531
= 12631 13753
spec 13716 17 13717
spec 13754 13620 13755
subst 13694 13724 13696 13752 13756
subst 13694 13696 13619 13722 13757
refl 13691
law 13759
subst 13693 13685 13619 13758 13760
+ 1 13688
= 13689 13762
spec 53 12320 1673
refl 13686
law 13765
subst 13763 12604 12320 13764 13766
subst 13690 13691 13679 13761 13767
* 12299 341
+ 13687 12631
= 13769 13770
* 12322 8
* 12322 5
+ 13773 12537
= 13772 13774
all 13775
spec 74 12320 1673
spec 13776 51 13777
spec 13771 13620 13778
subst 13678 13686 13679 13768 13779
subst 13678 13679 13635 13684 13780
refl 13675
law 13782
subst 13677 13669 13635 13781 13783
+ 1 13672
= 13673 13785
= 13671 1
* 51 13620
+ 5475 13788
* 51 12297
+ 5475 13790
= 13791 1
+ 51 13788
+ 51 13790
= 13794 341
spec 56 13620 1673
refl 13793
law 13797
subst 13795 13788 13620 13796 13798
+ 1 13790
= 13791 13800
refl 13789
law 13802
subst 13801 5475 51 5571 13803
subst 13792 13793 13629 13799 13804
spec 5624 13620 5630
subst 13787 13789 13629 13805 13806
refl 13670
law 13808
subst 13786 13668 13629 13807 13809
subst 13674 13675 13636 13784 13810
* 13631 1
+ 55 12631
= 13812 13813
spec 1815 12320 1816
spec 13814 13629 13815
subst 13634 13670 13636 13811 13816
subst 13634 13636 13623 13667 13817
* 13628 636
* 13631 13611
= 13820 13812
= 13611 1
+ 13620 51
+ 1 12297
= 13648 13824
spec 15 13620 1673
spec 13825 51 13826
s 13620
+ 12297 51
= 1 13829
= 13829 1
+ 13620 0
s 13832
+ 12297 0
s 13834
= 13835 193
add0 13620
law 13837
refl 13833
law 13839
subst 13836 13832 13620 13838 13840
addS 13620 0
law 13842
subst 13831 13833 13828 13841 13843
refl 13823
law 13845
subst 13830 13823 13828 13844 13846
= 13611 193
refl 636
law 13849
subst 13848 70 13620 13740 13850
subst 13822 13828 13823 13847 13851
subst 13822 13823 13629 13827 13852
refl 13819
law 13854
subst 13821 636 13629 13853 13855
* 1 13611
= 13625 13857
= 13624 1
+ 12320 51
spec 13682 51 13683
s 12320
+ 12299 51
= 1 13863
= 13863 1
+ 12320 0
s 13866
+ 12299 0
s 13868
= 13869 193
add0 12320
law 13871
refl 13867
law 13873
subst 13870 13866 12320 13872 13874
addS 12320 0
law 13876
subst 13865 13867 13862 13875 13877
refl 13860
law 13879
subst 13864 13860 13862 13878 13880
= 13624 193
spec 13738 5 13739
refl 641
law 13884
subst 13882 69 12320 13883 13885
subst 13859 13862 13860 13881 13886
subst 13859 13860 13628 13861 13887
refl 642
law 13889
subst 13858 641 13628 13888 13890
subst 13627 13819 13630 13856 13891
subst 13627 13630 13623 13818 13892
subst 13626 642 13623 13893 13890
+ 13622 51
+ 12297 12299
+ 13637 13896
+ 13897 51
= 13898 1
+ 51 13621
+ 13619 13900
+ 13637 341
+ 51 13646
= 13902 13903
* 17 12324
+ 13905 8
+ 13905 1
+ 5 13907
= 13906 13908
all 13909
spec 34 13619 1673
spec 13910 51 13911
spec 13904 13621 13912
+ 13621 51
+ 13619 13914
+ 13896 51
+ 13637 13916
= 13917 13646
= 13916 1
+ 13620 13628
+ 12297 341
= 13921 13663
spec 13655 51 13656
spec 13922 12320 13923
+ 13620 13860
+ 12297 13863
= 13926 13648
refl 13925
law 13928
subst 13927 13860 13628 13861 13929
+ 13896 1
+ 12297 13680
= 13931 13932
+ 4282 5
+ 13934 1
= 13935 13651
all 13936
spec 23 13620 1673
spec 13937 12320 13938
spec 13933 51 13939
subst 13919 13925 13920 13930 13940
subst 13919 13920 13900 13924 13941
refl 13915
law 13943
subst 13918 13914 13900 13942 13944
+ 13897 1
+ 13637 13931
= 13946 13947
+ 13905 5
+ 13949 1
= 13950 13906
all 13951
spec 23 13619 1673
spec 13952 13621 13953
spec 13948 51 13954
subst 13899 13915 13901 13945 13955
subst 13899 13901 13623 13913 13956
s 13622
= 1 13898
+ 13622 0
s 13960
+ 13897 0
s 13962
= 13963 193
add0 13622
law 13965
refl 13961
law 13967
subst 13964 13960 13622 13966 13968
addS 13622 0
law 13970
subst 13899 13961 13958 13969 13971
refl 13895
law 13973
subst 13959 13895 13958 13972 13974
= 13615 193
= 13614 1
* 1 12320
+ 13978 5
+ 1 13979
* 17 13980
* 5 12299
+ 13982 17
+ 5 13983
* 112 13984
= 13985 1
* 17 13979
+ 70 13987
* 112 13983
+ 148 13989
= 13990 1
+ 13620 13987
+ 12297 13989
= 13993 13648
= 13989 1
* 17 13978
+ 13996 69
* 112 13982
+ 13998 587
= 13999 1
+ 13619 69
+ 13637 587
= 14002 13646
refl 14001
law 14004
subst 14003 69 12320 13883 14005
+ 1 587
= 13999 14007
= 13998 1
* 17 12320
* 1 14010
* 5 12979
= 14012 59
= 12979 1
* 12320 17
spec 13754 17 13755
* 69 17
= 12985 1820
refl 14017
law 14019
subst 14018 69 12320 13883 14020
= 1 12985
* 587 1
* 112 70
= 14023 14024
spec 12543 5 12544
spec 14025 17 14026
subst 14022 14017 14010 14027 14020
subst 14014 14017 14015 14021 14028
subst 14014 14015 13618 14016 14029
refl 14011
law 14031
subst 14013 14010 13618 14030 14032
* 13620 12320
spec 13732 12320 13733
* 70 12320
* 148 12299
= 14037 12300
refl 14036
law 14039
subst 14038 70 13620 13740 14040
= 1 14037
spec 13715 12320 13745
subst 14042 14036 13996 14043 14040
subst 14009 14036 14034 14041 14044
subst 14009 14034 14011 14035 14045
subst 14009 14011 13619 14033 14046
refl 13997
law 14048
subst 14008 13996 13619 14047 14049
subst 14000 14001 13635 14006 14050
+ 13982 1
* 112 14052
+ 13998 531
= 14053 14054
spec 12510 13978 12511
spec 14055 5 14056
subst 13995 13997 13635 14051 14057
refl 13992
law 14059
subst 13994 13987 13635 14058 14060
+ 1 13989
= 13990 14062
refl 13988
law 14064
subst 14063 70 13620 13740 14065
subst 13991 13992 13641 14061 14066
spec 12510 1 12511
spec 11731 13979 14068
subst 13986 13988 13641 14067 14069
subst 13986 13641 13622 13658 14070
= 13614 531
= 13613 1
+ 13979 1
+ 13983 5
= 14075 1
+ 13978 13
+ 13982 8
+ 5 14052
= 14078 14079
* 17 12322
+ 14081 8
+ 14081 1
+ 5 14083
= 14082 14084
all 14085
spec 34 13978 1673
spec 14086 1 14087
spec 14080 5 14088
+ 13978 8
+ 13982 18
= 14091 14052
refl 14090
law 14093
subst 14092 8 13 11896 14094
+ 13983 1
+ 13982 25
= 14096 14097
+ 14081 5
+ 14099 1
= 14100 14082
all 14101
spec 23 13978 1673
spec 14102 5 14103
spec 14098 1 14104
subst 14076 14090 14077 14095 14105
subst 14076 14077 13980 14089 14106
= 13613 13
= 13612 1
* 5 13629
* 17 13632
= 14111 1
+ 5 13978
spec 11059 13978 11060
* 5 13620
+ 11716 14115
* 17 12297
+ 2837 14117
= 14118 1
+ 5 14115
+ 17 14117
= 14121 25
= 14117 1
* 64 17
spec 12613 17 12614
* 59 17
* 69 112
= 14127 1820
refl 14126
law 14129
subst 14128 59 64 13708 14130
= 1 14127
spec 84 17 13718
subst 14132 14126 14115 14133 14130
subst 14123 14126 14124 14131 14134
subst 14123 14124 13978 14125 14135
refl 14120
law 14137
subst 14122 14115 13978 14136 14138
+ 1 14117
= 14118 14140
refl 14116
law 14142
subst 14141 11716 5 11741 14143
subst 14119 14120 14113 14139 14144
spec 11748 13620 11749
subst 14112 14116 14113 14145 14146
subst 14112 14113 13979 14114 14147
= 13612 70
refl 637
law 14150
subst 14149 636 13629 13853 14151
subst 14109 14110 13979 14148 14152
refl 638
law 14154
subst 14108 637 13979 14153 14155
subst 14073 14074 13980 14107 14156
refl 639
law 14158
subst 14072 638 13980 14157 14159
subst 13977 13981 13622 14071 14160
refl 640
law 14162
subst 13976 639 13622 14161 14163
subst 13616 13958 13895 13975 14164
subst 13616 13895 13623 13957 14165
subst 13616 13623 642 13894 14166
gen 14167
gen 14168
gen 14169
mp 646 13610 14170
intro 14171
* 6990 5
* 7995 1
s 14174
= 14173 14175
imp 14176 89
all 14177
imp 14178 89
imp 14179 89
all 14180
imp 14181 89
= 58 225
imp 14183 89
all 14184
spec 10487 193 1673
spec 490 1 1673
mp 490 14186 14187
= 113 127
imp 14189 89
all 14190
imp 14191 89
imp 780 186
imp 10310 14193
spec 13262 17 13263
spec 14194 112 14195
+ 193 5
= 14197 17
spec 655 5 1673
+ 6 17
= 14200 1
+ 51 13
+ 168 5
= 1 14203
= 14203 1
+ 1731 5
= 14206 1
+ 51 18
= 14208 341
refl 2477
law 14210
subst 14209 8 13 11896 14211
+ 1731 1
+ 51 25
= 14213 14214
spec 2479 5 2480
spec 14215 1 14216
subst 14207 2477 14202 14212 14217
= 14203 13
= 168 1
+ 5 51
spec 11059 51 11060
= 1 1743
= 1743 1
+ 5 0
s 14225
+ 17 0
s 14227
= 14228 193
add0 5
law 14230
refl 14226
law 14232
subst 14229 14225 5 14231 14233
addS 5 0
law 14235
subst 14224 14226 6 14234 14236
refl 14221
law 14238
subst 14223 14221 6 14237 14239
subst 14220 14221 1811 14222 14240
refl 7
law 14242
subst 14219 6 1811 14241 14243
subst 14205 2476 14202 14218 14244
subst 14204 7 14202 14245 14243
+ 341 5
spec 2479 1 2480
spec 2478 5 14248
= 14200 42
= 6 1
spec 15 1 1673
spec 14 51 14252
= 1 14221
= 14221 1
s 5592
= 14226 193
add0 1
law 14258
refl 14256
law 14260
subst 14257 5592 1 14259 14261
addS 1 0
law 14263
subst 14255 14256 193 14262 14264
refl 5751
law 14266
subst 14254 5751 193 14265 14267
subst 14251 5751 341 14253 14268
refl 14197
law 14270
subst 14250 193 341 14269 14271
subst 14201 14247 14202 14249 14272
subst 14201 14202 7 14246 14273
subst 14201 7 17 1673 14274
mp 14198 14199 14275
intro 14276
mp 657 14196 14277
mp 14192 14278 1673
mp 11081 14188 14279
* 7072 5
s 13533
= 14281 14282
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
all 14287
imp 14288 89
* 6990 1
* 6989 6989
* 6989 14291
s 14292
= 14290 14293
imp 14294 89
all 14295
= 341 6989
imp 14297 89
all 14298
imp 14299 89
spec 585 614 1673
= 341 231
imp 14302 89
all 14303
imp 14304 89
imp 522 14305
imp 11257 14306
spec 529 168 1673
spec 14307 225 14308
mp 5809 14309 5838
mp 10534 14310 1673
mp 14300 14301 14311
* 7126 5
s 13518
= 14313 14314
imp 14315 89
all 14316
imp 14317 89
imp 14318 89
all 14319
imp 14320 89
* 223 17
* 223 7071
* 14322 14323
+ 14324 5
* 7072 14325
= 14326 14282
imp 14327 89
all 14328
imp 14329 89
* 246 6989
* 1686 14331
+ 14332 1
spec 14319 14333 1673
* 6990 14333
* 7995 14332
s 14336
= 14335 14337
spec 14328 14332 1673
= 14326 1
* 6990 14332
+ 14341 14290
* 7072 14324
+ 14343 14281
= 14344 1
+ 14341 14293
* 7071 7071
* 7071 14347
s 14348
+ 14343 14349
= 14350 1
* 732 14332
s 14352
+ 14341 14353
* 8614 14324
s 14355
+ 14343 14356
= 14357 1
+ 6990 732
* 14359 14332
s 14360
+ 7072 8614
* 14362 14324
s 14363
* 1 14324
s 14365
= 14364 14366
= 1 8047
= 8047 1
+ 246 168
* 14370 731
s 14371
+ 223 246
* 14373 738
s 14374
= 14375 1
+ 6989 732
s 14377
= 1 14362
+ 7072 1
+ 7071 1
s 14381
= 14380 14382
spec 11 6989 1673
spec 14383 732 14384
refl 14359
law 14386
subst 14379 14359 14378 14385 14387
= 14375 193
* 14373 1
+ 234 251
= 14390 14391
+ 226 5
* 14393 1
* 226 1
+ 14395 59
= 14394 14396
all 14397
spec 80 246 1673
spec 14398 168 14399
spec 14392 731 14400
refl 14372
law 14402
subst 14389 14371 14377 14401 14403
subst 14376 14378 14359 14388 14404
* 1 738
s 14406
= 8047 14407
+ 246 17
s 14409
= 1 14373
addS 246 17
law 14412
refl 14370
law 14414
subst 14411 14370 14410 14413 14415
= 226 193
+ 223 112
= 1 14418
refl 14409
law 14420
subst 14419 14409 127 1673 14421
refl 223
law 14423
subst 14417 127 14409 14422 14424
subst 2891 14410 14370 14416 14425
refl 7995
law 14427
subst 14408 223 14370 14426 14428
subst 14369 14372 14359 14405 14429
subst 14368 7995 14359 14430 14428
refl 14361
law 14432
subst 14367 14359 7995 14431 14433
+ 14341 14352
s 14435
+ 14343 14355
s 14437
= 14438 193
= 1 14363
* 14362 1
* 7072 1
* 8614 1
+ 14442 14443
= 14441 14444
+ 7126 5
* 14446 1
* 7126 1
+ 14448 59
= 14447 14449
all 14450
spec 80 6990 1673
spec 14451 732 14452
spec 14445 14332 14453
refl 14360
law 14455
subst 14440 14360 14435 14454 14456
refl 14436
law 14458
subst 14439 14435 14360 14457 14459
addS 14341 14352
law 14461
subst 14358 14436 14361 14460 14462
subst 14358 14361 14337 14434 14463
+ 14343 193
= 14350 14465
= 1 14355
= 14355 1
* 168 1686
* 731 14331
* 14469 14470
* 738 14323
* 1 14472
= 14473 14348
* 246 14322
= 1 14475
= 14475 1
* 168 5
* 246 14478
* 246 17
* 223 14480
= 14481 234
refl 14479
law 14483
subst 14482 14478 731 1673 14484
+ 13982 12297
+ 12320 14486
+ 5 14487
= 1 14481
= 14481 1
+ 5 12320
* 4125 14491
* 2892 12303
= 14493 1
+ 14491 14486
+ 12303 1
+ 17 13680
= 14496 14497
spec 11630 12320 11631
spec 14498 14486 14499
* 51 14491
* 112 14491
+ 14501 14502
* 51 12303
* 127 12303
+ 14504 14505
= 14506 1
+ 14491 14502
+ 12303 14505
= 14509 14496
= 14505 1
+ 12297 13982
+ 1 4282
= 13652 14513
spec 15 12297 1673
spec 14514 13982 14515
* 112 12320
+ 148 14517
* 127 12299
+ 146 14519
= 14520 1
+ 12297 14517
+ 4282 14519
= 14523 13652
= 14519 1
* 5 587
* 17 1591
= 14527 70
refl 14526
law 14529
subst 14528 587 12299 12685 14530
* 12297 17
* 4282 1
* 17 2814
= 14533 14534
spec 13716 112 13717
spec 14535 17 14536
* 148 17
* 146 112
= 14539 1820
refl 14538
law 14541
subst 14540 148 12297 13020 14542
= 1 14539
* 146 1
* 127 70
= 14545 14546
spec 12995 5 12996
spec 14547 17 14548
subst 14544 14538 14517 14549 14542
subst 14525 14538 14532 14543 14550
subst 14525 14532 14526 14537 14551
subst 14525 14526 13982 14531 14552
refl 14522
law 14554
subst 14524 14517 13982 14553 14555
+ 1 14519
= 14520 14557
refl 14518
law 14559
subst 14558 148 12297 13020 14560
subst 14521 14522 14512 14556 14561
* 127 25
+ 146 2814
= 14563 14564
all 4411
spec 74 112 1673
spec 14566 5 14567
spec 14565 12320 14568
subst 14511 14518 14512 14562 14569
subst 14511 14512 14486 14516 14570
refl 14508
law 14572
subst 14510 14502 14486 14571 14573
+ 1 14505
= 14506 14575
= 14504 1
* 51 12320
+ 342 14578
+ 1790 13065
= 14580 1
+ 5 14578
+ 17 13065
= 14583 25
spec 56 12320 1673
refl 14582
law 14586
subst 14584 14578 12320 14585 14587
+ 1 13065
= 14580 14589
refl 14579
law 14591
subst 14590 342 5 13079 14592
subst 14581 14582 14491 14588 14593
spec 13086 12320 13087
subst 14577 14579 14491 14594 14595
refl 14503
law 14597
subst 14576 14501 14491 14596 14598
subst 14507 14508 14495 14574 14599
spec 13181 14491 13182
subst 14494 14503 14495 14600 14601
subst 14494 14495 14488 14500 14602
* 4125 14478
* 2892 14480
= 14605 13179
= 14480 1
* 1731 5
* 4125 17
= 14609 1
+ 342 69
+ 1790 587
= 14612 1
+ 5 69
+ 17 587
= 14615 25
refl 14614
law 14617
subst 14616 69 12320 13883 14618
= 14612 14007
refl 14611
law 14621
subst 14620 342 5 13079 14622
subst 14613 14614 14491 14619 14623
= 13160 13163
spec 1815 17 1816
spec 14625 5 14626
subst 14610 14611 14491 14624 14627
= 14480 13620
= 246 1
= 1 1745
= 1745 1
= 4154 193
add0 17
law 14634
refl 14228
law 14636
subst 14633 14227 17 14635 14637
addS 17 0
law 14639
subst 14632 14228 168 14638 14640
refl 1743
law 14642
subst 14631 1743 168 14641 14643
subst 14630 1743 1731 1751 14644
refl 14478
law 14646
subst 14629 168 1731 14645 14647
subst 14607 14608 14491 14628 14648
refl 14604
law 14650
subst 14606 14478 14491 14649 14651
* 1 14480
= 14481 14653
subst 14654 246 4125 4167 14484
subst 14490 14604 14492 14652 14655
subst 14490 14492 14488 14603 14656
subst 14489 14479 14488 14657 14484
+ 5 12297
* 1731 14659
+ 17 4282
* 4125 14661
= 14662 1
+ 12320 13982
+ 14659 14664
+ 12299 14081
+ 14661 14666
= 14667 1
+ 12297 14664
+ 5 14669
+ 4282 14666
+ 17 14671
= 14672 25
= 14671 1
+ 12320 14512
+ 4282 14081
+ 12299 14676
= 14677 13680
refl 14675
law 14679
subst 14678 14512 14486 14516 14680
+ 4282 13680
+ 12299 13652
= 14682 14683
+ 4294 8
+ 5 4324
= 14685 14686
all 14687
spec 34 12297 1673
spec 14688 12320 14689
spec 14684 13982 14690
subst 14674 14675 14487 14681 14691
refl 14670
law 14693
subst 14673 14669 14487 14692 14694
+ 14661 1
+ 17 13652
= 14696 14697
spec 11630 12297 11631
spec 14698 14664 14699
subst 14668 14670 14488 14695 14700
* 51 14659
* 17 14659
+ 14702 14703
* 51 14661
* 112 14661
+ 14705 14706
= 14707 1
+ 14659 14703
+ 14661 14706
= 14710 14696
= 14706 1
+ 69 14117
* 112 4282
+ 587 14714
= 14715 1
+ 12320 14117
+ 12299 14714
= 14718 13680
= 14714 1
* 12320 112
spec 13754 112 13755
* 587 127
= 14723 4280
refl 14127
law 14725
subst 14724 69 12320 13883 14726
= 1 14723
spec 14025 112 14026
subst 14728 14127 14117 14729 14726
subst 14720 14127 14721 14727 14730
subst 14720 14721 13982 14722 14731
refl 14717
law 14733
subst 14719 14117 13982 14732 14734
+ 1 14714
= 14715 14736
refl 14713
law 14738
subst 14737 69 12320 13883 14739
subst 14716 14717 14664 14735 14740
* 112 25
+ 587 531
= 14742 14743
spec 12510 5 12511
spec 14744 12297 14745
subst 14712 14713 14664 14741 14746
refl 14709
law 14748
subst 14711 14703 14664 14747 14749
+ 1 14706
= 14707 14751
= 14705 1
+ 342 13790
* 51 4282
+ 1790 14755
= 14756 1
+ 5 13790
+ 17 14755
= 14759 25
spec 56 12297 1673
refl 14758
law 14762
subst 14760 13790 12297 14761 14763
+ 1 14755
= 14756 14765
refl 14754
law 14767
subst 14766 342 5 13079 14768
subst 14757 14758 14659 14764 14769
spec 13086 12297 13087
subst 14753 14754 14659 14770 14771
refl 14704
law 14773
subst 14752 14702 14659 14772 14774
subst 14708 14709 14665 14750 14775
spec 14625 14659 14626
subst 14663 14704 14665 14776 14777
subst 14663 14665 14488 14701 14778
* 1731 1686
* 4125 14322
= 14781 13160
= 14322 1
* 4125 5
* 2892 17
= 14785 1
+ 342 148
+ 1790 146
= 14788 1
+ 5 148
+ 17 146
= 14791 25
refl 14790
law 14793
subst 14792 148 12297 13020 14794
+ 1 146
= 14788 14796
refl 14787
law 14798
subst 14797 342 5 13079 14799
subst 14789 14790 14659 14795 14800
spec 13181 5 13182
subst 14786 14787 14659 14801 14802
= 14322 13620
refl 1686
law 14805
subst 14804 246 4125 4167 14806
subst 14783 14784 14659 14803 14807
refl 14780
law 14809
subst 14782 1686 14659 14808 14810
* 1 14322
= 14475 14812
refl 14469
law 14814
subst 14813 168 1731 14645 14815
subst 14477 14780 14660 14811 14816
subst 14477 14660 14488 14779 14817
subst 14477 14488 14479 14658 14818
subst 14477 14479 6989 14485 14819
subst 14476 14469 6989 14820 14815
* 7071 1
= 14822 14348
= 1 14472
= 14472 1
* 731 246
* 14826 6989
* 738 223
* 14828 7071
* 1 7071
= 14829 14830
= 4588 14406
spec 66 731 1673
spec 14832 246 14833
refl 14827
law 14835
subst 14831 14826 6989 14834 14836
= 1 14829
* 14828 1
* 738 234
= 14839 14840
* 834 5
* 14842 1
* 834 59
= 14843 14844
all 14845
spec 86 731 1673
spec 14846 246 14847
spec 14841 6989 14848
subst 14838 14827 14470 14849 14836
subst 14825 14827 14291 14837 14850
refl 14470
law 14852
subst 14824 14470 14291 14851 14853
refl 14292
law 14855
subst 14823 14291 14470 14854 14856
subst 14474 6989 14469 14821 14857
* 14322 1
* 8614 14859
* 14475 4588
= 14860 14861
* 8633 59
* 834 1
* 231 14864
= 14863 14865
all 14866
* 6798 59
* 950 70
= 14868 14869
all 14870
all 14871
spec 593 168 1673
spec 14872 731 14873
spec 14867 1686 14874
spec 14862 14331 14875
subst 14468 14471 14292 14858 14876
refl 14352
law 14878
subst 14467 14352 14292 14877 14879
refl 14346
law 14881
subst 14466 14292 14352 14880 14882
subst 14351 14354 14337 14464 14883
+ 14343 1
= 14344 14885
refl 14342
law 14887
subst 14886 14290 14293 1673 14888
subst 14345 14346 14337 14884 14889
+ 14324 1
* 7072 14891
+ 14343 14442
= 14892 14893
* 7126 8
+ 14313 14448
= 14895 14896
all 14897
spec 74 6990 1673
spec 14898 14332 14899
spec 14894 1 14900
subst 14340 14342 14337 14890 14901
mp 14338 14339 14902
intro 14903
mp 14330 14334 14904
intro 14905
mp 14321 1673 14906
intro 14907
gen 14908
mp 14296 14312 14909
intro 14910
dne 14911
mp 14289 1673 14912
intro 14913
gen 14914
mp 14185 14280 14915
intro 14916
dne 14917
mp 14182 1673 14918
intro 14919
gen 14920
mp 218 1673 14921
intro 14922
dne 14923
intro 14924
intro 14925
intro 14926
intro 14927
gen 14928
gen 14929
gen 14930
gen 14931
mp 635 14172 14932
intro 14933
* 1591 69
= 14935 1
* 112 83
* 112 69
* 127 14938
= 14939 1
* 112 12612
* 146 148
= 1 14942
spec 14547 70 14548
refl 589
law 14945
subst 14943 589 14941 14944 14946
= 14939 2814
= 14938 1
* 17 148
= 1 14950
= 14950 1
= 14950 70
refl 12612
law 14954
subst 14953 70 13620 13740 14955
subst 14952 14115 13978 14136 14956
subst 14951 12612 13978 14957 14955
* 17 64
= 14517 1
* 1 69
= 14526 59
refl 14961
law 14963
subst 14962 69 12320 13883 14964
* 13620 5
spec 13732 5 13733
* 70 5
= 14538 13620
refl 14968
law 14970
subst 14969 70 13620 13740 14971
= 1 14538
spec 13715 5 13745
subst 14973 14968 14959 14974 14971
subst 14960 14968 14966 14972 14975
subst 14960 14966 14961 14967 14976
subst 14960 14961 13978 14965 14977
= 14938 531
refl 83
law 14980
subst 14979 59 64 13708 14981
subst 14949 14959 13978 14978 14982
subst 14949 13978 12612 14958 14983
refl 14937
law 14985
subst 14948 83 12612 14984 14986
subst 14940 14941 589 14947 14987
spec 12994 59 12997
subst 14936 14937 589 14988 14989
gen 14990
gen 14991
gen 14992
gen 14993
mp 594 14934 14994
intro 14995
spec 576 1 1673
mp 522 14997 1673
* 168 1
* 17 13617
s 15000
= 14999 15001
imp 15002 89
all 15003
imp 15004 89
s 59
* 6 15006
= 15007 580
spec 15003 15006 1673
s 64
* 193 15010
* 1 1
* 1 15012
s 15013
= 15011 15014
subst 2817 5 193 1673 2821
* 6 5
s 15017
* 9109 15018
= 15019 1
+ 15012 15013
+ 15012 15021
+ 15012 15022
+ 1 15023
+ 1 15024
+ 1 15025
+ 51 15026
+ 51 15027
* 193 193
* 193 15029
s 15030
* 6 6
* 6 15032
s 15033
= 1 15034
= 15034 1
+ 15027 51
+ 578 579
+ 578 15038
+ 578 15039
+ 5 15040
+ 5 15041
+ 5 15042
+ 51 15043
+ 15044 51
= 15045 1
+ 15026 51
+ 51 15047
+ 15043 51
+ 51 15049
= 15050 341
= 15049 1
+ 51 15025
+ 1 15053
spec 13116 15025 13118
+ 15025 51
+ 1 15056
+ 15042 51
+ 5 15058
= 15059 8
= 15058 1
+ 51 15024
+ 1 15062
spec 13116 15024 13118
+ 15024 51
+ 1 15065
+ 15041 51
+ 5 15067
= 15068 8
= 15067 1
+ 51 15023
+ 1 15071
spec 13116 15023 13118
+ 15023 51
+ 1 15074
+ 15040 51
+ 5 15076
= 15077 8
= 15076 1
+ 51 15022
+ 15012 15080
+ 578 341
+ 578 1
+ 51 15083
= 15082 15084
+ 13617 8
+ 13617 1
+ 5 15087
= 15086 15088
all 15089
spec 34 15012 1673
spec 15090 51 15091
spec 15085 15022 15092
+ 15022 51
+ 15012 15094
+ 15039 51
+ 578 15096
= 15097 15083
= 15096 1
+ 51 15021
+ 15012 15100
spec 15085 15021 15092
+ 15021 51
+ 15012 15103
+ 15038 51
+ 578 15105
= 15106 15083
= 15105 1
+ 51 15013
+ 15012 15109
spec 15085 15013 15092
+ 15013 51
+ 15012 15112
+ 579 51
+ 578 15114
= 15115 15083
+ 579 1
+ 1 579
= 15117 15118
spec 15 15013 1673
spec 15119 51 15120
refl 15113
law 15122
subst 15116 15112 15109 15121 15123
+ 15038 1
+ 578 15117
= 15125 15126
+ 13617 5
+ 15128 1
= 15129 15086
all 15130
spec 23 15012 1673
spec 15131 15013 15132
spec 15127 51 15133
subst 15108 15113 15110 15124 15134
subst 15108 15110 15100 15111 15135
refl 15104
law 15137
subst 15107 15103 15100 15136 15138
+ 15039 1
+ 578 15125
= 15140 15141
spec 15131 15021 15132
spec 15142 51 15143
subst 15099 15104 15101 15139 15144
subst 15099 15101 15080 15102 15145
refl 15095
law 15147
subst 15098 15094 15080 15146 15148
+ 15040 1
+ 578 15140
= 15150 15151
spec 15131 15022 15132
spec 15152 51 15153
subst 15079 15095 15081 15149 15154
subst 15079 15081 15071 15093 15155
refl 15075
law 15157
subst 15078 15074 15071 15156 15158
+ 15041 1
+ 5 15150
= 15160 15161
spec 22 15023 11666
spec 15162 51 15163
subst 15070 15075 15072 15159 15164
subst 15070 15072 15062 15073 15165
refl 15066
law 15167
subst 15069 15065 15062 15166 15168
+ 15042 1
+ 5 15160
= 15170 15171
spec 22 15024 11666
spec 15172 51 15173
subst 15061 15066 15063 15169 15174
subst 15061 15063 15053 15064 15175
refl 15057
law 15177
subst 15060 15056 15053 15176 15178
+ 15043 1
+ 5 15170
= 15180 15181
spec 22 15025 11666
spec 15182 51 15183
subst 15052 15057 15054 15179 15184
subst 15052 15054 15027 15055 15185
refl 15048
law 15187
subst 15051 15047 15027 15186 15188
+ 15044 1
+ 51 15180
= 15190 15191
spec 2479 15026 2480
spec 15192 51 15193
subst 15046 15048 15028 15189 15194
s 15027
= 1 15045
+ 15027 0
s 15198
+ 15044 0
s 15200
= 15201 193
add0 15027
law 15203
refl 15199
law 15205
subst 15202 15198 15027 15204 15206
addS 15027 0
law 15208
subst 15046 15199 15196 15207 15209
refl 15037
law 15211
subst 15197 15037 15196 15210 15212
= 15034 193
= 15033 1
+ 1 15012
+ 1 15216
+ 51 15217
* 341 15218
+ 5 578
+ 5 15220
+ 51 15221
* 1811 15222
= 15223 1
+ 1 15022
+ 15218 15225
+ 5 15039
+ 15222 15227
= 15228 1
+ 15217 15225
+ 51 15230
+ 15221 15227
+ 51 15232
= 15233 341
= 15232 1
+ 15216 15225
+ 1 15236
+ 15220 15227
+ 5 15238
= 15239 8
= 15238 1
+ 15012 15225
+ 1 15242
+ 578 15227
+ 5 15244
= 15245 8
+ 578 8
+ 5 15083
= 15247 15248
spec 15090 1 15091
spec 15249 15022 15250
refl 15243
law 15252
subst 15246 15242 15024 15251 15253
+ 15220 1
= 15255 15248
spec 22 15012 11666
spec 15256 15225 15257
subst 15241 15243 15025 15254 15258
refl 15237
law 15260
subst 15240 15236 15025 15259 15261
+ 15221 1
+ 5 15255
= 15263 15264
spec 22 15216 11666
spec 15265 15225 15266
subst 15235 15237 15026 15262 15267
refl 15231
law 15269
subst 15234 15230 15026 15268 15270
+ 15222 1
+ 51 15263
= 15272 15273
spec 2479 15217 2480
spec 15274 15225 15275
subst 15229 15231 15027 15271 15276
* 51 15218
* 1 15218
+ 15278 15279
* 51 15222
* 5 15222
+ 15281 15282
= 15283 1
+ 15218 15279
+ 15222 15282
= 15286 15272
= 15282 1
* 1 15217
+ 52 15289
* 5 15221
+ 11716 15291
= 15292 1
+ 1 15289
+ 5 15291
= 15295 8
= 15291 1
* 1 15216
+ 15012 15298
* 5 15220
+ 578 15300
= 15301 15083
* 5 8
+ 578 59
= 15303 15304
spec 73 1 11769
spec 15305 15012 15306
refl 15299
law 15308
subst 15302 15298 15021 15307 15309
spec 15305 15216 15306
subst 15297 15299 15022 15310 15311
refl 15294
law 15313
subst 15296 15289 15022 15312 15314
+ 1 15291
= 15292 15316
refl 15290
law 15318
subst 15317 52 1 11777 15319
subst 15293 15294 15225 15315 15320
spec 11784 15217 11785
subst 15288 15290 15225 15321 15322
refl 15285
law 15324
subst 15287 15279 15225 15323 15325
+ 1 15282
= 15283 15327
= 15281 1
* 51 15217
+ 5475 15330
* 51 15221
+ 5475 15332
= 15333 1
+ 51 15330
+ 51 15332
= 15336 341
= 15332 1
* 51 15216
+ 55 15339
* 51 15220
+ 342 15341
= 15342 1
+ 1 15339
+ 5 15341
= 15345 8
= 15341 1
* 51 15012
+ 55 15348
* 51 578
+ 342 15350
= 15351 1
+ 1 15348
+ 5 15350
= 15354 8
spec 56 15012 1673
refl 15353
law 15357
subst 15355 15348 15012 15356 15358
+ 1 15350
= 15351 15360
refl 15349
law 15362
subst 15361 55 1 12228 15363
subst 15352 15353 15216 15359 15364
spec 5628 1 5629
spec 5627 15012 15366
subst 15347 15349 15216 15365 15367
refl 15344
law 15369
subst 15346 15339 15216 15368 15370
+ 1 15341
= 15342 15372
refl 15340
law 15374
subst 15373 55 1 12228 15375
subst 15343 15344 15217 15371 15376
spec 5627 15216 15366
subst 15338 15340 15217 15377 15378
refl 15335
law 15380
subst 15337 15330 15217 15379 15381
+ 1 15332
= 15333 15383
refl 15331
law 15385
subst 15384 5475 51 5571 15386
subst 15334 15335 15218 15382 15387
spec 5624 15217 5630
subst 15329 15331 15218 15388 15389
refl 15280
law 15391
subst 15328 15278 15218 15390 15392
subst 15284 15285 15226 15326 15393
spec 1815 1 1816
spec 1814 15218 15395
subst 15224 15280 15226 15394 15396
subst 15224 15226 15027 15277 15397
* 341 15029
* 1811 15032
= 15400 1812
= 15032 1
* 341 341
* 1811 1811
= 15404 1
+ 341 15216
spec 2478 15216 14248
* 1 341
+ 5622 15408
* 51 1811
* 5 1811
+ 15410 15411
= 15412 1
+ 341 15408
+ 1811 15411
= 15415 2476
= 15411 1
+ 52 15012
+ 11716 578
+ 1 578
= 15419 15420
refl 15418
law 15422
subst 15421 52 1 11777 15423
spec 11784 1 11785
subst 15417 15418 15216 15424 15425
refl 15414
law 15427
subst 15416 15408 15216 15426 15428
+ 1 15411
= 15412 15430
= 15410 1
+ 5475 342
= 15433 1
+ 51 55
+ 51 342
= 15436 341
refl 15435
law 15438
subst 15437 55 1 12228 15439
+ 1 342
= 15433 15441
refl 5623
law 15443
subst 15442 5475 51 5571 15444
subst 15434 15435 341 15440 15445
spec 5624 1 5630
subst 15432 5623 341 15446 15447
refl 15409
law 15449
subst 15431 5622 341 15448 15450
subst 15413 15414 15406 15429 15451
spec 1814 341 15395
subst 15405 15409 15406 15452 15453
subst 15405 15406 15218 15407 15454
* 341 193
* 1811 6
= 15457 1812
refl 15456
law 15459
subst 15458 193 341 14269 15460
* 1 6
= 15032 15462
refl 15029
law 15464
subst 15463 193 341 14269 15465
subst 15402 15456 15403 15461 15466
subst 15402 15403 15218 15455 15467
refl 15399
law 15469
subst 15401 15029 15218 15468 15470
* 1 15032
= 15033 15472
refl 15030
law 15474
subst 15473 193 341 14269 15475
subst 15215 15399 15219 15471 15476
subst 15215 15219 15027 15398 15477
refl 15031
law 15479
subst 15214 15030 15027 15478 15480
subst 15036 15196 15037 15213 15481
subst 15036 15037 15028 15195 15482
subst 15035 15031 15028 15483 15480
+ 51 15216
* 5599 15485
+ 51 1811
+ 51 15220
* 15487 15488
= 15489 1
+ 1 15225
+ 51 15491
+ 15485 15492
+ 5 15227
+ 51 15494
+ 15488 15495
= 15496 1
+ 15216 15492
+ 51 15498
+ 15220 15495
+ 51 15500
= 15501 341
= 15500 1
+ 15012 15492
+ 1 15504
+ 578 15495
+ 5 15506
= 15507 8
= 15506 1
+ 15012 15491
+ 51 15510
+ 578 15494
+ 51 15512
= 15513 341
= 15512 1
spec 15249 15225 15250
subst 15515 15243 15025 15254 15516
refl 15511
law 15518
subst 15514 15510 15025 15517 15519
spec 15085 15491 15092
subst 15509 15511 15053 15520 15521
refl 15505
law 15523
subst 15508 15504 15053 15522 15524
spec 15256 15492 15257
subst 15503 15505 15054 15525 15526
subst 15503 15054 15027 15055 15527
refl 15499
law 15529
subst 15502 15498 15027 15528 15530
+ 15488 1
+ 51 15255
= 15532 15533
spec 2479 15216 2480
spec 15534 15492 15535
subst 15497 15499 15028 15531 15536
* 51 15485
* 341 15485
+ 15538 15539
* 51 15488
* 1811 15488
+ 15541 15542
= 15543 1
+ 15485 15539
+ 15488 15542
= 15546 15532
= 15542 1
+ 1 15021
+ 15485 15549
+ 5 15038
+ 15488 15551
= 15552 1
+ 15216 15549
+ 51 15554
+ 15220 15551
+ 51 15556
= 15557 341
= 15556 1
+ 15012 15549
+ 1 15560
+ 578 15551
+ 5 15562
= 15563 8
spec 15249 15021 15250
refl 15561
law 15566
subst 15564 15560 15225 15565 15567
spec 15256 15549 15257
subst 15559 15561 15491 15568 15569
refl 15555
law 15571
subst 15558 15554 15491 15570 15572
spec 15534 15549 15535
subst 15553 15555 15492 15573 15574
* 1 15485
+ 15538 15576
* 5 15488
+ 15541 15578
= 15579 1
+ 15485 15576
+ 15488 15578
= 15582 15532
= 15578 1
+ 52 15298
+ 11716 15300
= 15586 1
+ 1 15298
+ 5 15300
= 15589 8
refl 15588
law 15591
subst 15590 15298 15021 15307 15592
+ 1 15300
= 15586 15594
refl 15585
law 15596
subst 15595 52 1 11777 15597
subst 15587 15588 15549 15593 15598
spec 11784 15216 11785
subst 15584 15585 15549 15599 15600
refl 15581
law 15602
subst 15583 15576 15549 15601 15603
+ 1 15578
= 15579 15605
= 15541 1
+ 5475 15339
+ 5475 15341
= 15609 1
+ 51 15339
+ 51 15341
= 15612 341
refl 15611
law 15614
subst 15613 15339 15216 15368 15615
= 15609 15372
refl 15608
law 15618
subst 15617 5475 51 5571 15619
subst 15610 15611 15485 15616 15620
spec 5624 15216 5630
subst 15607 15608 15485 15621 15622
refl 15577
law 15624
subst 15606 15538 15485 15623 15625
subst 15580 15581 15550 15604 15626
spec 1814 15485 15395
subst 15548 15577 15550 15627 15628
subst 15548 15550 15492 15575 15629
refl 15545
law 15631
subst 15547 15539 15492 15630 15632
+ 1 15542
= 15543 15634
refl 15540
law 15636
subst 15635 15538 15485 15623 15637
subst 15544 15545 15493 15633 15638
* 15487 1
+ 55 1812
= 15640 15641
spec 1815 341 1816
spec 15642 15485 15643
subst 15490 15540 15493 15639 15644
subst 15490 15493 15028 15537 15645
* 193 1
s 15647
* 5599 15648
* 15487 15018
= 15650 15640
= 15018 1
+ 15216 51
+ 15220 51
= 15654 1
+ 51 15012
+ 1 15656
spec 13116 15012 13118
+ 15012 51
+ 1 15659
+ 578 51
+ 5 15661
= 15662 8
= 15083 15420
spec 15 15012 1673
spec 15664 51 15665
refl 15660
law 15667
subst 15663 15659 15656 15666 15668
spec 15256 51 15257
subst 15655 15660 15657 15669 15670
subst 15655 15657 15485 15658 15671
s 15216
= 1 15654
+ 15216 0
s 15675
+ 15220 0
s 15677
= 15678 193
add0 15216
law 15680
refl 15676
law 15682
subst 15679 15675 15216 15681 15683
addS 15216 0
law 15685
subst 15655 15676 15673 15684 15686
refl 15653
law 15688
subst 15674 15653 15673 15687 15689
= 15018 193
= 15017 1
* 341 1
* 1811 5
= 15694 1
+ 55 15012
+ 342 578
= 15697 15420
refl 15696
law 15699
subst 15698 55 1 12228 15700
spec 1814 1 15395
subst 15695 15696 15216 15701 15702
= 15017 64
refl 15647
law 15705
subst 15704 193 341 14269 15706
subst 15692 15693 15216 15703 15707
refl 15648
law 15709
subst 15691 15647 15216 15708 15710
subst 15652 15673 15653 15690 15711
subst 15652 15653 15485 15672 15712
refl 15649
law 15714
subst 15651 15648 15485 15713 15715
* 1 15018
= 15019 15717
s 193
= 9109 1
+ 341 51
+ 1811 51
= 15722 1
+ 51 5751
+ 51 14221
= 15725 341
refl 15724
law 15727
subst 15726 5751 341 14253 15728
spec 2478 51 14248
subst 15723 15724 5599 15729 15730
s 341
= 1 15722
+ 341 0
s 15734
+ 1811 0
s 15736
= 15737 193
add0 341
law 15739
refl 15735
law 15741
subst 15738 15734 341 15740 15742
addS 341 0
law 15744
subst 15723 15735 15732 15743 15745
refl 15721
law 15747
subst 15733 15721 15732 15746 15748
= 9109 193
refl 15719
law 15751
subst 15750 193 341 14269 15752
subst 15720 15732 15721 15749 15753
subst 15720 15721 5599 15731 15754
* 15719 15648
refl 15756
law 15757
subst 15718 15719 5599 15755 15758
subst 15020 15649 15486 15716 15759
subst 15020 15486 15028 15646 15760
subst 15020 15028 15031 15484 15761
subst 15015 193 5 15016 15762
mp 15008 15009 15763
intro 15764
mp 15005 1673 15765
intro 15766
gen 15767
mp 196 14998 15768
intro 15769
dne 15770
intro 15771
gen 15772
mp 586 14996 15773
intro 15774
spec 198 1 1673
= 0 1
imp 15777 89
imp 522 15778
spec 189 0 1673
spec 15779 1 15780
mp 522 15781 1673
subst 2826 1 0 1673 2830
mp 15777 15782 15783
intro 15784
mp 192 15776 15785
intro 15786
gen 15787
mp 577 15775 15788
intro 15789
= 8 246
imp 15791 89
all 15792
imp 15793 89
imp 15794 561
imp 522 15795
all 15796
imp 15797 565
imp 15798 89
imp 15799 89
imp 522 15800
imp 15801 89
imp 15802 89
all 15803
imp 15804 89
imp 573 15805
all 15806
= 8 0
imp 15808 89
all 15809
imp 15810 89
imp 15811 561
imp 522 15812
all 15813
imp 15814 200
imp 15815 89
imp 15816 89
imp 522 15817
imp 15818 89
imp 15819 89
all 15820
imp 15821 89
ind 573
= 59 168
imp 15824 89
all 15825
imp 15826 89
imp 15811 15827
imp 522 15828
all 15829
imp 102 89
imp 15830 15831
imp 15832 89
imp 15833 89
imp 490 15834
imp 15835 89
spec 15820 193 1673
mp 490 1673 14187
= 341 0
imp 15839 89
all 15840
imp 15841 89
spec 181 0 1673
imp 108 522
imp 518 15844
all 15845
spec 125 51 1673
spec 15846 1 15847
spec 15845 0 15848
mp 522 15849 1673
mp 15811 15850 1673
mp 15842 15843 15851
intro 15852
dne 15853
intro 15854
intro 15855
gen 15856
mp 15830 1673 15857
mp 102 15858 11028
intro 15859
mp 15833 15838 15860
intro 15861
mp 15836 15837 15862
intro 15863
mp 15822 15823 15864
= 8 223
imp 15866 89
all 15867
imp 15868 89
imp 15869 561
imp 522 15870
all 15871
imp 780 89
imp 15872 15873
imp 15874 89
imp 15875 89
imp 522 15876
imp 15877 89
imp 15878 89
all 15879
imp 15880 89
* 5 168
= 341 15882
imp 15883 89
all 15884
imp 15885 89
* 17 246
= 59 15887
imp 15888 89
all 15889
imp 15890 89
imp 15794 15891
imp 522 15892
all 15893
= 113 15882
imp 15895 89
all 15896
imp 15897 89
imp 15898 89
imp 15894 15899
imp 15900 89
imp 15901 89
imp 15886 15902
imp 15903 89
spec 15879 15462 1673
= 341 168
imp 15906 89
all 15907
imp 15908 89
spec 529 1 1673
spec 528 6 15910
mp 522 15911 1673
spec 490 5 1673
mp 15909 15912 15913
mp 15886 1673 15914
= 1 168
imp 15916 89
= 70 112
imp 15918 89
all 15919
imp 15920 89
= 70 148
imp 15922 89
all 15923
imp 15924 89
imp 15921 15925
spec 542 1 1673
spec 541 5 15927
spec 15926 168 15928
imp 602 650
imp 522 15930
spec 15931 1 1673
mp 522 15932 1673
spec 544 17 13499
spec 209 168 13497
mp 15794 15935 1673
mp 15917 15936 1673
mp 263 15934 15937
mp 557 15933 15938
mp 561 15929 15939
mp 15891 1673 15940
intro 15941
= 64 15882
spec 15889 5 1673
= 13620 15887
subst 2826 1 168 1673 2830
* 1 246
= 251 15947
spec 66 168 1673
spec 15948 5 15949
subst 15945 168 1 15946 15950
mp 15943 15944 15951
intro 15952
mp 15891 1673 15953
intro 15954
mp 15917 15942 15955
intro 15956
dne 15957
intro 15958
intro 15959
gen 15960
mp 15894 1673 15961
= 8 15882
imp 15963 89
all 15964
imp 15965 89
spec 10127 1 10128
spec 11203 15462 15967
mp 121 15968 1673
spec 552 1 1673
spec 551 6 15970
mp 15909 15971 15913
mp 15966 15969 15972
mp 15898 15962 15973
intro 15974
mp 15901 15915 15975
intro 15976
mp 15904 15905 15977
intro 15978
intro 15979
mp 121 1673 1673
intro 15981
intro 15982
mp 566 1673 15983
intro 15984
dne 15985
mp 121 15980 15986
intro 15987
mp 564 1673 1673
intro 15989
intro 15990
mp 566 1673 15991
intro 15992
dne 15993
mp 564 15988 15994
intro 15995
mp 567 1673 1673
intro 15997
intro 15998
mp 569 1673 15999
intro 16000
dne 16001
mp 567 15996 16002
intro 16003
mp 569 1673 10288
intro 16005
dne 16006
mp 522 16004 16007
intro 16008
mp 570 16009 1673
mp 15881 1673 16010
intro 16011
gen 16012
mp 572 1673 16013
intro 16014
dne 16015
intro 16016
gen 16017
mp 15807 15865 16018
gen 16019
mp 575 15790 16020
intro 16021
+ 2837 1
= 16023 69
imp 16024 89
all 16025
imp 16026 89
= 25 2837
imp 16028 89
all 16029
imp 16030 89
= 113 2832
imp 16032 89
all 16033
imp 16034 89
+ 2832 1
= 16036 5
imp 16037 89
all 16038
imp 16039 89
imp 16040 121
imp 16035 16041
spec 11204 11716 11205
spec 16042 59 16043
= 5 11716
imp 6171 121
spec 110 5 1673
spec 16046 11716 16047
= 1 2837
refl 11716
law 16050
subst 16049 11716 5 11741 16051
mp 16045 16048 16052
mp 16031 16044 16053
= 16036 148
imp 16055 89
all 16056
imp 16057 89
imp 522 16058
imp 13307 16059
= 147 2968
imp 16061 89
all 16062
imp 16063 89
imp 108 16064
imp 11253 16065
all 16066
= 2898 112
imp 16068 89
all 16069
imp 16070 89
+ 3678 1
= 16072 148
imp 16073 89
all 16074
imp 16075 89
imp 108 16076
imp 16071 16077
all 16078
all 16079
spec 157 5 1673
spec 16080 5 16081
spec 16067 51 16082
spec 16060 1 16083
mp 10323 16084 10325
mp 522 16085 1673
mp 16027 16054 16086
intro 16087
gen 16088
gen 16089
mp 553 16022 16090
intro 16091
+ 1743 1
= 16093 14221
imp 16094 89
all 16095
imp 16096 89
= 1759 18
imp 16098 89
all 16099
imp 16100 89
imp 16101 11201
all 16102
spec 166 5 1673
spec 16103 1 16104
spec 164 51 16105
= 169 14221
imp 16107 89
all 16108
imp 16109 89
= 16093 168
imp 16111 89
all 16112
imp 16113 89
+ 1745 1
= 16115 246
imp 16116 89
all 16117
imp 16118 89
= 16115 5
imp 16120 89
all 16121
imp 16122 89
imp 10388 16123
imp 16119 16124
+ 2897 1
= 16126 17
imp 16127 89
all 16128
imp 16129 89
= 16126 5
imp 16131 89
all 16132
imp 16133 89
imp 108 16134
imp 16130 16135
all 16136
spec 125 14221 1673
spec 16137 6 16138
spec 16125 5751 16139
= 14221 6
imp 14224 16123
spec 110 14221 1673
spec 16142 6 16143
refl 6
law 16145
subst 15916 6 1811 14241 16146
subst 14224 1811 6 16147 14222
mp 16141 16144 16148
mp 16114 16140 16149
= 7 14221
imp 16151 89
all 16152
imp 16153 89
= 419 168
imp 16155 89
all 16156
imp 16157 89
imp 186 10388
imp 16158 16159
spec 10397 193 10398
spec 16160 5751 16161
mp 173 16162 1673
= 193 5751
imp 14251 186
spec 110 193 1673
spec 16165 5751 16166
subst 14254 5751 341 14253 14267
subst 14251 341 5751 16168 14269
mp 16164 16167 16169
mp 16154 16163 16170
mp 16110 16150 16171
mp 16097 16106 16172
intro 16173
gen 16174
gen 16175
mp 546 16092 16176
intro 16177
= 2814 587
imp 16179 89
all 16180
imp 16181 89
* 112 64
= 16183 69
spec 16180 64 1673
* 127 12320
= 16186 1
* 531 5
* 2968 17
= 16189 13620
refl 16188
law 16191
subst 16190 531 17 1673 16192
= 1 16189
spec 12995 1 12996
spec 12542 5 16195
subst 16194 16188 16183 16196 16192
subst 16187 16188 69 16193 16197
mp 16184 16185 16198
intro 16199
mp 16182 1673 16200
intro 16201
gen 16202
mp 534 1673 16203
intro 16204
dne 16205
intro 16206
gen 16207
gen 16208
gen 16209
mp 543 16178 16210
intro 16211
+ 5475 1
= 16213 69
imp 16214 89
all 16215
imp 16216 89
= 341 5475
imp 16218 89
all 16219
imp 16220 89
= 16213 5
imp 16222 89
all 16223
imp 16224 89
imp 16225 522
imp 16221 16226
spec 15846 5475 15847
spec 16227 59 16228
= 51 5475
= 51 1
imp 16231 522
spec 110 51 1673
spec 16232 5475 16233
= 1 5475
refl 5475
law 16236
subst 16235 5475 51 5571 16237
mp 16230 16234 16238
mp 16221 16229 16239
= 16213 148
imp 16241 89
all 16242
imp 16243 89
imp 522 16244
imp 712 16245
= 11268 2968
imp 16247 89
all 16248
imp 16249 89
imp 108 16250
imp 598 16251
all 16252
spec 11283 5 11284
spec 16253 51 16254
spec 16246 1 16255
mp 518 16256 1673
mp 522 16257 1673
mp 16217 16240 16258
intro 16259
intro 16260
gen 16261
gen 16262
mp 530 16212 16263
intro 16264
imp 301 89
all 16266
+ 689 5
= 16268 17
imp 16269 89
all 16270
imp 16271 89
imp 16272 89
imp 325 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
* 193 5
spec 502 16279 1673
spec 16278 17 16280
imp 333 89
all 16282
imp 16283 89
spec 16282 1 1673
= 16268 225
imp 16286 89
all 16287
imp 16288 89
imp 16289 89
imp 325 16290
imp 16291 89
imp 16292 333
* 615 1
+ 16294 5
= 16295 731
imp 16296 89
all 16297
imp 16298 89
imp 16299 89
imp 9987 16300
imp 16301 89
imp 16302 10363
all 16303
= 294 738
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
imp 283 16309
imp 16310 89
= 738 285
imp 16312 89
all 16313
imp 16314 89
imp 16315 89
imp 283 16316
imp 16317 89
imp 16311 16318
all 16319
all 16320
spec 507 112 1673
spec 16321 17 16322
spec 16304 5 16323
spec 16293 1 16324
mp 301 16325 1673
mp 292 16285 16326
intro 16327
mp 16284 1673 16328
intro 16329
gen 16330
mp 16267 16281 16331
intro 16332
dne 16333
gen 16334
gen 16335
gen 16336
mp 514 16265 16337
intro 16338
mp 283 1673 1673
intro 16340
intro 16341
mp 300 1673 16342
intro 16343
dne 16344
mp 283 1673 16345
mp 298 1673 1673
intro 16347
intro 16348
mp 300 1673 16349
intro 16350
dne 16351
spec 316 1 1673
+ 11138 17
= 16354 42
= 689 313
spec 66 279 1673
spec 16356 1 16357
refl 294
law 16359
subst 16355 293 284 16358 16360
= 1 16354
subst 16362 294 127 1673 16360
subst 7462 294 285 16361 16363
mp 286 16353 16364
intro 16365
mp 318 1673 16366
intro 16367
gen 16368
mp 297 16352 16369
intro 16370
dne 16371
mp 289 16346 16372
intro 16373
intro 16374
gen 16375
gen 16376
gen 16377
gen 16378
mp 508 16339 16379
intro 16380
= 264 168
imp 16382 89
all 16383
imp 16384 89
imp 16385 89
imp 263 16386
imp 16387 89
imp 16388 89
all 16389
imp 16390 89
imp 501 16391
all 16392
= 7 168
imp 16394 89
all 16395
imp 16396 89
+ 14999 5
= 16398 0
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
imp 16397 16403
imp 16404 89
imp 16405 89
all 16406
imp 16407 89
ind 501
+ 58 0
= 16410 0
imp 16411 89
all 16412
imp 16413 89
imp 16414 89
imp 490 16415
imp 16416 89
spec 16406 0 1673
* 193 0
+ 16419 0
= 16420 0
spec 16412 0 1673
* 6 0
+ 16423 0
= 16424 1
mul0 193
law 16426
add0 16419
law 16428
subst 16425 16419 0 16427 16429
mp 16421 16422 16430
intro 16431
mp 16414 15838 16432
intro 16433
mp 16417 16418 16434
intro 16435
mp 16408 16409 16436
+ 234 5
= 16438 246
imp 16439 89
all 16440
imp 16441 89
imp 16442 89
imp 13285 16443
imp 16444 89
imp 16445 89
all 16446
imp 16447 89
mp 495 1673 1673
intro 16449
intro 16450
mp 497 1673 16451
intro 16452
dne 16453
+ 14395 5
= 16455 223
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
imp 13376 16460
imp 16461 89
imp 16462 89
all 16463
imp 16464 89
= 6 246
imp 16466 89
+ 5833 1
= 16468 223
imp 16469 89
all 16470
imp 16471 89
+ 234 168
= 16473 246
imp 16474 89
all 16475
imp 16476 89
imp 16477 89
imp 16472 16478
imp 16479 89
spec 16463 6 1673
imp 14220 89
= 375 5
imp 16483 89
all 16484
imp 16485 89
imp 16482 16486
imp 10388 16487
spec 210 6 1673
spec 16488 246 16489
mp 10331 16490 1673
mp 16467 16491 1673
mp 16472 1673 16492
+ 251 6
= 16494 168
spec 16475 1 1673
+ 231 168
= 16497 1
s 264
+ 231 17
s 16500
= 16501 193
refl 16499
law 16503
subst 16502 264 17 1673 16504
addS 251 5
law 16506
subst 16498 16499 168 16505 16507
mp 16495 16496 16508
intro 16509
mp 16477 16493 16510
intro 16511
mp 16480 16481 16512
intro 16513
mp 16465 1673 16514
intro 16515
+ 234 0
= 16517 246
imp 16518 89
all 16519
imp 16520 89
imp 16521 89
imp 11257 16522
imp 16523 89
spec 16463 0 1673
spec 490 112 1673
mp 11257 1673 16526
* 246 193
+ 16528 0
= 16529 168
spec 16519 193 1673
* 223 6
+ 16532 0
= 16533 1
+ 251 246
+ 231 223
= 16536 1
+ 64 1
+ 64 168
= 16538 16539
= 1 223
subst 15916 6 246 1673 16146
refl 246
law 16543
subst 16541 246 6 16542 16544
+ 58 6
refl 16546
law 16547
subst 16540 6 246 16545 16548
subst 16537 16494 168 16508 16549
mulS 246 1
law 16551
add0 16528
law 16553
subst 16534 16528 16535 16552 16554
subst 16534 16535 168 16550 16555
mp 16530 16531 16556
intro 16557
mp 16521 16527 16558
intro 16559
mp 16524 16525 16560
intro 16561
mp 16465 1673 16562
intro 16563
mp 16467 16516 16564
intro 16565
dne 16566
mp 16465 1673 16567
intro 16568
gen 16569
mp 494 16454 16570
intro 16571
dne 16572
intro 16573
mp 263 1673 1673
intro 16575
intro 16576
mp 497 1673 16577
intro 16578
dne 16579
mp 263 16574 16580
mp 16448 1673 16581
intro 16582
gen 16583
mp 500 1673 16584
intro 16585
dne 16586
intro 16587
gen 16588
mp 16393 16437 16589
gen 16590
mp 503 16381 16591
intro 16592
imp 97 490
spec 175 0 1673
spec 16594 1 16595
mp 97 16596 13267
gen 16597
mp 491 16593 16598
intro 16599
= 5 51
= 17 51
= 224 1719
imp 16603 89
all 16604
imp 16605 89
+ 7921 127
= 112 16607
imp 16608 89
all 16609
imp 16610 89
imp 16611 89
imp 16606 16612
imp 16613 89
imp 8486 6661
imp 16614 16615
= 169 1725
imp 16617 89
all 16618
imp 16619 89
+ 6980 17
= 127 16621
imp 16622 89
all 16623
imp 16624 89
imp 16625 89
imp 16620 16626
imp 16627 89
= 7 1725
imp 16629 89
all 16630
imp 16631 89
+ 6980 5
= 127 16633
imp 16634 89
all 16635
imp 16636 89
imp 16637 89
imp 16632 16638
imp 16639 89
imp 16640 104
imp 16628 16641
all 16642
= 731 326
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
imp 325 16648
imp 16649 89
imp 16650 104
imp 8339 16651
all 16652
all 16653
all 16654
spec 339 5 1673
spec 16655 1 16656
spec 337 51 16657
spec 16643 17 16658
spec 16616 51 16659
mp 468 16660 1673
mp 373 16661 1673
intro 16662
mp 468 1673 1673
intro 16664
intro 16665
mp 470 1673 16666
intro 16667
dne 16668
mp 468 16663 16669
intro 16670
mp 456 1673 1673
intro 16672
intro 16673
mp 470 1673 16674
intro 16675
dne 16676
mp 456 16671 16677
intro 16678
mp 471 1673 1673
intro 16680
intro 16681
mp 473 1673 16682
intro 16683
dne 16684
mp 471 16679 16685
intro 16686
mp 473 1673 7693
intro 16688
dne 16689
mp 373 16687 16690
intro 16691
mp 474 1673 1673
intro 16693
intro 16694
mp 476 1673 16695
intro 16696
dne 16697
mp 474 16692 16698
intro 16699
mp 476 1673 7709
intro 16701
dne 16702
mp 356 16700 16703
intro 16704
mp 477 16705 1673
mp 16602 1673 16706
intro 16707
gen 16708
mp 479 1673 16709
intro 16710
dne 16711
mp 16601 1673 16712
intro 16713
gen 16714
mp 482 1673 16715
intro 16716
dne 16717
intro 16718
gen 16719
mp 486 16600 16720
intro 16721
= 5 0
= 17 0
= 224 7903
imp 16725 89
all 16726
imp 16727 89
+ 7908 127
= 112 16729
imp 16730 89
all 16731
imp 16732 89
imp 16733 89
imp 16728 16734
imp 16735 89
imp 8430 6661
imp 16736 16737
= 169 6962
imp 16739 89
all 16740
imp 16741 89
+ 6967 17
= 127 16743
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
imp 16742 16748
imp 16749 89
= 7 6962
imp 16751 89
all 16752
imp 16753 89
+ 6967 5
= 127 16755
imp 16756 89
all 16757
imp 16758 89
imp 16759 89
imp 16754 16760
imp 16761 89
imp 16762 104
imp 16750 16763
all 16764
spec 337 0 16657
spec 16765 17 16766
spec 16738 0 16767
mp 431 16768 1673
mp 356 16769 1673
intro 16770
mp 431 1673 1673
intro 16772
intro 16773
mp 433 1673 16774
intro 16775
dne 16776
mp 431 16771 16777
intro 16778
mp 418 1673 1673
intro 16780
intro 16781
mp 433 1673 16782
intro 16783
dne 16784
mp 418 16779 16785
intro 16786
mp 434 1673 1673
intro 16788
intro 16789
mp 436 1673 16790
intro 16791
dne 16792
mp 434 16787 16793
intro 16794
mp 436 1673 7693
intro 16796
dne 16797
mp 373 16795 16798
intro 16799
mp 437 1673 1673
intro 16801
intro 16802
mp 439 1673 16803
intro 16804
dne 16805
mp 437 16800 16806
intro 16807
mp 439 1673 7709
intro 16809
dne 16810
mp 356 16808 16811
intro 16812
mp 440 16813 1673
mp 16724 1673 16814
intro 16815
gen 16816
mp 442 1673 16817
intro 16818
dne 16819
mp 16723 1673 16820
intro 16821
gen 16822
mp 445 1673 16823
intro 16824
dne 16825
intro 16826
gen 16827
mp 448 16722 16828
intro 16829
+ 689 17
= 16831 225
imp 16832 89
all 16833
imp 16834 89
imp 16835 89
imp 312 16836
imp 16837 89
+ 11309 112
= 16839 731
imp 16840 89
all 16841
imp 16842 89
imp 16843 89
imp 11119 16844
imp 16845 89
+ 11309 5
= 16847 731
imp 16848 89
all 16849
imp 16850 89
imp 16851 89
imp 8823 16852
imp 16853 89
imp 16854 6171
imp 16846 16855
+ 11321 17
= 16857 738
imp 16858 89
all 16859
imp 16860 89
imp 16861 89
imp 10494 16862
imp 16863 89
= 7 10490
imp 16865 89
all 16866
imp 16867 89
+ 11321 5
= 16869 738
imp 16870 89
all 16871
imp 16872 89
imp 16873 89
imp 16868 16874
imp 16875 89
imp 16876 104
imp 16864 16877
all 16878
= 252 834
imp 16880 89
all 16881
imp 16882 89
imp 16883 89
imp 250 16884
imp 16885 89
= 264 834
imp 16887 89
all 16888
imp 16889 89
imp 16890 89
imp 263 16891
imp 16892 89
imp 16893 104
imp 16886 16894
all 16895
all 16896
spec 276 127 1673
spec 16897 278 16898
spec 16879 5 16899
spec 16856 1 16900
imp 8832 16854
+ 11343 5
= 16903 738
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
imp 737 16908
imp 16909 89
imp 747 16910
all 16911
= 834 285
imp 16913 89
all 16914
imp 16915 89
imp 16916 89
imp 283 16917
imp 16918 89
= 294 834
imp 16920 89
all 16921
imp 16922 89
imp 16923 89
imp 283 16924
imp 16925 89
imp 16919 16926
all 16927
all 16928
spec 305 127 1673
spec 16929 112 16930
spec 16912 17 16931
spec 16902 5 16932
mp 321 16933 1673
mp 16838 16901 16934
spec 16902 1 16932
mp 333 16936 1673
mp 16292 16935 16937
intro 16938
intro 16939
gen 16940
gen 16941
gen 16942
gen 16943
gen 16944
mp 340 16830 16945
intro 16946
mp 291 1673 16342
intro 16948
dne 16949
mp 283 1673 16950
spec 16833 1 1673
= 16354 1
subst 16953 285 127 11058 16361
mp 295 16952 16954
intro 16955
mp 16835 1673 16956
intro 16957
gen 16958
mp 288 11051 16959
intro 16960
dne 16961
mp 298 16951 16962
intro 16963
intro 16964
gen 16965
gen 16966
gen 16967
gen 16968
mp 306 16947 16969
intro 16970
imp 236 89
all 16972
= 232 16500
= 2985 1748
imp 16975 6357
= 2899 13
= 225 5
imp 16977 16978
all 16979
spec 46 112 1673
spec 16980 17 16981
spec 16976 231 16982
+ 6798 127
= 16984 1
+ 14395 112
+ 6798 112
= 16986 16987
imp 557 6171
imp 121 16989
spec 214 5 1673
spec 16990 1 16991
= 419 226
imp 16993 89
all 16994
imp 16995 89
= 224 1082
imp 16997 89
all 16998
imp 16999 89
+ 950 112
= 17001 731
+ 14395 127
= 17003 731
imp 17004 204
imp 17002 17005
imp 17000 17006
= 1370 902
imp 17008 89
all 17009
imp 17010 89
+ 1083 127
= 17012 738
* 1082 1
+ 17014 225
= 17015 738
imp 17016 204
imp 17013 17017
imp 17011 17018
all 17019
= 2861 980
imp 17021 89
all 17022
imp 17023 89
+ 2041 225
= 17025 834
* 902 1
+ 17027 17
= 17028 834
imp 17029 204
imp 17026 17030
imp 17024 17031
all 17032
all 17033
= 224 1113
imp 17035 89
all 17036
imp 17037 89
+ 3168 112
= 17039 867
* 980 1
+ 17041 17
= 17042 867
imp 17043 204
imp 17040 17044
imp 17038 17045
all 17046
all 17047
all 17048
= 232 2032
= 235 2032
imp 17051 204
imp 17050 17052
imp 230 17053
all 17054
all 17055
all 17056
all 17057
spec 244 225 1673
spec 17058 127 17059
spec 17049 17 17060
spec 17034 112 17061
spec 17020 1 17062
spec 17007 5 17063
mp 16996 17064 1673
mp 236 17065 1673
mp 233 17066 1673
mp 108 16992 17067
= 1370 1082
imp 17069 89
all 17070
imp 17071 89
= 16984 731
= 16986 731
imp 17074 557
imp 17073 17075
imp 17072 17076
= 2861 902
imp 17078 89
all 17079
imp 17080 89
+ 1083 225
= 17082 738
+ 17014 127
= 17084 738
imp 17085 204
imp 17083 17086
imp 17081 17087
all 17088
= 3167 980
imp 17090 89
all 17091
imp 17092 89
+ 2041 731
= 17094 834
imp 17095 17030
imp 17093 17096
all 17097
all 17098
spec 17049 112 17060
spec 17099 17 17100
spec 17089 5 17101
spec 17077 1 17102
mp 230 17103 1673
mp 233 17104 1673
mp 236 17105 1673
mp 204 17068 17106
subst 2817 5 1 17107 2821
subst 2826 1 5 17108 2830
refl 16500
law 17110
subst 16988 5 1 17109 17111
= 1 17001
refl 235
law 17114
subst 17113 235 225 1673 17115
subst 6359 235 16500 17112 17116
subst 16985 225 16500 17117 1673
mp 16974 16983 17118
mp 6225 1673 17119
intro 17120
gen 17121
mp 16973 1673 17122
intro 17123
dne 17124
mp 37 1673 17125
intro 17126
gen 17127
mp 255 1673 17128
intro 17129
dne 17130
intro 17131
mp 268 1673 1673
intro 17133
intro 17134
mp 270 1673 17135
intro 17136
dne 17137
mp 268 17132 17138
intro 17139
mp 270 1673 16577
intro 17141
dne 17142
mp 263 17140 17143
intro 17144
mp 271 17145 1673
intro 17146
mp 256 1673 1673
intro 17148
intro 17149
mp 258 1673 17150
intro 17151
dne 17152
mp 256 17147 17153
intro 17154
mp 250 1673 1673
intro 17156
intro 17157
mp 258 1673 17158
intro 17159
dne 17160
mp 250 17155 17161
intro 17162
mp 259 17163 1673
intro 17164
intro 17165
gen 17166
gen 17167
gen 17168
gen 17169
mp 277 16971 17170
intro 17171
s 16984
+ 17173 1
= 17174 16984
imp 17175 89
all 17176
imp 17177 89
spec 181 232 1673
+ 17001 1
= 17180 16984
imp 17181 89
all 17182
imp 17183 89
= 17174 17001
imp 17185 89
all 17186
imp 17187 89
+ 7040 225
s 17189
+ 17190 1
* 1082 17
+ 17192 127
= 17191 17193
imp 17194 89
all 17195
imp 17196 89
+ 17193 1
= 17198 5
imp 17199 89
all 17200
imp 17201 89
= 17191 5
imp 17203 89
all 17204
imp 17205 89
imp 17202 17206
imp 17197 17207
+ 7539 731
s 17209
+ 17210 1
= 17211 17
imp 17212 89
all 17213
imp 17214 89
= 17211 5
imp 17216 89
all 17217
imp 17218 89
imp 108 17219
imp 17215 17220
all 17221
s 232
spec 125 17223 1673
spec 17222 235 17224
spec 17208 232 17225
+ 6798 226
+ 17227 1
= 17228 17001
imp 17229 89
all 17230
imp 17231 89
= 17174 17227
imp 17233 89
all 17234
imp 17235 89
+ 7040 1082
= 17191 17237
imp 17238 89
all 17239
imp 17240 89
+ 17237 1
= 17242 5
imp 17243 89
all 17244
imp 17245 89
imp 17246 17206
imp 17241 17247
spec 17222 16536 17224
spec 17248 235 17249
+ 6798 223
+ 17251 1
= 17252 17227
imp 17253 89
all 17254
imp 17255 89
= 17174 17251
imp 17257 89
all 17258
imp 17259 89
+ 7040 226
= 17191 17261
imp 17262 89
all 17263
imp 17264 89
+ 17261 1
= 17266 5
imp 17267 89
all 17268
imp 17269 89
imp 17270 17206
imp 17265 17271
+ 231 246
spec 17222 17273 17224
spec 17272 16536 17274
= 17223 17273
= 17173 1
imp 17277 17206
spec 110 17223 1673
spec 17278 17273 17279
= 1 17251
addS 231 112
law 17282
refl 17273
law 17284
subst 17281 17273 17223 17283 17285
mp 17276 17280 17286
mp 17260 17275 17287
+ 6798 1
= 17289 6798
imp 17290 89
all 17291
imp 17292 89
+ 7040 1
= 17294 7040
imp 17295 89
all 17296
imp 17297 89
+ 7040 5
= 17266 17299
imp 17300 89
all 17301
imp 17302 89
imp 9022 17303
imp 17298 17304
+ 7539 1
= 17306 7539
imp 17307 89
all 17308
imp 17309 89
+ 7539 17
+ 17311 1
+ 7539 5
= 17312 17313
imp 17314 89
all 17315
imp 17316 89
imp 108 17317
imp 17310 17318
all 17319
+ 7589 1
= 17321 112
imp 17322 89
all 17323
imp 17324 89
+ 7589 17
+ 17326 1
= 17327 135
imp 17328 89
all 17329
imp 17330 89
imp 108 17331
imp 17325 17332
all 17333
all 17334
spec 144 231 1673
spec 17335 231 17336
spec 17320 246 17337
spec 17305 223 17338
spec 92 231 1673
mp 17293 17339 17340
mp 230 17341 1673
mp 17256 17288 17342
mp 17236 17250 17343
+ 950 1
= 17345 17001
imp 17346 89
all 17347
imp 17348 89
= 17228 950
imp 17350 89
all 17351
imp 17352 89
= 17242 17192
imp 17354 89
all 17355
imp 17356 89
+ 17192 1
= 17358 5
imp 17359 89
all 17360
imp 17361 89
imp 17362 17246
imp 17357 17363
+ 7539 902
+ 17365 1
= 17366 17
imp 17367 89
all 17368
imp 17369 89
= 17366 5
imp 17371 89
all 17372
imp 17373 89
imp 108 17374
imp 17370 17375
all 17376
spec 125 16536 1673
spec 17377 234 17378
spec 17364 235 17379
* 226 168
+ 17381 1
= 17382 950
imp 17383 89
all 17384
imp 17385 89
= 17228 17381
imp 17387 89
all 17388
imp 17389 89
* 1082 246
= 17242 17391
imp 17392 89
all 17393
imp 17394 89
+ 17391 1
= 17396 5
imp 17397 89
all 17398
imp 17399 89
imp 17400 17246
imp 17395 17401
spec 17377 16532 17378
spec 17402 234 17403
= 16536 16532
= 17227 1
imp 17406 17246
spec 110 16536 1673
spec 17407 16532 17408
= 1 17381
mulS 223 5
law 17411
refl 16532
law 17413
subst 17410 16532 16536 17412 17414
mp 17405 17409 17415
mp 17390 17404 17416
= 1370 226
imp 17418 89
all 17419
imp 17420 89
= 2861 1082
imp 17422 89
all 17423
imp 17424 89
= 17396 1083
imp 17426 89
all 17427
imp 17428 89
imp 10388 17429
imp 17425 17430
= 3167 902
imp 17432 89
all 17433
imp 17434 89
* 902 17
+ 17436 1
= 17437 2041
imp 17438 89
all 17439
imp 17440 89
imp 108 17441
imp 17435 17442
all 17443
+ 980 1
= 17445 112
imp 17446 89
all 17447
imp 17448 89
* 980 17
+ 17450 1
= 17451 148
imp 17452 89
all 17453
imp 17454 89
imp 108 17455
imp 17449 17456
all 17457
all 17458
spec 157 223 1673
spec 17459 223 17460
spec 17444 6 17461
spec 17431 1 17462
spec 92 223 1673
mp 17421 17463 17464
mp 186 17465 1673
mp 17386 17417 17466
mp 17353 17380 17467
= 235 235
spec 17347 17 1673
mp 17469 17470 17115
intro 17471
mp 17349 17468 17472
mp 17232 17344 17473
mp 17188 17226 17474
= 235 232
= 17001 1
imp 17477 17202
spec 110 235 1673
spec 17478 232 17479
= 1 16984
refl 232
law 17482
subst 17481 232 225 1673 17483
subst 17477 225 232 17484 1673
mp 17476 17480 17485
mp 17184 17475 17486
mp 17178 17179 17487
intro 17488
imp 204 89
spec 221 1 1673
spec 220 5 17491
mp 17490 17492 1673
mp 186 17489 17493
intro 17494
dne 17495
intro 17496
intro 17497
intro 17498
gen 17499
gen 17500
gen 17501
gen 17502
gen 17503
gen 17504
mp 245 17172 17505
intro 17506
imp 2826 89
spec 209 5 13497
imp 565 557
spec 206 5 1673
spec 17510 1 17511
mp 200 17512 1673
mp 204 17509 17513
spec 16046 1 16047
subst 2826 1 5 1673 2830
mp 104 17515 17516
mp 108 1673 17517
intro 17518
mp 17508 17514 17519
intro 17520
gen 17521
gen 17522
mp 222 17507 17523
intro 17524
spec 10397 1 10398
spec 13261 5 17526
spec 10758 1 10759
mp 108 17528 1673
mp 187 17529 1673
mp 186 17527 17530
mp 204 17531 1673
mp 10379 10380 17532
intro 17533
dne 17534
intro 17535
intro 17536
gen 17537
gen 17538
mp 215 17525 17539
intro 17540
mp 192 15776 1673
= 224 112
imp 17543 89
all 17544
imp 17545 89
spec 17544 1 1673
+ 223 5
= 17548 1
= 1 133
refl 135
law 17551
subst 17550 135 17 1673 17552
subst 6606 17 135 17553 6675
= 17548 128
+ 51 1748
+ 112 193
+ 127 6
= 1 17558
= 17558 1
+ 127 1811
= 17561 1
+ 51 1758
= 17563 341
spec 2986 1 2987
refl 1734
law 17566
subst 17564 113 1748 17565 17567
spec 4064 1 4070
subst 17562 1734 17556 17568 17569
= 17558 128
refl 17557
law 17572
subst 17571 193 341 14269 17573
subst 17560 1733 17556 17570 17574
subst 17559 17557 17556 17575 17573
+ 4125 1
+ 2892 5
= 17578 1
+ 2892 1
= 17580 4063
spec 2479 112 2480
spec 17581 1 17582
subst 17579 1734 17556 17568 17583
= 17548 13
refl 419
law 17586
subst 17585 246 4125 4167 17587
subst 17549 17577 17556 17584 17588
subst 17549 17556 17557 17576 17589
subst 17555 193 5 15016 17590
subst 17549 135 17 17554 17591
mp 13256 17547 17592
intro 17593
mp 17546 1673 17594
intro 17595
gen 17596
mp 196 17542 17597
intro 17598
dne 17599
mp 13259 1673 17600
intro 17601
= 112 113
= 1 4153
refl 14227
law 17605
subst 17604 14227 17 14635 17606
subst 17603 0 1 15783 17607
subst 6661 25 5 1673 17608
mp 37 1673 17609
intro 17610
dne 17611
mp 13259 1673 17612
intro 17613
mp 192 17602 17614
intro 17615
dne 17616
mp 13259 1673 17617
intro 17618
gen 17619
mp 107 1673 17620
intro 17621
dne 17622
intro 17623
intro 17624
gen 17625
gen 17626
mp 211 17541 17627
intro 17628
imp 186 89
= 8 168
imp 17631 89
all 17632
imp 17633 89
imp 17630 17634
all 17635
imp 206 17636
all 17637
imp 97 89
imp 17639 15811
all 17640
ind 206
mp 97 1673 13267
intro 17643
dne 17644
intro 17645
gen 17646
mp 17641 17642 17647
= 25 246
imp 17649 89
all 17650
imp 17651 89
spec 175 1 1673
spec 174 17 17653
imp 15873 602
spec 17655 1 1673
imp 780 9092
spec 175 17 1673
spec 17657 1 17658
mp 121 17659 1673
subst 9012 193 5 15016 17660
mp 13259 1673 17661
intro 17662
mp 565 17656 17663
mp 557 17654 17664
subst 15869 193 5 15016 17665
mp 17652 1673 17666
intro 17667
gen 17668
mp 196 17542 17669
intro 17670
dne 17671
mp 17634 1673 17672
intro 17673
spec 97 6 1673
subst 15794 0 1 15783 17675
mp 17634 1673 17676
intro 17677
mp 192 17674 17678
intro 17679
dne 17680
intro 17681
gen 17682
intro 17683
gen 17684
mp 17638 17648 17685
mp 207 17629 17686
intro 17687
= 193 0
imp 17689 89
= 6 193
imp 17691 89
all 17692
imp 17693 89
imp 17690 17694
imp 198 17695
all 17696
= 0 0
imp 17698 89
= 0 193
imp 17700 89
all 17701
imp 17702 89
imp 17699 17703
ind 198
refl 0
law 17706
mp 17698 1673 17707
intro 17708
dne 17709
intro 17710
mp 17704 17705 17711
= 193 193
spec 17692 1 1673
refl 193
law 17715
mp 17713 17714 17716
intro 17717
intro 17718
intro 17719
gen 17720
mp 17697 17712 17721
mp 199 17688 17722
intro 17723
mp 186 17527 1673
spec 110 1 1673
spec 109 5 17726
subst 2817 5 1 1673 2821
mp 2826 17727 17728
mp 204 17725 17729
mp 10379 10380 17730
intro 17731
intro 17732
gen 17733
gen 17734
mp 190 17724 17735
intro 17736
nz 1
law 17738
+ 5 193
= 17740 14225
+ 1 6
= 17742 5592
= 6 0
imp 17743 17744
+ 1 168
= 17746 13
= 168 5
imp 17747 17748
all 17749
spec 46 193 1673
spec 17750 0 17751
spec 17745 5 17752
+ 17 6
= 17754 1
= 1 14227
refl 14225
law 17757
subst 17756 14225 5 14231 17758
subst 14205 5 14225 17759 1673
+ 17 1811
= 17761 1
+ 17 341
= 17763 14214
spec 11936 51 11937
spec 17764 1 17765
subst 17762 2477 14202 14212 17766
= 17754 25
refl 17740
law 17769
subst 17768 193 341 14269 17770
subst 17755 13115 14202 17767 17771
subst 17755 14202 7 14246 17772
subst 17755 7 14225 17760 17773
mp 17741 17753 17774
mp 17689 17739 17775
mp 89 1673 17776
intro 17777
gen 17778
mp 179 1673 17779
intro 17780
dne 17781
intro 17782
gen 17783
mp 182 17737 17784
intro 17785
spec 16156 1 1673
+ 246 5
= 17788 193
= 1 135
refl 25
law 17791
subst 17790 25 5 1673 17792
subst 2817 5 25 17793 2821
= 17788 1
+ 51 42
s 25
= 1 7101
= 7101 1
+ 42 51
+ 3686 51
= 17801 1
+ 1 1731
spec 13116 17 13118
+ 1 1743
+ 5 1745
= 17806 8
refl 17805
law 17808
subst 17807 1743 1731 1751 17809
+ 3686 1
= 17811 4556
spec 22 17 11666
spec 17812 51 17813
subst 17802 17805 17803 17810 17814
subst 17802 17803 17796 17804 17815
s 42
= 1 17801
+ 42 0
s 17819
+ 3686 0
s 17821
= 17822 193
add0 42
law 17824
refl 17820
law 17826
subst 17823 17819 42 17825 17827
addS 42 0
law 17829
subst 17802 17820 17817 17828 17830
refl 17800
law 17832
subst 17818 17800 17817 17831 17833
= 7101 193
spec 1749 1 1750
refl 17797
law 17837
subst 17835 25 42 17836 17838
subst 17799 17817 17800 17834 17839
subst 17799 17800 17796 17816 17840
subst 17798 17797 17796 17841 17838
+ 4125 5
= 17843 1
+ 51 135
= 17845 341
refl 14214
law 17847
subst 17846 25 42 17836 17848
= 17577 1734
spec 2479 17 2480
spec 17850 1 17851
subst 17844 14214 17796 17849 17852
= 17788 13
refl 169
law 17855
subst 17854 168 1731 14645 17856
subst 17795 14213 17796 17853 17857
subst 17795 17796 17797 17842 17858
subst 17789 25 5 17794 17859
mp 170 17787 17860
intro 17861
mp 16158 1673 17862
intro 17863
gen 17864
mp 107 1673 17865
intro 17866
dne 17867
intro 17868
gen 17869
gen 17870
mp 176 17786 17871
intro 17872
spec 130 1 1673
+ 113 5
= 17875 18
= 1759 113
= 1758 112
imp 17877 17878
= 9809 8
= 9808 5
imp 17880 17881
all 17882
spec 40 113 1673
spec 17883 17 17884
spec 17879 5 17885
+ 1758 17
= 17887 1
+ 1 3686
+ 133 5
= 1 17890
= 17890 1
+ 17 127
+ 17893 5
= 17894 1
+ 5 1748
spec 32 112 11952
+ 17 1758
= 17898 25
refl 4556
law 17900
subst 17899 113 1748 17565 17901
+ 17893 1
+ 17 128
= 17903 17904
spec 11630 112 11631
spec 17905 1 17906
subst 17895 4556 17896 17902 17907
subst 17895 17896 17889 17897 17908
= 17890 13
spec 2986 5 2987
refl 159
law 17912
subst 17910 135 3686 17911 17913
subst 17892 17811 17889 17909 17914
subst 17891 159 17889 17915 17913
+ 1748 5
+ 5 127
+ 17918 17
= 17919 1
+ 1 135
+ 5 133
= 17922 8
refl 17921
law 17924
subst 17923 135 3686 17911 17925
+ 17918 1
= 17927 1737
spec 22 112 11666
spec 17928 5 17929
subst 17920 17921 17889 17926 17930
= 17887 42
refl 17875
law 17933
subst 17932 113 1748 17565 17934
subst 17888 17917 17889 17931 17935
subst 17888 17889 159 17916 17936
subst 17888 159 18 1673 17937
mp 17876 17886 17938
mp 114 17874 17939
intro 17940
mp 132 1673 17941
intro 17942
gen 17943
mp 162 1673 17944
intro 17945
dne 17946
intro 17947
gen 17948
gen 17949
gen 17950
mp 167 17873 17951
intro 17952
+ 1990 1
= 17954 146
imp 17955 89
all 17956
imp 17957 89
+ 2120 1
= 17959 1990
imp 17960 89
all 17961
imp 17962 89
+ 12297 2814
+ 1990 17964
= 17965 146
spec 17961 17964 1673
+ 4282 64
+ 2120 17968
= 17969 1820
= 1 11519
refl 694
law 17972
subst 17971 694 127 1673 17973
subst 6361 127 694 17974 6363
* 11519 5
+ 4282 17976
+ 2120 17977
* 11519 1
= 17978 17979
= 1 1758
refl 113
law 17982
subst 17981 113 17 1673 17983
subst 6606 17 113 17984 6675
= 17978 1
+ 12297 4294
+ 4281 17987
+ 64 17988
* 694 113
* 11519 1758
= 1 17991
= 17991 1
+ 5 225
* 17994 1748
+ 17 731
* 17996 17918
= 17997 1
+ 64 12297
+ 4281 4294
+ 17999 18000
+ 12320 4282
+ 4293 4327
+ 18002 18003
= 18004 1
+ 12297 18000
+ 64 18006
+ 4282 18003
+ 12320 18008
= 18009 12337
+ 4282 4306
+ 4293 13652
= 18011 18012
spec 14688 4281 14689
spec 18013 4294 18014
refl 18007
law 18016
subst 18010 18006 17988 18015 18017
+ 18002 1
+ 12320 13652
= 18019 18020
spec 12446 12297 12447
spec 18021 18000 18022
subst 18005 18007 17989 18018 18023
* 5 1748
* 225 1748
+ 18025 18026
* 17 17918
* 731 17918
+ 18028 18029
= 18030 1
+ 17999 18026
+ 18002 18029
= 18033 18019
= 18029 1
+ 3684 1990
+ 4271 2120
= 18037 1
+ 4281 1990
+ 4293 2120
= 18040 4306
spec 4426 112 4427
refl 18039
law 18043
subst 18041 1990 4294 18042 18044
+ 1 2120
= 18037 18046
refl 18036
law 18048
subst 18047 3684 4281 4445 18049
subst 18038 18039 18000 18045 18050
spec 4414 112 4593
subst 18035 18036 18000 18051 18052
refl 18032
law 18054
subst 18034 18026 18000 18053 18055
+ 1 18029
= 18030 18057
= 18028 1
+ 59 12297
+ 69 4282
= 18061 14513
refl 18060
law 18063
subst 18062 59 64 13708 18064
spec 11732 1 11733
spec 72 112 18066
subst 18059 18060 17999 18065 18067
refl 18027
law 18069
subst 18058 18025 17999 18068 18070
subst 18031 18032 18001 18056 18071
* 17996 1
+ 70 4268
= 18073 18074
* 135 1
+ 531 59
= 18076 18077
all 18078
spec 80 5 1673
spec 18079 225 18080
spec 18075 1748 18081
subst 17998 18027 18001 18072 18082
subst 17998 18001 17989 18024 18083
* 17994 113
* 17996 1758
= 18086 18073
refl 18085
law 18088
subst 18087 113 1748 17565 18089
* 1 1758
= 17991 18091
spec 11823 5 11824
refl 17990
law 18094
subst 18092 694 17994 18093 18095
subst 17993 18085 17995 18090 18096
subst 17993 17995 17989 18084 18097
subst 17992 17990 17989 18098 18095
+ 4281 12297
+ 64 18100
+ 4294 18101
+ 4293 4282
+ 12320 18103
+ 4327 18104
= 18105 1
+ 4294 18100
+ 64 18107
+ 4327 18103
+ 12320 18109
= 18110 12337
= 18109 1
+ 4294 12297
+ 4281 18113
+ 4327 4282
+ 4293 18115
= 18116 4306
+ 1 4327
= 4329 18118
spec 15 4294 1673
spec 18119 12297 18120
refl 18114
law 18122
subst 18117 18113 17987 18121 18123
+ 4327 4306
+ 4293 4329
= 18125 18126
* 225 738
+ 18128 8
+ 18128 1
+ 5 18130
= 18129 18131
all 18132
spec 34 4294 1673
spec 18133 4281 18134
spec 18127 12297 18135
subst 18112 18114 17988 18124 18136
refl 18108
law 18138
subst 18111 18107 17988 18137 18139
+ 4327 12337
+ 12320 4329
= 18141 18142
spec 18133 64 18134
spec 18143 18100 18144
subst 18106 18108 17989 18140 18145
* 694 1
+ 12297 18147
+ 4294 18148
+ 4327 17977
= 18150 4329
= 17977 1
+ 64 4281
+ 12297 18153
+ 12320 4293
+ 4282 18155
= 18156 1
+ 12297 4281
+ 64 18158
+ 4282 4293
+ 12320 18160
= 18161 12337
spec 14514 4281 14515
refl 18159
law 18164
subst 18162 18158 18100 18163 18165
+ 4282 12337
= 18167 18020
spec 14688 64 14689
spec 18168 4281 18169
subst 18157 18159 18101 18166 18170
= 17977 13652
= 17976 1
* 17994 1
* 17996 5
= 18175 1
+ 59 3684
+ 69 4271
= 18178 1
+ 64 3684
+ 12320 4271
= 18181 12337
refl 18180
law 18183
subst 18182 3684 4281 4445 18184
= 18178 12161
refl 18177
law 18187
subst 18186 59 64 13708 18188
subst 18179 18180 18153 18185 18189
spec 18075 1 18081
subst 18176 18177 18153 18190 18191
= 17976 64
refl 18147
law 18194
subst 18193 694 17994 18093 18195
subst 18173 18174 18153 18192 18196
refl 18148
law 18198
subst 18172 18147 18153 18197 18199
subst 18152 18154 18101 18171 18200
refl 18149
law 18202
subst 18151 18148 18101 18201 18203
+ 1 17977
= 17978 18205
+ 1990 18148
refl 18207
law 18208
subst 18206 1990 4294 18042 18209
subst 17986 18149 18102 18204 18210
subst 17986 18102 17989 18146 18211
subst 17986 17989 17990 18099 18212
subst 17980 113 17 17985 18213
subst 17970 694 127 17975 18214
mp 17966 17967 18215
intro 18216
mp 17963 1673 18217
intro 18218
gen 18219
mp 116 1673 18220
intro 18221
dne 18222
mp 17958 1673 18223
intro 18224
gen 18225
mp 131 1673 18226
intro 18227
dne 18228
intro 18229
intro 18230
gen 18231
gen 18232
gen 18233
gen 18234
mp 158 17953 18235
intro 18236
+ 1991 1
= 18238 133
imp 18239 89
all 18240
imp 18241 89
+ 731 127
+ 18243 1
= 18244 1991
imp 18245 89
all 18246
imp 18247 89
+ 1991 8
= 18249 133
spec 18246 8 1673
+ 18243 18
= 18252 1748
+ 11519 1
= 18252 18254
= 18252 1
+ 5 3596
+ 1 18257
+ 694 113
+ 11519 1758
= 1 18260
= 18260 1
+ 17994 1748
+ 17996 17918
= 18264 1
+ 1 3596
+ 5 18266
spec 32 3596 11952
+ 225 1748
+ 5 18269
+ 731 17918
+ 17 18271
= 18272 25
= 18271 1
+ 1 1991
+ 5 18243
= 18276 8
spec 11823 112 11824
refl 18275
law 18279
subst 18277 1991 3596 18278 18280
+ 731 8
+ 5 9871
= 18282 18283
+ 738 8
+ 5 4077
= 18285 18286
all 18287
spec 34 225 1673
spec 18288 1 18289
spec 18284 112 18290
subst 18274 18275 18266 18281 18291
refl 18270
law 18293
subst 18273 18269 18266 18292 18294
+ 17996 1
+ 17 9871
= 18296 18297
spec 11630 225 11631
spec 18298 1748 18299
subst 18265 18270 18267 18295 18300
subst 18265 18267 18258 18268 18301
+ 17994 113
+ 17996 1758
= 18304 18296
refl 18303
law 18306
subst 18305 113 1748 17565 18307
+ 1 1758
= 18260 18309
refl 18259
law 18311
subst 18310 694 17994 18093 18312
subst 18262 18303 18263 18308 18313
subst 18262 18263 18258 18302 18314
subst 18261 18259 18258 18315 18312
+ 3596 13
+ 4001 9127
= 18318 1
+ 1 17994
+ 112 18320
+ 5 17996
+ 127 18322
= 18323 1
+ 112 17994
+ 1 18325
+ 127 17996
+ 5 18327
= 18328 8
+ 127 25
= 18330 17904
spec 4068 5 4069
spec 18331 225 18332
refl 18326
law 18334
subst 18329 18325 18257 18333 18335
spec 1738 17994 12096
subst 18324 18326 18258 18336 18337
+ 225 13
+ 112 18339
+ 731 9127
+ 127 18341
= 18342 128
= 18341 1
+ 1 694
+ 5 11519
= 18346 8
refl 18345
law 18348
subst 18347 694 17994 18093 18349
spec 18284 5 18290
subst 18344 18345 18320 18350 18351
refl 18340
law 18353
subst 18343 18339 18320 18352 18354
+ 4001 1
+ 127 9871
= 18356 18357
spec 4090 225 4091
spec 18358 13 18359
subst 18319 18340 18321 18355 18360
subst 18319 18321 18258 18338 18361
+ 3596 8
+ 4001 18
= 18364 18356
refl 18363
law 18366
subst 18365 8 13 11896 18367
+ 1 18
= 18252 18369
refl 18249
law 18371
subst 18370 1991 3596 18278 18372
subst 18256 18363 18317 18368 18373
subst 18256 18317 18258 18362 18374
subst 18256 18258 18259 18316 18375
subst 18255 113 17 17985 18376
subst 18253 694 127 17975 18377
mp 18250 18251 18378
intro 18379
mp 18248 1673 18380
intro 18381
gen 18382
mp 116 1673 18383
intro 18384
dne 18385
mp 18242 1673 18386
intro 18387
gen 18388
mp 131 1673 18389
intro 18390
dne 18391
intro 18392
intro 18393
gen 18394
gen 18395
gen 18396
gen 18397
mp 145 18237 18398
intro 18399
= 1736 17
spec 16069 8 1673
+ 225 18
= 18403 1
= 18403 13
= 1 9808
subst 18406 1758 112 1673 9946
subst 6366 112 1758 18407 6603
+ 1 17918
+ 9808 5
= 1 18410
= 18410 1
+ 10131 5
= 18413 1
+ 5 2985
spec 32 127 11952
+ 17 694
= 18417 25
spec 2900 1 2901
refl 1737
law 18420
subst 18418 128 2985 18419 18421
+ 10131 1
+ 17 2898
= 18423 18424
spec 11630 127 11631
spec 18425 1 18426
subst 18414 1737 18415 18422 18427
subst 18414 18415 18409 18416 18428
= 18410 13
spec 2900 5 2901
refl 1759
law 18432
subst 18430 1758 17918 18431 18433
subst 18412 17927 18409 18429 18434
subst 18411 1759 18409 18435 18433
+ 127 13
+ 225 9127
= 18438 1
+ 5 9808
= 18440 8
refl 18309
law 18442
subst 18441 1758 17918 18431 18443
all 18284
spec 34 127 1673
spec 18445 1 18446
spec 4067 5 18447
subst 18439 18309 18409 18444 18448
= 18403 2898
refl 1736
law 18451
subst 18450 8 13 11896 18452
subst 18404 18437 18409 18449 18453
subst 18404 18409 1759 18436 18454
subst 18405 1758 112 18408 18455
subst 18404 113 17 17985 18456
mp 18401 18402 18457
intro 18458
mp 16071 1673 18459
intro 18460
gen 18461
mp 116 1673 18462
intro 18463
dne 18464
mp 11201 1673 18465
intro 18466
gen 18467
mp 116 1673 18468
intro 18469
dne 18470
intro 18471
intro 18472
gen 18473
gen 18474
gen 18475
mp 126 18400 18476
intro 18477
= 14225 1
spec 106 0 1673
= 14227 1
subst 18481 5 1 1673 14231
mp 18479 18480 18482
intro 18483
intro 18484
gen 18485
gen 18486
mp 111 18478 18487
intro 18488
= 5751 193
spec 100 51 1673
= 1 6
subst 18492 193 341 14269 17716
subst 14255 341 193 18493 14253
mp 18490 18491 18494
intro 18495
gen 18496
mp 103 18489 18497
intro 18498
spec 95 1 1673
spec 3 1 1673
mp 3 18500 18501
intro 18502
gen 18503
mp 98 18499 18504
intro 18505
= 5592 1
spec 90 0 1673
mp 18507 18508 14259
intro 18509
gen 18510
mp 93 18506 18511
intro 18512
* 69 193
* 5 193
* 17 18515
= 18514 18516
imp 84 18517
all 18518
* 59 0
* 1 0
* 5 18521
= 18520 18522
ind 84
* 69 0
= 18525 1
* 5 0
* 17 0
= 18528 70
= 1 18527
mul0 1
law 18531
refl 18521
law 18533
subst 18530 18521 0 18532 18534
refl 18527
law 18536
subst 18529 0 18521 18535 18537
= 1 18528
mul0 5
law 18540
subst 18539 18527 0 18541 18537
subst 15777 18527 18522 18538 18542
mul0 59
law 18544
subst 18526 0 18522 18543 18545
mp 18523 18524 18546
* 587 6
= 18548 1
+ 82 69
* 587 5
+ 18551 587
= 18552 1
+ 83 69
+ 14938 587
= 18555 1
+ 59 5
* 17 18557
+ 69 17
* 112 18559
= 18560 531
* 17 6
= 1 18562
mulS 5 1
law 18564
refl 18515
law 18566
subst 18563 18515 18557 18565 18567
refl 18558
law 18569
subst 18561 18557 18515 18568 18570
= 1 18560
+ 69 1
* 112 18573
+ 14938 531
= 18574 18575
spec 12510 59 12511
spec 18576 5 18577
subst 18572 18558 18554 18578 18570
subst 18556 18558 18516 18571 18579
= 18552 14007
refl 18550
law 18582
subst 18581 82 83 1673 18583
subst 18553 18554 18516 18580 18584
mulS 69 1
law 18586
subst 18549 18550 18516 18585 18587
intro 18588
gen 18589
mp 18519 18547 18590
gen 18591
gen 18592
mp 87 18513 18593
intro 18594
* 2966 5
= 18596 1
* 1 18
* 5 2966
= 18599 1
+ 13620 64
+ 12297 12320
= 18602 1
+ 70 64
+ 148 12320
+ 148 1
= 18605 18606
spec 66 1 1673
spec 65 5 18608
refl 18604
law 18610
subst 18607 64 59 18609 18611
+ 1 12320
= 18602 18613
spec 65 17 18608
refl 18601
law 18616
subst 18614 13620 70 18615 18617
subst 18603 18604 77 18612 18618
* 5 113
+ 12297 59
= 18620 18621
spec 73 17 11769
spec 18622 5 18623
subst 18600 18601 77 18619 18624
* 2966 1
* 1 2966
= 18626 18627
spec 66 18 1673
spec 18628 1 18629
subst 18597 18598 77 18625 18630
gen 18631
gen 18632
gen 18633
mp 81 18595 18634
intro 18635
* 17 17740
* 17 193
+ 69 18638
= 18637 18639
imp 72 18640
all 18641
* 5 5592
+ 59 18527
= 18643 18644
ind 72
* 17 14225
= 18647 1
= 69 1
+ 59 0
+ 69 0
= 18651 18573
refl 18650
law 18653
subst 18652 0 18527 18542 18654
= 1 18651
add0 59
law 18657
subst 18656 18650 59 18658 18654
subst 18649 18650 18644 18655 18659
= 18647 70
refl 18643
law 18662
subst 18661 5592 1 14259 18663
subst 18648 59 18644 18660 18664
mp 18645 18646 18665
* 112 17754
= 18667 1
* 17 9
* 112 395
= 18670 1
+ 68 17
+ 2969 112
= 18673 1
+ 71 17
+ 587 148
+ 18676 112
= 18677 1
+ 70 17
+ 69 18679
+ 148 112
+ 587 18681
+ 587 1
= 18682 18683
* 112 6
= 1 18685
mulS 17 1
law 18687
refl 18638
law 18689
subst 18686 18638 18679 18688 18690
refl 18680
law 18692
subst 18684 18679 18638 18691 18693
+ 18676 1
+ 587 18606
= 18695 18696
+ 1591 5
+ 18698 1
+ 1591 8
= 18699 18700
all 18701
spec 23 69 1673
spec 18702 70 18703
spec 18697 17 18704
subst 18678 18680 18639 18694 18705
= 18673 1748
refl 18672
law 18708
subst 18707 68 71 1673 18709
subst 18674 18675 18639 18706 18710
mulS 17 8
law 18712
subst 18671 18672 18639 18711 18713
= 18667 531
addS 5 1
law 18716
refl 18637
law 18718
subst 18715 17740 9 18717 18719
subst 18668 18669 18639 18714 18720
intro 18721
gen 18722
mp 18642 18666 18723
gen 18724
gen 18725
mp 75 18636 18726
intro 18727
= 18515 16279
imp 65 18729
all 18730
= 18521 48
ind 65
= 18527 1
* 0 5
= 1 18735
spec 49 1 1673
refl 48
law 18738
subst 18736 48 0 18737 18739
subst 18734 0 48 18740 18532
mp 18732 18733 18741
= 18562 1
= 18559 1
+ 64 5
* 6 17
= 1 18746
spec 62 1 1673
spec 61 5 18748
refl 16279
law 18750
subst 18747 16279 18745 18749 18751
= 18559 42
refl 18557
law 18754
subst 18753 59 64 1673 18755
subst 18744 18745 16279 18752 18756
subst 18743 18557 16279 18757 18565
intro 18758
gen 18759
mp 18731 18742 18760
gen 18761
mp 67 18728 18762
intro 18763
* 6 193
+ 18515 193
= 18765 18766
imp 61 18767
all 18768
+ 18521 0
= 16419 18770
ind 61
= 16423 1
+ 18527 0
= 1 18774
add0 18521
law 18776
refl 18770
law 18778
subst 18775 18770 18521 18777 18779
subst 15777 18521 18770 18780 18535
subst 18773 0 18770 18781 16427
mp 18771 18772 18782
* 168 6
= 18784 1
+ 14478 168
= 18786 1
+ 60 6
+ 69 5
+ 18789 168
= 18790 1
+ 60 5
s 18792
+ 18789 17
s 18794
= 18795 1
+ 18557 1
s 18797
+ 18559 5
s 18799
= 18800 1
+ 18557 193
+ 18559 6
= 18803 17742
refl 18802
law 18805
subst 18804 18557 18515 18568 18806
= 1 18803
addS 18557 1
law 18809
subst 18808 18802 18798 18810 18806
subst 18801 18802 18766 18807 18811
= 18795 193
+ 18789 1
+ 18573 5
= 18814 18815
+ 677 1
+ 18683 5
= 18817 18818
all 18819
spec 29 59 1673
spec 18820 1 18821
spec 18816 5 18822
refl 18793
law 18824
subst 18813 18792 18797 18823 18825
subst 18796 18798 18766 18812 18826
addS 60 5
law 18828
subst 18791 18793 18766 18827 18829
= 18786 17746
subst 18831 58 60 1673 16548
subst 18787 18788 18766 18830 18832
mulS 6 1
law 18834
subst 18785 16546 18766 18833 18835
intro 18836
gen 18837
mp 18769 18783 18838
gen 18839
mp 63 18764 18840
intro 18841
* 51 193
= 18843 193
imp 56 18844
all 18845
* 51 0
= 18847 0
ind 56
mul0 51
law 18850
mp 18848 18849 18851
* 51 6
= 18853 1
+ 55 51
+ 342 51
= 18856 1
+ 55 0
s 18858
+ 342 0
s 18860
= 18861 1
s 55
= 343 193
refl 18863
law 18865
subst 18864 55 1 1673 18866
= 18861 193
add0 55
law 18869
refl 18859
law 18871
subst 18868 18858 55 18870 18872
subst 18862 18863 193 18867 18873
addS 55 0
law 18875
subst 18857 18859 193 18874 18876
mulS 51 1
law 18878
subst 18854 18855 193 18877 18879
intro 18880
gen 18881
mp 18846 18852 18882
mp 57 18842 18883
intro 18884
= 11716 1
+ 18521 1
+ 18527 5
= 18888 1
= 18888 13
refl 18887
law 18891
subst 18890 18521 0 18532 18892
subst 18889 2 1 18501 18893
mulS 1 0
law 18895
subst 18886 18887 1 18894 18896
gen 18897
mp 54 18885 18898
intro 18899
* 0 193
= 18901 0
imp 49 18902
all 18903
* 0 0
= 18905 0
ind 49
mul0 0
law 18908
mp 18906 18907 18909
* 0 6
= 18911 1
+ 48 0
+ 18735 0
= 18914 1
add0 48
law 18916
subst 18915 48 0 1673 18917
mulS 0 1
law 18919
subst 18912 18913 0 18918 18920
intro 18921
gen 18922
mp 18904 18910 18923
mp 50 18900 18924
intro 18925
= 113 25
imp 18927 6225
= 128 8
= 127 5
imp 18929 18930
all 18931
spec 40 17 1673
spec 18932 5 18933
spec 18928 1 18934
= 135 1
= 3686 1
spec 14 5 14252
subst 18937 13 8 18938 1673
subst 18936 42 8 18939 17836
mp 36 18935 18940
intro 18941
gen 18942
gen 18943
gen 18944
mp 47 18926 18945
intro 18946
+ 17 193
= 18948 17740
imp 18949 37
imp 38 18950
all 18951
= 14225 5592
imp 18953 104
ind 38
subst 18481 5592 1 14259 1673
subst 6171 14225 1 18956 17759
intro 18957
mp 18954 18955 18958
= 17797 9
inj 25 8
law 18961
+ 112 6
= 18963 1
subst 18964 17740 9 18717 1673
= 1 18963
addS 17 1
law 18967
refl 18948
law 18969
subst 18966 18948 17797 18968 18970
subst 17799 18948 9 18965 18971
mp 18960 18962 18972
mp 36 1673 18973
intro 18974
intro 18975
gen 18976
mp 18952 18959 18977
gen 18978
gen 18979
mp 41 18947 18980
intro 18981
+ 112 18
= 18983 1
+ 2966 5
= 18985 1
+ 9127 1
+ 2983 1
= 18988 12364
spec 11630 17 11631
spec 18989 1 18990
= 18985 13
spec 1749 5 1750
refl 19
law 18994
subst 18992 18 9127 18993 18995
subst 18986 18987 31 18991 18996
= 1 18985
+ 2966 1
= 18999 12363
spec 1761 5 1762
spec 19000 1 19001
subst 18998 19 20 19002 18995
subst 18984 19 31 18997 19003
gen 19004
gen 19005
gen 19006
mp 35 18982 19007
intro 19008
+ 17 13
+ 135 17
= 1 19011
spec 1761 1 1762
spec 11629 5 19013
refl 26
law 19015
subst 19012 26 19010 19014 19016
= 18983 113
refl 20
law 19019
subst 19018 8 13 11896 19020
subst 18984 19010 26 19017 19021
subst 18986 20 26 19022 19002
gen 19023
gen 19024
gen 19025
mp 30 19009 19026
intro 19027
+ 18 193
+ 17 17740
= 19029 19030
imp 21 19031
all 19032
+ 8 0
+ 5 5592
= 19034 19035
ind 21
+ 18 0
= 19038 1
= 18 25
= 1 14225
refl 5592
law 19042
subst 19041 5592 1 14259 19043
subst 19040 1 5592 19044 6678
add0 8
law 19046
subst 19039 8 19035 19045 19047
mp 19036 19037 19048
+ 2966 6
= 19050 1
s 19
s 18985
= 19053 1
s 20
s 18983
= 19056 1
+ 17 9
+ 112 395
= 19059 113
= 1 17754
subst 19061 17740 9 18717 17770
refl 19058
law 19063
subst 19060 9 17740 19062 19064
= 1 19059
addS 17 8
law 19067
subst 19066 19058 19055 19068 19064
subst 19057 19058 19030 19065 19069
= 19053 193
refl 19052
law 19072
subst 19071 19 20 1673 19073
subst 19054 19055 19030 19070 19074
addS 18 1
law 19076
subst 19051 19052 19030 19075 19077
intro 19078
gen 19079
mp 19033 19049 19080
gen 19081
gen 19082
mp 24 19028 19083
intro 19084
= 17740 14197
imp 14 19086
all 19087
= 5592 2
ind 14
+ 0 5
= 1 19091
refl 2
law 19093
subst 19092 2 1 18501 19094
subst 18479 1 2 19095 14259
mp 19089 19090 19096
= 395 1
s 13
= 1 14200
spec 11 1 1673
spec 10 5 19101
subst 19100 14197 19099 19102 14271
= 395 193
refl 9
law 19105
subst 19104 8 13 1673 19106
subst 19098 19099 14197 19103 19107
subst 17755 9 14197 19108 18717
intro 19109
gen 19110
mp 19088 19097 19111
gen 19112
mp 16 19085 19113
intro 19114
+ 6 193
s 17740
= 19116 19117
imp 10 19118
all 19119
+ 193 0
= 19121 14256
ind 10
+ 6 0
= 19124 1
subst 17691 1 5592 19044 17716
add0 193
law 19127
subst 19125 193 14256 19126 19128
mp 19122 19123 19129
+ 168 6
= 19131 1
s 7
s 14203
= 19134 1
s 9
s 395
= 19137 193
refl 19136
law 19139
subst 19138 9 17740 19062 19140
= 19134 193
refl 19133
law 19143
subst 19142 7 9 1673 19144
subst 19135 19136 19117 19141 19145
addS 6 1
law 19147
subst 19132 19133 19117 19146 19148
intro 19149
gen 19150
mp 19120 19130 19151
gen 19152
mp 12 19115 19153
intro 19154
+ 0 193
= 19156 193
imp 3 19157
all 19158
+ 0 0
= 19160 0
ind 3
add0 0
law 19163
mp 19161 19162 19164
+ 0 6
= 19166 1
s 2
s 19091
= 19169 193
refl 19168
law 19171
subst 19170 2 1 1673 19172
addS 0 1
law 19174
subst 19167 19168 193 19173 19175
intro 19176
gen 19177
mp 19159 19165 19178
mp 4 19155 19179"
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
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part10.rest 4 result11
    (link Peanis.Theory.pa target part11.rest 1 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ ((n1 * n1) + (n2 * n2))) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n4))) + ((n1 * n1) + (n2 * n2)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ ((n1 * n2) + (n2 * (n1 + n2)))) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) * n4))) + ((n1 * n2) + (n2 * (n1 + n2))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n0))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ ((n1 * n1) + (n2 * n2))) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n4))) + ((n1 * n1) + (n2 * n2))))))))))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ ((n1 * n2) + (n2 * (n1 + n2)))) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) * n4))) + ((n1 * n2) + (n2 * (n1 + n2)))))))))))))))))) :=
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
