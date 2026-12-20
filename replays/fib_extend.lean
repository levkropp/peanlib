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
v n7
s 43
= 42 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
v n4
* 40 51
s 52
= 50 53
imp 54 8
all 55
imp 56 8
v n5
* 2 53
+ 59 12
= 58 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 57 65
imp 66 8
s 4
+ 68 2
* 41 51
s 70
= 69 71
imp 72 8
all 73
imp 74 8
* 2 71
+ 76 4
= 58 77
imp 78 8
all 79
imp 80 8
imp 81 8
imp 75 82
imp 83 8
+ 12 4
s 85
+ 86 2
s 41
* 88 51
s 89
= 87 90
imp 91 8
all 92
imp 93 8
* 2 90
+ 95 85
= 58 96
imp 97 8
all 98
imp 99 8
imp 100 8
imp 94 101
imp 102 8
imp 84 103
imp 67 104
imp 48 105
all 106
all 107
all 108
+ 40 2
s 51
s 111
* 112 4
s 113
= 110 114
imp 115 8
all 116
imp 117 8
* 2 114
+ 119 39
= 12 120
imp 121 8
all 122
imp 123 8
imp 124 8
imp 118 125
imp 126 8
imp 127 8
imp 109 128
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
v n8
= 42 143
imp 144 8
all 145
imp 146 8
imp 147 105
all 148
all 149
all 150
s 58
* 152 4
s 153
= 110 154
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
imp 151 168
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
s 143
s 183
= 42 184
imp 185 8
all 186
imp 187 8
imp 188 105
all 189
all 190
all 191
+ 39 51
s 193
+ 194 2
s 152
s 196
* 197 4
s 198
= 195 199
imp 200 8
all 201
imp 202 8
* 2 199
+ 204 193
= 12 205
imp 206 8
all 207
imp 208 8
imp 209 8
imp 203 210
imp 211 8
imp 212 8
imp 192 213
imp 214 8
imp 215 8
imp 38 216
imp 217 8
imp 218 8
imp 21 219
imp 220 8
imp 221 8
all 222
imp 223 8
imp 224 8
all 225
imp 226 8
imp 227 8
imp 182 228
imp 229 8
imp 230 8
all 231
imp 232 8
imp 142 233
all 234
all 235"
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
s 112
= 7 222
imp 223 89
all 224
imp 225 89
* 222 1
+ 227 5
= 228 17
imp 229 89
all 230
imp 231 89
imp 232 89
imp 226 233
imp 234 89
imp 235 89
all 236
imp 237 89
all 238
all 239
* 168 112
s 241
= 7 242
imp 243 89
all 244
imp 245 89
* 242 1
+ 247 5
= 248 127
imp 249 89
all 250
imp 251 89
imp 252 89
imp 246 253
imp 254 89
* 1 242
+ 256 5
= 127 257
imp 258 89
all 259
imp 260 89
imp 261 89
imp 246 262
imp 263 89
imp 255 264
all 265
all 266
all 267
all 268
imp 264 89
all 270
imp 271 89
all 272
all 273
all 274
= 216 17
imp 276 89
all 277
imp 278 89
= 216 5
imp 280 89
all 281
imp 282 89
= 216 69
imp 284 89
all 285
imp 286 89
imp 283 287
imp 279 288
all 289
all 290
* 112 1
= 292 17
imp 293 89
all 294
imp 295 89
= 292 69
imp 297 89
all 298
imp 299 89
imp 296 300
all 301
all 302
all 303
imp 173 108
all 305
all 306
= 25 69
imp 308 89
all 309
imp 310 89
imp 283 311
all 312
all 313
= 8 112
imp 315 89
all 316
imp 317 89
= 59 17
imp 319 89
all 320
imp 321 89
imp 318 322
imp 283 323
all 324
imp 121 89
imp 325 326
imp 327 89
imp 328 89
imp 283 329
imp 330 89
imp 331 89
all 332
imp 333 89
all 334
all 335
imp 283 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 283 345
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
imp 283 369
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
* 222 364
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
imp 283 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 222 127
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
imp 279 440
all 441
all 442
s 227
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 222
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
imp 318 497
imp 283 498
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
imp 318 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 264 363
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
= 169 222
imp 583 89
all 584
imp 585 89
+ 227 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 228 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 226 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 264 255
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
imp 325 658
imp 283 659
all 660
all 661
all 662
all 663
+ 222 1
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
imp 699 264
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
* 51 5
s 758
= 216 759
imp 760 89
all 761
imp 762 89
* 1 759
+ 764 0
= 17 765
imp 766 89
all 767
imp 768 89
imp 769 89
imp 763 770
imp 771 89
s 51
+ 773 1
* 773 5
s 775
= 774 776
imp 777 89
all 778
imp 779 89
* 1 776
+ 781 51
= 17 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 780 787
imp 788 89
s 222
+ 790 1
s 519
= 791 792
imp 793 89
all 794
imp 795 89
* 790 127
s 797
= 7 798
imp 799 89
all 800
imp 801 89
* 1 798
+ 803 5
= 364 804
imp 805 89
all 806
imp 807 89
imp 808 89
imp 802 809
imp 810 89
s 18
+ 812 1
s 790
* 814 127
s 815
= 813 816
imp 817 89
all 818
imp 819 89
* 1 816
+ 821 18
= 364 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 820 827
imp 828 89
imp 811 829
imp 469 830
imp 796 831
all 832
all 833
all 834
s 561
* 836 5
s 837
= 665 838
imp 839 89
all 840
imp 841 89
* 1 838
+ 843 112
= 17 844
imp 845 89
all 846
imp 847 89
imp 848 89
imp 842 849
imp 850 89
imp 851 89
imp 835 852
imp 853 89
imp 854 89
imp 789 855
imp 856 89
imp 857 89
imp 772 858
imp 859 89
imp 860 89
all 861
imp 862 89
imp 863 89
all 864
hyp
= 791 723
imp 867 89
all 868
imp 869 89
imp 870 831
all 871
all 872
all 873
s 512
* 875 5
s 876
= 665 877
imp 878 89
all 879
imp 880 89
* 1 877
+ 882 112
= 17 883
imp 884 89
all 885
imp 886 89
imp 887 89
imp 881 888
imp 889 89
imp 890 89
imp 874 891
imp 892 89
imp 893 89
imp 789 894
imp 895 89
imp 896 89
imp 772 897
imp 898 89
imp 899 89
all 900
imp 901 89
imp 902 89
all 903
imp 904 89
s 723
s 906
= 791 907
imp 908 89
all 909
imp 910 89
imp 911 831
all 912
all 913
all 914
+ 112 364
s 916
+ 917 1
s 875
s 919
* 920 5
s 921
= 918 922
imp 923 89
all 924
imp 925 89
* 1 922
+ 927 916
= 17 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 926 933
imp 934 89
imp 935 89
imp 915 936
imp 937 89
imp 938 89
imp 789 939
imp 940 89
imp 941 89
imp 772 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 950 89
imp 905 951
imp 952 89
imp 953 89
all 954
imp 955 89
v n10
= 791 957
imp 958 89
all 959
imp 960 89
imp 961 831
all 962
all 963
all 964
* 792 5
s 966
= 665 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 112
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 965 981
imp 982 89
imp 983 89
imp 789 984
imp 985 89
imp 986 89
imp 772 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
s 957
s 996
= 791 997
imp 998 89
all 999
imp 1000 89
imp 1001 831
all 1002
all 1003
all 1004
+ 112 512
s 1006
+ 1007 1
s 792
s 1009
* 1010 5
s 1011
= 1008 1012
imp 1013 89
all 1014
imp 1015 89
* 1 1012
+ 1017 1006
= 17 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1016 1023
imp 1024 89
imp 1025 89
imp 1005 1026
imp 1027 89
imp 1028 89
imp 789 1029
imp 1030 89
imp 1031 89
imp 772 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 995 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
* 563 17
s 1047
= 7 1048
imp 1049 89
all 1050
imp 1051 89
* 1 1048
+ 1053 5
= 112 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1052 1059
imp 1060 89
imp 1061 89
all 1062
= 364 257
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
imp 246 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
all 1073
spec 274 5 866
spec 1074 1 1075
spec 272 112 1076
v n11
= 791 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 831
all 1083
all 1084
all 1085
s 690
* 1087 5
s 1088
= 665 1089
imp 1090 89
all 1091
imp 1092 89
* 1 1089
+ 1094 112
= 17 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1093 1100
imp 1101 89
imp 1102 89
imp 1086 1103
imp 1104 89
imp 1105 89
imp 789 1106
imp 1107 89
imp 1108 89
imp 772 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
s 1078
s 1118
= 791 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 831
all 1124
all 1125
all 1126
+ 112 519
s 1128
+ 1129 1
s 1087
s 1131
* 1132 5
s 1133
= 1130 1134
imp 1135 89
all 1136
imp 1137 89
* 1 1134
+ 1139 1128
= 17 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1138 1145
imp 1146 89
imp 1147 89
imp 1127 1148
imp 1149 89
imp 1150 89
imp 789 1151
imp 1152 89
imp 1153 89
imp 772 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 1117 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
spec 1166 1 866
= 127 765
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
imp 763 1174
imp 1175 89
= 127 782
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 780 1181
imp 1182 89
= 519 462
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 460 1188
imp 1189 89
= 519 804
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 802 1195
imp 1196 89
= 519 822
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 820 1202
imp 1203 89
imp 1197 1204
imp 1190 1205
imp 870 1206
all 1207
all 1208
all 1209
= 169 877
imp 1211 89
all 1212
imp 1213 89
+ 882 17
= 127 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
imp 1214 1220
imp 1221 89
imp 1222 89
imp 1210 1223
imp 1224 89
imp 1225 89
imp 1183 1226
imp 1227 89
imp 1228 89
imp 1176 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
spec 993 17 866
* 51 17
s 1236
= 216 1237
imp 1238 89
all 1239
imp 1240 89
* 1 1237
+ 1242 0
= 112 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1241 1248
imp 1249 89
* 773 17
s 1251
= 774 1252
imp 1253 89
all 1254
imp 1255 89
* 1 1252
+ 1257 51
= 112 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1256 1263
imp 1264 89
= 791 690
imp 1266 89
all 1267
imp 1268 89
= 169 384
imp 1270 89
all 1271
imp 1272 89
* 1 384
+ 1274 17
= 512 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1273 1280
imp 1281 89
* 790 364
s 1283
= 7 1284
imp 1285 89
all 1286
imp 1287 89
* 1 1284
+ 1289 5
= 512 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1288 1295
imp 1296 89
* 814 364
s 1298
= 813 1299
imp 1300 89
all 1301
imp 1302 89
* 1 1299
+ 1304 18
= 512 1305
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 1303 1310
imp 1311 89
imp 1297 1312
imp 1282 1313
imp 1269 1314
all 1315
all 1316
all 1317
imp 1318 1062
imp 1319 89
imp 1320 89
imp 1265 1321
imp 1322 89
imp 1323 89
imp 1250 1324
imp 1325 89
spec 1232 5 866
mp 1250 866 866
mp 1265 866 866
= 791 1087
imp 1330 89
all 1331
imp 1332 89
+ 836 1
= 1334 906
imp 1335 89
all 1336
imp 1337 89
* 561 512
s 1339
= 665 1340
imp 1341 89
all 1342
imp 1343 89
* 1 1340
+ 1345 112
= 519 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 1344 1351
imp 1352 89
* 836 512
s 1354
= 7 1355
imp 1356 89
all 1357
imp 1358 89
* 1 1355
+ 1360 5
= 519 1361
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
imp 1359 1366
imp 1367 89
s 135
+ 1369 1
s 836
* 1371 512
s 1372
= 1370 1373
imp 1374 89
all 1375
imp 1376 89
* 1 1373
+ 1378 135
= 519 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 1377 1384
imp 1385 89
imp 1368 1386
imp 1353 1387
imp 1338 1388
s 563
+ 1390 1
= 1391 996
imp 1392 89
all 1393
imp 1394 89
* 563 519
s 1396
= 169 1397
imp 1398 89
all 1399
imp 1400 89
* 1 1397
+ 1402 17
= 690 1403
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
imp 1401 1408
imp 1409 89
* 1390 519
s 1411
= 7 1412
imp 1413 89
all 1414
imp 1415 89
* 1 1412
+ 1417 5
= 690 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1416 1423
imp 1424 89
s 1390
* 1426 519
s 1427
= 813 1428
imp 1429 89
all 1430
imp 1431 89
* 1 1428
+ 1433 18
= 690 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1432 1439
imp 1440 89
imp 1425 1441
imp 1410 1442
imp 1395 1443
all 1444
= 791 1118
imp 1446 89
all 1447
imp 1448 89
* 222 690
s 1450
= 169 1451
imp 1452 89
all 1453
imp 1454 89
* 1 1451
+ 1456 17
= 723 1457
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
imp 1455 1462
imp 1463 89
* 790 690
s 1465
= 7 1466
imp 1467 89
all 1468
imp 1469 89
* 1 1466
+ 1471 5
= 723 1472
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
imp 1470 1477
imp 1478 89
* 814 690
s 1480
= 813 1481
imp 1482 89
all 1483
imp 1484 89
* 1 1481
+ 1486 18
= 723 1487
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
imp 1485 1492
imp 1493 89
imp 1479 1494
imp 1464 1495
imp 1449 1496
all 1497
all 1498
spec 1499 17 866
spec 1445 5 1500
spec 1389 1 1501
+ 690 1
= 1503 1087
imp 1504 89
all 1505
imp 1506 89
= 1334 723
imp 1508 89
all 1509
imp 1510 89
+ 723 1
= 1512 5
imp 1513 89
all 1514
imp 1515 89
= 1334 5
imp 1517 89
all 1518
imp 1519 89
imp 1516 1520
imp 1511 1521
= 1391 17
imp 1523 89
all 1524
imp 1525 89
= 1391 5
imp 1527 89
all 1528
imp 1529 89
imp 108 1530
imp 1526 1531
all 1532
s 168
spec 125 1534 866
spec 1533 519 1535
spec 1522 792 1536
mp 1269 1537 866
spec 102 519 866
mp 1507 1538 1539
mp 1333 1502 1540
mp 1282 1541 866
mp 1297 1542 866
intro 1543
intro 1544
intro 1545
gen 1546
gen 1547
gen 1548
mp 1318 866 1549
mp 1061 1550 866
intro 1551
mp 1320 1329 1552
intro 1553
mp 1323 1328 1554
intro 1555
mp 1326 1327 1556
intro 1557
mp 1234 1235 1558
intro 1559
mp 995 866 1560
= 169 907
imp 1562 89
all 1563
imp 1564 89
imp 528 264
imp 1565 1566
all 1567
all 1568
imp 1569 89
imp 1025 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
= 665 1134
imp 1578 89
all 1579
imp 1580 89
+ 1139 112
= 17 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 1581 1587
imp 1588 89
= 169 997
imp 1590 89
all 1591
imp 1592 89
imp 1593 700
all 1594
all 1595
imp 1596 89
imp 1589 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
+ 1 112
imp 732 264
imp 683 1607
all 1608
all 1609
imp 1610 89
imp 679 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
all 1619
= 957 692
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 689 1625
imp 1626 89
imp 1627 264
imp 683 1628
all 1629
all 1630
imp 1631 89
imp 679 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
all 1640
all 1641
spec 715 17 866
spec 1642 5 1643
spec 1620 836 1644
spec 1605 1606 1645
+ 127 519
s 1647
+ 1648 1
= 1649 1134
imp 1650 89
all 1651
imp 1652 89
+ 1139 1647
= 17 1654
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 1653 1659
imp 1660 89
imp 1661 89
imp 1127 1662
imp 1663 89
imp 1664 89
imp 789 1665
imp 1666 89
imp 1667 89
imp 772 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
v n12
s 1677
s 1678
= 791 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 831
all 1684
all 1685
all 1686
+ 364 690
s 1688
+ 1689 1
s 907
* 1691 5
s 1692
= 1690 1693
imp 1694 89
all 1695
imp 1696 89
* 1 1693
+ 1698 1688
= 17 1699
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
imp 1697 1704
imp 1705 89
imp 1706 89
imp 1687 1707
imp 1708 89
imp 1709 89
imp 789 1710
imp 1711 89
imp 1712 89
imp 772 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
= 112 765
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 763 1726
imp 1727 89
= 112 782
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 780 1733
imp 1734 89
= 512 462
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 460 1740
imp 1741 89
= 512 804
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
imp 802 1747
imp 1748 89
= 512 822
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 820 1754
imp 1755 89
imp 1749 1756
imp 1742 1757
imp 1123 1758
all 1759
all 1760
all 1761
= 112 1654
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
imp 1653 1767
imp 1768 89
imp 1769 89
imp 1762 1770
imp 1771 89
imp 1772 89
imp 1735 1773
imp 1774 89
imp 1775 89
imp 1728 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
spec 1719 5 866
spec 1779 1 866
* 51 127
s 1784
= 216 1785
imp 1786 89
all 1787
imp 1788 89
* 1 1785
+ 1790 0
= 364 1791
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1789 1796
imp 1797 89
= 216 1009
imp 1799 89
all 1800
imp 1801 89
= 216 1131
imp 1803 89
all 1804
imp 1805 89
* 51 364
s 1807
= 7 1808
imp 1809 89
all 1810
imp 1811 89
* 1 1808
+ 1813 5
= 512 1814
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1812 1819
imp 1820 89
= 7 1237
imp 1822 89
all 1823
imp 1824 89
+ 1242 5
= 112 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1825 1831
imp 1832 89
imp 1821 1833
imp 1806 1834
spec 1568 0 866
spec 1835 0 1836
spec 220 875 866
mp 1802 1837 1838
mp 1798 1839 866
mp 772 866 1840
* 773 127
s 1842
= 774 1843
imp 1844 89
all 1845
imp 1846 89
* 1 1843
+ 1848 51
= 364 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1847 1854
imp 1855 89
= 774 1009
imp 1857 89
all 1858
imp 1859 89
= 774 1131
imp 1861 89
all 1862
imp 1863 89
* 773 364
s 1865
= 7 1866
imp 1867 89
all 1868
imp 1869 89
* 1 1866
+ 1871 5
= 512 1872
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
imp 1870 1877
imp 1878 89
= 7 1252
imp 1880 89
all 1881
imp 1882 89
+ 1257 5
= 112 1884
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
imp 1883 1889
imp 1890 89
imp 1879 1891
imp 1864 1892
spec 1568 51 866
spec 1893 51 1894
= 216 792
imp 1896 89
all 1897
imp 1898 89
= 774 6
imp 1900 89
all 1901
imp 1902 89
imp 283 1903
spec 175 51 866
spec 1904 875 1905
spec 220 512 866
mp 1899 1906 1907
mp 1860 1895 1908
mp 1856 1909 866
mp 789 866 1910
= 17 723
imp 1912 89
= 791 996
imp 1914 89
all 1915
imp 1916 89
* 814 519
s 1918
= 813 1919
imp 1920 89
all 1921
imp 1922 89
* 1 1919
+ 1924 18
= 690 1925
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
imp 1923 1930
imp 1931 89
+ 814 1
= 1933 997
imp 1934 89
all 1935
imp 1936 89
+ 1371 1
= 1938 1119
imp 1939 89
all 1940
imp 1941 89
* 1371 690
s 1943
= 7 1944
imp 1945 89
all 1946
imp 1947 89
* 1 1944
+ 1949 5
= 723 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1948 1955
imp 1956 89
* 1371 364
s 1958
= 7 1959
imp 1960 89
all 1961
imp 1962 89
* 1 1959
+ 1964 5
= 512 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1963 1970
imp 1971 89
imp 1957 1972
imp 1942 1973
= 169 1679
imp 1975 89
all 1976
imp 1977 89
* 168 723
s 1979
= 7 1980
imp 1981 89
all 1982
imp 1983 89
* 1 1980
+ 1985 5
= 957 1986
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
imp 1984 1991
imp 1992 89
imp 1993 528
imp 1978 1994
all 1995
spec 1996 1534 866
spec 1974 8 1997
= 1938 6
imp 1999 89
all 2000
imp 2001 89
imp 1520 2002
spec 175 1534 866
spec 2003 906 2004
mp 1917 2005 866
mp 1937 1998 2006
* 790 519
s 2008
= 7 2009
imp 2010 89
all 2011
imp 2012 89
* 1 2009
+ 2014 5
= 690 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 2013 2020
imp 2021 89
* 222 519
s 2023
= 169 2024
imp 2025 89
all 2026
imp 2027 89
* 1 2024
+ 2029 17
= 690 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2028 2035
imp 2036 89
= 1334 1118
imp 2038 89
all 2039
imp 2040 89
* 561 690
s 2042
= 665 2043
imp 2044 89
all 2045
imp 2046 89
* 1 2043
+ 2048 112
= 723 2049
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 2047 2054
imp 2055 89
* 836 690
s 2057
= 7 2058
imp 2059 89
all 2060
imp 2061 89
* 1 2058
+ 2063 5
= 723 2064
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
imp 2062 2069
imp 2070 89
= 1370 1944
imp 2072 89
all 2073
imp 2074 89
+ 1949 135
= 723 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2075 2081
imp 2082 89
imp 2071 2083
imp 2056 2084
imp 2041 2085
= 1391 1678
imp 2087 89
all 2088
imp 2089 89
* 563 723
s 2091
= 169 2092
imp 2093 89
all 2094
imp 2095 89
* 1 2092
+ 2097 17
= 957 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 2096 2103
imp 2104 89
* 1390 723
s 2106
= 7 2107
imp 2108 89
all 2109
imp 2110 89
* 1 2107
+ 2112 5
= 957 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
imp 2111 2118
imp 2119 89
* 1426 723
s 2121
= 813 2122
imp 2123 89
all 2124
imp 2125 89
* 1 2122
+ 2127 18
= 957 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 2126 2133
imp 2134 89
imp 2120 2135
imp 2105 2136
imp 2090 2137
all 2138
v n13
s 2140
= 791 2141
imp 2142 89
all 2143
imp 2144 89
* 222 957
s 2146
= 169 2147
imp 2148 89
all 2149
imp 2150 89
* 1 2147
+ 2152 17
= 1078 2153
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 2151 2158
imp 2159 89
* 790 957
s 2161
= 7 2162
imp 2163 89
all 2164
imp 2165 89
* 1 2162
+ 2167 5
= 1078 2168
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 2166 2173
imp 2174 89
* 814 957
s 2176
= 813 2177
imp 2178 89
all 2179
imp 2180 89
* 1 2177
+ 2182 18
= 1078 2183
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
imp 2181 2188
imp 2189 89
imp 2175 2190
imp 2160 2191
imp 2145 2192
all 2193
all 2194
spec 2195 17 866
spec 2139 5 2196
spec 2086 1 2197
mp 1917 2198 866
= 665 997
imp 2200 89
all 2201
imp 2202 89
all 1996
s 2141
= 169 2205
imp 2206 89
all 2207
imp 2208 89
* 168 957
s 2210
= 7 2211
imp 2212 89
all 2213
imp 2214 89
* 1 2211
+ 2216 5
= 1078 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 2215 2222
imp 2223 89
imp 2224 699
imp 2209 2225
all 2226
all 2227
= 562 1119
imp 2229 89
all 2230
imp 2231 89
* 561 364
s 2233
= 7 2234
imp 2235 89
all 2236
imp 2237 89
* 1 2234
+ 2239 5
= 512 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2238 2245
imp 2246 89
= 7 2043
imp 2248 89
all 2249
imp 2250 89
+ 2048 5
= 723 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 2251 2257
imp 2258 89
imp 2247 2259
imp 2232 2260
imp 2228 2261
v n14
s 2263
s 2264
= 169 2265
imp 2266 89
all 2267
imp 2268 89
* 168 1078
s 2270
= 7 2271
imp 2272 89
all 2273
imp 2274 89
* 1 2271
+ 2276 5
= 1677 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 2275 2282
imp 2283 89
imp 2284 732
imp 2269 2285
all 2286
all 2287
imp 528 1993
imp 1978 2289
imp 2288 2290
all 2291
* 168 1677
s 2293
= 7 2294
imp 2295 89
all 2296
imp 2297 89
* 1 2294
+ 2299 5
= 2140 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2298 2305
imp 2306 89
imp 2307 1993
imp 511 2308
all 2309
all 2310
imp 699 2224
imp 740 2312
imp 2311 2313
all 2314
all 2315
* 168 2140
s 2317
= 7 2318
imp 2319 89
all 2320
imp 2321 89
* 1 2318
+ 2323 5
= 2263 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2322 2329
imp 2330 89
= 1078 521
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
imp 518 2336
imp 2337 89
imp 2331 2338
imp 511 2339
all 2340
all 2341
= 723 643
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 641 2347
imp 2348 89
imp 2349 2284
imp 740 2350
imp 2342 2351
all 2352
all 2353
all 2354
* 168 2263
s 2356
= 7 2357
imp 2358 89
all 2359
imp 2360 89
v n15
* 1 2357
+ 2363 5
= 2362 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2361 2369
imp 2370 89
imp 2371 528
imp 511 2372
all 2373
all 2374
imp 747 2307
imp 740 2376
imp 2375 2377
all 2378
all 2379
all 2380
all 2381
v n16
= 2383 725
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
imp 722 2388
imp 2389 89
imp 2390 528
imp 511 2391
all 2392
all 2393
= 2263 521
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 518 2399
imp 2400 89
imp 747 2401
imp 740 2402
imp 2394 2403
all 2404
all 2405
all 2406
all 2407
all 2408
spec 756 519 866
spec 2409 512 2410
spec 2382 127 2411
spec 2355 112 2412
spec 2316 907 2413
spec 2292 17 2414
spec 2262 5 2415
mp 2204 2416 866
= 665 790
imp 2418 89
all 2419
imp 2420 89
= 562 836
imp 2422 89
all 2423
imp 2424 89
= 562 5
imp 2426 89
all 2427
imp 2428 89
imp 1520 2429
imp 2425 2430
+ 563 1
= 2432 17
imp 2433 89
all 2434
imp 2435 89
= 2432 5
imp 2437 89
all 2438
imp 2439 89
imp 108 2440
imp 2436 2441
all 2442
spec 125 168 866
spec 2443 1534 2444
spec 2431 907 2445
spec 102 168 866
mp 2421 2446 2447
mp 1001 2448 866
mp 2203 2417 2449
mp 469 2450 866
mp 2037 2199 2451
= 1334 1119
imp 2453 89
all 2454
imp 2455 89
* 836 364
s 2457
= 7 2458
imp 2459 89
all 2460
imp 2461 89
* 1 2458
+ 2463 5
= 512 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2462 2469
imp 2470 89
imp 2471 2071
imp 2456 2472
imp 2228 2473
spec 2292 168 2414
spec 2474 1 2475
mp 2204 2476 866
mp 1001 2477 866
mp 811 2478 866
mp 2022 2452 2479
mp 1932 2007 2480
intro 2481
= 665 957
imp 2483 89
all 2484
imp 2485 89
= 1334 6
imp 2487 89
all 2488
imp 2489 89
imp 2429 2490
spec 175 168 866
spec 2491 723 2492
= 113 957
imp 2494 89
all 2495
imp 2496 89
= 112 1
imp 2498 89
imp 2499 2429
imp 635 2500
spec 210 17 866
spec 2501 723 2502
= 665 996
imp 2504 89
all 2505
imp 2506 89
= 562 6
imp 2508 89
all 2509
imp 2510 89
imp 2511 635
spec 306 17 866
spec 2512 723 2513
imp 2490 2429
spec 306 168 866
spec 2515 906 2516
mp 1001 2517 866
mp 2507 2514 2518
mp 2497 2503 2519
mp 1913 2520 866
mp 2486 2493 2521
mp 1917 2482 2522
mp 829 866 2523
intro 2524
+ 112 17
s 2526
+ 2527 1
s 6
s 2529
* 2530 364
s 2531
= 2528 2532
imp 2533 89
all 2534
imp 2535 89
* 1 2532
+ 2537 2526
= 512 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2536 2543
imp 2544 89
= 1 112
refl 17
law 2547
subst 2546 17 723 866 2548
+ 5 17
s 2550
+ 2551 1
s 1119
* 2553 364
s 2554
= 2552 2555
imp 2556 89
all 2557
imp 2558 89
* 1 2555
+ 2560 2550
= 512 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2559 2566
imp 2567 89
* 996 127
s 2569
= 169 2570
imp 2571 89
all 2572
imp 2573 89
* 1 2570
+ 2575 17
= 364 2576
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
imp 2574 2581
imp 2582 89
+ 875 1
= 2584 2570
imp 2585 89
all 2586
imp 2587 89
+ 2575 512
= 364 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2588 2594
imp 2595 89
+ 792 1
* 1118 364
s 2598
= 2597 2599
imp 2600 89
all 2601
imp 2602 89
* 1 2599
+ 2604 519
= 512 2605
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 2603 2610
imp 2611 89
= 7 2599
imp 2613 89
all 2614
imp 2615 89
+ 2604 5
= 512 2617
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
imp 2616 2622
imp 2623 89
= 512 1
imp 2624 2625
imp 2612 2626
* 1678 512
s 2628
= 169 2629
imp 2630 89
all 2631
imp 2632 89
* 1 2629
+ 2634 17
= 519 2635
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
imp 2633 2640
imp 2641 89
= 7 2629
imp 2643 89
all 2644
imp 2645 89
+ 2634 5
= 519 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 2646 2652
imp 2653 89
imp 2654 104
imp 2642 2655
all 2656
= 7 2024
imp 2658 89
all 2659
imp 2660 89
+ 2029 5
= 690 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2661 2667
imp 2668 89
imp 2669 104
imp 2037 2670
all 2671
all 2672
= 723 462
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
imp 460 2678
imp 2679 89
= 723 617
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 616 2685
imp 2686 89
imp 2687 104
imp 2680 2688
all 2689
all 2690
all 2691
spec 630 127 866
spec 2692 112 2693
spec 2673 723 2694
spec 2657 364 2695
spec 2627 5 2696
* 996 519
s 2698
= 2584 2699
imp 2700 89
all 2701
imp 2702 89
* 1 2699
+ 2704 512
= 690 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2703 2710
imp 2711 89
+ 996 1
= 2713 997
imp 2714 89
all 2715
imp 2716 89
+ 1118 1
= 2718 1119
imp 2719 89
all 2720
imp 2721 89
* 1118 690
s 2723
= 7 2724
imp 2725 89
all 2726
imp 2727 89
* 1 2724
+ 2729 5
= 723 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2728 2735
imp 2736 89
imp 2737 2624
imp 2722 2738
spec 1996 723 866
spec 2739 364 2740
= 2713 996
imp 2742 89
all 2743
imp 2744 89
= 2718 1118
imp 2746 89
all 2747
imp 2748 89
= 2718 5
imp 2750 89
all 2751
imp 2752 89
imp 2753 2753
imp 2749 2754
+ 1678 1
= 2756 17
imp 2757 89
all 2758
imp 2759 89
= 2756 5
imp 2761 89
all 2762
imp 2763 89
imp 108 2764
imp 2760 2765
all 2766
spec 125 906 866
spec 2767 906 2768
spec 2755 907 2769
spec 92 906 866
mp 2745 2770 2771
spec 102 906 866
mp 2717 2772 2773
mp 2717 2741 2774
mp 2712 2775 866
mp 2596 2697 2776
* 6 364
s 2778
= 665 2779
imp 2780 89
all 2781
imp 2782 89
* 1 2779
+ 2784 112
= 512 2785
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 2783 2790
imp 2791 89
subst 2792 17 723 866 866
mp 2583 2777 2793
+ 519 5
s 2795
+ 2796 1
= 2797 2555
imp 2798 89
all 2799
imp 2800 89
+ 2560 2795
= 512 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 2801 2807
imp 2808 89
* 997 127
s 2810
= 7 2811
imp 2812 89
all 2813
imp 2814 89
* 1 2811
+ 2816 5
= 364 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2815 2822
imp 2823 89
+ 906 1
= 2825 2811
imp 2826 89
all 2827
imp 2828 89
+ 2816 723
= 364 2830
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
imp 2829 2835
imp 2836 89
* 1119 364
s 2838
= 2713 2839
imp 2840 89
all 2841
imp 2842 89
* 1 2839
+ 2844 957
= 512 2845
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
imp 2843 2850
imp 2851 89
= 7 2839
imp 2853 89
all 2854
imp 2855 89
+ 2844 5
= 512 2857
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 2856 2862
imp 2863 89
= 723 1
imp 2864 2865
imp 2852 2866
* 1679 512
s 2868
= 169 2869
imp 2870 89
all 2871
imp 2872 89
* 1 2869
+ 2874 17
= 519 2875
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
imp 2873 2880
imp 2881 89
= 7 2869
imp 2883 89
all 2884
imp 2885 89
+ 2874 5
= 519 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 2886 2892
imp 2893 89
imp 2894 104
imp 2882 2895
all 2896
spec 2673 906 2694
spec 2897 690 2898
spec 2867 1 2899
* 997 519
s 2901
= 2825 2902
imp 2903 89
all 2904
imp 2905 89
* 1 2902
+ 2907 723
= 690 2908
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 2906 2913
imp 2914 89
+ 997 1
= 2916 997
imp 2917 89
all 2918
imp 2919 89
+ 1119 1
= 2921 1119
imp 2922 89
all 2923
imp 2924 89
* 1119 690
s 2926
= 7 2927
imp 2928 89
all 2929
imp 2930 89
* 1 2927
+ 2932 5
= 723 2933
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
imp 2931 2938
imp 2939 89
imp 2940 2864
imp 2925 2941
spec 1996 906 866
spec 2942 690 2943
spec 92 907 866
mp 2920 2944 2945
mp 2915 2946 866
mp 2837 2900 2947
* 2529 364
s 2949
= 169 2950
imp 2951 89
all 2952
imp 2953 89
* 1 2950
+ 2955 17
= 512 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
imp 2954 2961
imp 2962 89
subst 2963 17 723 866 866
mp 2824 2948 2964
subst 2809 690 1 2965 866
subst 2568 364 5 2794 2966
subst 2545 723 17 2549 2967
mp 829 866 2968
intro 2969
mp 1913 2525 2970
intro 2971
dne 2972
intro 2973
intro 2974
intro 2975
gen 2976
gen 2977
gen 2978
mp 1005 866 2979
mp 1025 2980 866
intro 2981
mp 1028 1911 2982
intro 2983
mp 1031 1841 2984
intro 2985
mp 1034 1783 2986
intro 2987
mp 1781 1782 2988
intro 2989
intro 2990
mp 1569 866 866
intro 2992
intro 2993
mp 1571 866 2994
intro 2995
dne 2996
mp 1569 2991 2997
intro 2998
mp 1025 866 866
intro 3000
intro 3001
mp 1571 866 3002
intro 3003
dne 3004
mp 1025 2999 3005
intro 3006
mp 1572 3007 866
mp 1721 866 3008
intro 3009
gen 3010
mp 1574 866 3011
intro 3012
dne 3013
mp 1676 866 3014
intro 3015
gen 3016
mp 1577 1646 3017
intro 3018
dne 3019
mp 1040 1561 3020
intro 3021
mp 1043 1169 3022
intro 3023
mp 1168 866 3024
intro 3025
gen 3026
mp 1063 1077 3027
intro 3028
dne 3029
intro 3030
mp 851 866 866
intro 3032
intro 3033
mp 853 866 3034
intro 3035
dne 3036
mp 851 3031 3037
intro 3038
mp 835 866 866
intro 3040
intro 3041
mp 853 866 3042
intro 3043
dne 3044
mp 835 3039 3045
intro 3046
mp 854 866 866
intro 3048
intro 3049
mp 856 866 3050
intro 3051
dne 3052
mp 854 3047 3053
intro 3054
mp 789 866 866
intro 3056
intro 3057
mp 856 866 3058
intro 3059
dne 3060
mp 789 3055 3061
intro 3062
mp 857 866 866
intro 3064
intro 3065
mp 859 866 3066
intro 3067
dne 3068
mp 857 3063 3069
intro 3070
mp 772 866 866
intro 3072
intro 3073
mp 859 866 3074
intro 3075
dne 3076
mp 772 3071 3077
intro 3078
mp 860 3079 866
mp 1046 866 3080
intro 3081
gen 3082
mp 862 866 3083
intro 3084
dne 3085
mp 956 866 3086
intro 3087
gen 3088
mp 865 866 3089
intro 3090
dne 3091
intro 3092
gen 3093
gen 3094
intro 3095
imp 2669 89
all 3097
imp 732 89
all 3099
imp 3100 89
= 957 257
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 246 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
all 3111
spec 274 512 866
spec 3112 364 3113
spec 3101 5 3114
= 7 384
imp 3116 89
all 3117
imp 3118 89
+ 1274 5
= 512 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3119 3125
imp 3126 89
= 169 1340
imp 3128 89
all 3129
imp 3130 89
+ 1345 17
= 519 3132
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
imp 3131 3137
imp 3138 89
= 7 1340
imp 3140 89
all 3141
imp 3142 89
+ 1345 5
= 519 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 3143 3149
imp 3150 89
imp 3151 104
imp 3139 3152
= 7 1397
imp 3154 89
all 3155
imp 3156 89
+ 1402 5
= 690 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 3157 3163
imp 3164 89
imp 3165 104
imp 1410 3166
all 3167
= 7 1451
imp 3169 89
all 3170
imp 3171 89
+ 1456 5
= 723 3173
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
imp 3172 3178
imp 3179 89
imp 3180 104
imp 1464 3181
all 3182
all 3183
= 957 462
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
imp 460 3189
imp 3190 89
= 957 617
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 616 3196
imp 3197 89
imp 3198 104
imp 3191 3199
all 3200
all 3201
all 3202
spec 630 364 866
spec 3203 127 3204
spec 3184 17 3205
spec 3168 1 3206
spec 3153 5 3207
= 665 127
imp 3209 89
all 3210
imp 3211 89
= 562 364
imp 3213 89
all 3214
imp 3215 89
imp 2259 3151
imp 3216 3217
imp 1993 699
imp 683 3219
all 3220
spec 3221 17 866
spec 3218 1 3222
mp 3212 3223 866
mp 2669 3224 866
mp 3127 3208 3225
mp 1282 3226 866
subst 2259 1 5 3227 866
mp 2037 866 3228
intro 3229
gen 3230
mp 3098 3115 3231
intro 3232
dne 3233
intro 3234
intro 3235
intro 3236
gen 3237
gen 3238
gen 3239
gen 3240
gen 3241
gen 3242
gen 3243
mp 757 3096 3244
intro 3245
imp 363 322
imp 283 3247
all 3248
+ 364 17
+ 3250 1
= 3251 5
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3249 3256
imp 3257 89
imp 3258 89
imp 283 3259
imp 3260 89
imp 3261 89
all 3262
+ 512 112
+ 3264 1
= 3265 5
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 325 3270
imp 3271 89
imp 3272 89
imp 283 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
spec 335 113 866
spec 3278 5 3279
* 563 5
s 3281
= 562 3282
imp 3283 89
all 3284
imp 3285 89
* 1 3282
+ 3287 127
= 17 3288
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 3286 3293
imp 3294 89
= 169 519
imp 3296 89
all 3297
imp 3298 89
imp 3299 1607
all 3300
all 3301
imp 3302 89
imp 3295 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 699 650
imp 683 3312
all 3313
all 3314
imp 3315 89
all 3316
+ 364 1
= 3318 5
imp 3319 89
all 3320
imp 3321 89
= 8 364
imp 3323 89
all 3324
imp 3325 89
imp 3326 322
imp 283 3327
all 3328
+ 512 1
= 3330 5
imp 3331 89
all 3332
imp 3333 89
imp 732 650
imp 3299 3335
all 3336
all 3337
imp 3338 89
all 3339
imp 3340 89
imp 3334 3341
imp 3329 3342
imp 283 3343
+ 519 1
= 3345 5
imp 3346 89
all 3347
imp 3348 89
imp 1993 650
imp 511 3350
all 3351
all 3352
imp 3353 89
all 3354
imp 3355 89
imp 3349 3356
imp 325 3357
imp 283 3358
all 3359
= 1503 5
imp 3361 89
all 3362
imp 3363 89
imp 2338 650
imp 511 3365
all 3366
all 3367
imp 3368 89
all 3369
imp 3370 89
imp 3364 3371
imp 325 3372
imp 283 3373
all 3374
all 3375
spec 663 127 866
spec 3376 112 3377
spec 3360 17 3378
spec 3344 1 3379
mp 283 3380 866
mp 3249 3381 866
= 3318 3250
imp 3383 89
all 3384
imp 3385 89
= 3330 3264
imp 3387 89
all 3388
imp 3389 89
imp 3269 3334
imp 3390 3391
= 3345 17
imp 3393 89
all 3394
imp 3395 89
imp 108 3349
imp 3396 3397
all 3398
+ 127 5
spec 125 127 866
spec 3399 3400 3401
spec 3392 1 3402
= 3400 3400
spec 3384 5 866
refl 3400
law 3406
mp 3404 3405 3407
intro 3408
mp 3386 3403 3409
mp 3255 3410 866
mp 3322 3382 3411
= 2432 877
imp 3413 89
all 3414
imp 3415 89
+ 882 364
= 17 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 3416 3422
imp 3423 89
= 169 690
imp 3425 89
all 3426
imp 3427 89
imp 1993 264
imp 3428 3429
all 3430
all 3431
imp 3432 89
imp 3424 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
* 563 112
s 3442
= 562 3443
imp 3444 89
all 3445
imp 3446 89
* 1 3443
+ 3448 127
= 5 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3447 3454
imp 3455 89
= 7 381
imp 3457 89
all 3458
imp 3459 89
* 1 381
+ 3461 5
= 127 3462
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
imp 3460 3467
imp 3468 89
= 112 3462
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 3460 3474
imp 3475 89
imp 3469 3476
imp 3299 3477
all 3478
all 3479
imp 3480 89
imp 3456 3481
imp 3482 89
imp 3483 89
all 3484
imp 3326 416
imp 283 3486
all 3487
= 8 512
imp 3489 89
all 3490
imp 3491 89
imp 3492 497
imp 283 3493
all 3494
* 875 127
s 3496
= 169 3497
imp 3498 89
all 3499
imp 3500 89
* 1 3497
+ 3502 17
= 5 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 3501 3508
imp 3509 89
= 364 521
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 518 3515
imp 3516 89
imp 3517 535
imp 3428 3518
all 3519
all 3520
imp 3521 89
imp 3510 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 318 3527
imp 3495 3528
imp 493 3529
imp 318 368
imp 283 3531
all 3532
= 5 1275
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 1273 3538
imp 3539 89
= 512 692
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
imp 689 3545
imp 3546 89
= 112 692
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
imp 689 3552
imp 3553 89
imp 3547 3554
imp 511 3555
all 3556
all 3557
imp 3558 89
imp 3540 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 363 3564
imp 3533 3565
imp 359 3566
all 3567
spec 551 1 866
spec 550 5 3569
spec 3568 112 3570
spec 3530 17 3571
mp 279 3572 866
mp 3488 3573 866
= 3265 17
imp 3575 89
all 3576
imp 3577 89
= 113 3264
imp 3579 89
all 3580
imp 3581 89
+ 519 127
= 128 3583
imp 3584 89
all 3585
imp 3586 89
+ 3583 1
= 3588 5
imp 3589 89
all 3590
imp 3591 89
imp 3592 635
imp 3587 3593
= 3318 17
imp 3595 89
all 3596
imp 3597 89
imp 108 3322
imp 3598 3599
all 3600
spec 125 17 866
spec 3601 3250 3602
spec 3594 5 3603
+ 17 364
= 3605 3250
spec 3580 364 866
= 113 1606
spec 15 17 866
spec 3608 364 3609
mp 3606 3607 3610
intro 3611
mp 3582 3604 3612
mp 3578 3613 866
mp 117 3574 3614
= 2584 967
imp 3616 89
all 3617
imp 3618 89
+ 972 512
= 17 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3619 3625
imp 3626 89
= 169 723
imp 3628 89
all 3629
imp 3630 89
imp 2224 264
imp 3631 3632
all 3633
all 3634
imp 3635 89
imp 3627 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
spec 3642 1 866
imp 732 3476
imp 3299 3646
all 3647
all 3648
imp 3649 89
imp 3456 3650
imp 3651 89
spec 3436 17 866
mp 3456 866 866
= 665 690
imp 3655 89
all 3656
imp 3657 89
* 222 512
s 3659
= 7 3660
imp 3661 89
all 3662
imp 3663 89
* 1 3660
+ 3665 5
= 364 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3664 3671
imp 3672 89
= 127 3666
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 3664 3678
imp 3679 89
imp 3673 3680
imp 3658 3681
= 364 692
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 689 3687
imp 3688 89
imp 3547 3689
imp 3631 3690
all 3691
spec 3692 5 866
spec 3682 1 3693
mp 3299 3694 866
* 222 723
s 3696
= 7 3697
imp 3698 89
all 3699
imp 3700 89
* 1 3697
+ 3702 5
= 957 3703
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 3701 3708
imp 3709 89
imp 3710 3673
imp 3658 3711
imp 2224 3547
imp 3631 3713
all 3714
spec 3715 5 866
spec 3712 1 3716
mp 3299 3717 866
mp 732 3718 866
mp 3469 3695 3719
intro 3720
intro 3721
gen 3722
gen 3723
mp 3649 3654 3724
intro 3725
mp 3652 3653 3726
intro 3727
mp 3438 3645 3728
intro 3729
intro 3730
mp 3480 866 866
intro 3732
intro 3733
mp 3482 866 3734
intro 3735
dne 3736
mp 3480 3731 3737
intro 3738
intro 3654
intro 3740
mp 3482 866 3741
intro 3742
dne 3743
mp 3456 3739 3744
intro 3745
mp 3483 3746 866
mp 3644 866 3747
intro 3748
gen 3749
mp 3485 3615 3750
intro 3751
dne 3752
mp 3441 866 3753
intro 3754
gen 3755
mp 3317 3412 3756
intro 3757
dne 3758
intro 3759
mp 3255 866 866
intro 3761
intro 3762
mp 3257 866 3763
intro 3764
dne 3765
mp 3255 3760 3766
intro 3767
mp 3249 866 866
intro 3769
intro 3770
mp 3257 866 3771
intro 3772
dne 3773
mp 3249 3768 3774
intro 3775
mp 3258 866 866
intro 3777
intro 3778
mp 3260 866 3779
intro 3780
dne 3781
mp 3258 3776 3782
intro 3783
mp 283 866 866
intro 3785
intro 3786
mp 3260 866 3787
intro 3788
dne 3789
mp 283 3784 3790
intro 3791
mp 3261 3792 866
mp 3311 866 3793
intro 3794
gen 3795
mp 3263 3280 3796
intro 3797
dne 3798
gen 3799
gen 3800
gen 3801
gen 3802
mp 716 3246 3803
intro 3804
= 169 127
imp 3806 89
all 3807
imp 3808 89
imp 699 3476
imp 3809 3810
all 3811
all 3812
imp 3813 89
all 3814
imp 3815 89
imp 318 3816
all 3817
= 25 17
imp 3819 89
all 3820
imp 3821 89
spec 3817 5 866
spec 92 5 866
mp 3822 3823 3824
intro 3825
= 169 561
imp 3827 89
all 3828
imp 3829 89
imp 3830 3810
all 3831
all 3832
imp 3833 89
all 3834
imp 3835 89
imp 423 3836
imp 3817 3837
all 3838
= 2 17
imp 3840 89
all 3841
imp 3842 89
= 169 0
imp 3844 89
all 3845
imp 3846 89
imp 3847 651
all 3848
all 3849
imp 3850 89
all 3851
imp 3852 89
imp 3843 3853
ind 3817
= 512 3462
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 3460 3860
imp 3861 89
= 0 257
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 246 3867
imp 3868 89
imp 3862 3869
imp 3847 3870
all 3871
all 3872
spec 3851 0 866
= 169 17
imp 3875 89
all 3876
imp 3877 89
spec 181 5 866
= 665 0
imp 3880 89
all 3881
imp 3882 89
= 665 5
imp 3884 89
all 3885
imp 3886 89
imp 97 3887
imp 3883 3888
= 562 17
imp 3890 89
all 3891
imp 3892 89
imp 108 2429
imp 3893 3894
all 3895
spec 125 6 866
spec 3896 0 3897
spec 3889 5 3898
mp 3847 3899 866
spec 97 5 866
mp 3843 3900 3901
mp 3878 3879 3902
intro 3903
dne 3904
intro 3905
intro 3906
gen 3907
gen 3908
mp 3873 3874 3909
intro 3910
intro 3911
mp 3854 3855 3912
mp 318 866 866
= 169 563
imp 3915 89
all 3916
imp 3917 89
imp 732 535
imp 3918 3919
all 3920
all 3921
imp 3922 89
all 3923
imp 3924 89
= 519 3666
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
imp 3664 3930
imp 3931 89
imp 3932 89
all 3933
imp 699 89
all 3935
imp 3936 89
= 723 257
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
imp 246 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
all 3947
spec 274 364 866
spec 3948 127 3949
spec 3937 5 3950
= 169 875
imp 3952 89
all 3953
imp 3954 89
imp 1993 3554
imp 3955 3956
all 3957
all 3958
imp 3959 89
all 3960
imp 3961 89
= 169 2234
imp 3963 89
all 3964
imp 3965 89
+ 2239 17
= 5 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
imp 3966 3972
imp 3973 89
imp 3689 3554
imp 683 3975
all 3976
all 3977
imp 3978 89
imp 3974 3979
imp 3980 89
imp 3981 89
all 3982
= 216 364
imp 3984 89
all 3985
imp 3986 89
= 59 512
imp 3988 89
all 3989
imp 3990 89
imp 3326 3991
imp 283 3992
all 3993
* 563 512
s 3995
= 169 3996
imp 3997 89
all 3998
imp 3999 89
* 1 3996
+ 4001 17
= 5 4002
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 4000 4007
imp 4008 89
= 512 725
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 722 4014
imp 4015 89
= 112 725
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 722 4021
imp 4022 89
imp 4016 4023
imp 3299 4024
all 4025
all 4026
imp 4027 89
imp 4009 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 3326 4033
imp 3994 4034
imp 3987 4035
= 216 512
imp 4037 89
all 4038
imp 4039 89
= 59 519
imp 4041 89
all 4042
imp 4043 89
imp 318 4044
imp 283 4045
all 4046
= 5 2030
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 2028 4052
imp 4053 89
= 519 1986
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 1984 4059
imp 4060 89
= 112 1986
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
imp 1984 4066
imp 4067 89
imp 4061 4068
imp 511 4069
all 4070
all 4071
imp 4072 89
imp 4054 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 3492 4078
imp 4047 4079
imp 4040 4080
all 4081
= 690 521
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
imp 518 4087
imp 4088 89
imp 4089 535
imp 511 4090
all 4091
all 4092
imp 4093 89
imp 507 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 318 4099
imp 500 4100
imp 493 4101
all 4102
all 4103
spec 551 5 866
spec 4104 112 4105
spec 4082 17 4106
spec 4036 1 4107
mp 359 4108 866
= 8 519
imp 4110 89
all 4111
imp 4112 89
imp 4113 3991
imp 283 4114
spec 4115 1 866
mp 283 4116 866
= 128 512
imp 4118 89
all 4119
imp 4120 89
= 25 364
imp 4122 89
all 4123
imp 4124 89
imp 3322 108
imp 4125 4126
spec 125 1 866
spec 124 112 4128
spec 4127 364 4129
mp 363 4130 866
mp 4121 4131 866
mp 3492 4117 4132
intro 4133
intro 4134
gen 4135
mp 371 4109 4136
= 3345 127
imp 4138 89
all 4139
imp 4140 89
= 25 690
imp 4142 89
all 4143
imp 4144 89
imp 3364 108
imp 4145 4146
spec 124 512 4128
spec 4147 112 4148
* 561 519
s 4150
= 7 4151
imp 4152 89
all 4153
imp 4154 89
* 1 4151
+ 4156 5
= 690 4157
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 4155 4162
imp 4163 89
= 8 690
imp 4165 89
all 4166
imp 4167 89
imp 4164 4168
= 8 723
imp 4170 89
all 4171
imp 4172 89
imp 732 4173
all 4174
= 8 957
imp 4176 89
all 4177
imp 4178 89
imp 3108 4179
all 4180
all 4181
spec 556 512 866
spec 4182 364 4183
spec 4175 17 4184
spec 4169 1 4185
mp 3932 4186 866
mp 4113 4149 4187
mp 4141 4188 866
mp 363 4137 4189
= 169 792
imp 4191 89
all 4192
imp 4193 89
imp 2224 4023
imp 4194 4195
all 4196
all 4197
imp 4198 89
all 4199
imp 4200 89
spec 4199 1 866
= 5 364
imp 4203 89
= 665 519
imp 4205 89
all 4206
imp 4207 89
= 512 3173
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 3172 4213
imp 4214 89
= 127 3173
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 3172 4220
imp 4221 89
imp 4215 4222
imp 4208 4223
= 364 1986
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 1984 4229
imp 4230 89
imp 4061 4231
imp 3428 4232
all 4233
spec 4234 5 866
spec 4224 1 4235
mp 683 4236 866
= 7 2147
imp 4238 89
all 4239
imp 4240 89
+ 2152 5
= 1078 4242
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
imp 4241 4247
imp 4248 89
imp 4249 4215
imp 4208 4250
imp 2284 4061
imp 3428 4252
all 4253
spec 4254 5 866
spec 4251 1 4255
mp 683 4256 866
mp 1993 4257 866
mp 3689 4237 4258
intro 4259
= 25 512
imp 4261 89
all 4262
imp 4263 89
= 17 1
imp 4265 89
imp 4266 3887
imp 121 4267
spec 210 5 866
spec 4268 364 4269
= 665 6
imp 4271 89
all 4272
imp 4273 89
imp 4274 121
spec 306 5 866
spec 4275 364 4276
mp 3955 4277 866
mp 4264 4270 4278
mp 4204 4279 866
mp 683 4260 4280
mp 3554 866 4281
intro 4282
* 6 690
s 4284
= 169 4285
imp 4286 89
all 4287
imp 4288 89
* 1 4285
+ 4290 17
= 127 4291
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 4289 4296
imp 4297 89
= 1 17
refl 5
law 4300
subst 4299 5 364 866 4301
* 875 723
s 4303
= 7 4304
imp 4305 89
all 4306
imp 4307 89
* 1 4304
+ 4309 5
= 957 4310
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 4308 4315
imp 4316 89
* 792 690
s 4318
= 7 4319
imp 4320 89
all 4321
imp 4322 89
* 1 4319
+ 4324 5
= 127 4325
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 4323 4330
imp 4331 89
= 562 4304
imp 4333 89
all 4334
imp 4335 89
+ 4309 127
= 957 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 4336 4342
imp 4343 89
* 792 957
s 4345
= 2432 4346
imp 4347 89
all 4348
imp 4349 89
* 1 4346
+ 4351 364
= 1078 4352
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
imp 4350 4357
imp 4358 89
= 7 4346
imp 4360 89
all 4361
imp 4362 89
+ 4351 5
= 1078 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4363 4369
imp 4370 89
= 127 1
imp 4371 4372
imp 4359 4373
* 1087 1078
s 4375
= 169 4376
imp 4377 89
all 4378
imp 4379 89
* 1 4376
+ 4381 17
= 1677 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 4380 4387
imp 4388 89
= 7 4376
imp 4390 89
all 4391
imp 4392 89
+ 4381 5
= 1677 4394
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
imp 4393 4399
imp 4400 89
imp 4401 104
imp 4389 4402
all 4403
* 222 1677
s 4405
= 169 4406
imp 4407 89
all 4408
imp 4409 89
* 1 4406
+ 4411 17
= 2140 4412
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 4410 4417
imp 4418 89
= 7 4406
imp 4420 89
all 4421
imp 4422 89
+ 4411 5
= 2140 4424
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 4423 4429
imp 4430 89
imp 4431 104
imp 4419 4432
all 4433
all 4434
= 2263 462
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
imp 460 4440
imp 4441 89
= 2263 617
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
imp 616 4447
imp 4448 89
imp 4449 104
imp 4442 4450
all 4451
all 4452
all 4453
spec 630 723 866
spec 4454 690 4455
spec 4435 364 4456
spec 4404 112 4457
spec 4374 1 4458
mp 4344 4459 866
mp 4317 4460 866
subst 4332 112 1 4461 866
intro 4462
* 6 957
s 4464
= 169 4465
imp 4466 89
all 4467
imp 4468 89
* 1 4465
+ 4470 17
= 1078 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 4469 4476
imp 4477 89
= 1 512
refl 364
law 4480
subst 4479 364 5 4302 4481
subst 4478 5 364 4482 866
mp 4317 4463 4483
subst 4298 364 5 4302 4484
mp 3554 866 4485
intro 4486
mp 4204 4283 4487
intro 4488
dne 4489
intro 4490
intro 4491
gen 4492
gen 4493
mp 3959 4202 4494
intro 4495
intro 4496
mp 3978 866 866
intro 4498
intro 4499
mp 3980 866 4500
intro 4501
dne 4502
mp 3978 4497 4503
intro 4504
mp 3974 866 866
intro 4506
intro 4507
mp 3980 866 4508
intro 4509
dne 4510
mp 3974 4505 4511
intro 4512
mp 3981 4513 866
mp 4201 866 4514
intro 4515
gen 4516
mp 3983 4190 4517
intro 4518
dne 4519
mp 3962 866 4520
intro 4521
gen 4522
mp 3934 3951 4523
intro 4524
dne 4525
mp 3925 866 4526
intro 4527
gen 4528
mp 3815 3914 4529
intro 4530
dne 4531
intro 4532
= 25 168
imp 4534 89
all 4535
imp 4536 89
imp 186 108
imp 4537 4538
spec 124 193 4128
spec 4539 17 4540
spec 102 1 866
mp 102 4541 4542
mp 423 4543 866
mp 318 4533 4544
intro 4545
intro 4546
gen 4547
mp 3839 3913 4548
mp 3818 3826 4549
intro 4550
intro 4551
intro 4552
gen 4553
gen 4554
gen 4555
gen 4556
mp 664 3805 4557
intro 4558
+ 470 5
= 4560 364
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
imp 616 4565
imp 4566 89
+ 470 17
= 4568 364
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
imp 460 4573
imp 4574 89
= 665 2234
imp 4576 89
all 4577
imp 4578 89
* 2234 1
+ 4580 112
= 4581 512
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 4579 4586
imp 4587 89
+ 4580 5
= 4589 512
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 2238 4594
imp 4595 89
imp 4596 4265
imp 4588 4597
* 3996 1
+ 4599 17
= 4600 519
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 4000 4605
imp 4606 89
= 7 3996
imp 4608 89
all 4609
imp 4610 89
+ 4599 5
= 4612 519
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
imp 4611 4617
imp 4618 89
imp 4619 104
imp 4607 4620
all 4621
= 587 690
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 586 4627
imp 4628 89
= 228 690
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 226 4634
imp 4635 89
imp 4636 104
imp 4629 4637
all 4638
all 4639
spec 606 127 866
spec 4640 241 4641
spec 4622 5 4642
spec 4598 1 4643
imp 2247 4596
* 514 1
+ 4646 5
= 4647 519
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 518 4652
imp 4653 89
imp 528 4654
all 4655
= 690 257
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
imp 246 4661
imp 4662 89
= 248 690
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 246 4668
imp 4669 89
imp 4663 4670
all 4671
all 4672
spec 611 127 866
spec 4673 112 4674
spec 4656 17 4675
spec 4645 5 4676
mp 469 4677 866
mp 4575 4644 4678
spec 4645 1 4676
mp 624 4680 866
mp 4567 4679 4681
intro 4682
intro 4683
gen 4684
gen 4685
gen 4686
gen 4687
gen 4688
mp 631 4559 4689
intro 4690
mp 246 866 866
intro 4692
intro 4693
mp 263 866 4694
intro 4695
dne 4696
mp 246 866 4697
mp 261 866 866
intro 4699
intro 4700
mp 263 866 4701
intro 4702
dne 4703
spec 4570 1 866
* 428 5
+ 4706 17
= 4707 1
= 1 364
refl 127
law 4710
subst 4709 127 257 866 4711
= 4707 42
= 470 461
spec 66 242 866
spec 4714 1 4715
refl 248
law 4717
subst 4713 247 256 4716 4718
subst 4708 257 127 4712 4719
mp 249 4705 4720
intro 4721
mp 4572 866 4722
intro 4723
gen 4724
mp 260 4704 4725
intro 4726
dne 4727
mp 252 4698 4728
intro 4729
intro 4730
gen 4731
gen 4732
gen 4733
gen 4734
mp 612 4691 4735
intro 4736
imp 573 89
all 4738
= 112 17
+ 568 17
= 569 4741
+ 1 127
= 4743 1606
= 127 112
imp 4744 4745
+ 1 364
= 4747 13
= 364 5
imp 4748 4749
all 4750
spec 46 112 866
spec 4751 17 4752
spec 4746 568 4753
+ 1047 127
= 4755 1
* 563 1
+ 4757 112
+ 1047 112
= 4758 4759
= 1 5
imp 318 4265
imp 121 4762
spec 214 5 866
spec 4763 1 4764
= 665 563
imp 4766 89
all 4767
imp 4768 89
= 562 875
imp 4770 89
all 4771
imp 4772 89
+ 3281 112
= 4774 512
+ 4757 127
= 4776 512
imp 4777 204
imp 4775 4778
imp 4773 4779
= 2432 792
imp 4781 89
all 4782
imp 4783 89
+ 876 127
= 4785 519
* 875 1
+ 4787 364
= 4788 519
imp 4789 204
imp 4786 4790
imp 4784 4791
all 4792
= 2584 1087
imp 4794 89
all 4795
imp 4796 89
+ 966 364
= 4798 690
* 792 1
+ 4800 17
= 4801 690
imp 4802 204
imp 4799 4803
imp 4797 4804
all 4805
all 4806
= 562 906
imp 4808 89
all 4809
imp 4810 89
+ 1088 112
= 4812 723
* 1087 1
+ 4814 17
= 4815 723
imp 4816 204
imp 4813 4817
imp 4811 4818
all 4819
all 4820
all 4821
= 569 957
= 572 957
imp 4824 204
imp 4823 4825
imp 567 4826
all 4827
all 4828
all 4829
all 4830
spec 581 364 866
spec 4831 127 4832
spec 4822 17 4833
spec 4807 112 4834
spec 4793 1 4835
spec 4780 5 4836
mp 4769 4837 866
mp 573 4838 866
mp 570 4839 866
mp 108 4765 4840
= 2432 875
imp 4842 89
all 4843
imp 4844 89
= 4755 512
= 4758 512
imp 4847 318
imp 4846 4848
imp 4845 4849
= 2584 792
imp 4851 89
all 4852
imp 4853 89
+ 876 364
= 4855 519
+ 4787 127
= 4857 519
imp 4858 204
imp 4856 4859
imp 4854 4860
all 4861
= 2597 1087
imp 4863 89
all 4864
imp 4865 89
+ 966 512
= 4867 690
imp 4868 4803
imp 4866 4869
all 4870
all 4871
spec 4822 112 4833
spec 4872 17 4873
spec 4862 5 4874
spec 4850 1 4875
mp 567 4876 866
mp 570 4877 866
mp 573 4878 866
mp 204 4841 4879
subst 4299 5 1 4880 4301
refl 1
law 4882
subst 4761 1 5 4881 4883
refl 4741
law 4885
subst 4760 5 1 4884 4886
= 1 4774
refl 572
law 4889
subst 4888 572 364 866 4890
subst 2625 572 4741 4887 4891
subst 4756 364 4741 4892 866
mp 4742 4754 4893
mp 4740 866 4894
intro 4895
gen 4896
mp 4739 866 4897
intro 4898
dne 4899
mp 37 866 4900
intro 4901
gen 4902
mp 590 866 4903
intro 4904
dne 4905
intro 4906
mp 598 866 866
intro 4908
intro 4909
mp 600 866 4910
intro 4911
dne 4912
mp 598 4907 4913
intro 4914
mp 226 866 866
intro 4916
intro 4917
mp 600 866 4918
intro 4919
dne 4920
mp 226 4915 4921
intro 4922
mp 601 4923 866
intro 4924
mp 591 866 866
intro 4926
intro 4927
mp 593 866 4928
intro 4929
dne 4930
mp 591 4925 4931
intro 4932
mp 586 866 866
intro 4934
intro 4935
mp 593 866 4936
intro 4937
dne 4938
mp 586 4933 4939
intro 4940
mp 594 4941 866
intro 4942
intro 4943
gen 4944
gen 4945
gen 4946
gen 4947
mp 607 4737 4948
intro 4949
s 4755
+ 4951 1
= 4952 4755
imp 4953 89
all 4954
imp 4955 89
spec 181 569 866
+ 4774 1
= 4958 4755
imp 4959 89
all 4960
imp 4961 89
= 4952 4774
imp 4963 89
all 4964
imp 4965 89
* 875 112
+ 4967 364
s 4968
+ 4969 1
* 875 17
+ 4971 127
= 4970 4972
imp 4973 89
all 4974
imp 4975 89
+ 4972 1
= 4977 5
imp 4978 89
all 4979
imp 4980 89
= 4970 5
imp 4982 89
all 4983
imp 4984 89
imp 4981 4985
imp 4976 4986
* 792 127
+ 4988 512
s 4989
+ 4990 1
= 4991 17
imp 4992 89
all 4993
imp 4994 89
= 4991 5
imp 4996 89
all 4997
imp 4998 89
imp 108 4999
imp 4995 5000
all 5001
s 569
spec 125 5003 866
spec 5002 572 5004
spec 4987 569 5005
+ 1047 563
+ 5007 1
= 5008 4774
imp 5009 89
all 5010
imp 5011 89
= 4952 5007
imp 5013 89
all 5014
imp 5015 89
+ 4967 875
= 4970 5017
imp 5018 89
all 5019
imp 5020 89
+ 5017 1
= 5022 5
imp 5023 89
all 5024
imp 5025 89
imp 5026 4985
imp 5021 5027
+ 568 561
spec 5002 5029 5004
spec 5028 572 5030
+ 1047 561
+ 5032 1
= 5033 5007
imp 5034 89
all 5035
imp 5036 89
= 4952 5032
imp 5038 89
all 5039
imp 5040 89
+ 4967 563
= 4970 5042
imp 5043 89
all 5044
imp 5045 89
+ 5042 1
= 5047 5
imp 5048 89
all 5049
imp 5050 89
imp 5051 4985
imp 5046 5052
+ 568 222
spec 5002 5054 5004
spec 5053 5029 5055
= 5003 5054
= 4951 1
imp 5058 4985
spec 110 5003 866
spec 5059 5054 5060
= 1 5032
addS 568 112
law 5063
refl 5054
law 5065
subst 5062 5054 5003 5064 5066
mp 5057 5061 5067
mp 5041 5056 5068
+ 1047 1
= 5070 1047
imp 5071 89
all 5072
imp 5073 89
+ 4967 1
= 5075 4967
imp 5076 89
all 5077
imp 5078 89
+ 4967 5
= 5047 5080
imp 5081 89
all 5082
imp 5083 89
imp 2440 5084
imp 5079 5085
+ 4988 1
= 5087 4988
imp 5088 89
all 5089
imp 5090 89
+ 4988 17
+ 5092 1
+ 4988 5
= 5093 5094
imp 5095 89
all 5096
imp 5097 89
imp 108 5098
imp 5091 5099
all 5100
* 1087 364
+ 5102 1
= 5103 112
imp 5104 89
all 5105
imp 5106 89
+ 5102 17
+ 5108 1
= 5109 135
imp 5110 89
all 5111
imp 5112 89
imp 108 5113
imp 5107 5114
all 5115
all 5116
spec 144 568 866
spec 5117 568 5118
spec 5101 222 5119
spec 5086 561 5120
spec 92 568 866
mp 5074 5121 5122
mp 567 5123 866
mp 5037 5069 5124
mp 5016 5031 5125
+ 3281 1
= 5127 4774
imp 5128 89
all 5129
imp 5130 89
= 5008 3281
imp 5132 89
all 5133
imp 5134 89
= 5022 4971
imp 5136 89
all 5137
imp 5138 89
+ 4971 1
= 5140 5
imp 5141 89
all 5142
imp 5143 89
imp 5144 5026
imp 5139 5145
+ 4988 792
+ 5147 1
= 5148 17
imp 5149 89
all 5150
imp 5151 89
= 5148 5
imp 5153 89
all 5154
imp 5155 89
imp 108 5156
imp 5152 5157
all 5158
spec 125 5029 866
spec 5159 571 5160
spec 5146 572 5161
* 563 168
+ 5163 1
= 5164 3281
imp 5165 89
all 5166
imp 5167 89
= 5008 5163
imp 5169 89
all 5170
imp 5171 89
* 875 222
= 5022 5173
imp 5174 89
all 5175
imp 5176 89
+ 5173 1
= 5178 5
imp 5179 89
all 5180
imp 5181 89
imp 5182 5026
imp 5177 5183
* 561 6
spec 5159 5185 5160
spec 5184 571 5186
= 5029 5185
= 5007 1
imp 5189 5026
spec 110 5029 866
spec 5190 5185 5191
= 1 5163
mulS 561 5
law 5194
refl 5185
law 5196
subst 5193 5185 5029 5195 5197
mp 5188 5192 5198
mp 5172 5187 5199
= 2432 563
imp 5201 89
all 5202
imp 5203 89
= 2584 875
imp 5205 89
all 5206
imp 5207 89
= 5178 876
imp 5209 89
all 5210
imp 5211 89
imp 3887 5212
imp 5208 5213
= 2597 792
imp 5215 89
all 5216
imp 5217 89
* 792 17
+ 5219 1
= 5220 966
imp 5221 89
all 5222
imp 5223 89
imp 108 5224
imp 5218 5225
all 5226
+ 1087 1
= 5228 112
imp 5229 89
all 5230
imp 5231 89
* 1087 17
+ 5233 1
= 5234 148
imp 5235 89
all 5236
imp 5237 89
imp 108 5238
imp 5232 5239
all 5240
all 5241
spec 157 561 866
spec 5242 561 5243
spec 5227 6 5244
spec 5214 1 5245
spec 92 561 866
mp 5204 5246 5247
mp 186 5248 866
mp 5168 5200 5249
mp 5135 5162 5250
= 572 572
spec 5129 17 866
mp 5252 5253 4890
intro 5254
mp 5131 5251 5255
mp 5012 5126 5256
mp 4966 5006 5257
= 572 569
= 4774 1
imp 5260 4981
spec 110 572 866
spec 5261 569 5262
= 1 4755
refl 569
law 5265
subst 5264 569 364 866 5266
subst 5260 364 569 5267 866
mp 5259 5263 5268
mp 4962 5258 5269
mp 4956 4957 5270
intro 5271
imp 204 89
spec 559 1 866
spec 558 5 5274
mp 5273 5275 866
mp 186 5272 5276
intro 5277
dne 5278
intro 5279
intro 5280
intro 5281
gen 5282
gen 5283
gen 5284
gen 5285
gen 5286
gen 5287
mp 582 4950 5288
intro 5289
imp 4761 89
spec 210 1 866
spec 209 5 5292
imp 326 318
spec 206 5 866
spec 5294 1 5295
mp 200 5296 866
mp 204 5293 5297
imp 4265 121
spec 110 5 866
spec 5299 1 5300
subst 4761 1 5 866 4883
mp 104 5301 5302
mp 108 866 5303
intro 5304
mp 5291 5298 5305
intro 5306
gen 5307
gen 5308
mp 560 5290 5309
intro 5310
+ 5 256
= 5312 127
spec 4123 256 866
* 5 428
+ 17 5315
= 5316 1
= 25 42
spec 15 5 866
spec 5318 256 5319
subst 5317 257 127 4712 5320
mp 5313 5314 5321
intro 5322
mp 4125 866 5323
intro 5324
gen 5325
mp 260 4704 5326
intro 5327
dne 5328
intro 5329
gen 5330
gen 5331
gen 5332
gen 5333
mp 557 5311 5334
intro 5335
= 7 127
imp 5337 89
all 5338
imp 5339 89
* 2779 1
* 2234 17
s 5342
= 5341 5343
imp 5344 89
all 5345
imp 5346 89
imp 5340 5347
all 5348
imp 5349 89
all 5350
imp 204 368
imp 283 5352
all 5353
* 6 512
s 5355
* 5356 1
* 3660 17
s 5358
= 5357 5359
imp 5360 89
all 5361
imp 5362 89
imp 423 5363
all 5364
imp 5365 89
all 5366
imp 5367 89
imp 5354 5368
imp 359 5369
spec 442 17 866
spec 5370 5 5371
mp 493 5372 866
mp 500 5373 866
+ 2239 112
= 5 5375
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
imp 4579 5380
imp 5381 89
imp 699 3554
imp 683 5383
all 5384
all 5385
imp 5386 89
imp 5382 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
s 4706
* 427 364
+ 5394 17
* 5393 5395
+ 364 5396
= 5397 462
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 460 5402
imp 5403 89
* 3996 112
s 5405
* 3995 519
+ 5407 127
* 5406 5408
+ 519 5409
= 5410 521
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
imp 518 5415
imp 5416 89
imp 528 5417
imp 511 5418
all 5419
all 5420
imp 5421 89
imp 5404 5422
imp 5423 89
s 247
* 241 127
+ 5426 5
* 5425 5427
+ 127 5428
spec 5390 5429 866
= 25 427
imp 5431 89
all 5432
imp 5433 89
imp 121 4274
spec 175 5 866
spec 5435 241 5436
= 128 427
imp 5438 89
all 5439
imp 5440 89
= 25 127
imp 5442 89
all 5443
imp 5444 89
= 113 364
imp 5446 89
all 5447
imp 5448 89
imp 3322 121
imp 5449 5450
= 128 17
imp 5452 89
all 5453
imp 5454 89
imp 108 635
imp 5455 5456
all 5457
spec 125 5 866
spec 5458 112 5459
spec 5451 241 5460
mp 5445 5461 866
+ 1784 1
= 5463 427
imp 5464 89
all 5465
imp 5466 89
= 128 1784
imp 5468 89
all 5469
imp 5470 89
= 3318 1807
imp 5472 89
all 5473
imp 5474 89
+ 1807 1
= 5476 5
imp 5477 89
all 5478
imp 5479 89
imp 5480 3322
imp 5475 5481
= 3330 17
imp 5483 89
all 5484
imp 5485 89
imp 108 3334
imp 5486 5487
all 5488
* 51 112
spec 125 112 866
spec 5489 5490 5491
spec 5482 241 5492
= 112 5490
imp 4372 3322
spec 110 112 866
spec 5495 5490 5496
= 1 1784
spec 56 112 866
refl 5490
law 5500
subst 5498 5490 112 5499 5501
mp 5494 5497 5502
mp 5471 5493 5503
= 128 127
imp 5505 89
all 5506
imp 5507 89
= 216 222
imp 5509 89
all 5510
imp 5511 89
= 216 561
imp 5513 89
all 5514
imp 5515 89
= 5476 568
imp 5517 89
all 5518
imp 5519 89
imp 3322 5520
imp 5516 5521
= 216 563
imp 5523 89
all 5524
imp 5525 89
+ 1236 1
= 5527 3281
imp 5528 89
all 5529
imp 5530 89
imp 108 5531
imp 5526 5532
all 5533
= 5527 148
imp 5535 89
all 5536
imp 5537 89
imp 108 5538
imp 493 5539
all 5540
all 5541
spec 157 51 866
spec 5542 168 5543
spec 5534 112 5544
spec 5522 112 5545
spec 220 17 866
mp 5512 5546 5547
spec 92 112 866
mp 5508 5548 5549
mp 5467 5504 5550
mp 5441 5462 5551
mp 5434 5437 5552
mp 460 866 5553
* 1 5427
+ 5555 127
* 5556 242
+ 5557 5
= 5429 5558
spec 5399 5556 866
s 470
* 5561 5395
+ 364 5562
* 1 5395
+ 5564 364
* 5565 428
+ 5566 17
= 5563 5567
s 4580
* 2233 512
+ 5570 5
* 5569 5571
+ 512 5572
* 1 5571
+ 5574 512
* 5575 2234
+ 5576 5
= 5573 5577
all 5578
s 4599
* 3995 17
+ 5581 5
* 5580 5582
+ 17 5583
* 1 5582
+ 5585 17
* 5586 3996
+ 5587 5
= 5584 5588
all 5589
all 5590
spec 455 241 866
spec 5591 127 5592
spec 5579 5 5593
spec 5568 1 5594
mp 5559 5560 5595
intro 5596
mp 5401 5554 5597
intro 5598
mp 5404 866 5599
= 4646 5409
imp 5601 89
all 5602
imp 5603 89
* 2024 1
= 5605 5
imp 5606 89
all 5607
imp 5608 89
+ 690 5
= 5610 2030
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 2028 5615
imp 5616 89
imp 5609 5617
imp 2037 5618
+ 5570 112
* 5343 5620
= 169 2043
imp 5622 89
all 5623
imp 5624 89
+ 2048 17
= 723 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5625 5631
imp 5632 89
* 2043 1
= 5634 5
imp 5635 89
all 5636
imp 5637 89
+ 723 5
= 5639 5626
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
imp 5625 5644
imp 5645 89
imp 5638 5646
imp 5633 5647
all 5648
= 169 3697
imp 5650 89
all 5651
imp 5652 89
+ 3702 17
= 957 5654
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 5653 5659
imp 5660 89
* 3697 1
= 5662 5
imp 5663 89
all 5664
imp 5665 89
+ 957 5
= 5667 5654
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 5653 5672
imp 5673 89
imp 5666 5674
imp 5661 5675
all 5676
all 5677
= 1078 462
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 460 5683
imp 5684 89
+ 1078 5
= 5686 462
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 460 5691
imp 5692 89
imp 474 5693
imp 5685 5694
all 5695
all 5696
all 5697
spec 488 512 866
spec 5698 364 5699
spec 5678 5 5700
spec 5649 1 5701
spec 5619 5621 5702
mp 528 5703 866
= 4646 5406
imp 5705 89
all 5706
imp 5707 89
* 875 519
s 5709
* 5710 127
s 5711
= 5605 5712
imp 5713 89
all 5714
imp 5715 89
* 5712 5
= 5605 5717
imp 5718 89
all 5719
imp 5720 89
imp 5716 5721
= 5634 17
imp 5723 89
all 5724
imp 5725 89
= 5634 69
imp 5727 89
all 5728
imp 5729 89
imp 5726 5730
all 5731
spec 303 2779 866
spec 5732 5343 5733
spec 5722 5620 5734
= 7 512
imp 5736 89
all 5737
imp 5738 89
* 6 519
s 5740
* 5741 1
= 5742 5712
imp 5743 89
all 5744
imp 5745 89
imp 5739 5746
spec 5747 5 866
mp 511 5748 866
mp 5708 5735 5749
mp 5604 5704 5750
intro 5751
intro 5752
gen 5753
gen 5754
mp 5421 5600 5755
intro 5756
mp 5424 5430 5757
intro 5758
mp 5392 866 5759
intro 5760
gen 5761
mp 5351 5374 5762
intro 5763
dne 5764
intro 5765
intro 5766
intro 5767
gen 5768
gen 5769
gen 5770
gen 5771
mp 552 5336 5772
intro 5773
mp 460 866 866
intro 5775
intro 5776
mp 468 866 5777
intro 5778
dne 5779
mp 460 866 5780
mp 466 866 866
intro 5782
intro 5783
mp 468 866 5784
intro 5785
dne 5786
+ 512 17
= 5788 5375
imp 5789 89
all 5790
imp 5791 89
= 4580 17
imp 5793 89
all 5794
+ 519 112
+ 4001 127
= 5796 5797
imp 5798 89
all 5799
imp 5800 89
* 8 2234
+ 5802 112
= 5788 5803
spec 5799 8 866
* 18 3996
+ 5806 127
= 1606 5807
* 5 2234
+ 5809 112
= 1 519
refl 512
law 5812
subst 5811 512 5810 866 5813
* 17 3996
+ 5815 127
+ 5816 1
= 5817 5807
* 3996 5
= 1 5819
refl 4580
law 5821
subst 5820 4580 17 866 5822
subst 2546 17 4580 5823 2548
+ 5816 5819
= 5825 1
* 127 364
* 1 5827
* 1 364
* 5 5827
* 5 364
+ 5831 112
+ 5830 5832
+ 5 5833
+ 5829 5834
+ 5828 5835
+ 1 5836
= 1 5807
= 5807 1
+ 5830 5831
+ 5 5840
+ 5829 5841
+ 5828 5842
+ 1 5843
+ 5844 112
* 364 512
* 5 5846
* 5 512
* 17 5846
* 17 512
+ 5849 5850
+ 17 5851
+ 5848 5852
+ 5847 5853
+ 5 5854
+ 5855 127
= 5856 1
+ 5843 112
+ 1 5858
+ 5854 127
+ 5 5860
= 5861 8
= 5860 1
+ 5842 112
+ 5828 5864
+ 5853 127
+ 5847 5866
+ 5847 1
= 5867 5868
= 5866 1
+ 5841 112
+ 5829 5871
+ 5852 127
+ 5848 5873
+ 5848 1
= 5874 5875
= 5873 1
+ 5840 112
+ 5 5878
+ 5851 127
+ 17 5880
= 5881 25
+ 5851 1
+ 5850 1
+ 5849 5884
= 5883 5885
* 512 519
* 112 5887
+ 5888 5
+ 5889 1
+ 5888 8
= 5890 5891
all 5892
spec 23 5830 866
spec 5893 5831 5894
spec 5886 112 5895
refl 5879
law 5897
subst 5882 5878 5833 5896 5898
+ 5852 1
+ 17 5883
= 5900 5901
+ 112 8
= 159 5903
all 5904
spec 23 5 866
spec 5905 5840 5906
spec 5902 112 5907
subst 5877 5879 5834 5899 5908
refl 5872
law 5910
subst 5876 5871 5834 5909 5911
+ 5853 1
+ 5848 5900
= 5913 5914
* 17 519
+ 5916 5
+ 5917 1
+ 5916 8
= 5918 5919
all 5920
spec 23 5829 866
spec 5921 5841 5922
spec 5915 112 5923
subst 5870 5872 5835 5912 5924
refl 5865
law 5926
subst 5869 5864 5835 5925 5927
+ 5854 1
+ 5847 5913
= 5929 5930
* 17 5887
+ 5932 5
+ 5933 1
+ 5932 8
= 5934 5935
all 5936
spec 23 5828 866
spec 5937 5842 5938
spec 5931 112 5939
subst 5863 5865 5836 5928 5940
refl 5859
law 5942
subst 5862 5858 5836 5941 5943
+ 5855 1
+ 5 5929
= 5945 5946
spec 23 1 866
spec 22 5843 5948
spec 5947 112 5949
subst 5857 5859 5837 5944 5950
= 5807 4743
= 5806 1
+ 5827 364
+ 51 5954
* 13 5955
+ 5846 512
+ 51 5957
* 2550 5958
= 5959 1
+ 5828 5829
+ 1 5961
+ 5962 5841
+ 5847 5848
+ 5 5964
+ 5965 5852
= 5966 1
+ 5961 5841
+ 1 5968
+ 5964 5852
+ 5 5970
= 5971 8
+ 5964 1
+ 5847 5875
= 5973 5974
spec 5937 5829 5938
spec 5975 5841 5976
refl 5969
law 5978
subst 5972 5968 5843 5977 5979
+ 5965 1
+ 5 5973
= 5981 5982
spec 22 5961 5948
spec 5983 5841 5984
subst 5967 5969 5844 5980 5985
* 1 5955
* 5 5955
+ 5987 5988
* 5 5958
* 17 5958
+ 5990 5991
= 5992 1
+ 5962 5988
+ 5965 5991
= 5995 5981
= 5991 1
* 5 51
* 5 5954
+ 5998 5999
* 17 51
* 17 5957
+ 6001 6002
= 6003 1
+ 5 5999
+ 17 6002
= 6006 25
+ 5846 1
* 17 6008
+ 5849 70
= 6009 6010
* 112 8
+ 148 292
= 6012 6013
all 6014
spec 74 5 866
spec 6015 5827 6016
spec 6011 364 6017
refl 6005
law 6019
subst 6007 5999 5840 6018 6020
+ 1 6002
= 6003 6022
spec 53 5 866
refl 6000
law 6025
subst 6023 5998 5 6024 6026
subst 6004 6005 5841 6021 6027
* 17 216
+ 6001 70
= 6029 6030
spec 6015 51 6016
spec 6031 5954 6032
subst 5997 6000 5841 6028 6033
refl 5994
law 6035
subst 5996 5988 5841 6034 6036
+ 1 5991
= 5992 6038
= 5990 1
* 1 5954
+ 52 6041
* 5 5957
+ 5998 6043
= 6044 1
+ 1 6041
+ 5 6043
= 6047 8
* 5 6008
+ 5847 59
= 6049 6050
spec 74 1 866
spec 73 5827 6052
spec 6051 364 6053
refl 6046
law 6055
subst 6048 6041 5961 6054 6056
+ 1 6043
= 6044 6058
spec 53 1 866
refl 6042
law 6061
subst 6059 52 1 6060 6062
subst 6045 6046 5962 6057 6063
* 5 216
+ 5998 59
= 6065 6066
spec 73 51 6052
spec 6067 5954 6068
subst 6040 6042 5962 6064 6069
refl 5989
law 6071
subst 6039 5987 5962 6070 6072
subst 5993 5994 5963 6037 6073
* 2550 1
+ 59 70
= 6075 6076
spec 80 1 866
spec 79 5 6078
spec 6077 5955 6079
subst 5960 5989 5963 6074 6080
subst 5960 5963 5844 5986 6081
* 13 2234
* 2550 3996
= 6084 6075
= 3996 1
+ 5954 51
+ 5957 51
= 6088 1
+ 51 364
+ 5827 6090
+ 5846 216
+ 51 6008
= 6092 6093
+ 5887 8
+ 5887 1
+ 5 6096
= 6095 6097
all 6098
spec 34 5827 866
spec 6099 51 6100
spec 6094 364 6101
+ 364 51
+ 5827 6103
+ 512 51
+ 5846 6105
= 6106 6008
+ 1 512
= 3330 6108
spec 15 364 866
spec 6109 51 6110
refl 6104
law 6112
subst 6107 6103 6090 6111 6113
+ 5957 1
+ 5846 3330
= 6115 6116
+ 5887 5
+ 6118 1
= 6119 6095
all 6120
spec 23 5827 866
spec 6121 364 6122
spec 6117 51 6123
subst 6089 6104 6091 6114 6124
subst 6089 6091 5955 6102 6125
s 5954
= 1 6088
+ 5954 0
s 6129
+ 5957 0
s 6131
= 6132 193
add0 5954
law 6134
refl 6130
law 6136
subst 6133 6129 5954 6135 6137
addS 5954 0
law 6139
subst 6089 6130 6127 6138 6140
refl 6087
law 6142
subst 6128 6087 6127 6141 6143
= 3996 193
= 3995 1
+ 51 127
* 6147 364
* 6090 512
= 6149 1
+ 364 5827
spec 6109 5827 6110
+ 1807 5827
* 51 512
+ 6154 5846
+ 1 5846
= 6155 6156
spec 56 364 866
refl 6153
law 6159
subst 6157 1807 364 6158 6160
* 6090 1
* 364 1
+ 55 6163
= 6162 6164
+ 51 5
* 6166 1
+ 55 59
= 6167 6168
all 6169
spec 80 51 866
spec 6170 127 6171
spec 6165 364 6172
subst 6150 6153 6151 6161 6173
subst 6150 6151 5954 6152 6174
* 1 512
= 3995 6176
= 563 1
+ 127 51
= 3318 4747
spec 15 127 866
spec 6180 51 6181
= 1 6103
= 6103 1
+ 127 0
s 6185
+ 364 0
s 6187
= 6188 193
add0 127
law 6190
refl 6186
law 6192
subst 6189 6185 127 6191 6193
addS 127 0
law 6195
subst 6184 6186 561 6194 6196
refl 6179
law 6198
subst 6183 6179 561 6197 6199
subst 6178 6179 6147 6182 6200
refl 2233
law 6202
subst 6177 561 6147 6201 6203
subst 6146 6148 5954 6175 6204
refl 2234
law 6206
subst 6145 2233 5954 6205 6207
subst 6086 6127 6087 6144 6208
subst 6086 6087 5955 6126 6209
refl 6083
law 6211
subst 6085 2234 5955 6210 6212
= 5806 4001
spec 5318 1 5319
refl 5802
law 6216
subst 6214 8 13 6215 6217
subst 5953 6083 5956 6213 6218
subst 5953 5956 5844 6082 6219
refl 5803
law 6221
subst 5952 5802 5844 6220 6222
subst 5839 5845 5837 5951 6223
subst 5838 5803 5837 6224 6222
+ 5834 5962
+ 5850 127
+ 5849 6227
+ 17 6228
+ 6229 5965
= 6230 1
+ 5829 5833
+ 5828 6232
+ 1 6233
+ 5 6234
+ 5848 6228
+ 5847 6236
+ 5 6237
+ 17 6238
= 6239 1
+ 5 6233
+ 1 6241
+ 17 6237
+ 5 6243
= 6244 8
= 6243 1
+ 5 6232
+ 5828 6247
+ 17 6236
+ 5847 6249
= 6250 5868
+ 17 5875
+ 5848 25
= 6252 6253
+ 5 113
= 5903 6255
all 6256
spec 34 5 866
spec 6257 5829 6258
spec 6254 5833 6259
refl 6248
law 6261
subst 6251 6247 5835 6260 6262
+ 17 5868
+ 5847 25
= 6264 6265
spec 6257 5828 6258
spec 6266 6232 6267
subst 6246 6248 5836 6263 6268
refl 6242
law 6270
subst 6245 6241 5836 6269 6271
spec 6257 1 6258
spec 32 6233 6273
subst 6240 6242 5837 6272 6274
+ 5833 5962
+ 5 6276
+ 6228 5965
+ 17 6278
= 6279 25
= 6278 1
+ 5829 5832
+ 5828 6282
+ 1 6283
+ 5830 6284
+ 5848 6227
+ 5847 6286
+ 5 6287
+ 5849 6288
= 6289 1
+ 5830 6283
+ 1 6291
+ 5849 6287
+ 5 6293
= 6294 8
= 6293 1
+ 5830 6282
+ 5828 6297
+ 5849 6286
+ 5847 6299
= 6300 5868
+ 5849 5875
+ 5849 1
+ 5848 6303
= 6302 6304
+ 5888 1
+ 5 6306
= 5891 6307
all 6308
spec 34 5830 866
spec 6309 5829 6310
spec 6305 5832 6311
refl 6298
law 6313
subst 6301 6297 6232 6312 6314
+ 5849 5868
+ 5847 6303
= 6316 6317
spec 6309 5828 6310
spec 6318 6282 6319
subst 6296 6298 6233 6315 6320
refl 6292
law 6322
subst 6295 6291 6233 6321 6323
+ 5849 8
+ 5 6303
= 6325 6326
spec 6309 1 6310
spec 6327 6283 6328
subst 6290 6292 6234 6324 6329
+ 5832 5962
+ 5830 6331
+ 6227 5965
+ 5849 6333
= 6334 6303
= 6333 1
+ 5829 112
+ 5828 6337
+ 1 6338
+ 5831 6339
+ 5848 127
+ 5847 6341
+ 5 6342
+ 5850 6343
= 6344 1
+ 5831 6338
+ 1 6346
+ 5850 6342
+ 5 6348
= 6349 8
= 6348 1
+ 5831 6337
+ 5828 6352
+ 5850 6341
+ 5847 6354
= 6355 5868
+ 5850 5875
+ 5848 5884
= 6357 6358
* 112 519
+ 6360 8
+ 6360 1
+ 5 6362
= 6361 6363
all 6364
spec 34 5831 866
spec 6365 5829 6366
spec 6359 112 6367
refl 6353
law 6369
subst 6356 6352 6282 6368 6370
+ 5850 5868
+ 5847 5884
= 6372 6373
spec 6365 5828 6366
spec 6374 6337 6375
subst 6351 6353 6283 6371 6376
refl 6347
law 6378
subst 6350 6346 6283 6377 6379
+ 5850 8
+ 5 5884
= 6381 6382
spec 6365 1 6366
spec 6383 6338 6384
subst 6345 6347 6284 6380 6385
+ 112 5962
+ 5831 6387
+ 127 5965
+ 5850 6389
= 6390 5884
= 6389 1
+ 112 5961
+ 1 6393
+ 127 5964
+ 5 6395
= 6396 8
= 6395 1
+ 112 5829
+ 5828 6399
+ 127 5848
+ 5847 6401
= 6402 5868
= 128 4743
spec 15 112 866
spec 6404 5829 6405
refl 6400
law 6407
subst 6403 6399 6337 6406 6408
+ 127 5868
+ 5847 128
= 6410 6411
+ 364 8
+ 5 3318
= 6413 6414
all 6415
spec 34 112 866
spec 6416 5828 6417
spec 6412 5829 6418
subst 6398 6400 6338 6409 6419
refl 6394
law 6421
subst 6397 6393 6338 6420 6422
+ 127 8
+ 5 128
= 6424 6425
spec 6416 1 6417
spec 6426 5961 6427
subst 6392 6394 6339 6423 6428
refl 6388
law 6430
subst 6391 6387 6339 6429 6431
+ 6227 1
+ 5850 128
= 6433 6434
+ 6360 5
+ 6436 1
= 6437 6361
all 6438
spec 23 5831 866
spec 6439 112 6440
spec 6435 5962 6441
subst 6336 6388 6340 6432 6442
subst 6336 6340 6284 6386 6443
refl 6332
law 6445
subst 6335 6331 6284 6444 6446
+ 6228 1
+ 5849 6433
= 6448 6449
spec 5893 5832 5894
spec 6450 5962 6451
subst 6281 6332 6285 6447 6452
subst 6281 6285 6234 6330 6453
refl 6277
law 6455
subst 6280 6276 6234 6454 6456
+ 6229 1
+ 17 6448
= 6458 6459
spec 5905 5833 5906
spec 6460 5962 6461
subst 6231 6277 6235 6457 6462
subst 6231 6235 5837 6275 6463
+ 5834 4580
+ 6229 5819
= 6466 6458
= 5819 1
* 5955 1
* 5958 5
= 6470 1
* 5954 1
+ 55 6472
* 5957 5
+ 758 6474
= 6475 1
+ 1 6472
+ 5 6474
= 6478 8
= 6474 1
* 5827 1
+ 6481 6163
* 5846 5
* 512 5
+ 6483 6484
= 6485 1
+ 5828 6163
+ 5847 6484
= 6488 5868
* 512 1
= 6490 6176
spec 66 364 866
spec 6491 1 6492
refl 6487
law 6494
subst 6489 6163 5829 6493 6495
+ 1 6484
= 6485 6497
= 6483 1
* 127 5829
* 364 5848
= 6501 1
* 1 127
* 6503 364
* 5831 1
* 5 6163
= 6505 6506
spec 86 1 866
spec 85 127 6508
spec 6507 364 6509
* 127 1
* 6511 364
* 364 5
* 6513 512
= 6514 6176
= 6163 5829
spec 66 127 866
spec 6516 1 6517
refl 6512
law 6519
subst 6515 6511 6503 6518 6520
= 1 6514
* 6513 1
* 364 59
= 6523 6524
* 6484 1
* 512 59
= 6526 6527
all 6528
spec 86 127 866
spec 6529 1 6530
spec 6525 364 6531
subst 6522 6512 6500 6532 6520
subst 6502 6512 6504 6521 6533
subst 6502 6504 5828 6510 6534
* 127 6163
* 364 6484
= 6537 6163
refl 6536
law 6539
subst 6538 6163 5829 6493 6540
* 5846 1
* 364 6490
= 6542 6543
spec 6529 364 6530
spec 6544 1 6545
subst 6499 6536 6500 6541 6546
subst 6499 6500 5828 6535 6547
refl 6482
law 6549
subst 6498 6481 5828 6548 6550
subst 6486 6487 5961 6496 6551
* 5957 1
+ 6542 6490
= 6553 6554
* 6118 1
* 5887 1
+ 6557 59
= 6556 6558
all 6559
spec 80 5827 866
spec 6560 364 6561
spec 6555 1 6562
subst 6480 6482 5961 6552 6563
refl 6477
law 6565
subst 6479 6472 5961 6564 6566
+ 1 6474
= 6475 6568
spec 56 1 866
refl 6473
law 6571
subst 6569 55 1 6570 6572
subst 6476 6477 5962 6567 6573
* 5958 1
+ 55 6553
= 6575 6576
spec 6170 5954 6171
spec 6577 1 6578
subst 6471 6473 5962 6574 6579
= 5819 64
subst 6581 2234 5955 6210 5822
subst 6468 6469 5962 6580 6582
refl 6465
law 6584
subst 6467 4580 5962 6583 6585
+ 1 5819
= 5825 6587
= 5816 1
= 5816 4743
= 5815 1
= 5815 70
refl 5809
law 6593
subst 6592 2234 5955 6210 6594
subst 6591 5988 5841 6034 6595
refl 5810
law 6597
subst 6590 5809 5841 6596 6598
subst 6589 5871 5834 5909 6599
+ 5810 4580
refl 6601
law 6602
subst 6588 5810 5834 6600 6603
subst 5826 6465 6226 6586 6604
subst 5826 6226 5837 6464 6605
subst 5826 5837 5803 6225 6606
subst 5818 4580 17 5824 6607
subst 5808 5810 512 5814 6608
mp 5804 5805 6609
intro 6610
mp 5801 866 6611
intro 6612
gen 6613
mp 5795 866 6614
intro 6615
dne 6616
mp 5792 866 6617
intro 6618
gen 6619
mp 465 5787 6620
intro 6621
dne 6622
mp 479 5781 6623
intro 6624
intro 6625
intro 6626
gen 6627
gen 6628
gen 6629
gen 6630
gen 6631
mp 489 5774 6632
intro 6633
* 127 112
+ 6635 17
* 666 6636
+ 112 6637
= 6638 1
* 5 112
* 1 6640
* 17 112
* 1 6642
* 112 112
* 17 6644
* 1 6645
+ 17 6642
+ 5 6647
+ 6646 6648
+ 6643 6649
+ 6641 6650
+ 64 6651
* 5 6636
+ 6653 112
* 6654 561
+ 6655 17
= 1 6656
= 6656 1
+ 6646 6647
+ 6643 6659
+ 6641 6660
+ 64 6661
+ 6662 5
* 5 17
* 17 127
* 5 6665
* 112 127
* 5 6667
* 127 127
* 112 6669
* 5 6670
+ 112 6667
+ 6671 6672
+ 6668 6673
+ 6666 6674
+ 6664 6675
+ 6676 17
= 6677 1
+ 6661 5
+ 64 6679
+ 6675 17
+ 6664 6681
+ 6664 1
= 6682 6683
= 6681 1
+ 6660 5
+ 6641 6686
+ 6674 17
+ 6666 6688
+ 6666 1
= 6689 6690
= 6688 1
+ 6659 5
+ 6643 6693
+ 6673 17
+ 6668 6695
+ 6668 1
= 6696 6697
= 6695 1
+ 6647 5
+ 6646 6700
+ 6672 17
+ 6671 6702
+ 6671 1
= 6703 6704
= 6702 1
+ 5 6642
+ 17 6707
+ 112 25
+ 17 113
= 6709 6710
all 6426
spec 34 17 866
spec 6712 5 6713
spec 6711 6642 6714
+ 6642 5
+ 17 6716
+ 6667 17
+ 112 6718
= 6719 113
+ 6667 1
+ 1 6667
= 6721 6722
spec 15 6642 866
spec 6723 5 6724
refl 6717
law 6726
subst 6720 6716 6707 6725 6727
+ 6672 1
+ 112 6721
= 6729 6730
+ 3400 1
= 6732 6424
all 6733
spec 23 17 866
spec 6734 6642 6735
spec 6731 5 6736
subst 6706 6717 6708 6728 6737
subst 6706 6708 6648 6715 6738
refl 6701
law 6740
subst 6705 6700 6648 6739 6741
+ 6673 1
+ 6671 6729
= 6743 6744
* 364 364
* 127 6746
* 17 6747
+ 6748 5
+ 6749 1
+ 6748 8
= 6750 6751
all 6752
spec 23 6646 866
spec 6753 6647 6754
spec 6745 5 6755
subst 6699 6701 6649 6742 6756
refl 6694
law 6758
subst 6698 6693 6649 6757 6759
+ 6674 1
+ 6668 6743
= 6761 6762
* 17 5827
+ 6764 5
+ 6765 1
+ 6764 8
= 6766 6767
all 6768
spec 23 6643 866
spec 6769 6659 6770
spec 6763 5 6771
subst 6692 6694 6650 6760 6772
refl 6687
law 6774
subst 6691 6686 6650 6773 6775
+ 6675 1
+ 6666 6761
= 6777 6778
* 112 364
* 17 6780
+ 6781 5
+ 6782 1
+ 6781 8
= 6783 6784
all 6785
spec 23 6641 866
spec 6786 6660 6787
spec 6779 5 6788
subst 6685 6687 6651 6776 6789
refl 6680
law 6791
subst 6684 6679 6651 6790 6792
+ 6676 1
+ 6664 6777
= 6794 6795
+ 6716 1
+ 6642 8
= 6797 6798
all 6799
spec 23 64 866
spec 6800 6661 6801
spec 6796 5 6802
subst 6678 6680 6652 6793 6803
= 6656 42
= 6655 1
+ 6643 17
+ 64 6807
+ 51 112
* 6808 6809
+ 6668 112
+ 6664 6811
* 6812 6147
= 6813 1
+ 64 6641
+ 6815 6660
+ 6664 6666
+ 6817 1
+ 6664 6690
= 6818 6819
spec 6800 6641 6801
spec 6820 6660 6821
* 64 6809
* 6807 6809
+ 6823 6824
* 6664 6147
* 6811 6147
+ 6826 6827
= 6828 1
+ 6815 6824
+ 6817 6827
= 6831 6818
= 6827 1
+ 6643 6646
+ 6834 6647
+ 6668 6671
+ 6836 1
+ 6668 6704
= 6837 6838
spec 6769 6646 6770
spec 6839 6647 6840
* 6643 6809
* 17 6809
+ 6842 6843
* 6668 6147
* 112 6147
+ 6845 6846
= 6847 1
+ 6834 6843
+ 6836 6846
= 6850 6837
= 6846 1
+ 6001 6642
* 112 51
+ 6854 6667
= 6855 6722
spec 53 17 866
refl 6853
law 6858
subst 6856 6001 17 6857 6859
* 112 216
+ 6854 292
= 6861 6862
* 127 8
* 127 5
+ 6865 6511
= 6864 6866
all 6867
spec 74 17 866
spec 6868 51 6869
spec 6863 112 6870
subst 6852 6853 6647 6860 6871
refl 6849
law 6873
subst 6851 6843 6647 6872 6874
+ 1 6846
= 6847 6876
= 6845 1
* 6643 51
* 6643 112
+ 6879 6880
* 6668 51
* 6668 127
+ 6882 6883
= 6884 1
+ 6643 6880
+ 6668 6883
= 6887 6697
= 6883 1
* 6642 112
* 1 6890
* 6667 127
* 5 6892
= 6893 59
* 6667 1
* 112 6511
= 6895 6896
* 6865 1
* 127 59
= 6898 6899
all 6900
spec 86 17 866
spec 6901 112 6902
spec 6897 112 6903
refl 6891
law 6905
subst 6894 6890 6645 6904 6906
* 6668 1
* 5 6895
= 6908 6909
spec 85 6642 6508
spec 6910 112 6911
subst 6889 6891 6646 6907 6912
refl 6886
law 6914
subst 6888 6880 6646 6913 6915
+ 1 6883
= 6884 6917
spec 53 6643 866
refl 6881
law 6920
subst 6918 6879 6643 6919 6921
subst 6885 6886 6834 6916 6922
* 6668 216
+ 6882 6908
= 6924 6925
* 6764 8
* 6764 5
* 6764 1
+ 6928 6929
= 6927 6930
all 6931
spec 74 6643 866
spec 6932 51 6933
spec 6926 112 6934
subst 6878 6881 6834 6923 6935
refl 6844
law 6937
subst 6877 6842 6834 6936 6938
subst 6848 6849 6835 6875 6939
* 6811 1
+ 6908 292
= 6941 6942
* 6765 1
+ 6929 59
= 6944 6945
all 6946
spec 80 6643 866
spec 6947 17 6948
spec 6943 6809 6949
subst 6833 6844 6835 6940 6950
subst 6833 6835 6660 6841 6951
refl 6830
law 6953
subst 6832 6824 6660 6952 6954
+ 1 6827
= 6828 6956
= 6826 1
* 64 51
* 64 112
+ 6959 6960
* 6664 51
* 6664 127
+ 6962 6963
= 6964 1
+ 64 6960
+ 6664 6963
= 6967 6683
* 6664 1
* 5 70
= 6969 6970
spec 85 5 6508
spec 6971 112 6972
refl 6966
law 6974
subst 6968 6960 6641 6973 6975
+ 1 6963
= 6964 6977
spec 53 64 866
refl 6961
law 6980
subst 6978 6959 64 6979 6981
subst 6965 6966 6815 6976 6982
* 6664 216
+ 6962 6969
= 6984 6985
* 6642 8
* 6642 5
* 6642 1
+ 6988 6989
= 6987 6990
all 6991
spec 74 64 866
spec 6992 51 6993
spec 6986 112 6994
subst 6958 6961 6815 6983 6995
refl 6825
law 6997
subst 6957 6823 6815 6996 6998
subst 6829 6830 6816 6955 6999
* 6812 1
+ 6969 6941
= 7001 7002
* 6716 1
+ 6989 59
= 7004 7005
all 7006
spec 80 64 866
spec 7007 6807 7008
spec 7003 6809 7009
subst 6814 6825 6816 7000 7010
subst 6814 6816 6662 6822 7011
* 6808 222
* 6812 561
= 7014 7001
= 561 1
+ 112 51
spec 6404 51 6405
= 1 6179
= 6179 1
+ 112 0
s 7021
= 6186 193
add0 112
law 7024
refl 7022
law 7026
subst 7023 7021 112 7025 7027
addS 112 0
law 7029
subst 7020 7022 222 7028 7030
refl 7017
law 7032
subst 7019 7017 222 7031 7033
subst 7016 7017 6809 7018 7034
refl 7013
law 7036
subst 7015 222 6809 7035 7037
* 1 561
= 6655 7039
= 6654 1
+ 64 6643
+ 7042 17
+ 6664 6668
+ 7044 1
+ 6664 6697
= 7045 7046
spec 6800 6643 6801
spec 7047 17 7048
= 6654 1606
= 6653 1
* 1 6707
* 5 25
+ 6664 59
= 7053 7054
spec 73 5 6052
spec 7055 6642 7056
= 6653 59
= 6636 1
= 6636 42
= 6511 6503
spec 66 112 866
spec 7061 17 7062
refl 445
law 7064
subst 7060 348 6642 7063 7065
subst 7059 6716 6707 6725 7066
refl 448
law 7068
subst 7058 445 6707 7067 7069
subst 7051 7052 7042 7057 7070
refl 449
law 7072
subst 7050 448 7042 7071 7073
subst 7041 7043 6808 7049 7074
refl 450
law 7076
subst 7040 449 6808 7075 7077
subst 6806 7013 6810 7038 7078
subst 6806 6810 6662 7012 7079
refl 451
law 7081
subst 6805 450 6662 7080 7082
subst 6658 6663 6652 6804 7083
subst 6657 451 6652 7084 7082
+ 6646 6707
+ 6643 7086
+ 6641 7087
+ 64 7088
+ 17 7089
+ 17 6667
+ 6671 7091
+ 6668 7092
+ 6666 7093
+ 6664 7094
+ 112 7095
= 7096 1
+ 17 7088
+ 64 7098
+ 112 7094
+ 6664 7100
= 7101 6683
= 7100 1
+ 17 7087
+ 6641 7104
+ 112 7093
+ 6666 7106
= 7107 6690
= 7106 1
+ 17 7086
+ 6643 7110
+ 112 7092
+ 6668 7112
= 7113 6697
= 7112 1
+ 6646 6708
+ 112 7091
+ 6671 7117
= 7118 6704
refl 7116
law 7120
subst 7119 6708 6648 6715 7121
+ 112 6704
+ 6671 113
= 7123 7124
spec 6712 6646 6713
spec 7125 6707 7126
subst 7115 7116 6649 7122 7127
refl 7111
law 7129
subst 7114 7110 6649 7128 7130
+ 112 6697
+ 6668 113
= 7132 7133
spec 6712 6643 6713
spec 7134 7086 7135
subst 7109 7111 6650 7131 7136
refl 7105
law 7138
subst 7108 7104 6650 7137 7139
+ 112 6690
+ 6666 113
= 7141 7142
spec 6712 6641 6713
spec 7143 7087 7144
subst 7103 7105 6651 7140 7145
refl 7099
law 7147
subst 7102 7098 6651 7146 7148
+ 112 6683
+ 6664 113
= 7150 7151
spec 6712 64 6713
spec 7152 7088 7153
subst 7097 7099 6652 7149 7154
= 6638 113
= 6637 1
* 1 112
+ 1 7158
+ 51 7159
* 7160 6707
* 5 127
+ 5 7162
+ 51 7163
* 7164 7091
= 7165 1
+ 6641 6834
+ 64 7167
+ 6707 7168
+ 6666 6836
+ 6664 7170
+ 7091 7171
= 7172 1
+ 6646 6642
+ 6643 7174
+ 6641 7175
+ 64 7176
+ 5 7177
+ 6671 6667
+ 6668 7179
+ 6666 7180
+ 6664 7181
+ 17 7182
= 7183 1
+ 5 7176
+ 64 7185
+ 17 7181
+ 6664 7187
= 7188 6683
= 7187 1
+ 5 7175
+ 6641 7191
+ 17 7180
+ 6666 7193
= 7194 6690
= 7193 1
+ 5 7174
+ 6643 7197
+ 17 7179
+ 6668 7199
= 7200 6697
+ 17 6704
+ 6671 25
= 7202 7203
spec 6257 6646 6258
spec 7204 6642 7205
refl 7198
law 7207
subst 7201 7197 7086 7206 7208
+ 17 6697
+ 6668 25
= 7210 7211
spec 6257 6643 6258
spec 7212 7174 7213
subst 7196 7198 7087 7209 7214
refl 7192
law 7216
subst 7195 7191 7087 7215 7217
+ 17 6690
+ 6666 25
= 7219 7220
spec 6257 6641 6258
spec 7221 7175 7222
subst 7190 7192 7088 7218 7223
refl 7186
law 7225
subst 7189 7185 7088 7224 7226
+ 17 6683
+ 6664 25
= 7228 7229
spec 6257 64 6258
spec 7230 7176 7231
subst 7184 7186 7089 7227 7232
+ 6642 7168
+ 5 7234
+ 6667 7171
+ 17 7236
= 7237 25
= 7236 1
+ 6642 7167
+ 64 7240
+ 6667 7170
+ 6664 7242
= 7243 6683
= 7242 1
+ 6642 6834
+ 6641 7246
+ 6667 6836
+ 6666 7248
= 7249 6690
= 7248 1
+ 6642 6646
+ 6643 7252
+ 6667 6671
+ 6668 7254
= 7255 6697
spec 6723 6646 6724
refl 7253
law 7258
subst 7256 7252 7174 7257 7259
+ 6667 6697
+ 6668 6721
= 7261 7262
+ 5827 8
+ 5827 1
+ 5 7265
= 7264 7266
all 7267
spec 34 6642 866
spec 7268 6643 7269
spec 7263 6646 7270
subst 7251 7253 7175 7260 7271
refl 7247
law 7273
subst 7250 7246 7175 7272 7274
+ 6667 6690
+ 6666 6721
= 7276 7277
spec 7268 6641 7269
spec 7278 6834 7279
subst 7245 7247 7176 7275 7280
refl 7241
law 7282
subst 7244 7240 7176 7281 7283
+ 6667 6683
+ 6664 6721
= 7285 7286
spec 7268 64 7269
spec 7287 7167 7288
subst 7239 7241 7177 7284 7289
refl 7235
law 7291
subst 7238 7234 7177 7290 7292
+ 7091 1
+ 17 6721
= 7294 7295
spec 5905 6642 5906
spec 7296 7168 7297
subst 7173 7235 7178 7293 7298
subst 7173 7178 7089 7233 7299
* 51 6707
* 7159 6707
+ 7301 7302
* 51 7091
* 7163 7091
+ 7304 7305
= 7306 1
+ 6707 7302
+ 7091 7305
= 7309 7294
= 7305 1
+ 6641 6646
+ 7042 7312
+ 6666 6671
+ 7044 7314
= 7315 1
+ 6643 7312
+ 64 7317
+ 6668 7314
+ 6664 7319
= 7320 6683
+ 6668 6690
+ 6666 6697
= 7322 7323
+ 6764 1
+ 5 7325
= 6767 7326
all 7327
spec 34 6643 866
spec 7328 6641 7329
spec 7324 6646 7330
refl 7318
law 7332
subst 7321 7317 7167 7331 7333
spec 7047 7312 7048
subst 7316 7318 7168 7334 7335
* 7158 6707
+ 7052 7337
* 5 7091
* 7162 7091
+ 7339 7340
= 7341 1
+ 7042 7337
+ 7044 7340
= 7344 7045
= 7340 1
* 7158 5
* 7158 6642
+ 7347 7348
* 7162 17
* 7162 6667
+ 7350 7351
= 7352 1
+ 6641 7348
+ 6666 7351
= 7355 6690
= 7351 1
* 112 6642
* 1 7358
* 127 6667
* 5 7360
= 7361 59
= 7360 1
* 348 112
* 6635 127
= 7365 6503
refl 7364
law 7367
subst 7366 348 6642 7063 7368
= 1 7365
* 6635 1
* 127 292
= 7371 7372
all 6525
spec 86 112 866
spec 7374 17 7375
spec 7373 112 7376
subst 7370 7364 7358 7377 7368
subst 7363 7364 6890 7369 7378
subst 7363 6890 6645 6904 7379
refl 7359
law 7381
subst 7362 7358 6645 7380 7382
* 7162 1
* 5 6511
= 7384 7385
spec 85 112 6508
spec 7386 6642 7387
subst 7357 7359 6646 7383 7388
refl 7354
law 7390
subst 7356 7348 6646 7389 7391
+ 1 7351
= 7352 7393
= 7350 1
* 1 148
* 5 146
= 7397 59
spec 7061 5 7062
refl 7396
law 7400
subst 7398 148 6640 7399 7401
spec 7386 5 7387
subst 7395 7396 6641 7402 7403
refl 7349
law 7405
subst 7394 7347 6641 7404 7406
subst 7353 7354 7312 7392 7407
* 7162 25
+ 7350 7384
= 7409 7410
* 17 364
* 7412 8
* 7412 5
* 7412 1
+ 7414 7415
= 7413 7416
all 7417
spec 74 7158 866
spec 7418 5 7419
spec 7411 6642 7420
subst 7346 7349 7312 7408 7421
refl 7343
law 7423
subst 7345 7337 7312 7422 7424
+ 1 7340
= 7341 7426
refl 7338
law 7428
subst 7427 7052 7042 7057 7429
subst 7342 7343 7313 7425 7430
* 7163 1
+ 59 7384
= 7432 7433
spec 79 7158 6078
spec 7434 6707 7435
subst 7311 7338 7313 7431 7436
subst 7311 7313 7168 7336 7437
refl 7308
law 7439
subst 7310 7302 7168 7438 7440
+ 1 7305
= 7306 7442
= 7304 1
* 51 6642
+ 758 7445
* 51 6667
+ 1236 7447
= 7448 1
+ 5 7445
+ 17 7447
= 7451 25
spec 56 6642 866
refl 7450
law 7454
subst 7452 7445 6642 7453 7455
+ 1 7447
= 7448 7457
spec 56 5 866
refl 7446
law 7460
subst 7458 758 5 7459 7461
subst 7449 7450 6707 7456 7462
* 51 25
+ 1236 55
= 7464 7465
* 51 8
+ 758 55
= 7467 7468
all 7469
spec 74 51 866
spec 7470 5 7471
spec 7466 6642 7472
subst 7444 7446 6707 7463 7473
refl 7303
law 7475
subst 7443 7301 6707 7474 7476
subst 7307 7308 7169 7441 7477
* 7164 1
+ 55 7432
= 7479 7480
spec 6170 7159 6171
spec 7481 6707 7482
subst 7166 7303 7169 7478 7483
subst 7166 7169 7089 7300 7484
* 7160 445
* 7164 6636
= 7487 7479
refl 7486
law 7489
subst 7488 445 6707 7067 7490
* 1 6636
= 6637 7492
= 666 1
+ 7159 51
+ 7163 51
= 7496 1
+ 51 7158
+ 1 7498
+ 5 216
+ 51 8
= 7500 7501
spec 34 1 866
spec 33 51 7503
spec 7502 7158 7504
+ 7158 51
+ 1 7506
+ 7162 51
+ 5 7508
= 7509 8
+ 7162 1
+ 1 7162
= 7511 7512
spec 15 7158 866
spec 7513 51 7514
refl 7507
law 7516
subst 7510 7506 7498 7515 7517
+ 7163 1
+ 5 7511
= 7519 7520
spec 22 7158 5948
spec 7521 51 7522
subst 7497 7507 7499 7518 7523
subst 7497 7499 7160 7505 7524
s 7159
= 1 7496
+ 7159 0
s 7528
+ 7163 0
s 7530
= 7531 193
add0 7159
law 7533
refl 7529
law 7535
subst 7532 7528 7159 7534 7536
addS 7159 0
law 7538
subst 7497 7529 7526 7537 7539
refl 7495
law 7541
subst 7527 7495 7526 7540 7542
= 666 193
= 568 1
* 6809 1
* 6147 5
= 7547 1
+ 55 292
+ 758 6865
= 7550 1
+ 1 292
+ 5 6865
= 7553 8
spec 7061 1 7062
refl 7552
law 7556
subst 7554 292 7158 7555 7557
+ 1 6865
= 7550 7559
refl 7549
law 7561
subst 7560 55 1 6570 7562
subst 7551 7552 7159 7558 7563
* 6147 1
+ 55 6511
= 7565 7566
spec 6170 112 6171
spec 7567 1 7568
subst 7548 7549 7159 7564 7569
= 568 64
refl 227
law 7572
subst 7571 222 6809 7035 7573
subst 7545 7546 7159 7570 7574
refl 444
law 7576
subst 7544 227 7159 7575 7577
subst 7494 7526 7495 7543 7578
subst 7494 7495 7160 7525 7579
refl 446
law 7581
subst 7493 444 7160 7580 7582
subst 7157 7486 7161 7491 7583
subst 7157 7161 7089 7485 7584
refl 447
law 7586
subst 7156 446 7089 7585 7587
subst 6639 7090 6652 7155 7588
subst 6639 6652 451 7085 7589
gen 7590
gen 7591
gen 7592
gen 7593
mp 456 6634 7594
intro 7595
imp 423 5347
all 7597
imp 7598 89
all 7599
imp 7600 89
imp 204 7601
all 7602
spec 7602 1 866
spec 92 1 866
mp 92 7604 7605
intro 7606
imp 226 5347
all 7608
imp 7609 89
all 7610
imp 7611 89
imp 379 7612
imp 7602 7613
all 7614
= 7 0
imp 7616 89
all 7617
imp 7618 89
imp 7619 434
all 7620
imp 7621 89
all 7622
imp 7623 89
imp 97 7624
ind 7602
* 6 112
s 7627
* 7628 1
* 242 0
s 7630
= 7629 7631
imp 7632 89
all 7633
imp 7634 89
imp 7619 7635
all 7636
spec 7622 0 866
spec 181 1 866
imp 97 186
imp 3847 7640
= 665 17
imp 7642 89
all 7643
imp 7644 89
imp 108 3887
imp 7645 7646
all 7647
spec 125 193 866
spec 7648 0 7649
spec 7641 1 7650
mp 7619 7651 866
spec 97 1 866
mp 97 7652 7653
mp 180 7639 7654
intro 7655
dne 7656
intro 7657
gen 7658
mp 7637 7638 7659
intro 7660
intro 7661
mp 7625 7626 7662
spec 4539 5 4540
mp 102 7664 4542
mp 379 7665 866
mp 204 866 7666
= 7 561
imp 7668 89
all 7669
imp 7670 89
* 3996 17
s 7672
= 5357 7673
imp 7674 89
all 7675
imp 7676 89
imp 7671 7677
all 7678
imp 7679 89
all 7680
imp 7681 89
* 384 5
= 7683 5569
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
all 7688
= 113 112
imp 7690 89
all 7691
imp 7692 89
* 514 5
= 7694 5580
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 5340 7701
imp 5508 7702
imp 3994 7703
imp 3987 7704
imp 3492 4044
imp 283 7706
all 7707
* 685 5
s 5605
= 7709 7710
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 379 7717
imp 4125 7718
imp 7708 7719
imp 4040 7720
all 7721
= 216 519
imp 7723 89
all 7724
imp 7725 89
= 59 690
imp 7727 89
all 7728
imp 7729 89
imp 363 7730
imp 283 7731
all 7732
* 718 5
* 1451 1
s 7735
= 7734 7736
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
imp 379 7743
imp 375 7744
imp 7733 7745
imp 7726 7746
all 7747
all 7748
spec 400 112 866
spec 7749 17 7750
spec 7722 17 7751
spec 7705 5 7752
mp 359 7753 866
mp 371 7754 866
spec 92 17 866
mp 7693 7755 7756
mp 740 7757 866
= 7 563
imp 7759 89
all 7760
imp 7761 89
* 5710 17
s 7763
= 5742 7764
imp 7765 89
all 7766
imp 7767 89
imp 7762 7768
all 7769
imp 7770 89
all 7771
imp 7772 89
= 7 875
imp 7774 89
all 7775
imp 7776 89
* 4285 1
* 4319 17
s 7779
= 7778 7780
imp 7781 89
all 7782
imp 7783 89
imp 7777 7784
all 7785
imp 7786 89
all 7787
imp 7788 89
* 127 7764
+ 7790 17
* 5710 7791
s 7792
= 5742 7793
imp 7794 89
all 7795
imp 7796 89
imp 7762 7797
all 7798
* 17 5569
+ 7800 1
spec 7787 7801 866
* 718 1
= 7803 5
imp 7804 89
all 7805
imp 7806 89
s 5819
* 5406 7808
* 112 7808
+ 7810 5
* 3996 7811
s 7812
= 1 7793
* 5710 1
s 7815
* 127 7816
+ 7817 1
* 5710 7818
s 7819
* 5712 7816
= 7820 7821
* 4319 1
s 7823
* 5 7824
+ 7825 1
* 4319 7826
s 7827
* 4319 5
s 7829
* 7830 7824
= 7828 7831
all 7832
spec 411 3996 866
spec 7833 112 7834
spec 7822 5 7835
refl 7813
law 7837
subst 7814 7813 7809 7836 7838
= 1 127
imp 7840 89
* 5712 7764
= 5742 7842
imp 7843 89
all 7844
imp 7845 89
* 4319 364
s 7847
= 7803 7848
imp 7849 89
all 7850
imp 7851 89
* 7848 5
= 7803 7853
imp 7854 89
all 7855
imp 7856 89
imp 7852 7857
= 5662 17
imp 7859 89
all 7860
imp 7861 89
= 5662 69
imp 7863 89
all 7864
imp 7865 89
imp 7862 7866
all 7867
* 193 512
s 7869
spec 303 7870 866
spec 7868 5406 7871
spec 7858 7808 7872
= 7 364
imp 7874 89
all 7875
imp 7876 89
= 7778 7848
imp 7878 89
all 7879
imp 7880 89
imp 5739 7881
spec 7882 1 866
spec 209 127 5292
spec 306 1 866
spec 305 127 7885
mp 7762 7886 866
mp 3326 7884 7887
mp 7841 7888 866
mp 7877 7883 7889
mp 5746 7873 7890
mp 7846 866 7891
intro 7892
* 4319 112
s 7894
* 7848 7895
= 7778 7896
imp 7897 89
all 7898
imp 7899 89
subst 4761 1 127 866 4883
* 875 690
s 7902
* 7903 1
= 7904 5
imp 7905 89
all 7906
imp 7907 89
* 7808 5406
= 1 7842
* 5712 1
* 1 5712
= 7911 7912
spec 66 5406 866
spec 7913 7808 7914
refl 7809
law 7916
subst 7910 7809 7909 7915 7917
* 1397 1
= 7919 7764
imp 7920 89
all 7921
imp 7922 89
= 7904 7895
imp 7924 89
all 7925
imp 7926 89
* 7895 5
= 7904 7928
imp 7929 89
all 7930
imp 7931 89
imp 7927 7932
* 792 723
s 7934
* 7935 1
= 7936 17
imp 7937 89
all 7938
imp 7939 89
= 7936 69
imp 7941 89
all 7942
imp 7943 89
imp 7940 7944
all 7945
spec 303 1340 866
spec 7946 7808 7947
spec 7933 5406 7948
* 1340 17
= 7950 7808
spec 7921 17 866
mp 7951 7952 866
intro 7953
mp 7923 7949 7954
subst 7908 7909 7809 7918 7955
subst 7900 127 1 7901 7956
mp 7846 866 7957
intro 7958
mp 7841 7893 7959
intro 7960
dne 7961
subst 7807 7809 7813 7839 7962
intro 7963
gen 7964
mp 7799 7802 7965
intro 7966
mp 7789 866 7967
intro 7968
gen 7969
mp 7686 866 7970
intro 7971
dne 7972
mp 7773 866 7973
intro 7974
gen 7975
mp 7689 7758 7976
intro 7977
dne 7978
mp 7682 866 7979
intro 7980
gen 7981
mp 7600 7667 7982
intro 7983
dne 7984
intro 7985
intro 7986
gen 7987
mp 7615 7663 7988
mp 7603 7607 7989
intro 7990
intro 7991
gen 7992
gen 7993
mp 443 7596 7994
intro 7995
s 148
* 17 7997
+ 7998 5
* 112 7999
s 8000
= 8001 1
* 17 17
* 5 8003
* 1 8004
* 1 17
+ 8006 6664
+ 8005 8007
+ 51 8008
s 348
* 8010 7997
= 1 8011
= 8011 1
+ 51 6664
+ 51 8006
* 8014 8015
+ 51 6642
+ 51 6640
* 8017 8018
= 8019 1
+ 8005 6664
+ 8015 8021
* 5 6645
+ 8023 6642
+ 8018 8024
= 8025 1
+ 8006 8021
+ 51 8027
+ 6640 8024
+ 51 8029
= 8030 216
+ 8023 1
+ 6640 8032
+ 6640 1
+ 8023 8034
= 8033 8035
+ 6665 8
+ 6665 1
+ 5 8038
= 8037 8039
all 8040
spec 34 8006 866
spec 8041 8005 8042
spec 8036 6664 8043
refl 8028
law 8045
subst 8031 8027 8008 8044 8046
+ 8018 1
+ 51 8034
= 8048 8049
+ 6166 1
= 8051 7501
all 8052
spec 23 51 866
spec 8053 8006 8054
spec 8050 8021 8055
subst 8026 8028 8009 8047 8056
* 51 8015
* 6664 8015
+ 8058 8059
* 51 8018
* 6642 8018
+ 8061 8062
= 8063 1
+ 8015 8059
+ 8018 8062
= 8066 8048
= 8062 1
+ 6664 8005
+ 6642 1
+ 1 6642
= 8070 8071
spec 15 6664 866
spec 8072 8005 8073
* 6664 8006
+ 6962 8075
* 6642 51
* 6642 6640
+ 8077 8078
= 8079 1
+ 6664 8075
+ 6642 8078
= 8082 8070
= 8078 1
* 1 8003
* 5 8085
* 5 6644
* 17 8087
= 8088 1
* 64 8003
spec 6971 8003 6972
* 59 8003
* 69 6644
* 1 6644
= 8093 8094
= 70 8006
spec 66 5 866
spec 8096 1 8097
refl 8092
law 8099
subst 8095 59 64 8098 8100
= 1 8093
* 148 1
* 112 59
= 8103 8104
all 8105
spec 86 5 866
spec 8106 1 8107
spec 84 8003 8108
subst 8102 8092 8086 8109 8100
subst 8089 8092 8090 8101 8110
subst 8089 8090 8005 8091 8111
* 17 8006
* 5 8113
* 112 6640
* 17 8115
= 8116 70
= 8115 1
* 8006 17
* 6640 1
* 5 292
= 8120 8121
spec 85 17 6508
spec 8122 17 8123
* 70 17
* 148 112
= 8126 7158
= 292 7158
spec 66 17 866
spec 8128 1 8129
refl 8125
law 8131
subst 8127 70 8006 8130 8132
= 1 8126
spec 6901 1 6902
spec 8105 17 8135
subst 8134 8125 8113 8136 8132
subst 8118 8125 8119 8133 8137
subst 8118 8119 8085 8124 8138
refl 8114
law 8140
subst 8117 8113 8085 8139 8141
* 17 292
= 6989 8143
spec 8106 17 8107
spec 8144 8006 8145
subst 8084 8114 8086 8142 8146
subst 8084 8086 8005 8112 8147
refl 8081
law 8149
subst 8083 8075 8005 8148 8150
+ 1 8078
= 8079 8152
spec 53 6664 866
refl 8076
law 8155
subst 8153 6962 6664 8154 8156
subst 8080 8081 8069 8151 8157
* 6642 216
+ 8077 6989
= 8159 8160
* 6667 8
* 6667 5
+ 8163 6895
= 8162 8164
all 8165
spec 74 6664 866
spec 8166 51 8167
spec 8161 8006 8168
subst 8068 8076 8069 8158 8169
subst 8068 8069 8021 8074 8170
refl 8065
law 8172
subst 8067 8059 8021 8171 8173
+ 1 8062
= 8063 8175
= 8061 1
* 51 51
* 51 8006
+ 8178 8179
* 51 6640
+ 8178 8181
= 8182 1
+ 51 8179
+ 51 8181
= 8185 216
spec 56 8006 866
refl 8184
law 8188
subst 8186 8179 8006 8187 8189
+ 1 8181
= 8182 8191
spec 56 51 866
refl 8180
law 8194
subst 8192 8178 51 8193 8195
subst 8183 8184 8015 8190 8196
* 51 216
+ 8178 55
= 8198 8199
spec 7470 51 7471
spec 8200 8006 8201
subst 8177 8180 8015 8197 8202
refl 8060
law 8204
subst 8176 8058 8015 8203 8205
subst 8064 8065 8022 8174 8206
* 8017 1
+ 55 6989
= 8208 8209
spec 6170 6664 6171
spec 8210 8015 8211
subst 8020 8060 8022 8207 8212
subst 8020 8022 8009 8057 8213
* 8014 402
* 8017 7997
= 8216 8208
= 7997 1
+ 8006 51
+ 1 6640
= 8034 8220
spec 15 8006 866
spec 8221 51 8222
s 8006
+ 6640 51
= 1 8225
= 8225 1
+ 8006 0
s 8228
+ 6640 0
s 8230
= 8231 193
add0 8006
law 8233
refl 8229
law 8235
subst 8232 8228 8006 8234 8236
addS 8006 0
law 8238
subst 8227 8229 8224 8237 8239
refl 8219
law 8241
subst 8226 8219 8224 8240 8242
= 7997 193
refl 402
law 8245
subst 8244 70 8006 8130 8246
subst 8218 8224 8219 8243 8247
subst 8218 8219 8015 8223 8248
refl 8215
law 8250
subst 8217 402 8015 8249 8251
* 1 7997
= 8011 8253
= 8010 1
+ 6664 51
spec 8072 51 8073
s 6664
+ 6642 51
= 1 8259
= 8259 1
+ 6664 0
s 8262
+ 6642 0
s 8264
= 8265 193
add0 6664
law 8267
refl 8263
law 8269
subst 8266 8262 6664 8268 8270
addS 6664 0
law 8272
subst 8261 8263 8258 8271 8273
refl 8256
law 8275
subst 8260 8256 8258 8274 8276
= 8010 193
spec 8128 5 8129
refl 407
law 8280
subst 8278 69 6664 8279 8281
subst 8255 8258 8256 8277 8282
subst 8255 8256 8014 8257 8283
refl 408
law 8285
subst 8254 407 8014 8284 8286
subst 8013 8215 8016 8252 8287
subst 8013 8016 8009 8214 8288
subst 8012 408 8009 8289 8286
+ 8008 51
+ 6640 6642
+ 8023 8292
+ 8293 51
= 8294 1
+ 51 8007
+ 8005 8296
+ 8023 216
+ 51 8032
= 8298 8299
* 17 6670
+ 8301 8
+ 8301 1
+ 5 8303
= 8302 8304
all 8305
spec 34 8005 866
spec 8306 51 8307
spec 8300 8007 8308
+ 8007 51
+ 8005 8310
+ 8292 51
+ 8023 8312
= 8313 8032
= 8312 1
+ 8006 8014
+ 6640 216
= 8317 8049
spec 8041 51 8042
spec 8318 6664 8319
+ 8006 8256
+ 6640 8259
= 8322 8034
refl 8321
law 8324
subst 8323 8256 8014 8257 8325
+ 8292 1
+ 6640 8070
= 8327 8328
+ 6665 5
+ 8330 1
= 8331 8037
all 8332
spec 23 8006 866
spec 8333 6664 8334
spec 8329 51 8335
subst 8315 8321 8316 8326 8336
subst 8315 8316 8296 8320 8337
refl 8311
law 8339
subst 8314 8310 8296 8338 8340
+ 8293 1
+ 8023 8327
= 8342 8343
+ 8301 5
+ 8345 1
= 8346 8302
all 8347
spec 23 8005 866
spec 8348 8007 8349
spec 8344 51 8350
subst 8295 8311 8297 8341 8351
subst 8295 8297 8009 8309 8352
s 8008
= 1 8294
+ 8008 0
s 8356
+ 8293 0
s 8358
= 8359 193
add0 8008
law 8361
refl 8357
law 8363
subst 8360 8356 8008 8362 8364
addS 8008 0
law 8366
subst 8295 8357 8354 8365 8367
refl 8291
law 8369
subst 8355 8291 8354 8368 8370
= 8001 193
= 8000 1
* 1 6664
+ 8374 5
+ 1 8375
* 17 8376
* 5 6642
+ 8378 17
+ 5 8379
* 112 8380
= 8381 1
* 17 8375
+ 70 8383
* 112 8379
+ 148 8385
= 8386 1
+ 8006 8383
+ 6640 8385
= 8389 8034
= 8385 1
* 17 8374
+ 8392 69
* 112 8378
+ 8394 348
= 8395 1
+ 8005 69
+ 8023 348
= 8398 8032
refl 8397
law 8400
subst 8399 69 6664 8279 8401
+ 1 348
= 8395 8403
= 8394 1
* 17 6664
* 1 8406
* 5 7358
= 8408 59
= 7358 1
* 6664 17
spec 8144 17 8145
* 69 17
= 7364 7158
refl 8413
law 8415
subst 8414 69 6664 8279 8416
= 1 7364
* 348 1
* 112 70
= 8419 8420
spec 6901 5 6902
spec 8421 17 8422
subst 8418 8413 8406 8423 8416
subst 8410 8413 8411 8417 8424
subst 8410 8411 8004 8412 8425
refl 8407
law 8427
subst 8409 8406 8004 8426 8428
* 8006 6664
spec 8122 6664 8123
* 70 6664
* 148 6642
= 8433 6643
refl 8432
law 8435
subst 8434 70 8006 8130 8436
= 1 8433
spec 8105 6664 8135
subst 8438 8432 8392 8439 8436
subst 8405 8432 8430 8437 8440
subst 8405 8430 8407 8431 8441
subst 8405 8407 8005 8429 8442
refl 8393
law 8444
subst 8404 8392 8005 8443 8445
subst 8396 8397 8021 8402 8446
+ 8378 1
* 112 8448
+ 8394 292
= 8449 8450
spec 6868 8374 6869
spec 8451 5 8452
subst 8391 8393 8021 8447 8453
refl 8388
law 8455
subst 8390 8383 8021 8454 8456
+ 1 8385
= 8386 8458
refl 8384
law 8460
subst 8459 70 8006 8130 8461
subst 8387 8388 8027 8457 8462
spec 6868 1 6869
spec 6014 8375 8464
subst 8382 8384 8027 8463 8465
subst 8382 8027 8008 8044 8466
= 8000 292
= 7999 1
+ 8375 1
+ 8379 5
= 8471 1
+ 8374 13
+ 8378 8
+ 5 8448
= 8474 8475
* 17 6667
+ 8477 8
+ 8477 1
+ 5 8479
= 8478 8480
all 8481
spec 34 8374 866
spec 8482 1 8483
spec 8476 5 8484
+ 8374 8
+ 8378 18
= 8487 8448
refl 8486
law 8489
subst 8488 8 13 6215 8490
+ 8379 1
+ 8378 25
= 8492 8493
+ 8477 5
+ 8495 1
= 8496 8478
all 8497
spec 23 8374 866
spec 8498 5 8499
spec 8494 1 8500
subst 8472 8486 8473 8491 8501
subst 8472 8473 8376 8485 8502
= 7999 13
= 7998 1
* 5 8015
* 17 8018
= 8507 1
+ 5 8374
spec 5318 8374 5319
* 5 8006
+ 5998 8511
* 17 6640
+ 6001 8513
= 8514 1
+ 5 8511
+ 17 8513
= 8517 25
= 8513 1
* 64 17
spec 6971 17 6972
* 59 17
* 69 112
= 8523 7158
refl 8522
law 8525
subst 8524 59 64 8098 8526
= 1 8523
spec 84 17 8108
subst 8528 8522 8511 8529 8526
subst 8519 8522 8520 8527 8530
subst 8519 8520 8374 8521 8531
refl 8516
law 8533
subst 8518 8511 8374 8532 8534
+ 1 8513
= 8514 8536
refl 8512
law 8538
subst 8537 5998 5 6024 8539
subst 8515 8516 8509 8535 8540
spec 6031 8006 6032
subst 8508 8512 8509 8541 8542
subst 8508 8509 8375 8510 8543
= 7998 70
refl 403
law 8546
subst 8545 402 8015 8249 8547
subst 8505 8506 8375 8544 8548
refl 404
law 8550
subst 8504 403 8375 8549 8551
subst 8469 8470 8376 8503 8552
refl 405
law 8554
subst 8468 404 8376 8553 8555
subst 8373 8377 8008 8467 8556
refl 406
law 8558
subst 8372 405 8008 8557 8559
subst 8002 8354 8291 8371 8560
subst 8002 8291 8009 8353 8561
subst 8002 8009 408 8290 8562
gen 8563
gen 8564
gen 8565
mp 412 7996 8566
intro 8567
* 3660 5
* 1340 1
s 8570
= 8569 8571
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
= 58 364
imp 8579 89
all 8580
spec 3993 193 866
spec 220 1 866
mp 220 8582 8583
= 113 127
imp 8585 89
all 8586
imp 8587 89
imp 635 186
imp 3809 8589
spec 7648 17 7649
spec 8590 112 8591
+ 193 5
= 8593 17
spec 421 5 866
+ 6 17
= 8596 1
+ 51 13
+ 168 5
= 1 8599
= 8599 1
+ 51 17
+ 8602 5
= 8603 1
+ 51 18
= 8605 216
refl 7501
law 8607
subst 8606 8 13 6215 8608
+ 8602 1
+ 51 25
= 8610 8611
spec 8053 5 8054
spec 8612 1 8613
subst 8604 7501 8598 8609 8614
= 8599 13
= 168 1
+ 5 51
spec 5318 51 5319
+ 17 51
= 1 8620
= 8620 1
+ 5 0
s 8623
+ 17 0
s 8625
= 8626 193
add0 5
law 8628
refl 8624
law 8630
subst 8627 8623 5 8629 8631
addS 5 0
law 8633
subst 8622 8624 6 8632 8634
refl 8618
law 8636
subst 8621 8618 6 8635 8637
subst 8617 8618 6166 8619 8638
refl 7
law 8640
subst 8616 6 6166 8639 8641
subst 8601 8051 8598 8615 8642
subst 8600 7 8598 8643 8641
+ 216 5
spec 8053 1 8054
spec 8052 5 8646
= 8596 42
= 6 1
+ 1 51
spec 15 1 866
spec 14 51 8651
= 1 8618
= 8618 1
+ 1 0
s 8655
= 8624 193
add0 1
law 8658
refl 8656
law 8660
subst 8657 8655 1 8659 8661
addS 1 0
law 8663
subst 8654 8656 193 8662 8664
refl 8650
law 8666
subst 8653 8650 193 8665 8667
subst 8649 8650 216 8652 8668
refl 8593
law 8670
subst 8648 193 216 8669 8671
subst 8597 8645 8598 8647 8672
subst 8597 8598 7 8644 8673
subst 8597 7 17 866 8674
mp 8594 8595 8675
intro 8676
mp 423 8592 8677
mp 8588 8678 866
mp 5340 8584 8679
* 4151 5
s 7919
= 8681 8682
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
* 3660 1
* 3659 3659
* 3659 8691
s 8692
= 8690 8693
imp 8694 89
all 8695
= 216 3659
imp 8697 89
all 8698
imp 8699 89
spec 346 380 866
= 216 568
imp 8702 89
all 8703
imp 8704 89
imp 283 8705
imp 5516 8706
spec 290 168 866
spec 8707 364 8708
mp 5512 8709 5547
mp 4040 8710 866
mp 8700 8701 8711
* 563 690
s 8713
* 8714 5
s 7904
= 8715 8716
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
all 8721
imp 8722 89
* 561 17
* 561 4150
* 8724 8725
+ 8726 5
* 4151 8727
= 8728 8682
imp 8729 89
all 8730
imp 8731 89
* 222 5
* 222 3659
* 8733 8734
+ 8735 1
spec 8721 8736 866
* 3660 8736
* 1340 8735
s 8739
= 8738 8740
spec 8730 8735 866
= 8728 1
* 3660 8735
+ 8744 8690
* 4151 8726
+ 8746 8681
= 8747 1
+ 8744 8693
* 4150 4150
* 4150 8750
s 8751
+ 8746 8752
= 8753 1
* 513 8735
s 8755
+ 8744 8756
* 2023 8726
s 8758
+ 8746 8759
= 8760 1
+ 3660 513
* 8762 8735
s 8763
+ 4151 2023
* 8765 8726
s 8766
* 1 8726
s 8768
= 8767 8769
= 1 1397
= 1397 1
+ 222 168
* 8773 512
s 8774
+ 561 222
* 8776 519
s 8777
= 8778 1
+ 3659 513
s 8780
= 1 8765
+ 4151 1
+ 4150 1
s 8784
= 8783 8785
spec 11 3659 866
spec 8786 513 8787
refl 8762
law 8789
subst 8782 8762 8781 8788 8790
= 8778 193
* 8776 1
+ 571 227
= 8793 8794
+ 563 5
* 8796 1
+ 4757 59
= 8797 8798
all 8799
spec 80 222 866
spec 8800 168 8801
spec 8795 512 8802
refl 8775
law 8804
subst 8792 8774 8780 8803 8805
subst 8779 8781 8762 8791 8806
* 1 519
s 8808
= 1397 8809
+ 222 17
s 8811
= 1 8776
addS 222 17
law 8814
refl 8773
law 8816
subst 8813 8773 8812 8815 8817
= 563 193
+ 561 112
= 1 8820
refl 8811
law 8822
subst 8821 8811 127 866 8823
refl 561
law 8825
subst 8819 127 8811 8824 8826
subst 6178 8812 8773 8818 8827
refl 1340
law 8829
subst 8810 561 8773 8828 8830
subst 8772 8775 8762 8807 8831
subst 8771 1340 8762 8832 8830
refl 8764
law 8834
subst 8770 8762 1340 8833 8835
+ 8744 8755
s 8837
+ 8746 8758
s 8839
= 8840 193
= 1 8766
* 8765 1
* 4151 1
* 2023 1
+ 8844 8845
= 8843 8846
+ 8714 5
* 8848 1
* 8714 1
+ 8850 59
= 8849 8851
all 8852
spec 80 3660 866
spec 8853 513 8854
spec 8847 8735 8855
refl 8763
law 8857
subst 8842 8763 8837 8856 8858
refl 8838
law 8860
subst 8841 8837 8763 8859 8861
addS 8744 8755
law 8863
subst 8761 8838 8764 8862 8864
subst 8761 8764 8740 8836 8865
+ 8746 193
= 8753 8867
= 1 8758
= 8758 1
* 168 8733
* 512 8734
* 8871 8872
* 519 8725
* 1 8874
= 8875 8751
* 222 8724
= 1 8877
= 8877 1
* 168 5
* 222 8880
* 222 17
* 561 8882
= 8883 571
refl 8881
law 8885
subst 8884 8880 512 866 8886
+ 8378 6640
+ 6664 8888
+ 5 8889
= 1 8883
= 8883 1
+ 5 6664
* 6809 8893
* 6147 6647
= 8895 1
+ 8893 8888
+ 6647 1
+ 17 8070
= 8898 8899
spec 5905 6664 5906
spec 8900 8888 8901
* 51 8893
* 112 8893
+ 8903 8904
* 51 6647
* 127 6647
+ 8906 8907
= 8908 1
+ 8893 8904
+ 6647 8907
= 8911 8898
= 8907 1
+ 6640 8378
+ 1 6665
= 8038 8915
spec 15 6640 866
spec 8916 8378 8917
* 112 6664
+ 148 8919
* 127 6642
+ 146 8921
= 8922 1
+ 6640 8919
+ 6665 8921
= 8925 8038
= 8921 1
* 5 348
* 17 6635
= 8929 70
refl 8928
law 8931
subst 8930 348 6642 7063 8932
* 6640 17
* 6665 1
* 17 6511
= 8935 8936
spec 8106 112 8107
spec 8937 17 8938
* 148 17
* 146 112
= 8941 7158
refl 8940
law 8943
subst 8942 148 6640 7399 8944
= 1 8941
* 146 1
* 127 70
= 8947 8948
spec 7374 5 7375
spec 8949 17 8950
subst 8946 8940 8919 8951 8944
subst 8927 8940 8934 8945 8952
subst 8927 8934 8928 8939 8953
subst 8927 8928 8378 8933 8954
refl 8924
law 8956
subst 8926 8919 8378 8955 8957
+ 1 8921
= 8922 8959
refl 8920
law 8961
subst 8960 148 6640 7399 8962
subst 8923 8924 8914 8958 8963
* 127 25
+ 146 6511
= 8965 8966
* 364 8
+ 6513 6163
= 8968 8969
all 8970
spec 74 112 866
spec 8971 5 8972
spec 8967 6664 8973
subst 8913 8920 8914 8964 8974
subst 8913 8914 8888 8918 8975
refl 8910
law 8977
subst 8912 8904 8888 8976 8978
+ 1 8907
= 8908 8980
= 8906 1
* 51 6664
+ 758 8983
+ 1236 7445
= 8985 1
+ 5 8983
+ 17 7445
= 8988 25
spec 56 6664 866
refl 8987
law 8991
subst 8989 8983 6664 8990 8992
+ 1 7445
= 8985 8994
refl 8984
law 8996
subst 8995 758 5 7459 8997
subst 8986 8987 8893 8993 8998
spec 7466 6664 7472
subst 8982 8984 8893 8999 9000
refl 8905
law 9002
subst 8981 8903 8893 9001 9003
subst 8909 8910 8897 8979 9004
spec 7567 8893 7568
subst 8896 8905 8897 9005 9006
subst 8896 8897 8890 8902 9007
* 6809 8880
* 6147 8882
= 9010 7565
= 8882 1
* 8602 5
* 6809 17
= 9014 1
+ 758 69
+ 1236 348
= 9017 1
+ 5 69
+ 17 348
= 9020 25
refl 9019
law 9022
subst 9021 69 6664 8279 9023
= 9017 8403
refl 9016
law 9026
subst 9025 758 5 7459 9027
subst 9018 9019 8893 9024 9028
= 7546 7549
spec 6170 17 6171
spec 9030 5 9031
subst 9015 9016 8893 9029 9032
= 8882 8006
= 222 1
spec 3608 51 3609
= 1 7017
= 7017 1
= 7022 193
add0 17
law 9040
refl 8626
law 9042
subst 9039 8625 17 9041 9043
addS 17 0
law 9045
subst 9038 8626 168 9044 9046
refl 8620
law 9048
subst 9037 8620 168 9047 9049
subst 9035 8620 8602 9036 9050
refl 8880
law 9052
subst 9034 168 8602 9051 9053
subst 9012 9013 8893 9033 9054
refl 9009
law 9056
subst 9011 8880 8893 9055 9057
* 1 8882
= 8883 9059
subst 9060 222 6809 7035 8886
subst 8892 9009 8894 9058 9061
subst 8892 8894 8890 9008 9062
subst 8891 8881 8890 9063 8886
+ 5 6640
* 8602 9065
+ 17 6665
* 6809 9067
= 9068 1
+ 6664 8378
+ 9065 9070
+ 6642 8477
+ 9067 9072
= 9073 1
+ 6640 9070
+ 5 9075
+ 6665 9072
+ 17 9077
= 9078 25
= 9077 1
+ 6664 8914
+ 6665 8477
+ 6642 9082
= 9083 8070
refl 9081
law 9085
subst 9084 8914 8888 8918 9086
+ 6665 8070
+ 6642 8038
= 9088 9089
+ 6780 8
+ 6780 1
+ 5 9092
= 9091 9093
all 9094
spec 34 6640 866
spec 9095 6664 9096
spec 9090 8378 9097
subst 9080 9081 8889 9087 9098
refl 9076
law 9100
subst 9079 9075 8889 9099 9101
+ 9067 1
+ 17 8038
= 9103 9104
spec 5905 6640 5906
spec 9105 9070 9106
subst 9074 9076 8890 9102 9107
* 51 9065
* 17 9065
+ 9109 9110
* 51 9067
* 112 9067
+ 9112 9113
= 9114 1
+ 9065 9110
+ 9067 9113
= 9117 9103
= 9113 1
+ 69 8513
* 112 6665
+ 348 9121
= 9122 1
+ 6664 8513
+ 6642 9121
= 9125 8070
= 9121 1
* 6664 112
spec 8144 112 8145
* 348 127
= 9130 6503
refl 8523
law 9132
subst 9131 69 6664 8279 9133
= 1 9130
spec 8421 112 8422
subst 9135 8523 8513 9136 9133
subst 9127 8523 9128 9134 9137
subst 9127 9128 8378 9129 9138
refl 9124
law 9140
subst 9126 8513 8378 9139 9141
+ 1 9121
= 9122 9143
refl 9120
law 9145
subst 9144 69 6664 8279 9146
subst 9123 9124 9070 9142 9147
* 112 25
+ 348 292
= 9149 9150
spec 6868 5 6869
spec 9151 6640 9152
subst 9119 9120 9070 9148 9153
refl 9116
law 9155
subst 9118 9110 9070 9154 9156
+ 1 9113
= 9114 9158
= 9112 1
+ 758 8181
* 51 6665
+ 1236 9162
= 9163 1
+ 5 8181
+ 17 9162
= 9166 25
spec 56 6640 866
refl 9165
law 9169
subst 9167 8181 6640 9168 9170
+ 1 9162
= 9163 9172
refl 9161
law 9174
subst 9173 758 5 7459 9175
subst 9164 9165 9065 9171 9176
spec 7466 6640 7472
subst 9160 9161 9065 9177 9178
refl 9111
law 9180
subst 9159 9109 9065 9179 9181
subst 9115 9116 9071 9157 9182
spec 9030 9065 9031
subst 9069 9111 9071 9183 9184
subst 9069 9071 8890 9108 9185
* 8602 8733
* 6809 8724
= 9188 7546
= 8724 1
* 6809 5
* 6147 17
= 9192 1
+ 758 148
+ 1236 146
= 9195 1
+ 5 148
+ 17 146
= 9198 25
refl 9197
law 9200
subst 9199 148 6640 7399 9201
+ 1 146
= 9195 9203
refl 9194
law 9205
subst 9204 758 5 7459 9206
subst 9196 9197 9065 9202 9207
spec 7567 5 7568
subst 9193 9194 9065 9208 9209
= 8724 8006
refl 8733
law 9212
subst 9211 222 6809 7035 9213
subst 9190 9191 9065 9210 9214
refl 9187
law 9216
subst 9189 8733 9065 9215 9217
* 1 8724
= 8877 9219
refl 8871
law 9221
subst 9220 168 8602 9051 9222
subst 8879 9187 9066 9218 9223
subst 8879 9066 8890 9186 9224
subst 8879 8890 8881 9064 9225
subst 8879 8881 3659 8887 9226
subst 8878 8871 3659 9227 9222
* 4150 1
= 9229 8751
= 1 8874
= 8874 1
* 512 222
* 9233 3659
* 519 561
* 9235 4150
* 1 4150
= 9236 9237
* 519 1
= 9239 8808
spec 66 512 866
spec 9240 222 9241
refl 9234
law 9243
subst 9238 9233 3659 9242 9244
= 1 9236
* 9235 1
* 519 571
= 9247 9248
* 690 5
* 9250 1
* 690 59
= 9251 9252
all 9253
spec 86 512 866
spec 9254 222 9255
spec 9249 3659 9256
subst 9246 9234 8872 9257 9244
subst 9232 9234 8691 9245 9258
refl 8872
law 9260
subst 9231 8872 8691 9259 9261
refl 8692
law 9263
subst 9230 8691 8872 9262 9264
subst 8876 3659 8871 9228 9265
* 8724 1
* 2023 9267
* 8877 9239
= 9268 9269
* 2042 59
* 690 1
* 568 9272
= 9271 9273
all 9274
* 1047 59
* 3281 70
= 9276 9277
all 9278
all 9279
spec 354 168 866
spec 9280 512 9281
spec 9275 8733 9282
spec 9270 8734 9283
subst 8870 8873 8692 9266 9284
refl 8755
law 9286
subst 8869 8755 8692 9285 9287
refl 8749
law 9289
subst 8868 8692 8755 9288 9290
subst 8754 8757 8740 8866 9291
+ 8746 1
= 8747 9293
refl 8745
law 9295
subst 9294 8690 8693 866 9296
subst 8748 8749 8740 9292 9297
+ 8726 1
* 4151 9299
+ 8746 8844
= 9300 9301
* 8714 8
+ 8715 8850
= 9303 9304
all 9305
spec 74 3660 866
spec 9306 8735 9307
spec 9302 1 9308
subst 8743 8745 8740 9298 9309
mp 8741 8742 9310
intro 9311
mp 8732 8737 9312
intro 9313
mp 8723 866 9314
intro 9315
gen 9316
mp 8696 8712 9317
intro 9318
dne 9319
mp 8689 866 9320
intro 9321
gen 9322
mp 8581 8680 9323
intro 9324
dne 9325
mp 8578 866 9326
intro 9327
gen 9328
mp 378 866 9329
intro 9330
dne 9331
intro 9332
intro 9333
intro 9334
intro 9335
gen 9336
gen 9337
gen 9338
gen 9339
mp 401 8568 9340
intro 9341
* 6635 69
= 9343 1
* 112 83
* 112 69
* 127 9346
= 9347 1
* 112 6970
* 146 148
= 1 9350
spec 8949 70 8950
refl 350
law 9353
subst 9351 350 9349 9352 9354
= 9347 6511
= 9346 1
* 17 148
= 1 9358
= 9358 1
= 9358 70
refl 6970
law 9362
subst 9361 70 8006 8130 9363
subst 9360 8511 8374 8532 9364
subst 9359 6970 8374 9365 9363
* 17 64
= 8919 1
* 1 69
= 8928 59
refl 9369
law 9371
subst 9370 69 6664 8279 9372
* 8006 5
spec 8122 5 8123
* 70 5
= 8940 8006
refl 9376
law 9378
subst 9377 70 8006 8130 9379
= 1 8940
spec 8105 5 8135
subst 9381 9376 9367 9382 9379
subst 9368 9376 9374 9380 9383
subst 9368 9374 9369 9375 9384
subst 9368 9369 8374 9373 9385
= 9346 292
refl 83
law 9388
subst 9387 59 64 8098 9389
subst 9357 9367 8374 9386 9390
subst 9357 8374 6970 9366 9391
refl 9345
law 9393
subst 9356 83 6970 9392 9394
subst 9348 9349 350 9355 9395
spec 7373 59 7376
subst 9344 9345 350 9396 9397
gen 9398
gen 9399
gen 9400
gen 9401
mp 355 9342 9402
intro 9403
spec 337 1 866
mp 283 9405 866
* 168 1
* 17 8003
s 9408
= 9407 9409
imp 9410 89
all 9411
imp 9412 89
s 59
* 6 9414
= 9415 341
spec 9411 9414 866
s 64
* 193 9418
* 1 1
* 1 9420
s 9421
= 9419 9422
subst 4299 5 193 866 4301
* 6 5
s 9425
* 2529 9426
= 9427 1
+ 9420 9421
+ 9420 9429
+ 9420 9430
+ 1 9431
+ 1 9432
+ 1 9433
+ 51 9434
+ 51 9435
* 193 193
* 193 9437
s 9438
* 6 6
* 6 9440
s 9441
= 1 9442
= 9442 1
+ 9435 51
+ 339 340
+ 339 9446
+ 339 9447
+ 5 9448
+ 5 9449
+ 5 9450
+ 51 9451
+ 9452 51
= 9453 1
+ 9434 51
+ 51 9455
+ 9451 51
+ 51 9457
= 9458 216
= 9457 1
+ 51 9433
+ 1 9461
spec 7502 9433 7504
+ 9433 51
+ 1 9464
+ 9450 51
+ 5 9466
= 9467 8
= 9466 1
+ 51 9432
+ 1 9470
spec 7502 9432 7504
+ 9432 51
+ 1 9473
+ 9449 51
+ 5 9475
= 9476 8
= 9475 1
+ 51 9431
+ 1 9479
spec 7502 9431 7504
+ 9431 51
+ 1 9482
+ 9448 51
+ 5 9484
= 9485 8
= 9484 1
+ 51 9430
+ 9420 9488
+ 339 216
+ 339 1
+ 51 9491
= 9490 9492
+ 8003 8
+ 8003 1
+ 5 9495
= 9494 9496
all 9497
spec 34 9420 866
spec 9498 51 9499
spec 9493 9430 9500
+ 9430 51
+ 9420 9502
+ 9447 51
+ 339 9504
= 9505 9491
= 9504 1
+ 51 9429
+ 9420 9508
spec 9493 9429 9500
+ 9429 51
+ 9420 9511
+ 9446 51
+ 339 9513
= 9514 9491
= 9513 1
+ 51 9421
+ 9420 9517
spec 9493 9421 9500
+ 9421 51
+ 9420 9520
+ 340 51
+ 339 9522
= 9523 9491
+ 340 1
+ 1 340
= 9525 9526
spec 15 9421 866
spec 9527 51 9528
refl 9521
law 9530
subst 9524 9520 9517 9529 9531
+ 9446 1
+ 339 9525
= 9533 9534
+ 8003 5
+ 9536 1
= 9537 9494
all 9538
spec 23 9420 866
spec 9539 9421 9540
spec 9535 51 9541
subst 9516 9521 9518 9532 9542
subst 9516 9518 9508 9519 9543
refl 9512
law 9545
subst 9515 9511 9508 9544 9546
+ 9447 1
+ 339 9533
= 9548 9549
spec 9539 9429 9540
spec 9550 51 9551
subst 9507 9512 9509 9547 9552
subst 9507 9509 9488 9510 9553
refl 9503
law 9555
subst 9506 9502 9488 9554 9556
+ 9448 1
+ 339 9548
= 9558 9559
spec 9539 9430 9540
spec 9560 51 9561
subst 9487 9503 9489 9557 9562
subst 9487 9489 9479 9501 9563
refl 9483
law 9565
subst 9486 9482 9479 9564 9566
+ 9449 1
+ 5 9558
= 9568 9569
spec 22 9431 5948
spec 9570 51 9571
subst 9478 9483 9480 9567 9572
subst 9478 9480 9470 9481 9573
refl 9474
law 9575
subst 9477 9473 9470 9574 9576
+ 9450 1
+ 5 9568
= 9578 9579
spec 22 9432 5948
spec 9580 51 9581
subst 9469 9474 9471 9577 9582
subst 9469 9471 9461 9472 9583
refl 9465
law 9585
subst 9468 9464 9461 9584 9586
+ 9451 1
+ 5 9578
= 9588 9589
spec 22 9433 5948
spec 9590 51 9591
subst 9460 9465 9462 9587 9592
subst 9460 9462 9435 9463 9593
refl 9456
law 9595
subst 9459 9455 9435 9594 9596
+ 9452 1
+ 51 9588
= 9598 9599
spec 8053 9434 8054
spec 9600 51 9601
subst 9454 9456 9436 9597 9602
s 9435
= 1 9453
+ 9435 0
s 9606
+ 9452 0
s 9608
= 9609 193
add0 9435
law 9611
refl 9607
law 9613
subst 9610 9606 9435 9612 9614
addS 9435 0
law 9616
subst 9454 9607 9604 9615 9617
refl 9445
law 9619
subst 9605 9445 9604 9618 9620
= 9442 193
= 9441 1
+ 1 9420
+ 1 9624
+ 51 9625
* 216 9626
+ 5 339
+ 5 9628
+ 51 9629
* 6166 9630
= 9631 1
+ 1 9430
+ 9626 9633
+ 5 9447
+ 9630 9635
= 9636 1
+ 9625 9633
+ 51 9638
+ 9629 9635
+ 51 9640
= 9641 216
= 9640 1
+ 9624 9633
+ 1 9644
+ 9628 9635
+ 5 9646
= 9647 8
= 9646 1
+ 9420 9633
+ 1 9650
+ 339 9635
+ 5 9652
= 9653 8
+ 339 8
+ 5 9491
= 9655 9656
spec 9498 1 9499
spec 9657 9430 9658
refl 9651
law 9660
subst 9654 9650 9432 9659 9661
+ 9628 1
= 9663 9656
spec 22 9420 5948
spec 9664 9633 9665
subst 9649 9651 9433 9662 9666
refl 9645
law 9668
subst 9648 9644 9433 9667 9669
+ 9629 1
+ 5 9663
= 9671 9672
spec 22 9624 5948
spec 9673 9633 9674
subst 9643 9645 9434 9670 9675
refl 9639
law 9677
subst 9642 9638 9434 9676 9678
+ 9630 1
+ 51 9671
= 9680 9681
spec 8053 9625 8054
spec 9682 9633 9683
subst 9637 9639 9435 9679 9684
* 51 9626
* 1 9626
+ 9686 9687
* 51 9630
* 5 9630
+ 9689 9690
= 9691 1
+ 9626 9687
+ 9630 9690
= 9694 9680
= 9690 1
* 1 9625
+ 52 9697
* 5 9629
+ 5998 9699
= 9700 1
+ 1 9697
+ 5 9699
= 9703 8
= 9699 1
* 1 9624
+ 9420 9706
* 5 9628
+ 339 9708
= 9709 9491
* 5 8
+ 339 59
= 9711 9712
spec 73 1 6052
spec 9713 9420 9714
refl 9707
law 9716
subst 9710 9706 9429 9715 9717
spec 9713 9624 9714
subst 9705 9707 9430 9718 9719
refl 9702
law 9721
subst 9704 9697 9430 9720 9722
+ 1 9699
= 9700 9724
refl 9698
law 9726
subst 9725 52 1 6060 9727
subst 9701 9702 9633 9723 9728
spec 6067 9625 6068
subst 9696 9698 9633 9729 9730
refl 9693
law 9732
subst 9695 9687 9633 9731 9733
+ 1 9690
= 9691 9735
= 9689 1
* 51 9625
+ 8178 9738
* 51 9629
+ 8178 9740
= 9741 1
+ 51 9738
+ 51 9740
= 9744 216
= 9740 1
* 51 9624
+ 55 9747
* 51 9628
+ 758 9749
= 9750 1
+ 1 9747
+ 5 9749
= 9753 8
= 9749 1
* 51 9420
+ 55 9756
* 51 339
+ 758 9758
= 9759 1
+ 1 9756
+ 5 9758
= 9762 8
spec 56 9420 866
refl 9761
law 9765
subst 9763 9756 9420 9764 9766
+ 1 9758
= 9759 9768
refl 9757
law 9770
subst 9769 55 1 6570 9771
subst 9760 9761 9624 9767 9772
spec 7470 1 7471
spec 7469 9420 9774
subst 9755 9757 9624 9773 9775
refl 9752
law 9777
subst 9754 9747 9624 9776 9778
+ 1 9749
= 9750 9780
refl 9748
law 9782
subst 9781 55 1 6570 9783
subst 9751 9752 9625 9779 9784
spec 7469 9624 9774
subst 9746 9748 9625 9785 9786
refl 9743
law 9788
subst 9745 9738 9625 9787 9789
+ 1 9740
= 9741 9791
refl 9739
law 9793
subst 9792 8178 51 8193 9794
subst 9742 9743 9626 9790 9795
spec 8200 9625 8201
subst 9737 9739 9626 9796 9797
refl 9688
law 9799
subst 9736 9686 9626 9798 9800
subst 9692 9693 9634 9734 9801
spec 6170 1 6171
spec 6169 9626 9803
subst 9632 9688 9634 9802 9804
subst 9632 9634 9435 9685 9805
* 216 9437
* 6166 9440
= 9808 6167
= 9440 1
* 216 216
* 6166 6166
= 9812 1
+ 216 9624
spec 8052 9624 8646
* 1 216
+ 8198 9816
* 51 6166
* 5 6166
+ 9818 9819
= 9820 1
+ 216 9816
+ 6166 9819
= 9823 8051
= 9819 1
+ 52 9420
+ 5998 339
+ 1 339
= 9827 9828
refl 9826
law 9830
subst 9829 52 1 6060 9831
spec 6067 1 6068
subst 9825 9826 9624 9832 9833
refl 9822
law 9835
subst 9824 9816 9624 9834 9836
+ 1 9819
= 9820 9838
= 9818 1
+ 8178 758
= 9841 1
+ 51 55
+ 51 758
= 9844 216
refl 9843
law 9846
subst 9845 55 1 6570 9847
+ 1 758
= 9841 9849
refl 8199
law 9851
subst 9850 8178 51 8193 9852
subst 9842 9843 216 9848 9853
spec 8200 1 8201
subst 9840 8199 216 9854 9855
refl 9817
law 9857
subst 9839 8198 216 9856 9858
subst 9821 9822 9814 9837 9859
spec 6169 216 9803
subst 9813 9817 9814 9860 9861
subst 9813 9814 9626 9815 9862
* 216 193
* 6166 6
= 9865 6167
refl 9864
law 9867
subst 9866 193 216 8669 9868
* 1 6
= 9440 9870
refl 9437
law 9872
subst 9871 193 216 8669 9873
subst 9810 9864 9811 9869 9874
subst 9810 9811 9626 9863 9875
refl 9807
law 9877
subst 9809 9437 9626 9876 9878
* 1 9440
= 9441 9880
refl 9438
law 9882
subst 9881 193 216 8669 9883
subst 9623 9807 9627 9879 9884
subst 9623 9627 9435 9806 9885
refl 9439
law 9887
subst 9622 9438 9435 9886 9888
subst 9444 9604 9445 9621 9889
subst 9444 9445 9436 9603 9890
subst 9443 9439 9436 9891 9888
+ 51 216
+ 51 9624
* 9893 9894
+ 51 6166
+ 51 9628
* 9896 9897
= 9898 1
+ 1 9633
+ 51 9900
+ 9894 9901
+ 5 9635
+ 51 9903
+ 9897 9904
= 9905 1
+ 9624 9901
+ 51 9907
+ 9628 9904
+ 51 9909
= 9910 216
= 9909 1
+ 9420 9901
+ 1 9913
+ 339 9904
+ 5 9915
= 9916 8
= 9915 1
+ 9420 9900
+ 51 9919
+ 339 9903
+ 51 9921
= 9922 216
= 9921 1
spec 9657 9633 9658
subst 9924 9651 9433 9662 9925
refl 9920
law 9927
subst 9923 9919 9433 9926 9928
spec 9493 9900 9500
subst 9918 9920 9461 9929 9930
refl 9914
law 9932
subst 9917 9913 9461 9931 9933
spec 9664 9901 9665
subst 9912 9914 9462 9934 9935
subst 9912 9462 9435 9463 9936
refl 9908
law 9938
subst 9911 9907 9435 9937 9939
+ 9897 1
+ 51 9663
= 9941 9942
spec 8053 9624 8054
spec 9943 9901 9944
subst 9906 9908 9436 9940 9945
* 51 9894
* 216 9894
+ 9947 9948
* 51 9897
* 6166 9897
+ 9950 9951
= 9952 1
+ 9894 9948
+ 9897 9951
= 9955 9941
= 9951 1
+ 1 9429
+ 9894 9958
+ 5 9446
+ 9897 9960
= 9961 1
+ 9624 9958
+ 51 9963
+ 9628 9960
+ 51 9965
= 9966 216
= 9965 1
+ 9420 9958
+ 1 9969
+ 339 9960
+ 5 9971
= 9972 8
spec 9657 9429 9658
refl 9970
law 9975
subst 9973 9969 9633 9974 9976
spec 9664 9958 9665
subst 9968 9970 9900 9977 9978
refl 9964
law 9980
subst 9967 9963 9900 9979 9981
spec 9943 9958 9944
subst 9962 9964 9901 9982 9983
* 1 9894
+ 9947 9985
* 5 9897
+ 9950 9987
= 9988 1
+ 9894 9985
+ 9897 9987
= 9991 9941
= 9987 1
+ 52 9706
+ 5998 9708
= 9995 1
+ 1 9706
+ 5 9708
= 9998 8
refl 9997
law 10000
subst 9999 9706 9429 9715 10001
+ 1 9708
= 9995 10003
refl 9994
law 10005
subst 10004 52 1 6060 10006
subst 9996 9997 9958 10002 10007
spec 6067 9624 6068
subst 9993 9994 9958 10008 10009
refl 9990
law 10011
subst 9992 9985 9958 10010 10012
+ 1 9987
= 9988 10014
= 9950 1
+ 8178 9747
+ 8178 9749
= 10018 1
+ 51 9747
+ 51 9749
= 10021 216
refl 10020
law 10023
subst 10022 9747 9624 9776 10024
= 10018 9780
refl 10017
law 10027
subst 10026 8178 51 8193 10028
subst 10019 10020 9894 10025 10029
spec 8200 9624 8201
subst 10016 10017 9894 10030 10031
refl 9986
law 10033
subst 10015 9947 9894 10032 10034
subst 9989 9990 9959 10013 10035
spec 6169 9894 9803
subst 9957 9986 9959 10036 10037
subst 9957 9959 9901 9984 10038
refl 9954
law 10040
subst 9956 9948 9901 10039 10041
+ 1 9951
= 9952 10043
refl 9949
law 10045
subst 10044 9947 9894 10032 10046
subst 9953 9954 9902 10042 10047
* 9896 1
+ 55 6167
= 10049 10050
spec 6170 216 6171
spec 10051 9894 10052
subst 9899 9949 9902 10048 10053
subst 9899 9902 9436 9946 10054
* 193 1
s 10056
* 9893 10057
* 9896 9426
= 10059 10049
= 9426 1
+ 9624 51
+ 9628 51
= 10063 1
+ 51 9420
+ 1 10065
spec 7502 9420 7504
+ 9420 51
+ 1 10068
+ 339 51
+ 5 10070
= 10071 8
= 9491 9828
spec 15 9420 866
spec 10073 51 10074
refl 10069
law 10076
subst 10072 10068 10065 10075 10077
spec 9664 51 9665
subst 10064 10069 10066 10078 10079
subst 10064 10066 9894 10067 10080
s 9624
= 1 10063
+ 9624 0
s 10084
+ 9628 0
s 10086
= 10087 193
add0 9624
law 10089
refl 10085
law 10091
subst 10088 10084 9624 10090 10092
addS 9624 0
law 10094
subst 10064 10085 10082 10093 10095
refl 10062
law 10097
subst 10083 10062 10082 10096 10098
= 9426 193
= 9425 1
* 216 1
* 6166 5
= 10103 1
+ 55 9420
+ 758 339
= 10106 9828
refl 10105
law 10108
subst 10107 55 1 6570 10109
spec 6169 1 9803
subst 10104 10105 9624 10110 10111
= 9425 64
refl 10056
law 10114
subst 10113 193 216 8669 10115
subst 10101 10102 9624 10112 10116
refl 10057
law 10118
subst 10100 10056 9624 10117 10119
subst 10061 10082 10062 10099 10120
subst 10061 10062 9894 10081 10121
refl 10058
law 10123
subst 10060 10057 9894 10122 10124
* 1 9426
= 9427 10126
s 193
= 2529 1
+ 216 51
+ 6166 51
= 10131 1
+ 51 8650
+ 51 8618
= 10134 216
refl 10133
law 10136
subst 10135 8650 216 8652 10137
spec 8052 51 8646
subst 10132 10133 9893 10138 10139
s 216
= 1 10131
+ 216 0
s 10143
+ 6166 0
s 10145
= 10146 193
add0 216
law 10148
refl 10144
law 10150
subst 10147 10143 216 10149 10151
addS 216 0
law 10153
subst 10132 10144 10141 10152 10154
refl 10130
law 10156
subst 10142 10130 10141 10155 10157
= 2529 193
refl 10128
law 10160
subst 10159 193 216 8669 10161
subst 10129 10141 10130 10158 10162
subst 10129 10130 9893 10140 10163
* 10128 10057
refl 10165
law 10166
subst 10127 10128 9893 10164 10167
subst 9428 10058 9895 10125 10168
subst 9428 9895 9436 10055 10169
subst 9428 9436 9439 9892 10170
subst 9423 193 5 9424 10171
mp 9416 9417 10172
intro 10173
mp 9413 866 10174
intro 10175
gen 10176
mp 196 9406 10177
intro 10178
dne 10179
intro 10180
gen 10181
mp 347 9404 10182
intro 10183
spec 198 1 866
= 0 1
imp 10186 89
imp 283 10187
spec 189 0 866
spec 10188 1 10189
mp 283 10190 866
subst 4761 1 0 866 4883
mp 10186 10191 10192
intro 10193
mp 192 10185 10194
intro 10195
gen 10196
mp 338 10184 10197
intro 10198
= 8 222
imp 10200 89
all 10201
imp 10202 89
imp 10203 322
imp 283 10204
all 10205
imp 10206 326
imp 10207 89
imp 10208 89
imp 283 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
imp 334 10214
all 10215
= 8 0
imp 10217 89
all 10218
imp 10219 89
imp 10220 322
imp 283 10221
all 10222
imp 10223 200
imp 10224 89
imp 10225 89
imp 283 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
ind 334
= 59 168
imp 10233 89
all 10234
imp 10235 89
imp 10220 10236
imp 283 10237
all 10238
imp 102 89
imp 10239 10240
imp 10241 89
imp 10242 89
imp 220 10243
imp 10244 89
spec 10229 193 866
mp 220 866 8583
= 216 0
imp 10248 89
all 10249
imp 10250 89
spec 181 0 866
imp 108 283
imp 279 10253
all 10254
spec 125 51 866
spec 10255 1 10256
spec 10254 0 10257
mp 283 10258 866
mp 10220 10259 866
mp 10251 10252 10260
intro 10261
dne 10262
intro 10263
intro 10264
gen 10265
mp 10239 866 10266
mp 102 10267 4542
intro 10268
mp 10242 10247 10269
intro 10270
mp 10245 10246 10271
intro 10272
mp 10231 10232 10273
= 8 561
imp 10275 89
all 10276
imp 10277 89
imp 10278 322
imp 283 10279
all 10280
imp 635 89
imp 10281 10282
imp 10283 89
imp 10284 89
imp 283 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
* 5 168
= 216 10291
imp 10292 89
all 10293
imp 10294 89
* 17 222
= 59 10296
imp 10297 89
all 10298
imp 10299 89
imp 10203 10300
imp 283 10301
all 10302
= 113 10291
imp 10304 89
all 10305
imp 10306 89
imp 10307 89
imp 10303 10308
imp 10309 89
imp 10310 89
imp 10295 10311
imp 10312 89
spec 10288 9870 866
= 216 168
imp 10315 89
all 10316
imp 10317 89
spec 290 1 866
spec 289 6 10319
mp 283 10320 866
spec 220 5 866
mp 10318 10321 10322
mp 10295 866 10323
= 1 168
imp 10325 89
= 70 112
imp 10327 89
all 10328
imp 10329 89
= 70 148
imp 10331 89
all 10332
imp 10333 89
imp 10330 10334
spec 303 1 866
spec 302 5 10336
spec 10335 168 10337
imp 363 416
imp 283 10339
spec 10340 1 866
mp 283 10341 866
spec 305 17 7885
spec 209 168 5292
mp 10203 10344 866
mp 10326 10345 866
mp 226 10343 10346
mp 318 10342 10347
mp 322 10338 10348
mp 10300 866 10349
intro 10350
= 64 10291
spec 10298 5 866
= 8006 10296
subst 4761 1 168 866 4883
* 1 222
= 227 10356
spec 66 168 866
spec 10357 5 10358
subst 10354 168 1 10355 10359
mp 10352 10353 10360
intro 10361
mp 10300 866 10362
intro 10363
mp 10326 10351 10364
intro 10365
dne 10366
intro 10367
intro 10368
gen 10369
mp 10303 866 10370
= 8 10291
imp 10372 89
all 10373
imp 10374 89
spec 3601 1 3602
spec 5457 9870 10376
mp 121 10377 866
spec 313 1 866
spec 312 6 10379
mp 10318 10380 10322
mp 10375 10378 10381
mp 10307 10371 10382
intro 10383
mp 10310 10324 10384
intro 10385
mp 10313 10314 10386
intro 10387
intro 10388
mp 121 866 866
intro 10390
intro 10391
mp 327 866 10392
intro 10393
dne 10394
mp 121 10389 10395
intro 10396
mp 325 866 866
intro 10398
intro 10399
mp 327 866 10400
intro 10401
dne 10402
mp 325 10397 10403
intro 10404
mp 328 866 866
intro 10406
intro 10407
mp 330 866 10408
intro 10409
dne 10410
mp 328 10405 10411
intro 10412
mp 330 866 3787
intro 10414
dne 10415
mp 283 10413 10416
intro 10417
mp 331 10418 866
mp 10290 866 10419
intro 10420
gen 10421
mp 333 866 10422
intro 10423
dne 10424
intro 10425
gen 10426
mp 10216 10274 10427
gen 10428
mp 336 10199 10429
intro 10430
+ 6001 1
= 10432 69
imp 10433 89
all 10434
imp 10435 89
= 25 6001
imp 10437 89
all 10438
imp 10439 89
= 113 6854
imp 10441 89
all 10442
imp 10443 89
+ 6854 1
= 10445 5
imp 10446 89
all 10447
imp 10448 89
imp 10449 121
imp 10444 10450
spec 5458 5998 5459
spec 10451 59 10452
= 5 5998
spec 5299 5998 5300
= 1 6001
refl 5998
law 10457
subst 10456 5998 5 6024 10458
mp 10454 10455 10459
mp 10440 10453 10460
= 10445 148
imp 10462 89
all 10463
imp 10464 89
imp 283 10465
imp 7693 10466
= 147 6865
imp 10468 89
all 10469
imp 10470 89
imp 108 10471
imp 5508 10472
all 10473
= 3318 112
imp 10475 89
all 10476
imp 10477 89
* 364 17
+ 10479 1
= 10480 148
imp 10481 89
all 10482
imp 10483 89
imp 108 10484
imp 10478 10485
all 10486
all 10487
spec 157 5 866
spec 10488 5 10489
spec 10474 51 10490
spec 10467 1 10491
mp 3822 10492 3824
mp 283 10493 866
mp 10436 10461 10494
intro 10495
gen 10496
gen 10497
mp 314 10431 10498
intro 10499
+ 8620 1
= 10501 8618
imp 10502 89
all 10503
imp 10504 89
= 6732 18
imp 10506 89
all 10507
imp 10508 89
imp 10509 5455
all 10510
spec 166 5 866
spec 10511 1 10512
spec 164 51 10513
= 169 8618
imp 10515 89
all 10516
imp 10517 89
= 10501 168
imp 10519 89
all 10520
imp 10521 89
+ 7017 1
= 10523 222
imp 10524 89
all 10525
imp 10526 89
= 10523 5
imp 10528 89
all 10529
imp 10530 89
imp 3887 10531
imp 10527 10532
+ 6179 1
= 10534 17
imp 10535 89
all 10536
imp 10537 89
= 10534 5
imp 10539 89
all 10540
imp 10541 89
imp 108 10542
imp 10538 10543
all 10544
spec 125 8618 866
spec 10545 6 10546
spec 10533 8650 10547
= 8618 6
imp 8622 10531
spec 110 8618 866
spec 10550 6 10551
refl 6
law 10553
subst 10325 6 6166 8639 10554
subst 8622 6166 6 10555 8619
mp 10549 10552 10556
mp 10522 10548 10557
= 7 8618
imp 10559 89
all 10560
imp 10561 89
= 665 168
imp 10563 89
all 10564
imp 10565 89
imp 186 3887
imp 10566 10567
spec 3896 193 3897
spec 10568 8650 10569
mp 173 10570 866
= 193 8650
imp 8649 186
spec 110 193 866
spec 10573 8650 10574
subst 8653 8650 216 8652 8667
subst 8649 216 8650 10576 8669
mp 10572 10575 10577
mp 10562 10571 10578
mp 10518 10558 10579
mp 10505 10514 10580
intro 10581
gen 10582
gen 10583
mp 307 10500 10584
intro 10585
= 6511 348
imp 10587 89
all 10588
imp 10589 89
* 112 64
= 10591 69
spec 10588 64 866
* 127 6664
= 10594 1
* 292 5
* 6865 17
= 10597 8006
refl 10596
law 10599
subst 10598 292 17 866 10600
= 1 10597
spec 7374 1 7375
spec 6900 5 10603
subst 10602 10596 10591 10604 10600
subst 10595 10596 69 10601 10605
mp 10592 10593 10606
intro 10607
mp 10590 866 10608
intro 10609
gen 10610
mp 295 866 10611
intro 10612
dne 10613
intro 10614
gen 10615
gen 10616
gen 10617
mp 304 10586 10618
intro 10619
+ 8178 1
= 10621 69
imp 10622 89
all 10623
imp 10624 89
= 216 8178
imp 10626 89
all 10627
imp 10628 89
= 10621 5
imp 10630 89
all 10631
imp 10632 89
imp 10633 283
imp 10629 10634
spec 10255 8178 10256
spec 10635 59 10636
= 51 8178
= 51 1
imp 10639 283
spec 110 51 866
spec 10640 8178 10641
= 1 8178
refl 8178
law 10644
subst 10643 8178 51 8193 10645
mp 10638 10642 10646
mp 10629 10637 10647
= 10621 148
imp 10649 89
all 10650
imp 10651 89
imp 283 10652
imp 493 10653
= 5527 6865
imp 10655 89
all 10656
imp 10657 89
imp 108 10658
imp 359 10659
all 10660
spec 5542 5 5543
spec 10661 51 10662
spec 10654 1 10663
mp 279 10664 866
mp 283 10665 866
mp 10625 10648 10666
intro 10667
intro 10668
gen 10669
gen 10670
mp 291 10620 10671
intro 10672
imp 255 89
all 10674
= 4560 17
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
imp 616 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
* 193 5
spec 239 10686 866
spec 10685 17 10687
imp 624 89
all 10689
imp 10690 89
spec 10689 1 866
imp 4567 624
* 381 1
+ 10694 5
= 10695 512
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
imp 3460 10700
imp 10701 89
imp 10702 3862
all 10703
= 248 519
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
imp 246 10709
imp 10710 89
= 519 257
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
imp 246 10716
imp 10717 89
imp 10711 10718
all 10719
all 10720
spec 268 112 866
spec 10721 17 10722
spec 10704 5 10723
spec 10693 1 10724
mp 255 10725 866
mp 264 10692 10726
intro 10727
mp 10691 866 10728
intro 10729
gen 10730
mp 10675 10688 10731
intro 10732
dne 10733
gen 10734
gen 10735
gen 10736
mp 275 10673 10737
intro 10738
mp 254 866 4694
intro 10740
dne 10741
mp 246 866 10742
mp 252 866 866
intro 10744
intro 10745
mp 254 866 10746
intro 10747
dne 10748
spec 464 1 866
= 364 1
= 1 4707
subst 10752 248 127 866 4718
subst 10751 248 257 4719 10753
mp 258 10750 10754
intro 10755
mp 466 866 10756
intro 10757
gen 10758
mp 251 10749 10759
intro 10760
dne 10761
mp 261 10743 10762
intro 10763
intro 10764
gen 10765
gen 10766
gen 10767
gen 10768
mp 269 10739 10769
intro 10770
= 228 168
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
imp 226 10776
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
imp 238 10781
all 10782
= 7 168
imp 10784 89
all 10785
imp 10786 89
+ 9407 5
= 10788 0
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
imp 10787 10793
imp 10794 89
imp 10795 89
all 10796
imp 10797 89
ind 238
+ 58 0
= 10800 0
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
imp 220 10805
imp 10806 89
spec 10796 0 866
* 193 0
+ 10809 0
= 10810 0
spec 10802 0 866
* 6 0
+ 10813 0
= 10814 1
mul0 193
law 10816
add0 10809
law 10818
subst 10815 10809 0 10817 10819
mp 10811 10812 10820
intro 10821
mp 10804 10247 10822
intro 10823
mp 10807 10808 10824
intro 10825
mp 10798 10799 10826
+ 571 5
= 10828 222
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
imp 7671 10833
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
mp 232 866 866
intro 10839
intro 10840
mp 234 866 10841
intro 10842
dne 10843
+ 4757 5
= 10845 561
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
imp 7762 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
= 6 222
imp 10856 89
+ 1534 1
= 10858 561
imp 10859 89
all 10860
imp 10861 89
+ 571 168
= 10863 222
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
imp 10862 10868
imp 10869 89
spec 10853 6 866
imp 8617 89
= 791 5
imp 10873 89
all 10874
imp 10875 89
imp 10872 10876
imp 3887 10877
spec 210 6 866
spec 10878 222 10879
mp 3830 10880 866
mp 10857 10881 866
mp 10862 866 10882
+ 227 6
= 10884 168
spec 10865 1 866
+ 568 168
= 10887 1
s 228
s 4741
= 10890 193
refl 10889
law 10892
subst 10891 228 17 866 10893
addS 227 5
law 10895
subst 10888 10889 168 10894 10896
mp 10885 10886 10897
intro 10898
mp 10867 10883 10899
intro 10900
mp 10870 10871 10901
intro 10902
mp 10855 866 10903
intro 10904
+ 571 0
= 10906 222
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
imp 5516 10911
imp 10912 89
spec 10853 0 866
spec 220 112 866
mp 5516 866 10915
* 222 193
+ 10917 0
= 10918 168
spec 10908 193 866
+ 5185 0
= 10921 1
+ 227 222
= 5029 1
+ 64 1
+ 64 168
= 10925 10926
= 1 561
subst 10325 6 222 866 10554
refl 222
law 10930
subst 10928 222 6 10929 10931
+ 58 6
refl 10933
law 10934
subst 10927 6 222 10932 10935
subst 10924 10884 168 10897 10936
mulS 222 1
law 10938
add0 10917
law 10940
subst 10922 10917 10923 10939 10941
subst 10922 10923 168 10937 10942
mp 10919 10920 10943
intro 10944
mp 10910 10916 10945
intro 10946
mp 10913 10914 10947
intro 10948
mp 10855 866 10949
intro 10950
mp 10857 10905 10951
intro 10952
dne 10953
mp 10855 866 10954
intro 10955
gen 10956
mp 231 10844 10957
intro 10958
dne 10959
intro 10960
mp 234 866 4918
intro 10962
dne 10963
mp 226 10961 10964
mp 10838 866 10965
intro 10966
gen 10967
mp 237 866 10968
intro 10969
dne 10970
intro 10971
gen 10972
mp 10783 10827 10973
gen 10974
mp 240 10771 10975
intro 10976
imp 97 220
spec 175 0 866
spec 10978 1 10979
mp 97 10980 7653
gen 10981
mp 221 10977 10982
intro 10983
spec 3896 1 3897
spec 7647 5 10985
spec 4268 1 4269
mp 108 10987 866
mp 187 10988 866
mp 186 10986 10989
mp 204 10990 866
mp 3878 3879 10991
intro 10992
dne 10993
intro 10994
intro 10995
gen 10996
gen 10997
mp 215 10984 10998
intro 10999
mp 192 10185 866
= 562 112
imp 11002 89
all 11003
imp 11004 89
spec 11003 1 866
+ 561 5
= 11007 1
= 1 133
refl 135
law 11010
subst 11009 135 17 866 11011
subst 2546 17 135 11012 2548
= 11007 128
+ 51 1606
+ 112 193
+ 127 6
= 1 11017
= 11017 1
+ 112 216
+ 127 6166
= 11021 1
+ 51 113
+ 51 3400
= 11024 216
spec 6404 1 6405
refl 11023
law 11027
subst 11025 113 1606 11026 11028
+ 127 216
+ 51 128
= 11030 11031
spec 6416 51 6417
spec 11032 1 11033
subst 11022 11023 11015 11029 11034
= 11017 128
refl 11016
law 11037
subst 11036 193 216 8669 11038
subst 11019 11020 11015 11035 11039
subst 11018 11016 11015 11040 11038
+ 6809 1
+ 6147 5
= 11043 1
+ 6147 1
= 11045 11031
spec 8053 112 8054
spec 11046 1 11047
subst 11044 11023 11015 11029 11048
= 11007 13
refl 665
law 11051
subst 11050 222 6809 7035 11052
subst 11008 11042 11015 11049 11053
subst 11008 11015 11016 11041 11054
subst 11014 193 5 9424 11055
subst 11008 135 17 11013 11056
mp 7642 11006 11057
intro 11058
mp 11005 866 11059
intro 11060
gen 11061
mp 196 11001 11062
intro 11063
dne 11064
mp 7645 866 11065
intro 11066
= 112 113
= 1 7021
refl 8625
law 11070
subst 11069 8625 17 9041 11071
subst 11068 0 1 10192 11072
subst 2498 25 5 866 11073
mp 37 866 11074
intro 11075
dne 11076
mp 7645 866 11077
intro 11078
mp 192 11067 11079
intro 11080
dne 11081
mp 7645 866 11082
intro 11083
gen 11084
mp 107 866 11085
intro 11086
dne 11087
intro 11088
intro 11089
gen 11090
gen 11091
mp 211 11000 11092
intro 11093
imp 186 89
= 8 168
imp 11096 89
all 11097
imp 11098 89
imp 11095 11099
all 11100
imp 206 11101
all 11102
imp 97 89
imp 11104 10220
all 11105
ind 206
mp 97 866 7653
intro 11108
dne 11109
intro 11110
gen 11111
mp 11106 11107 11112
= 25 222
imp 11114 89
all 11115
imp 11116 89
spec 175 1 866
spec 174 17 11118
imp 10282 363
spec 11120 1 866
imp 635 2511
spec 175 17 866
spec 11122 1 11123
mp 121 11124 866
subst 2429 193 5 9424 11125
mp 7645 866 11126
intro 11127
mp 326 11121 11128
mp 318 11119 11129
subst 10278 193 5 9424 11130
mp 11117 866 11131
intro 11132
gen 11133
mp 196 11001 11134
intro 11135
dne 11136
mp 11099 866 11137
intro 11138
spec 97 6 866
subst 10203 0 1 10192 11140
mp 11099 866 11141
intro 11142
mp 192 11139 11143
intro 11144
dne 11145
intro 11146
gen 11147
intro 11148
gen 11149
mp 11103 11113 11150
mp 207 11094 11151
intro 11152
= 193 0
imp 11154 89
= 6 193
imp 11156 89
all 11157
imp 11158 89
imp 11155 11159
imp 198 11160
all 11161
= 0 0
imp 11163 89
= 0 193
imp 11165 89
all 11166
imp 11167 89
imp 11164 11168
ind 198
refl 0
law 11171
mp 11163 866 11172
intro 11173
dne 11174
intro 11175
mp 11169 11170 11176
= 193 193
spec 11157 1 866
refl 193
law 11180
mp 11178 11179 11181
intro 11182
intro 11183
intro 11184
gen 11185
mp 11162 11177 11186
mp 199 11153 11187
intro 11188
mp 186 10986 866
spec 110 1 866
spec 109 5 11191
subst 4299 5 1 866 4301
mp 4761 11192 11193
mp 204 11190 11194
mp 3878 3879 11195
intro 11196
intro 11197
gen 11198
gen 11199
mp 190 11189 11200
intro 11201
nz 1
law 11203
+ 5 193
= 11205 8623
+ 1 6
= 11207 8655
= 6 0
imp 11208 11209
+ 1 168
= 11211 13
= 168 5
imp 11212 11213
all 11214
spec 46 193 866
spec 11215 0 11216
spec 11210 5 11217
+ 17 6
= 11219 1
= 1 8625
refl 8623
law 11222
subst 11221 8623 5 8629 11223
subst 8601 5 8623 11224 866
+ 17 6166
= 11226 1
+ 17 216
= 11228 8611
spec 6257 51 6258
spec 11229 1 11230
subst 11227 7501 8598 8609 11231
= 11219 25
refl 11205
law 11234
subst 11233 193 216 8669 11235
subst 11220 7500 8598 11232 11236
subst 11220 8598 7 8644 11237
subst 11220 7 8623 11225 11238
mp 11206 11218 11239
mp 11154 11204 11240
mp 89 866 11241
intro 11242
gen 11243
mp 179 866 11244
intro 11245
dne 11246
intro 11247
gen 11248
mp 182 11202 11249
intro 11250
spec 10564 1 866
+ 222 5
= 11253 193
= 1 135
refl 25
law 11256
subst 11255 25 5 866 11257
subst 4299 5 25 11258 4301
= 11253 1
+ 51 42
s 25
= 1 1369
= 1369 1
+ 42 51
+ 5 112
+ 11266 51
= 11267 1
+ 1 8602
spec 7502 17 7504
+ 1 8620
+ 5 7017
= 11272 8
refl 11271
law 11274
subst 11273 8620 8602 9036 11275
+ 11266 1
= 11277 6255
spec 22 17 5948
spec 11278 51 11279
subst 11268 11271 11269 11276 11280
subst 11268 11269 11261 11270 11281
s 42
= 1 11267
+ 42 0
s 11285
+ 11266 0
s 11287
= 11288 193
add0 42
law 11290
refl 11286
law 11292
subst 11289 11285 42 11291 11293
addS 42 0
law 11295
subst 11268 11286 11283 11294 11296
refl 11265
law 11298
subst 11284 11265 11283 11297 11299
= 1369 193
spec 3608 1 3609
refl 11262
law 11303
subst 11301 25 42 11302 11304
subst 11264 11283 11265 11300 11305
subst 11264 11265 11261 11282 11306
subst 11263 11262 11261 11307 11304
+ 6809 5
= 11309 1
+ 51 135
= 11311 216
refl 8611
law 11313
subst 11312 25 42 11302 11314
= 11042 11023
spec 8053 17 8054
spec 11316 1 11317
subst 11310 8611 11261 11315 11318
= 11253 13
refl 169
law 11321
subst 11320 168 8602 9051 11322
subst 11260 8610 11261 11319 11323
subst 11260 11261 11262 11308 11324
subst 11254 25 5 11259 11325
mp 170 11252 11326
intro 11327
mp 10566 866 11328
intro 11329
gen 11330
mp 107 866 11331
intro 11332
dne 11333
intro 11334
gen 11335
gen 11336
mp 176 11251 11337
intro 11338
spec 130 1 866
+ 113 5
= 11341 18
= 6732 113
= 3400 112
imp 11343 11344
= 3251 8
= 3250 5
imp 11346 11347
all 11348
spec 40 113 866
spec 11349 17 11350
spec 11345 5 11351
+ 3400 17
= 11353 1
+ 1 11266
+ 133 5
= 1 11356
= 11356 1
+ 17 127
+ 11359 5
= 11360 1
+ 5 1606
spec 32 112 6273
+ 17 3400
= 11364 25
refl 6255
law 11366
subst 11365 113 1606 11026 11367
+ 11359 1
+ 17 128
= 11369 11370
spec 5905 112 5906
spec 11371 1 11372
subst 11361 6255 11362 11368 11373
subst 11361 11362 11355 11363 11374
= 11356 13
spec 6404 5 6405
refl 159
law 11378
subst 11376 135 11266 11377 11379
subst 11358 11277 11355 11375 11380
subst 11357 159 11355 11381 11379
+ 1606 5
+ 5 127
+ 11384 17
= 11385 1
+ 1 135
+ 5 133
= 11388 8
refl 11387
law 11390
subst 11389 135 11266 11377 11391
+ 11384 1
= 11393 6425
spec 22 112 5948
spec 11394 5 11395
subst 11386 11387 11355 11392 11396
= 11353 42
refl 11341
law 11399
subst 11398 113 1606 11026 11400
subst 11354 11383 11355 11397 11401
subst 11354 11355 159 11382 11402
subst 11354 159 18 866 11403
mp 11342 11352 11404
mp 114 11340 11405
intro 11406
mp 132 866 11407
intro 11408
gen 11409
mp 162 866 11410
intro 11411
dne 11412
intro 11413
gen 11414
gen 11415
gen 11416
mp 167 11339 11417
intro 11418
* 364 112
+ 11420 1
= 11421 146
imp 11422 89
all 11423
imp 11424 89
* 512 127
+ 11426 1
= 11427 11420
imp 11428 89
all 11429
imp 11430 89
+ 6640 6511
+ 11420 11432
= 11433 146
spec 11429 11432 866
+ 6665 64
+ 11426 11436
= 11437 7158
= 1 5788
refl 475
law 11440
subst 11439 475 127 866 11441
subst 4709 127 475 11442 4711
* 5788 5
+ 6665 11444
+ 11426 11445
* 5788 1
= 11446 11447
= 1 3400
refl 113
law 11450
subst 11449 113 17 866 11451
subst 2546 17 113 11452 2548
= 11446 1
+ 6640 6780
+ 5829 11455
+ 64 11456
* 475 113
* 5788 3400
= 1 11459
= 11459 1
+ 5 364
* 11462 1606
+ 17 512
* 11464 11384
= 11465 1
+ 64 6640
+ 5829 6780
+ 11467 11468
+ 6664 6665
* 127 512
+ 5848 11471
+ 11470 11472
= 11473 1
+ 6640 11468
+ 64 11475
+ 6665 11472
+ 6664 11477
= 11478 6683
+ 6665 5875
+ 5848 8038
= 11480 11481
spec 9095 5829 9096
spec 11482 6780 11483
refl 11476
law 11485
subst 11479 11475 11456 11484 11486
+ 11470 1
+ 6664 8038
= 11488 11489
spec 6800 6640 6801
spec 11490 11468 11491
subst 11474 11476 11457 11487 11492
* 5 1606
* 364 1606
+ 11494 11495
* 17 11384
* 512 11384
+ 11497 11498
= 11499 1
+ 11467 11495
+ 11470 11498
= 11502 11488
= 11498 1
+ 6163 11420
+ 6484 11426
= 11506 1
+ 5829 11420
+ 5848 11426
= 11509 5875
spec 6491 112 6492
refl 11508
law 11512
subst 11510 11420 6780 11511 11513
+ 1 11426
= 11506 11515
refl 11505
law 11517
subst 11516 6163 5829 6493 11518
subst 11507 11508 11468 11514 11519
* 512 8
+ 6484 6490
= 11521 11522
* 519 8
* 519 5
+ 11525 9239
= 11524 11526
all 11527
spec 74 364 866
spec 11528 1 11529
spec 11523 112 11530
subst 11504 11505 11468 11520 11531
refl 11501
law 11533
subst 11503 11495 11468 11532 11534
+ 1 11498
= 11499 11536
= 11497 1
+ 59 6640
+ 69 6665
= 11540 8915
refl 11539
law 11542
subst 11541 59 64 8098 11543
spec 6015 1 6016
spec 72 112 11545
subst 11538 11539 11467 11544 11546
refl 11496
law 11548
subst 11537 11494 11467 11547 11549
subst 11500 11501 11469 11535 11550
* 11464 1
+ 70 6490
= 11552 11553
* 135 1
+ 292 59
= 11555 11556
all 11557
spec 80 5 866
spec 11558 364 11559
spec 11554 1606 11560
subst 11466 11496 11469 11551 11561
subst 11466 11469 11457 11493 11562
* 11462 113
* 11464 3400
= 11565 11552
refl 11564
law 11567
subst 11566 113 1606 11026 11568
* 1 3400
= 11459 11570
spec 6109 5 6110
refl 11458
law 11573
subst 11571 475 11462 11572 11574
subst 11461 11564 11463 11569 11575
subst 11461 11463 11457 11563 11576
subst 11460 11458 11457 11577 11574
+ 5829 6640
+ 64 11579
+ 6780 11580
+ 5848 6665
+ 6664 11582
+ 11471 11583
= 11584 1
+ 6780 11579
+ 64 11586
+ 11471 11582
+ 6664 11588
= 11589 6683
= 11588 1
+ 6780 6640
+ 5829 11592
+ 11471 6665
+ 5848 11594
= 11595 5875
+ 11471 1
+ 1 11471
= 11597 11598
spec 15 6780 866
spec 11599 6640 11600
refl 11593
law 11602
subst 11596 11592 11455 11601 11603
+ 11471 5875
+ 5848 11597
= 11605 11606
* 364 519
+ 11608 8
+ 11608 1
+ 5 11610
= 11609 11611
all 11612
spec 34 6780 866
spec 11613 5829 11614
spec 11607 6640 11615
subst 11591 11593 11456 11604 11616
refl 11587
law 11618
subst 11590 11586 11456 11617 11619
+ 11471 6683
+ 6664 11597
= 11621 11622
spec 11613 64 11614
spec 11623 11579 11624
subst 11585 11587 11457 11620 11625
* 475 1
+ 6640 11627
+ 6780 11628
+ 11471 11445
= 11630 11597
= 11445 1
+ 64 5829
+ 6640 11633
+ 6664 5848
+ 6665 11635
= 11636 1
+ 6640 5829
+ 64 11638
+ 6665 5848
+ 6664 11640
= 11641 6683
spec 8916 5829 8917
refl 11639
law 11644
subst 11642 11638 11579 11643 11645
+ 6665 6683
= 11647 11489
spec 9095 64 9096
spec 11648 5829 11649
subst 11637 11639 11580 11646 11650
= 11445 8038
= 11444 1
* 11462 1
* 11464 5
= 11655 1
+ 59 6163
+ 69 6484
= 11658 1
+ 64 6163
+ 6664 6484
= 11661 6683
refl 11660
law 11663
subst 11662 6163 5829 6493 11664
= 11658 6497
refl 11657
law 11667
subst 11666 59 64 8098 11668
subst 11659 11660 11633 11665 11669
spec 11554 1 11560
subst 11656 11657 11633 11670 11671
= 11444 64
refl 11627
law 11674
subst 11673 475 11462 11572 11675
subst 11653 11654 11633 11672 11676
refl 11628
law 11678
subst 11652 11627 11633 11677 11679
subst 11632 11634 11580 11651 11680
refl 11629
law 11682
subst 11631 11628 11580 11681 11683
+ 1 11445
= 11446 11685
+ 11420 11628
refl 11687
law 11688
subst 11686 11420 6780 11511 11689
subst 11454 11629 11581 11684 11690
subst 11454 11581 11457 11626 11691
subst 11454 11457 11458 11578 11692
subst 11448 113 17 11453 11693
subst 11438 475 127 11443 11694
mp 11434 11435 11695
intro 11696
mp 11431 866 11697
intro 11698
gen 11699
mp 116 866 11700
intro 11701
dne 11702
mp 11425 866 11703
intro 11704
gen 11705
mp 131 866 11706
intro 11707
dne 11708
intro 11709
intro 11710
gen 11711
gen 11712
gen 11713
gen 11714
mp 158 11419 11715
intro 11716
+ 364 112
+ 11718 1
= 11719 133
imp 11720 89
all 11721
imp 11722 89
+ 512 127
+ 11724 1
= 11725 11718
imp 11726 89
all 11727
imp 11728 89
+ 11718 8
= 11730 133
spec 11727 8 866
+ 11724 18
= 11733 1606
+ 5788 1
= 11733 11735
= 11733 1
+ 5 916
+ 1 11738
+ 475 113
+ 5788 3400
= 1 11741
= 11741 1
+ 11462 1606
+ 11464 11384
= 11745 1
+ 1 916
+ 5 11747
spec 32 916 6273
+ 364 1606
+ 5 11750
+ 512 11384
+ 17 11752
= 11753 25
= 11752 1
+ 1 11718
+ 5 11724
= 11757 8
spec 6109 112 6110
refl 11756
law 11760
subst 11758 11718 916 11759 11761
+ 512 8
+ 5 3330
= 11763 11764
+ 519 8
+ 5 3345
= 11766 11767
all 11768
spec 34 364 866
spec 11769 1 11770
spec 11765 112 11771
subst 11755 11756 11747 11762 11772
refl 11751
law 11774
subst 11754 11750 11747 11773 11775
+ 11464 1
+ 17 3330
= 11777 11778
spec 5905 364 5906
spec 11779 1606 11780
subst 11746 11751 11748 11776 11781
subst 11746 11748 11739 11749 11782
+ 11462 113
+ 11464 3400
= 11785 11777
refl 11784
law 11787
subst 11786 113 1606 11026 11788
+ 1 3400
= 11741 11790
refl 11740
law 11792
subst 11791 475 11462 11572 11793
subst 11743 11784 11744 11789 11794
subst 11743 11744 11739 11783 11795
subst 11742 11740 11739 11796 11793
+ 916 13
+ 127 512
+ 11799 2550
= 11800 1
+ 1 11462
+ 112 11802
+ 5 11464
+ 127 11804
= 11805 1
+ 112 11462
+ 1 11807
+ 127 11464
+ 5 11809
= 11810 8
+ 127 25
= 11812 11370
spec 6416 5 6417
spec 11813 364 11814
refl 11808
law 11816
subst 11811 11807 11738 11815 11817
spec 6426 11462 6427
subst 11806 11808 11739 11818 11819
+ 364 13
+ 112 11821
+ 512 2550
+ 127 11823
= 11824 128
= 11823 1
+ 1 475
+ 5 5788
= 11828 8
refl 11827
law 11830
subst 11829 475 11462 11572 11831
spec 11765 5 11771
subst 11826 11827 11802 11832 11833
refl 11822
law 11835
subst 11825 11821 11802 11834 11836
+ 11799 1
+ 127 3330
= 11838 11839
+ 475 1
= 11841 6413
all 11842
spec 23 112 866
spec 11843 364 11844
spec 11840 13 11845
subst 11801 11822 11803 11837 11846
subst 11801 11803 11739 11820 11847
+ 916 8
+ 11799 18
= 11850 11838
refl 11849
law 11852
subst 11851 8 13 6215 11853
+ 1 18
= 11733 11855
refl 11730
law 11857
subst 11856 11718 916 11759 11858
subst 11737 11849 11798 11854 11859
subst 11737 11798 11739 11848 11860
subst 11737 11739 11740 11797 11861
subst 11736 113 17 11453 11862
subst 11734 475 127 11443 11863
mp 11731 11732 11864
intro 11865
mp 11729 866 11866
intro 11867
gen 11868
mp 116 866 11869
intro 11870
dne 11871
mp 11723 866 11872
intro 11873
gen 11874
mp 131 866 11875
intro 11876
dne 11877
intro 11878
intro 11879
gen 11880
gen 11881
gen 11882
gen 11883
mp 145 11717 11884
intro 11885
= 6424 17
spec 10476 8 866
+ 364 18
= 11889 1
= 11889 13
= 1 3250
subst 11892 3400 112 866 3407
refl 112
law 11894
subst 7840 112 3400 11893 11895
+ 1 11384
+ 3250 5
= 1 11898
= 11898 1
+ 3605 5
= 11901 1
+ 5 4743
spec 32 127 6273
+ 17 475
= 11905 25
spec 6180 1 6181
refl 6425
law 11908
subst 11906 128 4743 11907 11909
+ 3605 1
+ 17 3318
= 11911 11912
spec 5905 127 5906
spec 11913 1 11914
subst 11902 6425 11903 11910 11915
subst 11902 11903 11897 11904 11916
= 11898 13
spec 6180 5 6181
refl 6732
law 11920
subst 11918 3400 11384 11919 11921
subst 11900 11393 11897 11917 11922
subst 11899 6732 11897 11923 11921
+ 127 13
+ 364 2550
= 11926 1
+ 5 3250
= 11928 8
refl 11790
law 11930
subst 11929 3400 11384 11919 11931
all 11765
spec 34 127 866
spec 11933 1 11934
spec 6415 5 11935
subst 11927 11790 11897 11932 11936
= 11889 3318
refl 6424
law 11939
subst 11938 8 13 6215 11940
subst 11890 11925 11897 11937 11941
subst 11890 11897 6732 11924 11942
subst 11891 3400 112 11896 11943
subst 11890 113 17 11453 11944
mp 11887 11888 11945
intro 11946
mp 10478 866 11947
intro 11948
gen 11949
mp 116 866 11950
intro 11951
dne 11952
mp 5455 866 11953
intro 11954
gen 11955
mp 116 866 11956
intro 11957
dne 11958
intro 11959
intro 11960
gen 11961
gen 11962
gen 11963
mp 126 11886 11964
intro 11965
= 8623 1
spec 106 0 866
= 8625 1
subst 11969 5 1 866 8629
mp 11967 11968 11970
intro 11971
intro 11972
gen 11973
gen 11974
mp 111 11966 11975
intro 11976
= 8650 193
spec 100 51 866
= 1 6
subst 11980 193 216 8669 11181
subst 8654 216 193 11981 8652
mp 11978 11979 11982
intro 11983
gen 11984
mp 103 11977 11985
intro 11986
spec 95 1 866
spec 3 1 866
mp 3 11988 11989
intro 11990
gen 11991
mp 98 11987 11992
intro 11993
= 8655 1
spec 90 0 866
mp 11995 11996 8659
intro 11997
gen 11998
mp 93 11994 11999
intro 12000
* 69 193
* 5 193
* 17 12003
= 12002 12004
imp 84 12005
all 12006
* 59 0
* 1 0
* 5 12009
= 12008 12010
ind 84
* 69 0
= 12013 1
* 5 0
* 17 0
= 12016 70
= 1 12015
mul0 1
law 12019
refl 12009
law 12021
subst 12018 12009 0 12020 12022
refl 12015
law 12024
subst 12017 0 12009 12023 12025
= 1 12016
mul0 5
law 12028
subst 12027 12015 0 12029 12025
subst 10186 12015 12010 12026 12030
mul0 59
law 12032
subst 12014 0 12010 12031 12033
mp 12011 12012 12034
* 348 6
= 12036 1
+ 82 69
* 348 5
+ 12039 348
= 12040 1
+ 83 69
+ 9346 348
= 12043 1
+ 59 5
* 17 12045
+ 69 17
* 112 12047
= 12048 292
* 17 6
= 1 12050
mulS 5 1
law 12052
refl 12003
law 12054
subst 12051 12003 12045 12053 12055
refl 12046
law 12057
subst 12049 12045 12003 12056 12058
= 1 12048
+ 69 1
* 112 12061
+ 9346 292
= 12062 12063
spec 6868 59 6869
spec 12064 5 12065
subst 12060 12046 12042 12066 12058
subst 12044 12046 12004 12059 12067
= 12040 8403
refl 12038
law 12070
subst 12069 82 83 866 12071
subst 12041 12042 12004 12068 12072
mulS 69 1
law 12074
subst 12037 12038 12004 12073 12075
intro 12076
gen 12077
mp 12007 12035 12078
gen 12079
gen 12080
mp 87 12001 12081
intro 12082
* 2526 5
= 12084 1
* 1 18
* 5 2526
= 12087 1
+ 8006 64
+ 6640 6664
= 12090 1
+ 70 64
+ 148 6664
+ 148 1
= 12093 12094
spec 66 1 866
spec 65 5 12096
refl 12092
law 12098
subst 12095 64 59 12097 12099
+ 1 6664
= 12090 12101
spec 65 17 12096
refl 12089
law 12104
subst 12102 8006 70 12103 12105
subst 12091 12092 77 12100 12106
* 5 113
+ 6640 59
= 12108 12109
spec 73 17 6052
spec 12110 5 12111
subst 12088 12089 77 12107 12112
* 2526 1
* 1 2526
= 12114 12115
spec 66 18 866
spec 12116 1 12117
subst 12085 12086 77 12113 12118
gen 12119
gen 12120
gen 12121
mp 81 12083 12122
intro 12123
* 17 11205
* 17 193
+ 69 12126
= 12125 12127
imp 72 12128
all 12129
* 5 8655
+ 59 12015
= 12131 12132
ind 72
* 17 8623
= 12135 1
= 69 1
+ 59 0
+ 69 0
= 12139 12061
refl 12138
law 12141
subst 12140 0 12015 12030 12142
= 1 12139
add0 59
law 12145
subst 12144 12138 59 12146 12142
subst 12137 12138 12132 12143 12147
= 12135 70
refl 12131
law 12150
subst 12149 8655 1 8659 12151
subst 12136 59 12132 12148 12152
mp 12133 12134 12153
* 112 11219
= 12155 1
* 17 9
* 112 812
= 12158 1
+ 68 17
* 112 18
+ 12161 112
= 12162 1
+ 71 17
+ 348 148
+ 12165 112
= 12166 1
+ 70 17
+ 69 12168
+ 148 112
+ 348 12170
+ 348 1
= 12171 12172
* 112 6
= 1 12174
mulS 17 1
law 12176
refl 12126
law 12178
subst 12175 12126 12168 12177 12179
refl 12169
law 12181
subst 12173 12168 12126 12180 12182
+ 12165 1
+ 348 12094
= 12184 12185
+ 6635 5
+ 12187 1
+ 6635 8
= 12188 12189
all 12190
spec 23 69 866
spec 12191 70 12192
spec 12186 17 12193
subst 12167 12169 12127 12183 12194
= 12162 1606
refl 12160
law 12197
subst 12196 68 71 866 12198
subst 12163 12164 12127 12195 12199
mulS 17 8
law 12201
subst 12159 12160 12127 12200 12202
= 12155 292
addS 5 1
law 12205
refl 12125
law 12207
subst 12204 11205 9 12206 12208
subst 12156 12157 12127 12203 12209
intro 12210
gen 12211
mp 12130 12154 12212
gen 12213
gen 12214
mp 75 12124 12215
intro 12216
= 12003 10686
imp 65 12218
all 12219
= 12009 48
ind 65
= 12015 1
* 0 5
= 1 12224
spec 49 1 866
refl 48
law 12227
subst 12225 48 0 12226 12228
subst 12223 0 48 12229 12020
mp 12221 12222 12230
= 12050 1
= 12047 1
+ 64 5
* 6 17
= 1 12235
spec 62 1 866
spec 61 5 12237
refl 10686
law 12239
subst 12236 10686 12234 12238 12240
= 12047 42
refl 12045
law 12243
subst 12242 59 64 866 12244
subst 12233 12234 10686 12241 12245
subst 12232 12045 10686 12246 12053
intro 12247
gen 12248
mp 12220 12231 12249
gen 12250
mp 67 12217 12251
intro 12252
* 6 193
+ 12003 193
= 12254 12255
imp 61 12256
all 12257
+ 12009 0
= 10809 12259
ind 61
= 10813 1
+ 12015 0
= 1 12263
add0 12009
law 12265
refl 12259
law 12267
subst 12264 12259 12009 12266 12268
subst 10186 12009 12259 12269 12023
subst 12262 0 12259 12270 10817
mp 12260 12261 12271
* 168 6
= 12273 1
+ 8880 168
= 12275 1
+ 60 6
+ 69 5
+ 12278 168
= 12279 1
+ 60 5
s 12281
+ 12278 17
s 12283
= 12284 1
+ 12045 1
s 12286
+ 12047 5
s 12288
= 12289 1
+ 12045 193
+ 12047 6
= 12292 11207
refl 12291
law 12294
subst 12293 12045 12003 12056 12295
= 1 12292
addS 12045 1
law 12298
subst 12297 12291 12287 12299 12295
subst 12290 12291 12255 12296 12300
= 12284 193
+ 12278 1
+ 12061 5
= 12303 12304
+ 445 1
+ 12172 5
= 12306 12307
all 12308
spec 29 59 866
spec 12309 1 12310
spec 12305 5 12311
refl 12282
law 12313
subst 12302 12281 12286 12312 12314
subst 12285 12287 12255 12301 12315
addS 60 5
law 12317
subst 12280 12282 12255 12316 12318
= 12275 11211
subst 12320 58 60 866 10935
subst 12276 12277 12255 12319 12321
mulS 6 1
law 12323
subst 12274 10933 12255 12322 12324
intro 12325
gen 12326
mp 12258 12272 12327
gen 12328
mp 63 12253 12329
intro 12330
* 51 193
= 12332 193
imp 56 12333
all 12334
* 51 0
= 12336 0
ind 56
mul0 51
law 12339
mp 12337 12338 12340
* 51 6
= 12342 1
+ 55 51
+ 758 51
= 12345 1
+ 55 0
s 12347
+ 758 0
s 12349
= 12350 1
s 55
= 759 193
refl 12352
law 12354
subst 12353 55 1 866 12355
= 12350 193
add0 55
law 12358
refl 12348
law 12360
subst 12357 12347 55 12359 12361
subst 12351 12352 193 12356 12362
addS 55 0
law 12364
subst 12346 12348 193 12363 12365
mulS 51 1
law 12367
subst 12343 12344 193 12366 12368
intro 12369
gen 12370
mp 12335 12341 12371
mp 57 12331 12372
intro 12373
= 5998 1
+ 12009 1
+ 12015 5
= 12377 1
= 12377 13
refl 12376
law 12380
subst 12379 12009 0 12020 12381
subst 12378 2 1 11989 12382
mulS 1 0
law 12384
subst 12375 12376 1 12383 12385
gen 12386
mp 54 12374 12387
intro 12388
* 0 193
= 12390 0
imp 49 12391
all 12392
* 0 0
= 12394 0
ind 49
mul0 0
law 12397
mp 12395 12396 12398
* 0 6
= 12400 1
+ 48 0
+ 12224 0
= 12403 1
add0 48
law 12405
subst 12404 48 0 866 12406
mulS 0 1
law 12408
subst 12401 12402 0 12407 12409
intro 12410
gen 12411
mp 12393 12399 12412
mp 50 12389 12413
intro 12414
= 113 25
imp 12416 4740
= 128 8
= 127 5
imp 12418 12419
all 12420
spec 40 17 866
spec 12421 5 12422
spec 12417 1 12423
= 135 1
= 11266 1
spec 14 5 8651
subst 12426 13 8 12427 866
subst 12425 42 8 12428 11302
mp 36 12424 12429
intro 12430
gen 12431
gen 12432
gen 12433
mp 47 12415 12434
intro 12435
+ 17 193
= 12437 11205
imp 12438 37
imp 38 12439
all 12440
= 8623 8655
imp 12442 104
ind 38
subst 11969 8655 1 8659 866
subst 4265 8623 1 12445 11224
intro 12446
mp 12443 12444 12447
= 11262 9
inj 25 8
law 12450
+ 112 6
= 12452 1
subst 12453 11205 9 12206 866
= 1 12452
addS 17 1
law 12456
refl 12437
law 12458
subst 12455 12437 11262 12457 12459
subst 11264 12437 9 12454 12460
mp 12449 12451 12461
mp 36 866 12462
intro 12463
intro 12464
gen 12465
mp 12441 12448 12466
gen 12467
gen 12468
mp 41 12436 12469
intro 12470
+ 112 18
= 12472 1
+ 2526 5
= 12474 1
+ 2550 1
+ 17 112
+ 12477 1
= 12478 6710
spec 5905 17 5906
spec 12479 1 12480
= 12474 13
spec 3608 5 3609
refl 19
law 12484
subst 12482 18 2550 12483 12485
subst 12475 12476 31 12481 12486
= 1 12474
+ 2526 1
= 12489 6709
spec 6734 5 6735
spec 12490 1 12491
subst 12488 19 20 12492 12485
subst 12473 19 31 12487 12493
gen 12494
gen 12495
gen 12496
mp 35 12471 12497
intro 12498
+ 17 13
+ 135 17
= 1 12501
spec 6734 1 6735
spec 5904 5 12503
refl 26
law 12505
subst 12502 26 12500 12504 12506
= 12472 113
refl 20
law 12509
subst 12508 8 13 6215 12510
subst 12473 12500 26 12507 12511
subst 12475 20 26 12512 12492
gen 12513
gen 12514
gen 12515
mp 30 12499 12516
intro 12517
+ 18 193
+ 17 11205
= 12519 12520
imp 21 12521
all 12522
+ 8 0
+ 5 8655
= 12524 12525
ind 21
+ 18 0
= 12528 1
= 18 25
= 1 8623
refl 8655
law 12532
subst 12531 8655 1 8659 12533
refl 8
law 12535
subst 12530 1 8655 12534 12536
add0 8
law 12538
subst 12529 8 12525 12537 12539
mp 12526 12527 12540
+ 2526 6
= 12542 1
s 19
s 12474
= 12545 1
s 20
s 12472
= 12548 1
+ 17 9
+ 112 812
= 12551 113
= 1 11219
subst 12553 11205 9 12206 11235
refl 12550
law 12555
subst 12552 9 11205 12554 12556
= 1 12551
addS 17 8
law 12559
subst 12558 12550 12547 12560 12556
subst 12549 12550 12520 12557 12561
= 12545 193
refl 12544
law 12564
subst 12563 19 20 866 12565
subst 12546 12547 12520 12562 12566
addS 18 1
law 12568
subst 12543 12544 12520 12567 12569
intro 12570
gen 12571
mp 12523 12541 12572
gen 12573
gen 12574
mp 24 12518 12575
intro 12576
= 11205 8593
imp 14 12578
all 12579
= 8655 2
ind 14
+ 0 5
= 1 12583
refl 2
law 12585
subst 12584 2 1 11989 12586
subst 11967 1 2 12587 8659
mp 12581 12582 12588
= 812 1
s 13
= 1 8596
spec 11 1 866
spec 10 5 12593
subst 12592 8593 12591 12594 8671
= 812 193
refl 9
law 12597
subst 12596 8 13 866 12598
subst 12590 12591 8593 12595 12599
subst 11220 9 8593 12600 12206
intro 12601
gen 12602
mp 12580 12589 12603
gen 12604
mp 16 12577 12605
intro 12606
+ 6 193
s 11205
= 12608 12609
imp 10 12610
all 12611
+ 193 0
= 12613 8656
ind 10
+ 6 0
= 12616 1
subst 11156 1 8655 12534 11181
add0 193
law 12619
subst 12617 193 8656 12618 12620
mp 12614 12615 12621
+ 168 6
= 12623 1
s 7
s 8599
= 12626 1
s 9
s 812
= 12629 193
refl 12628
law 12631
subst 12630 9 11205 12554 12632
= 12626 193
refl 12625
law 12635
subst 12634 7 9 866 12636
subst 12627 12628 12609 12633 12637
addS 6 1
law 12639
subst 12624 12625 12609 12638 12640
intro 12641
gen 12642
mp 12612 12622 12643
gen 12644
mp 12 12607 12645
intro 12646
+ 0 193
= 12648 193
imp 3 12649
all 12650
+ 0 0
= 12652 0
ind 3
add0 0
law 12655
mp 12653 12654 12656
+ 0 6
= 12658 1
s 2
s 12583
= 12661 193
refl 12660
law 12663
subst 12662 2 1 866 12664
addS 0 1
law 12666
subst 12659 12660 193 12665 12667
intro 12668
gen 12669
mp 12651 12657 12670
mp 4 12647 12671"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 5
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 6
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 4 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 5 result5
    (link Peanis.Theory.pa target part5.rest 6 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = (Nat.succ n0)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ (n2 + n1)) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4))) + (n2 + n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = (Nat.succ n0))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1))))))))) → (∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2))))))))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ (Nat.succ n0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ (n2 + n1)) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4))) + (n2 + n1))))))))))))))) :=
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
