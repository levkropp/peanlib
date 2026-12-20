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
v n11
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
v n6
s 109
+ 110 2
v n8
s 112
* 113 4
s 114
= 111 115
imp 116 8
all 117
imp 118 8
* 2 115
+ 120 109
= 12 121
imp 122 8
all 123
imp 124 8
imp 125 8
imp 119 126
imp 127 8
imp 128 8
imp 108 129
imp 130 8
imp 131 8
imp 38 132
imp 133 8
imp 134 8
imp 21 135
imp 136 8
imp 137 8
all 138
imp 139 8
imp 140 8
all 141
imp 142 8
v n10
= 42 144
imp 145 8
all 146
imp 147 8
imp 148 104
all 149
all 150
all 151
s 57
+ 153 2
v n7
s 155
* 156 4
s 157
= 154 158
imp 159 8
all 160
imp 161 8
* 2 158
+ 163 57
= 12 164
imp 165 8
all 166
imp 167 8
imp 168 8
imp 162 169
imp 170 8
imp 171 8
imp 152 172
imp 173 8
imp 174 8
imp 38 175
imp 176 8
imp 177 8
imp 21 178
imp 179 8
imp 180 8
all 181
imp 182 8
imp 183 8
all 184
imp 185 8
+ 144 43
= 42 187
imp 188 8
all 189
imp 190 8
imp 191 104
all 192
all 193
all 194
s 50
+ 196 2
+ 155 112
s 198
* 199 4
s 200
= 197 201
imp 202 8
all 203
imp 204 8
* 2 201
+ 206 50
= 12 207
imp 208 8
all 209
imp 210 8
imp 211 8
imp 205 212
imp 213 8
imp 214 8
imp 195 215
imp 216 8
imp 217 8
imp 38 218
imp 219 8
imp 220 8
imp 21 221
imp 222 8
imp 223 8
all 224
imp 225 8
imp 226 8
all 227
imp 228 8
* 4 2
= 230 50
imp 231 8
all 232
imp 233 8
= 230 39
imp 235 8
all 236
imp 237 8
= 230 57
imp 239 8
all 240
imp 241 8
= 230 12
imp 243 8
all 244
imp 245 8
imp 234 246
imp 242 247
all 248
imp 249 8
imp 238 250
imp 251 8
imp 252 8
imp 234 253
imp 254 8
imp 238 246
imp 242 256
all 257
imp 258 8
imp 246 259
imp 260 8
imp 261 8
imp 234 262
imp 263 8
imp 255 264
imp 229 265
imp 186 266
imp 143 267
all 268
all 269
all 270
all 271
all 272
all 273"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
* 51 5
s 247
= 246 248
imp 249 89
all 250
imp 251 89
* 1 248
+ 253 0
= 17 254
imp 255 89
all 256
imp 257 89
imp 258 89
imp 252 259
imp 260 89
s 51
+ 262 1
* 262 5
s 264
= 263 265
imp 266 89
all 267
imp 268 89
* 1 265
+ 270 51
= 17 271
imp 272 89
all 273
imp 274 89
imp 275 89
imp 269 276
imp 277 89
s 127
s 279
+ 280 1
= 281 0
imp 282 89
all 283
imp 284 89
* 279 142
s 286
= 184 287
imp 288 89
all 289
imp 290 89
v n5
* 1 287
+ 293 17
= 292 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 291 299
imp 300 89
* 280 142
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 1 303
+ 308 5
= 292 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
s 18
+ 317 1
s 280
* 319 142
s 320
= 318 321
imp 322 89
all 323
imp 324 89
* 1 321
+ 326 18
= 292 327
imp 328 89
all 329
imp 330 89
imp 331 89
imp 325 332
imp 333 89
imp 316 334
imp 301 335
imp 285 336
all 337
all 338
all 339
imp 261 89
imp 340 341
imp 342 89
imp 343 89
imp 278 344
imp 345 89
imp 346 89
imp 261 347
imp 348 89
imp 349 89
all 350
imp 351 89
imp 352 89
all 353
imp 354 89
= 246 6
imp 356 89
all 357
imp 358 89
all 359
= 281 51
imp 361 89
all 362
imp 363 89
imp 364 336
all 365
all 366
all 367
imp 278 89
imp 368 369
imp 370 89
imp 371 89
imp 278 372
imp 373 89
imp 374 89
imp 261 375
imp 376 89
imp 377 89
all 378
imp 379 89
imp 380 89
all 381
imp 382 89
= 7 279
imp 384 89
all 385
imp 386 89
* 279 1
+ 388 5
= 389 17
imp 390 89
all 391
imp 392 89
imp 393 89
imp 387 394
imp 395 89
imp 396 89
all 397
imp 398 89
all 399
all 400
* 183 127
s 402
= 7 403
imp 404 89
all 405
imp 406 89
* 403 1
+ 408 5
= 409 142
imp 410 89
all 411
imp 412 89
imp 413 89
imp 407 414
imp 415 89
* 1 403
+ 417 5
= 142 418
imp 419 89
all 420
imp 421 89
imp 422 89
imp 407 423
imp 424 89
imp 416 425
all 426
all 427
all 428
all 429
imp 425 89
all 431
imp 432 89
all 433
all 434
all 435
= 246 17
imp 437 89
all 438
imp 439 89
= 246 5
imp 441 89
all 442
imp 443 89
= 246 69
imp 445 89
all 446
imp 447 89
imp 444 448
imp 440 449
all 450
all 451
* 127 1
= 453 17
imp 454 89
all 455
imp 456 89
= 453 69
imp 458 89
all 459
imp 460 89
imp 457 461
all 462
all 463
all 464
imp 188 123
all 466
all 467
= 25 69
imp 469 89
all 470
imp 471 89
imp 444 472
all 473
all 474
= 8 127
imp 476 89
all 477
imp 478 89
= 59 17
imp 480 89
all 481
imp 482 89
imp 479 483
imp 444 484
all 485
imp 136 89
imp 486 487
imp 488 89
imp 489 89
imp 444 490
imp 491 89
imp 492 89
all 493
imp 494 89
all 495
all 496
imp 444 212
all 498
* 5 5
* 5 500
s 501
= 58 502
imp 503 89
all 504
imp 505 89
imp 444 506
all 507
* 127 17
* 509 59
* 163 70
= 510 511
all 512
all 513
all 514
all 515
= 246 142
imp 517 89
all 518
imp 519 89
= 8 142
imp 521 89
all 522
imp 523 89
= 59 292
imp 525 89
all 526
imp 527 89
imp 524 528
imp 444 529
all 530
= 25 127
imp 532 89
all 533
imp 534 89
= 7 17
imp 536 89
all 537
imp 538 89
* 183 292
s 540
* 541 5
* 279 292
s 543
* 544 1
s 545
= 542 546
imp 547 89
all 548
imp 549 89
imp 550 89
all 551
imp 552 89
imp 539 553
imp 535 554
imp 531 555
imp 520 556
all 557
all 558
all 559
all 560
s 70
* 5 562
+ 563 1
* 17 564
s 565
s 69
* 567 562
= 566 568
all 569
all 570
all 571
= 59 127
imp 573 89
all 574
imp 575 89
imp 219 576
imp 444 577
all 578
= 7 127
imp 580 89
all 581
imp 582 89
* 6 142
s 584
* 585 1
* 287 17
s 587
= 586 588
imp 589 89
all 590
imp 591 89
imp 583 592
all 593
imp 594 89
all 595
imp 596 89
imp 579 597
imp 440 598
all 599
all 600
s 388
+ 509 5
* 602 603
+ 17 604
* 1 603
+ 606 17
* 607 279
+ 608 5
= 605 609
all 610
all 611
all 612
all 613
* 287 1
= 615 5
imp 616 89
all 617
imp 618 89
+ 292 5
= 620 294
imp 621 89
all 622
imp 623 89
imp 624 89
imp 291 625
imp 626 89
imp 619 627
imp 301 628
all 629
all 630
all 631
all 632
all 633
= 246 127
imp 635 89
all 636
imp 637 89
= 59 142
imp 639 89
all 640
imp 641 89
imp 479 642
imp 444 643
all 644
= 5 294
imp 646 89
all 647
imp 648 89
imp 649 89
imp 291 650
imp 651 89
= 184 292
imp 653 89
all 654
imp 655 89
v n6
* 183 657
s 658
= 7 659
imp 660 89
all 661
imp 662 89
v n7
* 1 659
+ 665 5
= 664 666
imp 667 89
all 668
imp 669 89
imp 670 89
imp 663 671
imp 672 89
= 127 666
imp 674 89
all 675
imp 676 89
imp 677 89
imp 663 678
imp 679 89
imp 673 680
imp 656 681
all 682
all 683
imp 684 89
imp 652 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 479 690
imp 645 691
imp 638 692
all 693
all 694
all 695
all 696
imp 425 524
all 698
all 699
all 700
all 701
imp 215 539
all 703
all 704
s 142
+ 706 1
s 292
= 707 708
imp 709 89
all 710
imp 711 89
* 706 5
+ 713 127
= 714 292
* 706 1
+ 716 17
= 717 292
imp 718 219
imp 715 719
imp 712 720
all 721
all 722
all 723
all 724
all 725
all 726
= 184 279
imp 728 89
all 729
imp 730 89
+ 388 17
= 732 142
imp 733 89
all 734
imp 735 89
imp 736 89
imp 731 737
imp 738 89
= 389 142
imp 740 89
all 741
imp 742 89
imp 743 89
imp 387 744
imp 745 89
imp 746 119
imp 739 747
all 748
all 749
all 750
all 751
imp 425 416
all 753
all 754
all 755
all 756
= 7 287
imp 758 89
all 759
imp 760 89
+ 293 5
= 292 762
imp 763 89
all 764
imp 765 89
imp 766 89
imp 761 767
imp 768 89
imp 769 119
imp 301 770
all 771
all 772
all 773
all 774
all 775
= 143 5
imp 777 89
all 778
imp 779 89
* 183 142
s 781
= 7 782
imp 783 89
all 784
imp 785 89
* 1 782
+ 787 5
= 127 788
imp 789 89
all 790
imp 791 89
imp 792 89
imp 786 793
imp 794 89
imp 673 795
imp 656 796
all 797
all 798
imp 799 89
all 800
imp 801 89
imp 780 802
imp 486 803
imp 444 804
all 805
all 806
all 807
all 808
+ 279 1
s 713
= 810 811
imp 812 89
all 813
imp 814 89
* 1 811
+ 816 127
= 17 817
imp 818 89
all 819
imp 820 89
imp 821 89
imp 815 822
imp 823 89
= 184 657
imp 825 89
all 826
imp 827 89
* 183 664
s 829
= 7 830
imp 831 89
all 832
imp 833 89
v n8
* 1 830
+ 836 5
= 835 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 834 842
imp 843 89
imp 844 425
imp 828 845
all 846
all 847
imp 848 89
imp 824 849
imp 850 89
imp 851 89
all 852
imp 853 89
imp 854 89
all 855
imp 856 89
all 857
all 858
all 859
all 860
* 183 835
s 862
= 7 863
imp 864 89
all 865
imp 866 89
v n9
* 1 863
+ 869 5
= 868 870
imp 871 89
all 872
imp 873 89
imp 874 89
imp 867 875
imp 876 89
imp 877 673
imp 656 878
all 879
all 880
= 184 127
imp 882 89
all 883
imp 884 89
= 292 788
imp 886 89
all 887
imp 888 89
imp 889 89
imp 786 890
imp 891 89
imp 892 673
imp 885 893
imp 881 894
all 895
all 896
all 897
all 898
all 899
all 900
all 901
s 664
= 281 903
imp 904 89
all 905
imp 906 89
imp 907 336
all 908
all 909
all 910
s 706
* 912 5
s 913
= 810 914
imp 915 89
all 916
imp 917 89
* 1 914
+ 919 127
= 17 920
imp 921 89
all 922
imp 923 89
imp 924 89
imp 918 925
imp 926 89
imp 927 89
imp 911 928
imp 929 89
imp 930 89
imp 278 931
imp 932 89
imp 933 89
imp 261 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 939 89
all 940
imp 941 89
= 281 835
imp 943 89
all 944
imp 945 89
imp 946 336
all 947
all 948
all 949
* 708 5
s 951
= 810 952
imp 953 89
all 954
imp 955 89
* 1 952
+ 957 127
= 17 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 956 963
imp 964 89
imp 965 89
imp 950 966
imp 967 89
imp 968 89
imp 278 969
imp 970 89
imp 971 89
imp 261 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 977 89
all 978
imp 979 89
s 835
s 981
= 281 982
imp 983 89
all 984
imp 985 89
imp 986 336
all 987
all 988
all 989
+ 127 142
s 991
+ 992 1
s 708
s 994
* 995 5
s 996
= 993 997
imp 998 89
all 999
imp 1000 89
* 1 997
+ 1002 991
= 17 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1001 1008
imp 1009 89
imp 1010 89
imp 990 1011
imp 1012 89
imp 1013 89
imp 278 1014
imp 1015 89
imp 1016 89
imp 261 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 980 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 942 1031
all 1032
all 1033
imp 942 89
all 1035
imp 1036 89
all 1037
= 281 664
imp 1039 89
all 1040
imp 1041 89
imp 1042 336
all 1043
all 1044
all 1045
imp 824 89
imp 1046 1047
imp 1048 89
imp 1049 89
imp 278 1050
imp 1051 89
imp 1052 89
imp 261 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
all 1064
imp 576 483
imp 642 1066
all 1067
imp 1068 89
imp 483 1069
imp 1070 89
imp 1071 89
imp 576 1072
imp 1073 89
imp 642 483
imp 576 1075
all 1076
imp 1077 89
imp 576 1078
imp 1079 89
imp 1080 89
imp 483 1081
imp 1082 89
imp 1074 1083
all 1084
all 1085
all 1086
imp 231 89
all 1088
imp 1089 89
imp 1090 206
all 1091
= 453 18
imp 1093 89
all 1094
imp 1095 89
= 453 5
imp 1097 89
all 1098
imp 1099 89
imp 1096 1100
imp 457 1101
all 1102
all 1103
all 1104
imp 1096 457
imp 1100 1106
all 1107
all 1108
all 1109
+ 17 163
+ 0 453
= 1111 1112
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
= 70 5
imp 1120 89
all 1121
imp 1122 89
imp 1119 1123
all 1124
all 1125
* 292 5
+ 142 1127
* 292 1
+ 127 1129
= 1128 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
+ 127 1127
+ 17 1129
= 1138 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
= 1128 1139
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1146 1153
imp 1137 1154
all 1155
all 1156
all 1157
all 1158
* 142 5
+ 127 1160
* 142 1
+ 17 1162
= 1161 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
+ 17 1160
+ 127 1162
= 1171 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1170 1179
all 1180
all 1181
all 1182
= 1162 127
imp 1184 89
all 1185
imp 1186 89
imp 1170 1146
imp 1187 1188
all 1189
all 1190
all 1191
all 1192
imp 1123 1119
all 1194
all 1195
imp 528 483
imp 642 1197
all 1198
imp 1199 89
imp 642 1200
imp 1201 89
imp 1202 89
imp 576 1203
imp 1204 89
imp 576 1197
all 1206
imp 1207 89
imp 642 1208
imp 1209 89
imp 1210 89
imp 483 1211
imp 1212 89
imp 1205 1213
imp 1137 1214
all 1215
all 1216
all 1217
all 1218
= 810 248
imp 1220 89
all 1221
imp 1222 89
+ 253 127
= 17 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1223 1229
imp 1230 89
imp 1231 89
imp 340 1232
imp 1233 89
imp 1234 89
imp 278 1235
imp 1236 89
imp 1237 89
imp 261 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 206
all 1247
= 810 265
imp 1249 89
all 1250
imp 1251 89
+ 270 127
= 17 1253
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
imp 1252 1258
imp 1259 89
imp 1260 89
imp 368 1261
imp 1262 89
imp 1263 89
imp 278 1264
imp 1265 89
imp 1266 89
imp 261 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
= 1 51
imp 1275 1276
all 1277
s 903
= 281 1279
imp 1280 89
all 1281
imp 1282 89
imp 1283 336
all 1284
all 1285
all 1286
s 912
* 1288 5
s 1289
= 810 1290
imp 1291 89
all 1292
imp 1293 89
* 1 1290
+ 1295 127
= 17 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1294 1301
imp 1302 89
imp 1303 89
imp 1287 1304
imp 1305 89
imp 1306 89
imp 278 1307
imp 1308 89
imp 1309 89
imp 261 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
= 281 868
imp 1319 89
all 1320
imp 1321 89
imp 1322 336
all 1323
all 1324
all 1325
s 657
* 1327 5
s 1328
= 707 1329
imp 1330 89
all 1331
imp 1332 89
* 1 1329
+ 1334 142
= 17 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1333 1340
imp 1341 89
imp 1342 89
imp 1326 1343
imp 1344 89
imp 1345 89
imp 278 1346
imp 1347 89
imp 1348 89
imp 261 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
s 868
= 281 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 336
all 1363
all 1364
all 1365
s 1327
* 1367 5
s 1368
= 810 1369
imp 1370 89
all 1371
imp 1372 89
* 1 1369
+ 1374 127
= 17 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1373 1380
imp 1381 89
imp 1382 89
imp 1366 1383
imp 1384 89
imp 1385 89
imp 278 1386
imp 1387 89
imp 1388 89
imp 261 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
= 17 8
imp 1398 89
imp 1397 1399
imp 1400 89
imp 1401 89
imp 1357 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1318 1410
all 1411
all 1412
= 707 952
imp 1414 89
all 1415
imp 1416 89
+ 957 142
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 950 1426
imp 1427 89
imp 1428 89
imp 278 1429
imp 1430 89
imp 1431 89
imp 261 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 980 119
imp 1440 1441
all 1442
all 1443
= 281 981
imp 1445 89
all 1446
imp 1447 89
imp 1448 336
all 1449
all 1450
all 1451
* 994 5
s 1453
= 707 1454
imp 1455 89
all 1456
imp 1457 89
* 1 1454
+ 1459 142
= 17 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1458 1465
imp 1466 89
imp 1467 89
imp 1452 1468
imp 1469 89
imp 1470 89
imp 278 1471
imp 1472 89
imp 1473 89
imp 261 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
= 810 1454
imp 1483 89
all 1484
imp 1485 89
+ 1459 127
= 17 1487
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
imp 1486 1492
imp 1493 89
imp 1494 89
imp 1452 1495
imp 1496 89
imp 1497 89
imp 278 1498
imp 1499 89
imp 1500 89
imp 261 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 119
imp 1482 1510
all 1511
all 1512
imp 1513 89
imp 1444 1514
imp 1515 89
all 1516
all 1444
+ 142 127
s 1519
+ 1520 1
= 1521 997
imp 1522 89
all 1523
imp 1524 89
+ 1002 1519
= 17 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 1525 1531
imp 1532 89
imp 1533 89
imp 990 1534
imp 1535 89
imp 1536 89
imp 278 1537
imp 1538 89
imp 1539 89
imp 261 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1509 1548
imp 1440 1549
all 1550
all 1551
all 1552
+ 708 1
= 1554 1329
imp 1555 89
all 1556
imp 1557 89
+ 1334 292
= 17 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1558 1564
imp 1565 89
imp 1566 89
imp 1326 1567
imp 1568 89
imp 1569 89
imp 278 1570
imp 1571 89
imp 1572 89
imp 261 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
= 707 1369
imp 1582 89
all 1583
imp 1584 89
+ 1374 142
= 17 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 1585 1591
imp 1592 89
imp 1593 89
imp 1366 1594
imp 1595 89
imp 1596 89
imp 278 1597
imp 1598 89
imp 1599 89
imp 261 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
s 1358
= 281 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 336
all 1614
all 1615
all 1616
s 1367
* 1618 5
s 1619
= 810 1620
imp 1621 89
all 1622
imp 1623 89
* 1 1620
+ 1625 127
= 17 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1624 1631
imp 1632 89
imp 1633 89
imp 1617 1634
imp 1635 89
imp 1636 89
imp 278 1637
imp 1638 89
imp 1639 89
imp 261 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
= 1 18
imp 1648 1649
imp 1608 1650
imp 1581 1651
all 1652
all 1653
all 1654
all 1655
v n11
+ 1657 835
s 1658
= 281 1659
imp 1660 89
all 1661
imp 1662 89
imp 1663 336
all 1664
all 1665
all 1666
* 664 142
* 657 127
+ 1668 1669
s 1670
+ 1671 1
+ 835 292
s 1673
s 1674
* 1675 5
s 1676
= 1672 1677
imp 1678 89
all 1679
imp 1680 89
* 1 1677
+ 1682 1670
= 17 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1681 1688
imp 1689 89
imp 1690 89
imp 1667 1691
imp 1692 89
imp 1693 89
imp 278 1694
imp 1695 89
imp 1696 89
imp 261 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
s 1659
= 281 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 336
all 1711
all 1712
all 1713
* 664 127
* 657 1519
+ 1715 1716
s 1717
+ 1718 1
s 1675
* 1720 5
s 1721
= 1719 1722
imp 1723 89
all 1724
imp 1725 89
* 1 1722
+ 1727 1717
= 17 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1726 1733
imp 1734 89
imp 1735 89
imp 1714 1736
imp 1737 89
imp 1738 89
imp 278 1739
imp 1740 89
imp 1741 89
imp 261 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 1705 1751
imp 1752 89
imp 1509 1753
imp 1440 1754
all 1755
all 1756
all 1757
imp 1509 1758
imp 1440 1759
all 1760
all 1761
all 1762
imp 483 483
imp 102 1764
all 1765
imp 1766 89
imp 92 1767
imp 1768 89
imp 1769 89
imp 102 1770
imp 1771 89
all 1772
+ 69 1
= 1774 127
imp 1775 89
imp 583 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 444 1784
all 1785
all 1786
= 17 0
= 1 127
imp 1788 1789
+ 453 5
= 1791 142
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 583 1796
imp 1797 89
imp 638 1798
imp 1799 89
imp 1790 1800
imp 1801 89
imp 1778 1802
all 1803
all 1804
all 1805
all 1806
= 5 0
= 1 17
imp 1808 1809
+ 70 5
= 1811 127
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 539 1816
imp 1817 89
imp 440 1818
imp 1819 89
imp 1810 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
all 1825
all 1826
imp 1788 1808
= 7 142
imp 1829 89
all 1830
imp 1831 89
+ 509 1
= 1833 142
imp 1834 89
imp 1832 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 638 1840
imp 1841 89
imp 1828 1842
imp 1843 89
imp 1778 1844
all 1845
all 1846
all 1847
all 1848
imp 1808 206
imp 440 1781
imp 1851 89
imp 1850 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
all 1857
all 1858
= 810 292
imp 1860 89
all 1861
imp 1862 89
* 142 127
+ 1864 17
= 1865 292
imp 1866 89
imp 1863 1867
imp 1868 89
= 7 292
imp 1870 89
all 1871
imp 1872 89
+ 1160 1
= 1874 292
imp 1875 89
imp 1873 1876
imp 1877 89
= 127 5
= 17 1
imp 1880 89
imp 1879 1881
imp 1882 89
imp 1878 1883
imp 1869 1884
all 1885
all 1886
all 1887
all 1888
all 1889
all 1890
imp 1802 1778
imp 1844 1892
imp 638 1893
all 1894
all 1895
all 1896
all 1897
imp 1802 1775
imp 1844 1899
all 1900
all 1901
all 1902
all 1903
+ 142 453
= 1111 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1822 1912
all 1913
all 1914
all 1915
= 127 0
= 5 17
imp 1917 1918
= 184 142
imp 1920 89
all 1921
imp 1922 89
+ 1162 17
= 1924 127
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 1923 1929
imp 1930 89
imp 520 1931
imp 1932 89
imp 1919 1933
imp 1934 89
imp 528 1075
all 1936
imp 1937 89
imp 576 1938
imp 1939 89
imp 1940 89
imp 642 1941
imp 1942 89
imp 1213 1943
imp 1935 1944
all 1945
all 1946
all 1947
all 1948
imp 1074 89
all 1950
imp 1951 89
imp 535 1952
all 1953
all 1954
all 1955
all 1952
all 1957
imp 1123 1100
imp 457 1959
all 1960
all 1961
all 1962
* 509 1
= 1964 163
imp 1965 89
all 1966
imp 1967 89
imp 1123 1968
all 1969
all 1970
all 1971
imp 1788 89
imp 1968 1123
imp 1973 1974
all 1975
all 1976
all 1977
= 453 292
imp 1979 89
all 1980
imp 1981 89
= 453 142
imp 1983 89
all 1984
imp 1985 89
= 59 657
imp 1987 89
all 1988
imp 1989 89
imp 528 642
imp 1990 1991
all 1992
imp 1993 89
imp 1986 1994
imp 1995 89
imp 1996 89
imp 1982 1997
imp 1998 89
* 17 292
= 59 2000
imp 2001 89
all 2002
imp 2003 89
* 17 142
= 59 2005
imp 2006 89
all 2007
imp 2008 89
* 17 127
= 59 2010
imp 2011 89
all 2012
imp 2013 89
imp 2009 2014
imp 2004 2015
imp 1999 2016
all 2017
all 2018
all 2019
all 2020
all 2021
imp 119 1123
all 2023
all 2024
imp 483 1276
imp 576 2026
all 2027
= 55 17
imp 2029 89
all 2030
imp 2031 89
= 59 51
imp 2033 89
all 2034
imp 2035 89
imp 483 2036
imp 576 2037
all 2038
imp 2039 89
imp 97 2040
imp 2041 89
imp 2042 89
imp 2032 2043
imp 2044 89
imp 2028 2045
all 2046
all 2047
imp 576 1276
imp 483 2049
all 2050
= 59 509
imp 2052 89
all 2053
imp 2054 89
imp 2055 576
imp 576 2055
imp 2057 89
imp 2056 2058
imp 2059 89
imp 2051 2060
all 2061
all 2062
all 2063
imp 642 2026
all 2065
imp 2028 2066
imp 457 2067
all 2068
all 2069
all 2070
imp 528 2049
all 2072
= 59 1864
imp 2074 89
all 2075
imp 2076 89
imp 2077 483
imp 528 2078
all 2079
imp 2080 89
imp 2055 2081
imp 2082 89
imp 2083 89
imp 642 2084
imp 2085 89
imp 1943 2086
imp 2073 2087
all 2088
all 2089
all 2090
all 2091
imp 207 123
imp 1123 2093
all 2094
all 2095
= 48 5
imp 2097 89
all 2098
imp 2099 89
imp 2100 206
all 2101
imp 483 119
imp 1123 2103
all 2104
all 2105
imp 2036 1276
all 2107
imp 2028 2051
all 2109
all 2110
imp 642 1276
imp 576 2112
all 2113
imp 483 2112
all 2115
imp 2114 2116
imp 1170 2117
all 2118
all 2119
all 2120
imp 1509 2028
imp 1440 2122
all 2123
all 2124
all 2125
= 142 0
imp 2127 89
imp 528 1066
all 2129
imp 2130 89
imp 483 2131
imp 2132 89
imp 2133 89
imp 642 2134
imp 2135 89
hyp
= 292 208
imp 2138 89
all 2139
spec 213 142 2137
mp 2128 2141 2137
= 70 292
imp 2143 89
all 2144
imp 2145 89
= 70 127
imp 2147 89
all 2148
imp 2149 89
imp 642 576
imp 1990 2151
all 2152
imp 2153 89
imp 2150 2154
imp 2155 89
imp 2156 89
imp 2146 2157
imp 2158 89
spec 1064 1 2137
= 453 657
imp 2161 89
all 2162
imp 2163 89
= 59 664
imp 2165 89
all 2166
imp 2167 89
imp 2168 1991
all 2169
imp 2170 89
imp 1986 2171
imp 2172 89
imp 2173 89
imp 2164 2174
imp 2175 89
v n14
s 2177
= 281 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 336
all 2183
all 2184
all 2185
s 1657
s 2187
* 2188 5
s 2189
= 810 2190
imp 2191 89
all 2192
imp 2193 89
* 1 2190
+ 2195 127
= 17 2196
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 2194 2201
imp 2202 89
imp 2203 89
imp 2186 2204
imp 2205 89
imp 2206 89
imp 278 2207
imp 2208 89
imp 2209 89
imp 261 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
spec 1064 903 2137
= 1162 664
imp 2222 89
all 2223
imp 2224 89
= 1162 292
imp 2226 89
all 2227
imp 2228 89
= 59 835
imp 2230 89
all 2231
imp 2232 89
imp 1990 528
imp 2233 2234
all 2235
imp 2236 89
imp 2229 2237
imp 2238 89
imp 2239 89
imp 2225 2240
imp 2241 89
imp 2233 528
imp 1990 2243
all 2244
imp 2245 89
imp 2225 2246
imp 2247 89
imp 2248 89
imp 2229 2249
imp 2250 89
= 59 868
imp 2252 89
all 2253
imp 2254 89
imp 2255 483
imp 2168 2256
all 2257
imp 2258 89
imp 2233 2259
imp 2260 89
imp 2261 89
imp 1990 2262
imp 2263 89
imp 2168 483
imp 2255 2265
all 2266
imp 2267 89
imp 1990 2268
imp 2269 89
imp 2270 89
imp 2233 2271
imp 2272 89
imp 2264 2273
imp 2233 1066
all 2275
imp 2276 89
imp 483 2277
imp 2278 89
imp 2279 89
imp 2168 2280
imp 2281 89
imp 2233 483
imp 576 2283
all 2284
imp 2285 89
imp 2168 2286
imp 2287 89
imp 2288 89
imp 483 2289
imp 2290 89
imp 2282 2291
all 2292
spec 1086 142 2137
spec 2293 657 2294
spec 2274 127 2295
* 657 5
= 1162 2297
imp 2298 89
all 2299
imp 2300 89
* 664 17
= 59 2302
imp 2303 89
all 2304
imp 2305 89
imp 2306 2243
all 2307
imp 2308 89
imp 2225 2309
imp 2310 89
imp 2311 89
imp 2301 2312
imp 2313 89
* 835 5
+ 2302 2315
* 835 1
+ 657 2317
= 2316 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
* 835 127
* 868 5
+ 2326 2327
* 868 1
+ 664 2329
= 2328 2330
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
= 59 2326
imp 2338 89
all 2339
imp 2340 89
imp 2341 2256
all 2342
imp 2343 89
imp 2233 2344
imp 2345 89
imp 2346 89
imp 2306 2347
imp 2348 89
imp 2349 2264
imp 2337 2350
* 868 142
v n10
* 2353 5
+ 2352 2354
* 2353 1
+ 127 2356
= 2355 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
= 59 2352
imp 2365 89
all 2366
imp 2367 89
= 59 2353
imp 2369 89
all 2370
imp 2371 89
imp 2372 483
imp 2368 2373
all 2374
imp 2375 89
imp 2255 2376
imp 2377 89
imp 2378 89
imp 2341 2379
imp 2380 89
imp 576 2373
all 2382
imp 2383 89
imp 2255 2384
imp 2385 89
imp 2386 89
imp 483 2387
imp 2388 89
imp 2381 2389
imp 2364 2390
all 2391
* 1657 5
+ 142 2393
* 1657 1
+ 127 2395
= 2394 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
= 59 1657
imp 2404 89
all 2405
imp 2406 89
imp 2407 483
imp 642 2408
all 2409
imp 2410 89
imp 2372 2411
imp 2412 89
imp 2413 89
imp 576 2414
imp 2415 89
imp 576 2408
all 2417
imp 2418 89
imp 2372 2419
imp 2420 89
imp 2421 89
imp 483 2422
imp 2423 89
imp 2416 2424
imp 2403 2425
all 2426
all 2427
spec 1218 657 2137
spec 2428 1129 2429
spec 2392 142 2430
spec 2351 127 2431
+ 2297 2302
* 664 1
+ 292 2434
= 2433 2435
imp 2436 89
all 2437
imp 2438 89
spec 2323 5 2137
+ 1129 2297
* 657 0
+ 142 2442
= 2441 2443
spec 2437 0 2137
* 664 0
+ 1 2446
= 2433 2447
* 1 292
+ 2297 2449
= 1 292
+ 2177 835
s 2452
= 281 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 336
all 2458
all 2459
all 2460
* 127 835
+ 2352 2462
s 2463
+ 2464 1
+ 1657 292
s 2466
s 2467
* 2468 5
s 2469
= 2465 2470
imp 2471 89
all 2472
imp 2473 89
* 1 2470
+ 2475 2463
= 17 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 2474 2481
imp 2482 89
imp 2483 89
imp 2461 2484
imp 2485 89
imp 2486 89
imp 278 2487
imp 2488 89
imp 2489 89
imp 261 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
+ 903 1
= 2499 2470
imp 2500 89
all 2501
imp 2502 89
+ 2475 664
= 17 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2503 2509
imp 2510 89
imp 2511 89
imp 2461 2512
imp 2513 89
imp 2514 89
imp 278 2515
imp 2516 89
imp 2517 89
imp 261 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
v n15
+ 2527 868
s 2528
= 281 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 336
all 2534
all 2535
all 2536
+ 981 1
v n12
+ 2539 657
s 2540
s 2541
* 2542 5
s 2543
= 2538 2544
imp 2545 89
all 2546
imp 2547 89
* 1 2544
+ 2549 835
= 17 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2548 2555
imp 2556 89
imp 2557 89
imp 2537 2558
imp 2559 89
imp 2560 89
imp 278 2561
imp 2562 89
imp 2563 89
imp 261 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
= 810 2544
imp 2573 89
all 2574
imp 2575 89
+ 2549 127
= 17 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2576 2582
imp 2583 89
imp 2584 89
imp 2537 2585
imp 2586 89
imp 2587 89
imp 278 2588
imp 2589 89
imp 2590 89
imp 261 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
= 292 1
imp 2599 2600
imp 2572 2601
v n16
+ 2603 2353
s 2604
= 281 2605
imp 2606 89
all 2607
imp 2608 89
imp 2609 336
all 2610
all 2611
all 2612
v n13
+ 2614 664
s 2615
s 2616
* 2617 5
s 2618
= 707 2619
imp 2620 89
all 2621
imp 2622 89
* 1 2619
+ 2624 142
= 17 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2623 2630
imp 2631 89
imp 2632 89
imp 2613 2633
imp 2634 89
imp 2635 89
imp 278 2636
imp 2637 89
imp 2638 89
imp 261 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
= 810 2619
imp 2648 89
all 2649
imp 2650 89
+ 2624 127
= 17 2652
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
imp 2651 2657
imp 2658 89
imp 2659 89
imp 2613 2660
imp 2661 89
imp 2662 89
imp 278 2663
imp 2664 89
imp 2665 89
imp 261 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 119
imp 2647 2675
all 2676
+ 835 17
s 2678
spec 1444 2679 2137
spec 2677 142 2680
spec 2602 2450 2681
= 281 657
imp 2683 89
all 2684
imp 2685 89
imp 2686 336
all 2687
all 2688
all 2689
* 279 5
s 2691
= 2538 2692
imp 2693 89
all 2694
imp 2695 89
* 1 2692
+ 2697 835
= 17 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2696 2703
imp 2704 89
imp 2705 89
imp 2690 2706
imp 2707 89
imp 2708 89
imp 278 2709
imp 2710 89
imp 2711 89
imp 261 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
+ 664 835
+ 1 868
+ 868 127
s 2723
= 2722 2724
= 1 835
refl 664
law 2727
subst 2726 664 183 2137 2728
+ 279 868
= 2730 1
+ 17 835
+ 51 2732
= 1 2724
= 2724 1
+ 2732 51
+ 127 868
+ 2737 51
= 2738 1
+ 51 835
+ 17 2740
+ 127 246
+ 51 128
= 2742 2743
+ 142 8
+ 5 143
= 2745 2746
all 2747
spec 34 17 2137
spec 2748 51 2749
spec 2744 835 2750
+ 835 51
+ 17 2752
+ 868 51
+ 127 2754
= 2755 128
+ 868 1
= 2757 2722
spec 15 835 2137
spec 2758 51 2759
refl 2753
law 2761
subst 2756 2752 2740 2760 2762
+ 2737 1
+ 127 2757
= 2764 2765
+ 142 5
+ 2767 1
= 2768 2745
all 2769
spec 23 17 2137
spec 2770 835 2771
spec 2766 51 2772
subst 2739 2753 2741 2763 2773
subst 2739 2741 2733 2751 2774
s 2732
= 1 2738
+ 2732 0
s 2778
+ 2737 0
s 2780
= 2781 208
add0 2732
law 2783
refl 2779
law 2785
subst 2782 2778 2732 2784 2786
addS 2732 0
law 2788
subst 2739 2779 2776 2787 2789
refl 2736
law 2791
subst 2777 2736 2776 2790 2792
= 2724 208
spec 2758 17 2759
refl 2679
law 2796
subst 2794 2678 2732 2795 2797
subst 2735 2776 2736 2793 2798
subst 2735 2736 2733 2775 2799
subst 2734 2679 2733 2800 2797
+ 51 17
+ 2802 835
+ 51 127
+ 2804 1
= 2805 2743
+ 51 5
+ 2807 1
+ 51 8
= 2808 2809
all 2810
spec 23 51 2137
spec 2811 17 2812
spec 2806 835 2813
= 2730 2722
= 279 1
+ 17 51
+ 1 127
= 128 2818
spec 15 17 2137
spec 2819 51 2820
+ 127 51
= 1 2822
= 2822 1
+ 17 0
s 2825
+ 127 0
s 2827
= 2828 208
add0 17
law 2830
refl 2826
law 2832
subst 2829 2825 17 2831 2833
addS 17 0
law 2835
subst 2824 2826 183 2834 2836
refl 2817
law 2838
subst 2823 2817 183 2837 2839
subst 2816 2817 2802 2821 2840
+ 183 835
refl 2842
law 2843
subst 2815 183 2802 2841 2844
subst 2731 2803 2733 2814 2845
subst 2731 2733 2679 2801 2846
subst 2725 183 664 2729 2847
subst 2720 2721 2679 2848 2137
mp 2526 2682 2849
s 2453
= 281 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 336
all 2856
all 2857
all 2858
* 868 835
+ 142 835
* 127 2861
+ 2860 2862
s 2863
+ 2864 1
s 2468
* 2866 5
s 2867
= 2865 2868
imp 2869 89
all 2870
imp 2871 89
* 1 2868
+ 2873 2863
= 17 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2872 2879
imp 2880 89
imp 2881 89
imp 2859 2882
imp 2883 89
imp 2884 89
imp 278 2885
imp 2886 89
imp 2887 89
imp 261 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 2498 2897
= 2538 1454
imp 2899 89
all 2900
imp 2901 89
+ 1459 835
= 17 2903
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
imp 2902 2908
imp 2909 89
imp 2910 89
imp 1452 2911
imp 2912 89
imp 2913 89
imp 278 2914
imp 2915 89
imp 2916 89
imp 261 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
* 2353 292
+ 2926 1864
s 2927
+ 2928 1
= 2929 2544
imp 2930 89
all 2931
imp 2932 89
+ 2549 2927
= 17 2934
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 2933 2939
imp 2940 89
imp 2941 89
imp 2537 2942
imp 2943 89
imp 2944 89
imp 278 2945
imp 2946 89
imp 2947 89
imp 261 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
s 2529
= 281 2957
imp 2958 89
all 2959
imp 2960 89
imp 2961 336
all 2962
all 2963
all 2964
* 2353 127
+ 292 127
* 142 2967
+ 2966 2968
s 2969
+ 2970 1
s 2542
* 2972 5
s 2973
= 2971 2974
imp 2975 89
all 2976
imp 2977 89
* 1 2974
+ 2979 2969
= 17 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2978 2985
imp 2986 89
imp 2987 89
imp 2965 2988
imp 2989 89
imp 2990 89
imp 278 2991
imp 2992 89
imp 2993 89
imp 261 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 2956 3003
imp 3004 89
imp 1397 3005
imp 1581 3006
= 281 2353
imp 3008 89
all 3009
imp 3010 89
imp 3011 336
all 3012
all 3013
all 3014
* 903 5
s 3016
= 707 3017
imp 3018 89
all 3019
imp 3020 89
* 1 3017
+ 3022 142
= 17 3023
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
imp 3021 3028
imp 3029 89
imp 3030 89
imp 3015 3031
imp 3032 89
imp 3033 89
imp 278 3034
imp 3035 89
imp 3036 89
imp 261 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
s 2353
= 281 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 336
all 3051
all 3052
all 3053
* 1279 5
s 3055
= 810 3056
imp 3057 89
all 3058
imp 3059 89
* 1 3056
+ 3061 127
= 17 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3060 3067
imp 3068 89
imp 3069 89
imp 3054 3070
imp 3071 89
imp 3072 89
imp 278 3073
imp 3074 89
imp 3075 89
imp 261 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
* 1657 142
* 292 127
+ 3085 3086
s 3087
+ 3088 1
= 3089 2619
imp 3090 89
all 3091
imp 3092 89
+ 2624 3087
= 17 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 3093 3099
imp 3100 89
imp 3101 89
imp 2613 3102
imp 3103 89
imp 3104 89
imp 278 3105
imp 3106 89
imp 3107 89
imp 261 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
s 2605
= 281 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 336
all 3122
all 3123
all 3124
* 1657 127
* 292 1519
+ 3126 3127
s 3128
+ 3129 1
s 2617
* 3131 5
s 3132
= 3130 3133
imp 3134 89
all 3135
imp 3136 89
* 1 3133
+ 3138 3128
= 17 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 3137 3144
imp 3145 89
imp 3146 89
imp 3125 3147
imp 3148 89
imp 3149 89
imp 278 3150
imp 3151 89
imp 3152 89
imp 261 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
imp 3116 3162
imp 3163 89
imp 3084 3164
imp 3045 3165
all 3166
v n17
+ 3168 835
s 3169
= 281 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 336
all 3175
all 3176
all 3177
* 2539 142
+ 3179 1669
s 3180
+ 3181 1
+ 2177 292
s 3183
s 3184
* 3185 5
s 3186
= 3182 3187
imp 3188 89
all 3189
imp 3190 89
* 1 3187
+ 3192 3180
= 17 3193
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
imp 3191 3198
imp 3199 89
imp 3200 89
imp 3178 3201
imp 3202 89
imp 3203 89
imp 278 3204
imp 3205 89
imp 3206 89
imp 261 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
s 3170
= 281 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 336
all 3221
all 3222
all 3223
* 2539 127
+ 3225 1716
s 3226
+ 3227 1
s 3185
* 3229 5
s 3230
= 3228 3231
imp 3232 89
all 3233
imp 3234 89
* 1 3231
+ 3236 3226
= 17 3237
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
imp 3235 3242
imp 3243 89
imp 3244 89
imp 3224 3245
imp 3246 89
imp 3247 89
imp 278 3248
imp 3249 89
imp 3250 89
imp 261 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3215 3260
imp 3261 89
imp 1509 3262
imp 1440 3263
all 3264
all 3265
= 281 2177
imp 3267 89
all 3268
imp 3269 89
imp 3270 336
all 3271
all 3272
all 3273
+ 1358 1
* 2187 5
s 3276
= 3275 3277
imp 3278 89
all 3279
imp 3280 89
* 1 3277
+ 3282 868
= 17 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3281 3288
imp 3289 89
imp 3290 89
imp 3274 3291
imp 3292 89
imp 3293 89
imp 278 3294
imp 3295 89
imp 3296 89
imp 261 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
= 281 2527
imp 3306 89
all 3307
imp 3308 89
imp 3309 336
all 3310
all 3311
all 3312
+ 3046 1
s 2539
* 3315 5
s 3316
= 3314 3317
imp 3318 89
all 3319
imp 3320 89
* 1 3317
+ 3322 2353
= 17 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 3321 3328
imp 3329 89
imp 3330 89
imp 3313 3331
imp 3332 89
imp 3333 89
imp 278 3334
imp 3335 89
imp 3336 89
imp 261 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
s 2527
= 281 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 336
all 3351
all 3352
all 3353
s 3315
* 3355 5
s 3356
= 810 3357
imp 3358 89
all 3359
imp 3360 89
* 1 3357
+ 3362 127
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
imp 278 3374
imp 3375 89
imp 3376 89
imp 261 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
v n18
+ 3386 835
s 3387
= 281 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 336
all 3393
all 3394
all 3395
* 2614 142
+ 3397 1669
s 3398
+ 3399 1
+ 2527 292
s 3401
s 3402
* 3403 5
s 3404
= 3400 3405
imp 3406 89
all 3407
imp 3408 89
* 1 3405
+ 3410 3398
= 17 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3409 3416
imp 3417 89
imp 3418 89
imp 3396 3419
imp 3420 89
imp 3421 89
imp 278 3422
imp 3423 89
imp 3424 89
imp 261 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
s 3388
= 281 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 336
all 3439
all 3440
all 3441
* 2614 127
+ 3443 1716
s 3444
+ 3445 1
s 3403
* 3447 5
s 3448
= 3446 3449
imp 3450 89
all 3451
imp 3452 89
* 1 3449
+ 3454 3444
= 17 3455
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 3453 3460
imp 3461 89
imp 3462 89
imp 3442 3463
imp 3464 89
imp 3465 89
imp 278 3466
imp 3467 89
imp 3468 89
imp 261 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 3433 3478
imp 3479 89
imp 1509 3480
imp 1440 3481
all 3482
all 3483
all 3484
imp 3385 3485
imp 3345 3486
= 281 2603
imp 3488 89
all 3489
imp 3490 89
imp 3491 336
all 3492
all 3493
all 3494
s 2614
* 3496 5
s 3497
= 707 3498
imp 3499 89
all 3500
imp 3501 89
* 1 3498
+ 3503 142
= 17 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3502 3509
imp 3510 89
imp 3511 89
imp 3495 3512
imp 3513 89
imp 3514 89
imp 278 3515
imp 3516 89
imp 3517 89
imp 261 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
s 2603
= 281 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 336
all 3532
all 3533
all 3534
s 3496
* 3536 5
s 3537
= 810 3538
imp 3539 89
all 3540
imp 3541 89
* 1 3538
+ 3543 127
= 17 3544
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
imp 3542 3549
imp 3550 89
imp 3551 89
imp 3535 3552
imp 3553 89
imp 3554 89
imp 278 3555
imp 3556 89
imp 3557 89
imp 261 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
v n19
+ 3567 835
s 3568
= 281 3569
imp 3570 89
all 3571
imp 3572 89
imp 3573 336
all 3574
all 3575
all 3576
+ 2603 292
s 3578
s 3579
* 3580 5
s 3581
= 1672 3582
imp 3583 89
all 3584
imp 3585 89
* 1 3582
+ 3587 1670
= 17 3588
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 3586 3593
imp 3594 89
imp 3595 89
imp 3577 3596
imp 3597 89
imp 3598 89
imp 278 3599
imp 3600 89
imp 3601 89
imp 261 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
s 3569
= 281 3611
imp 3612 89
all 3613
imp 3614 89
imp 3615 336
all 3616
all 3617
all 3618
s 3580
* 3620 5
s 3621
= 1719 3622
imp 3623 89
all 3624
imp 3625 89
* 1 3622
+ 3627 1717
= 17 3628
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
imp 3626 3633
imp 3634 89
imp 3635 89
imp 3619 3636
imp 3637 89
imp 3638 89
imp 278 3639
imp 3640 89
imp 3641 89
imp 261 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
imp 3610 3651
imp 3652 89
imp 1509 3653
imp 1440 3654
all 3655
all 3656
all 3657
imp 3566 3658
imp 3526 3659
all 3660
spec 1762 835 2137
spec 3661 657 3662
spec 3487 1 3663
mp 3305 3664 2137
mp 2218 3665 2137
spec 3266 17 3666
spec 3167 5 3667
spec 3007 292 3668
mp 1440 3669 2137
= 3275 2692
imp 3671 89
all 3672
imp 3673 89
+ 2697 868
= 17 3675
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
imp 3674 3680
imp 3681 89
imp 3682 89
imp 2690 3683
imp 3684 89
imp 3685 89
imp 278 3686
imp 3687 89
imp 3688 89
imp 261 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
subst 3697 664 183 2137 2137
mp 2925 3670 3698
mp 2498 2137 2137
intro 3700
intro 3701
mp 2898 3699 3702
intro 3703
dne 3704
mp 2498 2850 3705
refl 142
law 3707
subst 2451 142 2450 3706 3708
= 2433 1
* 5 657
+ 2449 3711
+ 2450 2442
+ 2302 3711
+ 3714 2446
= 1 3715
= 3715 1
+ 3712 0
add0 3712
law 3719
+ 3712 2442
* 17 664
+ 3711 3722
+ 3723 2446
+ 3723 1
= 3724 3725
mul0 657
law 3727
refl 3721
law 3729
subst 3726 2442 0 3728 3730
= 3715 2447
= 3714 1
+ 3711 2449
+ 3722 1
+ 1 3722
= 3735 3736
spec 15 3711 2137
spec 3737 2449 3738
+ 1 3711
= 3714 3740
* 1 664
= 2434 3742
spec 66 657 2137
spec 3743 5 3744
refl 2450
law 3746
subst 3741 2297 3711 3745 3747
subst 3733 3734 3712 3739 3748
refl 3713
law 3750
subst 3732 2450 3712 3749 3751
subst 3717 3721 3718 3731 3752
subst 3717 3718 3712 3720 3753
subst 3716 3713 3712 3754 3751
+ 2449 2297
+ 3711 2302
+ 3711 1
= 3757 3758
refl 3756
law 3760
subst 3759 2297 3711 3745 3761
+ 1 2302
= 2433 3763
* 657 1
* 1 657
= 3765 3766
spec 66 292 2137
spec 3767 1 3768
refl 2441
law 3770
subst 3764 1129 2449 3769 3771
subst 3710 3756 3712 3762 3772
subst 3710 3712 3713 3755 3773
subst 2448 2450 142 3709 3774
mp 2444 2445 3775
intro 3776
mp 2439 2440 3777
intro 3778
mp 2325 2432 3779
imp 2306 528
imp 2233 3781
all 3782
imp 3783 89
imp 2301 3784
imp 3785 89
imp 3786 89
imp 2225 3787
imp 3788 89
imp 2341 483
imp 2255 3790
all 3791
imp 3792 89
imp 2306 3793
imp 3794 89
imp 3795 89
imp 2233 3796
imp 3797 89
imp 3798 2349
imp 2372 1066
all 3800
imp 3801 89
imp 483 3802
imp 3803 89
imp 3804 89
imp 2255 3805
imp 3806 89
imp 3807 2389
all 3808
spec 1086 657 2137
spec 3809 1129 3810
spec 3799 127 3811
= 1162 657
imp 3813 89
all 3814
imp 3815 89
imp 2168 528
imp 2233 3817
all 3818
imp 3819 89
imp 3816 3820
imp 3821 89
imp 3822 89
imp 2225 3823
imp 3824 89
imp 2233 2026
all 3826
imp 2255 2049
all 3828
imp 2255 2283
all 3830
imp 3831 89
imp 2168 3832
imp 3833 89
imp 3834 89
imp 2233 3835
imp 3836 89
imp 3837 3798
imp 3829 3838
imp 2372 2049
all 3840
imp 2372 2256
all 3842
imp 3843 89
imp 2233 3844
imp 3845 89
imp 3846 89
imp 2255 3847
imp 3848 89
* 835 17
= 59 3850
imp 3851 89
all 3852
imp 3853 89
* 868 127
= 59 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 483
imp 2372 3860
all 3861
imp 3862 89
imp 3854 3863
imp 3864 89
imp 3865 89
imp 2255 3866
imp 3867 89
imp 3849 3868
imp 3841 3869
all 3870
imp 2407 2049
all 3872
imp 2407 1075
all 3874
imp 3875 89
imp 576 3876
imp 3877 89
imp 3878 89
imp 2372 3879
imp 3880 89
imp 2407 2078
all 3882
imp 3883 89
imp 2055 3884
imp 3885 89
imp 3886 89
imp 2372 3887
imp 3888 89
imp 3881 3889
imp 3873 3890
all 3891
all 3892
spec 2091 657 2137
spec 3893 292 3894
spec 3871 1 3895
spec 3839 127 3896
imp 2255 2026
all 3898
imp 3385 3899
imp 3345 3900
imp 3566 2028
imp 3526 3902
all 3903
spec 2125 835 2137
spec 3904 657 3905
spec 3901 1 3906
mp 3305 3907 2137
mp 2218 3908 2137
mp 3827 3897 3909
mp 3825 3910 2137
mp 3789 3812 3911
mp 2314 3780 3912
mp 2251 2296 3913
mp 2242 2137 3914
intro 3915
gen 3916
mp 2220 2221 3917
intro 3918
dne 3919
mp 2176 2137 3920
intro 3921
gen 3922
mp 1063 2160 3923
intro 3924
dne 3925
mp 2159 2137 3926
intro 3927
gen 3928
mp 2140 2142 3929
intro 3930
dne 3931
mp 2136 2137 3932
intro 3933
imp 1990 483
imp 642 3935
all 3936
imp 3937 89
imp 528 3938
imp 3939 89
imp 3940 89
imp 576 3941
imp 3942 89
imp 1990 1075
all 3944
imp 3945 89
imp 576 3946
imp 3947 89
imp 3948 89
imp 528 3949
imp 3950 89
imp 3943 3951
imp 2136 1213
all 3953
spec 1086 5 2137
spec 3954 127 3955
spec 3952 1 3956
+ 292 2297
+ 142 3765
= 3958 3959
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 528 3935
all 3967
imp 3968 89
imp 528 3969
imp 3970 89
imp 3971 89
imp 642 3972
imp 3973 89
imp 3974 3943
imp 3966 3975
* 664 5
+ 657 3977
+ 127 2434
= 3978 3979
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 1990 2265
all 3987
imp 3988 89
imp 1990 3989
imp 3990 89
imp 3991 89
imp 528 3992
imp 3993 89
imp 576 2265
all 3995
imp 3996 89
imp 1990 3997
imp 3998 89
imp 3999 89
imp 483 4000
imp 4001 89
imp 3994 4002
imp 3986 4003
all 4004
+ 142 2315
+ 127 2317
= 4006 4007
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 642 2283
all 4015
imp 4016 89
imp 2168 4017
imp 4018 89
imp 4019 89
imp 576 4020
imp 4021 89
imp 4022 2291
imp 4014 4023
all 4024
all 4025
spec 1218 127 2137
spec 4026 17 4027
spec 4005 5 4028
spec 3976 1 4029
* 142 51
+ 127 4031
= 4032 1163
imp 4033 89
all 4034
imp 4035 89
spec 1135 51 2137
* 127 51
+ 17 4038
* 127 0
+ 5 4040
= 4039 4041
spec 4034 0 2137
+ 1 4031
* 142 0
+ 17 4045
= 4044 4046
= 1554 248
imp 4048 89
all 4049
imp 4050 89
+ 253 292
= 17 4052
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 4051 4057
imp 4058 89
imp 4059 89
imp 340 4060
imp 4061 89
imp 4062 89
imp 278 4063
imp 4064 89
imp 4065 89
imp 261 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
spec 1247 17 2137
+ 1327 1
= 4076 2692
imp 4077 89
all 4078
imp 4079 89
+ 2697 657
= 17 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4080 4086
imp 4087 89
imp 4088 89
imp 2690 4089
imp 4090 89
imp 4091 89
imp 278 4092
imp 4093 89
imp 4094 89
imp 261 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
subst 4103 142 0 2137 2137
mp 4074 4075 4104
refl 17
law 4106
subst 1789 17 0 4105 4107
+ 0 4031
+ 1 4045
= 4109 4110
= 281 1657
imp 4112 89
all 4113
imp 4114 89
imp 4115 336
all 4116
all 4117
all 4118
* 981 5
s 4120
= 4076 4121
imp 4122 89
all 4123
imp 4124 89
* 1 4121
+ 4126 657
= 17 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 4125 4132
imp 4133 89
imp 4134 89
imp 4119 4135
imp 4136 89
imp 4137 89
imp 278 4138
imp 4139 89
imp 4140 89
imp 261 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
= 707 4121
imp 4150 89
all 4151
imp 4152 89
+ 4126 142
= 17 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 4153 4159
imp 4160 89
imp 4161 89
imp 4119 4162
imp 4163 89
imp 4164 89
imp 278 4165
imp 4166 89
imp 4167 89
imp 261 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
= 281 2539
imp 4177 89
all 4178
imp 4179 89
imp 4180 336
all 4181
all 4182
all 4183
* 1358 5
s 4185
= 1554 4186
imp 4187 89
all 4188
imp 4189 89
* 1 4186
+ 4191 292
= 17 4192
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 4190 4197
imp 4198 89
imp 4199 89
imp 4184 4200
imp 4201 89
imp 4202 89
imp 278 4203
imp 4204 89
imp 4205 89
imp 261 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
= 810 4186
imp 4215 89
all 4216
imp 4217 89
+ 4191 127
= 17 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4218 4224
imp 4225 89
imp 4226 89
imp 4184 4227
imp 4228 89
imp 4229 89
imp 278 4230
imp 4231 89
imp 4232 89
imp 261 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 1880
imp 4214 4242
= 281 2614
imp 4244 89
all 4245
imp 4246 89
imp 4247 336
all 4248
all 4249
all 4250
* 3046 5
s 4252
= 707 4253
imp 4254 89
all 4255
imp 4256 89
* 1 4253
+ 4258 142
= 17 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 4257 4264
imp 4265 89
imp 4266 89
imp 4251 4267
imp 4268 89
imp 4269 89
imp 278 4270
imp 4271 89
imp 4272 89
imp 261 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
= 810 4253
imp 4282 89
all 4283
imp 4284 89
+ 4258 127
= 17 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 4285 4291
imp 4292 89
imp 4293 89
imp 4251 4294
imp 4295 89
imp 4296 89
imp 278 4297
imp 4298 89
imp 4299 89
imp 261 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 119
imp 4281 4309
all 4310
spec 1444 292 2137
spec 4311 5 4312
spec 4243 127 4313
= 1554 2692
imp 4315 89
all 4316
imp 4317 89
+ 2697 292
= 17 4319
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
imp 4318 4324
imp 4325 89
imp 4326 89
imp 2690 4327
imp 4328 89
imp 4329 89
imp 278 4330
imp 4331 89
imp 4332 89
imp 261 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
+ 142 292
+ 1 657
= 4343 657
subst 2451 142 0 2137 3708
spec 3 292 2137
subst 4344 0 142 4345 4346
subst 4341 4342 292 4347 2137
mp 4176 4314 4348
mp 4149 4349 2137
refl 5
law 4351
subst 1809 5 127 4350 4352
= 4109 1
+ 127 4040
+ 142 4045
= 1 4356
= 4356 1
add0 127
law 4359
= 4356 143
mul0 127
law 4362
refl 4355
law 4364
subst 4361 4040 0 4363 4365
subst 4358 2827 127 4360 4366
subst 4357 4355 127 4367 4365
+ 0 127
spec 3 127 2137
= 4109 2
spec 53 127 2137
+ 0 4038
refl 4373
law 4374
subst 4371 4038 127 4372 4375
subst 4354 4369 127 4370 4376
subst 4354 127 4355 4368 4377
subst 4111 127 5 4353 4378
subst 4047 0 17 4108 4379
mp 4042 4043 4380
intro 4381
mp 4036 4037 4382
intro 4383
mp 1137 4030 4384
imp 1990 1197
all 4386
imp 4387 89
imp 642 4388
imp 4389 89
imp 4390 89
imp 528 4391
imp 4392 89
imp 4393 3974
imp 2168 1066
all 4395
imp 4396 89
imp 483 4397
imp 4398 89
imp 4399 89
imp 1990 4400
imp 4401 89
imp 4402 4002
all 4403
spec 1086 127 2137
spec 4404 17 4405
spec 4394 1 4406
mp 1943 4407 2137
mp 1205 4385 4408
mp 1213 3957 4409
mp 2136 2137 4410
intro 4411
mp 2128 3934 4412
intro 4413
dne 4414
intro 4415
intro 4416
intro 4417
intro 4418
gen 4419
gen 4420
gen 4421
gen 4422
gen 4423
gen 4424
intro 4425
= 810 997
imp 4427 89
all 4428
imp 4429 89
+ 1002 127
= 17 4431
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
imp 4430 4436
imp 4437 89
imp 4438 89
imp 990 4439
imp 4440 89
imp 4441 89
imp 278 4442
imp 4443 89
imp 4444 89
imp 261 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 2028
imp 1482 4454
all 4455
all 4456
imp 2125 4457
all 4458
= 707 248
imp 4460 89
all 4461
imp 4462 89
+ 253 142
= 17 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 4463 4469
imp 4470 89
imp 4471 89
imp 340 4472
imp 4473 89
imp 4474 89
imp 278 4475
imp 4476 89
imp 4477 89
imp 261 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 1275 2028
imp 4486 4487
all 4488
all 4489
ind 2125
= 1 5
spec 1277 1 2137
mp 1275 4493 2137
refl 1
law 4495
subst 4492 1 51 4494 4496
spec 2107 1 2137
mp 2036 4498 2137
intro 4499
intro 4500
gen 4501
subst 2066 51 1 4497 4502
intro 4503
intro 4504
gen 4505
gen 4506
mp 4490 4491 4507
= 810 1329
imp 4509 89
all 4510
imp 4511 89
+ 1334 127
= 17 4513
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 4512 4518
imp 4519 89
imp 4520 89
imp 1326 4521
imp 4522 89
imp 4523 89
imp 278 4524
imp 4525 89
imp 4526 89
imp 261 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
all 4536
spec 1064 17 2137
imp 642 2049
all 4539
imp 2066 2116
spec 2110 5 2137
spec 4541 17 4542
imp 528 1276
imp 576 4544
all 4545
imp 483 4544
all 4547
imp 4546 4548
imp 1146 4549
+ 127 2297
+ 17 3765
= 4551 4552
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 1990 1276
imp 576 4560
all 4561
imp 483 4560
all 4563
imp 4562 4564
imp 4559 4565
all 4566
spec 2120 17 2137
spec 4567 1 4568
spec 4550 5 4569
+ 5 4038
+ 17 453
= 4571 4572
imp 4573 89
all 4574
imp 4575 89
spec 1177 51 2137
* 17 51
+ 1 4578
* 17 0
+ 5 4580
= 4579 4581
spec 4574 0 2137
= 4571 1
+ 5 127
= 4585 1
+ 17 4040
= 1 4587
= 4587 1
+ 5 0
add0 5
law 4591
= 4587 25
mul0 17
law 4594
refl 4581
law 4596
subst 4593 4580 0 4595 4597
subst 4589 4590 5 4592 4598
subst 4588 4581 5 4599 4597
= 707 1620
imp 4601 89
all 4602
imp 4603 89
+ 1625 142
= 17 4605
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 4604 4610
imp 4611 89
imp 4612 89
imp 1617 4613
imp 4614 89
imp 4615 89
imp 278 4616
imp 4617 89
imp 4618 89
imp 261 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
= 1554 1369
imp 4628 89
all 4629
imp 4630 89
+ 1374 292
= 17 4632
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 4631 4637
imp 4638 89
imp 4639 89
imp 1366 4640
imp 4641 89
imp 4642 89
imp 278 4643
imp 4644 89
imp 4645 89
imp 261 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
= 4076 3056
imp 4655 89
all 4656
imp 4657 89
+ 3061 657
= 17 4659
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
imp 4658 4664
imp 4665 89
imp 4666 89
imp 3054 4667
imp 4668 89
imp 4669 89
imp 278 4670
imp 4671 89
imp 4672 89
imp 261 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
s 3046
= 281 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 336
all 4687
all 4688
all 4689
s 1279
* 4691 5
s 4692
= 810 4693
imp 4694 89
all 4695
imp 4696 89
* 1 4693
+ 4698 127
= 17 4699
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 4697 4704
imp 4705 89
imp 4706 89
imp 4690 4707
imp 4708 89
imp 4709 89
imp 278 4710
imp 4711 89
imp 4712 89
imp 261 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
= 1 4585
imp 4721 4722
imp 4681 4723
imp 3045 4724
= 1554 4121
imp 4726 89
all 4727
imp 4728 89
+ 4126 292
= 17 4730
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
imp 4729 4735
imp 4736 89
imp 4737 89
imp 4119 4738
imp 4739 89
imp 4740 89
imp 278 4741
imp 4742 89
imp 4743 89
imp 261 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
= 281 2187
imp 4753 89
all 4754
imp 4755 89
imp 4756 336
all 4757
all 4758
all 4759
* 982 5
s 4761
= 707 4762
imp 4763 89
all 4764
imp 4765 89
* 1 4762
+ 4767 142
= 17 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4766 4773
imp 4774 89
imp 4775 89
imp 4760 4776
imp 4777 89
imp 4778 89
imp 278 4779
imp 4780 89
imp 4781 89
imp 261 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
= 281 2188
imp 4791 89
all 4792
imp 4793 89
imp 4794 336
all 4795
all 4796
all 4797
s 982
* 4799 5
s 4800
= 810 4801
imp 4802 89
all 4803
imp 4804 89
* 1 4801
+ 4806 127
= 17 4807
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 4805 4812
imp 4813 89
imp 4814 89
imp 4798 4815
imp 4816 89
imp 4817 89
imp 278 4818
imp 4819 89
imp 4820 89
imp 261 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 1649
imp 4790 4830
imp 4752 4831
all 4832
= 281 3315
imp 4834 89
all 4835
imp 4836 89
imp 4837 336
all 4838
all 4839
all 4840
* 1609 5
s 4842
= 707 4843
imp 4844 89
all 4845
imp 4846 89
* 1 4843
+ 4848 142
= 17 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 4847 4854
imp 4855 89
imp 4856 89
imp 4841 4857
imp 4858 89
imp 4859 89
imp 278 4860
imp 4861 89
imp 4862 89
imp 261 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
= 281 3355
imp 4872 89
all 4873
imp 4874 89
imp 4875 336
all 4876
all 4877
all 4878
s 1609
* 4880 5
s 4881
= 810 4882
imp 4883 89
all 4884
imp 4885 89
* 1 4882
+ 4887 127
= 17 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 4886 4893
imp 4894 89
imp 4895 89
imp 4879 4896
imp 4897 89
imp 4898 89
imp 278 4899
imp 4900 89
imp 4901 89
imp 261 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4910 1649
imp 4871 4911
imp 4214 4912
all 4913
all 4914
spec 1655 127 2137
spec 4915 1 4916
spec 4833 17 4917
spec 4725 5 4918
mp 4535 4919 2137
mp 4654 4920 2137
mp 4627 4921 2137
subst 1809 5 42 4922 4352
subst 4586 5 4581 4600 4923
= 4571 8
spec 53 17 2137
refl 4579
law 4927
subst 4925 4578 17 4926 4928
subst 4584 42 4581 4924 4929
mp 4582 4583 4930
intro 4931
mp 4576 4577 4932
intro 4933
mp 1179 4570 4934
imp 3084 2028
imp 3045 4936
= 810 4762
imp 4938 89
all 4939
imp 4940 89
+ 4767 127
= 17 4942
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 4941 4947
imp 4948 89
imp 4949 89
imp 4760 4950
imp 4951 89
imp 4952 89
imp 278 4953
imp 4954 89
imp 4955 89
imp 261 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 2028
imp 4176 4965
all 4966
spec 4967 1 2137
spec 4937 17 4968
mp 4535 4969 2137
mp 4654 4970 2137
mp 2116 4935 4971
mp 2114 4543 4972
mp 4540 2137 4973
intro 4974
gen 4975
mp 4537 4538 4976
intro 4977
dne 4978
intro 4979
intro 4980
gen 4981
gen 4982
intro 4983
gen 4984
mp 4459 4508 4985
mp 2126 4426 4986
intro 4987
imp 642 4544
spec 4989 1 2137
+ 142 69
+ 0 70
= 4991 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
spec 1125 1 2137
spec 1124 17 5000
+ 127 69
= 5002 4992
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
+ 127 70
= 4991 5010
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
+ 292 163
= 5018 1905
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
+ 142 163
= 5026 4572
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
= 5018 4572
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5033 5040
imp 5025 5041
+ 657 1160
= 5043 1172
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
= 5043 1163
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 1170 5057
imp 5050 5058
all 5059
spec 1158 1 2137
spec 1157 17 5061
spec 5060 5 5062
spec 5042 0 5063
+ 142 70
= 5002 5065
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5033 1912
spec 1182 1 2137
spec 1181 5 5074
spec 5073 17 5075
+ 142 1129
= 1138 5077
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
+ 142 2297
= 5085 4552
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5092 5033
imp 2146 5093
+ 127 3977
+ 17 2434
= 5095 5096
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 1170
imp 2164 5104
all 5105
spec 1192 1 2137
spec 1191 127 5107
spec 5106 5 5108
spec 5094 17 5109
mp 642 5110 2137
= 3958 4552
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
+ 17 2297
+ 292 3765
= 5119 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5118 5127
+ 17 3977
= 5129 3979
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5103 5136
all 5137
spec 1182 127 2137
spec 5138 17 5139
spec 5128 5 5140
mp 1137 5141 2137
mp 5084 5111 5142
mp 5072 5076 5143
mp 5017 5064 5144
spec 1195 1 2137
spec 1194 5 5146
mp 483 5147 2137
mp 5009 5145 5148
mp 4999 5001 5149
mp 576 4990 5150
mp 642 5151 2137
intro 5152
intro 5153
gen 5154
intro 5155
intro 5156
gen 5157
gen 5158
gen 5159
mp 2121 4988 5160
intro 5161
spec 4539 1 2137
mp 576 5163 2137
mp 483 5164 2137
intro 5165
intro 5166
gen 5167
intro 5168
gen 5169
gen 5170
mp 2111 5162 5171
intro 5172
spec 2105 1 2137
spec 2104 51 5174
mp 2036 5175 2137
spec 97 1 2137
mp 97 5176 5177
intro 5178
gen 5179
mp 2108 5173 5180
intro 5181
imp 1808 89
imp 479 1880
imp 136 5184
spec 229 5 2137
spec 5185 1 5186
imp 207 136
imp 1100 5188
spec 2095 5 2137
spec 5189 1 5190
mp 1123 5191 2137
mp 207 5192 2137
mp 123 5187 5193
spec 2095 1 2137
spec 2094 5 5195
mp 483 5196 2137
mp 5183 5197 2137
mp 219 5194 5198
mp 119 2137 5199
intro 5200
subst 1809 5 0 2137 4352
subst 119 0 5 5202 2137
intro 5203
= 48 17
imp 5205 89
all 5206
imp 5207 89
spec 2101 5 2137
subst 576 1 0 2137 2137
mp 5208 5209 5210
mp 1808 5204 5211
subst 4492 1 5 5212 4496
mp 119 2137 5213
intro 5214
mp 207 5201 5215
intro 5216
dne 5217
mp 119 2137 5218
intro 5219
subst 4492 1 0 2137 4496
subst 1880 0 1 5221 2137
intro 5222
spec 2101 1 2137
subst 483 5 0 2137 2137
mp 2100 5224 5225
mp 206 5223 5226
mp 119 2137 5227
intro 5228
mp 5183 5220 5229
intro 5230
dne 5231
intro 5232
intro 5233
gen 5234
gen 5235
mp 2106 5182 5236
intro 5237
spec 49 1 2137
* 0 5
= 1 5240
refl 48
law 5242
subst 5241 48 5 2137 5243
subst 1880 48 0 5239 5244
mp 1808 2137 5245
intro 5246
gen 5247
mp 2099 2137 5248
intro 5249
dne 5250
intro 5251
gen 5252
mp 2102 5238 5253
intro 5254
+ 163 1
= 5256 17
imp 5257 89
all 5258
imp 5259 89
= 128 163
imp 5261 89
all 5262
imp 5263 89
= 143 161
imp 5265 89
all 5266
imp 5267 89
= 162 5
imp 5269 89
all 5270
imp 5271 89
imp 5272 780
imp 5268 5273
+ 292 1
= 5275 17
imp 5276 89
all 5277
imp 5278 89
= 5275 5
imp 5280 89
all 5281
imp 5282 89
imp 123 5283
imp 5279 5284
all 5285
spec 140 17 2137
spec 5286 70 5287
spec 5274 5 5288
= 143 1160
imp 5290 89
all 5291
imp 5292 89
imp 444 5293
spec 474 17 2137
spec 5294 1 5295
= 0 1
imp 5297 89
imp 5298 444
imp 112 5299
spec 225 0 2137
spec 5300 1 5301
spec 112 1 2137
mp 112 5302 5303
refl 0
law 5305
subst 206 0 1 2137 5306
mp 206 2137 5307
intro 5308
mp 5298 5304 5309
mp 444 5296 5310
mp 5264 5289 5311
= 163 1
imp 5313 5272
spec 125 70 2137
spec 5314 5 5315
mp 1120 5316 2137
mp 5260 5312 5317
intro 5318
= 163 453
refl 70
law 5321
subst 5320 1 0 2137 5322
subst 5313 4580 0 4595 5323
= 1 163
subst 5325 70 5 2137 5322
subst 1880 70 0 5324 5326
mp 1808 2137 5327
intro 5328
mp 207 5319 5329
mp 132 2137 5330
intro 5331
gen 5332
mp 1122 2137 5333
intro 5334
dne 5335
intro 5336
intro 5337
gen 5338
gen 5339
mp 2096 5255 5340
intro 5341
mp 642 2137 2137
intro 5343
intro 5344
mp 1942 2137 5345
intro 5346
dne 5347
mp 642 2137 5348
= 70 142
imp 5350 89
all 5351
imp 5352 89
= 70 1160
imp 5354 89
all 5355
imp 5356 89
imp 5353 5357
spec 464 1 2137
spec 463 17 5359
spec 5358 5 5360
mp 1940 2137 2137
intro 5362
intro 5363
mp 1942 2137 5364
intro 5365
dne 5366
mp 576 2137 2137
intro 5368
intro 5369
mp 1939 5367 5370
intro 5371
dne 5372
mp 576 5361 5373
mp 2055 2137 5374
imp 528 576
imp 1990 5376
all 5377
imp 5378 89
imp 5353 5379
imp 5380 89
imp 5381 89
imp 2146 5382
mp 5381 2137 2137
intro 5384
intro 5385
mp 5383 2137 5386
intro 5387
dne 5388
mp 5378 2137 2137
intro 5390
intro 5391
mp 5380 5389 5392
intro 5393
dne 5394
spec 5377 1 5395
mp 528 5396 2137
imp 2077 642
imp 642 2077
imp 5399 89
imp 5398 5400
* 292 142
= 59 5402
imp 5403 89
all 5404
imp 5405 89
imp 5406 528
imp 528 5406
imp 5408 89
imp 5407 5409
imp 5410 89
imp 4548 5411
* 657 17
= 59 5413
imp 5414 89
all 5415
imp 5416 89
imp 5417 1990
imp 1990 5417
imp 5419 89
imp 5418 5420
imp 5421 89
imp 2051 5422
all 5423
spec 2063 127 2137
spec 5424 17 5425
spec 5412 1 5426
imp 1990 2112
all 5428
= 70 657
imp 5430 89
all 5431
imp 5432 89
imp 2168 2026
all 5434
imp 5435 2028
imp 5433 5436
spec 2070 1 2137
spec 2069 142 5438
spec 5437 17 5439
mp 528 5440 2137
mp 5429 5441 2137
mp 2116 5427 5442
mp 5398 2137 2137
intro 5444
intro 5445
mp 5401 5443 5446
intro 5447
dne 5448
mp 2077 5449 2137
mp 642 5397 5450
intro 5451
intro 5452
gen 5453
mp 2080 5375 5454
intro 5455
mp 2083 5349 5456
intro 5457
intro 5458
intro 5459
gen 5460
gen 5461
gen 5462
gen 5463
mp 2092 5342 5464
intro 5465
= 1129 5
imp 5467 89
all 5468
imp 5469 89
imp 5470 1123
imp 2146 5471
spec 1962 1 2137
spec 1961 127 5473
spec 5472 17 5474
mp 642 5475 2137
mp 1187 5476 2137
mp 576 5163 5477
mp 483 5478 2137
intro 5479
intro 5480
gen 5481
intro 5482
intro 5483
gen 5484
gen 5485
gen 5486
mp 2071 5466 5487
intro 5488
= 59 163
imp 5490 89
all 5491
imp 5492 89
imp 576 2036
imp 483 5494
all 5495
imp 5496 89
imp 2032 5497
imp 5498 89
imp 5499 89
imp 97 5500
imp 5501 89
= 55 127
imp 5503 89
all 5504
imp 5505 89
imp 642 2036
imp 576 5507
all 5508
imp 5509 89
imp 5506 5510
imp 5511 89
imp 5512 89
imp 2032 5513
imp 5514 89
= 59 161
imp 5516 89
all 5517
imp 5518 89
= 59 4031
imp 5520 89
all 5521
imp 5522 89
imp 2077 5523
imp 5519 5524
imp 5515 5525
= 55 142
imp 5527 89
all 5528
imp 5529 89
imp 528 2036
imp 642 5531
all 5532
imp 5533 89
imp 5530 5534
imp 5535 89
imp 5536 89
imp 5506 5537
imp 5538 89
= 59 4578
imp 5540 89
all 5541
imp 5542 89
imp 2009 5543
imp 2014 5544
imp 5539 5545
all 5546
imp 1990 642
imp 528 5548
all 5549
imp 5550 89
imp 1982 5551
imp 5552 89
imp 5553 89
imp 1986 5554
imp 5555 89
imp 2004 2014
imp 2009 5557
imp 5556 5558
all 5559
all 5560
spec 2021 1 2137
spec 2020 5 5562
spec 5561 51 5563
spec 5547 17 5564
spec 5526 1 5565
spec 2047 1 2137
spec 2046 5 5567
mp 2051 5568 2137
mp 5502 5566 5569
* 1 17
= 5571 70
spec 5491 17 2137
* 1 127
= 453 5574
spec 66 17 2137
spec 5575 1 5576
subst 5325 70 5571 5577 5322
mp 5572 5573 5578
intro 5579
mp 5493 5570 5580
mp 2055 5581 2137
subst 1123 4578 17 4926 5582
intro 5583
mp 2056 2137 5584
mp 576 5361 2137
intro 5586
mp 2057 5585 5587
intro 5588
intro 5589
gen 5590
gen 5591
gen 5592
mp 2064 5489 5593
intro 5594
spec 97 5 2137
mp 2032 2137 5596
mp 97 2137 5177
spec 2024 1 2137
spec 2023 51 5599
mp 1276 5600 5165
intro 5601
intro 5602
gen 5603
mp 2039 5598 5604
intro 5605
mp 2042 5597 5606
intro 5607
intro 5608
gen 5609
gen 5610
mp 2048 5595 5611
intro 5612
spec 92 5 2137
subst 1100 5 1 2137 5614
intro 5615
gen 5616
gen 5617
mp 2025 5613 5618
intro 5619
* 127 657
= 59 5621
imp 5622 89
all 5623
imp 5624 89
* 127 292
= 59 5626
imp 5627 89
all 5628
imp 5629 89
* 142 664
= 59 5631
imp 5632 89
all 5633
imp 5634 89
* 142 657
= 59 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 483
imp 5635 5641
all 5642
imp 5643 89
imp 5630 5644
imp 5645 89
imp 5646 89
imp 5625 5647
imp 5648 89
imp 5649 89
all 5650
* 292 835
= 59 5652
imp 5653 89
all 5654
imp 5655 89
imp 5656 1066
all 5657
imp 5658 89
imp 483 5659
imp 5660 89
imp 5661 89
imp 5635 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
* 5 127
* 5 142
spec 1957 5669 2137
spec 5667 5668 5670
* 127 142
= 70 5672
imp 5673 89
all 5674
imp 5675 89
= 453 5626
imp 5677 89
all 5678
imp 5679 89
= 453 5621
imp 5681 89
all 5682
imp 5683 89
mp 5646 2137 2137
intro 5685
intro 5686
mp 5648 2137 5687
intro 5688
dne 5689
mp 5643 2137 2137
intro 5691
intro 5692
mp 5645 5690 5693
intro 5694
dne 5695
spec 5642 17 5696
= 2000 2000
spec 5682 292 2137
refl 2000
law 5700
mp 5698 5699 5701
intro 5702
mp 5684 5697 5703
= 2005 2005
spec 5678 142 2137
refl 2005
law 5707
mp 5705 5706 5708
intro 5709
mp 5680 5704 5710
* 142 292
= 453 5712
imp 5713 89
all 5714
imp 5715 89
= 70 5712
imp 5717 89
all 5718
imp 5719 89
= 1162 5
imp 5721 89
all 5722
imp 5723 89
imp 1100 5724
imp 1187 5725
= 1129 17
imp 5727 89
all 5728
imp 5729 89
imp 1123 5470
imp 5730 5731
all 5732
spec 1962 17 2137
spec 5733 5 5734
spec 5726 5672 5735
= 453 5636
imp 5737 89
all 5738
imp 5739 89
= 453 5631
imp 5741 89
all 5742
imp 5743 89
* 292 664
= 59 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 576
imp 5656 5750
= 70 5636
imp 5752 89
all 5753
imp 5754 89
all 5751
imp 5756 89
imp 5755 5757
= 70 5631
imp 5759 89
all 5760
imp 5761 89
imp 5758 89
imp 5763 89
imp 5762 5764
mp 5763 2137 2137
intro 5766
intro 5767
mp 5765 2137 5768
intro 5769
dne 5770
mp 5756 2137 2137
intro 5772
intro 5773
mp 5758 5771 5774
intro 5775
dne 5776
spec 5751 17 5777
mp 5744 5778 2137
mp 5740 5779 2137
mp 457 5736 5780
* 292 657
= 59 5782
imp 5783 89
all 5784
imp 5785 89
* 292 17
* 5787 1
= 5788 1127
imp 5789 89
all 5790
imp 5791 89
imp 1123 5792
* 5413 1
= 5794 2297
imp 5795 89
all 5796
imp 5797 89
imp 1123 5798
all 5799
spec 1971 127 2137
spec 5800 1 5801
spec 5793 142 5802
imp 2168 1990
imp 2233 5804
= 1129 657
imp 5806 89
all 5807
imp 5808 89
all 5805
imp 5810 89
imp 5809 5811
= 1129 664
imp 5813 89
all 5814
imp 5815 89
imp 5812 89
imp 5817 89
imp 5816 5818
mp 5817 2137 2137
intro 5820
intro 5821
mp 5819 2137 5822
intro 5823
dne 5824
mp 5810 2137 2137
intro 5826
intro 5827
mp 5812 5825 5828
intro 5829
dne 5830
spec 5805 1 5831
* 1160 1
= 5833 5631
imp 5834 89
all 5835
imp 5836 89
imp 1917 89
imp 5792 1123
imp 2128 5839
= 292 0
imp 5841 89
imp 5798 1123
imp 5842 5843
all 5844
spec 1977 127 2137
spec 5845 1 5846
spec 5840 657 5847
mp 5838 5848 2137
= 1 1160
refl 453
law 5851
subst 5850 453 5 2137 5852
mp 5762 2137 2137
intro 5854
intro 5855
mp 5765 2137 5856
intro 5857
dne 5858
subst 5656 5 453 5853 5859
mp 5837 5849 5860
mp 2168 5832 5861
= 5833 5636
imp 5863 89
all 5864
imp 5865 89
spec 5840 292 5847
mp 5838 5867 2137
mp 5755 2137 2137
intro 5869
intro 5870
mp 5758 5771 5871
intro 5872
dne 5873
subst 5749 5 453 5853 5874
mp 5866 5868 5875
mp 1990 5862 5876
mp 528 5803 5877
subst 5786 453 5 2137 5878
mp 5720 5781 5879
mp 5716 2137 5880
intro 5881
gen 5882
mp 1099 5711 5883
intro 5884
dne 5885
mp 5676 2137 5886
intro 5887
gen 5888
mp 5651 5671 5889
intro 5890
dne 5891
mp 2014 2137 5892
intro 5893
* 5 17
= 1 2010
= 5574 0
spec 49 17 2137
subst 5897 0 5 5202 5898
refl 5895
law 5900
subst 5896 5895 0 5899 5901
spec 102 1 2137
subst 1123 0 5895 5902 5903
mp 2014 2137 5904
intro 5905
mp 5183 5894 5906
intro 5907
dne 5908
intro 5909
intro 5910
intro 5911
gen 5912
gen 5913
gen 5914
gen 5915
gen 5916
mp 2022 5620 5917
intro 5918
spec 455 1 2137
= 142 208
imp 5921 89
all 5922
spec 213 127 2137
mp 5838 5924 2137
= 163 17
* 163 208
= 5927 235
* 161 208
* 127 208
= 5929 5930
= 161 127
imp 5931 5932
* 3086 208
= 5934 236
= 3086 5
imp 5935 5936
all 5937
spec 244 163 2137
spec 5938 17 5939
spec 5933 1 5940
* 161 1
= 5942 453
* 161 292
= 5944 1
* 1864 5
* 5402 17
= 5947 1
= 1129 2449
spec 66 142 2137
spec 5949 17 5950
subst 5948 161 2005 5951 2137
* 5 5672
= 1 5947
* 5672 5
* 5712 17
= 5956 1
* 127 5669
* 142 2000
= 5959 1
* 5668 142
* 2005 1
* 17 1162
= 5962 5963
* 163 1
* 127 59
= 5965 5966
all 5967
spec 86 5 2137
spec 5968 127 5969
spec 5964 142 5970
* 163 142
= 5944 2449
* 1 142
= 1162 5974
spec 66 127 2137
spec 5975 5 5976
refl 5972
law 5978
subst 5973 163 5668 5977 5979
= 1 5944
* 142 70
= 5942 5982
* 1127 1
* 292 59
= 5984 5985
all 5986
spec 86 127 2137
spec 5987 5 5988
spec 5983 142 5989
subst 5981 5972 5958 5990 5979
subst 5960 5972 5961 5980 5991
subst 5960 5961 5953 5971 5992
* 127 1160
* 142 5787
= 5995 1162
spec 5949 5 5950
refl 5994
law 5998
subst 5996 1160 5669 5997 5999
* 5712 1
* 142 1129
= 6001 6002
spec 5987 142 5988
spec 6003 5 6004
subst 5957 5994 5958 6000 6005
subst 5957 5958 5953 5993 6006
= 5947 5571
spec 5949 127 5950
refl 5946
law 6010
subst 6008 1864 5672 6009 6011
subst 5948 5955 5953 6007 6012
subst 5954 5946 5953 6013 6011
subst 5945 5961 5953 5971 5980
subst 5945 5953 5946 6014 6015
subst 5945 5946 2005 5952 6016
subst 5943 142 208 2137 6017
mp 5928 5941 6018
mp 5926 2137 6019
intro 6020
gen 6021
mp 5923 5925 6022
intro 6023
dne 6024
mp 1120 5920 6025
intro 6026
mp 457 2137 6027
intro 6028
gen 6029
mp 1967 2137 6030
intro 6031
dne 6032
intro 6033
intro 6034
gen 6035
gen 6036
gen 6037
mp 1978 5919 6038
intro 6039
* 1864 1
= 6041 161
imp 6042 89
all 6043
imp 6044 89
spec 6043 1 2137
= 5946 1
* 127 70
* 142 163
= 6049 1162
refl 6048
law 6051
subst 6050 70 5 2137 6052
* 1 2010
= 1 6049
= 6049 1
* 127 5571
* 142 5668
= 6058 1
* 1 509
* 5 1864
= 6061 59
spec 5975 17 5976
refl 6060
law 6064
subst 6062 509 2010 6063 6065
* 5574 17
* 5669 1
* 5 1162
= 6068 6069
spec 86 1 2137
spec 85 127 6071
spec 6070 17 6072
* 453 17
* 1160 127
= 6075 5574
spec 5975 1 5976
refl 6074
law 6078
subst 6076 453 5574 6077 6079
= 1 6075
* 142 59
= 5833 6082
spec 5987 1 5988
spec 6083 17 6084
subst 6081 6074 6057 6085 6079
subst 6059 6074 6067 6080 6086
subst 6059 6067 6060 6073 6087
subst 6059 6060 6054 6066 6088
subst 6050 70 5571 5577 6052
subst 6056 6057 6054 6089 6090
subst 6055 6048 6054 6091 6052
* 2010 1
= 5955 1
* 17 5574
= 5958 1
* 5571 127
* 5668 1
* 5 453
= 6098 6099
spec 85 17 6071
spec 6100 127 6101
* 70 127
= 5972 5974
refl 6103
law 6105
subst 6104 70 5571 5577 6106
= 1 5972
all 6083
spec 86 17 2137
spec 6109 1 6110
spec 5967 127 6111
subst 6108 6103 6095 6112 6106
subst 6096 6103 6097 6107 6113
subst 6096 6097 6054 6102 6114
* 17 453
= 5994 453
refl 6116
law 6118
subst 6117 453 5574 6077 6119
* 5672 1
* 127 1162
= 6121 6122
spec 6109 127 6110
spec 6123 1 6124
subst 6094 6116 6095 6120 6125
subst 6094 6095 6054 6115 6126
= 5946 64
refl 1964
law 6129
subst 6128 509 2010 6063 6130
subst 6047 6093 6054 6127 6131
subst 6047 6054 6048 6092 6132
subst 6047 6048 163 6053 6133
mp 1965 6046 6134
intro 6135
mp 6045 2137 6136
intro 6137
gen 6138
mp 1122 2137 6139
intro 6140
dne 6141
intro 6142
gen 6143
gen 6144
gen 6145
mp 1972 6040 6146
intro 6147
= 1162 17
imp 6149 89
all 6150
imp 6151 89
= 1129 127
imp 6153 89
all 6154
imp 6155 89
= 6082 17
spec 6154 59 2137
* 292 69
= 6159 1
* 5787 5
= 6161 1
= 6161 64
refl 5833
law 6164
subst 6163 1160 127 2137 6165
subst 6162 453 17 2137 6166
= 1 6161
* 292 70
= 5788 6169
* 2297 1
* 657 59
= 6171 6172
all 6173
spec 86 142 2137
spec 6174 5 6175
spec 6170 1 6176
subst 6168 5833 6082 6177 6165
subst 6160 5833 17 6167 6178
mp 6157 6158 6179
intro 6180
mp 6156 2137 6181
intro 6182
gen 6183
mp 456 2137 6184
intro 6185
dne 6186
mp 6152 2137 6187
intro 6188
gen 6189
mp 456 2137 6190
intro 6191
dne 6192
intro 6193
intro 6194
gen 6195
gen 6196
gen 6197
mp 1963 6148 6198
intro 6199
= 25 17
imp 6201 89
all 6202
imp 6203 89
= 128 127
imp 6205 89
all 6206
imp 6207 89
imp 2136 89
all 6209
imp 6210 89
imp 6208 6211
= 25 142
imp 6213 89
all 6214
imp 6215 89
imp 6216 1952
all 6217
spec 1955 5 2137
spec 6218 5 6219
spec 6212 1 6220
spec 107 5 2137
mp 6204 6221 6222
gen 6223
gen 6224
mp 1958 6200 6225
intro 6226
= 25 279
imp 6228 89
all 6229
imp 6230 89
imp 6231 1952
all 6232
all 6233
imp 1955 6234
all 6235
= 25 0
imp 6237 89
all 6238
imp 6239 89
imp 6240 1952
all 6241
all 6242
ind 1955
imp 576 1764
all 6245
imp 6246 89
imp 92 6247
imp 6248 89
imp 6249 89
imp 483 6250
imp 6251 89
spec 1950 1 2137
= 70 17
imp 6254 89
all 6255
imp 6256 89
imp 576 576
imp 483 6258
all 6259
imp 6260 89
imp 6257 6261
imp 6262 89
imp 6263 89
imp 1123 6264
imp 6265 89
spec 1091 5 2137
mp 6240 6267 2137
subst 1809 5 0 6268 4352
spec 1772 1 2137
subst 6266 0 5 6269 6270
mp 6252 6253 6271
intro 6272
intro 6273
gen 6274
gen 6275
mp 6243 6244 6276
imp 1788 4492
= 1791 17
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
imp 583 6283
imp 6284 89
imp 638 6285
imp 6286 89
imp 6278 6287
imp 6288 89
imp 6289 89
all 6290
spec 1826 1 2137
spec 1825 5 6292
imp 1943 89
all 6294
imp 6295 89
imp 1213 89
all 6297
= 25 292
imp 6299 89
all 6300
imp 6301 89
imp 6302 1952
= 25 657
imp 6304 89
all 6305
imp 6306 89
imp 6307 1952
all 6308
spec 6309 1 2137
spec 6303 17 6310
= 7 706
imp 6312 89
all 6313
imp 6314 89
spec 467 1 2137
spec 466 127 6316
= 128 706
imp 6318 89
all 6319
imp 6320 89
imp 780 201
imp 1923 6322
= 810 17
imp 6324 89
all 6325
imp 6326 89
= 810 5
imp 6328 89
all 6329
imp 6330 89
imp 123 6331
imp 6327 6332
all 6333
spec 140 208 2137
spec 6334 17 6335
spec 6323 279 6336
mp 6286 2137 2137
intro 6338
intro 6339
mp 6288 2137 6340
intro 6341
dne 6342
= 0 17
imp 6344 89
= 2 127
imp 6346 89
all 6347
imp 6348 89
spec 5300 17 5301
spec 112 17 2137
mp 6349 6350 6351
subst 206 0 17 2137 5306
mp 1788 2137 6353
intro 6354
mp 6345 6352 6355
mp 638 6343 6356
mp 583 2137 2137
intro 6358
intro 6359
mp 6284 6357 6360
intro 6361
dne 6362
mp 583 6337 6363
mp 6321 6364 2137
mp 6315 6317 6365
mp 524 6311 6366
imp 4393 89
all 6368
imp 6369 89
spec 6368 1 2137
= 17 127
imp 2127 6372
= 246 292
imp 6374 89
all 6375
imp 6376 89
+ 1129 127
= 6378 142
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 1863 6383
imp 6384 89
imp 6377 6385
imp 6386 89
imp 6373 6387
imp 6388 89
imp 3943 4393
imp 6389 6390
= 5 142
imp 5841 6392
= 246 657
imp 6394 89
all 6395
imp 6396 89
+ 3765 17
= 6398 292
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 828 6403
imp 6404 89
imp 6397 6405
imp 6406 89
imp 6393 6407
imp 6408 89
imp 2168 3935
all 6410
imp 6411 89
imp 528 6412
imp 6413 89
imp 6414 89
imp 1990 6415
imp 6416 89
imp 4002 6417
imp 6409 6418
all 6419
= 657 0
imp 6421 1918
= 246 664
imp 6423 89
all 6424
imp 6425 89
= 184 664
imp 6427 89
all 6428
imp 6429 89
+ 2434 17
= 6431 127
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
imp 6430 6436
imp 6437 89
imp 6426 6438
imp 6439 89
imp 6422 6440
imp 6441 89
imp 2233 1075
all 6443
imp 6444 89
imp 576 6445
imp 6446 89
imp 6447 89
imp 2168 6448
imp 6449 89
imp 2291 6450
imp 6442 6451
all 6452
all 6453
spec 1948 127 2137
spec 6454 17 6455
spec 6420 5 6456
spec 6391 1 6457
mp 1935 6458 2137
mp 1213 6459 2137
mp 1943 6371 6460
intro 6461
mp 6370 2137 6462
intro 6463
gen 6464
mp 6298 6367 6465
intro 6466
dne 6467
mp 6296 2137 6468
intro 6469
gen 6470
mp 6291 6293 6471
intro 6472
dne 6473
mp 1952 2137 6474
intro 6475
subst 6266 0 5 5202 6270
mp 6252 6253 6477
intro 6478
mp 1952 2137 6479
intro 6480
mp 5183 6476 6481
intro 6482
dne 6483
intro 6484
gen 6485
gen 6486
intro 6487
gen 6488
mp 6236 6277 6489
mp 1956 6227 6490
intro 6491
imp 3974 4393
imp 1990 1066
all 6494
imp 6495 89
imp 483 6496
imp 6497 89
imp 6498 89
imp 528 6499
imp 6500 89
imp 576 3935
all 6502
imp 6503 89
imp 528 6504
imp 6505 89
imp 6506 89
imp 483 6507
imp 6508 89
imp 6501 6509
all 6510
spec 1086 17 2137
spec 6511 127 6512
spec 6493 1 6513
= 5085 5120
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 3943 3974
imp 6521 6522
+ 292 3977
= 6524 3979
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 528 2265
all 6532
imp 6533 89
imp 1990 6534
imp 6535 89
imp 6536 89
imp 642 6537
imp 6538 89
imp 6539 4002
imp 6531 6540
all 6541
spec 4026 5 4027
spec 6542 17 6543
spec 6523 1 6544
imp 2127 1789
+ 1129 5
= 6547 142
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
imp 1873 6552
imp 6553 89
imp 6377 6554
imp 6555 89
imp 6546 6556
imp 6557 89
imp 6558 5127
= 1 142
imp 1808 6560
= 1811 292
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
imp 539 6566
imp 6567 89
imp 440 6568
imp 6569 89
imp 6561 6570
imp 6571 89
+ 657 453
= 1111 6573
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6572 6580
all 6581
spec 1915 17 2137
spec 6582 127 6583
spec 6559 5 6584
mp 1935 6585 2137
mp 5084 6545 6586
mp 1213 6587 2137
mp 1205 6514 6588
intro 6589
intro 6590
gen 6591
gen 6592
gen 6593
gen 6594
mp 1949 6492 6595
intro 6596
imp 1788 206
= 5256 142
imp 6599 89
imp 1832 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 638 6605
imp 6606 89
imp 6598 6607
imp 6608 89
imp 6609 89
all 6610
= 1774 292
imp 6612 89
imp 583 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 440 6618
imp 6619 89
imp 1850 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
spec 1858 17 2137
spec 6625 5 6626
+ 292 1162
= 1161 6628
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
spec 6633 1 2137
+ 5 70
+ 127 4580
= 6637 6638
spec 1907 0 2137
= 1111 1
+ 163 17
= 6642 1
+ 142 4040
= 1 6644
= 6644 1
= 6644 143
refl 6638
law 6648
subst 6647 4580 0 4595 6649
subst 6646 2827 127 4360 6650
subst 6645 6638 127 6651 6649
= 5 127
imp 1788 6653
+ 453 17
= 6655 142
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 885 6660
imp 6661 89
imp 638 6662
imp 6663 89
imp 6654 6664
imp 6665 89
imp 1917 1808
= 162 292
imp 6668 89
imp 1873 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 520 6674
imp 6675 89
imp 6667 6676
imp 6677 89
imp 1917 6560
+ 1162 5
= 6680 292
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
imp 1832 6685
imp 6686 89
imp 520 6687
imp 6688 89
imp 6679 6689
imp 6690 89
imp 6691 6599
imp 6678 6692
imp 2127 1808
= 7 657
imp 6695 89
all 6696
imp 6697 89
+ 5787 1
= 6699 657
imp 6700 89
imp 6698 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 6377 6706
imp 6707 89
imp 6694 6708
imp 6709 89
imp 2127 2451
= 6547 657
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 1873 6716
imp 6717 89
imp 6377 6718
imp 6719 89
imp 6711 6720
imp 6721 89
imp 6722 1875
imp 6710 6723
all 6724
= 1833 664
imp 6726 89
imp 1832 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 638 6732
imp 6733 89
imp 1828 6734
imp 6735 89
= 1 657
imp 1788 6737
= 1791 664
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 583 6743
imp 6744 89
imp 638 6745
imp 6746 89
imp 6738 6747
imp 6748 89
= 1774 657
imp 6749 6750
imp 6736 6751
all 6752
all 6753
spec 1903 127 2137
spec 6754 17 6755
spec 6725 1 6756
spec 6693 5 6757
mp 6609 6758 2137
mp 6666 6759 2137
subst 6643 127 6638 6652 6760
+ 5571 5
= 1 6642
= 6642 42
refl 1811
law 6765
subst 6764 70 5571 5577 6766
subst 6763 1811 6762 6767 6766
+ 5 5571
= 25 42
spec 15 5 2137
spec 6770 5571 6771
= 1111 25
refl 6637
law 6774
subst 6773 70 5571 5577 6775
subst 6641 6769 6762 6772 6776
subst 6641 6762 1811 6768 6777
subst 6641 1811 6638 6761 6778
mp 6639 6640 6779
intro 6780
mp 1909 6636 6781
intro 6782
mp 6635 2137 6783
intro 6784
gen 6785
mp 6611 6627 6786
intro 6787
dne 6788
intro 6789
gen 6790
gen 6791
gen 6792
mp 1916 6597 6793
intro 6794
imp 1917 1788
+ 1864 1
= 6797 292
imp 6798 89
imp 1873 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 520 6804
imp 6805 89
imp 6796 6806
imp 6807 89
imp 6691 1837
imp 6808 6809
imp 520 6810
imp 6722 1878
imp 6710 6812
imp 6377 6813
all 6814
imp 6750 89
imp 583 6816
imp 6817 89
imp 6749 6818
imp 6736 6819
imp 638 6820
all 6821
all 6822
spec 1897 127 2137
spec 6823 17 6824
spec 6815 5 6825
spec 6811 1 6826
mp 638 6827 6356
mp 1844 6828 2137
mp 1802 6829 2137
mp 1775 2137 2137
intro 6831
intro 6832
mp 1777 6830 6833
intro 6834
dne 6835
mp 1775 2137 6836
intro 6837
= 603 1
mp 1790 2137 2137
intro 6840
intro 6841
mp 1801 2137 6842
intro 6843
dne 6844
mp 1788 6845 2137
spec 3 1 2137
= 603 13
= 509 1
spec 49 5 2137
= 509 5571
refl 69
law 6852
subst 6851 17 0 2137 6853
subst 6849 5240 0 6850 6854
refl 1774
law 6856
subst 6848 69 0 6855 6857
subst 6839 2 1 6847 6858
subst 6839 1 127 6846 6859
mp 1775 2137 6860
intro 6861
mp 1973 6838 6862
intro 6863
dne 6864
intro 6865
intro 6866
gen 6867
gen 6868
gen 6869
gen 6870
mp 1904 6795 6871
intro 6872
mp 1841 2137 2137
intro 6874
intro 6875
mp 1843 2137 6876
intro 6877
dne 6878
mp 638 6879 2137
= 603 142
imp 6881 89
imp 1923 6882
imp 6883 89
= 1924 292
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 1923 6889
imp 6890 89
imp 1863 6886
imp 6892 89
+ 5402 1
= 6894 657
imp 6895 89
imp 6698 6896
imp 6897 89
= 127 1
imp 1918 89
imp 6899 6900
+ 1864 5
= 6902 292
imp 6903 89
imp 656 6904
imp 6905 89
= 810 657
imp 6907 89
all 6908
imp 6909 89
+ 5402 17
= 6911 657
imp 6912 89
imp 6910 6913
imp 6914 89
+ 1127 1
= 6916 657
imp 6917 89
imp 6698 6918
imp 6919 89
= 142 5
imp 6921 1881
imp 6922 89
imp 6920 6923
imp 6915 6924
= 707 664
imp 6926 89
all 6927
imp 6928 89
* 657 292
+ 6930 127
= 6931 664
imp 6932 89
imp 6929 6933
imp 6934 89
= 7 664
imp 6936 89
all 6937
imp 6938 89
+ 2297 1
= 6940 664
imp 6941 89
imp 6939 6942
imp 6943 89
= 292 5
imp 6899 89
imp 6945 6946
imp 6947 89
imp 6944 6948
imp 6935 6949
all 6950
= 810 835
imp 6952 89
all 6953
imp 6954 89
* 664 657
+ 6956 17
= 6957 835
imp 6958 89
imp 6955 6959
imp 6960 89
= 7 835
imp 6962 89
all 6963
imp 6964 89
+ 3977 1
= 6966 835
imp 6967 89
imp 6965 6968
imp 6969 89
= 657 5
imp 6971 1881
imp 6972 89
imp 6970 6973
imp 6961 6974
all 6975
all 6976
= 810 868
imp 6978 89
all 6979
imp 6980 89
+ 2326 17
= 6982 868
imp 6983 89
imp 6981 6984
imp 6985 89
= 7 868
imp 6987 89
all 6988
imp 6989 89
+ 2315 1
= 6991 868
imp 6992 89
imp 6990 6993
imp 6994 89
imp 6995 1883
imp 6986 6996
all 6997
all 6998
all 6999
= 1865 2353
imp 7001 89
imp 1863 7002
imp 7003 89
= 1874 2353
imp 7005 89
imp 1873 7006
imp 7007 89
imp 7008 1883
imp 7004 7009
all 7010
all 7011
all 7012
all 7013
spec 1890 292 2137
spec 7014 142 7015
spec 7000 127 7016
spec 6977 5 7017
spec 6951 1 7018
spec 6925 17 7019
mp 6906 7020 2137
mp 6893 7021 2137
mp 1918 2137 2137
intro 7023
intro 7024
mp 6901 7022 7025
intro 7026
dne 7027
subst 6898 5 17 7028 2137
intro 7029
mp 1863 2137 2137
mp 6885 7031 2137
intro 7032
mp 6893 7030 7033
mp 1869 2137 7034
intro 7035
gen 7036
mp 6887 2137 7037
intro 7038
dne 7039
intro 7040
mp 6888 2137 2137
intro 7042
intro 7043
mp 6890 2137 7044
intro 7045
dne 7046
mp 6888 7041 7047
intro 7048
mp 1923 2137 2137
intro 7050
intro 7051
mp 6890 2137 7052
intro 7053
dne 7054
mp 1923 7049 7055
intro 7056
imp 1917 6392
imp 520 6891
imp 7059 89
imp 7058 7060
mp 7059 2137 2137
intro 7062
intro 7063
mp 7061 2137 7064
intro 7065
dne 7066
mp 520 7067 2137
mp 6891 7057 7068
intro 7069
mp 1834 2137 2137
intro 7071
intro 7072
mp 1836 2137 7073
intro 7074
dne 7075
mp 1834 7070 7076
intro 7077
mp 1832 2137 2137
intro 7079
intro 7080
mp 1836 2137 7081
intro 7082
dne 7083
mp 1832 7078 7084
intro 7085
mp 1837 7086 2137
mp 6884 2137 7087
intro 7088
gen 7089
mp 1839 6880 7090
intro 7091
dne 7092
intro 7093
intro 7094
intro 7095
gen 7096
gen 7097
gen 7098
gen 7099
mp 1898 6873 7100
intro 7101
spec 498 142 2137
= 246 279
imp 7104 89
all 7105
imp 7106 89
= 246 706
imp 7108 89
all 7109
imp 7110 89
= 707 5
imp 7112 89
all 7113
imp 7114 89
imp 7115 444
imp 7111 7116
imp 123 444
imp 440 7118
all 7119
spec 140 51 2137
spec 7120 183 7121
spec 7117 142 7122
imp 112 359
spec 190 0 2137
spec 7124 17 7125
mp 6349 7126 6351
mp 7107 7123 7127
intro 7031
intro 7129
mp 1868 2137 7130
intro 7131
dne 7132
mp 1863 7128 7133
mp 6377 7103 7134
= 142 17
imp 1879 89
imp 7136 7137
imp 7138 89
= 707 6
imp 7140 89
all 7141
imp 7142 89
* 208 142
+ 7144 127
= 7145 657
imp 7146 89
imp 7143 7147
imp 7148 89
* 208 17
+ 7150 5
= 7151 657
imp 7152 89
imp 188 7153
imp 7154 89
= 128 292
imp 7156 89
all 7157
imp 7158 89
= 5275 127
imp 7160 89
all 7161
imp 7162 89
+ 657 1
= 7164 5
imp 7165 89
all 7166
imp 7167 89
= 8 657
imp 7169 89
all 7170
imp 7171 89
imp 7172 2600
imp 7168 7173
spec 229 142 2137
spec 7174 17 7175
= 810 183
imp 7177 89
all 7178
imp 7179 89
* 6 127
+ 7181 17
= 7182 664
+ 58 142
= 7184 664
imp 7185 524
imp 7183 7186
imp 7180 7187
= 707 279
imp 7189 89
all 7190
imp 7191 89
* 183 5
+ 7193 127
= 7194 835
* 183 1
+ 7196 292
= 7197 835
imp 7198 219
imp 7195 7199
imp 7192 7200
all 7201
= 1554 706
imp 7203 89
all 7204
imp 7205 89
+ 2691 142
= 7207 868
= 732 868
imp 7209 219
imp 7208 7210
imp 7206 7211
all 7212
all 7213
= 714 2353
= 717 2353
imp 7216 219
imp 7215 7217
imp 712 7218
all 7219
all 7220
all 7221
= 714 1657
= 717 1657
imp 7224 219
imp 7223 7225
imp 712 7226
all 7227
all 7228
all 7229
all 7230
spec 726 657 2137
spec 7231 1 7232
spec 7222 5 7233
spec 7214 127 7234
spec 7202 17 7235
spec 7188 142 7236
mp 188 7237 2137
mp 7152 7238 2137
mp 7146 7239 2137
mp 7163 7176 7240
= 1554 183
imp 7242 89
all 7243
imp 7244 89
* 6 292
+ 7246 142
= 7247 664
+ 58 17
= 7249 664
imp 7250 7172
imp 7248 7251
imp 7245 7252
= 4076 279
imp 7254 89
all 7255
imp 7256 89
+ 7193 292
= 7258 835
+ 7196 127
= 7260 835
imp 7261 219
imp 7259 7262
imp 7257 7263
all 7264
= 2499 706
imp 7266 89
all 7267
imp 7268 89
+ 2691 657
= 7270 868
imp 7271 7210
imp 7269 7272
all 7273
all 7274
spec 7222 127 7233
spec 7275 5 7276
spec 7265 142 7277
spec 7253 17 7278
mp 7143 7279 2137
mp 7146 7280 2137
mp 7152 7281 2137
mp 7159 7241 7282
mp 7136 2137 7283
+ 7144 5
= 7145 7285
+ 1 142
= 7287 42
imp 7288 7136
+ 1 292
= 7290 13
imp 7291 6945
all 7292
spec 46 127 2137
spec 7293 5 7294
spec 7289 7144 7295
= 7247 1
= 664 1
= 7182 7249
subst 2451 142 17 7283 3708
refl 7151
law 7301
subst 7299 17 142 7300 7302
= 1 7182
subst 7304 7151 657 2137 7302
subst 7298 7151 7285 7303 7305
subst 7297 657 7285 7306 2137
mp 7286 7296 7307
mp 1879 7284 7308
intro 7309
intro 7310
mp 7152 2137 2137
intro 7312
intro 7313
mp 7154 2137 7314
intro 7315
dne 7316
mp 7152 7311 7317
intro 7318
mp 188 2137 2137
intro 7320
intro 7321
mp 7154 2137 7322
intro 7323
dne 7324
mp 188 7319 7325
intro 7326
+ 5574 17
= 7328 664
imp 7329 89
imp 6331 7330
imp 7331 89
subst 7332 292 208 2137 2137
mp 7155 7327 7333
intro 7334
mp 7146 2137 2137
intro 7336
intro 7337
mp 7148 2137 7338
intro 7339
dne 7340
mp 7146 7335 7341
intro 7342
mp 7143 2137 2137
intro 7344
intro 7345
mp 7148 2137 7346
intro 7347
dne 7348
mp 7143 7343 7349
intro 7350
= 1554 5
imp 7352 89
all 7353
imp 7354 89
+ 2449 142
= 7356 664
imp 7357 89
imp 7355 7358
imp 7359 89
subst 7360 292 208 2137 2137
mp 7149 7351 7361
mp 7139 2137 7362
intro 7363
gen 7364
mp 2140 7135 7365
intro 7366
dne 7367
intro 7368
intro 7369
gen 7370
gen 7371
gen 7372
gen 7373
gen 7374
gen 7375
mp 1891 7102 7376
intro 7377
= 1774 142
imp 7379 89
imp 583 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 444 7388
spec 1786 5 2137
spec 7389 1 7390
mp 444 7391 5310
imp 6611 89
imp 1917 206
imp 1878 89
all 7395
imp 7396 89
imp 520 7397
imp 7398 89
imp 7394 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
spec 7402 5 2137
imp 1837 6808
imp 1878 6710
all 7407
imp 6818 6736
all 7409
all 7410
spec 1848 127 2137
spec 7411 17 7412
spec 7408 5 7413
spec 7406 1 7414
mp 1778 7415 2137
mp 1844 7405 7416
intro 7417
mp 7404 2137 7418
intro 7419
gen 7420
mp 1780 2137 7421
intro 7422
dne 7423
mp 7393 2137 7424
intro 7425
gen 7426
mp 1783 7392 7427
intro 7428
dne 7429
mp 1857 2137 7430
intro 7431
= 0 0
imp 206 7433
* 5 0
+ 7435 1
= 7436 17
imp 7437 89
imp 539 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 444 7443
imp 7444 89
imp 7434 7445
imp 7446 89
spec 1855 0 2137
intro 5306
mp 7434 2137 7449
imp 444 5298
spec 204 0 2137
spec 7451 1 7452
mp 444 7453 2137
mp 5297 7454 5221
intro 7455
dne 7456
intro 7457
mp 7444 7450 7458
intro 7459
mp 7447 7448 7460
intro 7461
mp 1857 2137 7462
intro 7463
mp 207 7432 7464
intro 7465
dne 7466
gen 7467
gen 7468
mp 1859 7378 7469
intro 7470
spec 7451 17 7452
= 246 183
imp 7473 89
all 7474
imp 7475 89
imp 201 444
imp 7476 7477
spec 7120 208 7121
spec 7478 17 7479
spec 7124 1 7125
mp 112 7481 5303
mp 359 7480 7482
mp 1777 2137 6360
intro 7484
dne 7485
mp 583 7483 7486
mp 638 7472 7487
subst 1789 17 0 2137 4107
mp 6344 7488 7489
intro 7490
dne 7491
intro 7492
mp 1828 2137 7493
spec 1838 1 2137
mp 1778 7495 2137
intro 7496
intro 7497
mp 1841 7494 7498
intro 7499
intro 7500
gen 7501
gen 7502
gen 7503
gen 7504
mp 1849 7471 7505
intro 7506
imp 1802 89
all 7508
imp 7509 89
imp 6691 89
all 7511
imp 7512 89
spec 7511 1 2137
imp 1837 6691
imp 1878 6722
all 7516
imp 6818 6749
all 7518
all 7519
spec 1806 127 2137
spec 7520 17 7521
spec 7517 5 7522
spec 7515 1 7523
mp 1778 7524 2137
mp 1802 7514 7525
intro 7526
mp 7513 2137 7527
intro 7528
gen 7529
mp 1780 2137 7530
intro 7531
dne 7532
mp 7510 2137 7533
intro 7534
gen 7535
mp 1783 7392 7536
intro 7537
dne 7538
mp 1825 2137 7539
intro 7540
= 5 5
imp 206 7542
+ 59 17
= 7544 17
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 201 7549
imp 7550 89
imp 444 7551
imp 7552 89
imp 7543 7553
imp 7554 89
spec 1823 5 2137
intro 4352
mp 7543 2137 7557
mp 7552 7558 7458
intro 7559
mp 7555 7556 7560
intro 7561
mp 1825 2137 7562
intro 7563
mp 207 7541 7564
intro 7565
dne 7566
gen 7567
gen 7568
mp 1827 7507 7569
intro 7570
mp 1790 2137 7493
mp 583 2137 7486
spec 1793 5 2137
mp 1777 2137 6833
intro 7575
dne 7576
mp 1775 7574 7577
intro 7578
mp 1795 7573 7579
intro 7580
intro 7581
mp 1799 7572 7582
intro 7583
intro 7584
gen 7585
gen 7586
gen 7587
gen 7588
mp 1807 7571 7589
intro 7590
spec 498 1 2137
mp 444 7592 2137
imp 6605 89
all 7594
imp 7595 89
imp 6618 89
all 7597
imp 7598 89
subst 1809 5 208 2137 4352
= 7 183
imp 7601 89
all 7602
imp 7603 89
+ 7196 5
= 7605 142
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
imp 7604 7610
imp 7611 89
imp 7612 89
all 7613
spec 400 1 2137
spec 399 17 7615
+ 2691 1
= 7617 292
imp 7618 89
imp 6315 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
= 7 708
imp 7628 89
all 7629
imp 7630 89
+ 713 1
= 7632 657
imp 7633 89
imp 7631 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
spec 7640 1 2137
imp 731 7607
imp 7644 89
spec 7622 5 2137
mp 731 2137 2137
mp 7606 7647 2137
intro 7648
mp 7645 7646 7649
intro 7650
mp 7624 7643 7651
intro 7652
mp 7642 2137 7653
intro 7654
gen 7655
mp 7608 2137 7656
intro 7657
dne 7658
intro 7659
mp 7609 2137 2137
intro 7661
intro 7662
mp 7611 2137 7663
intro 7664
dne 7665
mp 7609 7660 7666
intro 7667
mp 7604 2137 2137
intro 7669
intro 7670
mp 7611 2137 7671
intro 7672
dne 7673
mp 7604 7668 7674
intro 7675
mp 7612 7676 2137
mp 7627 2137 7677
intro 7678
gen 7679
mp 7614 7616 7680
intro 7681
dne 7682
subst 7599 208 5 7600 7683
mp 7596 2137 7684
intro 7685
gen 7686
mp 211 7593 7687
intro 7688
dne 7689
intro 7690
gen 7691
gen 7692
mp 1787 7591 7693
intro 7694
mp 102 2137 5903
spec 92 1 2137
mp 92 2137 7697
intro 2137
intro 7699
gen 7700
mp 1766 7698 7701
intro 7702
mp 1769 7696 7703
intro 7704
gen 7705
mp 1773 7695 7706
intro 7707
+ 1657 981
s 7709
= 281 7710
imp 7711 89
all 7712
imp 7713 89
imp 7714 336
all 7715
all 7716
all 7717
+ 835 708
s 7719
s 7720
* 7721 5
s 7722
= 1672 7723
imp 7724 89
all 7725
imp 7726 89
* 1 7723
+ 7728 1670
= 17 7729
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
imp 7727 7734
imp 7735 89
imp 7736 89
imp 7718 7737
imp 7738 89
imp 7739 89
imp 278 7740
imp 7741 89
imp 7742 89
imp 261 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
s 7710
= 281 7752
imp 7753 89
all 7754
imp 7755 89
imp 7756 336
all 7757
all 7758
all 7759
s 7721
* 7761 5
s 7762
= 1719 7763
imp 7764 89
all 7765
imp 7766 89
* 1 7763
+ 7768 1717
= 17 7769
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 7767 7774
imp 7775 89
imp 7776 89
imp 7760 7777
imp 7778 89
imp 7779 89
imp 278 7780
imp 7781 89
imp 7782 89
imp 261 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
imp 7751 7792
imp 7793 89
imp 4453 7794
imp 1482 7795
all 7796
all 7797
imp 1757 7798
all 7799
+ 2353 0
s 7801
= 281 7802
imp 7803 89
all 7804
imp 7805 89
imp 7806 336
all 7807
all 7808
all 7809
* 657 142
+ 7811 3086
s 7812
+ 7813 1
+ 664 0
s 7815
s 7816
* 7817 5
s 7818
= 7814 7819
imp 7820 89
all 7821
imp 7822 89
* 1 7819
+ 7824 7812
= 17 7825
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 7823 7830
imp 7831 89
imp 7832 89
imp 7810 7833
imp 7834 89
imp 7835 89
imp 278 7836
imp 7837 89
imp 7838 89
imp 261 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
s 7802
= 281 7848
imp 7849 89
all 7850
imp 7851 89
imp 7852 336
all 7853
all 7854
all 7855
+ 1669 3127
s 7857
+ 7858 1
s 7817
* 7860 5
s 7861
= 7859 7862
imp 7863 89
all 7864
imp 7865 89
* 1 7862
+ 7867 7857
= 17 7868
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
imp 7866 7873
imp 7874 89
imp 7875 89
imp 7856 7876
imp 7877 89
imp 7878 89
imp 278 7879
imp 7880 89
imp 7881 89
imp 261 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
imp 7847 7891
imp 7892 89
imp 1275 7893
imp 4486 7894
all 7895
all 7896
ind 1757
+ 1657 0
s 7899
= 281 7900
imp 7901 89
all 7902
imp 7903 89
imp 7904 336
all 7905
all 7906
all 7907
+ 835 0
s 7909
s 7910
* 7911 5
s 7912
= 810 7913
imp 7914 89
all 7915
imp 7916 89
* 1 7913
+ 7918 127
= 17 7919
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
imp 7917 7924
imp 7925 89
imp 7926 89
imp 7908 7927
imp 7928 89
imp 7929 89
imp 278 7930
imp 7931 89
imp 7932 89
imp 261 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
+ 163 70
+ 161 163
= 1 7943
+ 1162 163
= 7945 127
spec 1247 5 2137
mp 4486 7947 2137
subst 1809 5 0 7948 4352
+ 4045 453
= 7950 127
+ 4045 4038
= 7952 1
+ 0 17
spec 3 17 2137
+ 0 4578
= 4373 2
refl 7956
law 7958
subst 7957 4578 17 4926 7959
+ 1 4038
= 7952 7961
+ 4040 4578
refl 7963
law 7964
subst 7962 4040 0 4363 7965
subst 7953 7956 7954 7960 7966
subst 7953 7954 17 7955 7967
subst 7951 51 1 4497 7968
subst 7946 0 5 7949 7969
refl 7942
law 7971
subst 7944 7942 17 7970 7972
+ 142 0
s 7974
= 708 1
+ 51 142
+ 292 0
s 7978
= 1 7979
= 7979 1
+ 142 51
= 5275 7290
spec 15 142 2137
spec 7983 51 7984
+ 292 51
= 1 7986
= 7986 1
= 7979 208
add0 142
law 7990
refl 7975
law 7992
subst 7989 7974 142 7991 7993
addS 142 0
law 7995
subst 7988 7975 706 7994 7996
refl 7982
law 7998
subst 7987 7982 706 7997 7999
subst 7981 706 7982 8000 7994
subst 7981 7982 7977 7985 8001
subst 7980 7975 7977 8002 7993
subst 7976 7982 7977 7985 8000
subst 7976 7977 7975 8003 8004
subst 4103 706 7975 8005 2137
subst 7941 17 7942 7973 8006
mp 7847 2137 8007
s 7900
= 281 8009
imp 8010 89
all 8011
imp 8012 89
imp 8013 336
all 8014
all 8015
all 8016
s 7911
* 8018 5
s 8019
= 810 8020
imp 8021 89
all 8022
imp 8023 89
* 1 8020
+ 8025 127
= 17 8026
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
imp 8024 8031
imp 8032 89
imp 8033 89
imp 8017 8034
imp 8035 89
imp 8036 89
imp 278 8037
imp 8038 89
imp 8039 89
imp 261 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
+ 127 17
+ 453 68
* 127 18
+ 1160 8051
= 1 8052
* 127 13
+ 1160 8054
= 8055 1519
* 127 2
+ 1162 8057
= 8058 1519
+ 0 51
* 127 8060
+ 4031 8061
= 8062 1
+ 17 127
= 1 1519
= 143 7287
spec 15 127 2137
spec 8066 17 8067
refl 8049
law 8069
subst 8065 8049 8064 8068 8070
* 17 8060
+ 127 8072
+ 142 8061
= 8074 143
= 8061 1
= 8061 453
spec 3 51 2137
refl 8072
law 8079
subst 8077 8060 51 8078 8080
subst 8076 4578 17 4926 8081
refl 8073
law 8083
subst 8075 8072 17 8082 8084
+ 1 8061
= 8062 8086
+ 4038 8072
refl 8088
law 8089
subst 8087 4038 127 4372 8090
subst 8063 8073 8049 8085 8091
subst 8063 8049 8064 8068 8092
subst 8063 8064 8049 8071 8093
subst 8059 51 1 4497 8094
subst 8056 0 5 7949 8095
refl 8050
law 8097
subst 8053 8050 8049 8096 8098
+ 664 657
s 8100
+ 8101 1
= 8102 2692
imp 8103 89
all 8104
imp 8105 89
+ 2697 8100
= 17 8107
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
imp 8106 8112
imp 8113 89
imp 8114 89
imp 2690 8115
imp 8116 89
imp 8117 89
imp 278 8118
imp 8119 89
imp 8120 89
imp 261 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
s 7975
= 994 1
+ 51 7977
s 7979
= 1 8133
= 8133 1
+ 7977 51
+ 51 292
+ 8137 51
= 8138 1
+ 51 7982
+ 51 7986
= 8141 246
refl 8140
law 8143
subst 8142 7982 7977 7985 8144
+ 8137 1
+ 51 5275
= 8146 8147
spec 2811 142 2812
spec 8148 51 8149
subst 8139 8140 8132 8145 8150
s 7977
= 1 8138
+ 7977 0
s 8154
+ 8137 0
s 8156
= 8157 208
add0 7977
law 8159
refl 8155
law 8161
subst 8158 8154 7977 8160 8162
addS 7977 0
law 8164
subst 8139 8155 8152 8163 8165
refl 8136
law 8167
subst 8153 8136 8152 8166 8168
= 8133 208
refl 8130
law 8171
subst 8170 7975 7977 8002 8172
subst 8135 8152 8136 8169 8173
subst 8135 8136 8132 8151 8174
subst 8134 8130 8132 8175 8172
= 994 208
refl 912
law 8178
subst 8177 706 7977 8004 8179
subst 8131 8152 8136 8169 8180
subst 8131 8136 8132 8151 8181
subst 8131 8132 8130 8176 8182
= 1554 3056
imp 8184 89
all 8185
imp 8186 89
+ 3061 292
= 17 8188
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 8187 8193
imp 8194 89
imp 8195 89
imp 3054 8196
imp 8197 89
imp 8198 89
imp 278 8199
imp 8200 89
imp 8201 89
imp 261 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
= 4076 3017
imp 8211 89
all 8212
imp 8213 89
+ 3022 657
= 17 8215
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
imp 8214 8220
imp 8221 89
imp 8222 89
imp 3015 8223
imp 8224 89
imp 8225 89
imp 278 8226
imp 8227 89
imp 8228 89
imp 261 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
= 2499 4121
imp 8238 89
all 8239
imp 8240 89
+ 4126 664
= 17 8242
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 8241 8247
imp 8248 89
imp 8249 89
imp 4119 8250
imp 8251 89
imp 8252 89
imp 278 8253
imp 8254 89
imp 8255 89
imp 261 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
+ 664 127
s 8265
+ 8266 1
= 8267 4801
imp 8268 89
all 8269
imp 8270 89
+ 4806 8265
= 17 8272
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
imp 8271 8277
imp 8278 89
imp 8279 89
imp 4798 8280
imp 8281 89
imp 8282 89
imp 278 8283
imp 8284 89
imp 8285 89
imp 261 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 4964 8294
imp 8264 8295
= 707 4186
imp 8297 89
all 8298
imp 8299 89
+ 4191 142
= 17 8301
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 8300 8306
imp 8307 89
imp 8308 89
imp 4184 8309
imp 8310 89
imp 8311 89
imp 278 8312
imp 8313 89
imp 8314 89
imp 261 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
= 810 4843
imp 8324 89
all 8325
imp 8326 89
+ 4848 127
= 17 8328
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
imp 8327 8333
imp 8334 89
imp 8335 89
imp 4841 8336
imp 8337 89
imp 8338 89
imp 278 8339
imp 8340 89
imp 8341 89
imp 261 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
= 1521 4882
imp 8351 89
all 8352
imp 8353 89
+ 4887 1519
= 17 8355
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
imp 8354 8360
imp 8361 89
imp 8362 89
imp 4879 8363
imp 8364 89
imp 8365 89
imp 278 8366
imp 8367 89
imp 8368 89
imp 261 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
imp 8350 8377
imp 8323 8378
all 8379
spec 1552 142 2137
spec 8380 127 8381
spec 8296 17 8382
mp 8237 8383 2137
mp 8210 8384 2137
subst 8129 912 8130 8183 8385
subst 8048 8049 8050 8099 8386
mp 7890 8008 8387
intro 8388
intro 8389
intro 8390
gen 8391
gen 8392
mp 7897 7898 8393
+ 2539 1358
s 8395
= 281 8396
imp 8397 89
all 8398
imp 8399 89
imp 8400 336
all 8401
all 8402
all 8403
* 835 292
+ 8405 1668
s 8406
+ 8407 1
+ 868 1327
s 8409
s 8410
* 8411 5
s 8412
= 8408 8413
imp 8414 89
all 8415
imp 8416 89
* 1 8413
+ 8418 8406
= 17 8419
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
imp 8417 8424
imp 8425 89
imp 8426 89
imp 8404 8427
imp 8428 89
imp 8429 89
imp 278 8430
imp 8431 89
imp 8432 89
imp 261 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
s 8396
= 281 8442
imp 8443 89
all 8444
imp 8445 89
imp 8446 336
all 8447
all 8448
all 8449
* 835 142
+ 292 142
* 664 8452
+ 8451 8453
s 8454
+ 8455 1
s 8411
* 8457 5
s 8458
= 8456 8459
imp 8460 89
all 8461
imp 8462 89
* 1 8459
+ 8464 8454
= 17 8465
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 8463 8470
imp 8471 89
imp 8472 89
imp 8450 8473
imp 8474 89
imp 8475 89
imp 278 8476
imp 8477 89
imp 8478 89
imp 261 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
imp 8441 8488
imp 8489 89
+ 2539 868
s 8491
= 281 8492
imp 8493 89
all 8494
imp 8495 89
imp 8496 336
all 8497
all 8498
all 8499
* 664 292
+ 2326 8501
s 8502
+ 8503 1
+ 868 657
s 8505
s 8506
* 8507 5
s 8508
= 8504 8509
imp 8510 89
all 8511
imp 8512 89
* 1 8509
+ 8514 8502
= 17 8515
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
imp 8513 8520
imp 8521 89
imp 8522 89
imp 8500 8523
imp 8524 89
imp 8525 89
imp 278 8526
imp 8527 89
imp 8528 89
imp 261 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
s 8492
= 281 8538
imp 8539 89
all 8540
imp 8541 89
imp 8542 336
all 8543
all 8544
all 8545
+ 127 292
* 664 8547
+ 8405 8548
s 8549
+ 8550 1
s 8507
* 8552 5
s 8553
= 8551 8554
imp 8555 89
all 8556
imp 8557 89
* 1 8554
+ 8559 8549
= 17 8560
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
imp 8558 8565
imp 8566 89
imp 8567 89
imp 8546 8568
imp 8569 89
imp 8570 89
imp 278 8571
imp 8572 89
imp 8573 89
imp 261 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
imp 8537 8583
imp 8584 89
+ 2614 3046
s 8586
= 281 8587
imp 8588 89
all 8589
imp 8590 89
imp 8591 336
all 8592
all 8593
all 8594
+ 2353 903
s 8596
s 8597
* 8598 5
s 8599
= 810 8600
imp 8601 89
all 8602
imp 8603 89
* 1 8600
+ 8605 127
= 17 8606
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 8604 8611
imp 8612 89
imp 8613 89
imp 8595 8614
imp 8615 89
imp 8616 89
imp 278 8617
imp 8618 89
imp 8619 89
imp 261 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
* 142 42
+ 5787 8629
+ 5787 1160
+ 1669 5787
= 1 8632
+ 1669 1129
* 292 4585
+ 1669 8635
= 8634 8636
refl 8630
law 8638
subst 8637 42 5 4923 8639
refl 8631
law 8641
subst 8633 8631 8630 8640 8642
* 868 657
+ 142 657
* 835 8645
+ 8644 8646
s 8647
+ 8648 1
= 8649 2692
imp 8650 89
all 8651
imp 8652 89
+ 2697 8647
= 17 8654
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
imp 8653 8659
imp 8660 89
imp 8661 89
imp 2690 8662
imp 8663 89
imp 8664 89
imp 278 8665
imp 8666 89
imp 8667 89
imp 261 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
+ 657 127
s 8677
s 8678
+ 657 279
s 8680
+ 664 142
s 8682
s 8683
= 8684 1
+ 127 657
+ 51 8686
+ 51 8687
+ 664 706
s 8689
= 1 8690
= 8690 1
+ 8687 51
+ 142 664
+ 51 8694
+ 8695 51
= 8696 1
+ 8686 51
+ 51 8698
+ 8694 51
+ 51 8700
= 8701 246
= 8700 1
+ 51 657
+ 127 8704
+ 142 246
+ 51 143
= 8706 8707
+ 292 8
+ 5 5275
= 8709 8710
all 8711
spec 34 127 2137
spec 8712 51 8713
spec 8708 657 8714
+ 657 51
+ 127 8716
+ 664 51
+ 142 8718
= 8719 143
+ 664 1
+ 1 664
= 8721 8722
spec 15 657 2137
spec 8723 51 8724
refl 8717
law 8726
subst 8720 8716 8704 8725 8727
+ 8694 1
+ 142 8721
= 8729 8730
+ 620 1
= 8732 8709
all 8733
spec 23 127 2137
spec 8734 657 8735
spec 8731 51 8736
subst 8703 8717 8705 8728 8737
subst 8703 8705 8687 8715 8738
refl 8699
law 8740
subst 8702 8698 8687 8739 8741
+ 8695 1
+ 51 8729
= 8743 8744
spec 2811 8686 2812
spec 8745 51 8746
subst 8697 8699 8688 8742 8747
s 8687
= 1 8696
+ 8687 0
s 8751
+ 8695 0
s 8753
= 8754 208
add0 8687
law 8756
refl 8752
law 8758
subst 8755 8751 8687 8757 8759
addS 8687 0
law 8761
subst 8697 8752 8749 8760 8762
refl 8693
law 8764
subst 8750 8693 8749 8763 8765
= 8690 208
= 8689 1
+ 657 2804
+ 664 7977
= 8770 1
+ 51 8677
+ 51 8682
= 8773 246
spec 8723 127 8724
refl 8772
law 8776
subst 8774 8677 8686 8775 8777
+ 664 246
+ 51 8721
= 8779 8780
+ 835 8
+ 835 1
+ 5 8783
= 8782 8784
all 8785
spec 34 657 2137
spec 8786 51 8787
spec 8781 127 8788
subst 8771 8772 8687 8778 8789
= 8689 8721
= 706 1
spec 8066 51 8067
= 1 7982
= 7982 1
= 7975 208
refl 2828
law 8797
subst 8796 2827 127 4360 8798
addS 127 0
law 8800
subst 8795 2828 279 8799 8801
refl 2822
law 8803
subst 8794 2822 279 8802 8804
subst 8792 2822 2804 8793 8805
refl 8680
law 8807
subst 8791 279 2804 8806 8808
subst 8768 8769 8687 8790 8809
refl 8681
law 8811
subst 8767 8680 8687 8810 8812
subst 8692 8749 8693 8766 8813
subst 8692 8693 8688 8748 8814
subst 8691 8681 8688 8815 8812
= 8684 208
= 8683 1
s 8686
= 1 8700
+ 8686 0
s 8821
+ 8694 0
s 8823
= 8824 208
add0 8686
law 8826
refl 8822
law 8828
subst 8825 8821 8686 8827 8829
addS 8686 0
law 8831
subst 8703 8822 8819 8830 8832
refl 8698
law 8834
subst 8820 8698 8819 8833 8835
= 8683 208
refl 8678
law 8838
subst 8837 8677 8686 8775 8839
subst 8818 8819 8698 8836 8840
subst 8818 8698 8687 8739 8841
refl 8679
law 8843
subst 8817 8678 8687 8842 8844
subst 8685 8749 8693 8766 8845
subst 8685 8693 8688 8748 8846
subst 8685 8688 8681 8816 8847
mp 8582 2137 2137
intro 8849
intro 8850
mp 8584 2137 8851
intro 8852
dne 8853
subst 8676 8679 8681 8848 8854
subst 8628 8630 8631 8643 8855
mp 8441 2137 8856
s 8587
= 281 8858
imp 8859 89
all 8860
imp 8861 89
imp 8862 336
all 8863
all 8864
all 8865
s 8598
* 8867 5
s 8868
= 810 8869
imp 8870 89
all 8871
imp 8872 89
* 1 8869
+ 8874 127
= 17 8875
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
imp 8873 8880
imp 8881 89
imp 8882 89
imp 8866 8883
imp 8884 89
imp 8885 89
imp 278 8886
imp 8887 89
imp 8888 89
imp 261 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
+ 1129 161
+ 8898 8630
* 142 18
+ 1127 8900
* 292 8049
+ 5413 8902
= 1 8903
* 292 128
+ 3765 8905
+ 2297 3086
+ 8907 8636
= 8906 8908
* 657 4585
+ 127 4585
* 292 8911
+ 8910 8912
= 8913 1
+ 2005 2000
+ 2005 8915
+ 2449 8916
+ 5974 8917
= 1 8908
= 8908 1
+ 2449 2005
+ 5974 8915
+ 8921 8922
+ 3711 5626
* 5 292
+ 5626 5621
+ 8925 8926
+ 8924 8927
= 8928 1
+ 5974 8916
+ 2449 8930
+ 8925 1
+ 3711 8932
+ 8925 3758
= 8933 8934
+ 3722 8
+ 5 3735
= 8936 8937
all 8938
spec 34 2449 2137
spec 8939 5974 8940
spec 8935 8916 8941
+ 2005 8922
+ 2449 8943
+ 5626 8927
+ 3711 8945
= 8946 3758
+ 5626 8932
+ 5626 1
+ 8925 8949
= 8948 8950
+ 5636 8
+ 5636 1
+ 5 8953
= 8952 8954
all 8955
spec 34 2005 2137
spec 8956 5974 8957
spec 8951 8915 8958
refl 8944
law 8960
subst 8947 8943 8930 8959 8961
+ 8924 1
+ 3711 8949
= 8963 8964
+ 3722 5
+ 8966 1
= 8967 8936
all 8968
spec 23 2449 2137
spec 8969 2005 8970
spec 8965 8922 8971
subst 8929 8944 8931 8962 8972
subst 8929 8931 8918 8942 8973
+ 8921 8630
+ 8924 8636
= 8976 8963
= 8636 1
+ 5974 2005
+ 2000 8979
+ 8925 5626
+ 5621 8981
= 8982 1
+ 2000 2005
+ 5974 8984
+ 5621 5626
+ 8925 8986
= 8987 8932
+ 5621 1
+ 1 5621
= 8989 8990
spec 15 2000 2137
spec 8991 2005 8992
refl 8985
law 8994
subst 8988 8984 8915 8993 8995
+ 5621 8932
+ 8925 8989
= 8997 8998
+ 5631 8
+ 5631 1
+ 5 9001
= 9000 9002
all 9003
spec 34 2000 2137
spec 9004 5974 9005
spec 8999 2005 9006
subst 8983 8985 8922 8996 9007
+ 2000 8629
+ 5621 8635
= 9010 8989
= 8635 1
+ 1162 161
+ 1127 3086
= 9014 1
+ 5974 161
+ 8925 3086
= 9017 8932
refl 9016
law 9019
subst 9018 161 2005 5951 9020
+ 1 3086
= 9014 9022
spec 5949 1 5950
refl 9013
law 9025
subst 9023 1162 5974 9024 9026
subst 9015 9016 8979 9021 9027
* 292 8
+ 1127 1129
= 9029 9030
* 657 8
+ 2297 3765
= 9032 9033
all 9034
spec 74 142 2137
spec 9035 1 9036
spec 9031 17 9037
subst 9012 9013 8979 9028 9038
refl 9009
law 9040
subst 9011 8629 8979 9039 9041
+ 1 8635
= 8636 9043
spec 3767 17 3768
subst 9044 5787 2000 9045 8639
subst 8978 9009 8980 9042 9046
subst 8978 8980 8922 9008 9047
refl 8975
law 9049
subst 8977 8630 8922 9048 9050
+ 1 8636
= 8908 9052
= 8907 1
+ 2449 161
+ 3711 3086
= 9056 3758
refl 9055
law 9058
subst 9057 161 2005 5951 9059
= 8907 9022
refl 8898
law 9062
subst 9061 1129 2449 3769 9063
subst 9054 9055 8921 9060 9064
refl 8899
law 9066
subst 9053 8898 8921 9065 9067
subst 8920 8975 8923 9051 9068
subst 8920 8923 8918 8974 9069
subst 8919 8899 8918 9070 9067
+ 2449 2000
+ 2005 2005
+ 5974 9073
+ 9072 9074
+ 3711 5621
+ 5626 5626
+ 8925 9077
+ 9076 9078
= 9079 1
+ 2000 9074
+ 2449 9081
+ 5621 9078
+ 3711 9083
= 9084 3758
= 9083 1
+ 2000 9073
+ 5974 9087
+ 5621 9077
+ 8925 9089
= 9090 8932
= 9089 1
+ 2005 8984
+ 5626 8986
= 9094 8949
refl 9093
law 9096
subst 9095 8984 8915 8993 9097
+ 5621 8949
+ 5626 8989
= 9099 9100
spec 9004 2005 9005
spec 9101 2005 9102
subst 9092 9093 8916 9098 9103
refl 9088
law 9105
subst 9091 9087 8916 9104 9106
spec 8999 9073 9006
subst 9086 9088 8930 9107 9108
refl 9082
law 9110
subst 9085 9081 8930 9109 9111
+ 9076 1
+ 3711 8989
= 9113 9114
spec 8969 2000 8970
spec 9115 9074 9116
subst 9080 9082 8931 9112 9117
subst 9080 8931 8918 8942 9118
+ 17 42
* 142 9120
+ 9072 9121
+ 9076 8912
= 9123 9113
= 8912 1
+ 17 17
+ 1 9126
* 142 9127
+ 127 127
+ 5 9129
* 292 9130
= 9131 1
* 142 9126
+ 1162 9133
* 292 9129
+ 1127 9135
= 9136 1
+ 5974 9133
+ 8925 9135
= 9139 8932
= 9135 1
+ 161 161
+ 3086 3086
= 9143 1
+ 2005 161
+ 5626 3086
= 9146 8949
refl 9145
law 9148
subst 9147 161 2005 5951 9149
= 9143 9022
refl 9142
law 9152
subst 9151 161 2005 5951 9153
subst 9144 9145 9073 9150 9154
+ 3086 1129
= 8905 9156
spec 9035 17 9036
spec 9157 17 9158
subst 9141 9142 9073 9155 9159
refl 9138
law 9161
subst 9140 9133 9073 9160 9162
+ 1 9135
= 9136 9164
refl 9134
law 9166
subst 9165 1162 5974 9024 9167
subst 9137 9138 9074 9163 9168
spec 9031 9126 9037
subst 9132 9134 9074 9169 9170
= 8912 1129
+ 127 8
+ 5 128
= 9173 9174
spec 2748 1 2749
spec 9175 17 9176
refl 9121
law 9178
subst 9172 9120 9127 9177 9179
subst 9125 9128 9074 9171 9180
refl 9122
law 9182
subst 9124 9121 9074 9181 9183
+ 1 8912
= 8913 9185
* 292 42
= 8910 1
+ 1129 5787
+ 2297 1669
= 9190 1
+ 2449 5787
+ 3711 1669
= 9193 3758
refl 9192
law 9195
subst 9194 5787 2000 9045 9196
+ 1 1669
= 9190 9198
refl 9189
law 9200
subst 9199 1129 2449 3769 9201
subst 9191 9192 9072 9197 9202
* 664 8
+ 3977 2434
= 9204 9205
all 9206
spec 74 292 2137
spec 9207 1 9208
spec 9034 17 9209
subst 9188 9189 9072 9203 9210
+ 9187 9121
refl 9212
law 9213
subst 9186 9187 9072 9211 9214
subst 8914 9122 9075 9184 9215
subst 8914 9075 8918 9119 9216
subst 8914 8918 8899 9071 9217
subst 8909 42 5 4923 9218
refl 8901
law 9220
subst 8904 8901 8899 9219 9221
* 835 657
+ 2352 9223
+ 9224 8647
s 9225
+ 9226 1
= 9227 2692
imp 9228 89
all 9229
imp 9230 89
+ 2697 9225
= 17 9232
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
imp 9231 9237
imp 9238 89
imp 9239 89
imp 2690 9240
imp 9241 89
imp 9242 89
imp 278 9243
imp 9244 89
imp 9245 89
imp 261 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
s 8679
s 8681
s 8684
= 9257 1
+ 51 8688
s 8690
= 1 9260
= 9260 1
+ 8688 51
+ 51 8695
+ 9264 51
= 9265 1
+ 51 8693
+ 51 8696
= 9268 246
refl 9267
law 9270
subst 9269 8693 8688 8748 9271
+ 9264 1
+ 51 8743
= 9273 9274
spec 2811 8687 2812
spec 9275 51 9276
subst 9266 9267 9259 9272 9277
s 8688
= 1 9265
+ 8688 0
s 9281
+ 9264 0
s 9283
= 9284 208
add0 8688
law 9286
refl 9282
law 9288
subst 9285 9281 8688 9287 9289
addS 8688 0
law 9291
subst 9266 9282 9279 9290 9292
refl 9263
law 9294
subst 9280 9263 9279 9293 9295
= 9260 208
refl 9256
law 9298
subst 9297 8681 8688 8815 9299
subst 9262 9279 9263 9296 9300
subst 9262 9263 9259 9278 9301
subst 9261 9256 9259 9302 9299
= 9257 208
refl 9255
law 9305
subst 9304 8679 8688 8847 9306
subst 9258 9279 9263 9296 9307
subst 9258 9263 9259 9278 9308
subst 9258 9259 9256 9303 9309
+ 2614 2353
s 9311
= 281 9312
imp 9313 89
all 9314
imp 9315 89
imp 9316 336
all 9317
all 9318
all 9319
s 9224
+ 9321 1
+ 2353 664
s 9323
s 9324
* 9325 5
s 9326
= 9322 9327
imp 9328 89
all 9329
imp 9330 89
* 1 9327
+ 9332 9224
= 17 9333
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
imp 9331 9338
imp 9339 89
imp 9340 89
imp 9320 9341
imp 9342 89
imp 9343 89
imp 278 9344
imp 9345 89
imp 9346 89
imp 261 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
s 9312
= 281 9356
imp 9357 89
all 9358
imp 9359 89
imp 9360 336
all 9361
all 9362
all 9363
s 9325
* 9365 5
s 9366
= 810 9367
imp 9368 89
all 9369
imp 9370 89
* 1 9367
+ 9372 127
= 17 9373
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
imp 9371 9378
imp 9379 89
imp 9380 89
imp 9364 9381
imp 9382 89
imp 9383 89
imp 278 9384
imp 9385 89
imp 9386 89
imp 261 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
s 9356
= 281 9396
imp 9397 89
all 9398
imp 9399 89
imp 9400 336
all 9401
all 9402
all 9403
+ 9224 127
s 9405
+ 9406 1
s 9365
* 9408 5
s 9409
= 9407 9410
imp 9411 89
all 9412
imp 9413 89
* 1 9410
+ 9415 9405
= 17 9416
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
imp 9414 9421
imp 9422 89
imp 9423 89
imp 9404 9424
imp 9425 89
imp 9426 89
imp 278 9427
imp 9428 89
imp 9429 89
imp 261 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9395 9438
imp 9355 9439
+ 2177 1657
s 9441
= 281 9442
imp 9443 89
all 9444
imp 9445 89
imp 9446 336
all 9447
all 9448
all 9449
* 1706 5
s 9451
= 707 9452
imp 9453 89
all 9454
imp 9455 89
* 1 9452
+ 9457 142
= 17 9458
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
imp 9456 9463
imp 9464 89
imp 9465 89
imp 9450 9466
imp 9467 89
imp 9468 89
imp 278 9469
imp 9470 89
imp 9471 89
imp 261 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
s 9442
= 281 9481
imp 9482 89
all 9483
imp 9484 89
imp 9485 336
all 9486
all 9487
all 9488
s 1706
* 9490 5
s 9491
= 810 9492
imp 9493 89
all 9494
imp 9495 89
* 1 9492
+ 9497 127
= 17 9498
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
imp 9496 9503
imp 9504 89
imp 9505 89
imp 9489 9506
imp 9507 89
imp 9508 89
imp 278 9509
imp 9510 89
imp 9511 89
imp 261 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
all 9518
imp 9519 89
s 9481
= 281 9521
imp 9522 89
all 9523
imp 9524 89
imp 9525 336
all 9526
all 9527
all 9528
s 9490
* 9530 5
s 9531
= 1521 9532
imp 9533 89
all 9534
imp 9535 89
* 1 9532
+ 9537 1519
= 17 9538
imp 9539 89
all 9540
imp 9541 89
imp 9542 89
imp 9536 9543
imp 9544 89
imp 9545 89
imp 9529 9546
imp 9547 89
imp 9548 89
imp 278 9549
imp 9550 89
imp 9551 89
imp 261 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 9520 9560
imp 9480 9561
all 9562
spec 1552 8678 2137
spec 9563 8898 9564
spec 9440 8630 9565
mp 8537 2137 2137
intro 9567
intro 9568
mp 8584 2137 9569
intro 9570
dne 9571
mp 8537 9566 9572
mp 8582 9573 8854
subst 9254 9255 9256 9310 9574
subst 8897 8899 8901 9222 9575
mp 8487 8857 9576
intro 9577
intro 9578
+ 2352 2326
s 9580
+ 9581 1
= 9582 9327
imp 9583 89
all 9584
imp 9585 89
+ 9332 9580
= 17 9587
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
imp 9586 9592
imp 9593 89
imp 9594 89
imp 9320 9595
imp 9596 89
imp 9597 89
imp 278 9598
imp 9599 89
imp 9600 89
imp 261 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
* 835 1519
+ 3855 9610
s 9611
+ 9612 1
= 9613 9367
imp 9614 89
all 9615
imp 9616 89
+ 9372 9611
= 17 9618
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
imp 9617 9623
imp 9624 89
imp 9625 89
imp 9364 9626
imp 9627 89
imp 9628 89
imp 278 9629
imp 9630 89
imp 9631 89
imp 261 9632
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
imp 9609 9641
imp 9642 89
imp 3084 9643
imp 3045 9644
* 2353 142
+ 9646 3855
s 9647
+ 9648 1
= 9649 9452
imp 9650 89
all 9651
imp 9652 89
+ 9457 9647
= 17 9654
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
imp 9653 9659
imp 9660 89
imp 9661 89
imp 9450 9662
imp 9663 89
imp 9664 89
imp 278 9665
imp 9666 89
imp 9667 89
imp 261 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
all 9674
imp 9675 89
* 868 1519
+ 2966 9677
s 9678
+ 9679 1
= 9680 9492
imp 9681 89
all 9682
imp 9683 89
+ 9497 9678
= 17 9685
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 9684 9690
imp 9691 89
imp 9692 89
imp 9489 9693
imp 9694 89
imp 9695 89
imp 278 9696
imp 9697 89
imp 9698 89
imp 261 9699
imp 9700 89
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
imp 9676 9708
imp 9709 89
imp 4964 9710
imp 4176 9711
all 9712
spec 9713 1 2137
spec 9645 17 9714
mp 4535 9715 2137
mp 4654 9716 2137
mp 8585 9579 9717
mp 8490 2137 9718
intro 9719
gen 9720
mp 4537 4538 9721
intro 9722
dne 9723
intro 9724
intro 9725
gen 9726
gen 9727
intro 9728
gen 9729
mp 7800 8394 9730
intro 9731
intro 9732
gen 9733
gen 9734
gen 9735
mp 1763 7708 9736
intro 9737
s 8452
+ 9739 1
= 9740 1620
imp 9741 89
all 9742
imp 9743 89
+ 1625 8452
= 17 9745
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
imp 9744 9750
imp 9751 89
imp 9752 89
imp 1617 9753
imp 9754 89
imp 9755 89
imp 278 9756
imp 9757 89
imp 9758 89
imp 261 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
= 707 4693
imp 9768 89
all 9769
imp 9770 89
+ 4698 142
= 17 9772
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
imp 9771 9777
imp 9778 89
imp 9779 89
imp 4690 9780
imp 9781 89
imp 9782 89
imp 278 9783
imp 9784 89
imp 9785 89
imp 261 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
imp 4721 119
imp 9794 9795
= 707 4801
imp 9797 89
all 9798
imp 9799 89
+ 4806 142
= 17 9801
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
imp 9800 9806
imp 9807 89
imp 9808 89
imp 4798 9809
imp 9810 89
imp 9811 89
imp 278 9812
imp 9813 89
imp 9814 89
imp 261 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
imp 4829 119
imp 9823 9824
all 9825
spec 1444 280 2137
spec 9826 1 9827
spec 9796 18 9828
mp 1648 9829 2137
+ 8678 1
= 9831 4693
imp 9832 89
all 9833
imp 9834 89
+ 4698 8677
= 17 9836
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
imp 9835 9841
imp 9842 89
imp 9843 89
imp 4690 9844
imp 9845 89
imp 9846 89
imp 278 9847
imp 9848 89
imp 9849 89
imp 261 9850
imp 9851 89
imp 9852 89
all 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 3084 9858
imp 8237 9859
= 1521 4801
imp 9861 89
all 9862
imp 9863 89
+ 4806 1519
= 17 9865
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
imp 9864 9870
imp 9871 89
imp 9872 89
imp 4798 9873
imp 9874 89
imp 9875 89
imp 278 9876
imp 9877 89
imp 9878 89
imp 261 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 4964 9887
imp 4176 9888
all 9889
spec 1552 127 2137
spec 9890 17 9891
spec 9860 5 9892
mp 1581 9893 2137
mp 1608 9894 2137
mp 9767 9830 9895
intro 9896
intro 9897
intro 9898
gen 9899
gen 9900
gen 9901
gen 9902
mp 1656 9738 9903
intro 9904
= 993 1620
imp 9906 89
all 9907
imp 9908 89
+ 1625 991
= 17 9910
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
imp 9909 9915
imp 9916 89
imp 9917 89
imp 1617 9918
imp 9919 89
imp 9920 89
imp 278 9921
imp 9922 89
imp 9923 89
imp 261 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
imp 4535 9933
imp 9934 89
imp 9935 89
all 9936
= 810 3017
imp 9938 89
all 9939
imp 9940 89
+ 3022 127
= 17 9942
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
imp 9941 9947
imp 9948 89
imp 9949 89
imp 3015 9950
imp 9951 89
imp 9952 89
imp 278 9953
imp 9954 89
imp 9955 89
imp 261 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
all 9962
imp 9963 89
= 993 4693
imp 9965 89
all 9966
imp 9967 89
+ 4698 991
= 17 9969
imp 9970 89
all 9971
imp 9972 89
imp 9973 89
imp 9968 9974
imp 9975 89
imp 9976 89
imp 4690 9977
imp 9978 89
imp 9979 89
imp 278 9980
imp 9981 89
imp 9982 89
imp 261 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
imp 9964 9992
imp 9993 89
imp 9994 89
all 9995
imp 9996 89
imp 1397 9997
spec 1033 17 2137
spec 9998 1 9999
mp 1509 10000 2137
s 8547
+ 10002 1
= 10003 4693
imp 10004 89
all 10005
imp 10006 89
+ 4698 8547
= 17 10008
imp 10009 89
all 10010
imp 10011 89
imp 10012 89
imp 10007 10013
imp 10014 89
imp 10015 89
imp 4690 10016
imp 10017 89
imp 10018 89
imp 278 10019
imp 10020 89
imp 10021 89
imp 261 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
imp 9964 119
imp 3045 10031
= 810 4121
imp 10033 89
all 10034
imp 10035 89
+ 4126 127
= 17 10037
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
imp 10036 10042
imp 10043 89
imp 10044 89
imp 4119 10045
imp 10046 89
imp 10047 89
imp 278 10048
imp 10049 89
imp 10050 89
imp 261 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
imp 10059 119
imp 4176 10060
all 10061
spec 1444 127 2137
spec 10062 1 10063
spec 10032 17 10064
mp 4535 2137 2137
intro 10066
intro 10067
mp 9934 2137 10068
intro 10069
dne 10070
mp 4535 10065 10071
mp 1581 10072 2137
mp 9932 2137 2137
intro 10074
intro 10075
mp 9934 2137 10076
intro 10077
dne 10078
subst 10030 1 17 10073 10079
mp 9767 2137 10080
intro 10081
gen 10082
mp 9937 10001 10083
intro 10084
dne 10085
intro 10086
intro 10087
gen 10088
gen 10089
gen 10090
mp 1553 9905 10091
intro 10092
spec 1516 1 2137
mp 1444 2137 2137
intro 10095
intro 10096
mp 1515 10094 10097
intro 10098
dne 10099
gen 10100
mp 1518 10093 10101
intro 10102
= 707 997
imp 10104 89
all 10105
imp 10106 89
+ 1002 142
= 17 10108
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
imp 10107 10113
imp 10114 89
imp 10115 89
imp 990 10116
imp 10117 89
imp 10118 89
imp 278 10119
imp 10120 89
imp 10121 89
imp 261 10122
imp 10123 89
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 4453 119
imp 10130 10131
all 10132
all 10133
imp 10134 89
imp 1513 10135
imp 10136 89
imp 1516 10137
all 10138
imp 1246 119
imp 4486 10140
all 10141
all 10142
= 707 265
imp 10144 89
all 10145
imp 10146 89
+ 270 142
= 17 10148
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
imp 10147 10153
imp 10154 89
imp 10155 89
imp 368 10156
imp 10157 89
imp 10158 89
imp 278 10159
imp 10160 89
imp 10161 89
imp 261 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 1275 119
imp 10170 10171
all 10172
all 10173
imp 10174 89
imp 10143 10175
imp 10176 89
ind 1516
spec 1247 1 2137
mp 1246 10179 2137
subst 4492 1 0 10180 4496
subst 1880 0 1 10181 7948
intro 10182
intro 10183
gen 10184
gen 10185
mp 10143 2137 10186
spec 1277 5 2137
mp 10170 10188 2137
subst 1880 51 1 4497 10189
intro 10190
intro 10191
gen 10192
gen 10193
mp 10174 10187 10194
intro 10195
mp 10177 10178 10196
mp 1513 2137 2137
intro 10198
intro 10199
mp 1515 2137 10200
intro 10201
dne 10202
mp 1513 2137 10203
= 127 8
imp 10205 89
imp 3084 10206
imp 10207 89
imp 10208 89
imp 3045 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
all 10215
imp 4964 1399
imp 10217 89
imp 10218 89
imp 4176 10219
imp 10220 89
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
imp 1648 10227
spec 1412 17 2137
spec 10228 5 10229
mp 10130 10230 2137
= 127 17
= 142 8
imp 10233 89
imp 8350 10234
imp 10235 89
imp 10236 89
imp 8323 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
all 10243
= 1554 4693
imp 10245 89
all 10246
imp 10247 89
+ 4698 292
= 17 10249
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
imp 10248 10254
imp 10255 89
imp 10256 89
imp 4690 10257
imp 10258 89
imp 10259 89
imp 278 10260
imp 10261 89
imp 10262 89
imp 261 10263
imp 10264 89
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
= 281 3496
imp 10272 89
all 10273
imp 10274 89
imp 10275 336
all 10276
all 10277
all 10278
* 4682 5
s 10280
= 810 10281
imp 10282 89
all 10283
imp 10284 89
* 1 10281
+ 10286 127
= 17 10287
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
imp 10285 10292
imp 10293 89
imp 10294 89
imp 10279 10295
imp 10296 89
imp 10297 89
imp 278 10298
imp 10299 89
imp 10300 89
imp 261 10301
imp 10302 89
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 10309 1399
imp 10310 89
imp 10311 89
imp 4281 10312
imp 10313 89
imp 10314 89
all 10315
imp 10316 89
imp 10317 89
all 10318
imp 10319 89
imp 4829 10320
spec 1412 142 2137
spec 10321 17 10322
mp 10271 10323 2137
= 142 127
= 292 142
= 657 1
= 1519 1
subst 2451 142 8 2137 3708
= 2818 18
= 4076 4186
imp 10331 89
all 10332
imp 10333 89
+ 4191 657
= 17 10335
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
imp 10334 10340
imp 10341 89
imp 10342 89
imp 4184 10343
imp 10344 89
imp 10345 89
imp 278 10346
imp 10347 89
imp 10348 89
imp 261 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
= 2499 4253
imp 10358 89
all 10359
imp 10360 89
+ 4258 664
= 17 10362
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
imp 10361 10367
imp 10368 89
imp 10369 89
imp 4251 10370
imp 10371 89
imp 10372 89
imp 278 10373
imp 10374 89
imp 10375 89
imp 261 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
= 142 1
imp 4308 10385
imp 10384 10386
= 707 3277
imp 10388 89
all 10389
imp 10390 89
+ 3282 142
= 17 10392
imp 10393 89
all 10394
imp 10395 89
imp 10396 89
imp 10391 10397
imp 10398 89
imp 10399 89
imp 3274 10400
imp 10401 89
imp 10402 89
imp 278 10403
imp 10404 89
imp 10405 89
imp 261 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
= 810 3277
imp 10415 89
all 10416
imp 10417 89
+ 3282 127
= 17 10419
imp 10420 89
all 10421
imp 10422 89
imp 10423 89
imp 10418 10424
imp 10425 89
imp 10426 89
imp 3274 10427
imp 10428 89
imp 10429 89
imp 278 10430
imp 10431 89
imp 10432 89
imp 261 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10441 119
imp 10414 10442
all 10443
all 10444
= 707 2190
imp 10446 89
all 10447
imp 10448 89
+ 2195 142
= 17 10450
imp 10451 89
all 10452
imp 10453 89
imp 10454 89
imp 10449 10455
imp 10456 89
imp 10457 89
imp 2186 10458
imp 10459 89
imp 10460 89
imp 278 10461
imp 10462 89
imp 10463 89
imp 261 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 2218 119
imp 10472 10473
all 10474
all 10475
imp 10476 89
imp 10445 10477
mp 10445 2137 2137
intro 10479
intro 10480
mp 10478 2137 10481
intro 10482
dne 10483
spec 10444 127 10484
spec 10387 5 10485
mp 10357 10486 2137
mp 8323 10487 2137
refl 127
law 10489
subst 6560 127 5 10488 10490
= 25 18
= 1554 4843
imp 10493 89
all 10494
imp 10495 89
+ 4848 292
= 17 10497
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
imp 10496 10502
imp 10503 89
imp 10504 89
imp 4841 10505
imp 10506 89
imp 10507 89
imp 278 10508
imp 10509 89
imp 10510 89
imp 261 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
all 10517
imp 10518 89
= 4076 10281
imp 10520 89
all 10521
imp 10522 89
+ 10286 657
= 17 10524
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
imp 10523 10529
imp 10530 89
imp 10531 89
imp 10279 10532
imp 10533 89
imp 10534 89
imp 278 10535
imp 10536 89
imp 10537 89
imp 261 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
imp 10309 6899
imp 10546 10547
mp 10476 2137 2137
intro 10549
intro 10550
mp 10478 2137 10551
intro 10552
dne 10553
spec 10475 17 10554
spec 10548 1 10555
mp 10519 10556 2137
mp 8350 10557 2137
subst 1789 17 1 10558 4107
refl 8
law 10560
subst 10492 1 17 10559 10561
subst 10330 5 127 10491 10562
subst 10328 8 142 10329 10563
subst 10327 8049 142 10564 2137
intro 10565
mp 10233 2137 2137
intro 10567
intro 10568
mp 10235 2137 10569
intro 10570
dne 10571
mp 10233 10566 10572
intro 10573
mp 8350 2137 2137
intro 10575
intro 10576
mp 10235 2137 10577
intro 10578
dne 10579
mp 8350 10574 10580
intro 10581
mp 10236 2137 2137
intro 10583
intro 10584
mp 10238 2137 10585
intro 10586
dne 10587
mp 10236 10582 10588
intro 10589
mp 8323 2137 2137
intro 10591
intro 10592
mp 10238 2137 10593
intro 10594
dne 10595
mp 8323 10590 10596
intro 10597
mp 10239 10598 2137
mp 10326 2137 10599
intro 10600
gen 10601
mp 10241 2137 10602
intro 10603
dne 10604
mp 10325 2137 10605
intro 10606
gen 10607
mp 10244 10324 10608
intro 10609
dne 10610
intro 10611
mp 10205 2137 2137
intro 10613
intro 10614
mp 10207 2137 10615
intro 10616
dne 10617
mp 10205 10612 10618
intro 10619
mp 3084 2137 2137
intro 10621
intro 10622
mp 10207 2137 10623
intro 10624
dne 10625
mp 3084 10620 10626
intro 10627
mp 10208 2137 2137
intro 10629
intro 10630
mp 10210 2137 10631
intro 10632
dne 10633
mp 10208 10628 10634
intro 10635
mp 3045 2137 2137
intro 10637
intro 10638
mp 10210 2137 10639
intro 10640
dne 10641
mp 3045 10636 10642
intro 10643
mp 10211 10644 2137
mp 10232 2137 10645
intro 10646
gen 10647
mp 10213 2137 10648
intro 10649
dne 10650
mp 37 2137 10651
intro 10652
gen 10653
mp 10216 10231 10654
intro 10655
dne 10656
intro 10657
intro 10658
gen 10659
gen 10660
mp 10134 10204 10661
intro 10662
intro 10663
gen 10664
mp 10139 10197 10665
mp 1517 10103 10666
intro 10667
imp 10216 89
imp 4964 10234
imp 10670 89
imp 10671 89
imp 4176 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
* 708 17
s 10681
= 7 10682
imp 10683 89
all 10684
imp 10685 89
* 1 10682
+ 10687 5
= 127 10688
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
imp 10686 10693
imp 10694 89
imp 10695 89
all 10696
= 292 418
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
imp 407 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
all 10707
spec 435 5 2137
spec 10708 1 10709
spec 433 127 10710
= 292 8
imp 10712 89
imp 8350 10713
imp 10714 89
imp 10715 89
imp 8323 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
* 1367 127
s 10725
= 7 10726
imp 10727 89
all 10728
imp 10729 89
* 1 10726
+ 10731 5
= 142 10732
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
imp 10730 10737
imp 10738 89
imp 10739 89
all 10740
imp 892 89
all 10742
imp 10743 89
= 657 418
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
imp 407 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
all 10754
spec 435 17 2137
spec 10755 5 10756
spec 10744 706 10757
= 657 8
imp 10759 89
imp 10309 10760
imp 10761 89
imp 10762 89
imp 4281 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
= 292 25
imp 10772 89
imp 8350 10773
imp 10774 89
imp 10775 89
imp 4214 10776
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
spec 10769 5 2137
spec 10779 1 2137
= 292 254
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 252 10788
imp 10789 89
= 292 271
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
imp 269 10795
imp 10796 89
= 835 294
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
imp 291 10802
imp 10803 89
= 835 309
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
imp 307 10809
imp 10810 89
= 835 327
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
imp 325 10816
imp 10817 89
imp 10811 10818
imp 10804 10819
imp 3011 10820
all 10821
all 10822
all 10823
= 292 9942
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
imp 9941 10829
imp 10830 89
imp 10831 89
imp 10824 10832
imp 10833 89
imp 10834 89
imp 10797 10835
imp 10836 89
imp 10837 89
imp 10790 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
spec 4174 127 2137
* 51 127
s 10845
= 246 10846
imp 10847 89
all 10848
imp 10849 89
* 1 10846
+ 10851 0
= 142 10852
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
imp 10850 10857
imp 10858 89
* 262 127
s 10860
= 263 10861
imp 10862 89
all 10863
imp 10864 89
* 1 10861
+ 10866 51
= 142 10867
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
imp 10865 10872
imp 10873 89
* 279 657
s 10875
= 184 10876
imp 10877 89
all 10878
imp 10879 89
* 1 10876
+ 10881 17
= 664 10882
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
imp 10880 10887
imp 10888 89
* 280 657
s 10890
= 7 10891
imp 10892 89
all 10893
imp 10894 89
* 1 10891
+ 10896 5
= 664 10897
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
imp 10895 10902
imp 10903 89
* 319 657
s 10905
= 318 10906
imp 10907 89
all 10908
imp 10909 89
* 1 10906
+ 10911 18
= 664 10912
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 10910 10917
imp 10918 89
imp 10904 10919
imp 10889 10920
imp 1322 10921
all 10922
all 10923
all 10924
* 1327 127
s 10926
= 184 10927
imp 10928 89
all 10929
imp 10930 89
* 1 10927
+ 10932 17
= 142 10933
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
imp 10931 10938
imp 10939 89
imp 10940 89
imp 10925 10941
imp 10942 89
imp 10943 89
imp 10874 10944
imp 10945 89
imp 10946 89
imp 10859 10947
imp 10948 89
spec 10841 17 2137
mp 10859 2137 2137
mp 10874 2137 2137
+ 912 1
= 10953 4682
imp 10954 89
all 10955
imp 10956 89
* 706 664
s 10958
= 810 10959
imp 10960 89
all 10961
imp 10962 89
* 1 10959
+ 10964 127
= 835 10965
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
imp 10963 10970
imp 10971 89
* 912 664
s 10973
= 7 10974
imp 10975 89
all 10976
imp 10977 89
* 1 10974
+ 10979 5
= 835 10980
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
imp 10978 10985
imp 10986 89
s 150
+ 10988 1
* 1288 664
s 10990
= 10989 10991
imp 10992 89
all 10993
imp 10994 89
* 1 10991
+ 10996 150
= 835 10997
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
imp 10995 11002
imp 11003 89
imp 10987 11004
imp 10972 11005
imp 10957 11006
+ 994 1
= 11008 2188
imp 11009 89
all 11010
imp 11011 89
* 708 835
s 11013
= 184 11014
imp 11015 89
all 11016
imp 11017 89
* 1 11014
+ 11019 17
= 868 11020
imp 11021 89
all 11022
imp 11023 89
imp 11024 89
imp 11018 11025
imp 11026 89
* 994 835
s 11028
= 7 11029
imp 11030 89
all 11031
imp 11032 89
* 1 11029
+ 11034 5
= 868 11035
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
imp 11033 11040
imp 11041 89
* 995 835
s 11043
= 318 11044
imp 11045 89
all 11046
imp 11047 89
* 1 11044
+ 11049 18
= 868 11050
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
imp 11048 11055
imp 11056 89
imp 11042 11057
imp 11027 11058
imp 11012 11059
all 11060
* 279 868
s 11062
= 184 11063
imp 11064 89
all 11065
imp 11066 89
* 1 11063
+ 11068 17
= 2353 11069
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
imp 11067 11074
imp 11075 89
* 280 868
s 11077
= 7 11078
imp 11079 89
all 11080
imp 11081 89
* 1 11078
+ 11083 5
= 2353 11084
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
imp 11082 11089
imp 11090 89
* 319 868
s 11092
= 318 11093
imp 11094 89
all 11095
imp 11096 89
* 1 11093
+ 11098 18
= 2353 11099
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
imp 11097 11104
imp 11105 89
imp 11091 11106
imp 11076 11107
imp 4875 11108
all 11109
all 11110
spec 11111 17 2137
spec 11061 5 11112
spec 11007 1 11113
= 2757 1609
imp 11115 89
all 11116
imp 11117 89
= 10953 2353
imp 11119 89
all 11120
imp 11121 89
+ 2353 1
= 11123 5
imp 11124 89
all 11125
imp 11126 89
= 10953 5
imp 11128 89
all 11129
imp 11130 89
imp 11127 11131
imp 11122 11132
= 11008 17
imp 11134 89
all 11135
imp 11136 89
= 11008 5
imp 11138 89
all 11139
imp 11140 89
imp 123 11141
imp 11137 11142
all 11143
s 183
spec 140 11145 2137
spec 11144 835 11146
spec 11133 982 11147
mp 1322 11148 2137
= 3275 1609
imp 11150 89
all 11151
imp 11152 89
= 2757 1358
imp 11154 89
all 11155
imp 11156 89
= 11123 3046
imp 11158 89
all 11159
imp 11160 89
= 3314 5
imp 11162 89
all 11163
imp 11164 89
imp 11165 11127
imp 11161 11166
+ 1657 1
= 11168 17
imp 11169 89
all 11170
imp 11171 89
= 11168 5
imp 11173 89
all 11174
imp 11175 89
imp 123 11176
imp 11172 11177
all 11178
spec 140 835 2137
spec 11179 981 11180
spec 11167 982 11181
spec 117 835 2137
mp 11157 11182 11183
= 3275 1358
imp 11185 89
all 11186
imp 11187 89
= 3314 3046
imp 11189 89
all 11190
imp 11191 89
imp 11165 11165
imp 11192 11193
+ 2187 1
= 11195 17
imp 11196 89
all 11197
imp 11198 89
= 11195 5
imp 11200 89
all 11201
imp 11202 89
imp 123 11203
imp 11199 11204
all 11205
spec 140 981 2137
spec 11206 981 11207
spec 11194 982 11208
spec 107 981 2137
mp 11188 11209 11210
spec 117 981 2137
mp 11153 11211 11212
mp 11153 11184 11213
mp 11118 11149 11214
mp 1613 11114 11215
mp 10889 11216 2137
mp 10904 11217 2137
intro 11218
intro 11219
intro 11220
gen 11221
gen 11222
gen 11223
mp 10925 2137 11224
mp 10940 11225 2137
intro 11226
mp 10943 10952 11227
intro 11228
mp 10946 10951 11229
intro 11230
mp 10949 10950 11231
intro 11232
mp 10843 10844 11233
intro 11234
mp 4176 2137 11235
imp 3050 10820
all 11237
all 11238
all 11239
= 184 3056
imp 11241 89
all 11242
imp 11243 89
+ 3061 17
= 292 11245
imp 11246 89
all 11247
imp 11248 89
imp 11249 89
imp 11244 11250
imp 11251 89
imp 11252 89
imp 11240 11253
imp 11254 89
imp 11255 89
imp 10797 11256
imp 11257 89
imp 11258 89
imp 10790 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
spec 4962 127 2137
imp 1362 10921
all 11266
all 11267
all 11268
imp 11269 10740
imp 11270 89
imp 11271 89
imp 10874 11272
imp 11273 89
imp 11274 89
imp 10859 11275
imp 11276 89
spec 11262 17 2137
= 10953 3046
imp 11279 89
all 11280
imp 11281 89
imp 11165 11131
imp 11282 11283
spec 11144 981 11146
spec 11284 982 11285
mp 1362 11286 2137
mp 11153 11287 11212
mp 1613 11114 11288
mp 10889 11289 2137
mp 10904 11290 2137
intro 11291
intro 11292
intro 11293
gen 11294
gen 11295
gen 11296
mp 11269 2137 11297
mp 10739 11298 2137
intro 11299
mp 11271 10952 11300
intro 11301
mp 11274 10951 11302
intro 11303
mp 11277 11278 11304
intro 11305
mp 11264 11265 11306
intro 11307
mp 4964 2137 11308
* 1618 127
s 11310
= 318 11311
imp 11312 89
all 11313
imp 11314 89
* 1 11311
+ 11316 18
= 142 11317
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
imp 11315 11322
imp 11323 89
= 1554 11311
imp 11325 89
all 11326
imp 11327 89
+ 11316 292
= 142 11329
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
imp 11328 11334
imp 11335 89
* 4691 142
s 11337
= 4076 11338
imp 11339 89
all 11340
imp 11341 89
* 1 11338
+ 11343 657
= 292 11344
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
imp 11342 11349
imp 11350 89
= 7 11338
imp 11352 89
all 11353
imp 11354 89
+ 11343 5
= 292 11356
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
imp 11355 11361
imp 11362 89
imp 11363 2600
imp 11351 11364
* 4799 292
s 11366
= 184 11367
imp 11368 89
all 11369
imp 11370 89
* 1 11367
+ 11372 17
= 657 11373
imp 11374 89
all 11375
imp 11376 89
imp 11377 89
imp 11371 11378
imp 11379 89
= 7 11367
imp 11381 89
all 11382
imp 11383 89
+ 11372 5
= 657 11385
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
imp 11384 11390
imp 11391 89
imp 11392 119
imp 11380 11393
all 11394
= 7 10876
imp 11396 89
all 11397
imp 11398 89
+ 10881 5
= 664 11400
imp 11401 89
all 11402
imp 11403 89
imp 11404 89
imp 11399 11405
imp 11406 89
imp 11407 119
imp 10889 11408
all 11409
all 11410
= 835 762
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 761 11416
imp 11417 89
imp 11418 119
imp 10804 11419
all 11420
all 11421
all 11422
spec 775 127 2137
spec 11423 17 11424
spec 11411 994 11425
spec 11395 142 11426
spec 11365 8 11427
mp 11336 11428 2137
+ 1367 1
= 11430 1367
imp 11431 89
all 11432
imp 11433 89
+ 1279 1
= 11435 1279
imp 11436 89
all 11437
imp 11438 89
* 903 142
s 11440
= 810 11441
imp 11442 89
all 11443
imp 11444 89
* 1 11441
+ 11446 127
= 292 11447
imp 11448 89
all 11449
imp 11450 89
imp 11451 89
imp 11445 11452
imp 11453 89
* 1279 142
s 11455
= 7 11456
imp 11457 89
all 11458
imp 11459 89
* 1 11456
+ 11461 5
= 292 11462
imp 11463 89
all 11464
imp 11465 89
imp 11466 89
imp 11460 11467
imp 11468 89
= 10989 11338
imp 11470 89
all 11471
imp 11472 89
+ 11343 150
= 292 11474
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
imp 11473 11479
imp 11480 89
imp 11469 11481
imp 11454 11482
imp 11439 11483
+ 982 1
= 11485 982
imp 11486 89
all 11487
imp 11488 89
* 981 292
s 11490
= 184 11491
imp 11492 89
all 11493
imp 11494 89
* 1 11491
+ 11496 17
= 657 11497
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
imp 11495 11502
imp 11503 89
* 982 292
s 11505
= 7 11506
imp 11507 89
all 11508
imp 11509 89
* 1 11506
+ 11511 5
= 657 11512
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
imp 11510 11517
imp 11518 89
= 318 11367
imp 11520 89
all 11521
imp 11522 89
+ 11372 18
= 657 11524
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
imp 11523 11529
imp 11530 89
imp 11519 11531
imp 11504 11532
imp 11489 11533
all 11534
imp 1613 10921
all 11536
all 11537
spec 11538 292 2137
spec 11535 5 11539
spec 11484 1 11540
spec 107 994 2137
mp 11434 11541 11542
mp 10940 11543 2137
mp 10739 11544 2137
mp 11324 11429 11545
mp 10233 11309 11546
intro 11547
mp 10671 11236 11548
intro 11549
mp 10674 10783 11550
intro 11551
mp 10781 10782 11552
intro 11553
mp 10771 2137 11554
intro 11555
gen 11556
mp 10741 10758 11557
intro 11558
dne 11559
mp 10724 2137 11560
intro 11561
gen 11562
mp 10697 10711 11563
intro 11564
dne 11565
intro 11566
mp 1303 2137 2137
intro 11568
intro 11569
mp 1305 2137 11570
intro 11571
dne 11572
mp 1303 11567 11573
intro 11574
mp 1287 2137 2137
intro 11576
intro 11577
mp 1305 2137 11578
intro 11579
dne 11580
mp 1287 11575 11581
intro 11582
mp 1306 2137 2137
intro 11584
intro 11585
mp 1308 2137 11586
intro 11587
dne 11588
mp 1306 11583 11589
intro 11590
mp 278 2137 2137
intro 11592
intro 11593
mp 1308 2137 11594
intro 11595
dne 11596
mp 278 11591 11597
intro 11598
mp 1309 2137 2137
intro 11600
intro 11601
mp 1311 2137 11602
intro 11603
dne 11604
mp 1309 11599 11605
intro 11606
mp 261 2137 2137
intro 11608
intro 11609
mp 1311 2137 11610
intro 11611
dne 11612
mp 261 11607 11613
intro 11614
mp 1312 11615 2137
mp 10680 2137 11616
intro 11617
gen 11618
mp 1314 2137 11619
intro 11620
dne 11621
mp 10669 2137 11622
intro 11623
gen 11624
mp 1317 2137 11625
intro 11626
dne 11627
intro 11628
gen 11629
gen 11630
mp 1413 10668 11631
intro 11632
= 5 51
= 17 51
* 262 17
s 11636
= 707 11637
imp 11638 89
all 11639
imp 11640 89
* 1 11637
+ 11642 142
= 127 11643
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
imp 11641 11648
imp 11649 89
= 7 11637
imp 11651 89
all 11652
imp 11653 89
+ 11642 5
= 127 11655
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
imp 11654 11660
imp 11661 89
imp 11662 6899
imp 11650 11663
= 184 10861
imp 11665 89
all 11666
imp 11667 89
+ 10866 17
= 142 11669
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
imp 11668 11674
imp 11675 89
= 7 10861
imp 11677 89
all 11678
imp 11679 89
+ 10866 5
= 142 11681
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
imp 11680 11686
imp 11687 89
imp 11688 119
imp 11676 11689
all 11690
= 657 294
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
imp 291 11696
imp 11697 89
= 657 762
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
imp 761 11703
imp 11704 89
imp 11705 119
imp 11698 11706
all 11707
all 11708
all 11709
spec 775 5 2137
spec 11710 1 11711
spec 773 51 11712
spec 11691 17 11713
spec 11664 51 11714
mp 1260 11715 2137
mp 278 11716 2137
intro 11717
mp 1260 2137 2137
intro 11719
intro 11720
mp 1262 2137 11721
intro 11722
dne 11723
mp 1260 11718 11724
intro 11725
mp 368 2137 2137
intro 11727
intro 11728
mp 1262 2137 11729
intro 11730
dne 11731
mp 368 11726 11732
intro 11733
mp 1263 2137 2137
intro 11735
intro 11736
mp 1265 2137 11737
intro 11738
dne 11739
mp 1263 11734 11740
intro 11741
mp 1265 2137 11594
intro 11743
dne 11744
mp 278 11742 11745
intro 11746
mp 1266 2137 2137
intro 11748
intro 11749
mp 1268 2137 11750
intro 11751
dne 11752
mp 1266 11747 11753
intro 11754
mp 1268 2137 11610
intro 11756
dne 11757
mp 261 11755 11758
intro 11759
mp 1269 11760 2137
mp 11635 2137 11761
intro 11762
gen 11763
mp 1271 2137 11764
intro 11765
dne 11766
mp 11634 2137 11767
intro 11768
gen 11769
mp 1274 2137 11770
intro 11771
dne 11772
intro 11773
gen 11774
mp 1278 11633 11775
intro 11776
* 51 17
s 11778
= 707 11779
imp 11780 89
all 11781
imp 11782 89
* 1 11779
+ 11784 142
= 127 11785
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
imp 11783 11790
imp 11791 89
= 7 11779
imp 11793 89
all 11794
imp 11795 89
+ 11784 5
= 127 11797
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
imp 11796 11802
imp 11803 89
imp 11804 6899
imp 11792 11805
= 184 10846
imp 11807 89
all 11808
imp 11809 89
+ 10851 17
= 142 11811
imp 11812 89
all 11813
imp 11814 89
imp 11815 89
imp 11810 11816
imp 11817 89
= 7 10846
imp 11819 89
all 11820
imp 11821 89
+ 10851 5
= 142 11823
imp 11824 89
all 11825
imp 11826 89
imp 11827 89
imp 11822 11828
imp 11829 89
imp 11830 119
imp 11818 11831
all 11832
spec 773 0 11712
spec 11833 17 11834
spec 11806 0 11835
mp 1231 11836 2137
mp 261 11837 2137
intro 11838
mp 1231 2137 2137
intro 11840
intro 11841
mp 1233 2137 11842
intro 11843
dne 11844
mp 1231 11839 11845
intro 11846
mp 340 2137 2137
intro 11848
intro 11849
mp 1233 2137 11850
intro 11851
dne 11852
mp 340 11847 11853
intro 11854
mp 1234 2137 2137
intro 11856
intro 11857
mp 1236 2137 11858
intro 11859
dne 11860
mp 1234 11855 11861
intro 11862
mp 1236 2137 11594
intro 11864
dne 11865
mp 278 11863 11866
intro 11867
mp 1237 2137 2137
intro 11869
intro 11870
mp 1239 2137 11871
intro 11872
dne 11873
mp 1237 11868 11874
intro 11875
mp 1239 2137 11610
intro 11877
dne 11878
mp 261 11876 11879
intro 11880
mp 1240 11881 2137
mp 1788 2137 11882
intro 11883
gen 11884
mp 1242 2137 11885
intro 11886
dne 11887
mp 1808 2137 11888
intro 11889
gen 11890
mp 1245 2137 11891
intro 11892
dne 11893
intro 11894
gen 11895
mp 1248 11777 11896
intro 11897
spec 1124 5 5000
+ 292 453
= 5026 11900
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
all 11905
imp 11906 89
imp 5040 5033
imp 11907 11908
+ 292 1160
= 11910 1172
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
= 11910 1163
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
all 11922
imp 11923 89
imp 1170 11924
imp 11917 11925
all 11926
spec 1157 5 5061
spec 11927 17 11928
spec 11909 0 11929
= 1111 11900
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
all 11935
imp 11936 89
imp 5040 11937
spec 1181 17 5074
spec 11938 5 11939
imp 5118 5040
imp 2146 11941
spec 5106 17 5108
spec 11942 5 11943
mp 1202 2137 2137
intro 11945
intro 11946
mp 1204 2137 11947
intro 11948
dne 11949
mp 1201 11950 5345
intro 11951
dne 11952
mp 642 11944 11953
mp 1137 11954 2137
mp 5017 11940 11955
mp 5072 11930 11956
spec 1194 17 5146
mp 1204 2137 5370
intro 11959
dne 11960
mp 576 11958 11961
mp 4999 11957 11962
mp 5009 11899 11963
mp 483 2137 11964
mp 642 2137 11953
imp 1990 576
imp 528 11967
all 11968
imp 11969 89
imp 2146 11970
imp 11971 89
imp 11972 89
imp 5353 11973
mp 11972 2137 2137
intro 11975
intro 11976
mp 11974 2137 11977
intro 11978
dne 11979
mp 11969 2137 2137
intro 11981
intro 11982
mp 11971 11980 11983
intro 11984
dne 11985
spec 11968 1 11986
+ 292 69
= 11988 4992
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
spec 1124 127 5000
= 11988 5065
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
+ 657 163
= 12004 11900
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
= 12004 4572
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
all 12016
imp 12017 89
imp 5040 12018
imp 12011 12019
+ 664 1160
= 12021 1172
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
= 12021 1163
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
imp 1170 12035
imp 12028 12036
all 12037
spec 1157 127 5061
spec 12038 17 12039
spec 12020 0 12040
+ 292 70
= 4991 12042
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
all 12047
imp 12048 89
spec 11938 127 11939
= 6524 5096
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
imp 12057 5040
imp 5433 12058
= 453 664
imp 12060 89
all 12061
imp 12062 89
+ 127 2315
+ 17 2317
= 12064 12065
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
all 12070
imp 12071 89
imp 12072 1170
imp 12063 12073
all 12074
spec 1191 142 5107
spec 12075 17 12076
spec 12059 127 12077
mp 528 12078 2137
= 3978 5096
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
all 12084
imp 12085 89
+ 657 2434
= 5129 12087
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 12086 12094
+ 17 2315
= 12096 4007
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
all 12101
imp 12102 89
imp 12072 12103
all 12104
spec 1182 142 2137
spec 12105 127 12106
spec 12095 17 12107
mp 3966 12108 2137
mp 6521 12079 12109
mp 12049 12050 12110
mp 12003 12041 12111
mp 576 11958 2137
mp 4999 12112 12113
mp 11995 11996 12114
mp 642 11987 12115
mp 528 12116 2137
intro 12117
intro 12118
gen 12119
mp 1207 11966 12120
intro 12121
mp 1210 11965 12122
intro 12123
intro 12124
intro 12125
gen 12126
gen 12127
gen 12128
gen 12129
mp 1219 11898 12130
intro 12131
+ 0 1162
= 1161 12133
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
= 4587 1112
imp 12141 89
all 12142
imp 12143 89
spec 12138 0 2137
= 4581 4992
spec 12142 1 2137
+ 0 163
= 1 12148
= 12148 1
+ 0 5571
spec 3 5571 2137
= 12148 2
refl 4992
law 12154
subst 12153 70 5571 5577 12155
subst 12150 12151 5571 12152 12156
subst 12149 4992 5571 12157 12155
subst 5313 5571 4992 12158 5577
subst 1880 70 4992 12159 5326
subst 4589 5 4992 12160 4599
mp 12146 12147 12161
intro 12162
mp 12144 12145 12163
intro 12164
mp 12140 2137 12165
intro 12166
gen 12167
mp 1122 2137 12168
intro 12169
dne 12170
intro 12171
gen 12172
gen 12173
mp 1196 12132 12174
intro 12175
+ 127 3765
= 5085 12177
imp 12178 89
all 12179
imp 12180 89
imp 12181 89
all 12182
imp 12183 89
+ 142 2434
= 6524 12185
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
all 12190
imp 12191 89
+ 657 2315
+ 292 2317
= 12193 12194
imp 12195 89
all 12196
imp 12197 89
imp 12198 89
all 12199
imp 12200 89
* 664 509
+ 292 12202
= 12203 12185
imp 12204 89
all 12205
imp 12206 89
spec 12199 69 2137
* 657 69
+ 142 12209
* 657 70
+ 127 12211
= 12210 12212
spec 12205 70 2137
= 12203 1
* 5413 5
+ 142 12216
* 1715 17
+ 292 12218
= 12219 1
+ 292 5413
= 12221 1
= 5085 1
+ 127 5794
* 1715 5
+ 142 12225
= 12226 1
* 17 657
* 1 12228
+ 12229 127
* 664 163
+ 142 12231
= 1 12232
= 12232 1
+ 127 12229
spec 8066 12229 8067
= 12232 143
= 12231 1
* 657 5571
* 664 5668
= 12240 1
* 1 5413
* 5 1715
= 12243 59
spec 3743 17 3744
refl 12242
law 12246
subst 12244 5413 12228 12245 12247
* 3766 17
* 5 664
* 12250 1
* 5 2434
= 12251 12252
spec 85 657 6071
spec 12253 17 12254
* 3765 17
* 3977 127
= 12257 5574
spec 3743 1 3744
refl 12256
law 12260
subst 12258 3765 3766 12259 12261
= 1 12257
* 3977 1
* 664 59
= 12264 12265
* 2315 1
* 835 59
= 12267 12268
all 12269
spec 86 657 2137
spec 12270 1 12271
spec 12266 17 12272
subst 12263 12256 12239 12273 12261
subst 12241 12256 12249 12262 12274
subst 12241 12249 12242 12255 12275
subst 12241 12242 12229 12248 12276
= 12231 2434
refl 12211
law 12279
subst 12278 70 5571 5577 12280
subst 12238 12239 12229 12277 12281
refl 12212
law 12283
subst 12237 12211 12229 12282 12284
subst 12234 12235 12230 12236 12285
subst 12233 12212 12230 12286 12284
= 12226 143
= 12225 1
* 12228 1
* 127 664
* 12291 5
= 12292 1
* 17 3766
* 127 12250
= 12295 1
* 5571 657
spec 6100 657 6101
* 70 657
* 163 664
= 12300 3742
refl 12299
law 12302
subst 12301 70 5571 5577 12303
= 1 12300
spec 5967 657 6111
subst 12305 12299 12294 12306 12303
subst 12296 12299 12297 12304 12307
subst 12296 12297 12229 12298 12308
* 17 3765
* 127 3977
= 12311 453
refl 12310
law 12313
subst 12312 3765 3766 12259 12314
* 12291 1
* 127 2434
= 12316 12317
spec 6109 657 6110
spec 12318 1 12319
subst 12293 12310 12294 12315 12320
subst 12293 12294 12229 12309 12321
= 12225 64
refl 5794
law 12324
subst 12323 5413 12228 12245 12325
subst 12289 12290 12229 12322 12326
refl 12224
law 12328
subst 12288 5794 12229 12327 12329
subst 12227 12235 12230 12236 12330
subst 12227 12230 12212 12287 12331
+ 142 64
= 5085 12333
= 1 1715
refl 5413
law 12336
subst 12335 5413 292 2137 12337
refl 1130
law 12339
subst 12334 292 5413 12338 12340
subst 12223 12224 12212 12332 12341
subst 12222 1130 12212 12342 2137
+ 292 5571
= 12219 12344
refl 12217
law 12346
subst 12345 5413 292 2137 12347
subst 12220 1128 12212 12343 12348
* 5 12228
+ 12350 142
= 1 12219
+ 142 12350
spec 7983 12350 7984
= 12219 5275
= 12218 1
* 12228 5
* 12291 17
= 12358 1
* 17 3711
* 127 3722
= 12361 1
* 5895 657
= 6093 6116
spec 5968 17 5969
spec 12364 657 12365
* 69 657
* 509 664
= 12368 3742
spec 5575 5 5576
refl 12367
law 12371
subst 12369 69 5895 12370 12372
= 1 12368
= 1964 6048
spec 6109 5 6110
spec 12375 657 12376
subst 12374 12367 12360 12377 12372
subst 12362 12367 12363 12373 12378
subst 12362 12363 12350 12366 12379
* 17 2297
* 127 2302
= 12382 453
refl 12381
law 12384
subst 12383 2297 3711 3745 12385
spec 12318 5 12319
subst 12359 12381 12360 12386 12387
subst 12359 12360 12350 12380 12388
= 12218 5571
refl 12216
law 12391
subst 12390 5413 12228 12245 12392
subst 12356 12357 12350 12389 12393
subst 12355 12216 12350 12394 12347
subst 12220 12353 12351 12354 12395
subst 12352 12217 12351 12396 12347
= 12203 5275
= 12202 1
* 657 5895
* 664 2010
= 12401 1
* 5 5413
* 17 1715
= 12404 70
refl 12403
law 12406
subst 12405 5413 12228 12245 12407
* 3711 17
* 3722 1
* 17 2434
= 12410 12411
spec 5968 657 5969
spec 12412 17 12413
* 2297 17
* 2302 127
= 12416 5574
refl 12415
law 12418
subst 12417 2297 3711 3745 12419
= 1 12416
* 2302 1
* 664 70
= 12422 12423
spec 12270 5 12271
spec 12424 17 12425
subst 12421 12415 12400 12426 12419
subst 12402 12415 12409 12420 12427
subst 12402 12409 12403 12414 12428
subst 12402 12403 12350 12408 12429
= 12202 2434
refl 12209
law 12432
subst 12431 69 5895 12370 12433
subst 12399 12400 12350 12430 12434
refl 12210
law 12436
subst 12398 12209 12350 12435 12437
subst 12215 12353 12351 12354 12438
subst 12215 12351 12217 12397 12439
subst 12215 12217 12212 12349 12440
mp 12213 12214 12441
intro 12442
mp 12207 12208 12443
intro 12444
mp 12201 2137 12445
intro 12446
gen 12447
mp 1133 2137 12448
intro 12449
dne 12450
mp 12192 2137 12451
intro 12452
gen 12453
mp 1136 2137 12454
intro 12455
dne 12456
mp 12184 2137 12457
intro 12458
gen 12459
mp 1186 2137 12460
intro 12461
dne 12462
intro 12463
intro 12464
gen 12465
gen 12466
gen 12467
gen 12468
mp 1193 12176 12469
intro 12470
spec 6519 1 2137
= 1163 1161
spec 5079 5 2137
+ 142 5787
= 1 12475
refl 1161
law 12477
subst 12476 1161 1163 2137 12478
mp 12473 12474 12479
intro 12480
mp 5081 12472 12481
intro 12482
mp 6521 2137 12483
intro 12484
gen 12485
mp 1166 2137 12486
intro 12487
dne 12488
mp 5084 2137 12489
intro 12490
gen 12491
mp 1169 2137 12492
intro 12493
dne 12494
intro 12495
gen 12496
gen 12497
gen 12498
mp 1183 12471 12499
intro 12500
= 3958 12177
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
all 12506
imp 12507 89
= 3978 12185
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
+ 664 2315
= 12516 12194
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
+ 835 2327
+ 657 2329
= 12524 12525
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
all 12530
imp 12531 89
* 835 148
+ 664 12533
= 12534 12194
imp 12535 89
all 12536
imp 12537 89
spec 12530 150 2137
* 664 150
+ 657 12540
* 664 25
+ 142 12542
= 12541 12543
spec 12536 25 2137
= 12534 1
+ 657 1715
+ 12547 3977
+ 664 8451
+ 12549 3850
= 12550 1
+ 292 2302
+ 12552 3977
+ 657 2326
+ 12554 3850
= 12555 1
+ 6524 2302
+ 657 3850
+ 12558 2326
= 12559 1
+ 12185 2302
+ 292 2315
+ 12562 2326
= 12563 1
+ 3722 142
+ 3742 12565
* 835 150
+ 292 12567
= 1 12568
= 12568 1
+ 3742 3722
+ 142 12571
* 5 835
+ 12573 2462
+ 292 12574
= 12575 1
+ 142 3722
+ 3742 12577
+ 292 2462
+ 12573 12579
+ 12573 1
= 12580 12581
spec 7983 3722 7984
refl 12578
law 12584
subst 12582 12577 12565 12583 12585
+ 292 12581
+ 12573 5275
= 12587 12588
+ 657 8
+ 5 7164
= 12590 12591
all 12592
spec 34 142 2137
spec 12593 3742 12594
spec 12589 3722 12595
subst 12576 12578 12566 12586 12596
= 12568 5275
= 12567 1
* 664 42
* 835 4585
= 12601 1
+ 2434 2302
+ 2315 2326
= 12604 1
+ 3742 2302
+ 12573 2326
= 12607 12581
* 1 835
= 2317 12609
spec 66 664 2137
spec 12610 17 12611
refl 12606
law 12613
subst 12608 2302 3722 12612 12614
+ 1 2326
= 12604 12616
spec 12610 1 12611
refl 12603
law 12619
subst 12617 2434 3742 12618 12620
subst 12605 12606 12571 12615 12621
* 835 8
+ 2315 2317
= 12623 12624
* 868 8
+ 2327 2329
= 12626 12627
all 12628
spec 74 664 2137
spec 12629 1 12630
spec 12625 17 12631
subst 12602 12603 12571 12622 12632
= 12567 2317
spec 2819 1 2820
refl 12542
law 12636
subst 12634 25 42 12635 12637
subst 12599 12600 12571 12633 12638
refl 12543
law 12640
subst 12598 12542 12571 12639 12641
subst 12570 12572 12566 12597 12642
subst 12569 12543 12566 12643 12641
+ 3742 142
+ 12645 3722
+ 12573 292
+ 12647 2462
= 12648 1
+ 12647 1
= 12650 12588
* 17 868
+ 12652 5
+ 12653 1
+ 12652 8
= 12654 12655
all 12656
spec 23 3742 2137
spec 12657 142 12658
spec 12651 3722 12659
subst 12649 12578 12566 12586 12660
+ 12645 2302
+ 12647 2326
= 12663 12650
refl 12662
law 12665
subst 12664 2302 3722 12612 12666
= 12563 12616
= 12562 1
+ 142 3742
spec 7983 3742 7984
= 12562 5275
refl 12185
law 12673
subst 12672 2434 3742 12618 12674
subst 12669 12670 12645 12671 12675
refl 12561
law 12677
subst 12668 12185 12645 12676 12678
subst 12564 12662 12646 12667 12679
subst 12564 12646 12566 12661 12680
subst 12564 12566 12543 12644 12681
= 12559 12616
refl 12557
law 12684
subst 12683 6524 12185 2137 12685
subst 12560 12561 12543 12682 12686
+ 3722 292
+ 12250 12688
= 1 12559
+ 12250 292
+ 12691 3722
* 17 835
+ 12693 657
+ 12694 2462
= 12695 1
+ 292 3722
+ 12250 12697
+ 657 2462
+ 12693 12699
+ 12693 1
= 12700 12701
= 7164 4343
spec 15 292 2137
spec 12703 3722 12704
refl 12698
law 12706
subst 12702 12697 12688 12705 12707
+ 12694 1
+ 12693 7164
= 12709 12710
* 127 868
+ 12712 5
+ 12713 1
+ 12712 8
= 12714 12715
all 12716
spec 23 12250 2137
spec 12717 292 12718
spec 12711 3722 12719
subst 12696 12698 12689 12708 12720
+ 12691 2302
+ 12694 2326
= 12723 12709
refl 12722
law 12725
subst 12724 2302 3722 12612 12726
= 12558 1
+ 292 12250
spec 12703 12250 12704
= 12558 7164
spec 12610 5 12611
refl 6524
law 12733
subst 12731 3977 12250 12732 12734
subst 12728 12729 12691 12730 12735
subst 12683 6524 12691 12736 12685
subst 12560 12722 12692 12727 12737
subst 12560 12692 12689 12721 12738
subst 12690 12557 12689 12739 12685
+ 12688 12250
+ 2462 657
+ 12742 12693
= 12743 1
+ 3722 12691
+ 2462 12701
+ 2462 1
+ 12693 12747
= 12746 12748
* 142 868
+ 12750 8
+ 12750 1
+ 5 12752
= 12751 12753
all 12754
spec 34 3722 2137
spec 12755 12250 12756
spec 12749 292 12757
+ 3722 12729
+ 657 12693
+ 2462 12760
= 12761 12747
refl 12759
law 12763
subst 12762 12729 12691 12730 12764
+ 12742 1
+ 2462 7164
= 12766 12767
+ 12750 5
+ 12769 1
= 12770 12751
all 12771
spec 23 3722 2137
spec 12772 292 12773
spec 12768 12250 12774
subst 12744 12759 12745 12765 12775
subst 12744 12745 12689 12758 12776
+ 12688 3977
+ 12742 3850
= 12779 12766
refl 12778
law 12781
subst 12780 3977 12250 12732 12782
+ 1 3850
= 12555 12784
= 12554 1
= 12554 7164
refl 12552
law 12788
subst 12787 2302 3722 12612 12789
subst 12786 12697 12688 12705 12790
refl 12553
law 12792
subst 12785 12552 12688 12791 12793
subst 12556 12778 12741 12783 12794
subst 12556 12741 12689 12777 12795
subst 12556 12689 12557 12740 12796
subst 12556 12557 12543 12687 12797
= 12550 12784
refl 12548
law 12800
subst 12799 12547 12552 2137 12801
subst 12551 12553 12543 12798 12802
+ 12291 657
+ 12250 12804
= 1 12550
+ 12804 12250
* 142 835
+ 12808 664
+ 12809 12693
= 12810 1
+ 12250 657
+ 12291 12812
+ 12808 12701
+ 12808 1
+ 12693 12815
= 12814 12816
* 292 868
+ 12818 8
+ 12818 1
+ 5 12820
= 12819 12821
all 12822
spec 34 12291 2137
spec 12823 12250 12824
spec 12817 657 12825
+ 657 12250
+ 12291 12827
+ 664 12693
+ 12808 12829
= 12830 12815
spec 8723 12250 8724
refl 12828
law 12833
subst 12831 12827 12812 12832 12834
+ 12809 1
+ 12808 8721
= 12836 12837
+ 12818 5
+ 12839 1
= 12840 12819
all 12841
spec 23 12291 2137
spec 12842 657 12843
spec 12838 12250 12844
subst 12811 12828 12813 12835 12845
subst 12811 12813 12805 12826 12846
+ 12804 3977
+ 12809 3850
= 12849 12836
refl 12848
law 12851
subst 12850 3977 12250 12732 12852
= 12549 1
+ 657 12291
spec 8723 12291 8724
= 12549 8721
spec 12610 127 12611
refl 12547
law 12859
subst 12857 1715 12291 12858 12860
subst 12854 12855 12804 12856 12861
subst 12799 12547 12804 12862 12801
subst 12551 12848 12807 12853 12863
subst 12551 12807 12805 12847 12864
subst 12806 12548 12805 12865 12801
+ 12250 12291
+ 657 12867
+ 12693 12808
+ 664 12869
= 12870 1
+ 12250 12855
+ 664 12808
+ 12693 12873
= 12874 12701
refl 12872
law 12876
subst 12875 12855 12804 12856 12877
+ 664 12701
+ 12693 8721
= 12879 12880
spec 8786 12250 8787
spec 12881 12291 12882
subst 12871 12872 12805 12878 12883
= 12534 8721
= 12533 1
* 664 4585
+ 17 142
* 835 12888
= 12889 1
+ 3977 1715
+ 3850 8451
= 12892 1
+ 12250 1715
+ 12693 8451
= 12895 12701
refl 12894
law 12897
subst 12896 1715 12291 12858 12898
+ 1 8451
= 12892 12900
refl 12891
law 12902
subst 12901 3977 12250 12732 12903
subst 12893 12894 12867 12899 12904
* 835 25
+ 3850 2317
= 12906 12907
spec 12629 5 12630
spec 12908 127 12909
subst 12890 12891 12867 12905 12910
= 12533 2317
spec 8066 5 8067
refl 12540
law 12914
subst 12912 150 4585 12913 12915
subst 12886 12887 12867 12911 12916
refl 12541
law 12918
subst 12885 12540 12867 12917 12919
subst 12546 12868 12805 12884 12920
subst 12546 12805 12548 12866 12921
subst 12546 12548 12543 12803 12922
mp 12544 12545 12923
intro 12924
mp 12538 12539 12925
intro 12926
mp 12532 2137 12927
intro 12928
gen 12929
mp 12188 2137 12930
intro 12931
dne 12932
mp 12523 2137 12933
intro 12934
gen 12935
mp 12191 2137 12936
intro 12937
dne 12938
mp 12515 2137 12939
intro 12940
gen 12941
mp 1133 2137 12942
intro 12943
dne 12944
mp 12508 2137 12945
intro 12946
gen 12947
mp 1136 2137 12948
intro 12949
dne 12950
intro 12951
intro 12952
gen 12953
gen 12954
gen 12955
gen 12956
mp 1159 12501 12957
intro 12958
+ 127 161
= 1162 12960
imp 12961 89
all 12962
imp 12963 89
= 1162 161
imp 12965 89
all 12966
imp 12967 89
= 1129 2767
imp 12969 89
all 12970
imp 12971 89
= 1129 142
imp 12973 89
all 12974
imp 12975 89
imp 12972 12976
imp 5470 12977
= 3765 5
imp 12979 89
all 12980
imp 12981 89
= 3765 18
imp 12983 89
all 12984
imp 12985 89
= 3765 17
imp 12987 89
all 12988
imp 12989 89
imp 12986 12990
imp 12982 12991
all 12992
spec 1109 127 2137
spec 12993 17 12994
spec 12978 163 12995
= 163 163
spec 12966 5 2137
refl 163
law 12999
mp 12997 12998 13000
intro 13001
mp 12968 12996 13002
= 453 1111
spec 12962 1 2137
= 1160 1
= 1 12960
refl 1111
law 13008
subst 13007 1111 1112 2137 13009
+ 0 1160
= 1 13011
= 13011 1
+ 0 5574
spec 3 5574 2137
= 13011 2
refl 1112
law 13017
subst 13016 453 5574 6077 13018
subst 13013 13014 5574 13015 13019
subst 13012 1112 5574 13020 13018
subst 13006 5574 1112 13021 6077
subst 13006 1112 1111 13010 13022
mp 13004 13005 13023
intro 13024
mp 12964 13003 13025
mp 1187 2137 13026
intro 13027
gen 13028
mp 1115 2137 13029
intro 13030
dne 13031
mp 457 2137 13032
intro 13033
gen 13034
mp 1118 2137 13035
intro 13036
dne 13037
intro 13038
gen 13039
gen 13040
mp 1126 12959 13041
intro 13042
+ 5 17
= 453 13044
imp 13045 89
all 13046
imp 13047 89
= 1162 18
imp 13049 89
all 13050
imp 13051 89
imp 13052 5724
imp 6152 13053
= 1129 18
imp 13055 89
all 13056
imp 13057 89
imp 13058 5470
imp 5730 13059
all 13060
spec 1104 17 2137
spec 13061 1 13062
spec 13054 5 13063
mp 1100 13064 2137
spec 6770 1 6771
subst 5724 8 13 13066 2137
mp 13048 13065 13067
intro 13068
intro 13069
gen 13070
gen 13071
gen 13072
mp 1110 13043 13073
intro 13074
= 1162 8049
imp 13076 89
all 13077
+ 1519 1
= 13079 142
imp 13080 89
all 13081
imp 13082 89
spec 102 142 2137
subst 12982 0 17 7489 13084
intro 13085
= 128 0
imp 13087 89
all 13088
imp 13089 89
spec 1091 17 2137
+ 991 1
+ 0 142
= 13092 13093
imp 13094 89
all 13095
imp 13096 89
+ 0 5
= 2768 13098
imp 13099 89
all 13100
imp 13101 89
= 143 0
imp 13103 89
all 13104
imp 13105 89
imp 13102 13106
= 8732 18
imp 13108 89
all 13109
imp 13110 89
imp 13111 5279
all 13112
spec 181 17 2137
spec 13113 0 13114
spec 13107 127 13115
= 13079 13093
imp 13117 89
all 13118
imp 13119 89
= 13092 1519
imp 13121 89
all 13122
imp 13123 89
+ 4342 1
= 13125 8452
imp 13126 89
all 13127
imp 13128 89
+ 8452 1
= 13130 5
imp 13131 89
all 13132
imp 13133 89
= 13125 5
imp 13135 89
all 13136
imp 13137 89
imp 13134 13138
imp 13129 13139
+ 292 657
+ 13141 1
= 13142 17
imp 13143 89
all 13144
imp 13145 89
= 13142 5
imp 13147 89
all 13148
imp 13149 89
imp 123 13150
imp 13146 13151
all 13152
spec 140 8064 2137
spec 13153 8049 13154
spec 13140 4369 13155
= 8064 8049
= 991 1
imp 13158 13138
spec 125 8064 2137
spec 13159 8049 13160
mp 13157 13161 8071
mp 13124 13156 13162
= 143 13093
imp 13164 89
all 13165
imp 13166 89
= 13130 292
imp 13168 89
all 13169
imp 13170 89
imp 5283 13134
imp 13171 13172
+ 657 292
+ 13174 1
= 13175 17
imp 13176 89
all 13177
imp 13178 89
= 13175 5
imp 13180 89
all 13181
imp 13182 89
imp 123 13183
imp 13179 13184
all 13185
spec 140 8049 2137
spec 13186 127 13187
spec 13173 4369 13188
mp 13083 13189 2137
= 127 4369
imp 10385 5283
spec 125 127 2137
spec 13192 4369 13193
= 1 13093
refl 4369
law 13196
subst 13195 4369 127 4370 13197
mp 13191 13194 13198
mp 13167 13190 13199
mp 13120 13163 13200
mp 13097 13116 13201
mp 13090 13091 13202
mp 1788 13086 13203
intro 13204
= 6916 142
imp 13206 89
all 13207
imp 13208 89
= 13079 1127
imp 13210 89
all 13211
imp 13212 89
= 13130 5413
imp 13214 89
all 13215
imp 13216 89
+ 5413 1
= 13218 5
imp 13219 89
all 13220
imp 13221 89
imp 13222 13134
imp 13217 13223
spec 13186 1162 13187
spec 13224 127 13225
= 8049 1162
imp 10328 13134
spec 125 8049 2137
spec 13228 1162 13229
= 1 1127
refl 1162
law 13232
subst 13231 1162 8049 2137 13233
mp 13227 13230 13234
mp 13213 13226 13235
= 6699 142
imp 13237 89
all 13238
imp 13239 89
= 6916 5787
imp 13241 89
all 13242
imp 13243 89
= 13218 1669
imp 13245 89
all 13246
imp 13247 89
+ 1669 1
= 13249 5
imp 13250 89
all 13251
imp 13252 89
imp 13253 13222
imp 13248 13254
+ 1715 1
= 13256 17
imp 13257 89
all 13258
imp 13259 89
= 13256 5
imp 13261 89
all 13262
imp 13263 89
imp 123 13264
imp 13260 13265
all 13266
spec 140 1162 2137
spec 13267 1160 13268
spec 13255 127 13269
= 5275 292
imp 13271 89
all 13272
imp 13273 89
= 7164 657
imp 13275 89
all 13276
imp 13277 89
= 13218 2297
imp 13279 89
all 13280
imp 13281 89
imp 123 13282
imp 13278 13283
= 8721 664
imp 13285 89
all 13286
imp 13287 89
+ 2302 1
= 13289 3977
imp 13290 89
all 13291
imp 13292 89
imp 123 13293
imp 13288 13294
all 13295
= 8783 127
imp 13297 89
all 13298
imp 13299 89
+ 3850 1
= 13301 163
imp 13302 89
all 13303
imp 13304 89
imp 123 13305
imp 13300 13306
all 13307
all 13308
spec 172 142 2137
spec 13309 142 13310
spec 13296 1 13311
spec 13284 5 13312
spec 107 142 2137
mp 13274 13313 13314
imp 487 479
spec 221 5 2137
spec 13316 1 13317
mp 215 13318 2137
mp 219 13315 13319
mp 13244 13270 13320
= 1160 127
= 5787 1
imp 13323 13253
spec 125 1160 2137
spec 13324 127 13325
mp 13322 13326 2137
mp 13240 13321 13327
mp 13209 13236 13328
mp 13083 13205 13329
mp 6156 2137 13330
intro 13331
= 3765 142
imp 13333 89
all 13334
imp 13335 89
spec 13334 1 2137
= 5077 1519
+ 1 2297
= 13339 7287
= 2297 142
imp 13340 13341
= 3763 13
= 2302 5
imp 13343 13344
all 13345
spec 46 1129 2137
spec 13346 127 13347
spec 13342 142 13348
= 3958 1
+ 5787 1129
+ 1669 2297
= 13352 1
* 292 25
* 657 150
= 13355 1
= 13355 3765
refl 13354
law 13358
subst 13357 25 5 2137 13359
subst 13356 1127 1519 2137 13360
= 1 13355
* 657 128
+ 1669 3765
= 13363 13364
spec 9207 17 9208
spec 13365 1 13366
subst 13362 13354 13351 13367 13359
subst 13353 13354 1519 13361 13368
= 3958 13339
= 1 1669
refl 5787
law 13372
subst 13371 5787 142 2137 13373
refl 5077
law 13375
subst 13370 142 5787 13374 13376
subst 13350 13351 1519 13369 13377
mp 13338 13349 13378
mp 6153 13337 13379
intro 13380
mp 13336 2137 13381
intro 13382
gen 13383
mp 122 2137 13384
intro 13385
dne 13386
mp 6156 2137 13387
intro 13388
mp 215 13332 13389
intro 13390
dne 13391
mp 6156 2137 13392
intro 13393
gen 13394
mp 13078 2137 13395
intro 13396
dne 13397
mp 6152 2137 13398
intro 13399
gen 13400
mp 456 2137 13401
intro 13402
dne 13403
intro 13404
intro 13405
gen 13406
gen 13407
gen 13408
mp 1105 13075 13409
intro 13410
spec 229 1 2137
spec 228 0 13412
mp 1090 13413 2137
mp 112 13414 5303
intro 13415
gen 13416
mp 1092 13411 13417
intro 13418
mp 1071 2137 2137
intro 13420
intro 13421
mp 1073 2137 13422
intro 13423
dne 13424
mp 483 2137 2137
intro 13426
intro 13427
mp 1070 13425 13428
intro 13429
dne 13430
mp 483 2137 13431
mp 1073 2137 5370
intro 13433
dne 13434
mp 576 2137 13435
imp 528 2151
all 13437
imp 13438 89
imp 2150 13439
imp 13440 89
imp 13441 89
imp 5353 13442
mp 13441 2137 2137
intro 13444
intro 13445
mp 13443 2137 13446
intro 13447
dne 13448
mp 13438 2137 2137
intro 13450
intro 13451
mp 13440 13449 13452
intro 13453
dne 13454
spec 13437 1 13455
mp 642 13456 2137
mp 576 13457 2137
intro 13458
intro 13459
gen 13460
mp 1077 13436 13461
intro 13462
mp 1080 13432 13463
intro 13464
intro 13465
gen 13466
gen 13467
gen 13468
mp 1087 13419 13469
intro 13470
imp 1064 1037
all 13472
imp 1246 89
all 13474
imp 13475 89
ind 1064
spec 13474 0 2137
mp 355 13478 2137
intro 13479
mp 13476 13477 13480
spec 1037 1 2137
intro 13482
gen 13483
mp 13473 13481 13484
mp 1065 13471 13485
intro 13486
imp 1318 89
all 13488
imp 13489 89
imp 1037 13490
all 13491
imp 1275 89
all 13493
imp 13494 89
ind 1037
spec 13493 51 2137
mp 383 13497 2137
intro 13498
mp 13495 13496 13499
imp 4453 89
all 13501
imp 13502 89
imp 9937 89
imp 1509 13504
spec 1033 5 2137
spec 13505 1 13506
mp 942 13507 2137
imp 1648 89
all 13509
imp 13510 89
spec 13509 13 2137
mp 1025 2137 2137
intro 13513
intro 13514
mp 1027 2137 13515
intro 13516
dne 13517
mp 1025 13512 13518
intro 13519
mp 13511 2137 13520
intro 13521
gen 13522
mp 1030 13508 13523
intro 13524
dne 13525
mp 13503 2137 13526
intro 13527
gen 13528
mp 1036 2137 13529
intro 13530
dne 13531
intro 13532
gen 13533
mp 13492 13500 13534
mp 1038 13487 13535
intro 13536
= 10003 1620
imp 13538 89
all 13539
imp 13540 89
+ 1625 8547
= 17 13542
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
imp 13541 13547
imp 13548 89
imp 13549 89
imp 1617 13550
imp 13551 89
imp 13552 89
imp 278 13553
imp 13554 89
imp 13555 89
imp 261 13556
imp 13557 89
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
imp 4535 13565
imp 13566 89
imp 13567 89
all 13568
imp 13569 89
+ 8819 1
= 13571 4693
imp 13572 89
all 13573
imp 13574 89
+ 4698 8686
= 17 13576
imp 13577 89
all 13578
imp 13579 89
imp 13580 89
imp 13575 13581
imp 13582 89
imp 13583 89
imp 4690 13584
imp 13585 89
imp 13586 89
imp 278 13587
imp 13588 89
imp 13589 89
imp 261 13590
imp 13591 89
imp 13592 89
all 13593
imp 13594 89
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
imp 9964 13599
imp 13600 89
imp 13601 89
all 13602
imp 13603 89
+ 127 664
s 13605
+ 13606 1
= 13607 4801
imp 13608 89
all 13609
imp 13610 89
+ 4806 13605
= 17 13612
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
imp 13611 13617
imp 13618 89
imp 13619 89
imp 4798 13620
imp 13621 89
imp 13622 89
imp 278 13623
imp 13624 89
imp 13625 89
imp 261 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
imp 13631 89
all 13632
imp 13633 89
imp 13634 89
imp 10059 13635
imp 13636 89
imp 13637 89
all 13638
imp 13639 89
spec 13638 1 2137
= 142 254
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
imp 252 13646
imp 13647 89
= 142 271
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
imp 269 13653
imp 13654 89
= 664 294
imp 13656 89
all 13657
imp 13658 89
imp 13659 89
imp 291 13660
imp 13661 89
= 664 309
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
imp 307 13667
imp 13668 89
= 664 327
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
imp 325 13674
imp 13675 89
imp 13669 13676
imp 13662 13677
imp 1322 13678
all 13679
all 13680
all 13681
= 184 1329
imp 13683 89
all 13684
imp 13685 89
+ 1334 17
= 142 13687
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
imp 13686 13692
imp 13693 89
imp 13694 89
imp 13682 13695
imp 13696 89
imp 13697 89
imp 13655 13698
imp 13699 89
imp 13700 89
imp 13648 13701
imp 13702 89
imp 13703 89
all 13704
imp 13705 89
spec 9962 17 2137
= 246 11779
imp 13708 89
all 13709
imp 13710 89
+ 11784 0
= 127 13712
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
imp 13711 13717
imp 13718 89
= 263 11637
imp 13720 89
all 13721
imp 13722 89
+ 11642 51
= 127 13724
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
imp 13723 13729
imp 13730 89
= 184 544
imp 13732 89
all 13733
imp 13734 89
* 1 544
+ 13736 17
= 657 13737
imp 13738 89
all 13739
imp 13740 89
imp 13741 89
imp 13735 13742
imp 13743 89
* 280 292
s 13745
= 7 13746
imp 13747 89
all 13748
imp 13749 89
* 1 13746
+ 13751 5
= 657 13752
imp 13753 89
all 13754
imp 13755 89
imp 13756 89
imp 13750 13757
imp 13758 89
* 319 292
s 13760
= 318 13761
imp 13762 89
all 13763
imp 13764 89
* 1 13761
+ 13766 18
= 657 13767
imp 13768 89
all 13769
imp 13770 89
imp 13771 89
imp 13765 13772
imp 13773 89
imp 13759 13774
imp 13744 13775
imp 946 13776
all 13777
all 13778
all 13779
imp 13780 10696
imp 13781 89
imp 13782 89
imp 13731 13783
imp 13784 89
imp 13785 89
imp 13719 13786
imp 13787 89
spec 13704 5 2137
mp 13719 2137 2137
mp 13731 2137 2137
= 10953 1358
imp 13792 89
all 13793
imp 13794 89
* 706 657
s 13796
= 810 13797
imp 13798 89
all 13799
imp 13800 89
* 1 13797
+ 13802 127
= 664 13803
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
imp 13801 13808
imp 13809 89
* 912 657
s 13811
= 7 13812
imp 13813 89
all 13814
imp 13815 89
* 1 13812
+ 13817 5
= 664 13818
imp 13819 89
all 13820
imp 13821 89
imp 13822 89
imp 13816 13823
imp 13824 89
* 1288 657
s 13826
= 10989 13827
imp 13828 89
all 13829
imp 13830 89
* 1 13827
+ 13832 150
= 664 13833
imp 13834 89
all 13835
imp 13836 89
imp 13837 89
imp 13831 13838
imp 13839 89
imp 13825 13840
imp 13810 13841
imp 13795 13842
= 11008 3046
imp 13844 89
all 13845
imp 13846 89
* 708 664
s 13848
= 184 13849
imp 13850 89
all 13851
imp 13852 89
* 1 13849
+ 13854 17
= 835 13855
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
imp 13853 13860
imp 13861 89
* 994 664
s 13863
= 7 13864
imp 13865 89
all 13866
imp 13867 89
* 1 13864
+ 13869 5
= 835 13870
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
imp 13868 13875
imp 13876 89
* 995 664
s 13878
= 318 13879
imp 13880 89
all 13881
imp 13882 89
* 1 13879
+ 13884 18
= 835 13885
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
imp 13883 13890
imp 13891 89
imp 13877 13892
imp 13862 13893
imp 13847 13894
all 13895
* 279 835
s 13897
= 184 13898
imp 13899 89
all 13900
imp 13901 89
* 1 13898
+ 13903 17
= 868 13904
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
imp 13902 13909
imp 13910 89
* 280 835
s 13912
= 7 13913
imp 13914 89
all 13915
imp 13916 89
* 1 13913
+ 13918 5
= 868 13919
imp 13920 89
all 13921
imp 13922 89
imp 13923 89
imp 13917 13924
imp 13925 89
* 319 835
s 13927
= 318 13928
imp 13929 89
all 13930
imp 13931 89
* 1 13928
+ 13933 18
= 868 13934
imp 13935 89
all 13936
imp 13937 89
imp 13938 89
imp 13932 13939
imp 13940 89
imp 13926 13941
imp 13911 13942
imp 4756 13943
all 13944
all 13945
spec 13946 17 2137
spec 13896 5 13947
spec 13843 1 13948
= 8783 981
imp 13950 89
all 13951
imp 13952 89
= 10953 868
imp 13954 89
all 13955
imp 13956 89
= 2757 5
imp 13958 89
all 13959
imp 13960 89
imp 13961 11131
imp 13957 13962
spec 11144 664 11146
spec 13963 903 13964
mp 946 13965 2137
spec 117 664 2137
mp 13953 13966 13967
mp 1448 13949 13968
mp 13744 13969 2137
mp 13759 13970 2137
intro 13971
intro 13972
intro 13973
gen 13974
gen 13975
gen 13976
mp 13780 2137 13977
mp 10695 13978 2137
intro 13979
mp 13782 13791 13980
intro 13981
mp 13785 13790 13982
intro 13983
mp 13788 13789 13984
intro 13985
mp 13706 13707 13986
intro 13987
mp 9964 2137 13988
= 184 1609
imp 13990 89
all 13991
imp 13992 89
imp 673 425
imp 13993 13994
all 13995
all 13996
imp 13997 89
imp 13583 13998
imp 13999 89
imp 14000 89
all 14001
imp 14002 89
imp 14003 89
all 14004
= 184 4682
imp 14006 89
all 14007
imp 14008 89
imp 14009 845
all 14010
all 14011
imp 14012 89
imp 4814 14013
imp 14014 89
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
all 14019
imp 14020 89
imp 877 425
imp 828 14022
all 14023
all 14024
imp 14025 89
imp 824 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
all 14032
imp 14033 89
all 14034
= 2353 837
imp 14036 89
all 14037
imp 14038 89
imp 14039 89
imp 834 14040
imp 14041 89
imp 14042 425
imp 828 14043
all 14044
all 14045
imp 14046 89
imp 824 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
all 14053
imp 14054 89
all 14055
all 14056
spec 860 17 2137
spec 14057 5 14058
spec 14035 912 14059
spec 14021 2818 14060
s 8694
+ 14062 1
= 14063 4801
imp 14064 89
all 14065
imp 14066 89
+ 4806 8694
= 17 14068
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
imp 14067 14073
imp 14074 89
imp 14075 89
imp 4798 14076
imp 14077 89
imp 14078 89
imp 278 14079
imp 14080 89
imp 14081 89
imp 261 14082
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
all 14088
imp 14089 89
+ 292 835
s 14091
+ 14092 1
= 14093 4882
imp 14094 89
all 14095
imp 14096 89
+ 4887 14091
= 17 14098
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
imp 14097 14103
imp 14104 89
imp 14105 89
imp 4879 14106
imp 14107 89
imp 14108 89
imp 278 14109
imp 14110 89
imp 14111 89
imp 261 14112
imp 14113 89
imp 14114 89
all 14115
imp 14116 89
imp 14117 89
all 14118
imp 14119 89
= 127 254
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
imp 252 14125
imp 14126 89
= 127 271
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
imp 269 14132
imp 14133 89
= 657 309
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
imp 307 14139
imp 14140 89
= 657 327
imp 14142 89
all 14143
imp 14144 89
imp 14145 89
imp 325 14146
imp 14147 89
imp 14141 14148
imp 11698 14149
imp 4794 14150
all 14151
all 14152
all 14153
= 127 14068
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
imp 14067 14159
imp 14160 89
imp 14161 89
imp 14154 14162
imp 14163 89
imp 14164 89
imp 14134 14165
imp 14166 89
imp 14167 89
imp 14127 14168
imp 14169 89
imp 14170 89
all 14171
imp 14172 89
spec 14118 5 2137
spec 14171 1 2137
* 51 142
s 14176
= 246 14177
imp 14178 89
all 14179
imp 14180 89
* 1 14177
+ 14182 0
= 292 14183
imp 14184 89
all 14185
imp 14186 89
imp 14187 89
imp 14181 14188
imp 14189 89
= 246 1279
imp 14191 89
all 14192
imp 14193 89
= 246 982
imp 14195 89
all 14196
imp 14197 89
* 51 292
s 14199
= 7 14200
imp 14201 89
all 14202
imp 14203 89
* 1 14200
+ 14205 5
= 657 14206
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
imp 14204 14211
imp 14212 89
imp 14213 11804
imp 14198 14214
spec 13996 0 2137
spec 14215 0 14216
spec 359 1327 2137
mp 14194 14217 14218
mp 14190 14219 2137
mp 261 2137 14220
* 262 142
s 14222
= 263 14223
imp 14224 89
all 14225
imp 14226 89
* 1 14223
+ 14228 51
= 292 14229
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
imp 14227 14234
imp 14235 89
= 263 1279
imp 14237 89
all 14238
imp 14239 89
= 263 982
imp 14241 89
all 14242
imp 14243 89
* 262 292
s 14245
= 7 14246
imp 14247 89
all 14248
imp 14249 89
* 1 14246
+ 14251 5
= 657 14252
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
imp 14250 14257
imp 14258 89
imp 14259 11662
imp 14244 14260
spec 13996 51 2137
spec 14261 51 14262
= 246 903
imp 14264 89
all 14265
imp 14266 89
= 263 6
imp 14268 89
all 14269
imp 14270 89
imp 444 14271
spec 190 51 2137
spec 14272 1327 14273
spec 359 657 2137
mp 14267 14274 14275
mp 14240 14263 14276
mp 14236 14277 2137
mp 278 2137 14278
= 17 868
imp 14280 89
* 319 664
s 14282
= 318 14283
imp 14284 89
all 14285
imp 14286 89
* 1 14283
+ 14288 18
= 835 14289
imp 14290 89
all 14291
imp 14292 89
imp 14293 89
imp 14287 14294
imp 14295 89
+ 319 1
= 14297 4682
imp 14298 89
all 14299
imp 14300 89
+ 1288 1
= 14302 2188
imp 14303 89
all 14304
imp 14305 89
* 1288 835
s 14307
= 7 14308
imp 14309 89
all 14310
imp 14311 89
* 1 14308
+ 14313 5
= 868 14314
imp 14315 89
all 14316
imp 14317 89
imp 14318 89
imp 14312 14319
imp 14320 89
* 1288 292
s 14322
= 7 14323
imp 14324 89
all 14325
imp 14326 89
* 1 14323
+ 14328 5
= 657 14329
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
imp 14327 14334
imp 14335 89
imp 14321 14336
imp 14306 14337
= 184 3355
imp 14339 89
all 14340
imp 14341 89
* 183 868
s 14343
= 7 14344
imp 14345 89
all 14346
imp 14347 89
* 1 14344
+ 14349 5
= 2353 14350
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
imp 14348 14355
imp 14356 89
imp 14357 673
imp 14342 14358
all 14359
spec 14360 11145 2137
spec 14338 8 14361
= 14302 6
imp 14363 89
all 14364
imp 14365 89
imp 11131 14366
spec 190 11145 2137
spec 14367 1358 14368
mp 3050 14369 2137
mp 14301 14362 14370
* 280 664
s 14372
= 7 14373
imp 14374 89
all 14375
imp 14376 89
* 1 14373
+ 14378 5
= 835 14379
imp 14380 89
all 14381
imp 14382 89
imp 14383 89
imp 14377 14384
imp 14385 89
* 279 664
s 14387
= 184 14388
imp 14389 89
all 14390
imp 14391 89
* 1 14388
+ 14393 17
= 835 14394
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
imp 14392 14399
imp 14400 89
= 10953 2187
imp 14402 89
all 14403
imp 14404 89
* 706 835
s 14406
= 810 14407
imp 14408 89
all 14409
imp 14410 89
* 1 14407
+ 14412 127
= 868 14413
imp 14414 89
all 14415
imp 14416 89
imp 14417 89
imp 14411 14418
imp 14419 89
* 912 835
s 14421
= 7 14422
imp 14423 89
all 14424
imp 14425 89
* 1 14422
+ 14427 5
= 868 14428
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
imp 14426 14433
imp 14434 89
= 10989 14308
imp 14436 89
all 14437
imp 14438 89
+ 14313 150
= 868 14440
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
imp 14439 14445
imp 14446 89
imp 14435 14447
imp 14420 14448
imp 14405 14449
= 11008 3315
imp 14451 89
all 14452
imp 14453 89
* 708 868
s 14455
= 184 14456
imp 14457 89
all 14458
imp 14459 89
* 1 14456
+ 14461 17
= 2353 14462
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
imp 14460 14467
imp 14468 89
* 994 868
s 14470
= 7 14471
imp 14472 89
all 14473
imp 14474 89
* 1 14471
+ 14476 5
= 2353 14477
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
imp 14475 14482
imp 14483 89
* 995 868
s 14485
= 318 14486
imp 14487 89
all 14488
imp 14489 89
* 1 14486
+ 14491 18
= 2353 14492
imp 14493 89
all 14494
imp 14495 89
imp 14496 89
imp 14490 14497
imp 14498 89
imp 14484 14499
imp 14469 14500
imp 14454 14501
all 14502
* 279 2353
s 14504
= 184 14505
imp 14506 89
all 14507
imp 14508 89
* 1 14505
+ 14510 17
= 1657 14511
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
imp 14509 14516
imp 14517 89
* 280 2353
s 14519
= 7 14520
imp 14521 89
all 14522
imp 14523 89
* 1 14520
+ 14525 5
= 1657 14526
imp 14527 89
all 14528
imp 14529 89
imp 14530 89
imp 14524 14531
imp 14532 89
* 319 2353
s 14534
= 318 14535
imp 14536 89
all 14537
imp 14538 89
* 1 14535
+ 14540 18
= 1657 14541
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
imp 14539 14546
imp 14547 89
imp 14533 14548
imp 14518 14549
imp 10275 14550
all 14551
all 14552
spec 14553 17 2137
spec 14503 5 14554
spec 14450 1 14555
mp 3050 14556 2137
= 810 4682
imp 14558 89
all 14559
imp 14560 89
all 14360
= 184 3536
imp 14563 89
all 14564
imp 14565 89
* 183 2353
s 14567
= 7 14568
imp 14569 89
all 14570
imp 14571 89
* 1 14568
+ 14573 5
= 1657 14574
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
imp 14572 14579
imp 14580 89
imp 14581 844
imp 14566 14582
all 14583
all 14584
= 707 2188
imp 14586 89
all 14587
imp 14588 89
* 706 292
s 14590
= 7 14591
imp 14592 89
all 14593
imp 14594 89
* 1 14591
+ 14596 5
= 657 14597
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
imp 14595 14602
imp 14603 89
= 7 14407
imp 14605 89
all 14606
imp 14607 89
+ 14412 5
= 868 14609
imp 14610 89
all 14611
imp 14612 89
imp 14613 89
imp 14608 14614
imp 14615 89
imp 14604 14616
imp 14589 14617
imp 14585 14618
s 2178
= 184 14620
imp 14621 89
all 14622
imp 14623 89
* 183 1657
s 14625
= 7 14626
imp 14627 89
all 14628
imp 14629 89
* 1 14626
+ 14631 5
= 2539 14632
imp 14633 89
all 14634
imp 14635 89
imp 14636 89
imp 14630 14637
imp 14638 89
imp 14639 877
imp 14624 14640
all 14641
all 14642
imp 673 14357
imp 14342 14644
imp 14643 14645
all 14646
* 183 2539
s 14648
= 7 14649
imp 14650 89
all 14651
imp 14652 89
* 1 14649
+ 14654 5
= 2614 14655
imp 14656 89
all 14657
imp 14658 89
imp 14659 89
imp 14653 14660
imp 14661 89
imp 14662 14357
imp 656 14663
all 14664
all 14665
imp 844 14581
imp 885 14667
imp 14666 14668
all 14669
all 14670
* 183 2614
s 14672
= 7 14673
imp 14674 89
all 14675
imp 14676 89
* 1 14673
+ 14678 5
= 2177 14679
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
imp 14677 14684
imp 14685 89
= 1657 666
imp 14687 89
all 14688
imp 14689 89
imp 14690 89
imp 663 14691
imp 14692 89
imp 14686 14693
imp 656 14694
all 14695
all 14696
= 868 788
imp 14698 89
all 14699
imp 14700 89
imp 14701 89
imp 786 14702
imp 14703 89
imp 14704 14639
imp 885 14705
imp 14697 14706
all 14707
all 14708
all 14709
* 183 2177
s 14711
= 7 14712
imp 14713 89
all 14714
imp 14715 89
* 1 14712
+ 14717 5
= 2527 14718
imp 14719 89
all 14720
imp 14721 89
imp 14722 89
imp 14716 14723
imp 14724 89
imp 14725 673
imp 656 14726
all 14727
all 14728
imp 892 14662
imp 885 14730
imp 14729 14731
all 14732
all 14733
all 14734
all 14735
= 2603 870
imp 14737 89
all 14738
imp 14739 89
imp 14740 89
imp 867 14741
imp 14742 89
imp 14743 673
imp 656 14744
all 14745
all 14746
= 2177 666
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
imp 663 14752
imp 14753 89
imp 892 14754
imp 885 14755
imp 14747 14756
all 14757
all 14758
all 14759
all 14760
all 14761
spec 901 664 2137
spec 14762 657 14763
spec 14736 142 14764
spec 14710 127 14765
spec 14671 1609 14766
spec 14647 17 14767
spec 14619 5 14768
mp 14562 14769 2137
= 810 280
imp 14771 89
all 14772
imp 14773 89
= 707 912
imp 14775 89
all 14776
imp 14777 89
imp 11131 7115
imp 14778 14779
= 1554 17
imp 14781 89
all 14782
imp 14783 89
imp 123 7355
imp 14784 14785
all 14786
spec 140 183 2137
spec 14787 11145 14788
spec 14780 1609 14789
spec 117 183 2137
mp 14774 14790 14791
mp 4686 14792 2137
mp 14561 14770 14793
mp 301 14794 2137
mp 14401 14557 14795
= 10953 2188
imp 14797 89
all 14798
imp 14799 89
* 912 292
s 14801
= 7 14802
imp 14803 89
all 14804
imp 14805 89
* 1 14802
+ 14807 5
= 657 14808
imp 14809 89
all 14810
imp 14811 89
imp 14812 89
imp 14806 14813
imp 14814 89
imp 14815 14435
imp 14800 14816
imp 14585 14817
spec 14647 183 14767
spec 14818 1 14819
mp 14562 14820 2137
mp 4686 14821 2137
mp 316 14822 2137
mp 14386 14796 14823
mp 14296 14371 14824
intro 14825
= 810 2353
imp 14827 89
all 14828
imp 14829 89
= 10953 6
imp 14831 89
all 14832
imp 14833 89
imp 7115 14834
spec 190 183 2137
spec 14835 868 14836
= 128 2353
imp 14838 89
all 14839
imp 14840 89
imp 6946 7115
imp 780 14842
spec 225 17 2137
spec 14843 868 14844
= 810 3046
imp 14846 89
all 14847
imp 14848 89
imp 7143 780
spec 467 17 2137
spec 14850 868 14851
imp 14834 7115
spec 467 183 2137
spec 14853 1358 14854
mp 4686 14855 2137
mp 14849 14852 14856
mp 14841 14845 14857
mp 14281 14858 2137
mp 14830 14837 14859
mp 3050 14826 14860
mp 334 2137 14861
intro 14862
s 8049
+ 14864 1
s 6
s 14866
* 14867 292
s 14868
= 14865 14869
imp 14870 89
all 14871
imp 14872 89
* 1 14869
+ 14874 8049
= 657 14875
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
imp 14873 14880
imp 14881 89
subst 1789 17 868 2137 4107
s 13044
+ 14884 1
s 2188
* 14886 292
s 14887
= 14885 14888
imp 14889 89
all 14890
imp 14891 89
* 1 14888
+ 14893 13044
= 657 14894
imp 14895 89
all 14896
imp 14897 89
imp 14898 89
imp 14892 14899
imp 14900 89
* 3046 142
s 14902
= 184 14903
imp 14904 89
all 14905
imp 14906 89
* 1 14903
+ 14908 17
= 292 14909
imp 14910 89
all 14911
imp 14912 89
imp 14913 89
imp 14907 14914
imp 14915 89
= 4076 14903
imp 14917 89
all 14918
imp 14919 89
+ 14908 657
= 292 14921
imp 14922 89
all 14923
imp 14924 89
imp 14925 89
imp 14920 14926
imp 14927 89
* 2187 292
s 14929
= 2499 14930
imp 14931 89
all 14932
imp 14933 89
* 1 14930
+ 14935 664
= 657 14936
imp 14937 89
all 14938
imp 14939 89
imp 14940 89
imp 14934 14941
imp 14942 89
= 7 14930
imp 14944 89
all 14945
imp 14946 89
+ 14935 5
= 657 14948
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
imp 14947 14953
imp 14954 89
imp 14955 10327
imp 14943 14956
* 3315 657
s 14958
= 184 14959
imp 14960 89
all 14961
imp 14962 89
* 1 14959
+ 14964 17
= 664 14965
imp 14966 89
all 14967
imp 14968 89
imp 14969 89
imp 14963 14970
imp 14971 89
= 7 14959
imp 14973 89
all 14974
imp 14975 89
+ 14964 5
= 664 14977
imp 14978 89
all 14979
imp 14980 89
imp 14981 89
imp 14976 14982
imp 14983 89
imp 14984 119
imp 14972 14985
all 14986
= 7 14388
imp 14988 89
all 14989
imp 14990 89
+ 14393 5
= 835 14992
imp 14993 89
all 14994
imp 14995 89
imp 14996 89
imp 14991 14997
imp 14998 89
imp 14999 119
imp 14401 15000
all 15001
all 15002
= 868 294
imp 15004 89
all 15005
imp 15006 89
imp 15007 89
imp 291 15008
imp 15009 89
= 868 762
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 761 15015
imp 15016 89
imp 15017 119
imp 15010 15018
all 15019
all 15020
all 15021
spec 775 142 2137
spec 15022 127 15023
spec 15003 868 15024
spec 14987 292 15025
spec 14957 5 15026
* 3046 664
s 15028
= 4076 15029
imp 15030 89
all 15031
imp 15032 89
* 1 15029
+ 15034 657
= 835 15035
imp 15036 89
all 15037
imp 15038 89
imp 15039 89
imp 15033 15040
imp 15041 89
= 3314 4682
imp 15043 89
all 15044
imp 15045 89
= 11195 2188
imp 15047 89
all 15048
imp 15049 89
* 2187 835
s 15051
= 7 15052
imp 15053 89
all 15054
imp 15055 89
* 1 15052
+ 15057 5
= 868 15058
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
imp 15056 15063
imp 15064 89
imp 15065 14955
imp 15050 15066
spec 14360 868 2137
spec 15067 292 15068
= 11195 2187
imp 15070 89
all 15071
imp 15072 89
imp 11203 11203
imp 15073 15074
+ 3315 1
= 15076 17
imp 15077 89
all 15078
imp 15079 89
= 15076 5
imp 15081 89
all 15082
imp 15083 89
imp 123 15084
imp 15080 15085
all 15086
spec 140 1358 2137
spec 15087 1358 15088
spec 15075 1609 15089
spec 107 1358 2137
mp 11192 15090 15091
spec 117 1358 2137
mp 15046 15092 15093
mp 15046 15069 15094
mp 15042 15095 2137
mp 14928 15027 15096
s 7246
= 810 15098
imp 15099 89
all 15100
imp 15101 89
* 1 15098
+ 15103 127
= 657 15104
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
imp 15102 15109
imp 15110 89
subst 15111 17 868 2137 2137
mp 14916 15097 15112
+ 664 5
s 15114
+ 15115 1
= 15116 14888
imp 15117 89
all 15118
imp 15119 89
+ 14893 15114
= 657 15121
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
imp 15120 15126
imp 15127 89
* 4682 142
s 15129
= 7 15130
imp 15131 89
all 15132
imp 15133 89
* 1 15130
+ 15135 5
= 292 15136
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
imp 15134 15141
imp 15142 89
= 3275 15130
imp 15144 89
all 15145
imp 15146 89
+ 15135 868
= 292 15148
imp 15149 89
all 15150
imp 15151 89
imp 15152 89
imp 15147 15153
imp 15154 89
* 2188 292
s 15156
= 3314 15157
imp 15158 89
all 15159
imp 15160 89
* 1 15157
+ 15162 2353
= 657 15163
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
imp 15161 15168
imp 15169 89
= 7 15157
imp 15171 89
all 15172
imp 15173 89
+ 15162 5
= 657 15175
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
imp 15174 15180
imp 15181 89
= 868 1
imp 15182 15183
imp 15170 15184
* 3355 657
s 15186
= 184 15187
imp 15188 89
all 15189
imp 15190 89
* 1 15187
+ 15192 17
= 664 15193
imp 15194 89
all 15195
imp 15196 89
imp 15197 89
imp 15191 15198
imp 15199 89
= 7 15187
imp 15201 89
all 15202
imp 15203 89
+ 15192 5
= 664 15205
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
imp 15204 15210
imp 15211 89
imp 15212 119
imp 15200 15213
all 15214
spec 15003 1358 15024
spec 15215 835 15216
spec 15185 1 15217
* 4682 664
s 15219
= 3275 15220
imp 15221 89
all 15222
imp 15223 89
* 1 15220
+ 15225 868
= 835 15226
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
imp 15224 15231
imp 15232 89
+ 4682 1
= 15234 4682
imp 15235 89
all 15236
imp 15237 89
+ 2188 1
= 15239 2188
imp 15240 89
all 15241
imp 15242 89
* 2188 835
s 15244
= 7 15245
imp 15246 89
all 15247
imp 15248 89
* 1 15245
+ 15250 5
= 868 15251
imp 15252 89
all 15253
imp 15254 89
imp 15255 89
imp 15249 15256
imp 15257 89
imp 15258 15182
imp 15243 15259
spec 14360 1358 2137
spec 15260 835 15261
spec 107 1609 2137
mp 15238 15262 15263
mp 15233 15264 2137
mp 15155 15218 15265
* 14866 292
s 15267
= 184 15268
imp 15269 89
all 15270
imp 15271 89
* 1 15268
+ 15273 17
= 657 15274
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
imp 15272 15279
imp 15280 89
subst 15281 17 868 2137 2137
mp 15143 15266 15282
subst 15128 835 1 15283 2137
subst 14901 292 5 15113 15284
subst 14882 868 17 14883 15285
mp 334 2137 15286
intro 15287
mp 14281 14863 15288
intro 15289
dne 15290
intro 15291
intro 15292
intro 15293
gen 15294
gen 15295
gen 15296
mp 4690 2137 15297
mp 13583 15298 2137
intro 15299
mp 13586 14279 15300
intro 15301
mp 13589 14221 15302
intro 15303
mp 13592 14175 15304
intro 15305
mp 14173 14174 15306
intro 15307
intro 15308
mp 13997 2137 2137
intro 15310
intro 15311
mp 13999 2137 15312
intro 15313
dne 15314
mp 13997 15309 15315
intro 15316
mp 13583 2137 2137
intro 15318
intro 15319
mp 13999 2137 15320
intro 15321
dne 15322
mp 13583 15317 15323
intro 15324
mp 14000 15325 2137
mp 14120 2137 15326
intro 15327
gen 15328
mp 14002 2137 15329
intro 15330
dne 15331
mp 14090 2137 15332
intro 15333
gen 15334
mp 14005 14061 15335
intro 15336
dne 15337
mp 13598 13989 15338
intro 15339
mp 13601 13641 15340
intro 15341
mp 13640 2137 15342
intro 15343
gen 15344
mp 10697 10711 15345
intro 15346
dne 15347
intro 15348
mp 927 2137 2137
intro 15350
intro 15351
mp 929 2137 15352
intro 15353
dne 15354
mp 927 15349 15355
intro 15356
mp 911 2137 2137
intro 15358
intro 15359
mp 929 2137 15360
intro 15361
dne 15362
mp 911 15357 15363
intro 15364
mp 930 2137 2137
intro 15366
intro 15367
mp 932 2137 15368
intro 15369
dne 15370
mp 930 15365 15371
intro 15372
mp 932 2137 11594
intro 15374
dne 15375
mp 278 15373 15376
intro 15377
mp 933 2137 2137
intro 15379
intro 15380
mp 935 2137 15381
intro 15382
dne 15383
mp 933 15378 15384
intro 15385
mp 935 2137 11610
intro 15387
dne 15388
mp 261 15386 15389
intro 15390
mp 936 15391 2137
mp 13604 2137 15392
intro 15393
gen 15394
mp 938 2137 15395
intro 15396
dne 15397
mp 13570 2137 15398
intro 15399
gen 15400
mp 941 2137 15401
intro 15402
dne 15403
intro 15404
gen 15405
gen 15406
mp 1034 13537 15407
intro 15408
imp 14999 89
all 15410
imp 877 89
all 15412
imp 15413 89
= 2353 418
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
imp 407 15419
imp 15420 89
imp 15421 89
all 15422
imp 15423 89
all 15424
spec 435 657 2137
spec 15425 292 15426
spec 15414 5 15427
= 7 544
imp 15429 89
all 15430
imp 15431 89
+ 13736 5
= 657 15433
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
imp 15432 15438
imp 15439 89
= 184 13797
imp 15441 89
all 15442
imp 15443 89
+ 13802 17
= 664 15445
imp 15446 89
all 15447
imp 15448 89
imp 15449 89
imp 15444 15450
imp 15451 89
= 7 13797
imp 15453 89
all 15454
imp 15455 89
+ 13802 5
= 664 15457
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
imp 15456 15462
imp 15463 89
imp 15464 119
imp 15452 15465
= 7 13849
imp 15467 89
all 15468
imp 15469 89
+ 13854 5
= 835 15471
imp 15472 89
all 15473
imp 15474 89
imp 15475 89
imp 15470 15476
imp 15477 89
imp 15478 119
imp 13862 15479
all 15480
= 7 13898
imp 15482 89
all 15483
imp 15484 89
+ 13903 5
= 868 15486
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
imp 15485 15491
imp 15492 89
imp 15493 119
imp 13911 15494
all 15495
all 15496
= 2353 294
imp 15498 89
all 15499
imp 15500 89
imp 15501 89
imp 291 15502
imp 15503 89
= 2353 762
imp 15505 89
all 15506
imp 15507 89
imp 15508 89
imp 761 15509
imp 15510 89
imp 15511 119
imp 15504 15512
all 15513
all 15514
all 15515
spec 775 292 2137
spec 15516 142 15517
spec 15497 17 15518
spec 15481 1 15519
spec 15466 5 15520
= 810 142
imp 15522 89
all 15523
imp 15524 89
= 707 292
imp 15526 89
all 15527
imp 15528 89
imp 14616 15464
imp 15529 15530
imp 14357 844
imp 828 15532
all 15533
spec 15534 17 2137
spec 15531 1 15535
mp 15525 15536 2137
mp 14999 15537 2137
mp 15440 15521 15538
mp 13744 15539 2137
subst 14616 1 5 15540 2137
mp 14401 2137 15541
intro 15542
gen 15543
mp 15411 15428 15544
intro 15545
dne 15546
intro 15547
intro 15548
intro 15549
gen 15550
gen 15551
gen 15552
gen 15553
gen 15554
gen 15555
gen 15556
mp 902 15409 15557
intro 15558
imp 524 483
imp 444 15560
all 15561
+ 292 17
+ 15563 1
= 15564 5
imp 15565 89
all 15566
imp 15567 89
imp 15568 89
imp 15562 15569
imp 15570 89
imp 15571 89
imp 444 15572
imp 15573 89
imp 15574 89
all 15575
+ 8677 1
= 15577 5
imp 15578 89
all 15579
imp 15580 89
imp 15581 89
imp 486 15582
imp 15583 89
imp 15584 89
imp 444 15585
imp 15586 89
imp 15587 89
all 15588
imp 15589 89
spec 496 128 2137
spec 15590 5 15591
imp 6430 14022
all 15593
all 15594
imp 15595 89
imp 1425 15596
imp 15597 89
imp 15598 89
all 15599
imp 15600 89
imp 15601 89
all 15602
imp 15603 89
imp 844 795
imp 828 15605
all 15606
all 15607
imp 15608 89
all 15609
= 8 292
imp 15611 89
all 15612
imp 15613 89
imp 15614 483
imp 444 15615
all 15616
imp 877 795
imp 6430 15618
all 15619
all 15620
imp 15621 89
all 15622
imp 15623 89
imp 7168 15624
imp 15617 15625
imp 444 15626
= 8721 5
imp 15628 89
all 15629
imp 15630 89
imp 14357 795
imp 656 15632
all 15633
all 15634
imp 15635 89
all 15636
imp 15637 89
imp 15631 15638
imp 486 15639
imp 444 15640
all 15641
= 8783 5
imp 15643 89
all 15644
imp 15645 89
imp 14693 795
imp 656 15647
all 15648
all 15649
imp 15650 89
all 15651
imp 15652 89
imp 15646 15653
imp 486 15654
imp 444 15655
all 15656
all 15657
spec 808 142 2137
spec 15658 127 15659
spec 15642 17 15660
spec 15627 1 15661
mp 444 15662 2137
mp 15562 15663 2137
= 5275 15563
imp 15665 89
all 15666
imp 15667 89
= 7164 8677
imp 15669 89
all 15670
imp 15671 89
imp 15581 7168
imp 15672 15673
= 8721 17
imp 15675 89
all 15676
imp 15677 89
imp 123 15631
imp 15678 15679
all 15680
spec 140 142 2137
spec 15681 2767 15682
spec 15674 1 15683
= 2767 2767
spec 15666 5 2137
refl 2767
law 15687
mp 15685 15686 15688
intro 15689
mp 15668 15684 15690
mp 15568 15691 2137
mp 5283 15664 15692
= 184 835
imp 15694 89
all 15695
imp 15696 89
imp 14357 425
imp 15697 15698
all 15699
all 15700
imp 15701 89
imp 1566 15702
imp 15703 89
imp 15704 89
all 15705
imp 15706 89
imp 15707 89
all 15708
imp 15709 89
* 708 127
s 15711
= 707 15712
imp 15713 89
all 15714
imp 15715 89
* 1 15712
+ 15717 142
= 5 15718
imp 15719 89
all 15720
imp 15721 89
imp 15722 89
imp 15716 15723
imp 15724 89
= 7 541
imp 15726 89
all 15727
imp 15728 89
* 1 541
+ 15730 5
= 142 15731
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
imp 15729 15736
imp 15737 89
= 127 15731
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
imp 15729 15743
imp 15744 89
imp 15738 15745
imp 6430 15746
all 15747
all 15748
imp 15749 89
imp 15725 15750
imp 15751 89
imp 15752 89
all 15753
imp 15614 576
imp 444 15755
all 15756
imp 7172 642
imp 444 15758
all 15759
* 1327 142
s 15761
= 184 15762
imp 15763 89
all 15764
imp 15765 89
* 1 15762
+ 15767 17
= 5 15768
imp 15769 89
all 15770
imp 15771 89
imp 15772 89
imp 15766 15773
imp 15774 89
= 292 666
imp 15776 89
all 15777
imp 15778 89
imp 15779 89
imp 663 15780
imp 15781 89
imp 15782 680
imp 15697 15783
all 15784
all 15785
imp 15786 89
imp 15775 15787
imp 15788 89
imp 15789 89
all 15790
imp 15791 89
imp 479 15792
imp 15760 15793
imp 638 15794
imp 479 528
imp 444 15796
all 15797
= 5 13737
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
imp 13735 15803
imp 15804 89
= 657 837
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
imp 834 15810
imp 15811 89
= 127 837
imp 15813 89
all 15814
imp 15815 89
imp 15816 89
imp 834 15817
imp 15818 89
imp 15812 15819
imp 656 15820
all 15821
all 15822
imp 15823 89
imp 15805 15824
imp 15825 89
imp 15826 89
all 15827
imp 15828 89
imp 524 15829
imp 15798 15830
imp 520 15831
all 15832
spec 696 1 2137
spec 695 5 15834
spec 15833 127 15835
spec 15795 17 15836
mp 440 15837 2137
mp 15757 15838 2137
= 15577 17
imp 15840 89
all 15841
imp 15842 89
= 128 8677
imp 15844 89
all 15845
imp 15846 89
= 143 8682
imp 15848 89
all 15849
imp 15850 89
+ 8682 1
= 15852 5
imp 15853 89
all 15854
imp 15855 89
imp 15856 780
imp 15851 15857
spec 5286 15563 5287
spec 15858 5 15859
+ 17 292
= 15861 15563
spec 15845 292 2137
spec 2819 292 2820
mp 15862 15863 15864
intro 15865
mp 15847 15860 15866
mp 15843 15867 2137
mp 132 15839 15868
= 184 868
imp 15870 89
all 15871
imp 15872 89
imp 14581 425
imp 15873 15874
all 15875
all 15876
imp 15877 89
imp 8222 15878
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
imp 15883 89
all 15884
imp 15885 89
spec 15884 1 2137
imp 877 15745
imp 6430 15888
all 15889
all 15890
imp 15891 89
imp 15725 15892
imp 15893 89
spec 15705 17 2137
mp 15725 2137 2137
= 292 11400
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
imp 11399 15901
imp 15902 89
= 142 11400
imp 15904 89
all 15905
imp 15906 89
imp 15907 89
imp 11399 15908
imp 15909 89
imp 15903 15910
imp 6955 15911
= 292 837
imp 15913 89
all 15914
imp 15915 89
imp 15916 89
imp 834 15917
imp 15918 89
imp 15812 15919
imp 15873 15920
all 15921
spec 15922 5 2137
spec 15912 1 15923
mp 6430 15924 2137
= 7 11063
imp 15926 89
all 15927
imp 15928 89
+ 11068 5
= 2353 15930
imp 15931 89
all 15932
imp 15933 89
imp 15934 89
imp 15929 15935
imp 15936 89
imp 15937 15903
imp 6955 15938
imp 14581 15812
imp 15873 15940
all 15941
spec 15942 5 2137
spec 15939 1 15943
mp 6430 15944 2137
mp 877 15945 2137
mp 15738 15925 15946
intro 15947
intro 15948
gen 15949
gen 15950
mp 15891 15896 15951
intro 15952
mp 15894 15895 15953
intro 15954
mp 15707 15887 15955
intro 15956
intro 15957
mp 15749 2137 2137
intro 15959
intro 15960
mp 15751 2137 15961
intro 15962
dne 15963
mp 15749 15958 15964
intro 15965
intro 15896
intro 15967
mp 15751 2137 15968
intro 15969
dne 15970
mp 15725 15966 15971
intro 15972
mp 15752 15973 2137
mp 15886 2137 15974
intro 15975
gen 15976
mp 15754 15869 15977
intro 15978
dne 15979
mp 15710 2137 15980
intro 15981
gen 15982
mp 15610 15693 15983
intro 15984
dne 15985
intro 15986
mp 15568 2137 2137
intro 15988
intro 15989
mp 15570 2137 15990
intro 15991
dne 15992
mp 15568 15987 15993
intro 15994
mp 15562 2137 2137
intro 15996
intro 15997
mp 15570 2137 15998
intro 15999
dne 16000
mp 15562 15995 16001
intro 16002
mp 15571 2137 2137
intro 16004
intro 16005
mp 15573 2137 16006
intro 16007
dne 16008
mp 15571 16003 16009
intro 16010
mp 444 2137 2137
intro 16012
intro 16013
mp 15573 2137 16014
intro 16015
dne 16016
mp 444 16011 16017
intro 16018
mp 15574 16019 2137
mp 15604 2137 16020
intro 16021
gen 16022
mp 15576 15592 16023
intro 16024
dne 16025
gen 16026
gen 16027
gen 16028
gen 16029
mp 861 15559 16030
intro 16031
imp 844 15745
imp 1923 16033
all 16034
all 16035
imp 16036 89
all 16037
imp 16038 89
imp 479 16039
all 16040
spec 16040 5 2137
mp 6204 16042 6222
intro 16043
= 184 706
imp 16045 89
all 16046
imp 16047 89
imp 16048 16033
all 16049
all 16050
imp 16051 89
all 16052
imp 16053 89
imp 583 16054
imp 16040 16055
all 16056
= 2 17
imp 16058 89
all 16059
imp 16060 89
= 184 0
imp 16062 89
all 16063
imp 16064 89
imp 16065 796
all 16066
all 16067
imp 16068 89
all 16069
imp 16070 89
imp 16061 16071
ind 16040
= 657 15731
imp 16074 89
all 16075
imp 16076 89
imp 16077 89
imp 15729 16078
imp 16079 89
= 0 418
imp 16081 89
all 16082
imp 16083 89
imp 16084 89
imp 407 16085
imp 16086 89
imp 16080 16087
imp 16065 16088
all 16089
all 16090
spec 16069 0 2137
= 184 17
imp 16093 89
all 16094
imp 16095 89
spec 196 5 2137
= 810 0
imp 16098 89
all 16099
imp 16100 89
imp 112 6331
imp 16101 16102
= 707 17
imp 16104 89
all 16105
imp 16106 89
imp 123 7115
imp 16107 16108
all 16109
spec 140 6 2137
spec 16110 0 16111
spec 16103 5 16112
mp 16065 16113 2137
spec 112 5 2137
mp 16061 16114 16115
mp 16096 16097 16116
intro 16117
dne 16118
intro 16119
intro 16120
gen 16121
gen 16122
mp 16091 16092 16123
intro 16124
intro 16125
mp 16072 16073 16126
mp 479 2137 2137
= 184 708
imp 16129 89
all 16130
imp 16131 89
imp 877 680
imp 16132 16133
all 16134
all 16135
imp 16136 89
all 16137
imp 16138 89
imp 11407 89
all 16140
imp 844 89
all 16142
imp 16143 89
= 868 418
imp 16145 89
all 16146
imp 16147 89
imp 16148 89
imp 407 16149
imp 16150 89
imp 16151 89
all 16152
imp 16153 89
all 16154
spec 435 292 2137
spec 16155 142 16156
spec 16144 5 16157
= 184 1327
imp 16159 89
all 16160
imp 16161 89
imp 14357 15819
imp 16162 16163
all 16164
all 16165
imp 16166 89
all 16167
imp 16168 89
= 184 14591
imp 16170 89
all 16171
imp 16172 89
+ 14596 17
= 5 16174
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
imp 16173 16179
imp 16180 89
imp 15919 15819
imp 828 16182
all 16183
all 16184
imp 16185 89
imp 16181 16186
imp 16187 89
imp 16188 89
all 16189
imp 15614 1990
imp 444 16191
all 16192
* 708 657
s 16194
= 184 16195
imp 16196 89
all 16197
imp 16198 89
* 1 16195
+ 16200 17
= 5 16201
imp 16202 89
all 16203
imp 16204 89
imp 16205 89
imp 16199 16206
imp 16207 89
= 657 870
imp 16209 89
all 16210
imp 16211 89
imp 16212 89
imp 867 16213
imp 16214 89
= 127 870
imp 16216 89
all 16217
imp 16218 89
imp 16219 89
imp 867 16220
imp 16221 89
imp 16215 16222
imp 6430 16223
all 16224
all 16225
imp 16226 89
imp 16208 16227
imp 16228 89
imp 16229 89
all 16230
imp 16231 89
imp 15614 16232
imp 16193 16233
imp 6377 16234
imp 479 2168
imp 444 16236
all 16237
= 5 14394
imp 16239 89
all 16240
imp 16241 89
imp 16242 89
imp 14392 16243
imp 16244 89
= 664 14350
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
imp 14348 16250
imp 16251 89
= 127 14350
imp 16253 89
all 16254
imp 16255 89
imp 16256 89
imp 14348 16257
imp 16258 89
imp 16252 16259
imp 656 16260
all 16261
all 16262
imp 16263 89
imp 16245 16264
imp 16265 89
imp 16266 89
all 16267
imp 16268 89
imp 7172 16269
imp 16238 16270
imp 6397 16271
all 16272
= 835 666
imp 16274 89
all 16275
imp 16276 89
imp 16277 89
imp 663 16278
imp 16279 89
imp 16280 680
imp 656 16281
all 16282
all 16283
imp 16284 89
imp 652 16285
imp 16286 89
imp 16287 89
all 16288
imp 16289 89
imp 479 16290
imp 645 16291
imp 638 16292
all 16293
all 16294
spec 696 5 2137
spec 16295 127 16296
spec 16273 17 16297
spec 16235 1 16298
mp 520 16299 2137
= 8 664
imp 16301 89
all 16302
imp 16303 89
imp 16304 1990
imp 444 16305
spec 16306 1 2137
mp 444 16307 2137
= 143 657
imp 16309 89
all 16310
imp 16311 89
imp 5283 123
imp 6302 16313
spec 140 1 2137
spec 139 127 16315
spec 16314 292 16316
mp 524 16317 2137
mp 16312 16318 2137
mp 7172 16308 16319
intro 16320
intro 16321
gen 16322
mp 531 16300 16323
= 8721 142
imp 16325 89
all 16326
imp 16327 89
= 25 835
imp 16329 89
all 16330
imp 16331 89
imp 15646 123
imp 16332 16333
spec 139 657 16315
spec 16334 127 16335
= 7 10959
imp 16337 89
all 16338
imp 16339 89
+ 10964 5
= 835 16341
imp 16342 89
all 16343
imp 16344 89
imp 16345 89
imp 16340 16346
imp 16347 89
= 8 835
imp 16349 89
all 16350
imp 16351 89
imp 16348 16352
= 8 868
imp 16354 89
all 16355
imp 16356 89
imp 877 16357
all 16358
= 8 2353
imp 16360 89
all 16361
imp 16362 89
imp 15421 16363
all 16364
all 16365
spec 701 657 2137
spec 16366 292 16367
spec 16359 17 16368
spec 16353 1 16369
mp 11407 16370 2137
mp 16304 16336 16371
mp 16328 16372 2137
mp 524 16324 16373
= 184 903
imp 16375 89
all 16376
imp 16377 89
imp 14581 16222
imp 16378 16379
all 16380
all 16381
imp 16382 89
all 16383
imp 16384 89
spec 16383 1 2137
= 5 292
imp 16387 89
= 810 664
imp 16389 89
all 16390
imp 16391 89
= 657 15486
imp 16393 89
all 16394
imp 16395 89
imp 16396 89
imp 15485 16397
imp 16398 89
= 142 15486
imp 16400 89
all 16401
imp 16402 89
imp 16403 89
imp 15485 16404
imp 16405 89
imp 16399 16406
imp 16392 16407
= 292 14350
imp 16409 89
all 16410
imp 16411 89
imp 16412 89
imp 14348 16413
imp 16414 89
imp 16252 16415
imp 15697 16416
all 16417
spec 16418 5 2137
spec 16408 1 16419
mp 828 16420 2137
= 7 14505
imp 16422 89
all 16423
imp 16424 89
+ 14510 5
= 1657 16426
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
imp 16425 16431
imp 16432 89
imp 16433 16399
imp 16392 16434
imp 14639 16252
imp 15697 16436
all 16437
spec 16438 5 2137
spec 16435 1 16439
mp 828 16440 2137
mp 14357 16441 2137
mp 15919 16421 16442
intro 16443
imp 1881 6331
imp 136 16445
spec 225 5 2137
spec 16446 292 16447
= 810 6
imp 16449 89
all 16450
imp 16451 89
imp 16452 136
spec 467 5 2137
spec 16453 292 16454
mp 16162 16455 2137
mp 6307 16448 16456
mp 16388 16457 2137
mp 828 16444 16458
mp 15819 2137 16459
intro 16460
* 6 835
s 16462
= 184 16463
imp 16464 89
all 16465
imp 16466 89
* 1 16463
+ 16468 17
= 142 16469
imp 16470 89
all 16471
imp 16472 89
imp 16473 89
imp 16467 16474
imp 16475 89
subst 1809 5 292 2137 4352
* 1327 868
s 16478
= 7 16479
imp 16480 89
all 16481
imp 16482 89
* 1 16479
+ 16484 5
= 2353 16485
imp 16486 89
all 16487
imp 16488 89
imp 16489 89
imp 16483 16490
imp 16491 89
* 903 835
s 16493
= 7 16494
imp 16495 89
all 16496
imp 16497 89
* 1 16494
+ 16499 5
= 142 16500
imp 16501 89
all 16502
imp 16503 89
imp 16504 89
imp 16498 16505
imp 16506 89
= 707 16479
imp 16508 89
all 16509
imp 16510 89
+ 16484 142
= 2353 16512
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
imp 16511 16517
imp 16518 89
* 903 2353
s 16520
= 1554 16521
imp 16522 89
all 16523
imp 16524 89
* 1 16521
+ 16526 292
= 1657 16527
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
imp 16525 16532
imp 16533 89
= 7 16521
imp 16535 89
all 16536
imp 16537 89
+ 16526 5
= 1657 16539
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
imp 16538 16544
imp 16545 89
imp 16546 10385
imp 16534 16547
* 981 1657
s 16549
= 184 16550
imp 16551 89
all 16552
imp 16553 89
* 1 16550
+ 16555 17
= 2539 16556
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
imp 16554 16561
imp 16562 89
= 7 16550
imp 16564 89
all 16565
imp 16566 89
+ 16555 5
= 2539 16568
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
imp 16567 16573
imp 16574 89
imp 16575 119
imp 16563 16576
all 16577
* 279 2539
s 16579
= 184 16580
imp 16581 89
all 16582
imp 16583 89
* 1 16580
+ 16585 17
= 2614 16586
imp 16587 89
all 16588
imp 16589 89
imp 16590 89
imp 16584 16591
imp 16592 89
= 7 16580
imp 16594 89
all 16595
imp 16596 89
+ 16585 5
= 2614 16598
imp 16599 89
all 16600
imp 16601 89
imp 16602 89
imp 16597 16603
imp 16604 89
imp 16605 119
imp 16593 16606
all 16607
all 16608
= 2177 294
imp 16610 89
all 16611
imp 16612 89
imp 16613 89
imp 291 16614
imp 16615 89
= 2177 762
imp 16617 89
all 16618
imp 16619 89
imp 16620 89
imp 761 16621
imp 16622 89
imp 16623 119
imp 16616 16624
all 16625
all 16626
all 16627
spec 775 868 2137
spec 16628 835 16629
spec 16609 292 16630
spec 16578 127 16631
spec 16548 1 16632
mp 16519 16633 2137
mp 16492 16634 2137
subst 16507 127 1 16635 2137
intro 16636
* 6 2353
s 16638
= 184 16639
imp 16640 89
all 16641
imp 16642 89
* 1 16639
+ 16644 17
= 1657 16645
imp 16646 89
all 16647
imp 16648 89
imp 16649 89
imp 16643 16650
imp 16651 89
refl 292
law 16653
subst 6737 292 5 16477 16654
subst 16652 5 292 16655 2137
mp 16492 16637 16656
subst 16476 292 5 16477 16657
mp 15819 2137 16658
intro 16659
mp 16388 16461 16660
intro 16661
dne 16662
intro 16663
intro 16664
gen 16665
gen 16666
mp 16166 16386 16667
intro 16668
intro 16669
mp 16185 2137 2137
intro 16671
intro 16672
mp 16187 2137 16673
intro 16674
dne 16675
mp 16185 16670 16676
intro 16677
mp 16181 2137 2137
intro 16679
intro 16680
mp 16187 2137 16681
intro 16682
dne 16683
mp 16181 16678 16684
intro 16685
mp 16188 16686 2137
mp 16385 2137 16687
intro 16688
gen 16689
mp 16190 16374 16690
intro 16691
dne 16692
mp 16169 2137 16693
intro 16694
gen 16695
mp 16141 16158 16696
intro 16697
dne 16698
mp 16139 2137 16699
intro 16700
gen 16701
mp 16038 16128 16702
intro 16703
dne 16704
intro 16705
= 25 183
imp 16707 89
all 16708
imp 16709 89
imp 201 123
imp 16710 16711
spec 139 208 16315
spec 16712 17 16713
spec 117 1 2137
mp 117 16714 16715
mp 583 16716 2137
mp 479 16706 16717
intro 16718
intro 16719
gen 16720
mp 16057 16127 16721
mp 16041 16044 16722
intro 16723
intro 16724
intro 16725
gen 16726
gen 16727
gen 16728
gen 16729
mp 809 16032 16730
intro 16731
+ 615 5
= 16733 292
imp 16734 89
all 16735
imp 16736 89
imp 16737 89
imp 761 16738
imp 16739 89
+ 615 17
= 16741 292
imp 16742 89
all 16743
imp 16744 89
imp 16745 89
imp 291 16746
imp 16747 89
= 810 14591
imp 16749 89
all 16750
imp 16751 89
* 14591 1
+ 16753 127
= 16754 657
imp 16755 89
all 16756
imp 16757 89
imp 16758 89
imp 16752 16759
imp 16760 89
+ 16753 5
= 16762 657
imp 16763 89
all 16764
imp 16765 89
imp 16766 89
imp 14595 16767
imp 16768 89
imp 16769 1880
imp 16761 16770
* 16195 1
+ 16772 17
= 16773 664
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
imp 16199 16778
imp 16779 89
= 7 16195
imp 16781 89
all 16782
imp 16783 89
+ 16772 5
= 16785 664
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
imp 16784 16790
imp 16791 89
imp 16792 119
imp 16780 16793
all 16794
= 732 835
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
imp 731 16800
imp 16801 89
= 389 835
imp 16803 89
all 16804
imp 16805 89
imp 16806 89
imp 387 16807
imp 16808 89
imp 16809 119
imp 16802 16810
all 16811
all 16812
spec 751 142 2137
spec 16813 402 16814
spec 16795 5 16815
spec 16771 1 16816
imp 14604 16769
* 659 1
+ 16819 5
= 16820 664
imp 16821 89
all 16822
imp 16823 89
imp 16824 89
imp 663 16825
imp 16826 89
imp 673 16827
all 16828
= 835 418
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
imp 407 16834
imp 16835 89
= 409 835
imp 16837 89
all 16838
imp 16839 89
imp 16840 89
imp 407 16841
imp 16842 89
imp 16836 16843
all 16844
all 16845
spec 756 142 2137
spec 16846 127 16847
spec 16829 17 16848
spec 16818 5 16849
mp 301 16850 2137
mp 16748 16817 16851
spec 16818 1 16849
mp 769 16853 2137
mp 16740 16852 16854
intro 16855
intro 16856
gen 16857
gen 16858
gen 16859
gen 16860
gen 16861
mp 776 16732 16862
intro 16863
mp 407 2137 2137
intro 16865
intro 16866
mp 424 2137 16867
intro 16868
dne 16869
mp 407 2137 16870
mp 422 2137 2137
intro 16872
intro 16873
mp 424 2137 16874
intro 16875
dne 16876
spec 16743 1 2137
* 287 5
+ 16879 17
= 16880 1
subst 2451 142 418 2137 3708
= 16880 42
= 615 293
spec 66 403 2137
spec 16884 1 16885
refl 409
law 16887
subst 16883 408 417 16886 16888
subst 16881 418 142 16882 16889
mp 410 16878 16890
intro 16891
mp 16745 2137 16892
intro 16893
gen 16894
mp 421 16877 16895
intro 16896
dne 16897
mp 413 16871 16898
intro 16899
intro 16900
gen 16901
gen 16902
gen 16903
gen 16904
mp 757 16864 16905
intro 16906
imp 718 89
all 16908
+ 713 17
= 714 16910
= 7287 2818
imp 16912 10325
spec 7293 17 7294
spec 16913 713 16914
+ 10681 142
= 16916 1
* 708 1
+ 16918 127
+ 10681 127
= 16919 16920
= 810 708
imp 16922 89
all 16923
imp 16924 89
= 707 1327
imp 16926 89
all 16927
imp 16928 89
+ 951 127
= 16930 657
+ 16918 142
= 16932 657
imp 16933 219
imp 16931 16934
imp 16929 16935
= 1554 903
imp 16937 89
all 16938
imp 16939 89
+ 1328 142
= 16941 664
* 1327 1
+ 16943 292
= 16944 664
imp 16945 219
imp 16942 16946
imp 16940 16947
all 16948
= 4076 981
imp 16950 89
all 16951
imp 16952 89
+ 3016 292
= 16954 835
* 903 1
+ 16956 17
= 16957 835
imp 16958 219
imp 16955 16959
imp 16953 16960
all 16961
all 16962
= 707 1358
imp 16964 89
all 16965
imp 16966 89
+ 4120 127
= 16968 868
* 981 1
+ 16970 17
= 16971 868
imp 16972 219
imp 16969 16973
imp 16967 16974
all 16975
all 16976
all 16977
all 7222
spec 726 292 2137
spec 16979 142 16980
spec 16978 17 16981
spec 16963 127 16982
spec 16949 1 16983
spec 16936 5 16984
mp 16925 16985 2137
mp 718 16986 2137
mp 715 16987 2137
mp 123 5187 16988
= 1554 1327
imp 16990 89
all 16991
imp 16992 89
= 16916 657
= 16919 657
imp 16995 479
imp 16994 16996
imp 16993 16997
= 4076 903
imp 16999 89
all 17000
imp 17001 89
+ 1328 292
= 17003 664
+ 16943 142
= 17005 664
imp 17006 219
imp 17004 17007
imp 17002 17008
all 17009
= 2499 981
imp 17011 89
all 17012
imp 17013 89
+ 3016 657
= 17015 835
imp 17016 16959
imp 17014 17017
all 17018
all 17019
spec 16978 127 16981
spec 17020 17 17021
spec 17010 5 17022
spec 16998 1 17023
mp 712 17024 2137
mp 715 17025 2137
mp 718 17026 2137
mp 219 16989 17027
subst 1809 5 1 17028 4352
subst 4492 1 5 17029 4496
refl 16910
law 17031
subst 16921 5 1 17030 17032
= 1 16930
refl 717
law 17035
subst 17034 717 292 2137 17036
subst 10327 717 16910 17033 17037
subst 16917 292 16910 17038 2137
mp 16911 16915 17039
mp 10232 2137 17040
intro 17041
gen 17042
mp 16909 2137 17043
intro 17044
dne 17045
mp 37 2137 17046
intro 17047
gen 17048
mp 735 2137 17049
intro 17050
dne 17051
intro 17052
mp 743 2137 2137
intro 17054
intro 17055
mp 745 2137 17056
intro 17057
dne 17058
mp 743 17053 17059
intro 17060
mp 387 2137 2137
intro 17062
intro 17063
mp 745 2137 17064
intro 17065
dne 17066
mp 387 17061 17067
intro 17068
mp 746 17069 2137
intro 17070
mp 736 2137 2137
intro 17072
intro 17073
mp 738 2137 17074
intro 17075
dne 17076
mp 736 17071 17077
intro 17078
intro 7647
intro 17080
mp 738 2137 17081
intro 17082
dne 17083
mp 731 17079 17084
intro 17085
mp 739 17086 2137
intro 17087
intro 17088
gen 17089
gen 17090
gen 17091
gen 17092
mp 752 16907 17093
intro 17094
s 16916
+ 17096 1
= 17097 16916
imp 17098 89
all 17099
imp 17100 89
spec 196 714 2137
+ 16930 1
= 17103 16916
imp 17104 89
all 17105
imp 17106 89
= 17097 16930
imp 17108 89
all 17109
imp 17110 89
+ 10926 292
s 17112
+ 17113 1
* 1327 17
+ 17115 142
= 17114 17116
imp 17117 89
all 17118
imp 17119 89
+ 17116 1
= 17121 5
imp 17122 89
all 17123
imp 17124 89
= 17114 5
imp 17126 89
all 17127
imp 17128 89
imp 17125 17129
imp 17120 17130
+ 11440 657
s 17132
+ 17133 1
= 17134 17
imp 17135 89
all 17136
imp 17137 89
= 17134 5
imp 17139 89
all 17140
imp 17141 89
imp 123 17142
imp 17138 17143
all 17144
s 714
spec 140 17146 2137
spec 17145 717 17147
spec 17131 714 17148
+ 10681 708
+ 17150 1
= 17151 16930
imp 17152 89
all 17153
imp 17154 89
= 17097 17150
imp 17156 89
all 17157
imp 17158 89
+ 10926 1327
= 17114 17160
imp 17161 89
all 17162
imp 17163 89
+ 17160 1
= 17165 5
imp 17166 89
all 17167
imp 17168 89
imp 17169 17129
imp 17164 17170
+ 713 706
spec 17145 17172 17147
spec 17171 717 17173
+ 10681 706
+ 17175 1
= 17176 17150
imp 17177 89
all 17178
imp 17179 89
= 17097 17175
imp 17181 89
all 17182
imp 17183 89
+ 10926 708
= 17114 17185
imp 17186 89
all 17187
imp 17188 89
+ 17185 1
= 17190 5
imp 17191 89
all 17192
imp 17193 89
imp 17194 17129
imp 17189 17195
+ 713 279
spec 17145 17197 17147
spec 17196 17172 17198
= 17146 17197
= 17096 1
imp 17201 17129
spec 125 17146 2137
spec 17202 17197 17203
= 1 17175
addS 713 127
law 17206
refl 17197
law 17208
subst 17205 17197 17146 17207 17209
mp 17200 17204 17210
mp 17184 17199 17211
+ 10681 1
= 17213 10681
imp 17214 89
all 17215
imp 17216 89
+ 10926 1
= 17218 10926
imp 17219 89
all 17220
imp 17221 89
+ 10926 5
= 17190 17223
imp 17224 89
all 17225
imp 17226 89
imp 7355 17227
imp 17222 17228
+ 11440 1
= 17230 11440
imp 17231 89
all 17232
imp 17233 89
+ 11440 17
+ 17235 1
+ 11440 5
= 17236 17237
imp 17238 89
all 17239
imp 17240 89
imp 123 17241
imp 17234 17242
all 17243
+ 11490 1
= 17245 127
imp 17246 89
all 17247
imp 17248 89
+ 11490 17
+ 17250 1
= 17251 150
imp 17252 89
all 17253
imp 17254 89
imp 123 17255
imp 17249 17256
all 17257
all 17258
spec 159 713 2137
spec 17259 713 17260
spec 17244 279 17261
spec 17229 706 17262
spec 107 713 2137
mp 17217 17263 17264
mp 712 17265 2137
mp 17180 17212 17266
mp 17159 17174 17267
+ 951 1
= 17269 16930
imp 17270 89
all 17271
imp 17272 89
= 17151 951
imp 17274 89
all 17275
imp 17276 89
= 17165 17115
imp 17278 89
all 17279
imp 17280 89
+ 17115 1
= 17282 5
imp 17283 89
all 17284
imp 17285 89
imp 17286 17169
imp 17281 17287
+ 11440 903
+ 17289 1
= 17290 17
imp 17291 89
all 17292
imp 17293 89
= 17290 5
imp 17295 89
all 17296
imp 17297 89
imp 123 17298
imp 17294 17299
all 17300
spec 140 17172 2137
spec 17301 716 17302
spec 17288 717 17303
* 708 183
+ 17305 1
= 17306 951
imp 17307 89
all 17308
imp 17309 89
= 17151 17305
imp 17311 89
all 17312
imp 17313 89
* 1327 279
= 17165 17315
imp 17316 89
all 17317
imp 17318 89
+ 17315 1
= 17320 5
imp 17321 89
all 17322
imp 17323 89
imp 17324 17169
imp 17319 17325
* 706 6
spec 17301 17327 17302
spec 17326 716 17328
= 17172 17327
= 17150 1
imp 17331 17169
spec 125 17172 2137
spec 17332 17327 17333
= 1 17305
mulS 706 5
law 17336
refl 17327
law 17338
subst 17335 17327 17172 17337 17339
mp 17330 17334 17340
mp 17314 17329 17341
= 1554 708
imp 17343 89
all 17344
imp 17345 89
= 4076 1327
imp 17347 89
all 17348
imp 17349 89
= 17320 1328
imp 17351 89
all 17352
imp 17353 89
imp 6331 17354
imp 17350 17355
= 2499 903
imp 17357 89
all 17358
imp 17359 89
* 903 17
+ 17361 1
= 17362 3016
imp 17363 89
all 17364
imp 17365 89
imp 123 17366
imp 17360 17367
all 17368
= 2538 127
imp 17370 89
all 17371
imp 17372 89
* 981 17
+ 17374 1
= 17375 163
imp 17376 89
all 17377
imp 17378 89
imp 123 17379
imp 17373 17380
all 17381
all 17382
spec 172 706 2137
spec 17383 706 17384
spec 17369 6 17385
spec 17356 1 17386
spec 107 706 2137
mp 17346 17387 17388
mp 201 17389 2137
mp 17310 17342 17390
mp 17277 17304 17391
= 717 717
spec 17271 17 2137
mp 17393 17394 17036
intro 17395
mp 17273 17392 17396
mp 17155 17268 17397
mp 17111 17149 17398
= 717 714
= 16930 1
imp 17401 17125
spec 125 717 2137
spec 17402 714 17403
= 1 16916
refl 714
law 17406
subst 17405 714 292 2137 17407
subst 17401 292 714 17408 2137
mp 17400 17404 17409
mp 17107 17399 17410
mp 17101 17102 17411
intro 17412
imp 219 89
spec 704 1 2137
spec 703 5 17415
mp 17414 17416 2137
mp 201 17413 17417
intro 17418
dne 17419
intro 17420
intro 17421
intro 17422
gen 17423
gen 17424
gen 17425
gen 17426
gen 17427
gen 17428
mp 727 17095 17429
intro 17430
imp 4492 89
spec 225 1 2137
spec 224 5 17433
mp 219 17434 13319
imp 1880 136
spec 125 5 2137
spec 17436 1 17437
subst 4492 1 5 2137 4496
mp 119 17438 17439
mp 123 2137 17440
intro 17441
mp 17432 17435 17442
intro 17443
gen 17444
gen 17445
mp 705 17431 17446
intro 17447
+ 5 417
= 17449 142
spec 6300 417 2137
* 5 287
+ 17 17452
= 17453 1
spec 6770 417 6771
subst 17454 418 142 16882 17455
mp 17450 17451 17456
intro 17457
mp 6302 2137 17458
intro 17459
gen 17460
mp 421 16877 17461
intro 17462
dne 17463
intro 17464
gen 17465
gen 17466
gen 17467
gen 17468
mp 702 17448 17469
intro 17470
* 15098 1
* 14591 17
s 17473
= 17472 17474
imp 17475 89
all 17476
imp 17477 89
imp 1832 17478
all 17479
imp 17480 89
all 17481
imp 219 528
imp 444 17483
all 17484
* 6 657
s 17486
* 17487 1
* 10876 17
s 17489
= 17488 17490
imp 17491 89
all 17492
imp 17493 89
imp 583 17494
all 17495
imp 17496 89
all 17497
imp 17498 89
imp 17485 17499
imp 520 17500
spec 600 17 2137
spec 17501 5 17502
mp 638 17503 2137
mp 645 17504 2137
+ 14596 127
= 5 17506
imp 17507 89
all 17508
imp 17509 89
imp 17510 89
imp 16752 17511
imp 17512 89
imp 844 15819
imp 828 17514
all 17515
all 17516
imp 17517 89
imp 17513 17518
imp 17519 89
imp 17520 89
all 17521
imp 17522 89
s 16879
* 286 292
+ 17525 17
* 17524 17526
+ 292 17527
= 17528 294
imp 17529 89
all 17530
imp 17531 89
imp 17532 89
imp 291 17533
imp 17534 89
* 16195 127
s 17536
* 16194 664
+ 17538 142
* 17537 17539
+ 664 17540
= 17541 666
imp 17542 89
all 17543
imp 17544 89
imp 17545 89
imp 663 17546
imp 17547 89
imp 673 17548
imp 656 17549
all 17550
all 17551
imp 17552 89
imp 17535 17553
imp 17554 89
s 408
* 402 142
+ 17557 5
* 17556 17558
+ 142 17559
spec 17521 17560 2137
= 25 286
imp 17562 89
all 17563
imp 17564 89
imp 136 16452
spec 190 5 2137
spec 17566 402 17567
= 143 286
imp 17569 89
all 17570
imp 17571 89
imp 5283 136
imp 7159 17573
= 143 17
imp 17575 89
all 17576
imp 17577 89
imp 123 780
imp 17578 17579
all 17580
spec 140 5 2137
spec 17581 127 17582
spec 17574 402 17583
mp 6216 17584 2137
+ 14176 1
= 17586 286
imp 17587 89
all 17588
imp 17589 89
= 143 14176
imp 17591 89
all 17592
imp 17593 89
= 5275 14199
imp 17595 89
all 17596
imp 17597 89
+ 14199 1
= 17599 5
imp 17600 89
all 17601
imp 17602 89
imp 17603 5283
imp 17598 17604
= 7164 17
imp 17606 89
all 17607
imp 17608 89
imp 123 7168
imp 17609 17610
all 17611
spec 140 127 2137
spec 17612 10845 17613
spec 17605 402 17614
= 127 10845
spec 13192 10845 13193
= 1 14176
spec 56 127 2137
refl 10845
law 17620
subst 17618 10845 127 17619 17621
mp 17616 17617 17622
mp 17594 17615 17623
= 143 142
imp 17625 89
all 17626
imp 17627 89
= 17599 713
imp 17629 89
all 17630
imp 17631 89
imp 5283 17632
imp 7111 17633
= 246 708
imp 17635 89
all 17636
imp 17637 89
+ 11778 1
= 17639 951
imp 17640 89
all 17641
imp 17642 89
imp 123 17643
imp 17638 17644
all 17645
= 17639 163
imp 17647 89
all 17648
imp 17649 89
imp 123 17650
imp 638 17651
all 17652
all 17653
spec 172 51 2137
spec 17654 183 17655
spec 17646 127 17656
spec 17634 127 17657
spec 359 17 2137
mp 7107 17658 17659
spec 107 127 2137
mp 17628 17660 17661
mp 17590 17624 17662
mp 17572 17585 17663
mp 17565 17568 17664
mp 291 2137 17665
* 1 17558
+ 17667 142
* 17668 403
+ 17669 5
= 17560 17670
spec 17530 17668 2137
s 615
* 17673 17526
+ 292 17674
* 1 17526
+ 17676 292
* 17677 287
+ 17678 17
= 17675 17679
s 16753
* 14590 657
+ 17682 5
* 17681 17683
+ 657 17684
* 1 17683
+ 17686 657
* 17687 14591
+ 17688 5
= 17685 17689
all 17690
s 16772
* 16194 17
+ 17693 5
* 17692 17694
+ 17 17695
* 1 17694
+ 17697 17
* 17698 16195
+ 17699 5
= 17696 17700
all 17701
all 17702
spec 613 402 2137
spec 17703 142 17704
spec 17691 5 17705
spec 17680 1 17706
mp 17671 17672 17707
intro 17708
mp 17532 17666 17709
intro 17710
mp 17535 2137 17711
= 16819 17540
imp 17713 89
all 17714
imp 17715 89
* 14388 1
= 17717 5
imp 17718 89
all 17719
imp 17720 89
+ 835 5
= 17722 14394
imp 17723 89
all 17724
imp 17725 89
imp 17726 89
imp 14392 17727
imp 17728 89
imp 17721 17729
imp 14401 17730
+ 17682 127
* 17474 17732
= 184 14407
imp 17734 89
all 17735
imp 17736 89
+ 14412 17
= 868 17738
imp 17739 89
all 17740
imp 17741 89
imp 17742 89
imp 17737 17743
imp 17744 89
* 14407 1
= 17746 5
imp 17747 89
all 17748
imp 17749 89
+ 868 5
= 17751 17738
imp 17752 89
all 17753
imp 17754 89
imp 17755 89
imp 17737 17756
imp 17757 89
imp 17750 17758
imp 17745 17759
all 17760
* 11063 1
= 17762 5
imp 17763 89
all 17764
imp 17765 89
+ 2353 5
= 17767 11069
imp 17768 89
all 17769
imp 17770 89
imp 17771 89
imp 11067 17772
imp 17773 89
imp 17766 17774
imp 11076 17775
all 17776
all 17777
= 1657 294
imp 17779 89
all 17780
imp 17781 89
imp 17782 89
imp 291 17783
imp 17784 89
+ 1657 5
= 17786 294
imp 17787 89
all 17788
imp 17789 89
imp 17790 89
imp 291 17791
imp 17792 89
imp 619 17793
imp 17785 17794
all 17795
all 17796
all 17797
spec 633 657 2137
spec 17798 292 17799
spec 17778 5 17800
spec 17761 1 17801
spec 17731 17733 17802
mp 673 17803 2137
= 16819 17537
imp 17805 89
all 17806
imp 17807 89
* 1327 664
s 17809
* 17810 142
s 17811
= 17717 17812
imp 17813 89
all 17814
imp 17815 89
* 17812 5
= 17717 17817
imp 17818 89
all 17819
imp 17820 89
imp 17816 17821
= 17746 17
imp 17823 89
all 17824
imp 17825 89
= 17746 69
imp 17827 89
all 17828
imp 17829 89
imp 17826 17830
all 17831
spec 464 15098 2137
spec 17832 17474 17833
spec 17822 17732 17834
* 6 664
s 17836
* 17837 1
= 17838 17812
imp 17839 89
all 17840
imp 17841 89
imp 6698 17842
spec 17843 5 2137
mp 656 17844 2137
mp 17808 17835 17845
mp 17716 17804 17846
intro 17847
intro 17848
gen 17849
gen 17850
mp 17552 17712 17851
intro 17852
mp 17555 17561 17853
intro 17854
mp 17523 2137 17855
intro 17856
gen 17857
mp 17482 17505 17858
intro 17859
dne 17860
intro 17861
intro 17862
intro 17863
gen 17864
gen 17865
gen 17866
gen 17867
mp 697 17471 17868
intro 17869
mp 291 2137 2137
intro 17871
intro 17872
mp 300 2137 17873
intro 17874
dne 17875
mp 291 2137 17876
mp 298 2137 2137
intro 17878
intro 17879
mp 300 2137 17880
intro 17881
dne 17882
+ 657 17
= 17884 17506
imp 17885 89
all 17886
imp 17887 89
= 16753 17
imp 17889 89
all 17890
+ 16200 142
= 8265 17892
imp 17893 89
all 17894
imp 17895 89
* 8 14591
+ 17897 127
= 17884 17898
spec 17894 8 2137
* 18 16195
+ 17901 142
= 2818 17902
* 5 14591
+ 17904 127
= 1 664
refl 657
law 17907
subst 17906 657 17905 2137 17908
* 17 16195
+ 17910 142
+ 17911 1
= 17912 17902
* 16195 5
= 1 17914
refl 16753
law 17916
subst 17915 16753 17 2137 17917
subst 1789 17 16753 17918 4107
+ 17911 17914
= 17920 1
* 1 5712
* 5 5712
+ 8925 127
+ 17923 17924
+ 5 17925
+ 2449 17926
+ 17922 17927
+ 1 17928
= 1 17902
= 17902 1
+ 17923 8925
+ 5 17932
+ 2449 17933
+ 17922 17934
+ 1 17935
+ 17936 127
* 5 5782
* 17 5782
+ 17939 12228
+ 17 17940
+ 3711 17941
+ 17938 17942
+ 5 17943
+ 17944 142
= 17945 1
+ 17935 127
+ 1 17947
+ 17943 142
+ 5 17949
= 17950 8
= 17949 1
+ 17934 127
+ 17922 17953
+ 17942 142
+ 17938 17955
+ 17938 1
= 17956 17957
= 17955 1
+ 17933 127
+ 2449 17960
+ 17941 142
+ 3711 17962
= 17963 3758
= 17962 1
+ 17932 127
+ 5 17966
+ 17940 142
+ 17 17968
= 17969 25
+ 17940 1
+ 12228 1
+ 17939 17972
= 17971 17973
* 657 664
* 127 17975
+ 17976 5
+ 17977 1
+ 17976 8
= 17978 17979
all 17980
spec 23 17923 2137
spec 17981 8925 17982
spec 17974 127 17983
refl 17967
law 17985
subst 17970 17966 17925 17984 17986
+ 17941 1
+ 17 17971
= 17988 17989
= 174 9173
all 17991
spec 23 5 2137
spec 17992 17932 17993
spec 17990 127 17994
subst 17965 17967 17926 17987 17995
refl 17961
law 17997
subst 17964 17960 17926 17996 17998
+ 17942 1
+ 3711 17988
= 18000 18001
spec 8969 17933 8970
spec 18002 127 18003
subst 17959 17961 17927 17999 18004
refl 17954
law 18006
subst 17958 17953 17927 18005 18007
+ 17943 1
+ 17938 18000
= 18009 18010
* 17 17975
+ 18012 5
+ 18013 1
+ 18012 8
= 18014 18015
all 18016
spec 23 17922 2137
spec 18017 17934 18018
spec 18011 127 18019
subst 17952 17954 17928 18008 18020
refl 17948
law 18022
subst 17951 17947 17928 18021 18023
+ 17944 1
+ 5 18009
= 18025 18026
spec 23 1 2137
spec 22 17935 18028
spec 18027 127 18029
subst 17946 17948 17929 18024 18030
= 17902 7287
= 17901 1
+ 5712 292
+ 51 18034
* 13 18035
+ 5782 657
+ 51 18037
* 13044 18038
= 18039 1
+ 17922 2449
+ 1 18041
+ 18042 17933
+ 17938 3711
+ 5 18044
+ 18045 17941
= 18046 1
+ 18041 17933
+ 1 18048
+ 18044 17941
+ 5 18050
= 18051 8
+ 18044 1
+ 17938 3758
= 18053 18054
spec 18017 2449 18018
spec 18055 17933 18056
refl 18049
law 18058
subst 18052 18048 17935 18057 18059
+ 18045 1
+ 5 18053
= 18061 18062
spec 22 18041 18028
spec 18063 17933 18064
subst 18047 18049 17936 18060 18065
* 1 18035
* 5 18035
+ 18067 18068
* 5 18038
* 17 18038
+ 18070 18071
= 18072 1
+ 18042 18068
+ 18045 18071
= 18075 18061
= 18071 1
* 5 51
* 5 18034
+ 18078 18079
* 17 18037
+ 4578 18081
= 18082 1
+ 5 18079
+ 17 18081
= 18085 25
+ 5782 1
* 17 18087
+ 17939 70
= 18088 18089
* 127 8
+ 163 453
= 18091 18092
all 18093
spec 74 5 2137
spec 18094 5712 18095
spec 18090 292 18096
refl 18084
law 18098
subst 18086 18079 17932 18097 18099
+ 1 18081
= 18082 18101
spec 53 5 2137
refl 18080
law 18104
subst 18102 18078 5 18103 18105
subst 18083 18084 17933 18100 18106
* 17 246
+ 4578 70
= 18108 18109
spec 18094 51 18095
spec 18110 18034 18111
subst 18077 18080 17933 18107 18112
refl 18074
law 18114
subst 18076 18068 17933 18113 18115
+ 1 18071
= 18072 18117
= 18070 1
* 1 18034
+ 52 18120
* 5 18037
+ 18078 18122
= 18123 1
+ 1 18120
+ 5 18122
= 18126 8
* 5 18087
+ 17938 59
= 18128 18129
spec 74 1 2137
spec 73 5712 18131
spec 18130 292 18132
refl 18125
law 18134
subst 18127 18120 18041 18133 18135
+ 1 18122
= 18123 18137
spec 53 1 2137
refl 18121
law 18140
subst 18138 52 1 18139 18141
subst 18124 18125 18042 18136 18142
* 5 246
+ 18078 59
= 18144 18145
spec 73 51 18131
spec 18146 18034 18147
subst 18119 18121 18042 18143 18148
refl 18069
law 18150
subst 18118 18067 18042 18149 18151
subst 18073 18074 18043 18116 18152
* 13044 1
+ 59 70
= 18154 18155
spec 80 1 2137
spec 79 5 18157
spec 18156 18035 18158
subst 18040 18069 18043 18153 18159
subst 18040 18043 17936 18066 18160
* 13 14591
* 13044 16195
= 18163 18154
= 16195 1
+ 18034 51
+ 18037 51
= 18167 1
+ 5712 8137
+ 5782 246
+ 51 18087
= 18170 18171
+ 17975 8
+ 17975 1
+ 5 18174
= 18173 18175
all 18176
spec 34 5712 2137
spec 18177 51 18178
spec 18172 292 18179
+ 5712 7986
+ 5782 8716
= 18182 18087
spec 12703 51 12704
refl 18181
law 18185
subst 18183 7986 8137 18184 18186
+ 18037 1
+ 5782 7164
= 18188 18189
+ 17975 5
+ 18191 1
= 18192 18173
all 18193
spec 23 5712 2137
spec 18194 292 18195
spec 18190 51 18196
subst 18168 18181 18169 18187 18197
subst 18168 18169 18035 18180 18198
s 18034
= 1 18167
+ 18034 0
s 18202
+ 18037 0
s 18204
= 18205 208
add0 18034
law 18207
refl 18203
law 18209
subst 18206 18202 18034 18208 18210
addS 18034 0
law 18212
subst 18168 18203 18200 18211 18213
refl 18166
law 18215
subst 18201 18166 18200 18214 18216
= 16195 208
= 16194 1
* 7977 292
* 8137 657
= 18221 1
+ 292 5712
spec 12703 5712 12704
+ 14199 5712
* 51 657
+ 18226 5782
+ 1 5782
= 18227 18228
spec 56 292 2137
refl 18225
law 18231
subst 18229 14199 292 18230 18232
* 8137 1
+ 55 1129
= 18234 18235
* 2807 1
+ 55 59
= 18237 18238
all 18239
spec 80 51 2137
spec 18240 142 18241
spec 18236 292 18242
subst 18222 18225 18223 18233 18243
subst 18222 18223 18034 18224 18244
= 16194 3766
refl 14590
law 18247
subst 18246 706 7977 8004 18248
subst 18219 18220 18034 18245 18249
refl 14591
law 18251
subst 18218 14590 18034 18250 18252
subst 18165 18200 18166 18217 18253
subst 18165 18166 18035 18199 18254
refl 18162
law 18256
subst 18164 14591 18035 18255 18257
= 17901 16200
refl 17897
law 18260
subst 18259 8 13 13066 18261
subst 18033 18162 18036 18258 18262
subst 18033 18036 17936 18161 18263
refl 17898
law 18265
subst 18032 17897 17936 18264 18266
subst 17931 17937 17929 18031 18267
subst 17930 17898 17929 18268 18266
+ 17926 18042
+ 12228 142
+ 17939 18271
+ 17 18272
+ 18273 18045
= 18274 1
+ 2449 17925
+ 17922 18276
+ 1 18277
+ 5 18278
+ 3711 18272
+ 17938 18280
+ 5 18281
+ 17 18282
= 18283 1
+ 5 18277
+ 1 18285
+ 17 18281
+ 5 18287
= 18288 8
= 18287 1
+ 5 18276
+ 17922 18291
+ 17 18280
+ 17938 18293
= 18294 17957
+ 17 3758
+ 3711 25
= 18296 18297
all 9175
spec 34 5 2137
spec 18299 2449 18300
spec 18298 17925 18301
refl 18292
law 18303
subst 18295 18291 17927 18302 18304
+ 17 17957
+ 17938 25
= 18306 18307
spec 18299 17922 18300
spec 18308 18276 18309
subst 18290 18292 17928 18305 18310
refl 18286
law 18312
subst 18289 18285 17928 18311 18313
spec 18299 1 18300
spec 32 18277 18315
subst 18284 18286 17929 18314 18316
+ 17925 18042
+ 5 18318
+ 18272 18045
+ 17 18320
= 18321 25
= 18320 1
+ 2449 17924
+ 17922 18324
+ 1 18325
+ 17923 18326
+ 3711 18271
+ 17938 18328
+ 5 18329
+ 17939 18330
= 18331 1
+ 17923 18325
+ 1 18333
+ 17939 18329
+ 5 18335
= 18336 8
= 18335 1
+ 17923 18324
+ 17922 18339
+ 17939 18328
+ 17938 18341
= 18342 17957
+ 17939 3758
+ 17939 1
+ 3711 18345
= 18344 18346
+ 17976 1
+ 5 18348
= 17979 18349
all 18350
spec 34 17923 2137
spec 18351 2449 18352
spec 18347 17924 18353
refl 18340
law 18355
subst 18343 18339 18276 18354 18356
+ 17939 17957
+ 17938 18345
= 18358 18359
spec 18351 17922 18352
spec 18360 18324 18361
subst 18338 18340 18277 18357 18362
refl 18334
law 18364
subst 18337 18333 18277 18363 18365
+ 17939 8
+ 5 18345
= 18367 18368
spec 18351 1 18352
spec 18369 18325 18370
subst 18332 18334 18278 18366 18371
+ 17924 18042
+ 17923 18373
+ 18271 18045
+ 17939 18375
= 18376 18345
= 18375 1
+ 2449 127
+ 17922 18379
+ 1 18380
+ 8925 18381
+ 3711 142
+ 17938 18383
+ 5 18384
+ 12228 18385
= 18386 1
+ 8925 18380
+ 1 18388
+ 12228 18384
+ 5 18390
= 18391 8
= 18390 1
+ 8925 18379
+ 17922 18394
+ 12228 18383
+ 17938 18396
= 18397 17957
+ 12228 3758
+ 3711 17972
= 18399 18400
+ 12291 8
+ 12291 1
+ 5 18403
= 18402 18404
all 18405
spec 34 8925 2137
spec 18406 2449 18407
spec 18401 127 18408
refl 18395
law 18410
subst 18398 18394 18324 18409 18411
+ 12228 17957
+ 17938 17972
= 18413 18414
spec 18406 17922 18407
spec 18415 18379 18416
subst 18393 18395 18325 18412 18417
refl 18389
law 18419
subst 18392 18388 18325 18418 18420
+ 12228 8
+ 5 17972
= 18422 18423
spec 18406 1 18407
spec 18424 18380 18425
subst 18387 18389 18326 18421 18426
+ 127 18042
+ 8925 18428
+ 142 18045
+ 12228 18430
= 18431 17972
= 18430 1
+ 127 18041
+ 1 18434
+ 142 18044
+ 5 18436
= 18437 8
= 18436 1
+ 127 2449
+ 17922 18440
+ 142 3711
+ 17938 18442
= 18443 17957
spec 8066 2449 8067
refl 18441
law 18446
subst 18444 18440 18379 18445 18447
+ 142 17957
+ 17938 143
= 18449 18450
spec 8712 17922 8713
spec 18451 2449 18452
subst 18439 18441 18380 18448 18453
refl 18435
law 18455
subst 18438 18434 18380 18454 18456
spec 8712 1 8713
spec 2747 18041 18458
subst 18433 18435 18381 18457 18459
refl 18429
law 18461
subst 18432 18428 18381 18460 18462
+ 18271 1
+ 12228 143
= 18464 18465
+ 12291 5
+ 18467 1
= 18468 18402
all 18469
spec 23 8925 2137
spec 18470 127 18471
spec 18466 18042 18472
subst 18378 18429 18382 18463 18473
subst 18378 18382 18326 18427 18474
refl 18374
law 18476
subst 18377 18373 18326 18475 18477
+ 18272 1
+ 17939 18464
= 18479 18480
spec 17981 17924 17982
spec 18481 18042 18482
subst 18323 18374 18327 18478 18483
subst 18323 18327 18278 18372 18484
refl 18319
law 18486
subst 18322 18318 18278 18485 18487
+ 18273 1
+ 17 18479
= 18489 18490
spec 17992 17925 17993
spec 18491 18042 18492
subst 18275 18319 18279 18488 18493
subst 18275 18279 17929 18317 18494
+ 17926 16753
+ 18273 17914
= 18497 18489
= 17914 1
* 18035 1
* 18038 5
= 18501 1
* 18034 1
+ 55 18503
* 18037 5
+ 247 18505
= 18506 1
+ 1 18503
+ 5 18505
= 18509 8
= 18505 1
+ 6001 1129
* 5782 5
+ 18513 2297
= 18514 1
+ 17922 1129
+ 17938 2297
= 18517 17957
refl 18516
law 18519
subst 18518 1129 2449 3769 18520
= 18514 13339
= 18513 1
* 142 2449
* 292 3711
= 18525 1
* 5974 292
* 8925 1
* 5 1129
= 18528 18529
spec 85 142 6071
spec 18530 292 18531
* 1162 292
* 1127 657
= 18534 3766
refl 18533
law 18536
subst 18535 1162 5974 9024 18537
= 1 18534
spec 6174 1 6175
spec 5986 292 18540
subst 18539 18533 18524 18541 18537
subst 18526 18533 18527 18538 18542
subst 18526 18527 17922 18532 18543
* 292 2297
= 18545 1129
refl 6002
law 18547
subst 18546 1129 2449 3769 18548
* 5782 1
* 292 3765
= 18550 18551
spec 6174 292 6175
spec 18552 1 18553
subst 18523 6002 18524 18549 18554
subst 18523 18524 17922 18544 18555
refl 18512
law 18557
subst 18522 6001 17922 18556 18558
subst 18515 18516 18041 18521 18559
* 18037 1
+ 18550 3765
= 18561 18562
* 18191 1
* 17975 1
+ 18565 59
= 18564 18566
all 18567
spec 80 5712 2137
spec 18568 292 18569
spec 18563 1 18570
subst 18511 18512 18041 18560 18571
refl 18508
law 18573
subst 18510 18503 18041 18572 18574
+ 1 18505
= 18506 18576
spec 56 1 2137
refl 18504
law 18579
subst 18577 55 1 18578 18580
subst 18507 18508 18042 18575 18581
* 18038 1
+ 55 18561
= 18583 18584
spec 18240 18034 18241
spec 18585 1 18586
subst 18502 18504 18042 18582 18587
= 17914 64
subst 18589 14591 18035 18255 17917
subst 18499 18500 18042 18588 18590
refl 18496
law 18592
subst 18498 16753 18042 18591 18593
+ 1 17914
= 17920 18595
= 17911 1
= 17911 7287
= 17910 1
= 17910 70
refl 17904
law 18601
subst 18600 14591 18035 18255 18602
subst 18599 18068 17933 18113 18603
refl 17905
law 18605
subst 18598 17904 17933 18604 18606
subst 18597 17960 17926 17996 18607
+ 17905 16753
refl 18609
law 18610
subst 18596 17905 17926 18608 18611
subst 17921 18496 18270 18594 18612
subst 17921 18270 17929 18495 18613
subst 17921 17929 17898 18269 18614
subst 17913 16753 17 17919 18615
subst 17903 17905 657 17909 18616
mp 17899 17900 18617
intro 18618
mp 17896 2137 18619
intro 18620
gen 18621
mp 17891 2137 18622
intro 18623
dne 18624
mp 17888 2137 18625
intro 18626
gen 18627
mp 297 17883 18628
intro 18629
dne 18630
mp 624 17877 18631
intro 18632
intro 18633
intro 18634
gen 18635
gen 18636
gen 18637
gen 18638
gen 18639
mp 634 17870 18640
intro 18641
* 811 1865
+ 127 18643
= 18644 1
* 1 5668
* 127 127
* 17 18647
* 1 18648
+ 17 2010
+ 5 18650
+ 18649 18651
+ 6054 18652
+ 18646 18653
+ 64 18654
* 5 1865
+ 18656 127
* 18657 706
+ 18658 17
= 1 18659
= 18659 1
+ 18649 18650
+ 6054 18662
+ 18646 18663
+ 64 18664
+ 18665 5
* 5 2005
* 142 142
* 127 18668
* 5 18669
+ 127 5672
+ 18670 18671
+ 5953 18672
+ 18667 18673
+ 5895 18674
+ 18675 17
= 18676 1
+ 18664 5
+ 64 18678
+ 18674 17
+ 5895 18680
+ 5895 1
= 18681 18682
= 18680 1
+ 18663 5
+ 18646 18685
+ 18673 17
+ 18667 18687
+ 18667 1
= 18688 18689
= 18687 1
+ 18662 5
+ 6054 18692
+ 18672 17
+ 5953 18694
+ 5953 1
= 18695 18696
= 18694 1
+ 18650 5
+ 18649 18699
+ 18671 17
+ 18670 18701
+ 18670 1
= 18702 18703
= 18701 1
+ 5 2010
+ 17 18706
+ 127 25
+ 17 128
= 18708 18709
spec 2748 5 2749
spec 18710 2010 18711
+ 2010 5
+ 17 18713
+ 5672 17
+ 127 18715
= 18716 128
+ 5672 1
+ 1 5672
= 18718 18719
spec 15 2010 2137
spec 18720 5 18721
refl 18714
law 18723
subst 18717 18713 18706 18722 18724
+ 18671 1
+ 127 18718
= 18726 18727
spec 2770 2010 2771
spec 18728 5 18729
subst 18705 18714 18707 18725 18730
subst 18705 18707 18651 18712 18731
refl 18700
law 18733
subst 18704 18699 18651 18732 18734
+ 18672 1
+ 18670 18726
= 18736 18737
* 292 292
* 142 18739
* 17 18740
+ 18741 5
+ 18742 1
+ 18741 8
= 18743 18744
all 18745
spec 23 18649 2137
spec 18746 18650 18747
spec 18738 5 18748
subst 18698 18700 18652 18735 18749
refl 18693
law 18751
subst 18697 18692 18652 18750 18752
+ 18673 1
+ 5953 18736
= 18754 18755
* 17 5712
+ 18757 5
+ 18758 1
+ 18757 8
= 18759 18760
all 18761
spec 23 6054 2137
spec 18762 18662 18763
spec 18756 5 18764
subst 18691 18693 18653 18753 18765
refl 18686
law 18767
subst 18690 18685 18653 18766 18768
+ 18674 1
+ 18667 18754
= 18770 18771
* 17 5626
+ 18773 5
+ 18774 1
+ 18773 8
= 18775 18776
all 18777
spec 23 18646 2137
spec 18778 18663 18779
spec 18772 5 18780
subst 18684 18686 18654 18769 18781
refl 18679
law 18783
subst 18683 18678 18654 18782 18784
+ 18675 1
+ 5895 18770
= 18786 18787
+ 18713 1
+ 2010 8
= 18789 18790
all 18791
spec 23 64 2137
spec 18792 18664 18793
spec 18788 5 18794
subst 18677 18679 18655 18785 18795
= 18659 42
= 18658 1
+ 6054 17
+ 64 18799
* 18800 2804
+ 5953 127
+ 5895 18802
* 18803 7977
= 18804 1
+ 64 18646
+ 18806 18663
+ 5895 18667
+ 18808 1
+ 5895 18689
= 18809 18810
spec 18792 18646 18793
spec 18811 18663 18812
* 64 2804
* 18799 2804
+ 18814 18815
* 5895 7977
* 18802 7977
+ 18817 18818
= 18819 1
+ 18806 18815
+ 18808 18818
= 18822 18809
= 18818 1
+ 6054 18649
+ 18825 18650
+ 5953 18670
+ 18827 1
+ 5953 18703
= 18828 18829
spec 18762 18649 18763
spec 18830 18650 18831
* 6054 2804
* 17 2804
+ 18833 18834
* 5953 7977
* 127 7977
+ 18836 18837
= 18838 1
+ 18825 18834
+ 18827 18837
= 18841 18828
= 18837 1
+ 4578 2010
+ 4038 5672
= 18845 18719
refl 18844
law 18847
subst 18846 4578 17 4926 18848
* 127 246
+ 4038 453
= 18850 18851
* 142 8
+ 1160 1162
= 18853 18854
all 18855
spec 74 17 2137
spec 18856 51 18857
spec 18852 127 18858
subst 18843 18844 18650 18849 18859
refl 18840
law 18861
subst 18842 18834 18650 18860 18862
+ 1 18837
= 18838 18864
= 18836 1
* 6054 51
* 6054 127
+ 18867 18868
* 5953 51
* 5953 142
+ 18870 18871
= 18872 1
+ 6054 18868
+ 5953 18871
= 18875 18696
= 18871 1
* 2010 127
* 1 18878
* 5672 142
* 5 18880
= 18881 59
spec 6123 127 6124
refl 18879
law 18884
subst 18882 18878 18648 18883 18885
* 5953 1
* 5 6121
= 18887 18888
spec 85 2010 6071
spec 18889 127 18890
subst 18877 18879 18649 18886 18891
refl 18874
law 18893
subst 18876 18868 18649 18892 18894
+ 1 18871
= 18872 18896
spec 53 6054 2137
refl 18869
law 18899
subst 18897 18867 6054 18898 18900
subst 18873 18874 18825 18895 18901
* 5953 246
+ 18870 18887
= 18903 18904
* 18757 8
* 18757 5
* 18757 1
+ 18907 18908
= 18906 18909
all 18910
spec 74 6054 2137
spec 18911 51 18912
spec 18905 127 18913
subst 18866 18869 18825 18902 18914
refl 18835
law 18916
subst 18865 18833 18825 18915 18917
subst 18839 18840 18826 18863 18918
* 18802 1
+ 18887 453
= 18920 18921
* 18758 1
+ 18908 59
= 18923 18924
all 18925
spec 80 6054 2137
spec 18926 17 18927
spec 18922 2804 18928
subst 18824 18835 18826 18919 18929
subst 18824 18826 18663 18832 18930
refl 18821
law 18932
subst 18823 18815 18663 18931 18933
+ 1 18818
= 18819 18935
= 18817 1
* 64 51
* 64 127
+ 18938 18939
* 5895 51
* 5895 142
+ 18941 18942
= 18943 1
+ 64 18939
+ 5895 18942
= 18946 18682
* 5895 1
* 5 70
= 18948 18949
spec 85 5 6071
spec 18950 127 18951
refl 18945
law 18953
subst 18947 18939 18646 18952 18954
+ 1 18942
= 18943 18956
spec 53 64 2137
refl 18940
law 18959
subst 18957 18938 64 18958 18960
subst 18944 18945 18806 18955 18961
* 5895 246
+ 18941 18948
= 18963 18964
* 2010 8
* 2010 5
+ 18967 6093
= 18966 18968
all 18969
spec 74 64 2137
spec 18970 51 18971
spec 18965 127 18972
subst 18937 18940 18806 18962 18973
refl 18816
law 18975
subst 18936 18814 18806 18974 18976
subst 18820 18821 18807 18934 18977
* 18803 1
+ 18948 18920
= 18979 18980
* 18713 1
+ 6093 59
= 18982 18983
all 18984
spec 80 64 2137
spec 18985 18799 18986
spec 18981 2804 18987
subst 18805 18816 18807 18978 18988
subst 18805 18807 18665 18813 18989
* 18800 279
* 18803 706
= 18992 18979
refl 18991
law 18994
subst 18993 279 2804 8806 18995
* 1 706
= 18658 18997
= 18657 1
+ 64 6054
+ 19000 17
+ 5895 5953
+ 19002 1
+ 5895 18696
= 19003 19004
spec 18792 6054 18793
spec 19005 17 19006
= 18657 2818
= 18656 1
* 1 18706
* 5 25
+ 5895 59
= 19011 19012
spec 73 5 18131
spec 19013 2010 19014
= 18656 59
= 1865 1
= 1865 42
refl 603
law 19019
subst 19018 509 2010 6063 19020
subst 19017 18713 18706 18722 19021
refl 606
law 19023
subst 19016 603 18706 19022 19024
subst 19009 19010 19000 19015 19025
refl 607
law 19027
subst 19008 606 19000 19026 19028
subst 18999 19001 18800 19007 19029
refl 608
law 19031
subst 18998 607 18800 19030 19032
subst 18798 18991 18801 18996 19033
subst 18798 18801 18665 18990 19034
refl 609
law 19036
subst 18797 608 18665 19035 19037
subst 18661 18666 18655 18796 19038
subst 18660 609 18655 19039 19037
+ 18649 18706
+ 6054 19041
+ 18646 19042
+ 64 19043
+ 17 19044
+ 17 5672
+ 18670 19046
+ 5953 19047
+ 18667 19048
+ 5895 19049
+ 127 19050
= 19051 1
+ 17 19043
+ 64 19053
+ 127 19049
+ 5895 19055
= 19056 18682
= 19055 1
+ 17 19042
+ 18646 19059
+ 127 19048
+ 18667 19061
= 19062 18689
= 19061 1
+ 17 19041
+ 6054 19065
+ 127 19047
+ 5953 19067
= 19068 18696
= 19067 1
+ 18649 18707
+ 127 19046
+ 18670 19072
= 19073 18703
refl 19071
law 19075
subst 19074 18707 18651 18712 19076
+ 127 18703
+ 18670 128
= 19078 19079
spec 2748 18649 2749
spec 19080 18706 19081
subst 19070 19071 18652 19077 19082
refl 19066
law 19084
subst 19069 19065 18652 19083 19085
+ 127 18696
+ 5953 128
= 19087 19088
spec 2748 6054 2749
spec 19089 19041 19090
subst 19064 19066 18653 19086 19091
refl 19060
law 19093
subst 19063 19059 18653 19092 19094
+ 127 18689
+ 18667 128
= 19096 19097
spec 2748 18646 2749
spec 19098 19042 19099
subst 19058 19060 18654 19095 19100
refl 19054
law 19102
subst 19057 19053 18654 19101 19103
+ 127 18682
+ 5895 128
= 19105 19106
spec 2748 64 2749
spec 19107 19043 19108
subst 19052 19054 18655 19104 19109
= 18644 128
= 18643 1
+ 1 5574
+ 51 19113
* 19114 18706
+ 5 5669
+ 51 19116
* 19117 19046
= 19118 1
+ 18646 18825
+ 64 19120
+ 18706 19121
+ 18667 18827
+ 5895 19123
+ 19046 19124
= 19125 1
+ 18649 2010
+ 6054 19127
+ 18646 19128
+ 64 19129
+ 5 19130
+ 18670 5672
+ 5953 19132
+ 18667 19133
+ 5895 19134
+ 17 19135
= 19136 1
+ 5 19129
+ 64 19138
+ 17 19134
+ 5895 19140
= 19141 18682
= 19140 1
+ 5 19128
+ 18646 19144
+ 17 19133
+ 18667 19146
= 19147 18689
= 19146 1
+ 5 19127
+ 6054 19150
+ 17 19132
+ 5953 19152
= 19153 18696
+ 17 18703
+ 18670 25
= 19155 19156
spec 18299 18649 18300
spec 19157 2010 19158
refl 19151
law 19160
subst 19154 19150 19041 19159 19161
+ 17 18696
+ 5953 25
= 19163 19164
spec 18299 6054 18300
spec 19165 19127 19166
subst 19149 19151 19042 19162 19167
refl 19145
law 19169
subst 19148 19144 19042 19168 19170
+ 17 18689
+ 18667 25
= 19172 19173
spec 18299 18646 18300
spec 19174 19128 19175
subst 19143 19145 19043 19171 19176
refl 19139
law 19178
subst 19142 19138 19043 19177 19179
+ 17 18682
+ 5895 25
= 19181 19182
spec 18299 64 18300
spec 19183 19129 19184
subst 19137 19139 19044 19180 19185
+ 2010 19121
+ 5 19187
+ 5672 19124
+ 17 19189
= 19190 25
= 19189 1
+ 2010 19120
+ 64 19193
+ 5672 19123
+ 5895 19195
= 19196 18682
= 19195 1
+ 2010 18825
+ 18646 19199
+ 5672 18827
+ 18667 19201
= 19202 18689
= 19201 1
+ 2010 18649
+ 6054 19205
+ 5672 18670
+ 5953 19207
= 19208 18696
spec 18720 18649 18721
refl 19206
law 19211
subst 19209 19205 19127 19210 19212
+ 5672 18696
+ 5953 18718
= 19214 19215
+ 5712 8
+ 5712 1
+ 5 19218
= 19217 19219
all 19220
spec 34 2010 2137
spec 19221 6054 19222
spec 19216 18649 19223
subst 19204 19206 19128 19213 19224
refl 19200
law 19226
subst 19203 19199 19128 19225 19227
+ 5672 18689
+ 18667 18718
= 19229 19230
spec 19221 18646 19222
spec 19231 18825 19232
subst 19198 19200 19129 19228 19233
refl 19194
law 19235
subst 19197 19193 19129 19234 19236
+ 5672 18682
+ 5895 18718
= 19238 19239
spec 19221 64 19222
spec 19240 19120 19241
subst 19192 19194 19130 19237 19242
refl 19188
law 19244
subst 19191 19187 19130 19243 19245
+ 19046 1
+ 17 18718
= 19247 19248
spec 17992 2010 17993
spec 19249 19121 19250
subst 19126 19188 19131 19246 19251
subst 19126 19131 19044 19186 19252
* 51 18706
* 19113 18706
+ 19254 19255
* 51 19046
* 19116 19046
+ 19257 19258
= 19259 1
+ 18706 19255
+ 19046 19258
= 19262 19247
= 19258 1
+ 18646 18649
+ 19000 19265
+ 18667 18670
+ 19002 19267
= 19268 1
+ 6054 19265
+ 64 19270
+ 5953 19267
+ 5895 19272
= 19273 18682
+ 5953 18689
+ 18667 18696
= 19275 19276
+ 18757 1
+ 5 19278
= 18760 19279
all 19280
spec 34 6054 2137
spec 19281 18646 19282
spec 19277 18649 19283
refl 19271
law 19285
subst 19274 19270 19120 19284 19286
spec 19005 19265 19006
subst 19269 19271 19121 19287 19288
* 5574 18706
+ 19010 19290
* 5 19046
* 5669 19046
+ 19292 19293
= 19294 1
+ 19000 19290
+ 19002 19293
= 19297 19003
= 19293 1
* 5574 5
* 5574 2010
+ 19300 19301
* 5669 17
* 5669 5672
+ 19303 19304
= 19305 1
+ 18646 19301
+ 18667 19304
= 19308 18689
= 19304 1
* 127 2010
* 1 19311
* 142 5672
* 5 19313
= 19314 59
= 19313 1
* 509 127
* 1864 142
= 19318 5974
refl 19317
law 19320
subst 19319 509 2010 6063 19321
= 1 19318
* 142 453
= 6041 19324
spec 5987 17 5988
spec 19325 127 19326
subst 19323 19317 19311 19327 19321
subst 19316 19317 18878 19322 19328
subst 19316 18878 18648 18883 19329
refl 19312
law 19331
subst 19315 19311 18648 19330 19332
spec 6070 2010 6072
subst 19310 19312 18649 19333 19334
refl 19307
law 19336
subst 19309 19301 18649 19335 19337
+ 1 19304
= 19305 19339
= 19303 1
* 1 163
* 5 161
= 19343 59
refl 19342
law 19345
subst 19344 163 5668 5977 19346
spec 6070 5 6072
subst 19341 19342 18646 19347 19348
refl 19302
law 19350
subst 19340 19300 18646 19349 19351
subst 19306 19307 19265 19338 19352
* 5669 25
+ 19303 6068
= 19354 19355
* 2000 8
* 2000 5
* 2000 1
+ 19358 19359
= 19357 19360
all 19361
spec 74 5574 2137
spec 19362 5 19363
spec 19356 2010 19364
subst 19299 19302 19265 19353 19365
refl 19296
law 19367
subst 19298 19290 19265 19366 19368
+ 1 19293
= 19294 19370
refl 19291
law 19372
subst 19371 19010 19000 19015 19373
subst 19295 19296 19266 19369 19374
* 19116 1
+ 59 6068
= 19376 19377
spec 79 5574 18157
spec 19378 18706 19379
subst 19264 19291 19266 19375 19380
subst 19264 19266 19121 19289 19381
refl 19261
law 19383
subst 19263 19255 19121 19382 19384
+ 1 19258
= 19259 19386
= 19257 1
* 51 2010
+ 247 19389
* 51 5672
+ 11778 19391
= 19392 1
+ 5 19389
+ 17 19391
= 19395 25
spec 56 2010 2137
refl 19394
law 19398
subst 19396 19389 2010 19397 19399
+ 1 19391
= 19392 19401
spec 56 5 2137
refl 19390
law 19404
subst 19402 247 5 19403 19405
subst 19393 19394 18706 19400 19406
* 51 25
+ 11778 55
= 19408 19409
* 51 8
+ 247 55
= 19411 19412
all 19413
spec 74 51 2137
spec 19414 5 19415
spec 19410 2010 19416
subst 19388 19390 18706 19407 19417
refl 19256
law 19419
subst 19387 19254 18706 19418 19420
subst 19260 19261 19122 19385 19421
* 19117 1
+ 55 19376
= 19423 19424
spec 18240 19113 18241
spec 19425 18706 19426
subst 19119 19256 19122 19422 19427
subst 19119 19122 19044 19253 19428
* 19114 603
* 19117 1865
= 19431 19423
refl 19430
law 19433
subst 19432 603 18706 19022 19434
* 1 1865
= 18643 19436
= 811 1
+ 19113 51
+ 19116 51
= 19440 1
+ 51 5574
+ 1 19442
+ 5 246
= 19444 2809
spec 34 1 2137
spec 33 51 19446
spec 19445 5574 19447
+ 5574 51
+ 1 19449
+ 5669 51
+ 5 19451
= 19452 8
+ 5669 1
+ 1 5669
= 19454 19455
spec 15 5574 2137
spec 19456 51 19457
refl 19450
law 19459
subst 19453 19449 19442 19458 19460
+ 19116 1
+ 5 19454
= 19462 19463
spec 22 5574 18028
spec 19464 51 19465
subst 19441 19450 19443 19461 19466
subst 19441 19443 19114 19448 19467
s 19113
= 1 19440
+ 19113 0
s 19471
+ 19116 0
s 19473
= 19474 208
add0 19113
law 19476
refl 19472
law 19478
subst 19475 19471 19113 19477 19479
addS 19113 0
law 19481
subst 19441 19472 19469 19480 19482
refl 19439
law 19484
subst 19470 19439 19469 19483 19485
= 811 208
= 713 1
* 2804 1
* 7977 5
= 19490 1
+ 55 453
+ 247 1160
= 19493 1
+ 1 453
+ 5 1160
= 19496 8
refl 19495
law 19498
subst 19497 453 5574 6077 19499
+ 1 1160
= 19493 19501
refl 19492
law 19503
subst 19502 55 1 18578 19504
subst 19494 19495 19113 19500 19505
* 7977 1
+ 55 1162
= 19507 19508
spec 18240 127 18241
spec 19509 1 19510
subst 19491 19492 19113 19506 19511
= 713 64
refl 388
law 19514
subst 19513 279 2804 8806 19515
subst 19488 19489 19113 19512 19516
refl 602
law 19518
subst 19487 388 19113 19517 19519
subst 19438 19469 19439 19486 19520
subst 19438 19439 19114 19468 19521
refl 604
law 19523
subst 19437 602 19114 19522 19524
subst 19112 19430 19115 19435 19525
subst 19112 19115 19044 19429 19526
refl 605
law 19528
subst 19111 604 19044 19527 19529
subst 18645 19045 18655 19110 19530
subst 18645 18655 609 19040 19531
gen 19532
gen 19533
gen 19534
gen 19535
mp 614 18642 19536
intro 19537
imp 583 17478
all 19539
imp 19540 89
all 19541
imp 19542 89
imp 219 19543
all 19544
spec 19544 1 2137
spec 107 1 2137
mp 107 19546 19547
intro 19548
imp 387 17478
all 19550
imp 19551 89
all 19552
imp 19553 89
imp 539 19554
imp 19544 19555
all 19556
= 7 0
imp 19558 89
all 19559
imp 19560 89
imp 19561 592
all 19562
imp 19563 89
all 19564
imp 19565 89
imp 112 19566
ind 19544
s 7181
* 19569 1
* 403 0
s 19571
= 19570 19572
imp 19573 89
all 19574
imp 19575 89
imp 19561 19576
all 19577
spec 19564 0 2137
spec 196 1 2137
imp 112 201
imp 16065 19581
spec 6334 0 6335
spec 19582 1 19583
mp 19561 19584 2137
mp 112 19585 5303
mp 195 19580 19586
intro 19587
dne 19588
intro 19589
gen 19590
mp 19578 19579 19591
intro 19592
intro 19593
mp 19567 19568 19594
spec 16712 5 16713
mp 117 19596 16715
mp 539 19597 2137
mp 219 2137 19598
* 16195 17
s 19600
= 17488 19601
imp 19602 89
all 19603
imp 19604 89
imp 6315 19605
all 19606
imp 19607 89
all 19608
imp 19609 89
* 544 5
= 19611 17681
imp 19612 89
all 19613
imp 19614 89
imp 19615 89
all 19616
* 659 5
= 19618 17692
imp 19619 89
all 19620
imp 19621 89
imp 19622 89
all 19623
imp 19624 89
imp 1832 19625
imp 17628 19626
imp 16193 19627
imp 6377 19628
imp 7172 2168
imp 444 19630
all 19631
* 830 5
s 17717
= 19633 19634
imp 19635 89
all 19636
imp 19637 89
imp 19638 89
all 19639
imp 19640 89
imp 539 19641
imp 6302 19642
imp 19632 19643
imp 6397 19644
all 19645
imp 524 2233
imp 444 19647
all 19648
* 863 5
* 13898 1
s 19651
= 19650 19652
imp 19653 89
all 19654
imp 19655 89
imp 19656 89
all 19657
imp 19658 89
imp 539 19659
imp 535 19660
imp 19649 19661
imp 6426 19662
all 19663
all 19664
spec 560 127 2137
spec 19665 17 19666
spec 19646 17 19667
spec 19629 5 19668
mp 520 19669 2137
mp 531 19670 2137
spec 107 17 2137
mp 6208 19671 19672
mp 885 19673 2137
* 17810 17
s 19675
= 17838 19676
imp 19677 89
all 19678
imp 19679 89
imp 7631 19680
all 19681
imp 19682 89
all 19683
imp 19684 89
= 7 1327
imp 19686 89
all 19687
imp 19688 89
* 16463 1
* 16494 17
s 19691
= 19690 19692
imp 19693 89
all 19694
imp 19695 89
imp 19689 19696
all 19697
imp 19698 89
all 19699
imp 19700 89
* 142 19676
+ 19702 17
* 17810 19703
s 19704
= 17838 19705
imp 19706 89
all 19707
imp 19708 89
imp 7631 19709
all 19710
* 17 17681
+ 19712 1
spec 19699 19713 2137
* 863 1
= 19715 5
imp 19716 89
all 19717
imp 19718 89
s 17914
* 17537 19720
* 127 19720
+ 19722 5
* 16195 19723
s 19724
= 1 19705
* 17810 1
s 19727
* 142 19728
+ 19729 1
* 17810 19730
s 19731
* 17812 19728
= 19732 19733
* 16494 1
s 19735
* 5 19736
+ 19737 1
* 16494 19738
s 19739
* 16494 5
s 19741
* 19742 19736
= 19740 19743
all 19744
spec 571 16195 2137
spec 19745 127 19746
spec 19734 5 19747
refl 19725
law 19749
subst 19726 19725 19721 19748 19750
imp 6560 89
* 17812 19676
= 17838 19753
imp 19754 89
all 19755
imp 19756 89
* 16494 292
s 19758
= 19715 19759
imp 19760 89
all 19761
imp 19762 89
* 19759 5
= 19715 19764
imp 19765 89
all 19766
imp 19767 89
imp 19763 19768
= 17762 17
imp 19770 89
all 19771
imp 19772 89
= 17762 69
imp 19774 89
all 19775
imp 19776 89
imp 19773 19777
all 19778
* 208 657
s 19780
spec 464 19781 2137
spec 19779 17537 19782
spec 19769 19720 19783
= 19690 19759
imp 19785 89
all 19786
imp 19787 89
imp 6698 19788
spec 19789 1 2137
spec 224 142 17433
spec 466 142 6316
mp 7631 19792 2137
mp 15614 19791 19793
mp 19752 19794 2137
mp 1873 19790 19795
mp 17842 19784 19796
mp 19757 2137 19797
intro 19798
* 16494 127
s 19800
* 19759 19801
= 19690 19802
imp 19803 89
all 19804
imp 19805 89
subst 4492 1 142 2137 4496
* 1327 835
s 19808
* 19809 1
= 19810 5
imp 19811 89
all 19812
imp 19813 89
* 19720 17537
= 1 19753
* 17812 1
* 1 17812
= 19817 19818
spec 66 17537 2137
spec 19819 19720 19820
refl 19721
law 19822
subst 19816 19721 19815 19821 19823
* 13849 1
= 19825 19676
imp 19826 89
all 19827
imp 19828 89
= 19810 19801
imp 19830 89
all 19831
imp 19832 89
* 19801 5
= 19810 19834
imp 19835 89
all 19836
imp 19837 89
imp 19833 19838
* 903 868
s 19840
* 19841 1
= 19842 17
imp 19843 89
all 19844
imp 19845 89
= 19842 69
imp 19847 89
all 19848
imp 19849 89
imp 19846 19850
all 19851
spec 464 13797 2137
spec 19852 19720 19853
spec 19839 17537 19854
* 13797 17
= 19856 19720
spec 19827 17 2137
mp 19857 19858 2137
intro 19859
mp 19829 19855 19860
subst 19814 19815 19721 19824 19861
subst 19806 142 1 19807 19862
mp 19757 2137 19863
intro 19864
mp 19752 19799 19865
intro 19866
dne 19867
subst 19719 19721 19725 19751 19868
intro 19869
gen 19870
mp 19711 19714 19871
intro 19872
mp 19701 2137 19873
intro 19874
gen 19875
mp 19614 2137 19876
intro 19877
dne 19878
mp 19685 2137 19879
intro 19880
gen 19881
mp 19617 19674 19882
intro 19883
dne 19884
mp 19610 2137 19885
intro 19886
gen 19887
mp 19542 19599 19888
intro 19889
dne 19890
intro 19891
intro 19892
gen 19893
mp 19557 19595 19894
mp 19545 19549 19895
intro 19896
intro 19897
gen 19898
gen 19899
mp 601 19538 19900
intro 19901
s 163
* 17 19903
+ 19904 5
* 127 19905
s 19906
= 19907 1
* 17 17
* 5 19909
* 1 19910
+ 5571 5895
+ 19911 19912
+ 51 19913
s 509
* 19915 19903
= 1 19916
= 19916 1
+ 51 5895
+ 51 5571
* 19919 19920
+ 51 2010
+ 51 5668
* 19922 19923
= 19924 1
+ 19911 5895
+ 19920 19926
* 5 18648
+ 19928 2010
+ 19923 19929
= 19930 1
+ 5571 19926
+ 51 19932
+ 5668 19929
+ 51 19934
= 19935 246
+ 19928 1
+ 5668 19937
+ 5668 1
+ 19928 19939
= 19938 19940
+ 2005 8
+ 2005 1
+ 5 19943
= 19942 19944
all 19945
spec 34 5571 2137
spec 19946 19911 19947
spec 19941 5895 19948
refl 19933
law 19950
subst 19936 19932 19913 19949 19951
+ 19923 1
+ 51 19939
= 19953 19954
spec 2811 5571 2812
spec 19955 19926 19956
subst 19931 19933 19914 19952 19957
* 51 19920
* 5895 19920
+ 19959 19960
* 51 19923
* 2010 19923
+ 19962 19963
= 19964 1
+ 19920 19960
+ 19923 19963
= 19967 19953
= 19963 1
+ 5895 19911
+ 2010 1
+ 1 2010
= 19971 19972
spec 15 5895 2137
spec 19973 19911 19974
* 5895 5571
+ 18941 19976
* 2010 51
* 2010 5668
+ 19978 19979
= 19980 1
+ 5895 19976
+ 2010 19979
= 19983 19971
= 19979 1
* 1 19909
* 5 19986
* 5 18647
* 17 19988
= 19989 1
* 64 19909
spec 18950 19909 18951
* 59 19909
* 69 18647
* 1 18647
= 19994 19995
= 70 5571
spec 66 5 2137
spec 19997 1 19998
refl 19993
law 20000
subst 19996 59 64 19999 20001
= 1 19994
spec 5968 1 5969
spec 84 19909 20004
subst 20003 19993 19987 20005 20001
subst 19990 19993 19991 20002 20006
subst 19990 19991 19911 19992 20007
* 17 5571
* 5 20009
* 127 5668
* 17 20011
= 20012 70
= 20011 1
* 5571 17
spec 6100 17 6101
* 70 17
* 163 127
= 20018 5574
refl 20017
law 20020
subst 20019 70 5571 5577 20021
= 1 20018
spec 5967 17 6111
subst 20023 20017 20009 20024 20021
subst 20014 20017 20015 20022 20025
subst 20014 20015 19986 20016 20026
refl 20010
law 20028
subst 20013 20009 19986 20027 20029
spec 12364 5571 12365
subst 19985 20010 19987 20030 20031
subst 19985 19987 19911 20008 20032
refl 19982
law 20034
subst 19984 19976 19911 20033 20035
+ 1 19979
= 19980 20037
spec 53 5895 2137
refl 19977
law 20040
subst 20038 18941 5895 20039 20041
subst 19981 19982 19970 20036 20042
* 2010 246
+ 19978 6093
= 20044 20045
* 5672 8
+ 5955 6121
= 20047 20048
all 20049
spec 74 5895 2137
spec 20050 51 20051
spec 20046 5571 20052
subst 19969 19977 19970 20043 20053
subst 19969 19970 19926 19975 20054
refl 19966
law 20056
subst 19968 19960 19926 20055 20057
+ 1 19963
= 19964 20059
= 19962 1
* 51 51
* 51 5571
+ 20062 20063
* 51 5668
+ 20062 20065
= 20066 1
+ 51 20063
+ 51 20065
= 20069 246
spec 56 5571 2137
refl 20068
law 20072
subst 20070 20063 5571 20071 20073
+ 1 20065
= 20066 20075
spec 56 51 2137
refl 20064
law 20078
subst 20076 20062 51 20077 20079
subst 20067 20068 19920 20074 20080
* 51 246
+ 20062 55
= 20082 20083
spec 19414 51 19415
spec 20084 5571 20085
subst 20061 20064 19920 20081 20086
refl 19961
law 20088
subst 20060 19959 19920 20087 20089
subst 19965 19966 19927 20058 20090
* 19922 1
+ 55 6093
= 20092 20093
spec 18240 5895 18241
spec 20094 19920 20095
subst 19925 19961 19927 20091 20096
subst 19925 19927 19914 19958 20097
* 19919 562
* 19922 19903
= 20100 20092
= 19903 1
+ 5571 51
+ 1 5668
= 19939 20104
spec 15 5571 2137
spec 20105 51 20106
s 5571
+ 5668 51
= 1 20109
= 20109 1
+ 5571 0
s 20112
+ 5668 0
s 20114
= 20115 208
add0 5571
law 20117
refl 20113
law 20119
subst 20116 20112 5571 20118 20120
addS 5571 0
law 20122
subst 20111 20113 20108 20121 20123
refl 20103
law 20125
subst 20110 20103 20108 20124 20126
= 19903 208
refl 562
law 20129
subst 20128 70 5571 5577 20130
subst 20102 20108 20103 20127 20131
subst 20102 20103 19920 20107 20132
refl 20099
law 20134
subst 20101 562 19920 20133 20135
* 1 19903
= 19916 20137
= 19915 1
+ 5895 51
spec 19973 51 19974
s 5895
+ 2010 51
= 1 20143
= 20143 1
+ 5895 0
s 20146
+ 2010 0
s 20148
= 20149 208
add0 5895
law 20151
refl 20147
law 20153
subst 20150 20146 5895 20152 20154
addS 5895 0
law 20156
subst 20145 20147 20142 20155 20157
refl 20140
law 20159
subst 20144 20140 20142 20158 20160
= 19915 208
refl 567
law 20163
subst 20162 69 5895 12370 20164
subst 20139 20142 20140 20161 20165
subst 20139 20140 19919 20141 20166
refl 568
law 20168
subst 20138 567 19919 20167 20169
subst 19918 20099 19921 20136 20170
subst 19918 19921 19914 20098 20171
subst 19917 568 19914 20172 20169
+ 19913 51
+ 5668 2010
+ 19928 20175
+ 20176 51
= 20177 1
+ 51 19912
+ 19911 20179
+ 19928 246
+ 51 19937
= 20181 20182
* 17 18669
+ 20184 8
+ 20184 1
+ 5 20186
= 20185 20187
all 20188
spec 34 19911 2137
spec 20189 51 20190
spec 20183 19912 20191
+ 19912 51
+ 19911 20193
+ 20175 51
+ 19928 20195
= 20196 19937
= 20195 1
+ 5571 19919
+ 5668 246
= 20200 19954
spec 19946 51 19947
spec 20201 5895 20202
+ 5571 20140
+ 5668 20143
= 20205 19939
refl 20204
law 20207
subst 20206 20140 19919 20141 20208
+ 20175 1
+ 5668 19971
= 20210 20211
+ 2005 5
+ 20213 1
= 20214 19942
all 20215
spec 23 5571 2137
spec 20216 5895 20217
spec 20212 51 20218
subst 20198 20204 20199 20209 20219
subst 20198 20199 20179 20203 20220
refl 20194
law 20222
subst 20197 20193 20179 20221 20223
+ 20176 1
+ 19928 20210
= 20225 20226
+ 20184 5
+ 20228 1
= 20229 20185
all 20230
spec 23 19911 2137
spec 20231 19912 20232
spec 20227 51 20233
subst 20178 20194 20180 20224 20234
subst 20178 20180 19914 20192 20235
s 19913
= 1 20177
+ 19913 0
s 20239
+ 20176 0
s 20241
= 20242 208
add0 19913
law 20244
refl 20240
law 20246
subst 20243 20239 19913 20245 20247
addS 19913 0
law 20249
subst 20178 20240 20237 20248 20250
refl 20174
law 20252
subst 20238 20174 20237 20251 20253
= 19907 208
= 19906 1
* 1 5895
+ 20257 5
+ 1 20258
* 17 20259
* 5 2010
+ 20261 17
+ 5 20262
* 127 20263
= 20264 1
* 17 20258
+ 70 20266
* 127 20262
+ 163 20268
= 20269 1
+ 5571 20266
+ 5668 20268
= 20272 19939
= 20268 1
* 17 20257
+ 20275 69
* 127 20261
+ 20277 509
= 20278 1
+ 19911 69
+ 19928 509
= 20281 19937
refl 20280
law 20283
subst 20282 69 5895 12370 20284
+ 1 509
= 20278 20286
= 20277 1
* 17 5895
* 1 20289
* 5 19311
= 20291 59
= 19311 1
* 5895 17
spec 12364 17 12365
* 69 17
= 19317 5574
refl 20296
law 20298
subst 20297 69 5895 12370 20299
= 1 19317
spec 12375 17 12376
subst 20301 20296 20289 20302 20299
subst 20293 20296 20294 20300 20303
subst 20293 20294 19910 20295 20304
refl 20290
law 20306
subst 20292 20289 19910 20305 20307
* 5571 5895
spec 6100 5895 6101
* 70 5895
* 163 2010
= 20312 6054
refl 20311
law 20314
subst 20313 70 5571 5577 20315
= 1 20312
spec 5967 5895 6111
subst 20317 20311 20275 20318 20315
subst 20288 20311 20309 20316 20319
subst 20288 20309 20290 20310 20320
subst 20288 20290 19911 20308 20321
refl 20276
law 20323
subst 20287 20275 19911 20322 20324
subst 20279 20280 19926 20285 20325
+ 20261 1
* 127 20327
+ 20277 453
= 20328 20329
spec 18856 20257 18857
spec 20330 5 20331
subst 20274 20276 19926 20326 20332
refl 20271
law 20334
subst 20273 20266 19926 20333 20335
+ 1 20268
= 20269 20337
refl 20267
law 20339
subst 20338 70 5571 5577 20340
subst 20270 20271 19932 20336 20341
spec 18856 1 18857
spec 18093 20258 20343
subst 20265 20267 19932 20342 20344
subst 20265 19932 19913 19949 20345
= 19906 453
= 19905 1
+ 20258 1
+ 20262 5
= 20350 1
+ 20257 13
+ 20261 8
+ 5 20327
= 20353 20354
* 17 5672
+ 20356 8
+ 20356 1
+ 5 20358
= 20357 20359
all 20360
spec 34 20257 2137
spec 20361 1 20362
spec 20355 5 20363
+ 20257 8
+ 20261 18
= 20366 20327
refl 20365
law 20368
subst 20367 8 13 13066 20369
+ 20262 1
+ 20261 25
= 20371 20372
+ 20356 5
+ 20374 1
= 20375 20357
all 20376
spec 23 20257 2137
spec 20377 5 20378
spec 20373 1 20379
subst 20351 20365 20352 20370 20380
subst 20351 20352 20259 20364 20381
= 19905 13
= 19904 1
* 5 19920
* 17 19923
= 20386 1
+ 5 20257
spec 6770 20257 6771
* 5 5571
+ 18078 20390
* 17 5668
+ 4578 20392
= 20393 1
+ 5 20390
+ 17 20392
= 20396 25
= 20392 1
* 64 17
spec 18950 17 18951
* 59 17
* 69 127
= 20402 5574
refl 20401
law 20404
subst 20403 59 64 19999 20405
= 1 20402
spec 84 17 20004
subst 20407 20401 20390 20408 20405
subst 20398 20401 20399 20406 20409
subst 20398 20399 20257 20400 20410
refl 20395
law 20412
subst 20397 20390 20257 20411 20413
+ 1 20392
= 20393 20415
refl 20391
law 20417
subst 20416 18078 5 18103 20418
subst 20394 20395 20388 20414 20419
spec 18110 5571 18111
subst 20387 20391 20388 20420 20421
subst 20387 20388 20258 20389 20422
= 19904 70
refl 563
law 20425
subst 20424 562 19920 20133 20426
subst 20384 20385 20258 20423 20427
refl 564
law 20429
subst 20383 563 20258 20428 20430
subst 20348 20349 20259 20382 20431
refl 565
law 20433
subst 20347 564 20259 20432 20434
subst 20256 20260 19913 20346 20435
refl 566
law 20437
subst 20255 565 19913 20436 20438
subst 19908 20237 20174 20254 20439
subst 19908 20174 19914 20236 20440
subst 19908 19914 568 20173 20441
gen 20442
gen 20443
gen 20444
mp 572 19902 20445
intro 20446
* 10876 5
* 13797 1
s 20449
= 20448 20450
imp 20451 89
all 20452
imp 20453 89
imp 20454 89
all 20455
imp 20456 89
= 58 292
imp 20458 89
all 20459
spec 16192 208 2137
spec 359 1 2137
mp 359 20461 20462
= 128 142
imp 20464 89
all 20465
imp 20466 89
spec 6323 127 6336
+ 208 5
= 20469 17
spec 581 5 2137
+ 6 17
= 20472 1
+ 51 13
+ 183 5
= 1 20475
= 20475 1
+ 2802 5
= 20478 1
+ 51 18
= 20480 246
refl 2809
law 20482
subst 20481 8 13 13066 20483
+ 2802 1
+ 51 25
= 20485 20486
spec 2811 5 2812
spec 20487 1 20488
subst 20479 2809 20474 20484 20489
= 20475 13
= 183 1
+ 5 51
spec 6770 51 6771
= 1 2817
= 2817 1
s 4590
= 2826 208
refl 20497
law 20499
subst 20498 4590 5 4592 20500
addS 5 0
law 20502
subst 20496 20497 6 20501 20503
refl 20493
law 20505
subst 20495 20493 6 20504 20506
subst 20492 20493 2807 20494 20507
refl 7
law 20509
subst 20491 6 2807 20508 20510
subst 20477 2808 20474 20490 20511
subst 20476 7 20474 20512 20510
+ 246 5
spec 2811 1 2812
spec 2810 5 20515
= 20472 42
= 6 1
+ 1 51
spec 15 1 2137
spec 14 51 20520
= 1 20493
= 20493 1
+ 1 0
s 20524
= 20497 208
add0 1
law 20527
refl 20525
law 20529
subst 20526 20524 1 20528 20530
addS 1 0
law 20532
subst 20523 20525 208 20531 20533
refl 20519
law 20535
subst 20522 20519 208 20534 20536
subst 20518 20519 246 20521 20537
refl 20469
law 20539
subst 20517 208 246 20538 20540
subst 20473 20514 20474 20516 20541
subst 20473 20474 7 20513 20542
subst 20473 7 17 2137 20543
mp 20470 20471 20544
intro 20545
mp 583 20468 20546
mp 20467 20547 2137
mp 1832 20463 20548
* 10959 5
s 19825
= 20550 20551
imp 20552 89
all 20553
imp 20554 89
imp 20555 89
all 20556
imp 20557 89
* 10876 1
* 10875 10875
* 10875 20560
s 20561
= 20559 20562
imp 20563 89
all 20564
= 246 10875
imp 20566 89
all 20567
imp 20568 89
spec 507 540 2137
= 246 713
imp 20571 89
all 20572
imp 20573 89
imp 444 20574
imp 7111 20575
spec 451 183 2137
spec 20576 292 20577
mp 7107 20578 17659
mp 6397 20579 2137
mp 20569 20570 20580
* 11014 5
s 19810
= 20582 20583
imp 20584 89
all 20585
imp 20586 89
imp 20587 89
all 20588
imp 20589 89
* 706 17
* 706 10958
* 20591 20592
+ 20593 5
* 10959 20594
= 20595 20551
imp 20596 89
all 20597
imp 20598 89
* 279 10875
* 2691 20600
+ 20601 1
spec 20588 20602 2137
* 10876 20602
* 13797 20601
s 20605
= 20604 20606
spec 20597 20601 2137
= 20595 1
* 10876 20601
+ 20610 20559
* 10959 20593
+ 20612 20550
= 20613 1
+ 20610 20562
* 10958 10958
* 10958 20616
s 20617
+ 20612 20618
= 20619 1
* 658 20601
s 20621
+ 20610 20622
* 14387 20593
s 20624
+ 20612 20625
= 20626 1
+ 10876 658
* 20628 20601
s 20629
+ 10959 14387
* 20631 20593
s 20632
* 1 20593
s 20634
= 20633 20635
= 1 13849
= 13849 1
+ 279 183
* 20639 657
s 20640
+ 706 279
* 20642 664
s 20643
= 20644 1
+ 10875 658
s 20646
= 1 20631
+ 10959 1
+ 10958 1
s 20650
= 20649 20651
spec 11 10875 2137
spec 20652 658 20653
refl 20628
law 20655
subst 20648 20628 20647 20654 20656
= 20644 208
* 20642 1
+ 716 388
= 20659 20660
+ 708 5
* 20662 1
+ 16918 59
= 20663 20664
all 20665
spec 80 279 2137
spec 20666 183 20667
spec 20661 657 20668
refl 20641
law 20670
subst 20658 20640 20646 20669 20671
subst 20645 20647 20628 20657 20672
s 3742
= 13849 20674
+ 279 17
s 20676
= 1 20642
addS 279 17
law 20679
refl 20639
law 20681
subst 20678 20639 20677 20680 20682
= 708 208
+ 706 127
= 1 20685
refl 20676
law 20687
subst 20686 20676 142 2137 20688
refl 706
law 20690
subst 20684 142 20676 20689 20691
subst 7976 20677 20639 20683 20692
refl 13797
law 20694
subst 20675 706 20639 20693 20695
subst 20638 20641 20628 20673 20696
subst 20637 13797 20628 20697 20695
refl 20630
law 20699
subst 20636 20628 13797 20698 20700
+ 20610 20621
s 20702
+ 20612 20624
s 20704
= 20705 208
= 1 20632
* 20631 1
* 10959 1
* 14387 1
+ 20709 20710
= 20708 20711
+ 11014 5
* 20713 1
* 11014 1
+ 20715 59
= 20714 20716
all 20717
spec 80 10876 2137
spec 20718 658 20719
spec 20712 20601 20720
refl 20629
law 20722
subst 20707 20629 20702 20721 20723
refl 20703
law 20725
subst 20706 20702 20629 20724 20726
addS 20610 20621
law 20728
subst 20627 20703 20630 20727 20729
subst 20627 20630 20606 20701 20730
+ 20612 208
= 20619 20732
= 1 20624
= 20624 1
* 183 2691
* 657 20600
* 20736 20737
* 664 20592
* 1 20739
= 20740 20617
* 279 20591
= 1 20742
= 20742 1
* 279 7193
* 279 17
* 706 20746
= 20747 716
refl 20745
law 20749
subst 20748 7193 657 2137 20750
+ 20261 5668
+ 5895 20752
+ 5 20753
= 1 20747
= 20747 1
+ 5 5895
* 2804 20757
* 7977 18650
= 20759 1
+ 20757 20752
+ 18650 1
+ 17 19971
= 20762 20763
spec 17992 5895 17993
spec 20764 20752 20765
* 51 20757
* 127 20757
+ 20767 20768
* 51 18650
* 142 18650
+ 20770 20771
= 20772 1
+ 20757 20768
+ 18650 20771
= 20775 20762
= 20771 1
+ 5668 20261
+ 1 2005
= 19943 20779
spec 15 5668 2137
spec 20780 20261 20781
* 127 5895
+ 163 20783
* 142 2010
+ 161 20785
= 20786 1
+ 5668 20783
+ 2005 20785
= 20789 19943
= 20785 1
* 5 509
* 17 1864
= 20793 70
refl 20792
law 20795
subst 20794 509 2010 6063 20796
* 5668 17
spec 5964 17 5970
* 163 17
* 161 127
= 20801 5574
refl 20800
law 20803
subst 20802 163 5668 5977 20804
= 1 20801
spec 5983 17 5989
subst 20806 20800 20783 20807 20804
subst 20791 20800 20798 20805 20808
subst 20791 20798 20792 20799 20809
subst 20791 20792 20261 20797 20810
refl 20788
law 20812
subst 20790 20783 20261 20811 20813
+ 1 20785
= 20786 20815
refl 20784
law 20817
subst 20816 163 5668 5977 20818
subst 20787 20788 20778 20814 20819
* 142 25
+ 161 1162
= 20821 20822
all 9031
spec 74 127 2137
spec 20824 5 20825
spec 20823 5895 20826
subst 20777 20784 20778 20820 20827
subst 20777 20778 20752 20782 20828
refl 20774
law 20830
subst 20776 20768 20752 20829 20831
+ 1 20771
= 20772 20833
= 20770 1
* 51 5895
+ 247 20836
+ 11778 19389
= 20838 1
+ 5 20836
+ 17 19389
= 20841 25
spec 56 5895 2137
refl 20840
law 20844
subst 20842 20836 5895 20843 20845
+ 1 19389
= 20838 20847
refl 20837
law 20849
subst 20848 247 5 19403 20850
subst 20839 20840 20757 20846 20851
spec 19410 5895 19416
subst 20835 20837 20757 20852 20853
refl 20769
law 20855
subst 20834 20767 20757 20854 20856
subst 20773 20774 20761 20832 20857
spec 19509 20757 19510
subst 20760 20769 20761 20858 20859
subst 20760 20761 20754 20766 20860
* 2804 7193
* 7977 20746
= 20863 19507
= 20746 1
* 2802 5
* 2804 17
= 20867 1
+ 247 69
+ 11778 509
= 20870 1
+ 5 69
+ 17 509
= 20873 25
refl 20872
law 20875
subst 20874 69 5895 12370 20876
= 20870 20286
refl 20869
law 20879
subst 20878 247 5 19403 20880
subst 20871 20872 20757 20877 20881
= 19489 19492
spec 18240 17 18241
spec 20883 5 20884
subst 20868 20869 20757 20882 20885
= 20746 5571
refl 7193
law 20888
subst 20887 183 2802 2841 20889
subst 20865 20866 20757 20886 20890
refl 20862
law 20892
subst 20864 7193 20757 20891 20893
* 1 20746
= 20747 20895
subst 20896 279 2804 8806 20750
subst 20756 20862 20758 20894 20897
subst 20756 20758 20754 20861 20898
subst 20755 20745 20754 20899 20750
+ 5 5668
* 2802 20901
+ 17 2005
* 2804 20903
= 20904 1
+ 5895 20261
+ 20901 20906
+ 2010 20356
+ 20903 20908
= 20909 1
+ 5668 20906
+ 5 20911
+ 2005 20908
+ 17 20913
= 20914 25
= 20913 1
+ 5895 20778
+ 2005 20356
+ 2010 20918
= 20919 19971
refl 20917
law 20921
subst 20920 20778 20752 20782 20922
+ 2005 19971
+ 2010 19943
= 20924 20925
+ 5626 8
+ 5 8949
= 20927 20928
all 20929
spec 34 5668 2137
spec 20930 5895 20931
spec 20926 20261 20932
subst 20916 20917 20753 20923 20933
refl 20912
law 20935
subst 20915 20911 20753 20934 20936
+ 20903 1
+ 17 19943
= 20938 20939
spec 17992 5668 17993
spec 20940 20906 20941
subst 20910 20912 20754 20937 20942
* 51 20901
* 17 20901
+ 20944 20945
* 51 20903
* 127 20903
+ 20947 20948
= 20949 1
+ 20901 20945
+ 20903 20948
= 20952 20938
= 20948 1
+ 69 20392
* 127 2005
+ 509 20956
= 20957 1
+ 5895 20392
+ 2010 20956
= 20960 19971
= 20956 1
* 5895 127
spec 12364 127 12365
* 509 142
= 20965 5974
refl 20402
law 20967
subst 20966 69 5895 12370 20968
= 1 20965
spec 12375 127 12376
subst 20970 20402 20392 20971 20968
subst 20962 20402 20963 20969 20972
subst 20962 20963 20261 20964 20973
refl 20959
law 20975
subst 20961 20392 20261 20974 20976
+ 1 20956
= 20957 20978
refl 20955
law 20980
subst 20979 69 5895 12370 20981
subst 20958 20959 20906 20977 20982
* 127 25
+ 509 453
= 20984 20985
spec 18856 5 18857
spec 20986 5668 20987
subst 20954 20955 20906 20983 20988
refl 20951
law 20990
subst 20953 20945 20906 20989 20991
+ 1 20948
= 20949 20993
= 20947 1
+ 247 20065
* 51 2005
+ 11778 20997
= 20998 1
+ 5 20065
+ 17 20997
= 21001 25
spec 56 5668 2137
refl 21000
law 21004
subst 21002 20065 5668 21003 21005
+ 1 20997
= 20998 21007
refl 20996
law 21009
subst 21008 247 5 19403 21010
subst 20999 21000 20901 21006 21011
spec 19410 5668 19416
subst 20995 20996 20901 21012 21013
refl 20946
law 21015
subst 20994 20944 20901 21014 21016
subst 20950 20951 20907 20992 21017
spec 20883 20901 20884
subst 20905 20946 20907 21018 21019
subst 20905 20907 20754 20943 21020
* 2802 2691
* 2804 20591
= 21023 19489
= 20591 1
* 2804 5
* 7977 17
= 21027 1
+ 247 163
+ 11778 161
= 21030 1
+ 5 163
+ 17 161
= 21033 25
refl 21032
law 21035
subst 21034 163 5668 5977 21036
+ 1 161
= 21030 21038
refl 21029
law 21040
subst 21039 247 5 19403 21041
subst 21031 21032 20901 21037 21042
spec 19509 5 19510
subst 21028 21029 20901 21043 21044
= 20591 5571
refl 2691
law 21047
subst 21046 279 2804 8806 21048
subst 21025 21026 20901 21045 21049
refl 21022
law 21051
subst 21024 2691 20901 21050 21052
* 1 20591
= 20742 21054
refl 20736
law 21056
subst 21055 183 2802 2841 21057
subst 20744 21022 20902 21053 21058
subst 20744 20902 20754 21021 21059
subst 20744 20754 20745 20900 21060
subst 20744 20745 10875 20751 21061
subst 20743 20736 10875 21062 21057
* 10958 1
= 21064 20617
= 1 20739
= 20739 1
* 657 279
* 21068 10875
* 664 706
* 21070 10958
* 1 10958
= 21071 21072
spec 3743 279 3744
refl 21069
law 21075
subst 21073 21068 10875 21074 21076
= 1 21071
* 21070 1
* 664 716
= 21079 21080
spec 12270 279 12271
spec 21081 10875 21082
subst 21078 21069 20737 21083 21076
subst 21067 21069 20560 21077 21084
refl 20737
law 21086
subst 21066 20737 20560 21085 21087
refl 20561
law 21089
subst 21065 20560 20737 21088 21090
subst 20741 10875 20736 21063 21091
* 20591 1
* 14387 21093
* 20742 2434
= 21094 21095
* 14406 59
* 713 2317
= 21097 21098
all 21099
* 10681 59
* 951 70
= 21101 21102
all 21103
all 21104
spec 515 183 2137
spec 21105 657 21106
spec 21100 2691 21107
spec 21096 20600 21108
subst 20735 20738 20561 21092 21109
refl 20621
law 21111
subst 20734 20621 20561 21110 21112
refl 20615
law 21114
subst 20733 20561 20621 21113 21115
subst 20620 20623 20606 20731 21116
+ 20612 1
= 20613 21118
refl 20611
law 21120
subst 21119 20559 20562 2137 21121
subst 20614 20615 20606 21117 21122
+ 20593 1
* 10959 21124
+ 20612 20709
= 21125 21126
* 11014 8
+ 20582 20715
= 21128 21129
all 21130
spec 74 10876 2137
spec 21131 20601 21132
spec 21127 1 21133
subst 20609 20611 20606 21123 21134
mp 20607 20608 21135
intro 21136
mp 20599 20603 21137
intro 21138
mp 20590 2137 21139
intro 21140
gen 21141
mp 20565 20581 21142
intro 21143
dne 21144
mp 20558 2137 21145
intro 21146
gen 21147
mp 20460 20549 21148
intro 21149
dne 21150
mp 20457 2137 21151
intro 21152
gen 21153
mp 538 2137 21154
intro 21155
dne 21156
intro 21157
intro 21158
intro 21159
intro 21160
gen 21161
gen 21162
gen 21163
gen 21164
mp 561 20447 21165
intro 21166
* 1864 69
= 21168 1
* 127 83
* 127 69
* 142 21171
= 21172 1
* 127 18949
* 161 163
= 1 21175
spec 5983 70 5989
refl 511
law 21178
subst 21176 511 21174 21177 21179
= 21172 1162
= 21171 1
* 17 163
= 1 21183
= 21183 1
= 21183 70
refl 18949
law 21187
subst 21186 70 5571 5577 21188
subst 21185 20390 20257 20411 21189
subst 21184 18949 20257 21190 21188
* 17 64
= 20783 1
* 1 69
= 20792 59
refl 21194
law 21196
subst 21195 69 5895 12370 21197
* 5571 5
spec 6100 5 6101
* 70 5
= 20800 5571
refl 21201
law 21203
subst 21202 70 5571 5577 21204
= 1 20800
spec 5967 5 6111
subst 21206 21201 21192 21207 21204
subst 21193 21201 21199 21205 21208
subst 21193 21199 21194 21200 21209
subst 21193 21194 20257 21198 21210
= 21171 453
refl 83
law 21213
subst 21212 59 64 19999 21214
subst 21182 21192 20257 21211 21215
subst 21182 20257 18949 21191 21216
refl 21170
law 21218
subst 21181 83 18949 21217 21219
subst 21173 21174 511 21180 21220
spec 19325 59 19326
subst 21169 21170 511 21221 21222
gen 21223
gen 21224
gen 21225
gen 21226
mp 516 21167 21227
intro 21228
* 17 19909
s 21230
= 7196 21231
imp 21232 89
all 21233
imp 21234 89
s 59
* 6 21236
= 21237 502
spec 21233 21236 2137
s 64
* 208 21240
* 1 1
* 1 21242
s 21243
= 21241 21244
* 6 5
s 21246
* 14866 21247
= 21248 1
+ 21242 21243
+ 21242 21250
+ 21242 21251
+ 1 21252
+ 1 21253
+ 1 21254
+ 51 21255
+ 51 21256
* 208 208
* 208 21258
s 21259
* 6 6
* 6 21261
s 21262
= 1 21263
= 21263 1
+ 21256 51
+ 500 501
+ 500 21267
+ 500 21268
+ 5 21269
+ 5 21270
+ 5 21271
+ 51 21272
+ 21273 51
= 21274 1
+ 21255 51
+ 51 21276
+ 21272 51
+ 51 21278
= 21279 246
= 21278 1
+ 51 21254
+ 1 21282
spec 19445 21254 19447
+ 21254 51
+ 1 21285
+ 21271 51
+ 5 21287
= 21288 8
= 21287 1
+ 51 21253
+ 1 21291
spec 19445 21253 19447
+ 21253 51
+ 1 21294
+ 21270 51
+ 5 21296
= 21297 8
= 21296 1
+ 51 21252
+ 1 21300
spec 19445 21252 19447
+ 21252 51
+ 1 21303
+ 21269 51
+ 5 21305
= 21306 8
= 21305 1
+ 51 21251
+ 21242 21309
+ 500 246
+ 500 1
+ 51 21312
= 21311 21313
+ 19909 8
+ 19909 1
+ 5 21316
= 21315 21317
all 21318
spec 34 21242 2137
spec 21319 51 21320
spec 21314 21251 21321
+ 21251 51
+ 21242 21323
+ 21268 51
+ 500 21325
= 21326 21312
= 21325 1
+ 51 21250
+ 21242 21329
spec 21314 21250 21321
+ 21250 51
+ 21242 21332
+ 21267 51
+ 500 21334
= 21335 21312
= 21334 1
+ 51 21243
+ 21242 21338
spec 21314 21243 21321
+ 21243 51
+ 21242 21341
+ 501 51
+ 500 21343
= 21344 21312
+ 501 1
+ 1 501
= 21346 21347
spec 15 21243 2137
spec 21348 51 21349
refl 21342
law 21351
subst 21345 21341 21338 21350 21352
+ 21267 1
+ 500 21346
= 21354 21355
+ 19909 5
+ 21357 1
= 21358 21315
all 21359
spec 23 21242 2137
spec 21360 21243 21361
spec 21356 51 21362
subst 21337 21342 21339 21353 21363
subst 21337 21339 21329 21340 21364
refl 21333
law 21366
subst 21336 21332 21329 21365 21367
+ 21268 1
+ 500 21354
= 21369 21370
spec 21360 21250 21361
spec 21371 51 21372
subst 21328 21333 21330 21368 21373
subst 21328 21330 21309 21331 21374
refl 21324
law 21376
subst 21327 21323 21309 21375 21377
+ 21269 1
+ 500 21369
= 21379 21380
spec 21360 21251 21361
spec 21381 51 21382
subst 21308 21324 21310 21378 21383
subst 21308 21310 21300 21322 21384
refl 21304
law 21386
subst 21307 21303 21300 21385 21387
+ 21270 1
+ 5 21379
= 21389 21390
spec 22 21252 18028
spec 21391 51 21392
subst 21299 21304 21301 21388 21393
subst 21299 21301 21291 21302 21394
refl 21295
law 21396
subst 21298 21294 21291 21395 21397
+ 21271 1
+ 5 21389
= 21399 21400
spec 22 21253 18028
spec 21401 51 21402
subst 21290 21295 21292 21398 21403
subst 21290 21292 21282 21293 21404
refl 21286
law 21406
subst 21289 21285 21282 21405 21407
+ 21272 1
+ 5 21399
= 21409 21410
spec 22 21254 18028
spec 21411 51 21412
subst 21281 21286 21283 21408 21413
subst 21281 21283 21256 21284 21414
refl 21277
law 21416
subst 21280 21276 21256 21415 21417
+ 21273 1
+ 51 21409
= 21419 21420
spec 2811 21255 2812
spec 21421 51 21422
subst 21275 21277 21257 21418 21423
s 21256
= 1 21274
+ 21256 0
s 21427
+ 21273 0
s 21429
= 21430 208
add0 21256
law 21432
refl 21428
law 21434
subst 21431 21427 21256 21433 21435
addS 21256 0
law 21437
subst 21275 21428 21425 21436 21438
refl 21266
law 21440
subst 21426 21266 21425 21439 21441
= 21263 208
= 21262 1
+ 1 21242
+ 1 21445
+ 51 21446
* 246 21447
+ 5 500
+ 5 21449
+ 51 21450
* 2807 21451
= 21452 1
+ 1 21251
+ 21447 21454
+ 5 21268
+ 21451 21456
= 21457 1
+ 21446 21454
+ 51 21459
+ 21450 21456
+ 51 21461
= 21462 246
= 21461 1
+ 21445 21454
+ 1 21465
+ 21449 21456
+ 5 21467
= 21468 8
= 21467 1
+ 21242 21454
+ 1 21471
+ 500 21456
+ 5 21473
= 21474 8
+ 500 8
+ 5 21312
= 21476 21477
spec 21319 1 21320
spec 21478 21251 21479
refl 21472
law 21481
subst 21475 21471 21253 21480 21482
+ 21449 1
= 21484 21477
spec 22 21242 18028
spec 21485 21454 21486
subst 21470 21472 21254 21483 21487
refl 21466
law 21489
subst 21469 21465 21254 21488 21490
+ 21450 1
+ 5 21484
= 21492 21493
spec 22 21445 18028
spec 21494 21454 21495
subst 21464 21466 21255 21491 21496
refl 21460
law 21498
subst 21463 21459 21255 21497 21499
+ 21451 1
+ 51 21492
= 21501 21502
spec 2811 21446 2812
spec 21503 21454 21504
subst 21458 21460 21256 21500 21505
* 51 21447
* 1 21447
+ 21507 21508
* 51 21451
* 5 21451
+ 21510 21511
= 21512 1
+ 21447 21508
+ 21451 21511
= 21515 21501
= 21511 1
* 1 21446
+ 52 21518
* 5 21450
+ 18078 21520
= 21521 1
+ 1 21518
+ 5 21520
= 21524 8
= 21520 1
* 1 21445
+ 21242 21527
* 5 21449
+ 500 21529
= 21530 21312
* 5 8
+ 500 59
= 21532 21533
spec 73 1 18131
spec 21534 21242 21535
refl 21528
law 21537
subst 21531 21527 21250 21536 21538
spec 21534 21445 21535
subst 21526 21528 21251 21539 21540
refl 21523
law 21542
subst 21525 21518 21251 21541 21543
+ 1 21520
= 21521 21545
refl 21519
law 21547
subst 21546 52 1 18139 21548
subst 21522 21523 21454 21544 21549
spec 18146 21446 18147
subst 21517 21519 21454 21550 21551
refl 21514
law 21553
subst 21516 21508 21454 21552 21554
+ 1 21511
= 21512 21556
= 21510 1
* 51 21446
+ 20062 21559
* 51 21450
+ 20062 21561
= 21562 1
+ 51 21559
+ 51 21561
= 21565 246
= 21561 1
* 51 21445
+ 55 21568
* 51 21449
+ 247 21570
= 21571 1
+ 1 21568
+ 5 21570
= 21574 8
= 21570 1
* 51 21242
+ 55 21577
* 51 500
+ 247 21579
= 21580 1
+ 1 21577
+ 5 21579
= 21583 8
spec 56 21242 2137
refl 21582
law 21586
subst 21584 21577 21242 21585 21587
+ 1 21579
= 21580 21589
refl 21578
law 21591
subst 21590 55 1 18578 21592
subst 21581 21582 21445 21588 21593
spec 19414 1 19415
spec 19413 21242 21595
subst 21576 21578 21445 21594 21596
refl 21573
law 21598
subst 21575 21568 21445 21597 21599
+ 1 21570
= 21571 21601
refl 21569
law 21603
subst 21602 55 1 18578 21604
subst 21572 21573 21446 21600 21605
spec 19413 21445 21595
subst 21567 21569 21446 21606 21607
refl 21564
law 21609
subst 21566 21559 21446 21608 21610
+ 1 21561
= 21562 21612
refl 21560
law 21614
subst 21613 20062 51 20077 21615
subst 21563 21564 21447 21611 21616
spec 20084 21446 20085
subst 21558 21560 21447 21617 21618
refl 21509
law 21620
subst 21557 21507 21447 21619 21621
subst 21513 21514 21455 21555 21622
spec 18240 1 18241
spec 18239 21447 21624
subst 21453 21509 21455 21623 21625
subst 21453 21455 21256 21506 21626
* 246 21258
* 2807 21261
= 21629 18237
= 21261 1
* 246 246
* 2807 2807
= 21633 1
+ 246 21445
spec 2810 21445 20515
* 1 246
+ 20082 21637
* 51 2807
* 5 2807
+ 21639 21640
= 21641 1
+ 246 21637
+ 2807 21640
= 21644 2808
= 21640 1
+ 52 21242
+ 18078 500
+ 1 500
= 21648 21649
refl 21647
law 21651
subst 21650 52 1 18139 21652
spec 18146 1 18147
subst 21646 21647 21445 21653 21654
refl 21643
law 21656
subst 21645 21637 21445 21655 21657
+ 1 21640
= 21641 21659
= 21639 1
+ 20062 247
= 21662 1
+ 51 55
+ 51 247
= 21665 246
refl 21664
law 21667
subst 21666 55 1 18578 21668
+ 1 247
= 21662 21670
refl 20083
law 21672
subst 21671 20062 51 20077 21673
subst 21663 21664 246 21669 21674
spec 20084 1 20085
subst 21661 20083 246 21675 21676
refl 21638
law 21678
subst 21660 20082 246 21677 21679
subst 21642 21643 21635 21658 21680
spec 18239 246 21624
subst 21634 21638 21635 21681 21682
subst 21634 21635 21447 21636 21683
* 246 208
* 2807 6
= 21686 18237
refl 21685
law 21688
subst 21687 208 246 20538 21689
* 1 6
= 21261 21691
refl 21258
law 21693
subst 21692 208 246 20538 21694
subst 21631 21685 21632 21690 21695
subst 21631 21632 21447 21684 21696
refl 21628
law 21698
subst 21630 21258 21447 21697 21699
* 1 21261
= 21262 21701
refl 21259
law 21703
subst 21702 208 246 20538 21704
subst 21444 21628 21448 21700 21705
subst 21444 21448 21256 21627 21706
refl 21260
law 21708
subst 21443 21259 21256 21707 21709
subst 21265 21425 21266 21442 21710
subst 21265 21266 21257 21424 21711
subst 21264 21260 21257 21712 21709
+ 51 246
+ 51 21445
* 21714 21715
+ 51 2807
+ 51 21449
* 21717 21718
= 21719 1
+ 1 21454
+ 51 21721
+ 21715 21722
+ 5 21456
+ 51 21724
+ 21718 21725
= 21726 1
+ 21445 21722
+ 51 21728
+ 21449 21725
+ 51 21730
= 21731 246
= 21730 1
+ 21242 21722
+ 1 21734
+ 500 21725
+ 5 21736
= 21737 8
= 21736 1
+ 21242 21721
+ 51 21740
+ 500 21724
+ 51 21742
= 21743 246
= 21742 1
spec 21478 21454 21479
subst 21745 21472 21254 21483 21746
refl 21741
law 21748
subst 21744 21740 21254 21747 21749
spec 21314 21721 21321
subst 21739 21741 21282 21750 21751
refl 21735
law 21753
subst 21738 21734 21282 21752 21754
spec 21485 21722 21486
subst 21733 21735 21283 21755 21756
subst 21733 21283 21256 21284 21757
refl 21729
law 21759
subst 21732 21728 21256 21758 21760
+ 21718 1
+ 51 21484
= 21762 21763
spec 2811 21445 2812
spec 21764 21722 21765
subst 21727 21729 21257 21761 21766
* 51 21715
* 246 21715
+ 21768 21769
* 51 21718
* 2807 21718
+ 21771 21772
= 21773 1
+ 21715 21769
+ 21718 21772
= 21776 21762
= 21772 1
+ 1 21250
+ 21715 21779
+ 5 21267
+ 21718 21781
= 21782 1
+ 21445 21779
+ 51 21784
+ 21449 21781
+ 51 21786
= 21787 246
= 21786 1
+ 21242 21779
+ 1 21790
+ 500 21781
+ 5 21792
= 21793 8
spec 21478 21250 21479
refl 21791
law 21796
subst 21794 21790 21454 21795 21797
spec 21485 21779 21486
subst 21789 21791 21721 21798 21799
refl 21785
law 21801
subst 21788 21784 21721 21800 21802
spec 21764 21779 21765
subst 21783 21785 21722 21803 21804
* 1 21715
+ 21768 21806
* 5 21718
+ 21771 21808
= 21809 1
+ 21715 21806
+ 21718 21808
= 21812 21762
= 21808 1
+ 52 21527
+ 18078 21529
= 21816 1
+ 1 21527
+ 5 21529
= 21819 8
refl 21818
law 21821
subst 21820 21527 21250 21536 21822
+ 1 21529
= 21816 21824
refl 21815
law 21826
subst 21825 52 1 18139 21827
subst 21817 21818 21779 21823 21828
spec 18146 21445 18147
subst 21814 21815 21779 21829 21830
refl 21811
law 21832
subst 21813 21806 21779 21831 21833
+ 1 21808
= 21809 21835
= 21771 1
+ 20062 21568
+ 20062 21570
= 21839 1
+ 51 21568
+ 51 21570
= 21842 246
refl 21841
law 21844
subst 21843 21568 21445 21597 21845
= 21839 21601
refl 21838
law 21848
subst 21847 20062 51 20077 21849
subst 21840 21841 21715 21846 21850
spec 20084 21445 20085
subst 21837 21838 21715 21851 21852
refl 21807
law 21854
subst 21836 21768 21715 21853 21855
subst 21810 21811 21780 21834 21856
spec 18239 21715 21624
subst 21778 21807 21780 21857 21858
subst 21778 21780 21722 21805 21859
refl 21775
law 21861
subst 21777 21769 21722 21860 21862
+ 1 21772
= 21773 21864
refl 21770
law 21866
subst 21865 21768 21715 21853 21867
subst 21774 21775 21723 21863 21868
* 21717 1
+ 55 18237
= 21870 21871
spec 18240 246 18241
spec 21872 21715 21873
subst 21720 21770 21723 21869 21874
subst 21720 21723 21257 21767 21875
* 208 1
s 21877
* 21714 21878
* 21717 21247
= 21880 21870
= 21247 1
+ 21445 51
+ 21449 51
= 21884 1
+ 51 21242
+ 1 21886
spec 19445 21242 19447
+ 21242 51
+ 1 21889
+ 500 51
+ 5 21891
= 21892 8
= 21312 21649
spec 15 21242 2137
spec 21894 51 21895
refl 21890
law 21897
subst 21893 21889 21886 21896 21898
spec 21485 51 21486
subst 21885 21890 21887 21899 21900
subst 21885 21887 21715 21888 21901
s 21445
= 1 21884
+ 21445 0
s 21905
+ 21449 0
s 21907
= 21908 208
add0 21445
law 21910
refl 21906
law 21912
subst 21909 21905 21445 21911 21913
addS 21445 0
law 21915
subst 21885 21906 21903 21914 21916
refl 21883
law 21918
subst 21904 21883 21903 21917 21919
= 21247 208
= 21246 1
* 246 1
* 2807 5
= 21924 1
+ 55 21242
+ 247 500
= 21927 21649
refl 21926
law 21929
subst 21928 55 1 18578 21930
spec 18239 1 21624
subst 21925 21926 21445 21931 21932
= 21246 64
refl 21877
law 21935
subst 21934 208 246 20538 21936
subst 21922 21923 21445 21933 21937
refl 21878
law 21939
subst 21921 21877 21445 21938 21940
subst 21882 21903 21883 21920 21941
subst 21882 21883 21715 21902 21942
refl 21879
law 21944
subst 21881 21878 21715 21943 21945
* 1 21247
= 21248 21947
s 208
= 14866 1
+ 246 51
+ 2807 51
= 21952 1
+ 51 20519
+ 51 20493
= 21955 246
refl 21954
law 21957
subst 21956 20519 246 20521 21958
spec 2810 51 20515
subst 21953 21954 21714 21959 21960
s 246
= 1 21952
+ 246 0
s 21964
+ 2807 0
s 21966
= 21967 208
add0 246
law 21969
refl 21965
law 21971
subst 21968 21964 246 21970 21972
addS 246 0
law 21974
subst 21953 21965 21962 21973 21975
refl 21951
law 21977
subst 21963 21951 21962 21976 21978
= 14866 208
refl 21949
law 21981
subst 21980 208 246 20538 21982
subst 21950 21962 21951 21979 21983
subst 21950 21951 21714 21961 21984
* 21949 21878
refl 21986
law 21987
subst 21948 21949 21714 21985 21988
subst 21249 21879 21716 21946 21989
subst 21249 21716 21257 21876 21990
subst 21249 21257 21260 21713 21991
subst 21245 208 5 7600 21992
mp 21238 21239 21993
intro 21994
mp 21235 2137 21995
intro 21996
gen 21997
mp 211 7593 21998
intro 21999
dne 22000
intro 22001
gen 22002
mp 508 21229 22003
intro 22004
spec 213 1 2137
mp 207 22006 7456
intro 22007
gen 22008
mp 499 22005 22009
intro 22010
= 8 279
imp 22012 89
all 22013
imp 22014 89
imp 22015 483
imp 444 22016
all 22017
imp 22018 487
imp 22019 89
imp 22020 89
imp 444 22021
imp 22022 89
imp 22023 89
all 22024
imp 22025 89
imp 495 22026
all 22027
imp 1090 483
imp 444 22029
all 22030
imp 22031 215
imp 22032 89
imp 22033 89
imp 444 22034
imp 22035 89
imp 22036 89
all 22037
imp 22038 89
ind 495
= 59 183
imp 22041 89
all 22042
imp 22043 89
imp 1090 22044
imp 444 22045
all 22046
imp 117 89
imp 22047 22048
imp 22049 89
imp 22050 89
imp 359 22051
imp 22052 89
spec 22037 208 2137
mp 359 2137 20462
= 246 0
imp 22056 89
all 22057
imp 22058 89
spec 196 0 2137
spec 7120 1 7121
spec 7119 0 22061
mp 444 22062 2137
mp 1090 22063 2137
mp 22059 22060 22064
intro 22065
dne 22066
intro 22067
intro 22068
gen 22069
mp 22047 2137 22070
mp 117 22071 16715
intro 22072
mp 22050 22055 22073
intro 22074
mp 22053 22054 22075
intro 22076
mp 22039 22040 22077
= 8 706
imp 22079 89
all 22080
imp 22081 89
imp 22082 483
imp 444 22083
all 22084
imp 780 89
imp 22085 22086
imp 22087 89
imp 22088 89
imp 444 22089
imp 22090 89
imp 22091 89
all 22092
imp 22093 89
* 5 183
= 246 22095
imp 22096 89
all 22097
imp 22098 89
* 17 279
= 59 22100
imp 22101 89
all 22102
imp 22103 89
imp 22015 22104
imp 444 22105
all 22106
= 128 22095
imp 22108 89
all 22109
imp 22110 89
imp 22111 89
imp 22107 22112
imp 22113 89
imp 22114 89
imp 22099 22115
imp 22116 89
spec 22092 21691 2137
spec 451 1 2137
spec 450 6 22119
mp 444 22120 2137
spec 359 5 2137
mp 7476 22121 22122
mp 22099 2137 22123
= 1 183
imp 22125 89
= 70 163
imp 22127 89
all 22128
imp 22129 89
imp 2150 22130
spec 463 5 5359
spec 22131 183 22132
imp 524 576
imp 444 22134
spec 22135 1 2137
mp 444 22136 2137
spec 466 17 6316
spec 224 183 17433
mp 22015 22139 2137
mp 22126 22140 2137
mp 387 22138 22141
mp 479 22137 22142
mp 483 22133 22143
mp 22104 2137 22144
intro 22145
= 64 22095
spec 22102 5 2137
= 5571 22100
subst 4492 1 183 2137 4496
* 1 279
= 388 22151
spec 66 183 2137
spec 22152 5 22153
subst 22149 183 1 22150 22154
mp 22147 22148 22155
intro 22156
mp 22104 2137 22157
intro 22158
mp 22126 22146 22159
intro 22160
dne 22161
intro 22162
intro 22163
gen 22164
mp 22107 2137 22165
= 8 22095
imp 22167 89
all 22168
imp 22169 89
spec 5286 1 5287
spec 17580 21691 22171
mp 136 22172 2137
spec 474 1 2137
spec 473 6 22174
mp 7476 22175 22122
mp 22170 22173 22176
mp 22111 22166 22177
intro 22178
mp 22114 22124 22179
intro 22180
mp 22117 22118 22181
intro 22182
intro 22183
mp 136 2137 2137
intro 22185
intro 22186
mp 488 2137 22187
intro 22188
dne 22189
mp 136 22184 22190
intro 22191
mp 486 2137 2137
intro 22193
intro 22194
mp 488 2137 22195
intro 22196
dne 22197
mp 486 22192 22198
intro 22199
mp 489 2137 2137
intro 22201
intro 22202
mp 491 2137 22203
intro 22204
dne 22205
mp 489 22200 22206
intro 22207
mp 491 2137 16014
intro 22209
dne 22210
mp 444 22208 22211
intro 22212
mp 492 22213 2137
mp 22094 2137 22214
intro 22215
gen 22216
mp 494 2137 22217
intro 22218
dne 22219
intro 22220
gen 22221
mp 22028 22078 22222
gen 22223
mp 497 22011 22224
intro 22225
+ 4578 1
= 22227 69
imp 22228 89
all 22229
imp 22230 89
= 25 4578
imp 22232 89
all 22233
imp 22234 89
= 128 4038
imp 22236 89
all 22237
imp 22238 89
+ 4038 1
= 22240 5
imp 22241 89
all 22242
imp 22243 89
imp 22244 136
imp 22239 22245
spec 17581 18078 17582
spec 22246 59 22247
= 5 18078
spec 17436 18078 17437
= 1 4578
refl 18078
law 22252
subst 22251 18078 5 18103 22253
mp 22249 22250 22254
mp 22235 22248 22255
= 22240 163
imp 22257 89
all 22258
imp 22259 89
imp 444 22260
imp 6208 22261
= 162 1160
imp 22263 89
all 22264
imp 22265 89
imp 123 22266
imp 17628 22267
all 22268
= 6699 163
imp 22270 89
all 22271
imp 22272 89
imp 123 22273
imp 7163 22274
all 22275
all 22276
spec 172 5 2137
spec 22277 5 22278
spec 22269 51 22279
spec 22262 1 22280
mp 6204 22281 6222
mp 444 22282 2137
mp 22231 22256 22283
intro 22284
gen 22285
gen 22286
mp 475 22226 22287
intro 22288
+ 2817 1
= 22290 20493
imp 22291 89
all 22292
imp 22293 89
= 2768 18
imp 22295 89
all 22296
imp 22297 89
imp 22298 17578
all 22299
spec 181 5 2137
spec 22300 1 22301
spec 179 51 22302
= 184 20493
imp 22304 89
all 22305
imp 22306 89
= 22290 183
imp 22308 89
all 22309
imp 22310 89
+ 2822 1
= 22312 279
imp 22313 89
all 22314
imp 22315 89
= 22312 5
imp 22317 89
all 22318
imp 22319 89
imp 6331 22320
imp 22316 22321
+ 7982 1
= 22323 17
imp 22324 89
all 22325
imp 22326 89
= 22323 5
imp 22328 89
all 22329
imp 22330 89
imp 123 22331
imp 22327 22332
all 22333
spec 140 20493 2137
spec 22334 6 22335
spec 22322 20519 22336
= 20493 6
imp 20496 22320
spec 125 20493 2137
spec 22339 6 22340
refl 6
law 22342
subst 22125 6 2807 20508 22343
subst 20496 2807 6 22344 20494
mp 22338 22341 22345
mp 22311 22337 22346
= 7 20493
imp 22348 89
all 22349
imp 22350 89
imp 201 6331
imp 7180 22352
spec 16110 208 16111
spec 22353 20519 22354
mp 188 22355 2137
= 208 20519
imp 20518 201
spec 125 208 2137
spec 22358 20519 22359
subst 20522 20519 246 20521 20536
subst 20518 246 20519 22361 20538
mp 22357 22360 22362
mp 22351 22356 22363
mp 22307 22347 22364
mp 22294 22303 22365
intro 22366
gen 22367
gen 22368
mp 468 22289 22369
intro 22370
= 1162 509
imp 22372 89
all 22373
imp 22374 89
* 127 64
= 22376 69
spec 22373 64 2137
* 142 5895
= 22379 1
* 453 5
* 1160 17
= 22382 5571
refl 22381
law 22384
subst 22383 453 17 2137 22385
= 1 22382
spec 6083 5 6084
subst 22387 22381 22376 22388 22385
subst 22380 22381 69 22386 22389
mp 22377 22378 22390
intro 22391
mp 22375 2137 22392
intro 22393
gen 22394
mp 456 2137 22395
intro 22396
dne 22397
intro 22398
gen 22399
gen 22400
gen 22401
mp 465 22371 22402
intro 22403
+ 20062 1
= 22405 69
imp 22406 89
all 22407
imp 22408 89
= 246 20062
imp 22410 89
all 22411
imp 22412 89
= 22405 5
imp 22414 89
all 22415
imp 22416 89
imp 22417 444
imp 22413 22418
spec 7120 20062 7121
spec 22419 59 22420
= 51 20062
= 51 1
imp 22423 444
spec 125 51 2137
spec 22424 20062 22425
= 1 20062
refl 20062
law 22428
subst 22427 20062 51 20077 22429
mp 22422 22426 22430
mp 22413 22421 22431
= 22405 163
imp 22433 89
all 22434
imp 22435 89
imp 444 22436
imp 638 22437
= 17639 1160
imp 22439 89
all 22440
imp 22441 89
imp 123 22442
imp 520 22443
all 22444
spec 17654 5 17655
spec 22445 51 22446
spec 22438 1 22447
mp 440 22448 2137
mp 444 22449 2137
mp 22409 22432 22450
intro 22451
intro 22452
gen 22453
gen 22454
mp 452 22404 22455
intro 22456
imp 416 89
all 22458
= 16733 17
imp 22460 89
all 22461
imp 22462 89
imp 22463 89
imp 761 22464
imp 22465 89
imp 22466 89
all 22467
imp 22468 89
* 208 5
spec 400 22470 2137
spec 22469 17 22471
imp 769 89
all 22473
imp 22474 89
spec 22473 1 2137
imp 16740 769
* 541 1
+ 22478 5
= 22479 657
imp 22480 89
all 22481
imp 22482 89
imp 22483 89
imp 15729 22484
imp 22485 89
imp 22486 16080
all 22487
= 409 664
imp 22489 89
all 22490
imp 22491 89
imp 22492 89
imp 407 22493
imp 22494 89
= 664 418
imp 22496 89
all 22497
imp 22498 89
imp 22499 89
imp 407 22500
imp 22501 89
imp 22495 22502
all 22503
all 22504
spec 429 127 2137
spec 22505 17 22506
spec 22488 5 22507
spec 22477 1 22508
mp 416 22509 2137
mp 425 22476 22510
intro 22511
mp 22475 2137 22512
intro 22513
gen 22514
mp 22459 22472 22515
intro 22516
dne 22517
gen 22518
gen 22519
gen 22520
mp 436 22457 22521
intro 22522
mp 415 2137 16867
intro 22524
dne 22525
mp 407 2137 22526
mp 413 2137 2137
intro 22528
intro 22529
mp 415 2137 22530
intro 22531
dne 22532
spec 296 1 2137
= 1 16880
subst 22535 409 142 2137 16888
subst 2600 409 418 16889 22536
mp 419 22534 22537
intro 22538
mp 298 2137 22539
intro 22540
gen 22541
mp 412 22533 22542
intro 22543
dne 22544
mp 422 22527 22545
intro 22546
intro 22547
gen 22548
gen 22549
gen 22550
gen 22551
mp 430 22523 22552
intro 22553
= 389 183
imp 22555 89
all 22556
imp 22557 89
imp 22558 89
imp 387 22559
imp 22560 89
imp 22561 89
all 22562
imp 22563 89
imp 399 22564
all 22565
= 7605 0
imp 22567 89
all 22568
imp 22569 89
imp 22570 89
imp 7604 22571
imp 22572 89
imp 22573 89
all 22574
imp 22575 89
ind 399
+ 58 0
= 22578 0
imp 22579 89
all 22580
imp 22581 89
imp 22582 89
imp 359 22583
imp 22584 89
spec 22574 0 2137
* 208 0
+ 22587 0
= 22588 0
spec 22580 0 2137
* 6 0
+ 22591 0
= 22592 1
mul0 208
law 22594
add0 22587
law 22596
subst 22593 22587 0 22595 22597
mp 22589 22590 22598
intro 22599
mp 22582 22055 22600
intro 22601
mp 22585 22586 22602
intro 22603
mp 22576 22577 22604
+ 716 5
= 22606 279
imp 22607 89
all 22608
imp 22609 89
imp 22610 89
imp 6315 22611
imp 22612 89
imp 22613 89
all 22614
imp 22615 89
mp 393 2137 2137
intro 22617
intro 22618
mp 395 2137 22619
intro 22620
dne 22621
+ 16918 5
= 22623 706
imp 22624 89
all 22625
imp 22626 89
imp 22627 89
imp 7631 22628
imp 22629 89
imp 22630 89
all 22631
imp 22632 89
= 6 279
imp 22634 89
+ 11145 1
= 22636 706
imp 22637 89
all 22638
imp 22639 89
+ 716 183
= 22641 279
imp 22642 89
all 22643
imp 22644 89
imp 22645 89
imp 22640 22646
imp 22647 89
spec 22631 6 2137
imp 20492 89
= 281 5
imp 22651 89
all 22652
imp 22653 89
imp 22650 22654
imp 6331 22655
spec 225 6 2137
spec 22656 279 22657
mp 16048 22658 2137
mp 22635 22659 2137
mp 22640 2137 22660
+ 388 6
= 22662 183
spec 22643 1 2137
+ 713 183
= 22665 1
s 389
s 16910
= 22668 208
refl 22667
law 22670
subst 22669 389 17 2137 22671
addS 388 5
law 22673
subst 22666 22667 183 22672 22674
mp 22663 22664 22675
intro 22676
mp 22645 22661 22677
intro 22678
mp 22648 22649 22679
intro 22680
mp 22633 2137 22681
intro 22682
+ 716 0
= 22684 279
imp 22685 89
all 22686
imp 22687 89
imp 22688 89
imp 7111 22689
imp 22690 89
spec 22631 0 2137
spec 359 127 2137
mp 7111 2137 22693
* 279 208
+ 22695 0
= 22696 183
spec 22686 208 2137
+ 17327 0
= 22699 1
+ 388 279
= 17172 1
+ 64 1
+ 64 183
= 22703 22704
= 1 706
subst 22125 6 279 2137 22343
refl 279
law 22708
subst 22706 279 6 22707 22709
+ 58 6
refl 22711
law 22712
subst 22705 6 279 22710 22713
subst 22702 22662 183 22675 22714
mulS 279 1
law 22716
add0 22695
law 22718
subst 22700 22695 22701 22717 22719
subst 22700 22701 183 22715 22720
mp 22697 22698 22721
intro 22722
mp 22688 22694 22723
intro 22724
mp 22691 22692 22725
intro 22726
mp 22633 2137 22727
intro 22728
mp 22635 22683 22729
intro 22730
dne 22731
mp 22633 2137 22732
intro 22733
gen 22734
mp 392 22622 22735
intro 22736
dne 22737
intro 22738
mp 395 2137 17064
intro 22740
dne 22741
mp 387 22739 22742
mp 22616 2137 22743
intro 22744
gen 22745
mp 398 2137 22746
intro 22747
dne 22748
intro 22749
gen 22750
mp 22566 22605 22751
gen 22752
mp 401 22554 22753
intro 22754
s 262
s 22756
= 22757 254
imp 22758 89
all 22759
imp 22760 89
imp 22761 89
imp 252 22762
imp 22763 89
= 22757 271
imp 22765 89
all 22766
imp 22767 89
imp 22768 89
imp 269 22769
imp 22770 89
= 22757 294
imp 22772 89
all 22773
imp 22774 89
imp 22775 89
imp 291 22776
imp 22777 89
= 22757 309
imp 22779 89
all 22780
imp 22781 89
imp 22782 89
imp 307 22783
imp 22784 89
= 22757 327
imp 22786 89
all 22787
imp 22788 89
imp 22789 89
imp 325 22790
imp 22791 89
imp 22785 22792
imp 22778 22793
imp 364 22794
all 22795
all 22796
all 22797
imp 22771 89
imp 22798 22799
imp 22800 89
imp 22801 89
imp 22771 22802
imp 22803 89
imp 22804 89
imp 22764 22805
imp 22806 89
imp 22807 89
all 22808
imp 22809 89
spec 381 22757 2137
s 20062
= 246 22812
imp 22813 89
all 22814
imp 22815 89
* 1 22812
+ 22817 0
= 22757 22818
imp 22819 89
all 22820
imp 22821 89
imp 22822 89
imp 22816 22823
imp 22824 89
* 262 51
s 22826
= 263 22827
imp 22828 89
all 22829
imp 22830 89
* 1 22827
+ 22832 51
= 22757 22833
imp 22834 89
all 22835
imp 22836 89
imp 22837 89
imp 22831 22838
imp 22839 89
* 279 51
s 22841
= 184 22842
imp 22843 89
all 22844
imp 22845 89
* 1 22842
+ 22847 17
= 22757 22848
imp 22849 89
all 22850
imp 22851 89
imp 22852 89
imp 22846 22853
imp 22854 89
* 280 51
s 22856
= 7 22857
imp 22858 89
all 22859
imp 22860 89
* 1 22857
+ 22862 5
= 22757 22863
imp 22864 89
all 22865
imp 22866 89
imp 22867 89
imp 22861 22868
imp 22869 89
* 319 51
s 22871
= 318 22872
imp 22873 89
all 22874
imp 22875 89
* 1 22872
+ 22877 18
= 22757 22878
imp 22879 89
all 22880
imp 22881 89
imp 22882 89
imp 22876 22883
imp 22884 89
imp 22870 22885
imp 22855 22886
imp 364 22887
all 22888
all 22889
all 22890
imp 22840 89
imp 22891 22892
imp 22893 89
imp 22894 89
imp 22840 22895
imp 22896 89
imp 22897 89
imp 22825 22898
imp 22899 89
spec 22808 51 2137
+ 51 51
= 22902 22812
spec 22814 51 2137
= 1 22812
= 22812 1
= 1 22902
= 22902 1
+ 51 0
s 22909
= 22910 208
add0 51
law 22912
refl 22910
law 22914
subst 22911 22909 51 22913 22915
addS 51 0
law 22917
subst 22908 22910 262 22916 22918
refl 22902
law 22920
subst 22907 22902 262 22919 22921
= 22812 208
refl 22812
law 22924
subst 22923 20062 51 20077 22925
subst 22906 262 22902 22922 22926
subst 22905 22812 22902 22927 22925
mp 22903 22904 22928
intro 22929
mp 22816 2137 22930
* 262 22812
+ 22932 0
= 22757 22933
spec 22820 262 2137
= 22757 1
+ 51 22902
+ 51 22937
= 1 22933
= 22933 1
+ 22938 0
add0 22938
law 22942
= 22933 20524
= 22932 1
* 22902 22902
= 22946 1
+ 22902 22902
+ 22902 1
= 22949 21714
spec 2811 51 2812
spec 22950 22902 22951
* 51 22902
+ 22953 22953
= 22954 1
+ 22902 22953
= 22956 22949
= 22953 1
+ 20062 20062
= 22959 1
+ 51 20062
= 22961 246
refl 22961
law 22963
subst 22962 20062 51 20077 22964
+ 1 20062
= 22959 22966
refl 22959
law 22968
subst 22967 20062 51 20077 22969
subst 22960 22961 22902 22965 22970
spec 20084 51 20085
subst 22958 22959 22902 22971 22972
refl 22956
law 22974
subst 22957 22953 22902 22973 22975
+ 1 22953
= 22954 22977
refl 22954
law 22979
subst 22978 22953 22902 22973 22980
subst 22955 22956 22948 22976 22981
* 22902 1
+ 55 55
= 22983 22984
spec 18240 51 18241
spec 22985 22902 22986
subst 22947 22954 22948 22982 22987
subst 22947 22948 22938 22952 22988
* 22902 22812
= 22990 22983
refl 22990
law 22992
subst 22991 22812 22902 22927 22993
= 22932 22817
refl 22932
law 22996
subst 22995 262 22902 22922 22997
subst 22945 22990 22946 22994 22998
subst 22945 22946 22938 22989 22999
refl 22933
law 23001
subst 22944 22932 22938 23000 23002
subst 22940 22941 22938 22943 23003
subst 22939 22933 22938 23004 23002
+ 22937 51
= 23006 1
+ 22902 51
+ 51 23008
= 23009 246
spec 22950 51 22951
refl 23009
law 23012
subst 23010 23008 22937 23011 23013
+ 22937 1
+ 51 22949
= 23015 23016
spec 2811 22902 2812
spec 23017 51 23018
subst 23007 23009 22938 23014 23019
s 22937
= 1 23006
+ 22937 0
s 23023
= 23024 208
add0 22937
law 23026
refl 23024
law 23028
subst 23025 23023 22937 23027 23029
addS 22937 0
law 23031
subst 23007 23024 23021 23030 23032
refl 23006
law 23034
subst 23022 23006 23021 23033 23035
= 22757 208
= 22756 1
s 22902
= 1 23008
= 23008 1
+ 22902 0
s 23042
= 23043 208
add0 22902
law 23045
refl 23043
law 23047
subst 23044 23042 22902 23046 23048
addS 22902 0
law 23050
subst 23041 23043 23039 23049 23051
refl 23008
law 23053
subst 23040 23008 23039 23052 23054
= 22756 208
refl 22756
law 23057
subst 23056 262 22902 22922 23058
subst 23038 23039 23008 23055 23059
subst 23038 23008 22937 23011 23060
refl 22757
law 23062
subst 23037 22756 22937 23061 23063
subst 22936 23021 23006 23036 23064
subst 22936 23006 22938 23020 23065
subst 22936 22938 22933 23005 23066
mp 22934 22935 23067
intro 23068
mp 22822 22931 23069
intro 23070
mp 22825 2137 23071
+ 262 51
= 23073 22827
spec 22829 51 2137
= 23073 1
= 1 22827
= 22827 1
= 22827 208
= 22826 1
* 22902 51
= 23081 1
spec 22985 51 22986
subst 23082 22959 22902 22971 23083
= 22826 52
refl 22826
law 23086
subst 23085 262 22902 22922 23087
subst 23080 23081 22902 23084 23088
refl 22827
law 23090
subst 23079 22826 22902 23089 23091
subst 23078 23039 23008 23055 23092
subst 23078 23008 22937 23011 23093
subst 23077 22827 22937 23094 23091
= 23073 20519
refl 23073
law 23097
subst 23096 262 22902 22922 23098
subst 23076 23008 22937 23011 23099
subst 23076 22937 22827 23095 23100
mp 23074 23075 23101
intro 23102
mp 22831 2137 23103
* 51 22827
+ 23105 51
= 22757 23106
spec 22835 51 2137
= 1 23106
= 23106 1
= 23106 20519
= 23105 1
* 51 22937
= 23113 1
+ 20062 22953
= 23115 1
+ 51 22953
= 23117 246
refl 23117
law 23119
subst 23118 22953 22902 22973 23120
= 23115 22977
refl 23115
law 23123
subst 23122 20062 51 20077 23124
subst 23116 23117 22937 23121 23125
spec 20084 22902 20085
subst 23114 23115 22937 23126 23127
= 23105 55
refl 23105
law 23130
subst 23129 22827 22937 23094 23131
subst 23112 23113 22937 23128 23132
refl 23106
law 23134
subst 23111 23105 22937 23133 23135
subst 23110 23006 22938 23020 23136
subst 23109 23106 22938 23137 23135
subst 22936 22938 23106 23138 23066
mp 23107 23108 23139
intro 23140
mp 22837 23104 23141
intro 23142
mp 22840 2137 23143
= 281 279
imp 23145 89
all 23146
imp 23147 89
spec 196 183 2137
= 10953 51
imp 23150 89
all 23151
imp 23152 89
imp 444 11131
imp 23153 23154
spec 11144 51 11146
spec 23155 183 23156
mp 364 23157 2137
mp 7107 23158 17659
mp 23148 23149 23159
intro 23160
dne 23161
intro 23162
intro 23163
intro 23164
gen 23165
gen 23166
gen 23167
mp 22891 2137 23168
mp 22840 23169 23143
intro 23170
mp 22894 23144 23171
intro 23172
mp 22897 23072 23173
intro 23174
mp 22900 22901 23175
intro 23176
mp 22810 22811 23177
intro 23178
mp 383 22755 23179
intro 23180
gen 7482
mp 360 23181 23182
intro 23183
imp 285 22794
all 23185
all 23186
all 23187
imp 22764 89
imp 23188 23189
imp 23190 89
imp 23191 89
imp 22771 23192
imp 23193 89
imp 23194 89
imp 22764 23195
imp 23196 89
imp 23197 89
all 23198
imp 23199 89
spec 353 22757 2137
imp 285 22887
all 23202
all 23203
all 23204
imp 22825 89
imp 23205 23206
imp 23207 89
imp 23208 89
imp 22840 23209
imp 23210 89
imp 23211 89
imp 22825 23212
imp 23213 89
spec 23198 51 2137
= 2 279
imp 23216 89
all 23217
imp 23218 89
= 10953 0
imp 23220 89
all 23221
imp 23222 89
imp 112 11131
imp 23223 23224
spec 11144 0 11146
spec 23225 183 23226
mp 285 23227 2137
spec 112 183 2137
mp 23219 23228 23229
mp 23148 23149 23230
intro 23231
dne 23232
intro 23233
intro 23234
intro 23235
gen 23236
gen 23237
gen 23238
mp 23205 2137 23239
mp 22825 23240 23071
intro 23241
mp 23208 23144 23242
intro 23243
mp 23211 23072 23244
intro 23245
mp 23214 23215 23246
intro 23247
mp 23200 23201 23248
intro 23249
mp 355 23184 23250
intro 23251
imp 132 89
= 236 235
= 235 5930
imp 23255 6372
imp 20467 23256
= 5930 236
imp 23258 1879
imp 17578 23259
all 23260
spec 241 5 2137
spec 23261 17 23262
spec 23257 1 23263
imp 22086 524
spec 221 17 2137
spec 23265 5 23266
mp 23253 23267 2137
mp 535 23264 23268
* 127 6
= 1 23270
refl 235
law 23272
subst 23271 235 236 2137 23273
mp 23254 23269 23274
subst 1809 5 17 23275 4352
mp 37 2137 23276
intro 23277
= 5930 235
imp 23279 10232
imp 147 23280
* 142 208
= 23282 236
imp 23283 6921
imp 5279 23284
all 23285
spec 241 17 2137
spec 23286 5 23287
spec 23281 1 23288
mp 132 23289 2137
mp 237 23290 2137
mp 37 2137 23291
intro 23292
mp 23253 23278 23293
intro 23294
dne 23295
intro 23296
gen 23297
gen 23298
gen 23299
mp 245 23252 23300
intro 23301
= 21691 0
= 142 143
= 1 7974
refl 2827
law 23306
subst 23305 2827 127 4360 23307
subst 23304 0 1 5221 23308
subst 10385 128 17 2137 23309
intro 23310
= 22703 0
= 18682 0
imp 23313 206
spec 233 64 2137
spec 23314 1 23315
+ 5895 5
= 23317 1
= 1 22095
mulS 1 5
law 23320
refl 21691
law 23322
subst 23319 21691 22703 23321 23323
subst 23318 21691 0 2137 23324
mp 23312 23316 23325
mp 206 23311 23326
intro 23327
+ 23270 21691
+ 23270 0
= 23329 23330
+ 1 22095
= 23332 20524
= 22095 0
imp 23333 23334
+ 1 22100
= 23336 13
= 22100 5
imp 23337 23338
all 23339
spec 46 21691 2137
spec 23340 0 23341
spec 23335 23270 23342
* 142 183
+ 23344 22095
= 23345 1
* 128 6
* 2767 183
= 23348 1
* 17 6
* 127 183
= 23351 1
+ 23344 0
= 1 23353
add0 23270
law 23355
refl 23330
law 23357
subst 23354 23330 23270 23356 23358
= 1 23344
refl 23270
law 23361
subst 23360 23270 23350 2137 23362
subst 23352 23270 23330 23359 23363
* 1 183
= 23348 23365
refl 23347
law 23367
subst 23366 128 17 2137 23368
subst 23349 23350 23330 23364 23369
+ 5668 127
+ 64 23371
+ 1 23372
= 1 23348
* 2818 2807
+ 5 142
* 23376 2802
= 23377 1
+ 1 64
+ 23379 23371
+ 20757 1
+ 5 18682
= 23381 23382
spec 22 64 18028
spec 23383 23371 23384
* 1 2807
* 127 2807
+ 23386 23387
* 5 2802
* 142 2802
+ 23389 23390
= 23391 1
+ 23379 23387
+ 20757 23390
= 23394 23381
= 23390 1
+ 127 5668
spec 8066 5668 8067
+ 4038 163
+ 4031 161
= 23400 1
+ 127 163
+ 142 161
= 23403 143
refl 23402
law 23405
subst 23404 163 5668 5977 23406
= 23400 21038
refl 23399
law 23409
subst 23408 4038 127 4372 23410
subst 23401 23402 23397 23407 23411
* 142 246
+ 4031 1162
= 23413 23414
spec 20824 51 20825
spec 23415 5 23416
subst 23396 23399 23397 23412 23417
subst 23396 23397 23371 23398 23418
refl 23393
law 23420
subst 23395 23387 23371 23419 23421
+ 1 23390
= 23391 23423
= 23389 1
+ 52 64
+ 18078 5895
+ 1 5895
= 23427 23428
refl 23426
law 23430
subst 23429 52 1 18139 23431
spec 18146 5 18147
subst 23425 23426 23379 23432 23433
refl 23388
law 23435
subst 23424 23386 23379 23434 23436
subst 23392 23393 23380 23422 23437
* 23376 1
+ 59 1162
= 23439 23440
spec 79 127 18157
spec 23441 2807 23442
subst 23378 23388 23380 23438 23443
subst 23378 23380 23373 23385 23444
* 2818 6
* 23376 183
= 23447 23439
refl 23446
law 23449
subst 23448 6 2807 20508 23450
spec 8066 1 8067
subst 23366 128 2818 23452 23368
subst 23349 23446 23375 23451 23453
subst 23349 23375 23373 23445 23454
subst 23374 23347 23373 23455 23368
+ 23371 23379
+ 2005 142
+ 23458 20757
= 23459 1
+ 64 127
+ 1 23461
+ 5668 23462
+ 5895 142
+ 5 23464
+ 2005 23465
= 23466 1
+ 5668 23461
+ 1 23468
+ 2005 23464
+ 5 23470
= 23471 8
+ 2005 18682
+ 5895 19943
= 23473 23474
spec 20930 64 20931
spec 23475 127 23476
refl 23469
law 23478
subst 23472 23468 23372 23477 23479
spec 20930 1 20931
spec 19945 23461 23481
subst 23467 23469 23373 23480 23482
+ 127 23379
+ 5668 23484
+ 142 20757
+ 2005 23486
= 23487 19943
= 23486 1
+ 127 64
+ 1 23490
+ 142 5895
+ 5 23492
= 23493 8
spec 8066 64 8067
refl 23491
law 23496
subst 23494 23490 23461 23495 23497
spec 2747 64 18458
subst 23489 23491 23462 23498 23499
refl 23485
law 23501
subst 23488 23484 23462 23500 23502
+ 23458 1
+ 2005 143
= 23504 23505
+ 5626 5
+ 23507 1
= 23508 20927
all 23509
spec 23 5668 2137
spec 23510 127 23511
spec 23506 23379 23512
subst 23460 23485 23463 23503 23513
subst 23460 23463 23373 23483 23514
+ 23371 21691
+ 23458 22095
= 23517 23504
= 22095 1
= 22095 59
subst 23520 6 2807 20508 23323
subst 23519 23386 23379 23434 23521
refl 23516
law 23523
subst 23518 21691 23379 23522 23524
= 23345 23332
= 23344 1
= 23344 1162
subst 23528 6 2807 20508 23362
subst 23527 23387 23371 23419 23529
refl 23329
law 23531
subst 23526 23270 23371 23530 23532
subst 23346 23516 23457 23525 23533
subst 23346 23457 23373 23515 23534
subst 23346 23373 23347 23456 23535
subst 23346 23347 23330 23370 23536
mp 23331 23343 23537
mp 23303 23328 23538
mp 10232 2137 23539
intro 23540
gen 23541
mp 131 2137 23542
intro 23543
dne 23544
intro 23545
intro 23546
gen 23547
gen 23548
gen 23549
mp 242 23302 23550
intro 23551
+ 5 208
= 23553 0
= 208 0
imp 23554 23555
imp 232 23556
all 23557
= 20524 0
imp 23559 7433
ind 232
mp 23560 23561 7449
= 9 0
nz 8
law 23564
= 317 1
+ 17 6
= 1 23567
addS 5 1
law 23569
refl 23553
law 23571
subst 23568 23553 9 23570 23572
subst 23566 23553 0 2137 23573
mp 23563 23565 23574
intro 23575
dne 23576
intro 23577
intro 23578
gen 23579
mp 23558 23562 23580
gen 23581
mp 234 23552 23582
intro 23583
spec 16110 1 16111
spec 6333 5 23585
spec 16446 1 16447
mp 123 23587 2137
mp 202 23588 2137
mp 201 23586 23589
mp 219 23590 2137
mp 16096 16097 23591
intro 23592
dne 23593
intro 23594
intro 23595
gen 23596
gen 23597
mp 230 23584 23598
intro 23599
mp 207 22006 2137
= 707 127
imp 23602 89
all 23603
imp 23604 89
spec 23603 1 2137
+ 706 5
= 23607 1
= 1 148
refl 150
law 23610
subst 23609 150 17 2137 23611
subst 1789 17 150 23612 4107
= 23607 143
+ 51 2818
+ 127 208
+ 142 6
= 1 23617
= 23617 1
+ 142 2807
= 23620 1
+ 51 2767
= 23622 246
refl 2743
law 23624
subst 23623 128 2818 23452 23625
spec 8708 1 8714
subst 23621 2743 23615 23626 23627
= 23617 143
refl 23616
law 23630
subst 23629 208 246 20538 23631
subst 23619 2742 23615 23628 23632
subst 23618 23616 23615 23633 23631
+ 7977 5
= 23635 1
+ 7977 1
= 23637 8707
spec 2811 127 2812
spec 23638 1 23639
subst 23636 2743 23615 23626 23640
= 23607 13
refl 810
law 23643
subst 23642 279 2804 8806 23644
subst 23608 2805 23615 23641 23645
subst 23608 23615 23616 23634 23646
subst 23614 208 5 7600 23647
subst 23608 150 17 23613 23648
mp 6324 23606 23649
intro 23650
mp 23605 2137 23651
intro 23652
gen 23653
mp 211 23601 23654
intro 23655
dne 23656
mp 6327 2137 23657
intro 23658
= 127 128
= 1 2827
refl 2825
law 23662
subst 23661 2825 17 2831 23663
subst 23660 0 1 5221 23664
subst 6899 25 5 2137 23665
mp 37 2137 23666
intro 23667
dne 23668
mp 6327 2137 23669
intro 23670
mp 207 23659 23671
intro 23672
dne 23673
mp 6327 2137 23674
intro 23675
gen 23676
mp 122 2137 23677
intro 23678
dne 23679
intro 23680
intro 23681
gen 23682
gen 23683
mp 226 23600 23684
intro 23685
imp 201 89
= 8 183
imp 23688 89
all 23689
imp 23690 89
imp 23687 23691
all 23692
imp 221 23693
all 23694
imp 112 89
imp 23696 1090
all 23697
ind 221
mp 112 2137 5303
intro 23700
dne 23701
intro 23702
gen 23703
mp 23698 23699 23704
spec 190 1 2137
spec 189 17 23706
spec 23265 1 2137
imp 780 7143
spec 190 17 2137
spec 23709 1 23710
mp 136 23711 2137
subst 7115 208 5 7600 23712
mp 6327 2137 23713
intro 23714
mp 487 23708 23715
mp 479 23707 23716
subst 22082 208 5 7600 23717
mp 6231 2137 23718
intro 23719
gen 23720
mp 211 23601 23721
intro 23722
dne 23723
mp 23691 2137 23724
intro 23725
spec 112 6 2137
subst 22015 0 1 5221 23727
mp 23691 2137 23728
intro 23729
mp 207 23726 23730
intro 23731
dne 23732
intro 23733
gen 23734
intro 23735
gen 23736
mp 23695 23705 23737
mp 222 23686 23738
intro 23739
imp 23555 89
= 6 208
imp 23742 89
all 23743
imp 23744 89
imp 23741 23745
imp 213 23746
all 23747
imp 7433 89
= 0 208
imp 23750 89
all 23751
imp 23752 89
imp 23749 23753
ind 213
mp 7433 2137 5306
intro 23756
dne 23757
intro 23758
mp 23754 23755 23759
= 208 208
spec 23743 1 2137
refl 208
law 23763
mp 23761 23762 23764
intro 23765
intro 23766
intro 23767
gen 23768
mp 23748 23760 23769
mp 214 23740 23770
intro 23771
mp 201 23586 2137
spec 125 1 2137
spec 124 5 23774
subst 1809 5 1 2137 4352
mp 4492 23775 23776
mp 219 23773 23777
mp 16096 16097 23778
intro 23779
intro 23780
gen 23781
gen 23782
mp 205 23772 23783
intro 23784
nz 1
law 23786
= 23553 4590
+ 1 6
= 23789 20524
= 6 0
imp 23790 23791
+ 1 183
= 23793 13
= 183 5
imp 23794 23795
all 23796
spec 46 208 2137
spec 23797 0 23798
spec 23792 5 23799
= 23567 1
= 1 2825
refl 4590
law 23803
subst 23802 4590 5 4592 23804
subst 20477 5 4590 23805 2137
+ 17 2807
= 23807 1
+ 17 246
= 23809 20486
spec 18299 51 18300
spec 23810 1 23811
subst 23808 2809 20474 20484 23812
= 23567 25
subst 23814 208 246 20538 23572
subst 23801 19444 20474 23813 23815
subst 23801 20474 7 20513 23816
subst 23801 7 4590 23806 23817
mp 23788 23800 23818
mp 23555 23787 23819
mp 89 2137 23820
intro 23821
gen 23822
mp 194 2137 23823
intro 23824
dne 23825
intro 23826
gen 23827
mp 197 23785 23828
intro 23829
spec 7178 1 2137
+ 279 5
= 23832 208
= 1 150
refl 25
law 23835
subst 23834 25 5 2137 23836
subst 1809 5 25 23837 4352
= 23832 1
+ 51 42
s 25
= 1 10988
= 10988 1
+ 42 51
+ 4585 51
= 23845 1
+ 1 2802
spec 19445 17 19447
+ 1 2817
+ 5 2822
= 23850 8
refl 23849
law 23852
subst 23851 2817 2802 2821 23853
+ 4585 1
= 23855 9174
spec 22 17 18028
spec 23856 51 23857
subst 23846 23849 23847 23854 23858
subst 23846 23847 23840 23848 23859
s 42
= 1 23845
+ 42 0
s 23863
+ 4585 0
s 23865
= 23866 208
add0 42
law 23868
refl 23864
law 23870
subst 23867 23863 42 23869 23871
addS 42 0
law 23873
subst 23846 23864 23861 23872 23874
refl 23844
law 23876
subst 23862 23844 23861 23875 23877
= 10988 208
refl 23841
law 23880
subst 23879 25 42 12635 23881
subst 23843 23861 23844 23878 23882
subst 23843 23844 23840 23860 23883
subst 23842 23841 23840 23884 23881
+ 2804 5
= 23886 1
+ 51 150
= 23888 246
refl 20486
law 23890
subst 23889 25 42 12635 23891
spec 2806 1 2813
subst 23887 20486 23840 23892 23893
= 23832 13
refl 184
law 23896
subst 23895 183 2802 2841 23897
subst 23839 20485 23840 23894 23898
subst 23839 23840 23841 23885 23899
subst 23833 25 5 23838 23900
mp 185 23831 23901
intro 23902
mp 7180 2137 23903
intro 23904
gen 23905
mp 122 2137 23906
intro 23907
dne 23908
intro 23909
gen 23910
gen 23911
mp 191 23830 23912
intro 23913
spec 145 1 2137
+ 128 5
= 23916 18
= 2768 128
= 2767 127
imp 23918 23919
= 15564 8
= 15563 5
imp 23921 23922
all 23923
spec 40 128 2137
spec 23924 17 23925
spec 23920 5 23926
+ 2767 17
= 23928 1
+ 1 4585
+ 148 5
= 1 23931
= 23931 1
+ 12888 5
= 23934 1
+ 5 2818
spec 32 127 18315
+ 17 2767
= 23938 25
refl 9174
law 23940
subst 23939 128 2818 23452 23941
+ 12888 1
+ 17 143
= 23943 23944
spec 17992 127 17993
spec 23945 1 23946
subst 23935 9174 23936 23942 23947
subst 23935 23936 23930 23937 23948
= 23931 13
refl 174
law 23951
subst 23950 150 4585 12913 23952
subst 23933 23855 23930 23949 23953
subst 23932 174 23930 23954 23952
+ 2818 5
+ 23376 17
= 23957 1
+ 1 150
+ 5 148
= 23960 8
refl 23959
law 23962
subst 23961 150 4585 12913 23963
+ 23376 1
= 23965 2746
spec 22 127 18028
spec 23966 5 23967
subst 23958 23959 23930 23964 23968
= 23928 42
refl 23916
law 23971
subst 23970 128 2818 23452 23972
subst 23929 23956 23930 23969 23973
subst 23929 23930 174 23955 23974
subst 23929 174 18 2137 23975
mp 23917 23927 23976
mp 129 23915 23977
intro 23978
mp 147 2137 23979
intro 23980
gen 23981
mp 177 2137 23982
intro 23983
dne 23984
intro 23985
gen 23986
gen 23987
gen 23988
mp 182 23914 23989
intro 23990
+ 3086 1
= 23992 161
imp 23993 89
all 23994
imp 23995 89
+ 7811 1
= 23997 3086
imp 23998 89
all 23999
imp 24000 89
+ 5668 1162
+ 3086 24002
= 24003 161
spec 23999 24002 2137
+ 2005 64
+ 7811 24006
= 24007 5574
= 1 17884
refl 620
law 24010
subst 24009 620 142 2137 24011
subst 2451 142 620 24012 3708
* 17884 5
+ 2005 24014
+ 7811 24015
* 17884 1
= 24016 24017
= 1 2767
refl 128
law 24020
subst 24019 128 17 2137 24021
subst 1789 17 128 24022 4107
= 24016 1
+ 5668 5626
+ 2449 24025
+ 64 24026
* 620 128
* 17884 2767
= 1 24029
= 24029 1
+ 5 292
* 24032 2818
+ 17 657
* 24034 23376
= 24035 1
+ 64 5668
+ 2449 5626
+ 24037 24038
+ 5895 2005
+ 3711 5636
+ 24040 24041
= 24042 1
+ 5668 24038
+ 64 24044
+ 2005 24041
+ 5895 24046
= 24047 18682
+ 2005 3758
+ 3711 19943
= 24049 24050
spec 20930 2449 20931
spec 24051 5626 24052
refl 24045
law 24054
subst 24048 24044 24026 24053 24055
+ 24040 1
= 24057 23474
spec 18792 5668 18793
spec 24058 24038 24059
subst 24043 24045 24027 24056 24060
* 5 2818
* 292 2818
+ 24062 24063
* 17 23376
* 657 23376
+ 24065 24066
= 24067 1
+ 24037 24063
+ 24040 24066
= 24070 24057
= 24066 1
+ 1129 3086
+ 2297 7811
= 24074 1
+ 2449 3086
+ 3711 7811
= 24077 3758
spec 3767 127 3768
refl 24076
law 24080
subst 24078 3086 5626 24079 24081
+ 1 7811
= 24074 24083
refl 24073
law 24085
subst 24084 1129 2449 3769 24086
subst 24075 24076 24038 24082 24087
spec 9034 127 9209
subst 24072 24073 24038 24088 24089
refl 24069
law 24091
subst 24071 24063 24038 24090 24092
+ 1 24066
= 24067 24094
= 24065 1
+ 59 5668
+ 69 2005
= 24098 20779
refl 24097
law 24100
subst 24099 59 64 19999 24101
spec 18094 1 18095
spec 72 127 24103
subst 24096 24097 24037 24102 24104
refl 24064
law 24106
subst 24095 24062 24037 24105 24107
subst 24068 24069 24039 24093 24108
* 24034 1
+ 70 3765
= 24110 24111
* 150 1
+ 453 59
= 24113 24114
all 24115
spec 80 5 2137
spec 24116 292 24117
spec 24112 2818 24118
subst 24036 24064 24039 24109 24119
subst 24036 24039 24027 24061 24120
* 24032 128
* 24034 2767
= 24123 24110
refl 24122
law 24125
subst 24124 128 2818 23452 24126
* 1 2767
= 24029 24128
spec 12703 5 12704
refl 24028
law 24131
subst 24129 620 24032 24130 24132
subst 24031 24122 24033 24127 24133
subst 24031 24033 24027 24121 24134
subst 24030 24028 24027 24135 24132
+ 2449 5668
+ 64 24137
+ 5626 24138
+ 3711 2005
+ 5895 24140
+ 5636 24141
= 24142 1
+ 5626 24137
+ 64 24144
+ 5636 24140
+ 5895 24146
= 24147 18682
= 24146 1
+ 5626 5668
+ 2449 24150
+ 5636 2005
+ 3711 24152
= 24153 3758
+ 1 5636
= 8953 24155
spec 15 5626 2137
spec 24156 5668 24157
refl 24151
law 24159
subst 24154 24150 24025 24158 24160
+ 5636 3758
+ 3711 8953
= 24162 24163
+ 5745 8
+ 5745 1
+ 5 24166
= 24165 24167
all 24168
spec 34 5626 2137
spec 24169 2449 24170
spec 24164 5668 24171
subst 24149 24151 24026 24161 24172
refl 24145
law 24174
subst 24148 24144 24026 24173 24175
+ 5636 18682
+ 5895 8953
= 24177 24178
spec 24169 64 24170
spec 24179 24137 24180
subst 24143 24145 24027 24176 24181
* 620 1
+ 5668 24183
+ 5626 24184
+ 5636 24015
= 24186 8953
= 24015 1
+ 64 2449
+ 5668 24189
+ 5895 3711
+ 2005 24191
= 24192 1
+ 5668 2449
+ 64 24194
+ 2005 3711
+ 5895 24196
= 24197 18682
spec 20780 2449 20781
refl 24195
law 24200
subst 24198 24194 24137 24199 24201
spec 23475 2449 23476
subst 24193 24195 24138 24202 24203
= 24015 19943
= 24014 1
* 24032 1
* 24034 5
= 24208 1
+ 59 1129
+ 69 2297
= 24211 1
+ 64 1129
+ 5895 2297
= 24214 18682
refl 24213
law 24216
subst 24215 1129 2449 3769 24217
= 24211 13339
refl 24210
law 24220
subst 24219 59 64 19999 24221
subst 24212 24213 24189 24218 24222
spec 24112 1 24118
subst 24209 24210 24189 24223 24224
= 24014 64
refl 24183
law 24227
subst 24226 620 24032 24130 24228
subst 24206 24207 24189 24225 24229
refl 24184
law 24231
subst 24205 24183 24189 24230 24232
subst 24188 24190 24138 24204 24233
refl 24185
law 24235
subst 24187 24184 24138 24234 24236
+ 1 24015
= 24016 24238
+ 3086 24184
refl 24240
law 24241
subst 24239 3086 5626 24079 24242
subst 24024 24185 24139 24237 24243
subst 24024 24139 24027 24182 24244
subst 24024 24027 24028 24136 24245
subst 24018 128 17 24023 24246
subst 24008 620 142 24013 24247
mp 24004 24005 24248
intro 24249
mp 24001 2137 24250
intro 24251
gen 24252
mp 131 2137 24253
intro 24254
dne 24255
mp 23996 2137 24256
intro 24257
gen 24258
mp 146 2137 24259
intro 24260
dne 24261
intro 24262
intro 24263
gen 24264
gen 24265
gen 24266
gen 24267
mp 173 23991 24268
intro 24269
+ 2967 1
= 24271 148
imp 24272 89
all 24273
imp 24274 89
+ 657 142
+ 24276 1
= 24277 2967
imp 24278 89
all 24279
imp 24280 89
+ 2967 8
= 24282 148
spec 24279 8 2137
+ 24276 18
= 24285 2818
+ 17884 1
= 24285 24287
= 24285 1
+ 5 8547
+ 1 24290
+ 620 128
+ 17884 2767
= 1 24293
= 24293 1
+ 24032 2818
+ 24034 23376
= 24297 1
+ 1 8547
+ 5 24299
spec 32 8547 18315
+ 292 2818
+ 5 24302
+ 657 23376
+ 17 24304
= 24305 25
= 24304 1
+ 1 2967
+ 5 24276
= 24309 8
spec 12703 127 12704
refl 24308
law 24312
subst 24310 2967 8547 24311 24313
+ 664 8
+ 5 8721
= 24315 24316
all 24317
spec 34 292 2137
spec 24318 1 24319
spec 12592 127 24320
subst 24307 24308 24299 24314 24321
refl 24303
law 24323
subst 24306 24302 24299 24322 24324
+ 24034 1
+ 17 7164
= 24326 24327
spec 17992 292 17993
spec 24328 2818 24329
subst 24298 24303 24300 24325 24330
subst 24298 24300 24291 24301 24331
+ 24032 128
+ 24034 2767
= 24334 24326
refl 24333
law 24336
subst 24335 128 2818 23452 24337
+ 1 2767
= 24293 24339
refl 24292
law 24341
subst 24340 620 24032 24130 24342
subst 24295 24333 24296 24338 24343
subst 24295 24296 24291 24332 24344
subst 24294 24292 24291 24345 24342
+ 8547 13
+ 8645 13044
= 24348 1
+ 1 24032
+ 127 24350
+ 5 24034
+ 142 24352
= 24353 1
+ 127 24032
+ 1 24355
+ 142 24034
+ 5 24357
= 24358 8
+ 142 25
= 24360 23944
spec 8712 5 8713
spec 24361 292 24362
refl 24356
law 24364
subst 24359 24355 24290 24363 24365
spec 2747 24032 18458
subst 24354 24356 24291 24366 24367
+ 292 13
+ 127 24369
+ 657 13044
+ 142 24371
= 24372 143
= 24371 1
+ 1 620
+ 5 17884
= 24376 8
refl 24375
law 24378
subst 24377 620 24032 24130 24379
spec 12592 5 24320
subst 24374 24375 24350 24380 24381
refl 24370
law 24383
subst 24373 24369 24350 24382 24384
+ 8645 1
+ 142 7164
= 24386 24387
spec 8734 292 8735
spec 24388 13 24389
subst 24349 24370 24351 24385 24390
subst 24349 24351 24291 24368 24391
+ 8547 8
+ 8645 18
= 24394 24386
refl 24393
law 24396
subst 24395 8 13 13066 24397
+ 1 18
= 24285 24399
refl 24282
law 24401
subst 24400 2967 8547 24311 24402
subst 24289 24393 24347 24398 24403
subst 24289 24347 24291 24392 24404
subst 24289 24291 24292 24346 24405
subst 24288 128 17 24023 24406
subst 24286 620 142 24013 24407
mp 24283 24284 24408
intro 24409
mp 24281 2137 24410
intro 24411
gen 24412
mp 131 2137 24413
intro 24414
dne 24415
mp 24275 2137 24416
intro 24417
gen 24418
mp 146 2137 24419
intro 24420
dne 24421
intro 24422
intro 24423
gen 24424
gen 24425
gen 24426
gen 24427
mp 160 24270 24428
intro 24429
= 2745 17
spec 7161 8 2137
+ 292 18
= 24433 1
= 24433 13
= 1 15563
subst 24436 2767 127 2137 15688
subst 6560 127 2767 24437 10490
+ 1 23376
+ 15563 5
= 1 24440
= 24440 1
+ 15861 5
= 24443 1
+ 5 7287
spec 32 142 18315
+ 17 620
= 24447 25
spec 7983 1 7984
refl 2746
law 24450
subst 24448 143 7287 24449 24451
+ 15861 1
+ 17 5275
= 24453 24454
spec 17992 142 17993
spec 24455 1 24456
subst 24444 2746 24445 24452 24457
subst 24444 24445 24439 24446 24458
= 24440 13
spec 7983 5 7984
refl 2768
law 24462
subst 24460 2767 23376 24461 24463
subst 24442 23965 24439 24459 24464
subst 24441 2768 24439 24465 24463
+ 142 13
+ 292 13044
= 24468 1
+ 5 15563
= 24470 8
refl 24339
law 24472
subst 24471 2767 23376 24461 24473
spec 12593 1 12594
spec 8711 5 24475
subst 24469 24339 24439 24474 24476
= 24433 5275
refl 2745
law 24479
subst 24478 8 13 13066 24480
subst 24434 24467 24439 24477 24481
subst 24434 24439 2768 24466 24482
subst 24435 2767 127 24438 24483
subst 24434 128 17 24023 24484
mp 24431 24432 24485
intro 24486
mp 7163 2137 24487
intro 24488
gen 24489
mp 131 2137 24490
intro 24491
dne 24492
mp 17578 2137 24493
intro 24494
gen 24495
mp 131 2137 24496
intro 24497
dne 24498
intro 24499
intro 24500
gen 24501
gen 24502
gen 24503
mp 141 24430 24504
intro 24505
= 4590 1
spec 121 0 2137
= 2825 1
subst 24509 5 1 2137 4592
mp 24507 24508 24510
intro 24511
intro 24512
gen 24513
gen 24514
mp 126 24506 24515
intro 24516
= 20519 208
spec 115 51 2137
= 1 6
subst 24520 208 246 20538 23764
subst 20523 246 208 24521 20521
mp 24518 24519 24522
intro 24523
gen 24524
mp 118 24517 24525
intro 24526
spec 110 1 2137
mp 3 24528 6847
intro 24529
gen 24530
mp 113 24527 24531
intro 24532
= 20524 1
spec 105 0 2137
mp 24534 24535 20528
intro 24536
gen 24537
mp 108 24533 24538
intro 24539
* 1 0
= 24541 0
spec 100 0 2137
mul0 1
law 24544
mp 24542 24543 24545
intro 24546
gen 24547
mp 103 24540 24548
intro 24549
spec 95 1 2137
mp 56 24551 18578
intro 24552
gen 24553
mp 98 24550 24554
intro 24555
spec 90 51 2137
mp 53 24557 18139
intro 24558
gen 24559
mp 93 24556 24560
intro 24561
* 69 208
* 17 236
= 24563 24564
imp 84 24565
all 24566
* 59 0
* 5 24541
= 24568 24569
ind 84
* 69 0
= 24572 1
= 4580 70
= 1 7435
refl 24541
law 24576
subst 24575 24541 0 24545 24577
refl 7435
law 24579
subst 24574 0 24541 24578 24580
= 1 4580
mul0 5
law 24583
subst 24582 7435 0 24584 24580
subst 5297 7435 24569 24581 24585
mul0 59
law 24587
subst 24573 0 24569 24586 24588
mp 24570 24571 24589
* 509 6
= 24591 1
+ 82 69
* 509 5
+ 24594 509
= 24595 1
+ 83 69
+ 21171 509
= 24598 1
+ 59 5
* 17 24600
+ 69 17
* 127 24602
= 24603 453
= 1 23350
mulS 5 1
law 24606
refl 236
law 24608
subst 24605 236 24600 24607 24609
refl 24601
law 24611
subst 24604 24600 236 24610 24612
= 1 24603
* 127 1774
+ 21171 453
= 24615 24616
spec 18856 59 18857
spec 24617 5 24618
subst 24614 24601 24597 24619 24612
subst 24599 24601 24564 24613 24620
= 24595 20286
refl 24593
law 24623
subst 24622 82 83 2137 24624
subst 24596 24597 24564 24621 24625
mulS 69 1
law 24627
subst 24592 24593 24564 24626 24628
intro 24629
gen 24630
mp 24567 24590 24631
gen 24632
gen 24633
mp 87 24562 24634
intro 24635
* 8049 5
= 24637 1
* 1 18
* 5 8049
= 24640 1
+ 5571 64
+ 5668 5895
= 24643 1
+ 70 64
+ 163 5895
= 24646 5256
spec 66 1 2137
spec 65 5 24648
refl 24645
law 24650
subst 24647 64 59 24649 24651
= 24643 23428
spec 65 17 24648
refl 24642
law 24655
subst 24653 5571 70 24654 24656
subst 24644 24645 77 24652 24657
* 5 128
+ 5668 59
= 24659 24660
spec 73 17 18131
spec 24661 5 24662
subst 24641 24642 77 24658 24663
* 8049 1
* 1 8049
= 24665 24666
spec 66 18 2137
spec 24667 1 24668
subst 24638 24639 77 24664 24669
gen 24670
gen 24671
gen 24672
mp 81 24636 24673
intro 24674
* 17 23553
+ 69 235
= 24676 24677
imp 72 24678
all 24679
* 5 20524
+ 59 7435
= 24681 24682
ind 72
* 17 4590
= 24685 1
= 69 1
+ 59 0
+ 69 0
= 24689 1774
refl 24688
law 24691
subst 24690 0 7435 24585 24692
= 1 24689
add0 59
law 24695
subst 24694 24688 59 24696 24692
subst 24687 24688 24682 24693 24697
= 24685 70
refl 24681
law 24700
subst 24699 20524 1 20528 24701
subst 24686 59 24682 24698 24702
mp 24683 24684 24703
* 127 23567
= 24705 1
* 17 9
* 127 317
= 24708 1
+ 68 17
+ 8051 127
= 24711 1
+ 71 17
+ 509 163
+ 24714 127
= 24715 1
+ 70 17
+ 69 24717
+ 163 127
+ 509 24719
= 24720 1833
mulS 17 1
law 24722
subst 23271 235 24717 24723 23273
refl 24718
law 24725
subst 24721 24717 235 24724 24726
+ 24714 1
+ 509 5256
= 24728 24729
+ 6902 1
+ 1864 8
= 24731 24732
all 24733
spec 23 69 2137
spec 24734 70 24735
spec 24730 17 24736
subst 24716 24718 24677 24727 24737
= 24711 2818
refl 24710
law 24740
subst 24739 68 71 2137 24741
subst 24712 24713 24677 24738 24742
mulS 17 8
law 24744
subst 24709 24710 24677 24743 24745
= 24705 453
refl 24676
law 24748
subst 24747 23553 9 23570 24749
subst 24706 24707 24677 24746 24750
intro 24751
gen 24752
mp 24680 24704 24753
gen 24754
gen 24755
mp 75 24675 24756
intro 24757
= 236 22470
imp 65 24759
all 24760
= 24541 48
ind 65
= 7435 1
subst 5241 48 0 5239 5243
subst 24764 0 48 24765 24545
mp 24762 24763 24766
= 23350 1
= 24602 1
+ 64 5
* 6 17
= 1 24771
spec 62 1 2137
spec 61 5 24773
refl 22470
law 24775
subst 24772 22470 24770 24774 24776
= 24602 42
refl 24600
law 24779
subst 24778 59 64 2137 24780
subst 24769 24770 22470 24777 24781
subst 24768 24600 22470 24782 24607
intro 24783
gen 24784
mp 24761 24767 24785
gen 24786
mp 67 24758 24787
intro 24788
* 6 208
+ 236 208
= 24790 24791
imp 61 24792
all 24793
+ 24541 0
= 22587 24795
ind 61
= 22591 1
+ 7435 0
= 1 24799
add0 24541
law 24801
refl 24795
law 24803
subst 24800 24795 24541 24802 24804
subst 5297 24541 24795 24805 24578
subst 24798 0 24795 24806 22595
mp 24796 24797 24807
* 183 6
= 24809 1
+ 7193 183
= 24811 1
+ 60 6
+ 69 5
+ 24814 183
= 24815 1
+ 60 5
s 24817
+ 24814 17
s 24819
= 24820 1
+ 24600 1
s 24822
+ 24602 5
s 24824
= 24825 1
+ 24600 208
+ 24602 6
= 24828 23789
refl 24827
law 24830
subst 24829 24600 236 24610 24831
= 1 24828
addS 24600 1
law 24834
subst 24833 24827 24823 24835 24831
subst 24826 24827 24791 24832 24836
= 24820 208
+ 24814 1
+ 1774 5
= 24839 24840
+ 603 1
+ 1833 5
= 24842 24843
all 24844
spec 29 59 2137
spec 24845 1 24846
spec 24841 5 24847
refl 24818
law 24849
subst 24838 24817 24822 24848 24850
subst 24821 24823 24791 24837 24851
addS 60 5
law 24853
subst 24816 24818 24791 24852 24854
= 24811 23793
subst 24856 58 60 2137 22713
subst 24812 24813 24791 24855 24857
mulS 6 1
law 24859
subst 24810 22711 24791 24858 24860
intro 24861
gen 24862
mp 24794 24808 24863
gen 24864
mp 63 24789 24865
intro 24866
* 51 208
= 24868 208
imp 56 24869
all 24870
* 51 0
= 24872 0
ind 56
mul0 51
law 24875
mp 24873 24874 24876
* 51 6
= 24878 1
+ 55 51
+ 247 51
= 24881 1
+ 55 0
s 24883
+ 247 0
s 24885
= 24886 1
s 55
= 248 208
refl 24888
law 24890
subst 24889 55 1 2137 24891
= 24886 208
add0 55
law 24894
refl 24884
law 24896
subst 24893 24883 55 24895 24897
subst 24887 24888 208 24892 24898
addS 55 0
law 24900
subst 24882 24884 208 24899 24901
mulS 51 1
law 24903
subst 24879 24880 208 24902 24904
intro 24905
gen 24906
mp 24871 24877 24907
mp 57 24867 24908
intro 24909
= 18078 1
+ 24541 1
+ 7435 5
= 24913 1
= 24913 13
refl 24912
law 24916
subst 24915 24541 0 24545 24917
subst 24914 2 1 6847 24918
mulS 1 0
law 24920
subst 24911 24912 1 24919 24921
gen 24922
mp 54 24910 24923
intro 24924
* 0 208
= 24926 0
imp 49 24927
all 24928
* 0 0
= 24930 0
ind 49
mul0 0
law 24933
mp 24931 24932 24934
* 0 6
= 24936 1
+ 48 0
+ 5240 0
= 24939 1
add0 48
law 24941
subst 24940 48 0 2137 24942
mulS 0 1
law 24944
subst 24937 24938 0 24943 24945
intro 24946
gen 24947
mp 24929 24935 24948
mp 50 24925 24949
intro 24950
= 128 25
imp 24952 10232
= 143 8
imp 24954 6921
all 24955
spec 40 17 2137
spec 24956 5 24957
spec 24953 1 24958
= 150 1
spec 14 5 20520
subst 4586 13 8 24961 2137
subst 24960 42 8 24962 12635
mp 36 24959 24963
intro 24964
gen 24965
gen 24966
gen 24967
mp 47 24951 24968
intro 24969
+ 17 208
= 24971 23553
imp 24972 37
imp 38 24973
all 24974
= 4590 20524
imp 24976 119
ind 38
subst 24509 20524 1 20528 2137
subst 1880 4590 1 24979 23805
intro 24980
mp 24977 24978 24981
= 23841 9
inj 25 8
law 24984
+ 127 6
= 24986 1
subst 24987 23553 9 23570 2137
= 1 24986
addS 17 1
law 24990
refl 24971
law 24992
subst 24989 24971 23841 24991 24993
subst 23843 24971 9 24988 24994
mp 24983 24985 24995
mp 36 2137 24996
intro 24997
intro 24998
gen 24999
mp 24975 24982 25000
gen 25001
gen 25002
mp 41 24970 25003
intro 25004
+ 127 18
= 25006 1
+ 8049 5
= 25008 1
+ 13044 1
+ 8064 1
= 25011 18709
spec 17992 17 17993
spec 25012 1 25013
= 25008 13
spec 2819 5 2820
refl 19
law 25017
subst 25015 18 13044 25016 25018
subst 25009 25010 31 25014 25019
= 1 25008
+ 8049 1
= 25022 18708
spec 2770 5 2771
spec 25023 1 25024
subst 25021 19 20 25025 25018
subst 25007 19 31 25020 25026
gen 25027
gen 25028
gen 25029
mp 35 25005 25030
intro 25031
+ 17 13
+ 150 17
= 1 25034
spec 2770 1 2771
spec 17991 5 25036
refl 26
law 25038
subst 25035 26 25033 25037 25039
= 25006 128
refl 20
law 25042
subst 25041 8 13 13066 25043
subst 25007 25033 26 25040 25044
subst 25009 20 26 25045 25025
gen 25046
gen 25047
gen 25048
mp 30 25032 25049
intro 25050
+ 18 208
+ 17 23553
= 25052 25053
imp 21 25054
all 25055
+ 8 0
+ 5 20524
= 25057 25058
ind 21
+ 18 0
= 25061 1
= 18 25
= 1 4590
refl 20524
law 25065
subst 25064 20524 1 20528 25066
subst 25063 1 20524 25067 10561
add0 8
law 25069
subst 25062 8 25058 25068 25070
mp 25059 25060 25071
+ 8049 6
= 25073 1
s 19
s 25008
= 25076 1
s 20
s 25006
= 25079 1
+ 17 9
+ 127 317
= 25082 128
refl 25081
law 25084
subst 25083 9 23553 23573 25085
= 1 25082
addS 17 8
law 25088
subst 25087 25081 25078 25089 25085
subst 25080 25081 25053 25086 25090
= 25076 208
refl 25075
law 25093
subst 25092 19 20 2137 25094
subst 25077 25078 25053 25091 25095
addS 18 1
law 25097
subst 25074 25075 25053 25096 25098
intro 25099
gen 25100
mp 25056 25072 25101
gen 25102
gen 25103
mp 24 25051 25104
intro 25105
= 23553 20469
imp 14 25107
all 25108
= 20524 2
ind 14
= 1 13098
refl 2
law 25113
subst 25112 2 1 6847 25114
subst 24507 1 2 25115 20528
mp 25110 25111 25116
s 13
= 1 20472
spec 11 1 2137
spec 10 5 25120
subst 25119 20469 25118 25121 20540
= 317 208
refl 9
law 25124
subst 25123 8 13 2137 25125
subst 23566 25118 20469 25122 25126
subst 23801 9 20469 25127 23570
intro 25128
gen 25129
mp 25109 25117 25130
gen 25131
mp 16 25106 25132
intro 25133
+ 6 208
s 23553
= 25135 25136
imp 10 25137
all 25138
+ 208 0
= 25140 20525
ind 10
+ 6 0
= 25143 1
subst 23742 1 20524 25067 23764
add0 208
law 25146
subst 25144 208 20525 25145 25147
mp 25141 25142 25148
+ 183 6
= 25150 1
s 7
s 20475
= 25153 1
s 9
s 317
= 25156 208
refl 25155
law 25158
subst 25157 9 23553 23573 25159
= 25153 208
refl 25152
law 25162
subst 25161 7 9 2137 25163
subst 25154 25155 25136 25160 25164
addS 6 1
law 25166
subst 25151 25152 25136 25165 25167
intro 25168
gen 25169
mp 25139 25149 25170
gen 25171
mp 12 25134 25172
intro 25173
+ 0 208
= 25175 208
imp 3 25176
all 25177
+ 0 0
= 25179 0
ind 3
add0 0
law 25182
mp 25180 25181 25183
+ 0 6
= 25185 1
s 2
s 13098
= 25188 208
refl 25187
law 25190
subst 25189 2 1 2137 25191
addS 0 1
law 25193
subst 25186 25187 208 25192 25194
intro 25195
gen 25196
mp 25178 25184 25197
mp 4 25174 25198"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 10
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 13
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 5
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 4 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 2 result13
    (link Peanis.Theory.pa target part13.rest 10 result14
    (link Peanis.Theory.pa target part14.rest 13 result15
    (link Peanis.Theory.pa target part15.rest 5 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = (n1 + n0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (n1 + n0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n1 + n0)) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n2) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((n6 * n7) = n5) → False)) → False)))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n2) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → ((∀ n7 : Nat, (((n6 * n7) = n5) → False)) → False)))) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n2))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = (n1 + n0))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (n1 + n0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n1 + n0)) * n7))) + n4))))))))) → (((∃ n6 : Nat, ((n5 * n6) = n2)) ∧ ((∃ n6 : Nat, ((n5 * n6) = n3)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n2)) → ((∃ n7 : Nat, ((n6 * n7) = n3)) → (∃ n7 : Nat, ((n6 * n7) = n5))))))) → ((∃ n6 : Nat, ((n5 * n6) = n2)) ∧ ((∃ n6 : Nat, ((n5 * n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n2)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (∃ n7 : Nat, ((n6 * n7) = n5))))))))))))))))) :=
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
