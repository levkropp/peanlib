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
v n10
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
v n7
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
v n9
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
v n6
s 154
* 155 4
s 156
= 153 157
imp 158 8
all 159
imp 160 8
* 2 157
+ 162 50
= 12 163
imp 164 8
all 165
imp 166 8
imp 167 8
imp 161 168
imp 169 8
imp 170 8
imp 151 171
imp 172 8
imp 173 8
imp 38 174
imp 175 8
imp 176 8
imp 21 177
imp 178 8
imp 179 8
all 180
imp 181 8
imp 182 8
all 183
imp 184 8
* 4 2
= 186 39
imp 187 8
all 188
imp 189 8
= 186 12
imp 191 8
all 192
imp 193 8
= 186 50
imp 195 8
all 196
imp 197 8
imp 190 194
imp 198 199
all 200
imp 201 8
imp 194 202
imp 203 8
imp 204 8
imp 190 205
imp 206 8
v n11
v n12
* 111 209
+ 208 210
= 42 211
imp 212 8
all 213
imp 214 8
imp 215 104
all 216
all 217
all 218
+ 40 2
v n8
* 50 143
+ 221 222
s 223
* 224 4
s 225
= 220 226
imp 227 8
all 228
imp 229 8
* 2 226
+ 231 39
= 12 232
imp 233 8
all 234
imp 235 8
imp 236 8
imp 230 237
imp 238 8
imp 239 8
imp 219 240
imp 241 8
imp 242 8
imp 38 243
imp 244 8
imp 245 8
imp 21 246
imp 247 8
imp 248 8
all 249
imp 250 8
imp 251 8
all 252
imp 253 8
* 39 2
= 255 57
imp 256 8
all 257
imp 258 8
= 255 4
imp 260 8
all 261
imp 262 8
= 186 154
imp 264 8
all 265
imp 266 8
imp 194 198
imp 267 268
all 269
imp 270 8
imp 263 271
imp 272 8
imp 273 8
imp 259 274
imp 275 8
imp 254 276
all 277
all 278
imp 207 279
imp 185 280
imp 142 281
all 282
all 283
all 284
all 285
all 286"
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
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
s 142
+ 253 1
v n5
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 253 5
+ 261 127
= 262 255
* 253 1
+ 264 17
= 265 255
imp 266 219
imp 263 267
imp 260 268
all 269
all 270
all 271
all 272
all 273
all 274
s 127
= 184 276
imp 277 89
all 278
imp 279 89
* 276 1
+ 281 17
= 282 142
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
= 7 276
imp 290 89
all 291
imp 292 89
+ 281 5
= 294 142
imp 295 89
all 296
imp 297 89
imp 298 89
imp 293 299
imp 300 89
imp 301 119
imp 289 302
all 303
all 304
all 305
all 306
* 183 127
s 308
= 7 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 5
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
* 309 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 313 329
imp 330 89
imp 322 331
all 332
all 333
all 334
all 335
* 276 142
s 337
= 184 338
imp 339 89
all 340
imp 341 89
* 1 338
+ 343 17
= 255 344
imp 345 89
all 346
imp 347 89
imp 348 89
imp 342 349
imp 350 89
= 7 338
imp 352 89
all 353
imp 354 89
+ 343 5
= 255 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 355 361
imp 362 89
imp 363 119
imp 351 364
all 365
all 366
all 367
all 368
all 369
+ 51 1
* 51 5
s 372
= 371 373
imp 374 89
all 375
imp 376 89
* 1 373
+ 378 0
= 17 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
s 51
+ 387 1
* 387 5
s 389
= 388 390
imp 391 89
all 392
imp 393 89
* 1 390
+ 395 51
= 17 396
imp 397 89
all 398
imp 399 89
imp 400 89
imp 394 401
imp 402 89
s 276
+ 404 1
= 405 0
imp 406 89
all 407
imp 408 89
* 404 142
s 410
= 7 411
imp 412 89
all 413
imp 414 89
* 1 411
+ 416 5
= 255 417
imp 418 89
all 419
imp 420 89
imp 421 89
imp 415 422
imp 423 89
s 18
+ 425 1
s 404
* 427 142
s 428
= 426 429
imp 430 89
all 431
imp 432 89
* 1 429
+ 434 18
= 255 435
imp 436 89
all 437
imp 438 89
imp 439 89
imp 433 440
imp 441 89
imp 424 442
imp 351 443
imp 409 444
all 445
all 446
all 447
+ 276 1
= 449 373
imp 450 89
all 451
imp 452 89
+ 378 127
= 17 454
imp 455 89
all 456
imp 457 89
imp 458 89
imp 453 459
imp 460 89
imp 461 89
imp 448 462
imp 463 89
imp 464 89
imp 403 465
imp 466 89
imp 467 89
imp 386 468
imp 469 89
imp 470 89
all 471
imp 472 89
imp 473 89
all 474
imp 475 89
imp 476 206
all 477
= 405 51
imp 479 89
all 480
imp 481 89
imp 482 444
all 483
all 484
all 485
= 449 390
imp 487 89
all 488
imp 489 89
+ 395 127
= 17 491
imp 492 89
all 493
imp 494 89
imp 495 89
imp 490 496
imp 497 89
imp 498 89
imp 486 499
imp 500 89
imp 501 89
imp 403 502
imp 503 89
imp 504 89
imp 386 505
imp 506 89
imp 507 89
all 508
imp 509 89
imp 510 89
all 511
imp 512 89
= 1 51
imp 513 514
all 515
= 371 6
imp 517 89
all 518
imp 519 89
all 520
= 294 17
imp 522 89
all 523
imp 524 89
imp 525 89
imp 293 526
imp 527 89
imp 528 89
all 529
imp 530 89
all 531
all 532
imp 331 322
all 534
all 535
all 536
all 537
imp 322 89
all 539
imp 540 89
all 541
all 542
all 543
v n7
s 545
s 546
= 405 547
imp 548 89
all 549
imp 550 89
imp 551 444
all 552
all 553
all 554
s 253
s 556
* 557 5
s 558
= 449 559
imp 560 89
all 561
imp 562 89
* 1 559
+ 564 127
= 17 565
imp 566 89
all 567
imp 568 89
imp 569 89
imp 563 570
imp 571 89
imp 572 89
imp 555 573
imp 574 89
imp 575 89
imp 403 576
imp 577 89
imp 578 89
imp 386 579
imp 580 89
imp 581 89
all 582
imp 583 89
imp 584 89
all 585
imp 586 89
v n9
= 405 588
imp 589 89
all 590
imp 591 89
imp 592 444
all 593
all 594
all 595
v n6
s 597
* 598 5
s 599
= 254 600
imp 601 89
all 602
imp 603 89
* 1 600
+ 605 142
= 17 606
imp 607 89
all 608
imp 609 89
imp 610 89
imp 604 611
imp 612 89
imp 613 89
imp 596 614
imp 615 89
imp 616 89
imp 403 617
imp 618 89
imp 619 89
imp 386 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 625 89
all 626
imp 627 89
s 588
= 405 629
imp 630 89
all 631
imp 632 89
imp 633 444
all 634
all 635
all 636
s 598
* 638 5
s 639
= 449 640
imp 641 89
all 642
imp 643 89
* 1 640
+ 645 127
= 17 646
imp 647 89
all 648
imp 649 89
imp 650 89
imp 644 651
imp 652 89
imp 653 89
imp 637 654
imp 655 89
imp 656 89
imp 403 657
imp 658 89
imp 659 89
imp 386 660
imp 661 89
imp 662 89
all 663
imp 664 89
imp 665 89
all 666
imp 667 89
= 17 8
imp 669 89
imp 668 670
imp 671 89
imp 672 89
imp 628 673
imp 674 89
imp 675 89
all 676
imp 677 89
imp 678 89
all 679
imp 680 89
imp 587 681
all 682
all 683
v n8
= 405 685
imp 686 89
all 687
imp 688 89
imp 689 444
all 690
all 691
all 692
* 256 5
s 694
= 254 695
imp 696 89
all 697
imp 698 89
* 1 695
+ 700 142
= 17 701
imp 702 89
all 703
imp 704 89
imp 705 89
imp 699 706
imp 707 89
imp 708 89
imp 693 709
imp 710 89
imp 711 89
imp 403 712
imp 713 89
imp 714 89
imp 386 715
imp 716 89
imp 717 89
all 718
imp 719 89
imp 720 89
all 721
imp 722 89
= 449 695
imp 724 89
all 725
imp 726 89
+ 700 127
= 17 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 727 733
imp 734 89
imp 735 89
imp 693 736
imp 737 89
imp 738 89
imp 403 739
imp 740 89
imp 741 89
imp 386 742
imp 743 89
imp 744 89
all 745
imp 746 89
imp 747 89
all 748
imp 749 89
imp 750 119
imp 723 751
all 752
all 753
s 685
= 405 755
imp 756 89
all 757
imp 758 89
imp 759 444
all 760
all 761
all 762
s 256
* 764 5
s 765
= 254 766
imp 767 89
all 768
imp 769 89
* 1 766
+ 771 142
= 17 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 770 777
imp 778 89
imp 779 89
imp 763 780
imp 781 89
imp 782 89
imp 403 783
imp 784 89
imp 785 89
imp 386 786
imp 787 89
imp 788 89
all 789
imp 790 89
imp 791 89
all 792
imp 793 89
= 449 766
imp 795 89
all 796
imp 797 89
+ 771 127
= 17 799
imp 800 89
all 801
imp 802 89
imp 803 89
imp 798 804
imp 805 89
imp 806 89
imp 763 807
imp 808 89
imp 809 89
imp 403 810
imp 811 89
imp 812 89
imp 386 813
imp 814 89
imp 815 89
all 816
imp 817 89
imp 818 89
all 819
imp 820 89
imp 821 119
imp 794 822
all 823
all 824
imp 825 89
imp 754 826
imp 827 89
all 828
all 754
imp 386 89
imp 448 831
imp 832 89
imp 833 89
imp 403 834
imp 835 89
imp 836 89
imp 386 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
imp 403 89
imp 486 846
imp 847 89
imp 848 89
imp 403 849
imp 850 89
imp 851 89
imp 386 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
= 371 17
imp 861 89
all 862
imp 863 89
= 371 5
imp 865 89
all 866
imp 867 89
= 371 69
imp 869 89
all 870
imp 871 89
imp 868 872
imp 864 873
all 874
all 875
* 127 1
= 877 17
imp 878 89
all 879
imp 880 89
= 877 69
imp 882 89
all 883
imp 884 89
imp 881 885
all 886
all 887
all 888
imp 188 123
all 890
all 891
= 25 69
imp 893 89
all 894
imp 895 89
imp 868 896
all 897
all 898
= 8 127
imp 900 89
all 901
imp 902 89
= 59 17
imp 904 89
all 905
imp 906 89
imp 903 907
imp 868 908
all 909
imp 136 89
imp 910 911
imp 912 89
imp 913 89
imp 868 914
imp 915 89
imp 916 89
all 917
imp 918 89
all 919
all 920
imp 868 212
all 922
* 5 5
* 5 924
s 925
= 58 926
imp 927 89
all 928
imp 929 89
imp 868 930
all 931
* 127 17
* 933 59
* 163 70
= 934 935
all 936
all 937
all 938
all 939
= 371 142
imp 941 89
all 942
imp 943 89
= 8 142
imp 945 89
all 946
imp 947 89
= 59 255
imp 949 89
all 950
imp 951 89
imp 948 952
imp 868 953
all 954
= 25 127
imp 956 89
all 957
imp 958 89
* 183 255
s 960
* 961 5
* 276 255
s 963
* 964 1
s 965
= 962 966
imp 967 89
all 968
imp 969 89
imp 970 89
all 971
imp 972 89
imp 249 973
imp 959 974
imp 955 975
imp 944 976
all 977
all 978
all 979
all 980
s 70
* 5 982
+ 983 1
* 17 984
s 985
s 69
* 987 982
= 986 988
all 989
all 990
all 991
= 59 127
imp 993 89
all 994
imp 995 89
imp 219 996
imp 868 997
all 998
= 7 127
imp 1000 89
all 1001
imp 1002 89
* 6 142
s 1004
* 1005 1
* 338 17
s 1007
= 1006 1008
imp 1009 89
all 1010
imp 1011 89
imp 1003 1012
all 1013
imp 1014 89
all 1015
imp 1016 89
imp 999 1017
imp 864 1018
all 1019
all 1020
s 281
+ 933 5
* 1022 1023
+ 17 1024
* 1 1023
+ 1026 17
* 1027 276
+ 1028 5
= 1025 1029
all 1030
all 1031
all 1032
all 1033
* 338 1
= 1035 5
imp 1036 89
all 1037
imp 1038 89
+ 255 5
= 1040 344
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 342 1045
imp 1046 89
imp 1039 1047
imp 351 1048
all 1049
all 1050
all 1051
all 1052
all 1053
= 371 127
imp 1055 89
all 1056
imp 1057 89
= 59 142
imp 1059 89
all 1060
imp 1061 89
imp 903 1062
imp 868 1063
all 1064
= 5 344
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
imp 342 1070
imp 1071 89
= 184 255
imp 1073 89
all 1074
imp 1075 89
* 183 597
s 1077
= 7 1078
imp 1079 89
all 1080
imp 1081 89
* 1 1078
+ 1083 5
= 545 1084
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1082 1089
imp 1090 89
= 127 1084
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 1082 1096
imp 1097 89
imp 1091 1098
imp 1076 1099
all 1100
all 1101
imp 1102 89
imp 1072 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 903 1108
imp 1065 1109
imp 1058 1110
all 1111
all 1112
all 1113
all 1114
imp 322 948
all 1116
all 1117
all 1118
all 1119
= 143 5
imp 1121 89
all 1122
imp 1123 89
* 183 142
s 1125
= 7 1126
imp 1127 89
all 1128
imp 1129 89
* 1 1126
+ 1131 5
= 127 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1130 1137
imp 1138 89
imp 1091 1139
imp 1076 1140
all 1141
all 1142
imp 1143 89
all 1144
imp 1145 89
imp 1124 1146
imp 910 1147
imp 868 1148
all 1149
all 1150
all 1151
all 1152
s 261
= 449 1154
imp 1155 89
all 1156
imp 1157 89
* 1 1154
+ 1159 127
= 17 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1158 1165
imp 1166 89
= 184 597
imp 1168 89
all 1169
imp 1170 89
* 183 545
s 1172
= 7 1173
imp 1174 89
all 1175
imp 1176 89
* 1 1173
+ 1178 5
= 685 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
imp 1177 1184
imp 1185 89
imp 1186 322
imp 1171 1187
all 1188
all 1189
imp 1190 89
imp 1167 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
all 1199
all 1200
all 1201
all 1202
* 183 685
s 1204
= 7 1205
imp 1206 89
all 1207
imp 1208 89
* 1 1205
+ 1210 5
= 588 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 1209 1216
imp 1217 89
imp 1218 1091
imp 1076 1219
all 1220
all 1221
= 184 127
imp 1223 89
all 1224
imp 1225 89
= 255 1132
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1130 1231
imp 1232 89
imp 1233 1091
imp 1226 1234
imp 1222 1235
all 1236
all 1237
all 1238
all 1239
all 1240
all 1241
all 1242
= 405 546
imp 1244 89
all 1245
imp 1246 89
imp 1247 444
all 1248
all 1249
all 1250
* 556 5
s 1252
= 449 1253
imp 1254 89
all 1255
imp 1256 89
* 1 1253
+ 1258 127
= 17 1259
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
imp 1257 1264
imp 1265 89
imp 1266 89
imp 1251 1267
imp 1268 89
imp 1269 89
imp 403 1270
imp 1271 89
imp 1272 89
imp 386 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
s 755
= 405 1282
imp 1283 89
all 1284
imp 1285 89
imp 1286 444
all 1287
all 1288
all 1289
+ 127 142
s 1291
+ 1292 1
s 764
* 1294 5
s 1295
= 1293 1296
imp 1297 89
all 1298
imp 1299 89
* 1 1296
+ 1301 1291
= 17 1302
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 1300 1307
imp 1308 89
imp 1309 89
imp 1290 1310
imp 1311 89
imp 1312 89
imp 403 1313
imp 1314 89
imp 1315 89
imp 386 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 750 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1281 1330
all 1331
all 1332
imp 1281 89
all 1334
imp 1335 89
all 1336
= 405 545
imp 1338 89
all 1339
imp 1340 89
imp 1341 444
all 1342
all 1343
all 1344
imp 1167 89
imp 1345 1346
imp 1347 89
imp 1348 89
imp 403 1349
imp 1350 89
imp 1351 89
imp 386 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
all 1363
imp 996 907
imp 1062 1365
all 1366
imp 1367 89
imp 907 1368
imp 1369 89
imp 1370 89
imp 996 1371
imp 1372 89
imp 1062 907
imp 996 1374
all 1375
imp 1376 89
imp 996 1377
imp 1378 89
imp 1379 89
imp 907 1380
imp 1381 89
imp 1373 1382
all 1383
all 1384
all 1385
imp 231 89
all 1387
imp 1388 89
imp 1389 206
all 1390
= 877 18
imp 1392 89
all 1393
imp 1394 89
= 877 5
imp 1396 89
all 1397
imp 1398 89
imp 1395 1399
imp 881 1400
all 1401
all 1402
all 1403
imp 1395 881
imp 1399 1405
all 1406
all 1407
all 1408
+ 17 163
+ 0 877
= 1410 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
= 70 5
imp 1419 89
all 1420
imp 1421 89
imp 1418 1422
all 1423
all 1424
* 255 5
+ 142 1426
* 255 1
+ 127 1428
= 1427 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
+ 127 1426
+ 17 1428
= 1437 1438
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
= 1427 1438
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1445 1452
imp 1436 1453
all 1454
all 1455
all 1456
all 1457
* 142 5
+ 127 1459
* 142 1
+ 17 1461
= 1460 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
+ 17 1459
+ 127 1461
= 1470 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1469 1478
all 1479
all 1480
all 1481
= 1461 127
imp 1483 89
all 1484
imp 1485 89
imp 1469 1445
imp 1486 1487
all 1488
all 1489
all 1490
all 1491
imp 1422 1418
all 1493
all 1494
imp 952 907
imp 1062 1496
all 1497
imp 1498 89
imp 1062 1499
imp 1500 89
imp 1501 89
imp 996 1502
imp 1503 89
imp 996 1496
all 1505
imp 1506 89
imp 1062 1507
imp 1508 89
imp 1509 89
imp 907 1510
imp 1511 89
imp 1504 1512
imp 1436 1513
all 1514
all 1515
all 1516
all 1517
+ 142 127
s 1519
+ 1520 1
= 1521 1296
imp 1522 89
all 1523
imp 1524 89
+ 1301 1519
= 17 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 1525 1531
imp 1532 89
imp 1533 89
imp 1290 1534
imp 1535 89
imp 1536 89
imp 403 1537
imp 1538 89
imp 1539 89
imp 386 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 821 1548
imp 723 1549
all 1550
all 1551
all 1552
+ 256 1
= 1554 600
imp 1555 89
all 1556
imp 1557 89
+ 605 255
= 17 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1558 1564
imp 1565 89
imp 1566 89
imp 596 1567
imp 1568 89
imp 1569 89
imp 403 1570
imp 1571 89
imp 1572 89
imp 386 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
= 254 640
imp 1582 89
all 1583
imp 1584 89
+ 645 142
= 17 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 1585 1591
imp 1592 89
imp 1593 89
imp 637 1594
imp 1595 89
imp 1596 89
imp 403 1597
imp 1598 89
imp 1599 89
imp 386 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
s 629
= 405 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 444
all 1614
all 1615
all 1616
s 638
* 1618 5
s 1619
= 449 1620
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
imp 403 1637
imp 1638 89
imp 1639 89
imp 386 1640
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
+ 1657 685
s 1658
= 405 1659
imp 1660 89
all 1661
imp 1662 89
imp 1663 444
all 1664
all 1665
all 1666
* 545 142
* 597 127
+ 1668 1669
s 1670
+ 1671 1
+ 685 255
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
imp 403 1694
imp 1695 89
imp 1696 89
imp 386 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
s 1659
= 405 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 444
all 1711
all 1712
all 1713
* 545 127
* 597 1519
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
imp 403 1739
imp 1740 89
imp 1741 89
imp 386 1742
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
imp 821 1753
imp 723 1754
all 1755
all 1756
all 1757
imp 821 1758
imp 723 1759
all 1760
all 1761
all 1762
imp 907 907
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
imp 1003 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 868 1784
all 1785
all 1786
= 17 0
= 1 127
imp 1788 1789
+ 877 5
= 1791 142
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1003 1796
imp 1797 89
imp 1058 1798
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
imp 249 1816
imp 1817 89
imp 864 1818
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
+ 933 1
= 1833 142
imp 1834 89
imp 1832 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1058 1840
imp 1841 89
imp 1828 1842
imp 1843 89
imp 1778 1844
all 1845
all 1846
all 1847
all 1848
imp 1808 206
imp 864 1781
imp 1851 89
imp 1850 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
all 1857
all 1858
= 449 255
imp 1860 89
all 1861
imp 1862 89
* 142 127
+ 1864 17
= 1865 255
imp 1866 89
imp 1863 1867
imp 1868 89
= 7 255
imp 1870 89
all 1871
imp 1872 89
+ 1459 1
= 1874 255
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
imp 1058 1893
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
+ 142 877
= 1410 1905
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
+ 1461 17
= 1924 127
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 1923 1929
imp 1930 89
imp 944 1931
imp 1932 89
imp 1919 1933
imp 1934 89
imp 952 1374
all 1936
imp 1937 89
imp 996 1938
imp 1939 89
imp 1940 89
imp 1062 1941
imp 1942 89
imp 1512 1943
imp 1935 1944
all 1945
all 1946
all 1947
all 1948
imp 1373 89
all 1950
imp 1951 89
imp 959 1952
all 1953
all 1954
all 1955
all 1952
all 1957
imp 1422 1399
imp 881 1959
all 1960
all 1961
all 1962
* 933 1
= 1964 163
imp 1965 89
all 1966
imp 1967 89
imp 1422 1968
all 1969
all 1970
all 1971
imp 1788 89
imp 1968 1422
imp 1973 1974
all 1975
all 1976
all 1977
= 877 255
imp 1979 89
all 1980
imp 1981 89
= 877 142
imp 1983 89
all 1984
imp 1985 89
= 59 597
imp 1987 89
all 1988
imp 1989 89
imp 952 1062
imp 1990 1991
all 1992
imp 1993 89
imp 1986 1994
imp 1995 89
imp 1996 89
imp 1982 1997
imp 1998 89
* 17 255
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
imp 119 1422
all 2023
all 2024
imp 907 514
imp 996 2026
all 2027
= 55 17
imp 2029 89
all 2030
imp 2031 89
= 59 51
imp 2033 89
all 2034
imp 2035 89
imp 907 2036
imp 996 2037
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
imp 996 514
imp 907 2049
all 2050
= 59 933
imp 2052 89
all 2053
imp 2054 89
imp 2055 996
imp 996 2055
imp 2057 89
imp 2056 2058
imp 2059 89
imp 2051 2060
all 2061
all 2062
all 2063
imp 1062 2026
all 2065
imp 2028 2066
imp 881 2067
all 2068
all 2069
all 2070
imp 952 2049
all 2072
= 59 1864
imp 2074 89
all 2075
imp 2076 89
imp 2077 907
imp 952 2078
all 2079
imp 2080 89
imp 2055 2081
imp 2082 89
imp 2083 89
imp 1062 2084
imp 2085 89
imp 1943 2086
imp 2073 2087
all 2088
all 2089
all 2090
all 2091
imp 207 123
imp 1422 2093
all 2094
all 2095
= 48 5
imp 2097 89
all 2098
imp 2099 89
imp 2100 206
all 2101
imp 907 119
imp 1422 2103
all 2104
all 2105
imp 2036 514
all 2107
imp 2028 2051
all 2109
all 2110
imp 1062 514
imp 996 2112
all 2113
imp 907 2112
all 2115
imp 2114 2116
imp 1469 2117
all 2118
all 2119
all 2120
imp 821 2028
imp 723 2122
all 2123
all 2124
all 2125
= 405 1657
imp 2127 89
all 2128
imp 2129 89
imp 2130 444
all 2131
all 2132
all 2133
+ 598 1
* 755 5
s 2136
= 2135 2137
imp 2138 89
all 2139
imp 2140 89
* 1 2137
+ 2142 597
= 17 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2141 2148
imp 2149 89
imp 2150 89
imp 2134 2151
imp 2152 89
imp 2153 89
imp 403 2154
imp 2155 89
imp 2156 89
imp 386 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
v n10
= 405 2166
imp 2167 89
all 2168
imp 2169 89
imp 2170 444
all 2171
all 2172
all 2173
* 546 5
s 2175
= 1554 2176
imp 2177 89
all 2178
imp 2179 89
* 1 2176
+ 2181 255
= 17 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2180 2187
imp 2188 89
imp 2189 89
imp 2174 2190
imp 2191 89
imp 2192 89
imp 403 2193
imp 2194 89
imp 2195 89
imp 386 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
+ 2166 1657
= 405 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 444
all 2210
all 2211
all 2212
+ 545 685
s 2214
* 2215 5
s 2216
= 254 2217
imp 2218 89
all 2219
imp 2220 89
* 1 2217
+ 2222 142
= 17 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2221 2228
imp 2229 89
imp 2230 89
imp 2213 2231
imp 2232 89
imp 2233 89
imp 403 2234
imp 2235 89
imp 2236 89
imp 386 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 952 1365
all 2246
imp 2247 89
imp 907 2248
imp 2249 89
imp 2250 89
imp 1062 2251
imp 2252 89
imp 1943 2253
imp 2245 2254
imp 2204 2255
imp 2165 2256
all 2257
all 2258
all 2259
all 2260
all 2261
all 2262
v n12
* 545 2264
+ 1657 2265
= 405 2266
imp 2267 89
all 2268
imp 2269 89
imp 2270 444
all 2271
all 2272
all 2273
* 142 588
+ 685 2275
s 2276
* 2277 5
s 2278
= 449 2279
imp 2280 89
all 2281
imp 2282 89
* 1 2279
+ 2284 127
= 17 2285
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
imp 2283 2290
imp 2291 89
imp 2292 89
imp 2274 2293
imp 2294 89
imp 2295 89
imp 403 2296
imp 2297 89
imp 2298 89
imp 386 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 907 1062
imp 1990 2308
all 2309
imp 2310 89
imp 1399 2311
imp 2312 89
imp 2313 89
imp 1982 2314
imp 2315 89
imp 2307 2316
all 2317
* 546 2264
+ 1657 2319
= 405 2320
imp 2321 89
all 2322
imp 2323 89
imp 2324 444
all 2325
all 2326
all 2327
* 253 588
+ 685 2329
s 2330
* 2331 5
s 2332
= 449 2333
imp 2334 89
all 2335
imp 2336 89
* 1 2333
+ 2338 127
= 17 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2337 2344
imp 2345 89
imp 2346 89
imp 2328 2347
imp 2348 89
imp 2349 89
imp 403 2350
imp 2351 89
imp 2352 89
imp 386 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 2316
all 2362
imp 2318 2363
all 2364
* 0 1657
+ 2166 2366
= 405 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 444
all 2372
all 2373
all 2374
* 0 685
+ 545 2376
s 2377
* 2378 5
s 2379
= 449 2380
imp 2381 89
all 2382
imp 2383 89
* 1 2380
+ 2385 127
= 17 2386
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 2384 2391
imp 2392 89
imp 2393 89
imp 2375 2394
imp 2395 89
imp 2396 89
imp 403 2397
imp 2398 89
imp 2399 89
imp 386 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
= 70 142
imp 2409 89
all 2410
imp 2411 89
imp 907 996
imp 952 2413
all 2414
imp 2415 89
imp 1422 2416
imp 2417 89
imp 2418 89
imp 2412 2419
imp 2420 89
imp 2408 2421
all 2422
ind 2318
= 449 2176
imp 2425 89
all 2426
imp 2427 89
+ 2181 127
= 17 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2428 2434
imp 2435 89
imp 2436 89
imp 2174 2437
imp 2438 89
imp 2439 89
imp 403 2440
imp 2441 89
imp 2442 89
imp 386 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
= 449 2137
imp 2452 89
all 2453
imp 2454 89
+ 2142 127
= 17 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2455 2461
imp 2462 89
imp 2463 89
imp 2134 2464
imp 2465 89
imp 2466 89
imp 403 2467
imp 2468 89
imp 2469 89
imp 386 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
= 127 1
imp 2478 2479
imp 2165 2480
= 405 2264
imp 2482 89
all 2483
imp 2484 89
imp 2485 444
all 2486
all 2487
all 2488
* 629 5
s 2490
= 254 2491
imp 2492 89
all 2493
imp 2494 89
* 1 2491
+ 2496 142
= 17 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2495 2502
imp 2503 89
imp 2504 89
imp 2489 2505
imp 2506 89
imp 2507 89
imp 403 2508
imp 2509 89
imp 2510 89
imp 386 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
= 449 2491
imp 2520 89
all 2521
imp 2522 89
+ 2496 127
= 17 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 2523 2529
imp 2530 89
imp 2531 89
imp 2489 2532
imp 2533 89
imp 2534 89
imp 403 2535
imp 2536 89
imp 2537 89
imp 386 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 119
imp 2519 2547
all 2548
hyp
spec 754 142 2550
spec 2549 17 2551
spec 2481 1 2552
mp 2204 2553 2550
= 405 597
imp 2555 89
all 2556
imp 2557 89
imp 2558 444
all 2559
all 2560
all 2561
* 276 5
s 2563
= 254 2564
imp 2565 89
all 2566
imp 2567 89
* 1 2564
+ 2569 142
= 17 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2568 2575
imp 2576 89
imp 2577 89
imp 2562 2578
imp 2579 89
imp 2580 89
imp 403 2581
imp 2582 89
imp 2583 89
imp 386 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
* 0 255
+ 142 2593
* 0 597
+ 255 2595
= 2596 1
+ 142 0
add0 142
law 2599
+ 255 1
= 2596 2601
spec 49 255 2550
refl 2594
law 2604
subst 2602 2593 0 2603 2605
subst 2597 2598 142 2600 2606
subst 2592 2594 142 2607 2550
mp 2451 2554 2608
subst 2316 17 1 2609 2550
intro 2610
gen 2611
mp 2423 2424 2612
v n13
* 685 2614
+ 2264 2615
= 405 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 444
all 2621
all 2622
all 2623
* 255 2166
+ 588 2625
s 2626
* 2627 5
s 2628
= 449 2629
imp 2630 89
all 2631
imp 2632 89
* 1 2629
+ 2634 127
= 17 2635
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
imp 2633 2640
imp 2641 89
imp 2642 89
imp 2624 2643
imp 2644 89
imp 2645 89
imp 403 2646
imp 2647 89
imp 2648 89
imp 386 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
* 5 597
+ 255 2660
spec 1363 2661 2550
= 1461 597
imp 2663 89
all 2664
imp 2665 89
= 1461 17
imp 2667 89
all 2668
imp 2669 89
= 59 545
imp 2671 89
all 2672
imp 2673 89
imp 996 952
imp 2674 2675
all 2676
imp 2677 89
imp 2670 2678
imp 2679 89
imp 2680 89
imp 2666 2681
imp 2682 89
= 1461 5
imp 2684 89
all 2685
imp 2686 89
imp 907 952
imp 2674 2688
all 2689
imp 2690 89
imp 2687 2691
imp 2692 89
imp 2693 89
imp 2666 2694
imp 2695 89
+ 2616 2614
= 405 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 444
all 2702
all 2703
all 2704
+ 2626 2166
s 2706
* 2707 5
s 2708
= 254 2709
imp 2710 89
all 2711
imp 2712 89
* 1 2709
+ 2714 142
= 17 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2713 2720
imp 2721 89
imp 2722 89
imp 2705 2723
imp 2724 89
imp 2725 89
imp 403 2726
imp 2727 89
imp 2728 89
imp 386 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
= 405 2614
imp 2738 89
all 2739
imp 2740 89
imp 2741 444
all 2742
all 2743
all 2744
+ 755 1
s 2166
* 2747 5
s 2748
= 2746 2749
imp 2750 89
all 2751
imp 2752 89
* 1 2749
+ 2754 685
= 17 2755
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 2753 2760
imp 2761 89
imp 2762 89
imp 2745 2763
imp 2764 89
imp 2765 89
imp 403 2766
imp 2767 89
imp 2768 89
imp 386 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
v n14
= 405 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 444
all 2783
all 2784
all 2785
+ 629 1
s 1657
* 2788 5
s 2789
= 2787 2790
imp 2791 89
all 2792
imp 2793 89
* 1 2790
+ 2795 588
= 17 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 2794 2801
imp 2802 89
imp 2803 89
imp 2786 2804
imp 2805 89
imp 2806 89
imp 403 2807
imp 2808 89
imp 2809 89
imp 386 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
* 588 2778
+ 2614 2819
= 405 2820
imp 2821 89
all 2822
imp 2823 89
imp 2824 444
all 2825
all 2826
all 2827
* 597 1657
+ 2166 2829
s 2830
* 2831 5
s 2832
= 254 2833
imp 2834 89
all 2835
imp 2836 89
* 1 2833
+ 2838 142
= 17 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 2837 2844
imp 2845 89
imp 2846 89
imp 2828 2847
imp 2848 89
imp 2849 89
imp 403 2850
imp 2851 89
imp 2852 89
imp 386 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
+ 2820 2778
= 405 2862
imp 2863 89
all 2864
imp 2865 89
imp 2866 444
all 2867
all 2868
all 2869
+ 2830 1657
s 2871
* 2872 5
s 2873
= 1554 2874
imp 2875 89
all 2876
imp 2877 89
* 1 2874
+ 2879 255
= 17 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2878 2885
imp 2886 89
imp 2887 89
imp 2870 2888
imp 2889 89
imp 2890 89
imp 403 2891
imp 2892 89
imp 2893 89
imp 386 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
= 59 685
imp 2903 89
all 2904
imp 2905 89
imp 2906 1365
all 2907
imp 2908 89
imp 907 2909
imp 2910 89
imp 2911 89
imp 2674 2912
imp 2913 89
imp 2906 1374
all 2915
imp 2916 89
imp 996 2917
imp 2918 89
imp 2919 89
imp 2674 2920
imp 2921 89
imp 2914 2922
imp 2902 2923
imp 2861 2924
imp 2818 2925
v n15
= 405 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 444
all 2932
all 2933
all 2934
+ 2747 1
s 2264
* 2937 5
s 2938
= 2936 2939
imp 2940 89
all 2941
imp 2942 89
* 1 2939
+ 2944 2166
= 17 2945
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 2943 2950
imp 2951 89
imp 2952 89
imp 2935 2953
imp 2954 89
imp 2955 89
imp 403 2956
imp 2957 89
imp 2958 89
imp 386 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
* 2166 2927
+ 2778 2968
= 405 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 444
all 2974
all 2975
all 2976
s 2266
* 2978 5
s 2979
= 1554 2980
imp 2981 89
all 2982
imp 2983 89
* 1 2980
+ 2985 255
= 17 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 2984 2991
imp 2992 89
imp 2993 89
imp 2977 2994
imp 2995 89
imp 2996 89
imp 403 2997
imp 2998 89
imp 2999 89
imp 386 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
+ 2969 2927
= 405 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 444
all 3014
all 3015
all 3016
+ 2266 2264
s 3018
* 3019 5
s 3020
= 254 3021
imp 3022 89
all 3023
imp 3024 89
* 1 3021
+ 3026 142
= 17 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3025 3032
imp 3033 89
imp 3034 89
imp 3017 3035
imp 3036 89
imp 3037 89
imp 403 3038
imp 3039 89
imp 3040 89
imp 386 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
= 59 588
imp 3050 89
all 3051
imp 3052 89
imp 3053 1374
all 3054
imp 3055 89
imp 996 3056
imp 3057 89
imp 3058 89
imp 2906 3059
imp 3060 89
imp 3053 1365
all 3062
imp 3063 89
imp 907 3064
imp 3065 89
imp 3066 89
imp 2906 3067
imp 3068 89
imp 3061 3069
imp 3049 3070
imp 3008 3071
imp 2967 3072
all 3073
v n16
= 405 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 444
all 3080
all 3081
all 3082
+ 2788 1
s 2614
* 3085 5
s 3086
= 3084 3087
imp 3088 89
all 3089
imp 3090 89
* 1 3087
+ 3092 1657
= 17 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3091 3098
imp 3099 89
imp 3100 89
imp 3083 3101
imp 3102 89
imp 3103 89
imp 403 3104
imp 3105 89
imp 3106 89
imp 386 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
* 1657 3075
+ 2927 3116
= 405 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 444
all 3122
all 3123
all 3124
s 2616
* 3126 5
s 3127
= 1554 3128
imp 3129 89
all 3130
imp 3131 89
* 1 3128
+ 3133 255
= 17 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 3132 3139
imp 3140 89
imp 3141 89
imp 3125 3142
imp 3143 89
imp 3144 89
imp 403 3145
imp 3146 89
imp 3147 89
imp 386 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
+ 3117 3075
= 405 3157
imp 3158 89
all 3159
imp 3160 89
imp 3161 444
all 3162
all 3163
all 3164
s 2697
* 3166 5
s 3167
= 254 3168
imp 3169 89
all 3170
imp 3171 89
* 1 3168
+ 3173 142
= 17 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 3172 3179
imp 3180 89
imp 3181 89
imp 3165 3182
imp 3183 89
imp 3184 89
imp 403 3185
imp 3186 89
imp 3187 89
imp 386 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
= 59 2166
imp 3197 89
all 3198
imp 3199 89
imp 3200 1374
all 3201
imp 3202 89
imp 996 3203
imp 3204 89
imp 3205 89
imp 3053 3206
imp 3207 89
imp 3200 1365
all 3209
imp 3210 89
imp 907 3211
imp 3212 89
imp 3213 89
imp 3053 3214
imp 3215 89
imp 3208 3216
imp 3196 3217
imp 3156 3218
imp 3115 3219
all 3220
all 3221
v n17
= 405 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 444
all 3228
all 3229
all 3230
s 2778
* 3232 5
s 3233
= 2135 3234
imp 3235 89
all 3236
imp 3237 89
* 1 3234
+ 3239 597
= 17 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3238 3245
imp 3246 89
imp 3247 89
imp 3231 3248
imp 3249 89
imp 3250 89
imp 403 3251
imp 3252 89
imp 3253 89
imp 386 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
* 2264 3223
+ 3075 3263
= 405 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 444
all 3269
all 3270
all 3271
s 2820
* 3273 5
s 3274
= 1554 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 255
= 17 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
imp 3288 89
imp 3272 3289
imp 3290 89
imp 3291 89
imp 403 3292
imp 3293 89
imp 3294 89
imp 386 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
+ 3264 3223
= 405 3304
imp 3305 89
all 3306
imp 3307 89
imp 3308 444
all 3309
all 3310
all 3311
s 2862
* 3313 5
s 3314
= 254 3315
imp 3316 89
all 3317
imp 3318 89
* 1 3315
+ 3320 142
= 17 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 3319 3326
imp 3327 89
imp 3328 89
imp 3312 3329
imp 3330 89
imp 3331 89
imp 403 3332
imp 3333 89
imp 3334 89
imp 386 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 2254
imp 3303 3344
imp 3262 3345
all 3346
all 3347
all 3348
v n18
= 405 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 444
all 3355
all 3356
all 3357
s 2927
* 3359 5
s 3360
= 2135 3361
imp 3362 89
all 3363
imp 3364 89
* 1 3361
+ 3366 597
= 17 3367
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 3365 3372
imp 3373 89
imp 3374 89
imp 3358 3375
imp 3376 89
imp 3377 89
imp 403 3378
imp 3379 89
imp 3380 89
imp 386 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
+ 2166 3350
= 405 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 444
all 3395
all 3396
all 3397
+ 545 2927
s 3399
* 3400 5
s 3401
= 254 3402
imp 3403 89
all 3404
imp 3405 89
* 1 3402
+ 3407 142
= 17 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3406 3413
imp 3414 89
imp 3415 89
imp 3398 3416
imp 3417 89
imp 3418 89
imp 403 3419
imp 3420 89
imp 3421 89
imp 386 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 2254
imp 2204 3431
imp 3389 3432
all 3433
all 3434
all 3435
all 3436
* 17 545
+ 597 3438
spec 2262 545 2550
spec 3437 3439 3440
spec 3349 255 3441
spec 3222 1 3442
spec 3074 5 3443
spec 2926 127 3444
mp 2777 3445 2550
mp 2657 3446 2550
= 1554 2564
imp 3448 89
all 3449
imp 3450 89
+ 2569 255
= 17 3452
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 3451 3457
imp 3458 89
imp 3459 89
imp 2562 3460
imp 3461 89
imp 3462 89
imp 403 3463
imp 3464 89
imp 3465 89
imp 386 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
+ 597 1172
+ 3439 545
* 276 685
+ 545 3477
= 3478 1
+ 597 545
+ 3438 3480
* 127 685
+ 545 3482
+ 3483 685
= 1 3484
= 3484 1
+ 3438 597
+ 3487 545
+ 3482 545
+ 3489 1
+ 545 1
+ 3482 3491
= 3490 3492
+ 2275 5
+ 3494 1
+ 2275 8
= 3495 3496
all 3497
spec 23 3438 2550
spec 3498 597 3499
spec 3493 545 3500
+ 1 685
= 3484 3502
+ 1 545
= 3491 3504
spec 15 597 2550
spec 3505 3438 3506
refl 3476
law 3508
subst 3503 3439 3487 3507 3509
subst 3486 3488 3481 3501 3510
subst 3485 3476 3481 3511 3509
+ 3438 545
+ 597 3513
+ 3482 1
+ 545 3515
= 3516 3492
+ 685 8
+ 685 1
+ 5 3519
= 3518 3520
all 3521
spec 34 597 2550
spec 3522 3438 3523
spec 3517 545 3524
= 3478 3491
= 3477 1
+ 51 17
* 3528 545
+ 51 127
* 3530 685
= 3531 1
+ 545 3438
= 3519 3502
spec 15 545 2550
spec 3534 3438 3535
* 51 545
+ 3537 3438
* 51 685
+ 3539 3482
+ 1 3482
= 3540 3541
spec 56 545 2550
refl 3538
law 3544
subst 3542 3537 545 3543 3545
* 3530 1
+ 55 877
= 3547 3548
+ 51 5
* 3550 1
+ 55 59
= 3551 3552
all 3553
spec 80 51 2550
spec 3554 17 3555
spec 3549 545 3556
subst 3532 3538 3533 3546 3557
subst 3532 3533 3513 3536 3558
* 1 685
= 3477 3560
= 276 1
+ 17 51
+ 1 127
= 128 3564
spec 15 17 2550
spec 3565 51 3566
+ 127 51
= 1 3568
= 3568 1
+ 17 0
s 3571
+ 127 0
s 3573
= 3574 208
add0 17
law 3576
refl 3572
law 3578
subst 3575 3571 17 3577 3579
addS 17 0
law 3581
subst 3570 3572 183 3580 3582
refl 3563
law 3584
subst 3569 3563 183 3583 3585
subst 3562 3563 3528 3567 3586
refl 1172
law 3588
subst 3561 183 3528 3587 3589
subst 3527 3529 3513 3559 3590
refl 3475
law 3592
subst 3526 1172 3513 3591 3593
subst 3479 3514 3481 3525 3594
subst 3479 3481 3476 3512 3595
subst 3474 3475 3476 3596 2550
mp 2737 3447 3597
= 449 2833
imp 3599 89
all 3600
imp 3601 89
+ 2838 127
= 17 3603
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
imp 3602 3608
imp 3609 89
imp 3610 89
imp 2828 3611
imp 3612 89
imp 3613 89
imp 403 3614
imp 3615 89
imp 3616 89
imp 386 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
= 1428 545
imp 3626 89
all 3627
imp 3628 89
= 1428 5
imp 3630 89
all 3631
imp 3632 89
imp 907 1990
imp 2906 3634
all 3635
imp 3636 89
imp 3633 3637
imp 3638 89
imp 3639 89
imp 3629 3640
imp 3641 89
imp 3625 3642
spec 3643 1 2550
mp 2657 3644 2550
mp 2696 3598 3645
mp 2683 2550 3646
intro 3647
gen 3648
mp 2659 2662 3649
intro 3650
dne 3651
intro 3652
gen 3653
intro 3654
gen 3655
mp 2365 2613 3656
intro 3657
intro 3658
intro 3659
gen 3660
gen 3661
gen 3662
gen 3663
gen 3664
intro 3665
= 142 0
imp 3667 89
= 255 208
imp 3669 89
all 3670
spec 213 142 2550
mp 3668 3672 2550
= 70 255
imp 3674 89
all 3675
imp 3676 89
= 70 127
imp 3678 89
all 3679
imp 3680 89
imp 1062 996
imp 1990 3682
all 3683
imp 3684 89
imp 3681 3685
imp 3686 89
imp 3687 89
imp 3677 3688
imp 3689 89
spec 1363 1 2550
= 877 597
imp 3692 89
all 3693
imp 3694 89
imp 2674 1991
all 3696
imp 3697 89
imp 1986 3698
imp 3699 89
imp 3700 89
imp 3695 3701
imp 3702 89
= 405 3232
imp 3704 89
all 3705
imp 3706 89
imp 3707 444
all 3708
all 3709
all 3710
s 2788
* 3712 5
s 3713
= 449 3714
imp 3715 89
all 3716
imp 3717 89
* 1 3714
+ 3719 127
= 17 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 3718 3725
imp 3726 89
imp 3727 89
imp 3711 3728
imp 3729 89
imp 3730 89
imp 403 3731
imp 3732 89
imp 3733 89
imp 386 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
spec 1363 546 2550
= 1461 545
imp 3746 89
all 3747
imp 3748 89
= 1461 255
imp 3750 89
all 3751
imp 3752 89
imp 1990 952
imp 2906 3754
all 3755
imp 3756 89
imp 3753 3757
imp 3758 89
imp 3759 89
imp 3749 3760
imp 3761 89
imp 2906 952
imp 1990 3763
all 3764
imp 3765 89
imp 3749 3766
imp 3767 89
imp 3768 89
imp 3753 3769
imp 3770 89
imp 3053 907
imp 2674 3772
all 3773
imp 3774 89
imp 2906 3775
imp 3776 89
imp 3777 89
imp 1990 3778
imp 3779 89
imp 2674 907
imp 3053 3781
all 3782
imp 3783 89
imp 1990 3784
imp 3785 89
imp 3786 89
imp 2906 3787
imp 3788 89
imp 3780 3789
imp 2906 907
imp 996 3791
all 3792
imp 3793 89
imp 2674 3794
imp 3795 89
imp 3796 89
imp 907 3797
imp 3798 89
imp 2914 3799
all 3800
spec 1385 142 2550
spec 3801 597 3802
spec 3790 127 3803
* 597 5
= 1461 3805
imp 3806 89
all 3807
imp 3808 89
* 545 17
= 59 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 3763
all 3815
imp 3816 89
imp 3749 3817
imp 3818 89
imp 3819 89
imp 3809 3820
imp 3821 89
* 685 5
+ 3810 3823
* 685 1
+ 597 3825
= 3824 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
* 685 127
* 588 5
+ 3834 3835
* 588 1
+ 545 3837
= 3836 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
= 59 3834
imp 3846 89
all 3847
imp 3848 89
imp 3849 3772
all 3850
imp 3851 89
imp 2906 3852
imp 3853 89
imp 3854 89
imp 3814 3855
imp 3856 89
imp 3857 3780
imp 3845 3858
* 588 142
* 2166 5
+ 3860 3861
* 2166 1
+ 127 3863
= 3862 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
= 59 3860
imp 3872 89
all 3873
imp 3874 89
imp 3200 907
imp 3875 3876
all 3877
imp 3878 89
imp 3053 3879
imp 3880 89
imp 3881 89
imp 3849 3882
imp 3883 89
imp 996 3876
all 3885
imp 3886 89
imp 3053 3887
imp 3888 89
imp 3889 89
imp 907 3890
imp 3891 89
imp 3884 3892
imp 3871 3893
all 3894
* 1657 5
+ 142 3896
* 1657 1
+ 127 3898
= 3897 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
= 59 1657
imp 3907 89
all 3908
imp 3909 89
imp 3910 907
imp 1062 3911
all 3912
imp 3913 89
imp 3200 3914
imp 3915 89
imp 3916 89
imp 996 3917
imp 3918 89
imp 996 3911
all 3920
imp 3921 89
imp 3200 3922
imp 3923 89
imp 3924 89
imp 907 3925
imp 3926 89
imp 3919 3927
imp 3906 3928
all 3929
all 3930
spec 1517 597 2550
spec 3931 1428 3932
spec 3895 142 3933
spec 3859 127 3934
+ 3805 3810
* 545 1
+ 255 3937
= 3936 3938
imp 3939 89
all 3940
imp 3941 89
spec 3831 5 2550
+ 1428 3805
* 597 0
+ 142 3945
= 3944 3946
spec 3940 0 2550
* 545 0
+ 1 3949
= 3936 3950
* 1 255
+ 3805 3952
= 1 255
+ 2778 685
s 3955
= 405 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 444
all 3961
all 3962
all 3963
+ 3860 3482
s 3965
+ 3966 1
+ 1657 255
s 3968
s 3969
* 3970 5
s 3971
= 3967 3972
imp 3973 89
all 3974
imp 3975 89
* 1 3972
+ 3977 3965
= 17 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3976 3983
imp 3984 89
imp 3985 89
imp 3964 3986
imp 3987 89
imp 3988 89
imp 403 3989
imp 3990 89
imp 3991 89
imp 386 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
+ 546 1
= 4001 3972
imp 4002 89
all 4003
imp 4004 89
+ 3977 545
= 17 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
imp 4005 4011
imp 4012 89
imp 4013 89
imp 3964 4014
imp 4015 89
imp 4016 89
imp 403 4017
imp 4018 89
imp 4019 89
imp 386 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
+ 2927 588
s 4029
= 405 4030
imp 4031 89
all 4032
imp 4033 89
imp 4034 444
all 4035
all 4036
all 4037
+ 2264 597
s 4039
s 4040
* 4041 5
s 4042
= 2746 4043
imp 4044 89
all 4045
imp 4046 89
* 1 4043
+ 4048 685
= 17 4049
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 4047 4054
imp 4055 89
imp 4056 89
imp 4038 4057
imp 4058 89
imp 4059 89
imp 403 4060
imp 4061 89
imp 4062 89
imp 386 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
= 449 4043
imp 4072 89
all 4073
imp 4074 89
+ 4048 127
= 17 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 4075 4081
imp 4082 89
imp 4083 89
imp 4038 4084
imp 4085 89
imp 4086 89
imp 403 4087
imp 4088 89
imp 4089 89
imp 386 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
= 255 1
imp 4098 4099
imp 4071 4100
+ 3075 2166
s 4102
= 405 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 444
all 4108
all 4109
all 4110
+ 2614 545
s 4112
s 4113
* 4114 5
s 4115
= 254 4116
imp 4117 89
all 4118
imp 4119 89
* 1 4116
+ 4121 142
= 17 4122
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 4120 4127
imp 4128 89
imp 4129 89
imp 4111 4130
imp 4131 89
imp 4132 89
imp 403 4133
imp 4134 89
imp 4135 89
imp 386 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
= 449 4116
imp 4145 89
all 4146
imp 4147 89
+ 4121 127
= 17 4149
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 4148 4154
imp 4155 89
imp 4156 89
imp 4111 4157
imp 4158 89
imp 4159 89
imp 403 4160
imp 4161 89
imp 4162 89
imp 386 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 119
imp 4144 4172
all 4173
+ 685 17
s 4175
spec 754 4176 2550
spec 4174 142 4177
spec 4101 3953 4178
= 2746 2564
imp 4180 89
all 4181
imp 4182 89
+ 2569 685
= 17 4184
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 4183 4189
imp 4190 89
imp 4191 89
imp 2562 4192
imp 4193 89
imp 4194 89
imp 403 4195
imp 4196 89
imp 4197 89
imp 386 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
+ 1 588
+ 588 127
s 4208
= 4207 4209
= 1 685
refl 545
law 4212
subst 4211 545 183 2550 4213
+ 276 588
= 4215 1
+ 17 685
+ 51 4217
= 1 4209
= 4209 1
+ 4217 51
+ 127 588
+ 4222 51
= 4223 1
+ 51 685
+ 17 4225
+ 127 371
+ 51 128
= 4227 4228
+ 142 8
+ 5 143
= 4230 4231
all 4232
spec 34 17 2550
spec 4233 51 4234
spec 4229 685 4235
+ 685 51
+ 17 4237
+ 588 51
+ 127 4239
= 4240 128
+ 588 1
= 4242 4207
spec 15 685 2550
spec 4243 51 4244
refl 4238
law 4246
subst 4241 4237 4225 4245 4247
+ 4222 1
+ 127 4242
= 4249 4250
+ 142 5
+ 4252 1
= 4253 4230
all 4254
spec 23 17 2550
spec 4255 685 4256
spec 4251 51 4257
subst 4224 4238 4226 4248 4258
subst 4224 4226 4218 4236 4259
s 4217
= 1 4223
+ 4217 0
s 4263
+ 4222 0
s 4265
= 4266 208
add0 4217
law 4268
refl 4264
law 4270
subst 4267 4263 4217 4269 4271
addS 4217 0
law 4273
subst 4224 4264 4261 4272 4274
refl 4221
law 4276
subst 4262 4221 4261 4275 4277
= 4209 208
spec 4243 17 4244
refl 4176
law 4281
subst 4279 4175 4217 4280 4282
subst 4220 4261 4221 4278 4283
subst 4220 4221 4218 4260 4284
subst 4219 4176 4218 4285 4282
+ 3528 685
+ 3530 1
= 4288 4228
+ 3550 1
+ 51 8
= 4290 4291
all 4292
spec 23 51 2550
spec 4293 17 4294
spec 4289 685 4295
= 4215 4207
+ 183 685
refl 4298
law 4299
subst 4297 183 3528 3587 4300
subst 4216 4287 4218 4296 4301
subst 4216 4218 4176 4286 4302
subst 4210 183 545 4214 4303
subst 4206 2214 4176 4304 2550
mp 4028 4179 4305
s 3956
= 405 4307
imp 4308 89
all 4309
imp 4310 89
imp 4311 444
all 4312
all 4313
all 4314
* 588 685
+ 142 685
* 127 4317
+ 4316 4318
s 4319
+ 4320 1
s 3970
* 4322 5
s 4323
= 4321 4324
imp 4325 89
all 4326
imp 4327 89
* 1 4324
+ 4329 4319
= 17 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 4328 4335
imp 4336 89
imp 4337 89
imp 4315 4338
imp 4339 89
imp 4340 89
imp 403 4341
imp 4342 89
imp 4343 89
imp 386 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4000 4353
= 2746 766
imp 4355 89
all 4356
imp 4357 89
+ 771 685
= 17 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 4358 4364
imp 4365 89
imp 4366 89
imp 763 4367
imp 4368 89
imp 4369 89
imp 403 4370
imp 4371 89
imp 4372 89
imp 386 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
* 2166 255
+ 4382 1864
s 4383
+ 4384 1
= 4385 4043
imp 4386 89
all 4387
imp 4388 89
+ 4048 4383
= 17 4390
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
imp 4389 4395
imp 4396 89
imp 4397 89
imp 4038 4398
imp 4399 89
imp 4400 89
imp 403 4401
imp 4402 89
imp 4403 89
imp 386 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
s 4030
= 405 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 444
all 4418
all 4419
all 4420
* 2166 127
+ 255 127
* 142 4423
+ 4422 4424
s 4425
+ 4426 1
s 4041
* 4428 5
s 4429
= 4427 4430
imp 4431 89
all 4432
imp 4433 89
* 1 4430
+ 4435 4425
= 17 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 4434 4441
imp 4442 89
imp 4443 89
imp 4421 4444
imp 4445 89
imp 4446 89
imp 403 4447
imp 4448 89
imp 4449 89
imp 386 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4412 4459
imp 4460 89
imp 668 4461
imp 1581 4462
= 254 2176
imp 4464 89
all 4465
imp 4466 89
+ 2181 142
= 17 4468
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 4467 4473
imp 4474 89
imp 4475 89
imp 2174 4476
imp 4477 89
imp 4478 89
imp 403 4479
imp 4480 89
imp 4481 89
imp 386 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
= 405 2747
imp 4491 89
all 4492
imp 4493 89
imp 4494 444
all 4495
all 4496
all 4497
* 547 5
s 4499
= 449 4500
imp 4501 89
all 4502
imp 4503 89
* 1 4500
+ 4505 127
= 17 4506
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 4504 4511
imp 4512 89
imp 4513 89
imp 4498 4514
imp 4515 89
imp 4516 89
imp 403 4517
imp 4518 89
imp 4519 89
imp 386 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
* 1657 142
* 255 127
+ 4529 4530
s 4531
+ 4532 1
= 4533 4116
imp 4534 89
all 4535
imp 4536 89
+ 4121 4531
= 17 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 4537 4543
imp 4544 89
imp 4545 89
imp 4111 4546
imp 4547 89
imp 4548 89
imp 403 4549
imp 4550 89
imp 4551 89
imp 386 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
s 4103
= 405 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 444
all 4566
all 4567
all 4568
* 1657 127
* 255 1519
+ 4570 4571
s 4572
+ 4573 1
s 4114
* 4575 5
s 4576
= 4574 4577
imp 4578 89
all 4579
imp 4580 89
* 1 4577
+ 4582 4572
= 17 4583
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
imp 4581 4588
imp 4589 89
imp 4590 89
imp 4569 4591
imp 4592 89
imp 4593 89
imp 403 4594
imp 4595 89
imp 4596 89
imp 386 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 4560 4606
imp 4607 89
imp 4528 4608
imp 4490 4609
all 4610
+ 3223 685
s 4612
= 405 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 444
all 4618
all 4619
all 4620
* 2264 142
+ 4622 1669
s 4623
+ 4624 1
+ 2778 255
s 4626
s 4627
* 4628 5
s 4629
= 4625 4630
imp 4631 89
all 4632
imp 4633 89
* 1 4630
+ 4635 4623
= 17 4636
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
imp 4634 4641
imp 4642 89
imp 4643 89
imp 4621 4644
imp 4645 89
imp 4646 89
imp 403 4647
imp 4648 89
imp 4649 89
imp 386 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
s 4613
= 405 4659
imp 4660 89
all 4661
imp 4662 89
imp 4663 444
all 4664
all 4665
all 4666
* 2264 127
+ 4668 1716
s 4669
+ 4670 1
s 4628
* 4672 5
s 4673
= 4671 4674
imp 4675 89
all 4676
imp 4677 89
* 1 4674
+ 4679 4669
= 17 4680
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
imp 4678 4685
imp 4686 89
imp 4687 89
imp 4667 4688
imp 4689 89
imp 4690 89
imp 403 4691
imp 4692 89
imp 4693 89
imp 386 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
imp 4658 4703
imp 4704 89
imp 821 4705
imp 723 4706
all 4707
all 4708
= 405 3359
imp 4710 89
all 4711
imp 4712 89
imp 4713 444
all 4714
all 4715
all 4716
s 2937
* 4718 5
s 4719
= 449 4720
imp 4721 89
all 4722
imp 4723 89
* 1 4720
+ 4725 127
= 17 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4724 4731
imp 4732 89
imp 4733 89
imp 4717 4734
imp 4735 89
imp 4736 89
imp 403 4737
imp 4738 89
imp 4739 89
imp 386 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
+ 3350 685
s 4749
= 405 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 444
all 4755
all 4756
all 4757
* 2614 142
+ 4759 1669
s 4760
+ 4761 1
+ 2927 255
s 4763
s 4764
* 4765 5
s 4766
= 4762 4767
imp 4768 89
all 4769
imp 4770 89
* 1 4767
+ 4772 4760
= 17 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 4771 4778
imp 4779 89
imp 4780 89
imp 4758 4781
imp 4782 89
imp 4783 89
imp 403 4784
imp 4785 89
imp 4786 89
imp 386 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
s 4750
= 405 4796
imp 4797 89
all 4798
imp 4799 89
imp 4800 444
all 4801
all 4802
all 4803
* 2614 127
+ 4805 1716
s 4806
+ 4807 1
s 4765
* 4809 5
s 4810
= 4808 4811
imp 4812 89
all 4813
imp 4814 89
* 1 4811
+ 4816 4806
= 17 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4815 4822
imp 4823 89
imp 4824 89
imp 4804 4825
imp 4826 89
imp 4827 89
imp 403 4828
imp 4829 89
imp 4830 89
imp 386 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 4795 4840
imp 4841 89
imp 821 4842
imp 723 4843
all 4844
all 4845
all 4846
imp 4748 4847
imp 2967 4848
= 254 3087
imp 4850 89
all 4851
imp 4852 89
+ 3092 142
= 17 4854
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 4853 4859
imp 4860 89
imp 4861 89
imp 3083 4862
imp 4863 89
imp 4864 89
imp 403 4865
imp 4866 89
imp 4867 89
imp 386 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
s 3075
= 405 4877
imp 4878 89
all 4879
imp 4880 89
imp 4881 444
all 4882
all 4883
all 4884
s 3085
* 4886 5
s 4887
= 449 4888
imp 4889 89
all 4890
imp 4891 89
* 1 4888
+ 4893 127
= 17 4894
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
imp 4892 4899
imp 4900 89
imp 4901 89
imp 4885 4902
imp 4903 89
imp 4904 89
imp 403 4905
imp 4906 89
imp 4907 89
imp 386 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
v n19
+ 4917 685
s 4918
= 405 4919
imp 4920 89
all 4921
imp 4922 89
imp 4923 444
all 4924
all 4925
all 4926
+ 3075 255
s 4928
s 4929
* 4930 5
s 4931
= 1672 4932
imp 4933 89
all 4934
imp 4935 89
* 1 4932
+ 4937 1670
= 17 4938
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 4936 4943
imp 4944 89
imp 4945 89
imp 4927 4946
imp 4947 89
imp 4948 89
imp 403 4949
imp 4950 89
imp 4951 89
imp 386 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
s 4919
= 405 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 444
all 4966
all 4967
all 4968
s 4930
* 4970 5
s 4971
= 1719 4972
imp 4973 89
all 4974
imp 4975 89
* 1 4972
+ 4977 1717
= 17 4978
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
imp 4976 4983
imp 4984 89
imp 4985 89
imp 4969 4986
imp 4987 89
imp 4988 89
imp 403 4989
imp 4990 89
imp 4991 89
imp 386 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
imp 4960 5001
imp 5002 89
imp 821 5003
imp 723 5004
all 5005
all 5006
all 5007
imp 4916 5008
imp 4876 5009
all 5010
spec 1762 685 2550
spec 5011 597 5012
spec 4849 1 5013
mp 2818 5014 2550
mp 3742 5015 2550
spec 4709 17 5016
spec 4611 5 5017
spec 4463 255 5018
mp 723 5019 2550
= 2787 2564
imp 5021 89
all 5022
imp 5023 89
+ 2569 588
= 17 5025
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
imp 5024 5030
imp 5031 89
imp 5032 89
imp 2562 5033
imp 5034 89
imp 5035 89
imp 403 5036
imp 5037 89
imp 5038 89
imp 386 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
subst 5047 545 183 2550 2550
mp 4381 5020 5048
mp 4000 2550 2550
intro 5050
intro 5051
mp 4354 5049 5052
intro 5053
dne 5054
mp 4000 4306 5055
refl 142
law 5057
subst 3954 142 3953 5056 5058
= 3936 1
+ 3952 2660
+ 3953 3945
+ 3810 2660
+ 5063 3949
= 1 5064
= 5064 1
+ 5061 0
add0 5061
law 5068
+ 5061 3945
+ 2660 3438
+ 5071 3949
+ 5071 1
= 5072 5073
mul0 597
law 5075
refl 5070
law 5077
subst 5074 3945 0 5076 5078
= 5064 3950
= 5063 1
+ 2660 3952
+ 3438 1
+ 1 3438
= 5083 5084
spec 15 2660 2550
spec 5085 3952 5086
+ 1 2660
= 5063 5088
* 1 545
= 3937 5090
spec 66 597 2550
spec 5091 5 5092
refl 3953
law 5094
subst 5089 3805 2660 5093 5095
subst 5081 5082 5061 5087 5096
refl 5062
law 5098
subst 5080 3953 5061 5097 5099
subst 5066 5070 5067 5079 5100
subst 5066 5067 5061 5069 5101
subst 5065 5062 5061 5102 5099
+ 3952 3805
+ 2660 3810
+ 2660 1
= 5105 5106
refl 5104
law 5108
subst 5107 3805 2660 5093 5109
+ 1 3810
= 3936 5111
* 597 1
* 1 597
= 5113 5114
spec 66 255 2550
spec 5115 1 5116
refl 3944
law 5118
subst 5112 1428 3952 5117 5119
subst 5060 5104 5061 5110 5120
subst 5060 5061 5062 5103 5121
subst 3951 3953 142 5059 5122
mp 3947 3948 5123
intro 5124
mp 3942 3943 5125
intro 5126
mp 3833 3935 5127
imp 3814 952
imp 2906 5129
all 5130
imp 5131 89
imp 3809 5132
imp 5133 89
imp 5134 89
imp 3749 5135
imp 5136 89
imp 3849 907
imp 3053 5138
all 5139
imp 5140 89
imp 3814 5141
imp 5142 89
imp 5143 89
imp 2906 5144
imp 5145 89
imp 5146 3857
imp 3216 3892
all 5148
spec 1385 597 2550
spec 5149 1428 5150
spec 5147 127 5151
imp 2674 952
imp 2906 5153
all 5154
imp 5155 89
imp 2666 5156
imp 5157 89
imp 5158 89
imp 3749 5159
imp 5160 89
imp 2906 2026
all 5162
imp 3053 2049
all 5164
imp 3053 3791
all 5166
imp 5167 89
imp 2674 5168
imp 5169 89
imp 5170 89
imp 2906 5171
imp 5172 89
imp 5173 5146
imp 5165 5174
imp 3200 2049
all 5176
imp 3200 3772
all 5178
imp 5179 89
imp 2906 5180
imp 5181 89
imp 5182 89
imp 3053 5183
imp 5184 89
* 685 17
= 59 5186
imp 5187 89
all 5188
imp 5189 89
* 588 127
= 59 5191
imp 5192 89
all 5193
imp 5194 89
imp 5195 907
imp 3200 5196
all 5197
imp 5198 89
imp 5190 5199
imp 5200 89
imp 5201 89
imp 3053 5202
imp 5203 89
imp 5185 5204
imp 5177 5205
all 5206
imp 3910 2049
all 5208
imp 3910 1374
all 5210
imp 5211 89
imp 996 5212
imp 5213 89
imp 5214 89
imp 3200 5215
imp 5216 89
imp 3910 2078
all 5218
imp 5219 89
imp 2055 5220
imp 5221 89
imp 5222 89
imp 3200 5223
imp 5224 89
imp 5217 5225
imp 5209 5226
all 5227
all 5228
spec 2091 597 2550
spec 5229 255 5230
spec 5207 1 5231
spec 5175 127 5232
imp 3053 2026
all 5234
imp 4748 5235
imp 2967 5236
imp 4916 2028
imp 4876 5238
all 5239
spec 2125 685 2550
spec 5240 597 5241
spec 5237 1 5242
mp 2818 5243 2550
mp 3742 5244 2550
mp 5163 5233 5245
mp 5161 5246 2550
mp 5137 5152 5247
mp 3822 5128 5248
mp 3771 3804 5249
mp 3762 2550 5250
intro 5251
gen 5252
mp 3744 3745 5253
intro 5254
dne 5255
mp 3703 2550 5256
intro 5257
gen 5258
mp 1362 3691 5259
intro 5260
dne 5261
mp 3690 2550 5262
intro 5263
gen 5264
mp 3671 3673 5265
intro 5266
dne 5267
mp 2253 2550 5268
intro 5269
imp 1990 907
imp 1062 5271
all 5272
imp 5273 89
imp 952 5274
imp 5275 89
imp 5276 89
imp 996 5277
imp 5278 89
imp 1990 1374
all 5280
imp 5281 89
imp 996 5282
imp 5283 89
imp 5284 89
imp 952 5285
imp 5286 89
imp 5279 5287
imp 2253 1512
all 5289
spec 1385 5 2550
spec 5290 127 5291
spec 5288 1 5292
+ 255 3805
+ 142 5113
= 5294 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 952 5271
all 5303
imp 5304 89
imp 952 5305
imp 5306 89
imp 5307 89
imp 1062 5308
imp 5309 89
imp 5310 5279
imp 5302 5311
* 545 5
+ 597 5313
+ 127 3937
= 5314 5315
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 1990 3781
all 5323
imp 5324 89
imp 1990 5325
imp 5326 89
imp 5327 89
imp 952 5328
imp 5329 89
imp 996 3781
all 5331
imp 5332 89
imp 1990 5333
imp 5334 89
imp 5335 89
imp 907 5336
imp 5337 89
imp 5330 5338
imp 5322 5339
all 5340
+ 142 3823
+ 127 3825
= 5342 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 1062 3791
all 5351
imp 5352 89
imp 2674 5353
imp 5354 89
imp 5355 89
imp 996 5356
imp 5357 89
imp 5358 3799
imp 5350 5359
all 5360
all 5361
spec 1517 127 2550
spec 5362 17 5363
spec 5341 5 5364
spec 5312 1 5365
* 142 51
+ 127 5367
= 5368 1462
imp 5369 89
all 5370
imp 5371 89
spec 1434 51 2550
* 127 51
+ 17 5374
* 127 0
+ 5 5376
= 5375 5377
spec 5370 0 2550
+ 1 5367
* 142 0
+ 17 5381
= 5380 5382
= 1554 373
imp 5384 89
all 5385
imp 5386 89
+ 378 255
= 17 5388
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
imp 5387 5393
imp 5394 89
imp 5395 89
imp 448 5396
imp 5397 89
imp 5398 89
imp 403 5399
imp 5400 89
imp 5401 89
imp 386 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
spec 477 17 2550
= 2135 2564
imp 5412 89
all 5413
imp 5414 89
+ 2569 597
= 17 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5415 5421
imp 5422 89
imp 5423 89
imp 2562 5424
imp 5425 89
imp 5426 89
imp 403 5427
imp 5428 89
imp 5429 89
imp 386 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
subst 5438 142 0 2550 2550
mp 5410 5411 5439
refl 17
law 5441
subst 1789 17 0 5440 5442
+ 0 5367
+ 1 5381
= 5444 5445
= 254 2137
imp 5447 89
all 5448
imp 5449 89
+ 2142 142
= 17 5451
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
imp 5450 5456
imp 5457 89
imp 5458 89
imp 2134 5459
imp 5460 89
imp 5461 89
imp 403 5462
imp 5463 89
imp 5464 89
imp 386 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
= 1554 2491
imp 5474 89
all 5475
imp 5476 89
+ 2496 255
= 17 5478
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 5477 5483
imp 5484 89
imp 5485 89
imp 2489 5486
imp 5487 89
imp 5488 89
imp 403 5489
imp 5490 89
imp 5491 89
imp 386 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 2546 1880
imp 5500 5501
= 254 2749
imp 5503 89
all 5504
imp 5505 89
+ 2754 142
= 17 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5506 5512
imp 5513 89
imp 5514 89
imp 2745 5515
imp 5516 89
imp 5517 89
imp 403 5518
imp 5519 89
imp 5520 89
imp 386 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
= 449 2749
imp 5530 89
all 5531
imp 5532 89
+ 2754 127
= 17 5534
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 5533 5539
imp 5540 89
imp 5541 89
imp 2745 5542
imp 5543 89
imp 5544 89
imp 403 5545
imp 5546 89
imp 5547 89
imp 386 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 119
imp 5529 5557
all 5558
spec 754 255 2550
spec 5559 5 5560
spec 5502 127 5561
+ 142 255
+ 1 597
= 5564 597
subst 3954 142 0 2550 5058
spec 3 255 2550
subst 5565 0 142 5566 5567
subst 3474 5563 255 5568 2550
mp 5473 5562 5569
mp 2165 5570 2550
refl 5
law 5572
subst 1809 5 127 5571 5573
= 5444 1
+ 127 5376
+ 142 5381
= 1 5577
= 5577 1
add0 127
law 5580
= 5577 143
mul0 127
law 5583
refl 5576
law 5585
subst 5582 5376 0 5584 5586
subst 5579 3573 127 5581 5587
subst 5578 5576 127 5588 5586
+ 0 127
spec 3 127 2550
= 5444 2
spec 53 127 2550
+ 0 5374
refl 5594
law 5595
subst 5592 5374 127 5593 5596
subst 5575 5590 127 5591 5597
subst 5575 127 5576 5589 5598
subst 5446 127 5 5574 5599
subst 5383 0 17 5443 5600
mp 5378 5379 5601
intro 5602
mp 5372 5373 5603
intro 5604
mp 1436 5366 5605
imp 1990 1496
all 5607
imp 5608 89
imp 1062 5609
imp 5610 89
imp 5611 89
imp 952 5612
imp 5613 89
imp 5614 5310
imp 2674 1365
all 5616
imp 5617 89
imp 907 5618
imp 5619 89
imp 5620 89
imp 1990 5621
imp 5622 89
imp 5623 5338
all 5624
spec 1385 127 2550
spec 5625 17 5626
spec 5615 1 5627
mp 1943 5628 2550
mp 1504 5606 5629
mp 1512 5293 5630
mp 2253 2550 5631
intro 5632
mp 3668 5270 5633
intro 5634
dne 5635
intro 5636
intro 5637
intro 5638
intro 5639
gen 5640
gen 5641
gen 5642
gen 5643
gen 5644
gen 5645
mp 2263 3666 5646
intro 5647
= 449 1296
imp 5649 89
all 5650
imp 5651 89
+ 1301 127
= 17 5653
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
imp 5652 5658
imp 5659 89
imp 5660 89
imp 1290 5661
imp 5662 89
imp 5663 89
imp 403 5664
imp 5665 89
imp 5666 89
imp 386 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 2028
imp 794 5676
all 5677
all 5678
imp 2125 5679
all 5680
= 254 373
imp 5682 89
all 5683
imp 5684 89
+ 378 142
= 17 5686
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 5685 5691
imp 5692 89
imp 5693 89
imp 448 5694
imp 5695 89
imp 5696 89
imp 403 5697
imp 5698 89
imp 5699 89
imp 386 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 513 2028
imp 5708 5709
all 5710
all 5711
ind 2125
= 1 5
spec 515 1 2550
mp 513 5715 2550
refl 1
law 5717
subst 5714 1 51 5716 5718
spec 2107 1 2550
mp 2036 5720 2550
intro 5721
intro 5722
gen 5723
subst 2066 51 1 5719 5724
intro 5725
intro 5726
gen 5727
gen 5728
mp 5712 5713 5729
= 449 600
imp 5731 89
all 5732
imp 5733 89
+ 605 127
= 17 5735
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
imp 5734 5740
imp 5741 89
imp 5742 89
imp 596 5743
imp 5744 89
imp 5745 89
imp 403 5746
imp 5747 89
imp 5748 89
imp 386 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
spec 1363 17 2550
imp 1062 2049
all 5761
imp 2066 2116
spec 2110 5 2550
spec 5763 17 5764
imp 952 514
imp 996 5766
all 5767
imp 907 5766
all 5769
imp 5768 5770
imp 1445 5771
+ 127 3805
+ 17 5113
= 5773 5774
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 1990 514
imp 996 5782
all 5783
imp 907 5782
all 5785
imp 5784 5786
imp 5781 5787
all 5788
spec 2120 17 2550
spec 5789 1 5790
spec 5772 5 5791
+ 5 5374
+ 17 877
= 5793 5794
imp 5795 89
all 5796
imp 5797 89
spec 1476 51 2550
* 17 51
+ 1 5800
* 17 0
+ 5 5802
= 5801 5803
spec 5796 0 2550
= 5793 1
+ 5 127
= 5807 1
+ 17 5376
= 1 5809
= 5809 1
+ 5 0
add0 5
law 5813
= 5809 25
mul0 17
law 5816
refl 5803
law 5818
subst 5815 5802 0 5817 5819
subst 5811 5812 5 5814 5820
subst 5810 5803 5 5821 5819
= 254 1620
imp 5823 89
all 5824
imp 5825 89
+ 1625 142
= 17 5827
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 5826 5832
imp 5833 89
imp 5834 89
imp 1617 5835
imp 5836 89
imp 5837 89
imp 403 5838
imp 5839 89
imp 5840 89
imp 386 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
= 1554 640
imp 5850 89
all 5851
imp 5852 89
+ 645 255
= 17 5854
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 5853 5859
imp 5860 89
imp 5861 89
imp 637 5862
imp 5863 89
imp 5864 89
imp 403 5865
imp 5866 89
imp 5867 89
imp 386 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
= 2135 4500
imp 5877 89
all 5878
imp 5879 89
+ 4505 597
= 17 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5880 5886
imp 5887 89
imp 5888 89
imp 4498 5889
imp 5890 89
imp 5891 89
imp 403 5892
imp 5893 89
imp 5894 89
imp 386 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
s 2747
= 405 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 444
all 5909
all 5910
all 5911
s 547
* 5913 5
s 5914
= 449 5915
imp 5916 89
all 5917
imp 5918 89
* 1 5915
+ 5920 127
= 17 5921
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 5919 5926
imp 5927 89
imp 5928 89
imp 5912 5929
imp 5930 89
imp 5931 89
imp 403 5932
imp 5933 89
imp 5934 89
imp 386 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
= 1 5807
imp 5943 5944
imp 5903 5945
imp 4490 5946
= 1554 2137
imp 5948 89
all 5949
imp 5950 89
+ 2142 255
= 17 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 5951 5957
imp 5958 89
imp 5959 89
imp 2134 5960
imp 5961 89
imp 5962 89
imp 403 5963
imp 5964 89
imp 5965 89
imp 386 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
= 405 2788
imp 5975 89
all 5976
imp 5977 89
imp 5978 444
all 5979
all 5980
all 5981
* 1282 5
s 5983
= 254 5984
imp 5985 89
all 5986
imp 5987 89
* 1 5984
+ 5989 142
= 17 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 5988 5995
imp 5996 89
imp 5997 89
imp 5982 5998
imp 5999 89
imp 6000 89
imp 403 6001
imp 6002 89
imp 6003 89
imp 386 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
= 405 3712
imp 6013 89
all 6014
imp 6015 89
imp 6016 444
all 6017
all 6018
all 6019
s 1282
* 6021 5
s 6022
= 449 6023
imp 6024 89
all 6025
imp 6026 89
* 1 6023
+ 6028 127
= 17 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6027 6034
imp 6035 89
imp 6036 89
imp 6020 6037
imp 6038 89
imp 6039 89
imp 403 6040
imp 6041 89
imp 6042 89
imp 386 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 1649
imp 6012 6052
imp 5974 6053
all 6054
= 405 2937
imp 6056 89
all 6057
imp 6058 89
imp 6059 444
all 6060
all 6061
all 6062
* 1609 5
s 6064
= 254 6065
imp 6066 89
all 6067
imp 6068 89
* 1 6065
+ 6070 142
= 17 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 6069 6076
imp 6077 89
imp 6078 89
imp 6063 6079
imp 6080 89
imp 6081 89
imp 403 6082
imp 6083 89
imp 6084 89
imp 386 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
= 405 4718
imp 6094 89
all 6095
imp 6096 89
imp 6097 444
all 6098
all 6099
all 6100
s 1609
* 6102 5
s 6103
= 449 6104
imp 6105 89
all 6106
imp 6107 89
* 1 6104
+ 6109 127
= 17 6110
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
imp 6108 6115
imp 6116 89
imp 6117 89
imp 6101 6118
imp 6119 89
imp 6120 89
imp 403 6121
imp 6122 89
imp 6123 89
imp 386 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 1649
imp 6093 6133
imp 5500 6134
all 6135
all 6136
spec 1655 127 2550
spec 6137 1 6138
spec 6055 17 6139
spec 5947 5 6140
mp 5757 6141 2550
mp 5876 6142 2550
mp 5849 6143 2550
subst 1809 5 42 6144 5573
subst 5808 5 5803 5822 6145
= 5793 8
spec 53 17 2550
refl 5801
law 6149
subst 6147 5800 17 6148 6150
subst 5806 42 5803 6146 6151
mp 5804 5805 6152
intro 6153
mp 5798 5799 6154
intro 6155
mp 1478 5792 6156
imp 4528 2028
imp 4490 6158
= 449 5984
imp 6160 89
all 6161
imp 6162 89
+ 5989 127
= 17 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 6163 6169
imp 6170 89
imp 6171 89
imp 5982 6172
imp 6173 89
imp 6174 89
imp 403 6175
imp 6176 89
imp 6177 89
imp 386 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6186 2028
imp 5473 6187
all 6188
spec 6189 1 2550
spec 6159 17 6190
mp 5757 6191 2550
mp 5876 6192 2550
mp 2116 6157 6193
mp 2114 5765 6194
mp 5762 2550 6195
intro 6196
gen 6197
mp 5759 5760 6198
intro 6199
dne 6200
intro 6201
intro 6202
gen 6203
gen 6204
intro 6205
gen 6206
mp 5681 5730 6207
mp 2126 5648 6208
intro 6209
imp 1062 5766
spec 6211 1 2550
+ 142 69
+ 0 70
= 6213 6214
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
spec 1424 1 2550
spec 1423 17 6222
+ 127 69
= 6224 6214
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
+ 127 70
= 6213 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
+ 255 163
= 6240 1905
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
+ 142 163
= 6248 5794
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
= 6240 5794
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6255 6262
imp 6247 6263
+ 597 1459
= 6265 1471
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
= 6265 1462
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 1469 6279
imp 6272 6280
all 6281
spec 1457 1 2550
spec 1456 17 6283
spec 6282 5 6284
spec 6264 0 6285
+ 142 70
= 6224 6287
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
imp 6255 1912
spec 1481 1 2550
spec 1480 5 6296
spec 6295 17 6297
+ 142 1428
= 1437 6299
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
+ 142 3805
= 6307 5774
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 6255
imp 3677 6315
+ 127 5313
+ 17 3937
= 6317 6318
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6325 1469
imp 3695 6326
all 6327
spec 1491 1 2550
spec 1490 127 6329
spec 6328 5 6330
spec 6316 17 6331
mp 1062 6332 2550
= 5294 5774
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
+ 17 3805
+ 255 5113
= 6341 6342
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6340 6349
+ 17 5313
= 6351 5315
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6325 6358
all 6359
spec 1481 127 2550
spec 6360 17 6361
spec 6350 5 6362
mp 1436 6363 2550
mp 6306 6333 6364
mp 6294 6298 6365
mp 6239 6286 6366
spec 1494 1 2550
spec 1493 5 6368
mp 907 6369 2550
mp 6231 6367 6370
mp 6221 6223 6371
mp 996 6212 6372
mp 1062 6373 2550
intro 6374
intro 6375
gen 6376
intro 6377
intro 6378
gen 6379
gen 6380
gen 6381
mp 2121 6210 6382
intro 6383
spec 5761 1 2550
mp 996 6385 2550
mp 907 6386 2550
intro 6387
intro 6388
gen 6389
intro 6390
gen 6391
gen 6392
mp 2111 6384 6393
intro 6394
spec 2105 1 2550
spec 2104 51 6396
mp 2036 6397 2550
spec 97 1 2550
mp 97 6398 6399
intro 6400
gen 6401
mp 2108 6395 6402
intro 6403
imp 1808 89
imp 903 1880
imp 136 6406
spec 229 5 2550
spec 6407 1 6408
imp 207 136
imp 1399 6410
spec 2095 5 2550
spec 6411 1 6412
mp 1422 6413 2550
mp 207 6414 2550
mp 123 6409 6415
spec 2095 1 2550
spec 2094 5 6417
mp 907 6418 2550
mp 6405 6419 2550
mp 219 6416 6420
mp 119 2550 6421
intro 6422
subst 1809 5 0 2550 5573
subst 119 0 5 6424 2550
intro 6425
= 48 17
imp 6427 89
all 6428
imp 6429 89
spec 2101 5 2550
subst 996 1 0 2550 2550
mp 6430 6431 6432
mp 1808 6426 6433
subst 5714 1 5 6434 5718
mp 119 2550 6435
intro 6436
mp 207 6423 6437
intro 6438
dne 6439
mp 119 2550 6440
intro 6441
subst 5714 1 0 2550 5718
subst 1880 0 1 6443 2550
intro 6444
spec 2101 1 2550
subst 907 5 0 2550 2550
mp 2100 6446 6447
mp 206 6445 6448
mp 119 2550 6449
intro 6450
mp 6405 6442 6451
intro 6452
dne 6453
intro 6454
intro 6455
gen 6456
gen 6457
mp 2106 6404 6458
intro 6459
spec 49 1 2550
* 0 5
= 1 6462
refl 48
law 6464
subst 6463 48 5 2550 6465
subst 1880 48 0 6461 6466
mp 1808 2550 6467
intro 6468
gen 6469
mp 2099 2550 6470
intro 6471
dne 6472
intro 6473
gen 6474
mp 2102 6460 6475
intro 6476
+ 163 1
= 6478 17
imp 6479 89
all 6480
imp 6481 89
= 128 163
imp 6483 89
all 6484
imp 6485 89
= 143 161
imp 6487 89
all 6488
imp 6489 89
= 162 5
imp 6491 89
all 6492
imp 6493 89
imp 6494 1124
imp 6490 6495
= 2601 17
imp 6497 89
all 6498
imp 6499 89
= 2601 5
imp 6501 89
all 6502
imp 6503 89
imp 123 6504
imp 6500 6505
all 6506
spec 140 17 2550
spec 6507 70 6508
spec 6496 5 6509
= 143 1459
imp 6511 89
all 6512
imp 6513 89
imp 868 6514
spec 898 17 2550
spec 6515 1 6516
= 0 1
imp 6518 89
imp 6519 868
imp 112 6520
spec 225 0 2550
spec 6521 1 6522
spec 112 1 2550
mp 112 6523 6524
refl 0
law 6526
subst 206 0 1 2550 6527
mp 206 2550 6528
intro 6529
mp 6519 6525 6530
mp 868 6517 6531
mp 6486 6510 6532
= 163 1
imp 6534 6494
spec 125 70 2550
spec 6535 5 6536
mp 1419 6537 2550
mp 6482 6533 6538
intro 6539
= 163 877
refl 70
law 6542
subst 6541 1 0 2550 6543
subst 6534 5802 0 5817 6544
= 1 163
subst 6546 70 5 2550 6543
subst 1880 70 0 6545 6547
mp 1808 2550 6548
intro 6549
mp 207 6540 6550
mp 132 2550 6551
intro 6552
gen 6553
mp 1421 2550 6554
intro 6555
dne 6556
intro 6557
intro 6558
gen 6559
gen 6560
mp 2096 6477 6561
intro 6562
mp 1062 2550 2550
intro 6564
intro 6565
mp 1942 2550 6566
intro 6567
dne 6568
mp 1062 2550 6569
= 70 1459
imp 6571 89
all 6572
imp 6573 89
imp 2412 6574
spec 888 1 2550
spec 887 17 6576
spec 6575 5 6577
mp 1940 2550 2550
intro 6579
intro 6580
mp 1942 2550 6581
intro 6582
dne 6583
mp 996 2550 2550
intro 6585
intro 6586
mp 1939 6584 6587
intro 6588
dne 6589
mp 996 6578 6590
mp 2055 2550 6591
imp 952 996
imp 1990 6593
all 6594
imp 6595 89
imp 2412 6596
imp 6597 89
imp 6598 89
imp 3677 6599
mp 6598 2550 2550
intro 6601
intro 6602
mp 6600 2550 6603
intro 6604
dne 6605
mp 6595 2550 2550
intro 6607
intro 6608
mp 6597 6606 6609
intro 6610
dne 6611
spec 6594 1 6612
mp 952 6613 2550
imp 2077 1062
imp 1062 2077
imp 6616 89
imp 6615 6617
* 255 142
= 59 6619
imp 6620 89
all 6621
imp 6622 89
imp 6623 952
imp 952 6623
imp 6625 89
imp 6624 6626
imp 6627 89
imp 5770 6628
* 597 17
= 59 6630
imp 6631 89
all 6632
imp 6633 89
imp 6634 1990
imp 1990 6634
imp 6636 89
imp 6635 6637
imp 6638 89
imp 2051 6639
all 6640
spec 2063 127 2550
spec 6641 17 6642
spec 6629 1 6643
imp 1990 2112
all 6645
= 70 597
imp 6647 89
all 6648
imp 6649 89
imp 2674 2026
all 6651
imp 6652 2028
imp 6650 6653
spec 2070 1 2550
spec 2069 142 6655
spec 6654 17 6656
mp 952 6657 2550
mp 6646 6658 2550
mp 2116 6644 6659
mp 6615 2550 2550
intro 6661
intro 6662
mp 6618 6660 6663
intro 6664
dne 6665
mp 2077 6666 2550
mp 1062 6614 6667
intro 6668
intro 6669
gen 6670
mp 2080 6592 6671
intro 6672
mp 2083 6570 6673
intro 6674
intro 6675
intro 6676
gen 6677
gen 6678
gen 6679
gen 6680
mp 2092 6563 6681
intro 6682
imp 3633 1422
imp 3677 6684
spec 1962 1 2550
spec 1961 127 6686
spec 6685 17 6687
mp 1062 6688 2550
mp 1486 6689 2550
mp 996 6385 6690
mp 907 6691 2550
intro 6692
intro 6693
gen 6694
intro 6695
intro 6696
gen 6697
gen 6698
gen 6699
mp 2071 6683 6700
intro 6701
= 59 163
imp 6703 89
all 6704
imp 6705 89
imp 996 2036
imp 907 6707
all 6708
imp 6709 89
imp 2032 6710
imp 6711 89
imp 6712 89
imp 97 6713
imp 6714 89
= 55 127
imp 6716 89
all 6717
imp 6718 89
imp 1062 2036
imp 996 6720
all 6721
imp 6722 89
imp 6719 6723
imp 6724 89
imp 6725 89
imp 2032 6726
imp 6727 89
= 59 161
imp 6729 89
all 6730
imp 6731 89
= 59 5367
imp 6733 89
all 6734
imp 6735 89
imp 2077 6736
imp 6732 6737
imp 6728 6738
= 55 142
imp 6740 89
all 6741
imp 6742 89
imp 952 2036
imp 1062 6744
all 6745
imp 6746 89
imp 6743 6747
imp 6748 89
imp 6749 89
imp 6719 6750
imp 6751 89
= 59 5800
imp 6753 89
all 6754
imp 6755 89
imp 2009 6756
imp 2014 6757
imp 6752 6758
all 6759
imp 1990 1062
imp 952 6761
all 6762
imp 6763 89
imp 1982 6764
imp 6765 89
imp 6766 89
imp 1986 6767
imp 6768 89
imp 2004 2014
imp 2009 6770
imp 6769 6771
all 6772
all 6773
spec 2021 1 2550
spec 2020 5 6775
spec 6774 51 6776
spec 6760 17 6777
spec 6739 1 6778
spec 2047 1 2550
spec 2046 5 6780
mp 2051 6781 2550
mp 6715 6779 6782
* 1 17
= 6784 70
spec 6704 17 2550
* 1 127
= 877 6787
spec 66 17 2550
spec 6788 1 6789
subst 6546 70 6784 6790 6543
mp 6785 6786 6791
intro 6792
mp 6706 6783 6793
mp 2055 6794 2550
subst 1422 5800 17 6148 6795
intro 6796
mp 2056 2550 6797
mp 996 6578 2550
intro 6799
mp 2057 6798 6800
intro 6801
intro 6802
gen 6803
gen 6804
gen 6805
mp 2064 6702 6806
intro 6807
spec 97 5 2550
mp 2032 2550 6809
mp 97 2550 6399
spec 2024 1 2550
spec 2023 51 6812
mp 514 6813 6387
intro 6814
intro 6815
gen 6816
mp 2039 6811 6817
intro 6818
mp 2042 6810 6819
intro 6820
intro 6821
gen 6822
gen 6823
mp 2048 6808 6824
intro 6825
spec 92 5 2550
subst 1399 5 1 2550 6827
intro 6828
gen 6829
gen 6830
mp 2025 6826 6831
intro 6832
* 127 597
= 59 6834
imp 6835 89
all 6836
imp 6837 89
* 127 255
= 59 6839
imp 6840 89
all 6841
imp 6842 89
* 142 545
= 59 6844
imp 6845 89
all 6846
imp 6847 89
* 142 597
= 59 6849
imp 6850 89
all 6851
imp 6852 89
imp 6853 907
imp 6848 6854
all 6855
imp 6856 89
imp 6843 6857
imp 6858 89
imp 6859 89
imp 6838 6860
imp 6861 89
imp 6862 89
all 6863
* 255 685
= 59 6865
imp 6866 89
all 6867
imp 6868 89
imp 6869 1365
all 6870
imp 6871 89
imp 907 6872
imp 6873 89
imp 6874 89
imp 6848 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
* 5 127
* 5 142
spec 1957 6882 2550
spec 6880 6881 6883
* 127 142
= 70 6885
imp 6886 89
all 6887
imp 6888 89
= 877 6839
imp 6890 89
all 6891
imp 6892 89
= 877 6834
imp 6894 89
all 6895
imp 6896 89
mp 6859 2550 2550
intro 6898
intro 6899
mp 6861 2550 6900
intro 6901
dne 6902
mp 6856 2550 2550
intro 6904
intro 6905
mp 6858 6903 6906
intro 6907
dne 6908
spec 6855 17 6909
= 2000 2000
spec 6895 255 2550
refl 2000
law 6913
mp 6911 6912 6914
intro 6915
mp 6897 6910 6916
= 2005 2005
spec 6891 142 2550
refl 2005
law 6920
mp 6918 6919 6921
intro 6922
mp 6893 6917 6923
* 142 255
= 877 6925
imp 6926 89
all 6927
imp 6928 89
= 70 6925
imp 6930 89
all 6931
imp 6932 89
imp 1399 2687
imp 1486 6934
= 1428 17
imp 6936 89
all 6937
imp 6938 89
imp 1422 3633
imp 6939 6940
all 6941
spec 1962 17 2550
spec 6942 5 6943
spec 6935 6885 6944
= 877 6849
imp 6946 89
all 6947
imp 6948 89
= 877 6844
imp 6950 89
all 6951
imp 6952 89
* 255 545
= 59 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 996
imp 6869 6959
= 70 6849
imp 6961 89
all 6962
imp 6963 89
all 6960
imp 6965 89
imp 6964 6966
= 70 6844
imp 6968 89
all 6969
imp 6970 89
imp 6967 89
imp 6972 89
imp 6971 6973
mp 6972 2550 2550
intro 6975
intro 6976
mp 6974 2550 6977
intro 6978
dne 6979
mp 6965 2550 2550
intro 6981
intro 6982
mp 6967 6980 6983
intro 6984
dne 6985
spec 6960 17 6986
mp 6953 6987 2550
mp 6949 6988 2550
mp 881 6945 6989
* 255 597
= 59 6991
imp 6992 89
all 6993
imp 6994 89
* 255 17
* 6996 1
= 6997 1426
imp 6998 89
all 6999
imp 7000 89
imp 1422 7001
* 6630 1
= 7003 3805
imp 7004 89
all 7005
imp 7006 89
imp 1422 7007
all 7008
spec 1971 127 2550
spec 7009 1 7010
spec 7002 142 7011
imp 2674 1990
imp 2906 7013
= 1428 597
imp 7015 89
all 7016
imp 7017 89
all 7014
imp 7019 89
imp 7018 7020
imp 7021 89
imp 7022 89
imp 3629 7023
mp 7022 2550 2550
intro 7025
intro 7026
mp 7024 2550 7027
intro 7028
dne 7029
mp 7019 2550 2550
intro 7031
intro 7032
mp 7021 7030 7033
intro 7034
dne 7035
spec 7014 1 7036
* 1459 1
= 7038 6844
imp 7039 89
all 7040
imp 7041 89
imp 1917 89
imp 7001 1422
imp 3668 7044
= 255 0
imp 7046 89
imp 7007 1422
imp 7047 7048
all 7049
spec 1977 127 2550
spec 7050 1 7051
spec 7045 597 7052
mp 7043 7053 2550
= 1 1459
refl 877
law 7056
subst 7055 877 5 2550 7057
mp 6971 2550 2550
intro 7059
intro 7060
mp 6974 2550 7061
intro 7062
dne 7063
subst 6869 5 877 7058 7064
mp 7042 7054 7065
mp 2674 7037 7066
= 7038 6849
imp 7068 89
all 7069
imp 7070 89
spec 7045 255 7052
mp 7043 7072 2550
mp 6964 2550 2550
intro 7074
intro 7075
mp 6967 6980 7076
intro 7077
dne 7078
subst 6958 5 877 7058 7079
mp 7071 7073 7080
mp 1990 7067 7081
mp 952 7012 7082
subst 6995 877 5 2550 7083
mp 6933 6990 7084
mp 6929 2550 7085
intro 7086
gen 7087
mp 1398 6924 7088
intro 7089
dne 7090
mp 6889 2550 7091
intro 7092
gen 7093
mp 6864 6884 7094
intro 7095
dne 7096
mp 2014 2550 7097
intro 7098
* 5 17
= 1 2010
= 6787 0
spec 49 17 2550
subst 7102 0 5 6424 7103
refl 7100
law 7105
subst 7101 7100 0 7104 7106
spec 102 1 2550
subst 1422 0 7100 7107 7108
mp 2014 2550 7109
intro 7110
mp 6405 7099 7111
intro 7112
dne 7113
intro 7114
intro 7115
intro 7116
gen 7117
gen 7118
gen 7119
gen 7120
gen 7121
mp 2022 6833 7122
intro 7123
spec 879 1 2550
= 142 208
imp 7126 89
all 7127
spec 213 127 2550
mp 7043 7129 2550
= 163 17
* 163 208
= 7132 235
* 161 208
* 127 208
= 7134 7135
= 161 127
imp 7136 7137
* 4530 208
= 7139 236
= 4530 5
imp 7140 7141
all 7142
spec 244 163 2550
spec 7143 17 7144
spec 7138 1 7145
* 161 1
= 7147 877
* 161 255
= 7149 1
* 1864 5
* 6619 17
= 7152 1
= 1428 3952
spec 66 142 2550
spec 7154 17 7155
subst 7153 161 2005 7156 2550
* 5 6885
= 1 7152
* 6885 5
* 6925 17
= 7161 1
* 127 6882
* 142 2000
= 7164 1
* 6881 142
* 2005 1
* 17 1461
= 7167 7168
* 163 1
* 127 59
= 7170 7171
all 7172
spec 86 5 2550
spec 7173 127 7174
spec 7169 142 7175
* 163 142
= 7149 3952
* 1 142
= 1461 7179
spec 66 127 2550
spec 7180 5 7181
refl 7177
law 7183
subst 7178 163 6881 7182 7184
= 1 7149
* 142 70
= 7147 7187
* 1426 1
* 255 59
= 7189 7190
all 7191
spec 86 127 2550
spec 7192 5 7193
spec 7188 142 7194
subst 7186 7177 7163 7195 7184
subst 7165 7177 7166 7185 7196
subst 7165 7166 7158 7176 7197
* 127 1459
* 142 6996
= 7200 1461
spec 7154 5 7155
refl 7199
law 7203
subst 7201 1459 6882 7202 7204
* 6925 1
* 142 1428
= 7206 7207
spec 7192 142 7193
spec 7208 5 7209
subst 7162 7199 7163 7205 7210
subst 7162 7163 7158 7198 7211
= 7152 6784
spec 7154 127 7155
refl 7151
law 7215
subst 7213 1864 6885 7214 7216
subst 7153 7160 7158 7212 7217
subst 7159 7151 7158 7218 7216
subst 7150 7166 7158 7176 7185
subst 7150 7158 7151 7219 7220
subst 7150 7151 2005 7157 7221
subst 7148 142 208 2550 7222
mp 7133 7146 7223
mp 7131 2550 7224
intro 7225
gen 7226
mp 7128 7130 7227
intro 7228
dne 7229
mp 1419 7125 7230
intro 7231
mp 881 2550 7232
intro 7233
gen 7234
mp 1967 2550 7235
intro 7236
dne 7237
intro 7238
intro 7239
gen 7240
gen 7241
gen 7242
mp 1978 7124 7243
intro 7244
* 1864 1
= 7246 161
imp 7247 89
all 7248
imp 7249 89
spec 7248 1 2550
= 7151 1
* 127 70
* 142 163
= 7254 1461
refl 7253
law 7256
subst 7255 70 5 2550 7257
* 1 2010
= 1 7254
= 7254 1
* 127 6784
* 142 6881
= 7263 1
* 1 933
* 5 1864
= 7266 59
spec 7180 17 7181
refl 7265
law 7269
subst 7267 933 2010 7268 7270
* 6787 17
* 6882 1
* 5 1461
= 7273 7274
spec 86 1 2550
spec 85 127 7276
spec 7275 17 7277
* 877 17
* 1459 127
= 7280 6787
spec 7180 1 7181
refl 7279
law 7283
subst 7281 877 6787 7282 7284
= 1 7280
* 142 59
= 7038 7287
spec 7192 1 7193
spec 7288 17 7289
subst 7286 7279 7262 7290 7284
subst 7264 7279 7272 7285 7291
subst 7264 7272 7265 7278 7292
subst 7264 7265 7259 7271 7293
subst 7255 70 6784 6790 7257
subst 7261 7262 7259 7294 7295
subst 7260 7253 7259 7296 7257
* 2010 1
= 7160 1
* 17 6787
= 7163 1
* 6784 127
* 6881 1
* 5 877
= 7303 7304
spec 85 17 7276
spec 7305 127 7306
* 70 127
= 7177 7179
refl 7308
law 7310
subst 7309 70 6784 6790 7311
= 1 7177
all 7288
spec 86 17 2550
spec 7314 1 7315
spec 7172 127 7316
subst 7313 7308 7300 7317 7311
subst 7301 7308 7302 7312 7318
subst 7301 7302 7259 7307 7319
* 17 877
= 7199 877
refl 7321
law 7323
subst 7322 877 6787 7282 7324
* 6885 1
* 127 1461
= 7326 7327
spec 7314 127 7315
spec 7328 1 7329
subst 7299 7321 7300 7325 7330
subst 7299 7300 7259 7320 7331
= 7151 64
refl 1964
law 7334
subst 7333 933 2010 7268 7335
subst 7252 7298 7259 7332 7336
subst 7252 7259 7253 7297 7337
subst 7252 7253 163 7258 7338
mp 1965 7251 7339
intro 7340
mp 7250 2550 7341
intro 7342
gen 7343
mp 1421 2550 7344
intro 7345
dne 7346
intro 7347
gen 7348
gen 7349
gen 7350
mp 1972 7245 7351
intro 7352
= 1428 127
imp 7354 89
all 7355
imp 7356 89
= 7287 17
spec 7355 59 2550
* 255 69
= 7360 1
* 6996 5
= 7362 1
= 7362 64
refl 7038
law 7365
subst 7364 1459 127 2550 7366
subst 7363 877 17 2550 7367
= 1 7362
* 255 70
= 6997 7370
* 3805 1
* 597 59
= 7372 7373
all 7374
spec 86 142 2550
spec 7375 5 7376
spec 7371 1 7377
subst 7369 7038 7287 7378 7366
subst 7361 7038 17 7368 7379
mp 7358 7359 7380
intro 7381
mp 7357 2550 7382
intro 7383
gen 7384
mp 880 2550 7385
intro 7386
dne 7387
mp 2670 2550 7388
intro 7389
gen 7390
mp 880 2550 7391
intro 7392
dne 7393
intro 7394
intro 7395
gen 7396
gen 7397
gen 7398
mp 1963 7353 7399
intro 7400
= 25 17
imp 7402 89
all 7403
imp 7404 89
= 128 127
imp 7406 89
all 7407
imp 7408 89
imp 2253 89
all 7410
imp 7411 89
imp 7409 7412
= 25 142
imp 7414 89
all 7415
imp 7416 89
imp 7417 1952
all 7418
spec 1955 5 2550
spec 7419 5 7420
spec 7413 1 7421
spec 107 5 2550
mp 7405 7422 7423
gen 7424
gen 7425
mp 1958 7401 7426
intro 7427
= 25 276
imp 7429 89
all 7430
imp 7431 89
imp 7432 1952
all 7433
all 7434
imp 1955 7435
all 7436
= 25 0
imp 7438 89
all 7439
imp 7440 89
imp 7441 1952
all 7442
all 7443
ind 1955
imp 996 1764
all 7446
imp 7447 89
imp 92 7448
imp 7449 89
imp 7450 89
imp 907 7451
imp 7452 89
spec 1950 1 2550
= 70 17
imp 7455 89
all 7456
imp 7457 89
imp 996 996
imp 907 7459
all 7460
imp 7461 89
imp 7458 7462
imp 7463 89
imp 7464 89
imp 1422 7465
imp 7466 89
spec 1390 5 2550
mp 7441 7468 2550
subst 1809 5 0 7469 5573
spec 1772 1 2550
subst 7467 0 5 7470 7471
mp 7453 7454 7472
intro 7473
intro 7474
gen 7475
gen 7476
mp 7444 7445 7477
imp 1788 5714
= 1791 17
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
imp 1003 7484
imp 7485 89
imp 1058 7486
imp 7487 89
imp 7479 7488
imp 7489 89
imp 7490 89
all 7491
spec 1826 1 2550
spec 1825 5 7493
imp 1943 89
all 7495
imp 7496 89
imp 1512 89
all 7498
= 25 255
imp 7500 89
all 7501
imp 7502 89
imp 7503 1952
= 25 597
imp 7505 89
all 7506
imp 7507 89
imp 7508 1952
all 7509
spec 7510 1 2550
spec 7504 17 7511
= 7 253
imp 7513 89
all 7514
imp 7515 89
spec 891 1 2550
spec 890 127 7517
= 128 253
imp 7519 89
all 7520
imp 7521 89
imp 1124 201
imp 1923 7523
= 449 17
imp 7525 89
all 7526
imp 7527 89
= 449 5
imp 7529 89
all 7530
imp 7531 89
imp 123 7532
imp 7528 7533
all 7534
spec 140 208 2550
spec 7535 17 7536
spec 7524 276 7537
mp 7487 2550 2550
intro 7539
intro 7540
mp 7489 2550 7541
intro 7542
dne 7543
= 0 17
imp 7545 89
= 2 127
imp 7547 89
all 7548
imp 7549 89
spec 6521 17 6522
spec 112 17 2550
mp 7550 7551 7552
subst 206 0 17 2550 6527
mp 1788 2550 7554
intro 7555
mp 7546 7553 7556
mp 1058 7544 7557
mp 1003 2550 2550
intro 7559
intro 7560
mp 7485 7558 7561
intro 7562
dne 7563
mp 1003 7538 7564
mp 7522 7565 2550
mp 7516 7518 7566
mp 948 7512 7567
imp 5614 89
all 7569
imp 7570 89
spec 7569 1 2550
= 17 127
imp 3667 7573
= 371 255
imp 7575 89
all 7576
imp 7577 89
+ 1428 127
= 7579 142
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
imp 1863 7584
imp 7585 89
imp 7578 7586
imp 7587 89
imp 7574 7588
imp 7589 89
imp 5279 5614
imp 7590 7591
= 5 142
imp 7046 7593
= 371 597
imp 7595 89
all 7596
imp 7597 89
+ 5113 17
= 7599 255
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 1171 7604
imp 7605 89
imp 7598 7606
imp 7607 89
imp 7594 7608
imp 7609 89
imp 2674 5271
all 7611
imp 7612 89
imp 952 7613
imp 7614 89
imp 7615 89
imp 1990 7616
imp 7617 89
imp 5338 7618
imp 7610 7619
all 7620
= 597 0
imp 7622 1918
= 371 545
imp 7624 89
all 7625
imp 7626 89
= 184 545
imp 7628 89
all 7629
imp 7630 89
+ 3937 17
= 7632 127
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 7631 7637
imp 7638 89
imp 7627 7639
imp 7640 89
imp 7623 7641
imp 7642 89
imp 3799 2922
imp 7643 7644
all 7645
all 7646
spec 1948 127 2550
spec 7647 17 7648
spec 7621 5 7649
spec 7592 1 7650
mp 1935 7651 2550
mp 1512 7652 2550
mp 1943 7572 7653
intro 7654
mp 7571 2550 7655
intro 7656
gen 7657
mp 7499 7568 7658
intro 7659
dne 7660
mp 7497 2550 7661
intro 7662
gen 7663
mp 7492 7494 7664
intro 7665
dne 7666
mp 1952 2550 7667
intro 7668
subst 7467 0 5 6424 7471
mp 7453 7454 7670
intro 7671
mp 1952 2550 7672
intro 7673
mp 6405 7669 7674
intro 7675
dne 7676
intro 7677
gen 7678
gen 7679
intro 7680
gen 7681
mp 7437 7478 7682
mp 1956 7428 7683
intro 7684
imp 5310 5614
imp 1990 1365
all 7687
imp 7688 89
imp 907 7689
imp 7690 89
imp 7691 89
imp 952 7692
imp 7693 89
imp 996 5271
all 7695
imp 7696 89
imp 952 7697
imp 7698 89
imp 7699 89
imp 907 7700
imp 7701 89
imp 7694 7702
all 7703
spec 1385 17 2550
spec 7704 127 7705
spec 7686 1 7706
= 6307 6342
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 5279 5310
imp 7714 7715
+ 255 5313
= 7717 5315
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 952 3781
all 7725
imp 7726 89
imp 1990 7727
imp 7728 89
imp 7729 89
imp 1062 7730
imp 7731 89
imp 7732 5338
imp 7724 7733
all 7734
spec 5362 5 5363
spec 7735 17 7736
spec 7716 1 7737
imp 3667 1789
+ 1428 5
= 7740 142
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
imp 1873 7745
imp 7746 89
imp 7578 7747
imp 7748 89
imp 7739 7749
imp 7750 89
imp 7751 6349
= 1 142
imp 1808 7753
= 1811 255
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 249 7759
imp 7760 89
imp 864 7761
imp 7762 89
imp 7754 7763
imp 7764 89
+ 597 877
= 1410 7766
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7765 7773
all 7774
spec 1915 17 2550
spec 7775 127 7776
spec 7752 5 7777
mp 1935 7778 2550
mp 6306 7738 7779
mp 1512 7780 2550
mp 1504 7707 7781
intro 7782
intro 7783
gen 7784
gen 7785
gen 7786
gen 7787
mp 1949 7685 7788
intro 7789
imp 1788 206
= 6478 142
imp 7792 89
imp 1832 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 1058 7798
imp 7799 89
imp 7791 7800
imp 7801 89
imp 7802 89
all 7803
= 1774 255
imp 7805 89
imp 1003 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 864 7811
imp 7812 89
imp 1850 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
spec 1858 17 2550
spec 7818 5 7819
+ 255 1461
= 1460 7821
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
spec 7826 1 2550
+ 5 70
+ 127 5802
= 7830 7831
spec 1907 0 2550
= 1410 1
+ 163 17
= 7835 1
+ 142 5376
= 1 7837
= 7837 1
= 7837 143
refl 7831
law 7841
subst 7840 5802 0 5817 7842
subst 7839 3573 127 5581 7843
subst 7838 7831 127 7844 7842
= 5 127
imp 1788 7846
+ 877 17
= 7848 142
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
imp 1226 7853
imp 7854 89
imp 1058 7855
imp 7856 89
imp 7847 7857
imp 7858 89
imp 1917 1808
= 162 255
imp 7861 89
imp 1873 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 944 7867
imp 7868 89
imp 7860 7869
imp 7870 89
imp 1917 7753
+ 1461 5
= 7873 255
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
imp 1832 7878
imp 7879 89
imp 944 7880
imp 7881 89
imp 7872 7882
imp 7883 89
imp 7884 7792
imp 7871 7885
imp 3667 1808
= 7 597
imp 7888 89
all 7889
imp 7890 89
+ 6996 1
= 7892 597
imp 7893 89
imp 7891 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 7578 7899
imp 7900 89
imp 7887 7901
imp 7902 89
imp 3667 3954
= 7740 597
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
imp 1873 7909
imp 7910 89
imp 7578 7911
imp 7912 89
imp 7904 7913
imp 7914 89
imp 7915 1875
imp 7903 7916
all 7917
= 1833 545
imp 7919 89
imp 1832 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 1058 7925
imp 7926 89
imp 1828 7927
imp 7928 89
= 1 597
imp 1788 7930
= 1791 545
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 1003 7936
imp 7937 89
imp 1058 7938
imp 7939 89
imp 7931 7940
imp 7941 89
= 1774 597
imp 7942 7943
imp 7929 7944
all 7945
all 7946
spec 1903 127 2550
spec 7947 17 7948
spec 7918 1 7949
spec 7886 5 7950
mp 7802 7951 2550
mp 7859 7952 2550
subst 7836 127 7831 7845 7953
+ 6784 5
= 1 7835
= 7835 42
refl 1811
law 7958
subst 7957 70 6784 6790 7959
subst 7956 1811 7955 7960 7959
+ 5 6784
= 25 42
spec 15 5 2550
spec 7963 6784 7964
= 1410 25
refl 7830
law 7967
subst 7966 70 6784 6790 7968
subst 7834 7962 7955 7965 7969
subst 7834 7955 1811 7961 7970
subst 7834 1811 7831 7954 7971
mp 7832 7833 7972
intro 7973
mp 1909 7829 7974
intro 7975
mp 7828 2550 7976
intro 7977
gen 7978
mp 7804 7820 7979
intro 7980
dne 7981
intro 7982
gen 7983
gen 7984
gen 7985
mp 1916 7790 7986
intro 7987
imp 1917 1788
+ 1864 1
= 7990 255
imp 7991 89
imp 1873 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 944 7997
imp 7998 89
imp 7989 7999
imp 8000 89
imp 7884 1837
imp 8001 8002
imp 944 8003
imp 7915 1878
imp 7903 8005
imp 7578 8006
all 8007
imp 7943 89
imp 1003 8009
imp 8010 89
imp 7942 8011
imp 7929 8012
imp 1058 8013
all 8014
all 8015
spec 1897 127 2550
spec 8016 17 8017
spec 8008 5 8018
spec 8004 1 8019
mp 1058 8020 7557
mp 1844 8021 2550
mp 1802 8022 2550
mp 1775 2550 2550
intro 8024
intro 8025
mp 1777 8023 8026
intro 8027
dne 8028
mp 1775 2550 8029
intro 8030
= 1023 1
mp 1790 2550 2550
intro 8033
intro 8034
mp 1801 2550 8035
intro 8036
dne 8037
mp 1788 8038 2550
spec 3 1 2550
= 1023 13
= 933 1
spec 49 5 2550
= 933 6784
refl 69
law 8045
subst 8044 17 0 2550 8046
subst 8042 6462 0 8043 8047
refl 1774
law 8049
subst 8041 69 0 8048 8050
subst 8032 2 1 8040 8051
subst 8032 1 127 8039 8052
mp 1775 2550 8053
intro 8054
mp 1973 8031 8055
intro 8056
dne 8057
intro 8058
intro 8059
gen 8060
gen 8061
gen 8062
gen 8063
mp 1904 7988 8064
intro 8065
mp 1841 2550 2550
intro 8067
intro 8068
mp 1843 2550 8069
intro 8070
dne 8071
mp 1058 8072 2550
= 1023 142
imp 8074 89
imp 1923 8075
imp 8076 89
= 1924 255
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
imp 1923 8082
imp 8083 89
imp 1863 8079
imp 8085 89
+ 6619 1
= 8087 597
imp 8088 89
imp 7891 8089
imp 8090 89
imp 1918 89
imp 2479 8092
+ 1864 5
= 8094 255
imp 8095 89
imp 1076 8096
imp 8097 89
= 449 597
imp 8099 89
all 8100
imp 8101 89
+ 6619 17
= 8103 597
imp 8104 89
imp 8102 8105
imp 8106 89
+ 1426 1
= 8108 597
imp 8109 89
imp 7891 8110
imp 8111 89
= 142 5
imp 8113 1881
imp 8114 89
imp 8112 8115
imp 8107 8116
= 254 545
imp 8118 89
all 8119
imp 8120 89
* 597 255
+ 8122 127
= 8123 545
imp 8124 89
imp 8121 8125
imp 8126 89
= 7 545
imp 8128 89
all 8129
imp 8130 89
+ 3805 1
= 8132 545
imp 8133 89
imp 8131 8134
imp 8135 89
= 255 5
imp 2479 89
imp 8137 8138
imp 8139 89
imp 8136 8140
imp 8127 8141
all 8142
= 449 685
imp 8144 89
all 8145
imp 8146 89
* 545 597
+ 8148 17
= 8149 685
imp 8150 89
imp 8147 8151
imp 8152 89
= 7 685
imp 8154 89
all 8155
imp 8156 89
+ 5313 1
= 8158 685
imp 8159 89
imp 8157 8160
imp 8161 89
= 597 5
imp 8163 1881
imp 8164 89
imp 8162 8165
imp 8153 8166
all 8167
all 8168
= 449 588
imp 8170 89
all 8171
imp 8172 89
+ 3834 17
= 8174 588
imp 8175 89
imp 8173 8176
imp 8177 89
= 7 588
imp 8179 89
all 8180
imp 8181 89
+ 3823 1
= 8183 588
imp 8184 89
imp 8182 8185
imp 8186 89
imp 8187 1883
imp 8178 8188
all 8189
all 8190
all 8191
= 1865 2166
imp 8193 89
imp 1863 8194
imp 8195 89
= 1874 2166
imp 8197 89
imp 1873 8198
imp 8199 89
imp 8200 1883
imp 8196 8201
all 8202
all 8203
all 8204
all 8205
spec 1890 255 2550
spec 8206 142 8207
spec 8192 127 8208
spec 8169 5 8209
spec 8143 1 8210
spec 8117 17 8211
mp 8098 8212 2550
mp 8086 8213 2550
mp 1918 2550 2550
intro 8215
intro 8216
mp 8093 8214 8217
intro 8218
dne 8219
subst 8091 5 17 8220 2550
intro 8221
mp 1863 2550 2550
mp 8078 8223 2550
intro 8224
mp 8086 8222 8225
mp 1869 2550 8226
intro 8227
gen 8228
mp 8080 2550 8229
intro 8230
dne 8231
intro 8232
mp 8081 2550 2550
intro 8234
intro 8235
mp 8083 2550 8236
intro 8237
dne 8238
mp 8081 8233 8239
intro 8240
mp 1923 2550 2550
intro 8242
intro 8243
mp 8083 2550 8244
intro 8245
dne 8246
mp 1923 8241 8247
intro 8248
imp 1917 7593
imp 944 8084
imp 8251 89
imp 8250 8252
mp 8251 2550 2550
intro 8254
intro 8255
mp 8253 2550 8256
intro 8257
dne 8258
mp 944 8259 2550
mp 8084 8249 8260
intro 8261
mp 1834 2550 2550
intro 8263
intro 8264
mp 1836 2550 8265
intro 8266
dne 8267
mp 1834 8262 8268
intro 8269
mp 1832 2550 2550
intro 8271
intro 8272
mp 1836 2550 8273
intro 8274
dne 8275
mp 1832 8270 8276
intro 8277
mp 1837 8278 2550
mp 8077 2550 8279
intro 8280
gen 8281
mp 1839 8073 8282
intro 8283
dne 8284
intro 8285
intro 8286
intro 8287
gen 8288
gen 8289
gen 8290
gen 8291
mp 1898 8066 8292
intro 8293
spec 922 142 2550
= 371 276
imp 8296 89
all 8297
imp 8298 89
= 371 253
imp 8300 89
all 8301
imp 8302 89
= 254 5
imp 8304 89
all 8305
imp 8306 89
imp 8307 868
imp 8303 8308
imp 123 868
imp 864 8310
all 8311
spec 140 51 2550
spec 8312 183 8313
spec 8309 142 8314
imp 112 520
spec 190 0 2550
spec 8316 17 8317
mp 7550 8318 7552
mp 8299 8315 8319
intro 8223
intro 8321
mp 1868 2550 8322
intro 8323
dne 8324
mp 1863 8320 8325
mp 7578 8295 8326
= 142 17
imp 1879 89
imp 8328 8329
imp 8330 89
= 254 6
imp 8332 89
all 8333
imp 8334 89
* 208 142
+ 8336 127
= 8337 597
imp 8338 89
imp 8335 8339
imp 8340 89
* 208 17
+ 8342 5
= 8343 597
imp 8344 89
imp 188 8345
imp 8346 89
= 128 255
imp 8348 89
all 8349
imp 8350 89
= 2601 127
imp 8352 89
all 8353
imp 8354 89
+ 597 1
= 8356 5
imp 8357 89
all 8358
imp 8359 89
= 8 597
imp 8361 89
all 8362
imp 8363 89
imp 8364 4099
imp 8360 8365
spec 229 142 2550
spec 8366 17 8367
= 449 183
imp 8369 89
all 8370
imp 8371 89
* 6 127
+ 8373 17
= 8374 545
+ 58 142
= 8376 545
imp 8377 948
imp 8375 8378
imp 8372 8379
= 254 276
imp 8381 89
all 8382
imp 8383 89
* 183 5
+ 8385 127
= 8386 685
* 183 1
+ 8388 255
= 8389 685
imp 8390 219
imp 8387 8391
imp 8384 8392
all 8393
= 1554 253
imp 8395 89
all 8396
imp 8397 89
+ 2563 142
= 8399 588
= 282 588
imp 8401 219
imp 8400 8402
imp 8398 8403
all 8404
all 8405
= 262 2166
= 265 2166
imp 8408 219
imp 8407 8409
imp 260 8410
all 8411
all 8412
all 8413
= 262 1657
= 265 1657
imp 8416 219
imp 8415 8417
imp 260 8418
all 8419
all 8420
all 8421
all 8422
spec 274 597 2550
spec 8423 1 8424
spec 8414 5 8425
spec 8406 127 8426
spec 8394 17 8427
spec 8380 142 8428
mp 188 8429 2550
mp 8344 8430 2550
mp 8338 8431 2550
mp 8355 8368 8432
= 1554 183
imp 8434 89
all 8435
imp 8436 89
* 6 255
+ 8438 142
= 8439 545
+ 58 17
= 8441 545
imp 8442 8364
imp 8440 8443
imp 8437 8444
= 2135 276
imp 8446 89
all 8447
imp 8448 89
+ 8385 255
= 8450 685
+ 8388 127
= 8452 685
imp 8453 219
imp 8451 8454
imp 8449 8455
all 8456
= 4001 253
imp 8458 89
all 8459
imp 8460 89
+ 2563 597
= 8462 588
imp 8463 8402
imp 8461 8464
all 8465
all 8466
spec 8414 127 8425
spec 8467 5 8468
spec 8457 142 8469
spec 8445 17 8470
mp 8335 8471 2550
mp 8338 8472 2550
mp 8344 8473 2550
mp 8351 8433 8474
mp 8328 2550 8475
+ 8336 5
= 8337 8477
+ 1 142
= 8479 42
imp 8480 8328
+ 1 255
= 8482 13
imp 8483 8137
all 8484
spec 46 127 2550
spec 8485 5 8486
spec 8481 8336 8487
= 8439 1
= 545 1
= 8374 8441
subst 3954 142 17 8475 5058
refl 8343
law 8493
subst 8491 17 142 8492 8494
= 1 8374
subst 8496 8343 597 2550 8494
subst 8490 8343 8477 8495 8497
subst 8489 597 8477 8498 2550
mp 8478 8488 8499
mp 1879 8476 8500
intro 8501
intro 8502
mp 8344 2550 2550
intro 8504
intro 8505
mp 8346 2550 8506
intro 8507
dne 8508
mp 8344 8503 8509
intro 8510
mp 188 2550 2550
intro 8512
intro 8513
mp 8346 2550 8514
intro 8515
dne 8516
mp 188 8511 8517
intro 8518
+ 6787 17
= 8520 545
imp 8521 89
imp 7532 8522
imp 8523 89
subst 8524 255 208 2550 2550
mp 8347 8519 8525
intro 8526
mp 8338 2550 2550
intro 8528
intro 8529
mp 8340 2550 8530
intro 8531
dne 8532
mp 8338 8527 8533
intro 8534
mp 8335 2550 2550
intro 8536
intro 8537
mp 8340 2550 8538
intro 8539
dne 8540
mp 8335 8535 8541
intro 8542
= 1554 5
imp 8544 89
all 8545
imp 8546 89
+ 3952 142
= 8548 545
imp 8549 89
imp 8547 8550
imp 8551 89
subst 8552 255 208 2550 2550
mp 8341 8543 8553
mp 8331 2550 8554
intro 8555
gen 8556
mp 3671 8327 8557
intro 8558
dne 8559
intro 8560
intro 8561
gen 8562
gen 8563
gen 8564
gen 8565
gen 8566
gen 8567
mp 1891 8294 8568
intro 8569
= 1774 142
imp 8571 89
imp 1003 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 868 8580
spec 1786 5 2550
spec 8581 1 8582
mp 868 8583 6531
imp 7804 89
imp 1917 206
imp 1878 89
all 8587
imp 8588 89
imp 944 8589
imp 8590 89
imp 8586 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
spec 8594 5 2550
imp 1837 8001
imp 1878 7903
all 8599
imp 8011 7929
all 8601
all 8602
spec 1848 127 2550
spec 8603 17 8604
spec 8600 5 8605
spec 8598 1 8606
mp 1778 8607 2550
mp 1844 8597 8608
intro 8609
mp 8596 2550 8610
intro 8611
gen 8612
mp 1780 2550 8613
intro 8614
dne 8615
mp 8585 2550 8616
intro 8617
gen 8618
mp 1783 8584 8619
intro 8620
dne 8621
mp 1857 2550 8622
intro 8623
= 0 0
imp 206 8625
* 5 0
+ 8627 1
= 8628 17
imp 8629 89
imp 249 8630
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
imp 868 8635
imp 8636 89
imp 8626 8637
imp 8638 89
spec 1855 0 2550
intro 6527
mp 8626 2550 8641
imp 868 6519
spec 204 0 2550
spec 8643 1 8644
mp 868 8645 2550
mp 6518 8646 6443
intro 8647
dne 8648
intro 8649
mp 8636 8642 8650
intro 8651
mp 8639 8640 8652
intro 8653
mp 1857 2550 8654
intro 8655
mp 207 8624 8656
intro 8657
dne 8658
gen 8659
gen 8660
mp 1859 8570 8661
intro 8662
spec 8643 17 8644
= 371 183
imp 8665 89
all 8666
imp 8667 89
imp 201 868
imp 8668 8669
spec 8312 208 8313
spec 8670 17 8671
spec 8316 1 8317
mp 112 8673 6524
mp 520 8672 8674
mp 1777 2550 7561
intro 8676
dne 8677
mp 1003 8675 8678
mp 1058 8664 8679
subst 1789 17 0 2550 5442
mp 7545 8680 8681
intro 8682
dne 8683
intro 8684
mp 1828 2550 8685
spec 1838 1 2550
mp 1778 8687 2550
intro 8688
intro 8689
mp 1841 8686 8690
intro 8691
intro 8692
gen 8693
gen 8694
gen 8695
gen 8696
mp 1849 8663 8697
intro 8698
imp 1802 89
all 8700
imp 8701 89
imp 7884 89
all 8703
imp 8704 89
spec 8703 1 2550
imp 1837 7884
imp 1878 7915
all 8708
imp 8011 7942
all 8710
all 8711
spec 1806 127 2550
spec 8712 17 8713
spec 8709 5 8714
spec 8707 1 8715
mp 1778 8716 2550
mp 1802 8706 8717
intro 8718
mp 8705 2550 8719
intro 8720
gen 8721
mp 1780 2550 8722
intro 8723
dne 8724
mp 8702 2550 8725
intro 8726
gen 8727
mp 1783 8584 8728
intro 8729
dne 8730
mp 1825 2550 8731
intro 8732
= 5 5
imp 206 8734
+ 59 17
= 8736 17
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
imp 201 8741
imp 8742 89
imp 868 8743
imp 8744 89
imp 8735 8745
imp 8746 89
spec 1823 5 2550
intro 5573
mp 8735 2550 8749
mp 8744 8750 8650
intro 8751
mp 8747 8748 8752
intro 8753
mp 1825 2550 8754
intro 8755
mp 207 8733 8756
intro 8757
dne 8758
gen 8759
gen 8760
mp 1827 8699 8761
intro 8762
mp 1790 2550 8685
mp 1003 2550 8678
spec 1793 5 2550
mp 1777 2550 8026
intro 8767
dne 8768
mp 1775 8766 8769
intro 8770
mp 1795 8765 8771
intro 8772
intro 8773
mp 1799 8764 8774
intro 8775
intro 8776
gen 8777
gen 8778
gen 8779
gen 8780
mp 1807 8763 8781
intro 8782
spec 922 1 2550
mp 868 8784 2550
imp 7798 89
all 8786
imp 8787 89
imp 7811 89
all 8789
imp 8790 89
subst 1809 5 208 2550 5573
= 7 183
imp 8793 89
all 8794
imp 8795 89
+ 8388 5
= 8797 142
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
imp 8796 8802
imp 8803 89
imp 8804 89
all 8805
spec 532 1 2550
spec 531 17 8807
+ 2563 1
= 8809 255
imp 8810 89
imp 7516 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
= 7 256
imp 8820 89
all 8821
imp 8822 89
+ 261 1
= 8824 597
imp 8825 89
imp 8823 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
spec 8832 1 2550
imp 280 8799
imp 8836 89
spec 8814 5 2550
mp 280 2550 2550
mp 8798 8839 2550
intro 8840
mp 8837 8838 8841
intro 8842
mp 8816 8835 8843
intro 8844
mp 8834 2550 8845
intro 8846
gen 8847
mp 8800 2550 8848
intro 8849
dne 8850
intro 8851
mp 8801 2550 2550
intro 8853
intro 8854
mp 8803 2550 8855
intro 8856
dne 8857
mp 8801 8852 8858
intro 8859
mp 8796 2550 2550
intro 8861
intro 8862
mp 8803 2550 8863
intro 8864
dne 8865
mp 8796 8860 8866
intro 8867
mp 8804 8868 2550
mp 8819 2550 8869
intro 8870
gen 8871
mp 8806 8808 8872
intro 8873
dne 8874
subst 8791 208 5 8792 8875
mp 8788 2550 8876
intro 8877
gen 8878
mp 211 8785 8879
intro 8880
dne 8881
intro 8882
gen 8883
gen 8884
mp 1787 8783 8885
intro 8886
mp 102 2550 7108
spec 92 1 2550
mp 92 2550 8889
intro 2550
intro 8891
gen 8892
mp 1766 8890 8893
intro 8894
mp 1769 8888 8895
intro 8896
gen 8897
mp 1773 8887 8898
intro 8899
+ 1657 755
s 8901
= 405 8902
imp 8903 89
all 8904
imp 8905 89
imp 8906 444
all 8907
all 8908
all 8909
+ 685 256
s 8911
s 8912
* 8913 5
s 8914
= 1672 8915
imp 8916 89
all 8917
imp 8918 89
* 1 8915
+ 8920 1670
= 17 8921
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
imp 8919 8926
imp 8927 89
imp 8928 89
imp 8910 8929
imp 8930 89
imp 8931 89
imp 403 8932
imp 8933 89
imp 8934 89
imp 386 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
s 8902
= 405 8944
imp 8945 89
all 8946
imp 8947 89
imp 8948 444
all 8949
all 8950
all 8951
s 8913
* 8953 5
s 8954
= 1719 8955
imp 8956 89
all 8957
imp 8958 89
* 1 8955
+ 8960 1717
= 17 8961
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
imp 8959 8966
imp 8967 89
imp 8968 89
imp 8952 8969
imp 8970 89
imp 8971 89
imp 403 8972
imp 8973 89
imp 8974 89
imp 386 8975
imp 8976 89
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
imp 8943 8984
imp 8985 89
imp 5675 8986
imp 794 8987
all 8988
all 8989
imp 1757 8990
all 8991
+ 2166 0
s 8993
= 405 8994
imp 8995 89
all 8996
imp 8997 89
imp 8998 444
all 8999
all 9000
all 9001
* 597 142
+ 9003 4530
s 9004
+ 9005 1
+ 545 0
s 9007
s 9008
* 9009 5
s 9010
= 9006 9011
imp 9012 89
all 9013
imp 9014 89
* 1 9011
+ 9016 9004
= 17 9017
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
imp 9015 9022
imp 9023 89
imp 9024 89
imp 9002 9025
imp 9026 89
imp 9027 89
imp 403 9028
imp 9029 89
imp 9030 89
imp 386 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
s 8994
= 405 9040
imp 9041 89
all 9042
imp 9043 89
imp 9044 444
all 9045
all 9046
all 9047
+ 1669 4571
s 9049
+ 9050 1
s 9009
* 9052 5
s 9053
= 9051 9054
imp 9055 89
all 9056
imp 9057 89
* 1 9054
+ 9059 9049
= 17 9060
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
imp 9058 9065
imp 9066 89
imp 9067 89
imp 9048 9068
imp 9069 89
imp 9070 89
imp 403 9071
imp 9072 89
imp 9073 89
imp 386 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
imp 9039 9083
imp 9084 89
imp 513 9085
imp 5708 9086
all 9087
all 9088
ind 1757
+ 1657 0
s 9091
= 405 9092
imp 9093 89
all 9094
imp 9095 89
imp 9096 444
all 9097
all 9098
all 9099
+ 685 0
s 9101
s 9102
* 9103 5
s 9104
= 449 9105
imp 9106 89
all 9107
imp 9108 89
* 1 9105
+ 9110 127
= 17 9111
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
imp 9109 9116
imp 9117 89
imp 9118 89
imp 9100 9119
imp 9120 89
imp 9121 89
imp 403 9122
imp 9123 89
imp 9124 89
imp 386 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
+ 163 70
+ 161 163
= 1 9135
+ 1461 163
= 9137 127
spec 477 5 2550
mp 5708 9139 2550
subst 1809 5 0 9140 5573
+ 5381 877
= 9142 127
+ 5381 5374
= 9144 1
+ 0 17
spec 3 17 2550
+ 0 5800
= 5594 2
refl 9148
law 9150
subst 9149 5800 17 6148 9151
+ 1 5374
= 9144 9153
+ 5376 5800
refl 9155
law 9156
subst 9154 5376 0 5584 9157
subst 9145 9148 9146 9152 9158
subst 9145 9146 17 9147 9159
subst 9143 51 1 5719 9160
subst 9138 0 5 9141 9161
refl 9134
law 9163
subst 9136 9134 17 9162 9164
s 2598
= 256 1
+ 51 142
+ 255 0
s 9169
= 1 9170
= 9170 1
+ 142 51
= 2601 8482
spec 15 142 2550
spec 9174 51 9175
+ 255 51
= 1 9177
= 9177 1
= 9170 208
refl 9166
law 9181
subst 9180 2598 142 2600 9182
addS 142 0
law 9184
subst 9179 9166 253 9183 9185
refl 9173
law 9187
subst 9178 9173 253 9186 9188
subst 9172 253 9173 9189 9183
subst 9172 9173 9168 9176 9190
subst 9171 9166 9168 9191 9182
subst 9167 9173 9168 9176 9189
subst 9167 9168 9166 9192 9193
subst 5438 253 9166 9194 2550
subst 9133 17 9134 9165 9195
mp 9039 2550 9196
s 9092
= 405 9198
imp 9199 89
all 9200
imp 9201 89
imp 9202 444
all 9203
all 9204
all 9205
s 9103
* 9207 5
s 9208
= 449 9209
imp 9210 89
all 9211
imp 9212 89
* 1 9209
+ 9214 127
= 17 9215
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
imp 9213 9220
imp 9221 89
imp 9222 89
imp 9206 9223
imp 9224 89
imp 9225 89
imp 403 9226
imp 9227 89
imp 9228 89
imp 386 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
+ 127 17
+ 877 68
* 127 18
+ 1459 9240
= 1 9241
* 127 13
+ 1459 9243
= 9244 1519
* 127 2
+ 1461 9246
= 9247 1519
+ 0 51
* 127 9249
+ 5367 9250
= 9251 1
+ 17 127
= 1 1519
= 143 8479
spec 15 127 2550
spec 9255 17 9256
refl 9238
law 9258
subst 9254 9238 9253 9257 9259
* 17 9249
+ 127 9261
+ 142 9250
= 9263 143
= 9250 1
= 9250 877
spec 3 51 2550
refl 9261
law 9268
subst 9266 9249 51 9267 9269
subst 9265 5800 17 6148 9270
refl 9262
law 9272
subst 9264 9261 17 9271 9273
+ 1 9250
= 9251 9275
+ 5374 9261
refl 9277
law 9278
subst 9276 5374 127 5593 9279
subst 9252 9262 9238 9274 9280
subst 9252 9238 9253 9257 9281
subst 9252 9253 9238 9260 9282
subst 9248 51 1 5719 9283
subst 9245 0 5 9141 9284
refl 9239
law 9286
subst 9242 9239 9238 9285 9287
+ 545 597
s 9289
+ 9290 1
= 9291 2564
imp 9292 89
all 9293
imp 9294 89
+ 2569 9289
= 17 9296
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
imp 9295 9301
imp 9302 89
imp 9303 89
imp 2562 9304
imp 9305 89
imp 9306 89
imp 403 9307
imp 9308 89
imp 9309 89
imp 386 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
s 9166
= 764 1
+ 51 9168
s 9170
= 1 9322
= 9322 1
+ 9168 51
+ 51 255
+ 9326 51
= 9327 1
+ 51 9173
+ 51 9177
= 9330 371
refl 9329
law 9332
subst 9331 9173 9168 9176 9333
+ 9326 1
+ 51 2601
= 9335 9336
spec 4293 142 4294
spec 9337 51 9338
subst 9328 9329 9321 9334 9339
s 9168
= 1 9327
+ 9168 0
s 9343
+ 9326 0
s 9345
= 9346 208
add0 9168
law 9348
refl 9344
law 9350
subst 9347 9343 9168 9349 9351
addS 9168 0
law 9353
subst 9328 9344 9341 9352 9354
refl 9325
law 9356
subst 9342 9325 9341 9355 9357
= 9322 208
refl 9319
law 9360
subst 9359 9166 9168 9191 9361
subst 9324 9341 9325 9358 9362
subst 9324 9325 9321 9340 9363
subst 9323 9319 9321 9364 9361
= 764 208
refl 556
law 9367
subst 9366 253 9168 9193 9368
subst 9320 9341 9325 9358 9369
subst 9320 9325 9321 9340 9370
subst 9320 9321 9319 9365 9371
= 1554 4500
imp 9373 89
all 9374
imp 9375 89
+ 4505 255
= 17 9377
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
imp 9376 9382
imp 9383 89
imp 9384 89
imp 4498 9385
imp 9386 89
imp 9387 89
imp 403 9388
imp 9389 89
imp 9390 89
imp 386 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
= 2135 2176
imp 9400 89
all 9401
imp 9402 89
+ 2181 597
= 17 9404
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
imp 9403 9409
imp 9410 89
imp 9411 89
imp 2174 9412
imp 9413 89
imp 9414 89
imp 403 9415
imp 9416 89
imp 9417 89
imp 386 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
= 4001 2137
imp 9427 89
all 9428
imp 9429 89
+ 2142 545
= 17 9431
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
imp 9430 9436
imp 9437 89
imp 9438 89
imp 2134 9439
imp 9440 89
imp 9441 89
imp 403 9442
imp 9443 89
imp 9444 89
imp 386 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
all 9451
imp 9452 89
+ 545 127
s 9454
+ 9455 1
= 9456 6023
imp 9457 89
all 9458
imp 9459 89
+ 6028 9454
= 17 9461
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
imp 9460 9466
imp 9467 89
imp 9468 89
imp 6020 9469
imp 9470 89
imp 9471 89
imp 403 9472
imp 9473 89
imp 9474 89
imp 386 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 6186 9483
imp 9453 9484
= 449 6065
imp 9486 89
all 9487
imp 9488 89
+ 6070 127
= 17 9490
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 9489 9495
imp 9496 89
imp 9497 89
imp 6063 9498
imp 9499 89
imp 9500 89
imp 403 9501
imp 9502 89
imp 9503 89
imp 386 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
= 1521 6104
imp 9513 89
all 9514
imp 9515 89
+ 6109 1519
= 17 9517
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
imp 9516 9522
imp 9523 89
imp 9524 89
imp 6101 9525
imp 9526 89
imp 9527 89
imp 403 9528
imp 9529 89
imp 9530 89
imp 386 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
imp 9512 9539
imp 2519 9540
all 9541
spec 1552 142 2550
spec 9542 127 9543
spec 9485 17 9544
mp 9426 9545 2550
mp 9399 9546 2550
subst 9318 556 9319 9372 9547
subst 9237 9238 9239 9288 9548
mp 9082 9197 9549
intro 9550
intro 9551
intro 9552
gen 9553
gen 9554
mp 9089 9090 9555
+ 2264 629
s 9557
= 405 9558
imp 9559 89
all 9560
imp 9561 89
imp 9562 444
all 9563
all 9564
all 9565
* 685 255
+ 9567 1668
s 9568
+ 9569 1
+ 588 598
s 9571
s 9572
* 9573 5
s 9574
= 9570 9575
imp 9576 89
all 9577
imp 9578 89
* 1 9575
+ 9580 9568
= 17 9581
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
imp 9579 9586
imp 9587 89
imp 9588 89
imp 9566 9589
imp 9590 89
imp 9591 89
imp 403 9592
imp 9593 89
imp 9594 89
imp 386 9595
imp 9596 89
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
s 9558
= 405 9604
imp 9605 89
all 9606
imp 9607 89
imp 9608 444
all 9609
all 9610
all 9611
* 685 142
+ 255 142
* 545 9614
+ 9613 9615
s 9616
+ 9617 1
s 9573
* 9619 5
s 9620
= 9618 9621
imp 9622 89
all 9623
imp 9624 89
* 1 9621
+ 9626 9616
= 17 9627
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
imp 9625 9632
imp 9633 89
imp 9634 89
imp 9612 9635
imp 9636 89
imp 9637 89
imp 403 9638
imp 9639 89
imp 9640 89
imp 386 9641
imp 9642 89
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
imp 9603 9650
imp 9651 89
+ 2264 588
s 9653
= 405 9654
imp 9655 89
all 9656
imp 9657 89
imp 9658 444
all 9659
all 9660
all 9661
* 545 255
+ 3834 9663
s 9664
+ 9665 1
+ 588 597
s 9667
s 9668
* 9669 5
s 9670
= 9666 9671
imp 9672 89
all 9673
imp 9674 89
* 1 9671
+ 9676 9664
= 17 9677
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
imp 9675 9682
imp 9683 89
imp 9684 89
imp 9662 9685
imp 9686 89
imp 9687 89
imp 403 9688
imp 9689 89
imp 9690 89
imp 386 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
s 9654
= 405 9700
imp 9701 89
all 9702
imp 9703 89
imp 9704 444
all 9705
all 9706
all 9707
+ 127 255
* 545 9709
+ 9567 9710
s 9711
+ 9712 1
s 9669
* 9714 5
s 9715
= 9713 9716
imp 9717 89
all 9718
imp 9719 89
* 1 9716
+ 9721 9711
= 17 9722
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
imp 9720 9727
imp 9728 89
imp 9729 89
imp 9708 9730
imp 9731 89
imp 9732 89
imp 403 9733
imp 9734 89
imp 9735 89
imp 386 9736
imp 9737 89
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
imp 9699 9745
imp 9746 89
+ 2614 2747
s 9748
= 405 9749
imp 9750 89
all 9751
imp 9752 89
imp 9753 444
all 9754
all 9755
all 9756
+ 2166 546
s 9758
s 9759
* 9760 5
s 9761
= 449 9762
imp 9763 89
all 9764
imp 9765 89
* 1 9762
+ 9767 127
= 17 9768
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
imp 9766 9773
imp 9774 89
imp 9775 89
imp 9757 9776
imp 9777 89
imp 9778 89
imp 403 9779
imp 9780 89
imp 9781 89
imp 386 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
* 142 42
+ 6996 9791
+ 6996 1459
+ 1669 6996
= 1 9794
+ 1669 1428
* 255 5807
+ 1669 9797
= 9796 9798
refl 9792
law 9800
subst 9799 42 5 6145 9801
refl 9793
law 9803
subst 9795 9793 9792 9802 9804
* 588 597
+ 142 597
* 685 9807
+ 9806 9808
s 9809
+ 9810 1
= 9811 2564
imp 9812 89
all 9813
imp 9814 89
+ 2569 9809
= 17 9816
imp 9817 89
all 9818
imp 9819 89
imp 9820 89
imp 9815 9821
imp 9822 89
imp 9823 89
imp 2562 9824
imp 9825 89
imp 9826 89
imp 403 9827
imp 9828 89
imp 9829 89
imp 386 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
+ 597 127
s 9839
s 9840
+ 597 276
s 9842
+ 545 142
s 9844
s 9845
= 9846 1
+ 127 597
+ 51 9848
+ 51 9849
+ 545 253
s 9851
= 1 9852
= 9852 1
+ 9849 51
+ 142 545
+ 51 9856
+ 9857 51
= 9858 1
+ 9848 51
+ 51 9860
+ 9856 51
+ 51 9862
= 9863 371
= 9862 1
+ 51 597
+ 127 9866
+ 142 371
+ 51 143
= 9868 9869
+ 255 8
+ 5 2601
= 9871 9872
all 9873
spec 34 127 2550
spec 9874 51 9875
spec 9870 597 9876
+ 597 51
+ 127 9878
+ 545 51
+ 142 9880
= 9881 143
spec 3505 51 3506
refl 9879
law 9884
subst 9882 9878 9866 9883 9885
+ 9856 1
+ 142 3491
= 9887 9888
+ 1040 1
= 9890 9871
all 9891
spec 23 127 2550
spec 9892 597 9893
spec 9889 51 9894
subst 9865 9879 9867 9886 9895
subst 9865 9867 9849 9877 9896
refl 9861
law 9898
subst 9864 9860 9849 9897 9899
+ 9857 1
+ 51 9887
= 9901 9902
spec 4293 9848 4294
spec 9903 51 9904
subst 9859 9861 9850 9900 9905
s 9849
= 1 9858
+ 9849 0
s 9909
+ 9857 0
s 9911
= 9912 208
add0 9849
law 9914
refl 9910
law 9916
subst 9913 9909 9849 9915 9917
addS 9849 0
law 9919
subst 9859 9910 9907 9918 9920
refl 9855
law 9922
subst 9908 9855 9907 9921 9923
= 9852 208
= 9851 1
+ 597 3530
+ 545 9168
= 9928 1
+ 51 9839
+ 51 9844
= 9931 371
spec 3505 127 3506
refl 9930
law 9934
subst 9932 9839 9848 9933 9935
+ 545 371
+ 51 3491
= 9937 9938
spec 3522 51 3523
spec 9939 127 9940
subst 9929 9930 9849 9936 9941
= 9851 3491
= 253 1
spec 9255 51 9256
= 1 9173
= 9173 1
= 9166 208
refl 3574
law 9949
subst 9948 3573 127 5581 9950
addS 127 0
law 9952
subst 9947 3574 276 9951 9953
refl 3568
law 9955
subst 9946 3568 276 9954 9956
subst 9944 3568 3530 9945 9957
refl 9842
law 9959
subst 9943 276 3530 9958 9960
subst 9926 9927 9849 9942 9961
refl 9843
law 9963
subst 9925 9842 9849 9962 9964
subst 9854 9907 9855 9924 9965
subst 9854 9855 9850 9906 9966
subst 9853 9843 9850 9967 9964
= 9846 208
= 9845 1
s 9848
= 1 9862
+ 9848 0
s 9973
+ 9856 0
s 9975
= 9976 208
add0 9848
law 9978
refl 9974
law 9980
subst 9977 9973 9848 9979 9981
addS 9848 0
law 9983
subst 9865 9974 9971 9982 9984
refl 9860
law 9986
subst 9972 9860 9971 9985 9987
= 9845 208
refl 9840
law 9990
subst 9989 9839 9848 9933 9991
subst 9970 9971 9860 9988 9992
subst 9970 9860 9849 9897 9993
refl 9841
law 9995
subst 9969 9840 9849 9994 9996
subst 9847 9907 9855 9924 9997
subst 9847 9855 9850 9906 9998
subst 9847 9850 9843 9968 9999
mp 9744 2550 2550
intro 10001
intro 10002
mp 9746 2550 10003
intro 10004
dne 10005
subst 9838 9841 9843 10000 10006
subst 9790 9792 9793 9805 10007
mp 9603 2550 10008
s 9749
= 405 10010
imp 10011 89
all 10012
imp 10013 89
imp 10014 444
all 10015
all 10016
all 10017
s 9760
* 10019 5
s 10020
= 449 10021
imp 10022 89
all 10023
imp 10024 89
* 1 10021
+ 10026 127
= 17 10027
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
imp 10025 10032
imp 10033 89
imp 10034 89
imp 10018 10035
imp 10036 89
imp 10037 89
imp 403 10038
imp 10039 89
imp 10040 89
imp 386 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
+ 1428 161
+ 10050 9792
* 142 18
+ 1426 10052
* 255 9238
+ 6630 10054
= 1 10055
* 255 128
+ 5113 10057
+ 3805 4530
+ 10059 9798
= 10058 10060
* 597 5807
+ 127 5807
* 255 10063
+ 10062 10064
= 10065 1
+ 2005 2000
+ 2005 10067
+ 3952 10068
+ 7179 10069
= 1 10060
= 10060 1
+ 3952 2005
+ 7179 10067
+ 10073 10074
+ 2660 6839
* 5 255
+ 6839 6834
+ 10077 10078
+ 10076 10079
= 10080 1
+ 7179 10068
+ 3952 10082
+ 10077 1
+ 2660 10084
+ 10077 5106
= 10085 10086
+ 3438 8
+ 5 5083
= 10088 10089
all 10090
spec 34 3952 2550
spec 10091 7179 10092
spec 10087 10068 10093
+ 2005 10074
+ 3952 10095
+ 6839 10079
+ 2660 10097
= 10098 5106
+ 6839 10084
+ 6839 1
+ 10077 10101
= 10100 10102
+ 6849 8
+ 6849 1
+ 5 10105
= 10104 10106
all 10107
spec 34 2005 2550
spec 10108 7179 10109
spec 10103 10067 10110
refl 10096
law 10112
subst 10099 10095 10082 10111 10113
+ 10076 1
+ 2660 10101
= 10115 10116
+ 3438 5
+ 10118 1
= 10119 10088
all 10120
spec 23 3952 2550
spec 10121 2005 10122
spec 10117 10074 10123
subst 10081 10096 10083 10114 10124
subst 10081 10083 10070 10094 10125
+ 10073 9792
+ 10076 9798
= 10128 10115
= 9798 1
+ 7179 2005
+ 2000 10131
+ 10077 6839
+ 6834 10133
= 10134 1
+ 2000 2005
+ 7179 10136
+ 6834 6839
+ 10077 10138
= 10139 10084
+ 6834 1
+ 1 6834
= 10141 10142
spec 15 2000 2550
spec 10143 2005 10144
refl 10137
law 10146
subst 10140 10136 10067 10145 10147
+ 6834 10084
+ 10077 10141
= 10149 10150
+ 6844 8
+ 6844 1
+ 5 10153
= 10152 10154
all 10155
spec 34 2000 2550
spec 10156 7179 10157
spec 10151 2005 10158
subst 10135 10137 10074 10148 10159
+ 2000 9791
+ 6834 9797
= 10162 10141
= 9797 1
+ 1461 161
+ 1426 4530
= 10166 1
+ 7179 161
+ 10077 4530
= 10169 10084
refl 10168
law 10171
subst 10170 161 2005 7156 10172
+ 1 4530
= 10166 10174
spec 7154 1 7155
refl 10165
law 10177
subst 10175 1461 7179 10176 10178
subst 10167 10168 10131 10173 10179
* 255 8
+ 1426 1428
= 10181 10182
* 597 8
+ 3805 5113
= 10184 10185
all 10186
spec 74 142 2550
spec 10187 1 10188
spec 10183 17 10189
subst 10164 10165 10131 10180 10190
refl 10161
law 10192
subst 10163 9791 10131 10191 10193
+ 1 9797
= 9798 10195
spec 5115 17 5116
subst 10196 6996 2000 10197 9801
subst 10130 10161 10132 10194 10198
subst 10130 10132 10074 10160 10199
refl 10127
law 10201
subst 10129 9792 10074 10200 10202
+ 1 9798
= 10060 10204
= 10059 1
+ 3952 161
+ 2660 4530
= 10208 5106
refl 10207
law 10210
subst 10209 161 2005 7156 10211
= 10059 10174
refl 10050
law 10214
subst 10213 1428 3952 5117 10215
subst 10206 10207 10073 10212 10216
refl 10051
law 10218
subst 10205 10050 10073 10217 10219
subst 10072 10127 10075 10203 10220
subst 10072 10075 10070 10126 10221
subst 10071 10051 10070 10222 10219
+ 3952 2000
+ 2005 2005
+ 7179 10225
+ 10224 10226
+ 2660 6834
+ 6839 6839
+ 10077 10229
+ 10228 10230
= 10231 1
+ 2000 10226
+ 3952 10233
+ 6834 10230
+ 2660 10235
= 10236 5106
= 10235 1
+ 2000 10225
+ 7179 10239
+ 6834 10229
+ 10077 10241
= 10242 10084
= 10241 1
+ 2005 10136
+ 6839 10138
= 10246 10101
refl 10245
law 10248
subst 10247 10136 10067 10145 10249
+ 6834 10101
+ 6839 10141
= 10251 10252
spec 10156 2005 10157
spec 10253 2005 10254
subst 10244 10245 10068 10250 10255
refl 10240
law 10257
subst 10243 10239 10068 10256 10258
spec 10151 10225 10158
subst 10238 10240 10082 10259 10260
refl 10234
law 10262
subst 10237 10233 10082 10261 10263
+ 10228 1
+ 2660 10141
= 10265 10266
spec 10121 2000 10122
spec 10267 10226 10268
subst 10232 10234 10083 10264 10269
subst 10232 10083 10070 10094 10270
+ 17 42
* 142 10272
+ 10224 10273
+ 10228 10064
= 10275 10265
= 10064 1
+ 17 17
+ 1 10278
* 142 10279
+ 127 127
+ 5 10281
* 255 10282
= 10283 1
* 142 10278
+ 1461 10285
* 255 10281
+ 1426 10287
= 10288 1
+ 7179 10285
+ 10077 10287
= 10291 10084
= 10287 1
+ 161 161
+ 4530 4530
= 10295 1
+ 2005 161
+ 6839 4530
= 10298 10101
refl 10297
law 10300
subst 10299 161 2005 7156 10301
= 10295 10174
refl 10294
law 10304
subst 10303 161 2005 7156 10305
subst 10296 10297 10225 10302 10306
+ 4530 1428
= 10057 10308
spec 10187 17 10188
spec 10309 17 10310
subst 10293 10294 10225 10307 10311
refl 10290
law 10313
subst 10292 10285 10225 10312 10314
+ 1 10287
= 10288 10316
refl 10286
law 10318
subst 10317 1461 7179 10176 10319
subst 10289 10290 10226 10315 10320
spec 10183 10278 10189
subst 10284 10286 10226 10321 10322
= 10064 1428
+ 127 8
+ 5 128
= 10325 10326
spec 4233 1 4234
spec 10327 17 10328
refl 10273
law 10330
subst 10324 10272 10279 10329 10331
subst 10277 10280 10226 10323 10332
refl 10274
law 10334
subst 10276 10273 10226 10333 10335
+ 1 10064
= 10065 10337
* 255 42
= 10062 1
+ 1428 6996
+ 3805 1669
= 10342 1
+ 3952 6996
+ 2660 1669
= 10345 5106
refl 10344
law 10347
subst 10346 6996 2000 10197 10348
+ 1 1669
= 10342 10350
refl 10341
law 10352
subst 10351 1428 3952 5117 10353
subst 10343 10344 10224 10349 10354
* 545 8
+ 5313 3937
= 10356 10357
all 10358
spec 74 255 2550
spec 10359 1 10360
spec 10186 17 10361
subst 10340 10341 10224 10355 10362
+ 10339 10273
refl 10364
law 10365
subst 10338 10339 10224 10363 10366
subst 10066 10274 10227 10336 10367
subst 10066 10227 10070 10271 10368
subst 10066 10070 10051 10223 10369
subst 10061 42 5 6145 10370
refl 10053
law 10372
subst 10056 10053 10051 10371 10373
* 685 597
+ 3860 10375
+ 10376 9809
s 10377
+ 10378 1
= 10379 2564
imp 10380 89
all 10381
imp 10382 89
+ 2569 10377
= 17 10384
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
imp 10383 10389
imp 10390 89
imp 10391 89
imp 2562 10392
imp 10393 89
imp 10394 89
imp 403 10395
imp 10396 89
imp 10397 89
imp 386 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
s 9841
s 9843
s 9846
= 10409 1
+ 51 9850
s 9852
= 1 10412
= 10412 1
+ 9850 51
+ 51 9857
+ 10416 51
= 10417 1
+ 51 9855
+ 51 9858
= 10420 371
refl 10419
law 10422
subst 10421 9855 9850 9906 10423
+ 10416 1
+ 51 9901
= 10425 10426
spec 4293 9849 4294
spec 10427 51 10428
subst 10418 10419 10411 10424 10429
s 9850
= 1 10417
+ 9850 0
s 10433
+ 10416 0
s 10435
= 10436 208
add0 9850
law 10438
refl 10434
law 10440
subst 10437 10433 9850 10439 10441
addS 9850 0
law 10443
subst 10418 10434 10431 10442 10444
refl 10415
law 10446
subst 10432 10415 10431 10445 10447
= 10412 208
refl 10408
law 10450
subst 10449 9843 9850 9967 10451
subst 10414 10431 10415 10448 10452
subst 10414 10415 10411 10430 10453
subst 10413 10408 10411 10454 10451
= 10409 208
refl 10407
law 10457
subst 10456 9841 9850 9999 10458
subst 10410 10431 10415 10448 10459
subst 10410 10415 10411 10430 10460
subst 10410 10411 10408 10455 10461
+ 2614 2166
s 10463
= 405 10464
imp 10465 89
all 10466
imp 10467 89
imp 10468 444
all 10469
all 10470
all 10471
s 10376
+ 10473 1
+ 2166 545
s 10475
s 10476
* 10477 5
s 10478
= 10474 10479
imp 10480 89
all 10481
imp 10482 89
* 1 10479
+ 10484 10376
= 17 10485
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
imp 10483 10490
imp 10491 89
imp 10492 89
imp 10472 10493
imp 10494 89
imp 10495 89
imp 403 10496
imp 10497 89
imp 10498 89
imp 386 10499
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
s 10464
= 405 10508
imp 10509 89
all 10510
imp 10511 89
imp 10512 444
all 10513
all 10514
all 10515
s 10477
* 10517 5
s 10518
= 449 10519
imp 10520 89
all 10521
imp 10522 89
* 1 10519
+ 10524 127
= 17 10525
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
imp 10523 10530
imp 10531 89
imp 10532 89
imp 10516 10533
imp 10534 89
imp 10535 89
imp 403 10536
imp 10537 89
imp 10538 89
imp 386 10539
imp 10540 89
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
s 10508
= 405 10548
imp 10549 89
all 10550
imp 10551 89
imp 10552 444
all 10553
all 10554
all 10555
+ 10376 127
s 10557
+ 10558 1
s 10517
* 10560 5
s 10561
= 10559 10562
imp 10563 89
all 10564
imp 10565 89
* 1 10562
+ 10567 10557
= 17 10568
imp 10569 89
all 10570
imp 10571 89
imp 10572 89
imp 10566 10573
imp 10574 89
imp 10575 89
imp 10556 10576
imp 10577 89
imp 10578 89
imp 403 10579
imp 10580 89
imp 10581 89
imp 386 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
imp 10547 10590
imp 10507 10591
+ 2778 1657
s 10593
= 405 10594
imp 10595 89
all 10596
imp 10597 89
imp 10598 444
all 10599
all 10600
all 10601
* 1706 5
s 10603
= 254 10604
imp 10605 89
all 10606
imp 10607 89
* 1 10604
+ 10609 142
= 17 10610
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
imp 10608 10615
imp 10616 89
imp 10617 89
imp 10602 10618
imp 10619 89
imp 10620 89
imp 403 10621
imp 10622 89
imp 10623 89
imp 386 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
s 10594
= 405 10633
imp 10634 89
all 10635
imp 10636 89
imp 10637 444
all 10638
all 10639
all 10640
s 1706
* 10642 5
s 10643
= 449 10644
imp 10645 89
all 10646
imp 10647 89
* 1 10644
+ 10649 127
= 17 10650
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 10648 10655
imp 10656 89
imp 10657 89
imp 10641 10658
imp 10659 89
imp 10660 89
imp 403 10661
imp 10662 89
imp 10663 89
imp 386 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
s 10633
= 405 10673
imp 10674 89
all 10675
imp 10676 89
imp 10677 444
all 10678
all 10679
all 10680
s 10642
* 10682 5
s 10683
= 1521 10684
imp 10685 89
all 10686
imp 10687 89
* 1 10684
+ 10689 1519
= 17 10690
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
imp 10688 10695
imp 10696 89
imp 10697 89
imp 10681 10698
imp 10699 89
imp 10700 89
imp 403 10701
imp 10702 89
imp 10703 89
imp 386 10704
imp 10705 89
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
imp 10672 10712
imp 10632 10713
all 10714
spec 1552 9840 2550
spec 10715 10050 10716
spec 10592 9792 10717
mp 9699 2550 2550
intro 10719
intro 10720
mp 9746 2550 10721
intro 10722
dne 10723
mp 9699 10718 10724
mp 9744 10725 10006
subst 10406 10407 10408 10462 10726
subst 10049 10051 10053 10374 10727
mp 9649 10009 10728
intro 10729
intro 10730
+ 3860 3834
s 10732
+ 10733 1
= 10734 10479
imp 10735 89
all 10736
imp 10737 89
+ 10484 10732
= 17 10739
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
imp 10738 10744
imp 10745 89
imp 10746 89
imp 10472 10747
imp 10748 89
imp 10749 89
imp 403 10750
imp 10751 89
imp 10752 89
imp 386 10753
imp 10754 89
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
* 685 1519
+ 5191 10762
s 10763
+ 10764 1
= 10765 10519
imp 10766 89
all 10767
imp 10768 89
+ 10524 10763
= 17 10770
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
imp 10769 10775
imp 10776 89
imp 10777 89
imp 10516 10778
imp 10779 89
imp 10780 89
imp 403 10781
imp 10782 89
imp 10783 89
imp 386 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
imp 10761 10793
imp 10794 89
imp 4528 10795
imp 4490 10796
* 2166 142
+ 10798 5191
s 10799
+ 10800 1
= 10801 10604
imp 10802 89
all 10803
imp 10804 89
+ 10609 10799
= 17 10806
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 10805 10811
imp 10812 89
imp 10813 89
imp 10602 10814
imp 10815 89
imp 10816 89
imp 403 10817
imp 10818 89
imp 10819 89
imp 386 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
* 588 1519
+ 4422 10829
s 10830
+ 10831 1
= 10832 10644
imp 10833 89
all 10834
imp 10835 89
+ 10649 10830
= 17 10837
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
imp 10836 10842
imp 10843 89
imp 10844 89
imp 10641 10845
imp 10846 89
imp 10847 89
imp 403 10848
imp 10849 89
imp 10850 89
imp 386 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
imp 10828 10860
imp 10861 89
imp 6186 10862
imp 5473 10863
all 10864
spec 10865 1 2550
spec 10797 17 10866
mp 5757 10867 2550
mp 5876 10868 2550
mp 9747 10731 10869
mp 9652 2550 10870
intro 10871
gen 10872
mp 5759 5760 10873
intro 10874
dne 10875
intro 10876
intro 10877
gen 10878
gen 10879
intro 10880
gen 10881
mp 8992 9556 10882
intro 10883
intro 10884
gen 10885
gen 10886
gen 10887
mp 1763 8900 10888
intro 10889
s 9614
+ 10891 1
= 10892 1620
imp 10893 89
all 10894
imp 10895 89
+ 1625 9614
= 17 10897
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
imp 10896 10902
imp 10903 89
imp 10904 89
imp 1617 10905
imp 10906 89
imp 10907 89
imp 403 10908
imp 10909 89
imp 10910 89
imp 386 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
= 254 5915
imp 10920 89
all 10921
imp 10922 89
+ 5920 142
= 17 10924
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
imp 10923 10929
imp 10930 89
imp 10931 89
imp 5912 10932
imp 10933 89
imp 10934 89
imp 403 10935
imp 10936 89
imp 10937 89
imp 386 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
imp 5943 119
imp 10946 10947
= 254 6023
imp 10949 89
all 10950
imp 10951 89
+ 6028 142
= 17 10953
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
imp 10952 10958
imp 10959 89
imp 10960 89
imp 6020 10961
imp 10962 89
imp 10963 89
imp 403 10964
imp 10965 89
imp 10966 89
imp 386 10967
imp 10968 89
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
all 10973
imp 10974 89
imp 6051 119
imp 10975 10976
all 10977
spec 754 404 2550
spec 10978 1 10979
spec 10948 18 10980
mp 1648 10981 2550
+ 9840 1
= 10983 5915
imp 10984 89
all 10985
imp 10986 89
+ 5920 9839
= 17 10988
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
imp 10987 10993
imp 10994 89
imp 10995 89
imp 5912 10996
imp 10997 89
imp 10998 89
imp 403 10999
imp 11000 89
imp 11001 89
imp 386 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
all 11008
imp 11009 89
imp 4528 11010
imp 9426 11011
= 1521 6023
imp 11013 89
all 11014
imp 11015 89
+ 6028 1519
= 17 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
imp 11016 11022
imp 11023 89
imp 11024 89
imp 6020 11025
imp 11026 89
imp 11027 89
imp 403 11028
imp 11029 89
imp 11030 89
imp 386 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
imp 6186 11039
imp 5473 11040
all 11041
spec 1552 127 2550
spec 11042 17 11043
spec 11012 5 11044
mp 1581 11045 2550
mp 1608 11046 2550
mp 10919 10982 11047
intro 11048
intro 11049
intro 11050
gen 11051
gen 11052
gen 11053
gen 11054
mp 1656 10890 11055
intro 11056
= 1293 1620
imp 11058 89
all 11059
imp 11060 89
+ 1625 1291
= 17 11062
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
imp 11061 11067
imp 11068 89
imp 11069 89
imp 1617 11070
imp 11071 89
imp 11072 89
imp 403 11073
imp 11074 89
imp 11075 89
imp 386 11076
imp 11077 89
imp 11078 89
all 11079
imp 11080 89
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
imp 5757 11085
imp 11086 89
imp 11087 89
all 11088
= 1293 5915
imp 11090 89
all 11091
imp 11092 89
+ 5920 1291
= 17 11094
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
imp 11093 11099
imp 11100 89
imp 11101 89
imp 5912 11102
imp 11103 89
imp 11104 89
imp 403 11105
imp 11106 89
imp 11107 89
imp 386 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
imp 11116 89
imp 2451 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
imp 668 11122
spec 1332 17 2550
spec 11123 1 11124
mp 821 11125 2550
s 9709
+ 11127 1
= 11128 5915
imp 11129 89
all 11130
imp 11131 89
+ 5920 9709
= 17 11133
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
imp 11132 11138
imp 11139 89
imp 11140 89
imp 5912 11141
imp 11142 89
imp 11143 89
imp 403 11144
imp 11145 89
imp 11146 89
imp 386 11147
imp 11148 89
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
imp 2451 119
imp 4490 11156
imp 2478 119
imp 5473 11158
all 11159
spec 754 127 2550
spec 11160 1 11161
spec 11157 17 11162
mp 5757 2550 2550
intro 11164
intro 11165
mp 11086 2550 11166
intro 11167
dne 11168
mp 5757 11163 11169
mp 1581 11170 2550
mp 11084 2550 2550
intro 11172
intro 11173
mp 11086 2550 11174
intro 11175
dne 11176
subst 11155 1 17 11171 11177
mp 10919 2550 11178
intro 11179
gen 11180
mp 11089 11126 11181
intro 11182
dne 11183
intro 11184
intro 11185
gen 11186
gen 11187
gen 11188
mp 1553 11057 11189
intro 11190
spec 1423 5 6222
+ 255 877
= 6248 11193
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
imp 6262 6255
imp 11200 11201
+ 255 1459
= 11203 1471
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
all 11208
imp 11209 89
= 11203 1462
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 1469 11217
imp 11210 11218
all 11219
spec 1456 5 6283
spec 11220 17 11221
spec 11202 0 11222
= 1410 11193
imp 11224 89
all 11225
imp 11226 89
imp 11227 89
all 11228
imp 11229 89
imp 6262 11230
spec 1480 17 6296
spec 11231 5 11232
imp 6340 6262
imp 3677 11234
spec 6328 17 6330
spec 11235 5 11236
mp 1501 2550 2550
intro 11238
intro 11239
mp 1503 2550 11240
intro 11241
dne 11242
mp 1500 11243 6566
intro 11244
dne 11245
mp 1062 11237 11246
mp 1436 11247 2550
mp 6239 11233 11248
mp 6294 11223 11249
spec 1493 17 6368
mp 1503 2550 6587
intro 11252
dne 11253
mp 996 11251 11254
mp 6221 11250 11255
mp 6231 11192 11256
mp 907 2550 11257
mp 1062 2550 11246
imp 1990 996
imp 952 11260
all 11261
imp 11262 89
imp 3677 11263
imp 11264 89
imp 11265 89
imp 2412 11266
mp 11265 2550 2550
intro 11268
intro 11269
mp 11267 2550 11270
intro 11271
dne 11272
mp 11262 2550 2550
intro 11274
intro 11275
mp 11264 11273 11276
intro 11277
dne 11278
spec 11261 1 11279
+ 255 69
= 11281 6214
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
all 11286
imp 11287 89
spec 1423 127 6222
= 11281 6287
imp 11290 89
all 11291
imp 11292 89
imp 11293 89
all 11294
imp 11295 89
+ 597 163
= 11297 11193
imp 11298 89
all 11299
imp 11300 89
imp 11301 89
all 11302
imp 11303 89
= 11297 5794
imp 11305 89
all 11306
imp 11307 89
imp 11308 89
all 11309
imp 11310 89
imp 6262 11311
imp 11304 11312
+ 545 1459
= 11314 1471
imp 11315 89
all 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
= 11314 1462
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 1469 11328
imp 11321 11329
all 11330
spec 1456 127 6283
spec 11331 17 11332
spec 11313 0 11333
+ 255 70
= 6213 11335
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
all 11340
imp 11341 89
spec 11231 127 11232
= 7717 6318
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
imp 11350 6262
imp 6650 11351
= 877 545
imp 11353 89
all 11354
imp 11355 89
+ 127 3823
+ 17 3825
= 11357 11358
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11365 1469
imp 11356 11366
all 11367
spec 1490 142 6329
spec 11368 17 11369
spec 11352 127 11370
mp 952 11371 2550
= 5314 6318
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
+ 597 3937
= 6351 11380
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11379 11387
+ 17 3823
= 11389 5343
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 11365 11396
all 11397
spec 1481 142 2550
spec 11398 127 11399
spec 11388 17 11400
mp 5302 11401 2550
mp 7714 11372 11402
mp 11342 11343 11403
mp 11296 11334 11404
mp 996 11251 2550
mp 6221 11405 11406
mp 11288 11289 11407
mp 1062 11280 11408
mp 952 11409 2550
intro 11410
intro 11411
gen 11412
mp 1506 11259 11413
intro 11414
mp 1509 11258 11415
intro 11416
intro 11417
intro 11418
gen 11419
gen 11420
gen 11421
gen 11422
mp 1518 11191 11423
intro 11424
+ 0 1461
= 1460 11426
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
all 11431
imp 11432 89
= 5809 1411
imp 11434 89
all 11435
imp 11436 89
spec 11431 0 2550
= 5803 6214
spec 11435 1 2550
+ 0 163
= 1 11441
= 11441 1
+ 0 6784
spec 3 6784 2550
= 11441 2
refl 6214
law 11447
subst 11446 70 6784 6790 11448
subst 11443 11444 6784 11445 11449
subst 11442 6214 6784 11450 11448
subst 6534 6784 6214 11451 6790
subst 1880 70 6214 11452 6547
subst 5811 5 6214 11453 5821
mp 11439 11440 11454
intro 11455
mp 11437 11438 11456
intro 11457
mp 11433 2550 11458
intro 11459
gen 11460
mp 1421 2550 11461
intro 11462
dne 11463
intro 11464
gen 11465
gen 11466
mp 1495 11425 11467
intro 11468
+ 127 5113
= 6307 11470
imp 11471 89
all 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
+ 142 3937
= 7717 11478
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
+ 597 3823
+ 255 3825
= 11486 11487
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
all 11492
imp 11493 89
* 545 933
+ 255 11495
= 11496 11478
imp 11497 89
all 11498
imp 11499 89
spec 11492 69 2550
* 597 69
+ 142 11502
* 597 70
+ 127 11504
= 11503 11505
spec 11498 70 2550
= 11496 1
* 6630 5
+ 142 11509
* 1715 17
+ 255 11511
= 11512 1
+ 255 6630
= 11514 1
= 6307 1
+ 127 7003
* 1715 5
+ 142 11518
= 11519 1
* 17 597
* 1 11521
+ 11522 127
* 545 163
+ 142 11524
= 1 11525
= 11525 1
+ 127 11522
spec 9255 11522 9256
= 11525 143
= 11524 1
* 597 6784
* 545 6881
= 11533 1
* 1 6630
* 5 1715
= 11536 59
spec 5091 17 5092
refl 11535
law 11539
subst 11537 6630 11521 11538 11540
* 5114 17
* 5 545
* 11543 1
* 5 3937
= 11544 11545
spec 85 597 7276
spec 11546 17 11547
* 5113 17
* 5313 127
= 11550 6787
spec 5091 1 5092
refl 11549
law 11553
subst 11551 5113 5114 11552 11554
= 1 11550
* 5313 1
* 545 59
= 11557 11558
* 3823 1
* 685 59
= 11560 11561
all 11562
spec 86 597 2550
spec 11563 1 11564
spec 11559 17 11565
subst 11556 11549 11532 11566 11554
subst 11534 11549 11542 11555 11567
subst 11534 11542 11535 11548 11568
subst 11534 11535 11522 11541 11569
= 11524 3937
refl 11504
law 11572
subst 11571 70 6784 6790 11573
subst 11531 11532 11522 11570 11574
refl 11505
law 11576
subst 11530 11504 11522 11575 11577
subst 11527 11528 11523 11529 11578
subst 11526 11505 11523 11579 11577
= 11519 143
= 11518 1
* 11521 1
* 127 545
* 11584 5
= 11585 1
* 17 5114
* 127 11543
= 11588 1
* 6784 597
spec 7305 597 7306
* 70 597
* 163 545
= 11593 5090
refl 11592
law 11595
subst 11594 70 6784 6790 11596
= 1 11593
spec 7172 597 7316
subst 11598 11592 11587 11599 11596
subst 11589 11592 11590 11597 11600
subst 11589 11590 11522 11591 11601
* 17 5113
* 127 5313
= 11604 877
refl 11603
law 11606
subst 11605 5113 5114 11552 11607
* 11584 1
* 127 3937
= 11609 11610
spec 7314 597 7315
spec 11611 1 11612
subst 11586 11603 11587 11608 11613
subst 11586 11587 11522 11602 11614
= 11518 64
refl 7003
law 11617
subst 11616 6630 11521 11538 11618
subst 11582 11583 11522 11615 11619
refl 11517
law 11621
subst 11581 7003 11522 11620 11622
subst 11520 11528 11523 11529 11623
subst 11520 11523 11505 11580 11624
+ 142 64
= 6307 11626
= 1 1715
refl 6630
law 11629
subst 11628 6630 255 2550 11630
refl 1429
law 11632
subst 11627 255 6630 11631 11633
subst 11516 11517 11505 11625 11634
subst 11515 1429 11505 11635 2550
+ 255 6784
= 11512 11637
refl 11510
law 11639
subst 11638 6630 255 2550 11640
subst 11513 1427 11505 11636 11641
* 5 11521
+ 11643 142
= 1 11512
+ 142 11643
spec 9174 11643 9175
= 11512 2601
= 11511 1
* 11521 5
* 11584 17
= 11651 1
* 17 2660
* 127 3438
= 11654 1
* 7100 597
= 7298 7321
spec 7173 17 7174
spec 11657 597 11658
* 69 597
* 933 545
= 11661 5090
spec 6788 5 6789
refl 11660
law 11664
subst 11662 69 7100 11663 11665
= 1 11661
= 1964 7253
spec 7314 5 7315
spec 11668 597 11669
subst 11667 11660 11653 11670 11665
subst 11655 11660 11656 11666 11671
subst 11655 11656 11643 11659 11672
* 17 3805
* 127 3810
= 11675 877
refl 11674
law 11677
subst 11676 3805 2660 5093 11678
spec 11611 5 11612
subst 11652 11674 11653 11679 11680
subst 11652 11653 11643 11673 11681
= 11511 6784
refl 11509
law 11684
subst 11683 6630 11521 11538 11685
subst 11649 11650 11643 11682 11686
subst 11648 11509 11643 11687 11640
subst 11513 11646 11644 11647 11688
subst 11645 11510 11644 11689 11640
= 11496 2601
= 11495 1
* 597 7100
* 545 2010
= 11694 1
* 5 6630
* 17 1715
= 11697 70
refl 11696
law 11699
subst 11698 6630 11521 11538 11700
* 2660 17
* 3438 1
* 17 3937
= 11703 11704
spec 7173 597 7174
spec 11705 17 11706
* 3805 17
* 3810 127
= 11709 6787
refl 11708
law 11711
subst 11710 3805 2660 5093 11712
= 1 11709
* 3810 1
* 545 70
= 11715 11716
spec 11563 5 11564
spec 11717 17 11718
subst 11714 11708 11693 11719 11712
subst 11695 11708 11702 11713 11720
subst 11695 11702 11696 11707 11721
subst 11695 11696 11643 11701 11722
= 11495 3937
refl 11502
law 11725
subst 11724 69 7100 11663 11726
subst 11692 11693 11643 11723 11727
refl 11503
law 11729
subst 11691 11502 11643 11728 11730
subst 11508 11646 11644 11647 11731
subst 11508 11644 11510 11690 11732
subst 11508 11510 11505 11642 11733
mp 11506 11507 11734
intro 11735
mp 11500 11501 11736
intro 11737
mp 11494 2550 11738
intro 11739
gen 11740
mp 1432 2550 11741
intro 11742
dne 11743
mp 11485 2550 11744
intro 11745
gen 11746
mp 1435 2550 11747
intro 11748
dne 11749
mp 11477 2550 11750
intro 11751
gen 11752
mp 1485 2550 11753
intro 11754
dne 11755
intro 11756
intro 11757
gen 11758
gen 11759
gen 11760
gen 11761
mp 1492 11469 11762
intro 11763
spec 7712 1 2550
= 1462 1460
spec 6301 5 2550
+ 142 6996
= 1 11768
refl 1460
law 11770
subst 11769 1460 1462 2550 11771
mp 11766 11767 11772
intro 11773
mp 6303 11765 11774
intro 11775
mp 7714 2550 11776
intro 11777
gen 11778
mp 1465 2550 11779
intro 11780
dne 11781
mp 6306 2550 11782
intro 11783
gen 11784
mp 1468 2550 11785
intro 11786
dne 11787
intro 11788
gen 11789
gen 11790
gen 11791
mp 1482 11764 11792
intro 11793
= 5294 11470
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
= 5314 11478
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
+ 545 3823
= 11809 11487
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
all 11814
imp 11815 89
+ 685 3835
+ 597 3837
= 11817 11818
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
* 685 148
+ 545 11826
= 11827 11487
imp 11828 89
all 11829
imp 11830 89
spec 11823 150 2550
* 545 150
+ 597 11833
* 545 25
+ 142 11835
= 11834 11836
spec 11829 25 2550
= 11827 1
+ 597 1715
+ 11840 5313
+ 545 9613
+ 11842 5186
= 11843 1
+ 255 3810
+ 11845 5313
+ 597 3834
+ 11847 5186
= 11848 1
+ 7717 3810
+ 597 5186
+ 11851 3834
= 11852 1
+ 11478 3810
+ 255 3823
+ 11855 3834
= 11856 1
+ 3438 142
+ 5090 11858
* 685 150
+ 255 11860
= 1 11861
= 11861 1
+ 5090 3438
+ 142 11864
* 5 685
+ 11866 3482
+ 255 11867
= 11868 1
+ 142 3438
+ 5090 11870
+ 255 3482
+ 11866 11872
+ 11866 1
= 11873 11874
spec 9174 3438 9175
refl 11871
law 11877
subst 11875 11870 11858 11876 11878
+ 255 11874
+ 11866 2601
= 11880 11881
+ 597 8
+ 5 8356
= 11883 11884
all 11885
spec 34 142 2550
spec 11886 5090 11887
spec 11882 3438 11888
subst 11869 11871 11859 11879 11889
= 11861 2601
= 11860 1
* 545 42
* 685 5807
= 11894 1
+ 3937 3810
+ 3823 3834
= 11897 1
+ 5090 3810
+ 11866 3834
= 11900 11874
= 3825 3560
spec 66 545 2550
spec 11902 17 11903
refl 11899
law 11905
subst 11901 3810 3438 11904 11906
+ 1 3834
= 11897 11908
spec 11902 1 11903
refl 11896
law 11911
subst 11909 3937 5090 11910 11912
subst 11898 11899 11864 11907 11913
* 685 8
+ 3823 3825
= 11915 11916
* 588 8
+ 3835 3837
= 11918 11919
all 11920
spec 74 545 2550
spec 11921 1 11922
spec 11917 17 11923
subst 11895 11896 11864 11914 11924
= 11860 3825
spec 3565 1 3566
refl 11835
law 11928
subst 11926 25 42 11927 11929
subst 11892 11893 11864 11925 11930
refl 11836
law 11932
subst 11891 11835 11864 11931 11933
subst 11863 11865 11859 11890 11934
subst 11862 11836 11859 11935 11933
+ 5090 142
+ 11937 3438
+ 11866 255
+ 11939 3482
= 11940 1
+ 11939 1
= 11942 11881
* 17 588
+ 11944 5
+ 11945 1
+ 11944 8
= 11946 11947
all 11948
spec 23 5090 2550
spec 11949 142 11950
spec 11943 3438 11951
subst 11941 11871 11859 11879 11952
+ 11937 3810
+ 11939 3834
= 11955 11942
refl 11954
law 11957
subst 11956 3810 3438 11904 11958
= 11856 11908
= 11855 1
+ 142 5090
spec 9174 5090 9175
= 11855 2601
refl 11478
law 11965
subst 11964 3937 5090 11910 11966
subst 11961 11962 11937 11963 11967
refl 11854
law 11969
subst 11960 11478 11937 11968 11970
subst 11857 11954 11938 11959 11971
subst 11857 11938 11859 11953 11972
subst 11857 11859 11836 11936 11973
= 11852 11908
refl 11850
law 11976
subst 11975 7717 11478 2550 11977
subst 11853 11854 11836 11974 11978
+ 3438 255
+ 11543 11980
= 1 11852
+ 11543 255
+ 11983 3438
* 17 685
+ 11985 597
+ 11986 3482
= 11987 1
+ 255 3438
+ 11543 11989
+ 597 3482
+ 11985 11991
+ 11985 1
= 11992 11993
= 8356 5564
spec 15 255 2550
spec 11995 3438 11996
refl 11990
law 11998
subst 11994 11989 11980 11997 11999
+ 11986 1
+ 11985 8356
= 12001 12002
* 127 588
+ 12004 5
+ 12005 1
+ 12004 8
= 12006 12007
all 12008
spec 23 11543 2550
spec 12009 255 12010
spec 12003 3438 12011
subst 11988 11990 11981 12000 12012
+ 11983 3810
+ 11986 3834
= 12015 12001
refl 12014
law 12017
subst 12016 3810 3438 11904 12018
= 11851 1
+ 255 11543
spec 11995 11543 11996
= 11851 8356
spec 11902 5 11903
refl 7717
law 12025
subst 12023 5313 11543 12024 12026
subst 12020 12021 11983 12022 12027
subst 11975 7717 11983 12028 11977
subst 11853 12014 11984 12019 12029
subst 11853 11984 11981 12013 12030
subst 11982 11850 11981 12031 11977
+ 11980 11543
+ 3482 597
+ 12034 11985
= 12035 1
+ 3438 11983
+ 3482 11993
+ 11985 3515
= 12038 12039
+ 2275 1
+ 5 12041
= 3496 12042
all 12043
spec 34 3438 2550
spec 12044 11543 12045
spec 12040 255 12046
+ 3438 12021
+ 597 11985
+ 3482 12049
= 12050 3515
refl 12048
law 12052
subst 12051 12021 11983 12022 12053
+ 12034 1
+ 3482 8356
= 12055 12056
spec 3498 255 3499
spec 12057 11543 12058
subst 12036 12048 12037 12054 12059
subst 12036 12037 11981 12047 12060
+ 11980 5313
+ 12034 5186
= 12063 12055
refl 12062
law 12065
subst 12064 5313 11543 12024 12066
+ 1 5186
= 11848 12068
= 11847 1
= 11847 8356
refl 11845
law 12072
subst 12071 3810 3438 11904 12073
subst 12070 11989 11980 11997 12074
refl 11846
law 12076
subst 12069 11845 11980 12075 12077
subst 11849 12062 12033 12067 12078
subst 11849 12033 11981 12061 12079
subst 11849 11981 11850 12032 12080
subst 11849 11850 11836 11979 12081
= 11843 12068
refl 11841
law 12084
subst 12083 11840 11845 2550 12085
subst 11844 11846 11836 12082 12086
+ 11584 597
+ 11543 12088
= 1 11843
+ 12088 11543
* 142 685
+ 12092 545
+ 12093 11985
= 12094 1
+ 11543 597
+ 11584 12096
+ 12092 11993
+ 12092 1
+ 11985 12099
= 12098 12100
* 255 588
+ 12102 8
+ 12102 1
+ 5 12104
= 12103 12105
all 12106
spec 34 11584 2550
spec 12107 11543 12108
spec 12101 597 12109
+ 597 11543
+ 11584 12111
+ 545 11985
+ 12092 12113
= 12114 12099
spec 3505 11543 3506
refl 12112
law 12117
subst 12115 12111 12096 12116 12118
+ 12093 1
+ 12092 3491
= 12120 12121
+ 12102 5
+ 12123 1
= 12124 12103
all 12125
spec 23 11584 2550
spec 12126 597 12127
spec 12122 11543 12128
subst 12095 12112 12097 12119 12129
subst 12095 12097 12089 12110 12130
+ 12088 5313
+ 12093 5186
= 12133 12120
refl 12132
law 12135
subst 12134 5313 11543 12024 12136
= 11842 1
+ 597 11584
spec 3505 11584 3506
= 11842 3491
spec 11902 127 11903
refl 11840
law 12143
subst 12141 1715 11584 12142 12144
subst 12138 12139 12088 12140 12145
subst 12083 11840 12088 12146 12085
subst 11844 12132 12091 12137 12147
subst 11844 12091 12089 12131 12148
subst 12090 11841 12089 12149 12085
+ 11543 11584
+ 597 12151
+ 11985 12092
+ 545 12153
= 12154 1
+ 11543 12139
+ 545 12092
+ 11985 12157
= 12158 11993
refl 12156
law 12160
subst 12159 12139 12088 12140 12161
+ 545 11993
+ 11985 3491
= 12163 12164
spec 3522 11543 3523
spec 12165 11584 12166
subst 12155 12156 12089 12162 12167
= 11827 3491
= 11826 1
* 545 5807
+ 17 142
* 685 12172
= 12173 1
+ 5313 1715
+ 5186 9613
= 12176 1
+ 11543 1715
+ 11985 9613
= 12179 11993
refl 12178
law 12181
subst 12180 1715 11584 12142 12182
+ 1 9613
= 12176 12184
refl 12175
law 12186
subst 12185 5313 11543 12024 12187
subst 12177 12178 12151 12183 12188
* 685 25
+ 5186 3825
= 12190 12191
spec 11921 5 11922
spec 12192 127 12193
subst 12174 12175 12151 12189 12194
= 11826 3825
spec 9255 5 9256
refl 11833
law 12198
subst 12196 150 5807 12197 12199
subst 12170 12171 12151 12195 12200
refl 11834
law 12202
subst 12169 11833 12151 12201 12203
subst 11839 12152 12089 12168 12204
subst 11839 12089 11841 12150 12205
subst 11839 11841 11836 12087 12206
mp 11837 11838 12207
intro 12208
mp 11831 11832 12209
intro 12210
mp 11825 2550 12211
intro 12212
gen 12213
mp 11481 2550 12214
intro 12215
dne 12216
mp 11816 2550 12217
intro 12218
gen 12219
mp 11484 2550 12220
intro 12221
dne 12222
mp 11808 2550 12223
intro 12224
gen 12225
mp 1432 2550 12226
intro 12227
dne 12228
mp 11801 2550 12229
intro 12230
gen 12231
mp 1435 2550 12232
intro 12233
dne 12234
intro 12235
intro 12236
gen 12237
gen 12238
gen 12239
gen 12240
mp 1458 11794 12241
intro 12242
+ 127 161
= 1461 12244
imp 12245 89
all 12246
imp 12247 89
= 1461 161
imp 12249 89
all 12250
imp 12251 89
= 1428 4252
imp 12253 89
all 12254
imp 12255 89
= 1428 142
imp 12257 89
all 12258
imp 12259 89
imp 12256 12260
imp 3633 12261
= 5113 5
imp 12263 89
all 12264
imp 12265 89
= 5113 18
imp 12267 89
all 12268
imp 12269 89
= 5113 17
imp 12271 89
all 12272
imp 12273 89
imp 12270 12274
imp 12266 12275
all 12276
spec 1408 127 2550
spec 12277 17 12278
spec 12262 163 12279
= 163 163
spec 12250 5 2550
refl 163
law 12283
mp 12281 12282 12284
intro 12285
mp 12252 12280 12286
= 877 1410
spec 12246 1 2550
= 1459 1
= 1 12244
refl 1410
law 12292
subst 12291 1410 1411 2550 12293
+ 0 1459
= 1 12295
= 12295 1
+ 0 6787
spec 3 6787 2550
= 12295 2
refl 1411
law 12301
subst 12300 877 6787 7282 12302
subst 12297 12298 6787 12299 12303
subst 12296 1411 6787 12304 12302
subst 12290 6787 1411 12305 7282
subst 12290 1411 1410 12294 12306
mp 12288 12289 12307
intro 12308
mp 12248 12287 12309
mp 1486 2550 12310
intro 12311
gen 12312
mp 1414 2550 12313
intro 12314
dne 12315
mp 881 2550 12316
intro 12317
gen 12318
mp 1417 2550 12319
intro 12320
dne 12321
intro 12322
gen 12323
gen 12324
mp 1425 12243 12325
intro 12326
+ 5 17
= 877 12328
imp 12329 89
all 12330
imp 12331 89
= 1461 18
imp 12333 89
all 12334
imp 12335 89
imp 12336 2687
imp 2670 12337
= 1428 18
imp 12339 89
all 12340
imp 12341 89
imp 12342 3633
imp 6939 12343
all 12344
spec 1403 17 2550
spec 12345 1 12346
spec 12338 5 12347
mp 1399 12348 2550
spec 7963 1 7964
subst 2687 8 13 12350 2550
mp 12332 12349 12351
intro 12352
intro 12353
gen 12354
gen 12355
gen 12356
mp 1409 12327 12357
intro 12358
= 1461 9238
imp 12360 89
all 12361
+ 1519 1
= 12363 142
imp 12364 89
all 12365
imp 12366 89
spec 102 142 2550
subst 12266 0 17 8681 12368
intro 12369
= 128 0
imp 12371 89
all 12372
imp 12373 89
spec 1390 17 2550
+ 1291 1
+ 0 142
= 12376 12377
imp 12378 89
all 12379
imp 12380 89
+ 0 5
= 4253 12382
imp 12383 89
all 12384
imp 12385 89
= 143 0
imp 12387 89
all 12388
imp 12389 89
imp 12386 12390
= 9890 18
imp 12392 89
all 12393
imp 12394 89
imp 12395 6500
all 12396
spec 181 17 2550
spec 12397 0 12398
spec 12391 127 12399
= 12363 12377
imp 12401 89
all 12402
imp 12403 89
= 12376 1519
imp 12405 89
all 12406
imp 12407 89
+ 5563 1
= 12409 9614
imp 12410 89
all 12411
imp 12412 89
+ 9614 1
= 12414 5
imp 12415 89
all 12416
imp 12417 89
= 12409 5
imp 12419 89
all 12420
imp 12421 89
imp 12418 12422
imp 12413 12423
+ 255 597
+ 12425 1
= 12426 17
imp 12427 89
all 12428
imp 12429 89
= 12426 5
imp 12431 89
all 12432
imp 12433 89
imp 123 12434
imp 12430 12435
all 12436
spec 140 9253 2550
spec 12437 9238 12438
spec 12424 5590 12439
= 9253 9238
= 1291 1
imp 12442 12422
spec 125 9253 2550
spec 12443 9238 12444
mp 12441 12445 9260
mp 12408 12440 12446
= 143 12377
imp 12448 89
all 12449
imp 12450 89
= 12414 255
imp 12452 89
all 12453
imp 12454 89
imp 6504 12418
imp 12455 12456
+ 597 255
+ 12458 1
= 12459 17
imp 12460 89
all 12461
imp 12462 89
= 12459 5
imp 12464 89
all 12465
imp 12466 89
imp 123 12467
imp 12463 12468
all 12469
spec 140 9238 2550
spec 12470 127 12471
spec 12457 5590 12472
mp 12367 12473 2550
= 127 5590
= 142 1
imp 12476 6504
spec 125 127 2550
spec 12477 5590 12478
= 1 12377
refl 5590
law 12481
subst 12480 5590 127 5591 12482
mp 12475 12479 12483
mp 12451 12474 12484
mp 12404 12447 12485
mp 12381 12400 12486
mp 12374 12375 12487
mp 1788 12370 12488
intro 12489
= 8108 142
imp 12491 89
all 12492
imp 12493 89
= 12363 1426
imp 12495 89
all 12496
imp 12497 89
= 12414 6630
imp 12499 89
all 12500
imp 12501 89
+ 6630 1
= 12503 5
imp 12504 89
all 12505
imp 12506 89
imp 12507 12418
imp 12502 12508
spec 12470 1461 12471
spec 12509 127 12510
= 9238 1461
= 1519 1
imp 12513 12418
spec 125 9238 2550
spec 12514 1461 12515
= 1 1426
refl 1461
law 12518
subst 12517 1461 9238 2550 12519
mp 12512 12516 12520
mp 12498 12511 12521
= 7892 142
imp 12523 89
all 12524
imp 12525 89
= 8108 6996
imp 12527 89
all 12528
imp 12529 89
= 12503 1669
imp 12531 89
all 12532
imp 12533 89
+ 1669 1
= 12535 5
imp 12536 89
all 12537
imp 12538 89
imp 12539 12507
imp 12534 12540
+ 1715 1
= 12542 17
imp 12543 89
all 12544
imp 12545 89
= 12542 5
imp 12547 89
all 12548
imp 12549 89
imp 123 12550
imp 12546 12551
all 12552
spec 140 1461 2550
spec 12553 1459 12554
spec 12541 127 12555
= 2601 255
imp 12557 89
all 12558
imp 12559 89
= 8356 597
imp 12561 89
all 12562
imp 12563 89
= 12503 3805
imp 12565 89
all 12566
imp 12567 89
imp 123 12568
imp 12564 12569
= 3491 545
imp 12571 89
all 12572
imp 12573 89
+ 3810 1
= 12575 5313
imp 12576 89
all 12577
imp 12578 89
imp 123 12579
imp 12574 12580
all 12581
= 3519 127
imp 12583 89
all 12584
imp 12585 89
+ 5186 1
= 12587 163
imp 12588 89
all 12589
imp 12590 89
imp 123 12591
imp 12586 12592
all 12593
all 12594
spec 172 142 2550
spec 12595 142 12596
spec 12582 1 12597
spec 12570 5 12598
spec 107 142 2550
mp 12560 12599 12600
imp 911 903
spec 221 5 2550
spec 12602 1 12603
mp 215 12604 2550
mp 219 12601 12605
mp 12530 12556 12606
= 1459 127
= 6996 1
imp 12609 12539
spec 125 1459 2550
spec 12610 127 12611
mp 12608 12612 2550
mp 12526 12607 12613
mp 12494 12522 12614
mp 12367 12490 12615
mp 7357 2550 12616
intro 12617
= 5113 142
imp 12619 89
all 12620
imp 12621 89
spec 12620 1 2550
= 6299 1519
+ 1 3805
= 12625 8479
= 3805 142
imp 12626 12627
= 5111 13
= 3810 5
imp 12629 12630
all 12631
spec 46 1428 2550
spec 12632 127 12633
spec 12628 142 12634
= 5294 1
+ 6996 1428
+ 1669 3805
= 12638 1
* 255 25
* 597 150
= 12641 1
= 12641 5113
refl 12640
law 12644
subst 12643 25 5 2550 12645
subst 12642 1426 1519 2550 12646
= 1 12641
* 597 128
+ 1669 5113
= 12649 12650
spec 10359 17 10360
spec 12651 1 12652
subst 12648 12640 12637 12653 12645
subst 12639 12640 1519 12647 12654
= 5294 12625
= 1 1669
refl 6996
law 12658
subst 12657 6996 142 2550 12659
refl 6299
law 12661
subst 12656 142 6996 12660 12662
subst 12636 12637 1519 12655 12663
mp 12624 12635 12664
mp 7354 12623 12665
intro 12666
mp 12622 2550 12667
intro 12668
gen 12669
mp 122 2550 12670
intro 12671
dne 12672
mp 7357 2550 12673
intro 12674
mp 215 12618 12675
intro 12676
dne 12677
mp 7357 2550 12678
intro 12679
gen 12680
mp 12362 2550 12681
intro 12682
dne 12683
mp 2670 2550 12684
intro 12685
gen 12686
mp 880 2550 12687
intro 12688
dne 12689
intro 12690
intro 12691
gen 12692
gen 12693
gen 12694
mp 1404 12359 12695
intro 12696
spec 229 1 2550
spec 228 0 12698
mp 1389 12699 2550
mp 112 12700 6524
intro 12701
gen 12702
mp 1391 12697 12703
intro 12704
mp 1370 2550 2550
intro 12706
intro 12707
mp 1372 2550 12708
intro 12709
dne 12710
mp 907 2550 2550
intro 12712
intro 12713
mp 1369 12711 12714
intro 12715
dne 12716
mp 907 2550 12717
mp 1372 2550 6587
intro 12719
dne 12720
mp 996 2550 12721
imp 952 3682
all 12723
imp 12724 89
imp 3681 12725
imp 12726 89
imp 12727 89
imp 2412 12728
mp 12727 2550 2550
intro 12730
intro 12731
mp 12729 2550 12732
intro 12733
dne 12734
mp 12724 2550 2550
intro 12736
intro 12737
mp 12726 12735 12738
intro 12739
dne 12740
spec 12723 1 12741
mp 1062 12742 2550
mp 996 12743 2550
intro 12744
intro 12745
gen 12746
mp 1376 12722 12747
intro 12748
mp 1379 12718 12749
intro 12750
intro 12751
gen 12752
gen 12753
gen 12754
mp 1386 12705 12755
intro 12756
imp 1363 1336
all 12758
imp 476 89
all 12760
imp 12761 89
ind 1363
spec 12760 0 2550
mp 845 12764 2550
intro 12765
mp 12762 12763 12766
spec 1336 1 2550
intro 12768
gen 12769
mp 12759 12767 12770
mp 1364 12757 12771
intro 12772
imp 587 89
all 12774
imp 12775 89
imp 1336 12776
all 12777
imp 513 89
all 12779
imp 12780 89
ind 1336
spec 12779 51 2550
mp 860 12783 2550
intro 12784
mp 12781 12782 12785
imp 5675 89
all 12787
imp 12788 89
imp 11089 89
imp 821 12790
spec 1332 5 2550
spec 12791 1 12792
mp 1281 12793 2550
imp 1648 89
all 12795
imp 12796 89
spec 12795 13 2550
mp 1324 2550 2550
intro 12799
intro 12800
mp 1326 2550 12801
intro 12802
dne 12803
mp 1324 12798 12804
intro 12805
mp 12797 2550 12806
intro 12807
gen 12808
mp 1329 12794 12809
intro 12810
dne 12811
mp 12789 2550 12812
intro 12813
gen 12814
mp 1335 2550 12815
intro 12816
dne 12817
intro 12818
gen 12819
mp 12778 12786 12820
mp 1337 12773 12821
intro 12822
= 11128 1620
imp 12824 89
all 12825
imp 12826 89
+ 1625 9709
= 17 12828
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
imp 12827 12833
imp 12834 89
imp 12835 89
imp 1617 12836
imp 12837 89
imp 12838 89
imp 403 12839
imp 12840 89
imp 12841 89
imp 386 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
all 12848
imp 12849 89
imp 12850 89
imp 5757 12851
imp 12852 89
imp 12853 89
all 12854
imp 12855 89
+ 9971 1
= 12857 5915
imp 12858 89
all 12859
imp 12860 89
+ 5920 9848
= 17 12862
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
imp 12861 12867
imp 12868 89
imp 12869 89
imp 5912 12870
imp 12871 89
imp 12872 89
imp 403 12873
imp 12874 89
imp 12875 89
imp 386 12876
imp 12877 89
imp 12878 89
all 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
imp 2451 12885
imp 12886 89
imp 12887 89
all 12888
imp 12889 89
* 256 17
s 12891
= 7 12892
imp 12893 89
all 12894
imp 12895 89
* 1 12892
+ 12897 5
= 127 12898
imp 12899 89
all 12900
imp 12901 89
imp 12902 89
imp 12896 12903
imp 12904 89
imp 12905 89
all 12906
= 255 315
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
imp 313 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
all 12917
spec 543 5 2550
spec 12918 1 12919
spec 541 127 12920
+ 127 545
s 12922
+ 12923 1
= 12924 6023
imp 12925 89
all 12926
imp 12927 89
+ 6028 12922
= 17 12929
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
imp 12928 12934
imp 12935 89
imp 12936 89
imp 6020 12937
imp 12938 89
imp 12939 89
imp 403 12940
imp 12941 89
imp 12942 89
imp 386 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
imp 2478 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
spec 12955 1 2550
= 142 379
imp 12959 89
all 12960
imp 12961 89
imp 12962 89
imp 377 12963
imp 12964 89
= 142 396
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
imp 394 12970
imp 12971 89
= 545 344
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
imp 342 12977
imp 12978 89
= 545 417
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
imp 415 12984
imp 12985 89
= 545 435
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
imp 433 12991
imp 12992 89
imp 12986 12993
imp 12979 12994
imp 592 12995
all 12996
all 12997
all 12998
= 184 600
imp 13000 89
all 13001
imp 13002 89
+ 605 17
= 142 13004
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
imp 13003 13009
imp 13010 89
imp 13011 89
imp 12999 13012
imp 13013 89
imp 13014 89
imp 12972 13015
imp 13016 89
imp 13017 89
imp 12965 13018
imp 13019 89
imp 13020 89
all 13021
imp 13022 89
spec 2449 17 2550
* 51 17
s 13025
= 371 13026
imp 13027 89
all 13028
imp 13029 89
* 1 13026
+ 13031 0
= 127 13032
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
imp 13030 13037
imp 13038 89
* 387 17
s 13040
= 388 13041
imp 13042 89
all 13043
imp 13044 89
* 1 13041
+ 13046 51
= 127 13047
imp 13048 89
all 13049
imp 13050 89
imp 13051 89
imp 13045 13052
imp 13053 89
= 184 964
imp 13055 89
all 13056
imp 13057 89
* 1 964
+ 13059 17
= 597 13060
imp 13061 89
all 13062
imp 13063 89
imp 13064 89
imp 13058 13065
imp 13066 89
* 404 255
s 13068
= 7 13069
imp 13070 89
all 13071
imp 13072 89
* 1 13069
+ 13074 5
= 597 13075
imp 13076 89
all 13077
imp 13078 89
imp 13079 89
imp 13073 13080
imp 13081 89
* 427 255
s 13083
= 426 13084
imp 13085 89
all 13086
imp 13087 89
* 1 13084
+ 13089 18
= 597 13090
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
imp 13088 13095
imp 13096 89
imp 13082 13097
imp 13067 13098
imp 689 13099
all 13100
all 13101
all 13102
imp 13103 12906
imp 13104 89
imp 13105 89
imp 13054 13106
imp 13107 89
imp 13108 89
imp 13039 13109
imp 13110 89
spec 13021 5 2550
mp 13039 2550 2550
mp 13054 2550 2550
+ 556 1
= 13115 629
imp 13116 89
all 13117
imp 13118 89
* 253 597
s 13120
= 449 13121
imp 13122 89
all 13123
imp 13124 89
* 1 13121
+ 13126 127
= 545 13127
imp 13128 89
all 13129
imp 13130 89
imp 13131 89
imp 13125 13132
imp 13133 89
* 556 597
s 13135
= 7 13136
imp 13137 89
all 13138
imp 13139 89
* 1 13136
+ 13141 5
= 545 13142
imp 13143 89
all 13144
imp 13145 89
imp 13146 89
imp 13140 13147
imp 13148 89
s 150
+ 13150 1
* 557 597
s 13152
= 13151 13153
imp 13154 89
all 13155
imp 13156 89
* 1 13153
+ 13158 150
= 545 13159
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
imp 13157 13164
imp 13165 89
imp 13149 13166
imp 13134 13167
imp 13119 13168
+ 764 1
= 13170 2747
imp 13171 89
all 13172
imp 13173 89
* 256 545
s 13175
= 184 13176
imp 13177 89
all 13178
imp 13179 89
* 1 13176
+ 13181 17
= 685 13182
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
imp 13180 13187
imp 13188 89
* 764 545
s 13190
= 7 13191
imp 13192 89
all 13193
imp 13194 89
* 1 13191
+ 13196 5
= 685 13197
imp 13198 89
all 13199
imp 13200 89
imp 13201 89
imp 13195 13202
imp 13203 89
* 1294 545
s 13205
= 426 13206
imp 13207 89
all 13208
imp 13209 89
* 1 13206
+ 13211 18
= 685 13212
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
imp 13210 13217
imp 13218 89
imp 13204 13219
imp 13189 13220
imp 13174 13221
all 13222
s 3477
= 184 13224
imp 13225 89
all 13226
imp 13227 89
* 1 13224
+ 13229 17
= 588 13230
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
imp 13228 13235
imp 13236 89
* 404 685
s 13238
= 7 13239
imp 13240 89
all 13241
imp 13242 89
* 1 13239
+ 13244 5
= 588 13245
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
imp 13243 13250
imp 13251 89
* 427 685
s 13253
= 426 13254
imp 13255 89
all 13256
imp 13257 89
* 1 13254
+ 13259 18
= 588 13260
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
imp 13258 13265
imp 13266 89
imp 13252 13267
imp 13237 13268
imp 5978 13269
all 13270
all 13271
spec 13272 17 2550
spec 13223 5 13273
spec 13169 1 13274
= 3519 755
imp 13276 89
all 13277
imp 13278 89
= 13115 588
imp 13280 89
all 13281
imp 13282 89
= 4242 5
imp 13284 89
all 13285
imp 13286 89
= 13115 5
imp 13288 89
all 13289
imp 13290 89
imp 13287 13291
imp 13283 13292
= 13170 17
imp 13294 89
all 13295
imp 13296 89
= 13170 5
imp 13298 89
all 13299
imp 13300 89
imp 123 13301
imp 13297 13302
all 13303
s 183
spec 140 13305 2550
spec 13304 545 13306
spec 13293 546 13307
mp 689 13308 2550
spec 117 545 2550
mp 13279 13309 13310
mp 759 13275 13311
mp 13067 13312 2550
mp 13082 13313 2550
intro 13314
intro 13315
intro 13316
gen 13317
gen 13318
gen 13319
mp 13103 2550 13320
mp 12905 13321 2550
intro 13322
mp 13105 13114 13323
intro 13324
mp 13108 13113 13325
intro 13326
mp 13111 13112 13327
intro 13328
mp 13023 13024 13329
intro 13330
mp 2451 2550 13331
= 184 1609
imp 13333 89
all 13334
imp 13335 89
imp 1091 322
imp 13336 13337
all 13338
all 13339
imp 13340 89
imp 12869 13341
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
all 13347
= 184 5904
imp 13349 89
all 13350
imp 13351 89
imp 13352 1187
all 13353
all 13354
imp 13355 89
imp 6036 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
all 13362
imp 13363 89
imp 1218 322
imp 1171 13365
all 13366
all 13367
imp 13368 89
imp 1167 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
all 13377
= 2166 1179
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
imp 1177 13383
imp 13384 89
imp 13385 322
imp 1171 13386
all 13387
all 13388
imp 13389 89
imp 1167 13390
imp 13391 89
imp 13392 89
all 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
all 13398
all 13399
spec 1202 17 2550
spec 13400 5 13401
spec 13378 556 13402
spec 13364 3564 13403
s 9856
+ 13405 1
= 13406 6023
imp 13407 89
all 13408
imp 13409 89
+ 6028 9856
= 17 13411
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
imp 13410 13416
imp 13417 89
imp 13418 89
imp 6020 13419
imp 13420 89
imp 13421 89
imp 403 13422
imp 13423 89
imp 13424 89
imp 386 13425
imp 13426 89
imp 13427 89
all 13428
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
+ 255 685
s 13434
+ 13435 1
= 13436 6104
imp 13437 89
all 13438
imp 13439 89
+ 6109 13434
= 17 13441
imp 13442 89
all 13443
imp 13444 89
imp 13445 89
imp 13440 13446
imp 13447 89
imp 13448 89
imp 6101 13449
imp 13450 89
imp 13451 89
imp 403 13452
imp 13453 89
imp 13454 89
imp 386 13455
imp 13456 89
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
all 13461
imp 13462 89
= 127 379
imp 13464 89
all 13465
imp 13466 89
imp 13467 89
imp 377 13468
imp 13469 89
= 127 396
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
imp 394 13475
imp 13476 89
= 597 344
imp 13478 89
all 13479
imp 13480 89
imp 13481 89
imp 342 13482
imp 13483 89
= 597 417
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
imp 415 13489
imp 13490 89
= 597 435
imp 13492 89
all 13493
imp 13494 89
imp 13495 89
imp 433 13496
imp 13497 89
imp 13491 13498
imp 13484 13499
imp 6016 13500
all 13501
all 13502
all 13503
= 127 13411
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
imp 13410 13509
imp 13510 89
imp 13511 89
imp 13504 13512
imp 13513 89
imp 13514 89
imp 13477 13515
imp 13516 89
imp 13517 89
imp 13470 13518
imp 13519 89
imp 13520 89
all 13521
imp 13522 89
spec 13461 5 2550
spec 13521 1 2550
* 51 142
s 13526
= 371 13527
imp 13528 89
all 13529
imp 13530 89
* 1 13527
+ 13532 0
= 255 13533
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
imp 13531 13538
imp 13539 89
= 371 547
imp 13541 89
all 13542
imp 13543 89
= 371 1282
imp 13545 89
all 13546
imp 13547 89
* 51 255
s 13549
= 7 13550
imp 13551 89
all 13552
imp 13553 89
* 1 13550
+ 13555 5
= 597 13556
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
imp 13554 13561
imp 13562 89
= 7 13026
imp 13564 89
all 13565
imp 13566 89
+ 13031 5
= 127 13568
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 13567 13573
imp 13574 89
imp 13563 13575
imp 13548 13576
spec 13339 0 2550
spec 13577 0 13578
spec 520 598 2550
mp 13544 13579 13580
mp 13540 13581 2550
mp 386 2550 13582
* 387 142
s 13584
= 388 13585
imp 13586 89
all 13587
imp 13588 89
* 1 13585
+ 13590 51
= 255 13591
imp 13592 89
all 13593
imp 13594 89
imp 13595 89
imp 13589 13596
imp 13597 89
= 388 547
imp 13599 89
all 13600
imp 13601 89
= 388 1282
imp 13603 89
all 13604
imp 13605 89
* 387 255
s 13607
= 7 13608
imp 13609 89
all 13610
imp 13611 89
* 1 13608
+ 13613 5
= 597 13614
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 13612 13619
imp 13620 89
= 7 13041
imp 13622 89
all 13623
imp 13624 89
+ 13046 5
= 127 13626
imp 13627 89
all 13628
imp 13629 89
imp 13630 89
imp 13625 13631
imp 13632 89
imp 13621 13633
imp 13606 13634
spec 13339 51 2550
spec 13635 51 13636
= 371 546
imp 13638 89
all 13639
imp 13640 89
= 388 6
imp 13642 89
all 13643
imp 13644 89
imp 868 13645
spec 190 51 2550
spec 13646 598 13647
spec 520 597 2550
mp 13641 13648 13649
mp 13602 13637 13650
mp 13598 13651 2550
mp 403 2550 13652
= 17 588
imp 13654 89
* 427 545
s 13656
= 426 13657
imp 13658 89
all 13659
imp 13660 89
* 1 13657
+ 13662 18
= 685 13663
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
imp 13661 13668
imp 13669 89
+ 427 1
= 13671 5904
imp 13672 89
all 13673
imp 13674 89
+ 557 1
= 13676 3712
imp 13677 89
all 13678
imp 13679 89
* 557 685
s 13681
= 7 13682
imp 13683 89
all 13684
imp 13685 89
* 1 13682
+ 13687 5
= 588 13688
imp 13689 89
all 13690
imp 13691 89
imp 13692 89
imp 13686 13693
imp 13694 89
* 557 255
s 13696
= 7 13697
imp 13698 89
all 13699
imp 13700 89
* 1 13697
+ 13702 5
= 597 13703
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
imp 13701 13708
imp 13709 89
imp 13695 13710
imp 13680 13711
= 184 4718
imp 13713 89
all 13714
imp 13715 89
* 183 588
s 13717
= 7 13718
imp 13719 89
all 13720
imp 13721 89
* 1 13718
+ 13723 5
= 2166 13724
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
imp 13722 13729
imp 13730 89
imp 13731 1091
imp 13716 13732
all 13733
spec 13734 13305 2550
spec 13712 8 13735
= 13676 6
imp 13737 89
all 13738
imp 13739 89
imp 13291 13740
spec 190 13305 2550
spec 13741 629 13742
mp 4494 13743 2550
mp 13675 13736 13744
* 404 545
s 13746
= 7 13747
imp 13748 89
all 13749
imp 13750 89
* 1 13747
+ 13752 5
= 685 13753
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
imp 13751 13758
imp 13759 89
* 276 545
s 13761
= 184 13762
imp 13763 89
all 13764
imp 13765 89
* 1 13762
+ 13767 17
= 685 13768
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
imp 13766 13773
imp 13774 89
= 13115 2788
imp 13776 89
all 13777
imp 13778 89
* 253 685
s 13780
= 449 13781
imp 13782 89
all 13783
imp 13784 89
* 1 13781
+ 13786 127
= 588 13787
imp 13788 89
all 13789
imp 13790 89
imp 13791 89
imp 13785 13792
imp 13793 89
* 556 685
s 13795
= 7 13796
imp 13797 89
all 13798
imp 13799 89
* 1 13796
+ 13801 5
= 588 13802
imp 13803 89
all 13804
imp 13805 89
imp 13806 89
imp 13800 13807
imp 13808 89
= 13151 13682
imp 13810 89
all 13811
imp 13812 89
+ 13687 150
= 588 13814
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
imp 13813 13819
imp 13820 89
imp 13809 13821
imp 13794 13822
imp 13779 13823
= 13170 2937
imp 13825 89
all 13826
imp 13827 89
* 256 588
s 13829
= 184 13830
imp 13831 89
all 13832
imp 13833 89
* 1 13830
+ 13835 17
= 2166 13836
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
imp 13834 13841
imp 13842 89
* 764 588
s 13844
= 7 13845
imp 13846 89
all 13847
imp 13848 89
* 1 13845
+ 13850 5
= 2166 13851
imp 13852 89
all 13853
imp 13854 89
imp 13855 89
imp 13849 13856
imp 13857 89
* 1294 588
s 13859
= 426 13860
imp 13861 89
all 13862
imp 13863 89
* 1 13860
+ 13865 18
= 2166 13866
imp 13867 89
all 13868
imp 13869 89
imp 13870 89
imp 13864 13871
imp 13872 89
imp 13858 13873
imp 13843 13874
imp 13828 13875
all 13876
= 405 3085
imp 13878 89
all 13879
imp 13880 89
* 276 2166
s 13882
= 184 13883
imp 13884 89
all 13885
imp 13886 89
* 1 13883
+ 13888 17
= 1657 13889
imp 13890 89
all 13891
imp 13892 89
imp 13893 89
imp 13887 13894
imp 13895 89
* 404 2166
s 13897
= 7 13898
imp 13899 89
all 13900
imp 13901 89
* 1 13898
+ 13903 5
= 1657 13904
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
imp 13902 13909
imp 13910 89
* 427 2166
s 13912
= 426 13913
imp 13914 89
all 13915
imp 13916 89
* 1 13913
+ 13918 18
= 1657 13919
imp 13920 89
all 13921
imp 13922 89
imp 13923 89
imp 13917 13924
imp 13925 89
imp 13911 13926
imp 13896 13927
imp 13881 13928
all 13929
all 13930
spec 13931 17 2550
spec 13877 5 13932
spec 13824 1 13933
mp 4494 13934 2550
= 449 5904
imp 13936 89
all 13937
imp 13938 89
all 13734
= 184 4886
imp 13941 89
all 13942
imp 13943 89
* 183 2166
s 13945
= 7 13946
imp 13947 89
all 13948
imp 13949 89
* 1 13946
+ 13951 5
= 1657 13952
imp 13953 89
all 13954
imp 13955 89
imp 13956 89
imp 13950 13957
imp 13958 89
imp 13959 1186
imp 13944 13960
all 13961
all 13962
= 254 3712
imp 13964 89
all 13965
imp 13966 89
* 253 255
s 13968
= 7 13969
imp 13970 89
all 13971
imp 13972 89
* 1 13969
+ 13974 5
= 597 13975
imp 13976 89
all 13977
imp 13978 89
imp 13979 89
imp 13973 13980
imp 13981 89
= 7 13781
imp 13983 89
all 13984
imp 13985 89
+ 13786 5
= 588 13987
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
imp 13986 13992
imp 13993 89
imp 13982 13994
imp 13967 13995
imp 13963 13996
s 3232
= 184 13998
imp 13999 89
all 14000
imp 14001 89
* 183 1657
s 14003
= 7 14004
imp 14005 89
all 14006
imp 14007 89
* 1 14004
+ 14009 5
= 2264 14010
imp 14011 89
all 14012
imp 14013 89
imp 14014 89
imp 14008 14015
imp 14016 89
imp 14017 1218
imp 14002 14018
all 14019
all 14020
imp 1091 13731
imp 13716 14022
imp 14021 14023
all 14024
* 183 2264
s 14026
= 7 14027
imp 14028 89
all 14029
imp 14030 89
* 1 14027
+ 14032 5
= 2614 14033
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
imp 14031 14038
imp 14039 89
imp 14040 13731
imp 1076 14041
all 14042
all 14043
imp 1186 13959
imp 1226 14045
imp 14044 14046
all 14047
all 14048
* 183 2614
s 14050
= 7 14051
imp 14052 89
all 14053
imp 14054 89
* 1 14051
+ 14056 5
= 2778 14057
imp 14058 89
all 14059
imp 14060 89
imp 14061 89
imp 14055 14062
imp 14063 89
= 1657 1084
imp 14065 89
all 14066
imp 14067 89
imp 14068 89
imp 1082 14069
imp 14070 89
imp 14064 14071
imp 1076 14072
all 14073
all 14074
= 588 1132
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
imp 1130 14080
imp 14081 89
imp 14082 14017
imp 1226 14083
imp 14075 14084
all 14085
all 14086
all 14087
* 183 2778
s 14089
= 7 14090
imp 14091 89
all 14092
imp 14093 89
* 1 14090
+ 14095 5
= 2927 14096
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
imp 14094 14101
imp 14102 89
imp 14103 1091
imp 1076 14104
all 14105
all 14106
imp 1233 14040
imp 1226 14108
imp 14107 14109
all 14110
all 14111
all 14112
all 14113
= 3075 1211
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
imp 1209 14119
imp 14120 89
imp 14121 1091
imp 1076 14122
all 14123
all 14124
= 2778 1084
imp 14126 89
all 14127
imp 14128 89
imp 14129 89
imp 1082 14130
imp 14131 89
imp 1233 14132
imp 1226 14133
imp 14125 14134
all 14135
all 14136
all 14137
all 14138
all 14139
spec 1242 545 2550
spec 14140 597 14141
spec 14114 142 14142
spec 14088 127 14143
spec 14049 1609 14144
spec 14025 17 14145
spec 13997 5 14146
mp 13940 14147 2550
= 449 404
imp 14149 89
all 14150
imp 14151 89
= 254 556
imp 14153 89
all 14154
imp 14155 89
imp 13291 8307
imp 14156 14157
= 1554 17
imp 14159 89
all 14160
imp 14161 89
imp 123 8547
imp 14162 14163
all 14164
spec 140 183 2550
spec 14165 13305 14166
spec 14158 1609 14167
spec 117 183 2550
mp 14152 14168 14169
mp 5908 14170 2550
mp 13939 14148 14171
mp 351 14172 2550
mp 13775 13935 14173
= 13115 3712
imp 14175 89
all 14176
imp 14177 89
* 556 255
s 14179
= 7 14180
imp 14181 89
all 14182
imp 14183 89
* 1 14180
+ 14185 5
= 597 14186
imp 14187 89
all 14188
imp 14189 89
imp 14190 89
imp 14184 14191
imp 14192 89
imp 14193 13809
imp 14178 14194
imp 13963 14195
spec 14025 183 14145
spec 14196 1 14197
mp 13940 14198 2550
mp 5908 14199 2550
mp 424 14200 2550
mp 13760 14174 14201
mp 13670 13745 14202
intro 14203
= 449 2166
imp 14205 89
all 14206
imp 14207 89
= 13115 6
imp 14209 89
all 14210
imp 14211 89
imp 8307 14212
spec 190 183 2550
spec 14213 588 14214
= 128 2166
imp 14216 89
all 14217
imp 14218 89
imp 8138 8307
imp 1124 14220
spec 225 17 2550
spec 14221 588 14222
= 449 2747
imp 14224 89
all 14225
imp 14226 89
imp 8335 1124
spec 891 17 2550
spec 14228 588 14229
imp 14212 8307
spec 891 183 2550
spec 14231 629 14232
mp 5908 14233 2550
mp 14227 14230 14234
mp 14219 14223 14235
mp 13655 14236 2550
mp 14208 14215 14237
mp 4494 14204 14238
mp 442 2550 14239
intro 14240
s 9238
+ 14242 1
s 6
s 14244
* 14245 255
s 14246
= 14243 14247
imp 14248 89
all 14249
imp 14250 89
* 1 14247
+ 14252 9238
= 597 14253
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
imp 14251 14258
imp 14259 89
subst 1789 17 588 2550 5442
s 12328
+ 14262 1
s 3712
* 14264 255
s 14265
= 14263 14266
imp 14267 89
all 14268
imp 14269 89
* 1 14266
+ 14271 12328
= 597 14272
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
imp 14270 14277
imp 14278 89
* 2747 142
s 14280
= 184 14281
imp 14282 89
all 14283
imp 14284 89
* 1 14281
+ 14286 17
= 255 14287
imp 14288 89
all 14289
imp 14290 89
imp 14291 89
imp 14285 14292
imp 14293 89
= 2135 14281
imp 14295 89
all 14296
imp 14297 89
+ 14286 597
= 255 14299
imp 14300 89
all 14301
imp 14302 89
imp 14303 89
imp 14298 14304
imp 14305 89
* 2788 255
s 14307
= 4001 14308
imp 14309 89
all 14310
imp 14311 89
* 1 14308
+ 14313 545
= 597 14314
imp 14315 89
all 14316
imp 14317 89
imp 14318 89
imp 14312 14319
imp 14320 89
= 7 14308
imp 14322 89
all 14323
imp 14324 89
+ 14313 5
= 597 14326
imp 14327 89
all 14328
imp 14329 89
imp 14330 89
imp 14325 14331
imp 14332 89
= 597 1
imp 14333 14334
imp 14321 14335
* 2937 597
s 14337
= 184 14338
imp 14339 89
all 14340
imp 14341 89
* 1 14338
+ 14343 17
= 545 14344
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
imp 14342 14349
imp 14350 89
= 7 14338
imp 14352 89
all 14353
imp 14354 89
+ 14343 5
= 545 14356
imp 14357 89
all 14358
imp 14359 89
imp 14360 89
imp 14355 14361
imp 14362 89
imp 14363 119
imp 14351 14364
all 14365
= 7 13762
imp 14367 89
all 14368
imp 14369 89
+ 13767 5
= 685 14371
imp 14372 89
all 14373
imp 14374 89
imp 14375 89
imp 14370 14376
imp 14377 89
imp 14378 119
imp 13775 14379
all 14380
all 14381
= 588 344
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
imp 342 14387
imp 14388 89
= 588 356
imp 14390 89
all 14391
imp 14392 89
imp 14393 89
imp 355 14394
imp 14395 89
imp 14396 119
imp 14389 14397
all 14398
all 14399
all 14400
spec 369 142 2550
spec 14401 127 14402
spec 14382 588 14403
spec 14366 255 14404
spec 14336 5 14405
* 2747 545
s 14407
= 2135 14408
imp 14409 89
all 14410
imp 14411 89
* 1 14408
+ 14413 597
= 685 14414
imp 14415 89
all 14416
imp 14417 89
imp 14418 89
imp 14412 14419
imp 14420 89
= 2936 5904
imp 14422 89
all 14423
imp 14424 89
= 3084 3712
imp 14426 89
all 14427
imp 14428 89
* 2788 685
s 14430
= 7 14431
imp 14432 89
all 14433
imp 14434 89
* 1 14431
+ 14436 5
= 588 14437
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
imp 14435 14442
imp 14443 89
imp 14444 14333
imp 14429 14445
spec 13734 588 2550
spec 14446 255 14447
= 2936 2747
imp 14449 89
all 14450
imp 14451 89
= 3084 2788
imp 14453 89
all 14454
imp 14455 89
= 3084 5
imp 14457 89
all 14458
imp 14459 89
imp 14460 14460
imp 14456 14461
+ 2937 1
= 14463 17
imp 14464 89
all 14465
imp 14466 89
= 14463 5
imp 14468 89
all 14469
imp 14470 89
imp 123 14471
imp 14467 14472
all 14473
spec 140 629 2550
spec 14474 629 14475
spec 14462 1609 14476
spec 107 629 2550
mp 14452 14477 14478
spec 117 629 2550
mp 14425 14479 14480
mp 14425 14448 14481
mp 14421 14482 2550
mp 14306 14406 14483
s 8438
= 449 14485
imp 14486 89
all 14487
imp 14488 89
* 1 14485
+ 14490 127
= 597 14491
imp 14492 89
all 14493
imp 14494 89
imp 14495 89
imp 14489 14496
imp 14497 89
subst 14498 17 588 2550 2550
mp 14294 14484 14499
+ 545 5
s 14501
+ 14502 1
= 14503 14266
imp 14504 89
all 14505
imp 14506 89
+ 14271 14501
= 597 14508
imp 14509 89
all 14510
imp 14511 89
imp 14512 89
imp 14507 14513
imp 14514 89
* 5904 142
s 14516
= 7 14517
imp 14518 89
all 14519
imp 14520 89
* 1 14517
+ 14522 5
= 255 14523
imp 14524 89
all 14525
imp 14526 89
imp 14527 89
imp 14521 14528
imp 14529 89
= 2787 14517
imp 14531 89
all 14532
imp 14533 89
+ 14522 588
= 255 14535
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
imp 14534 14540
imp 14541 89
* 3712 255
s 14543
= 2936 14544
imp 14545 89
all 14546
imp 14547 89
* 1 14544
+ 14549 2166
= 597 14550
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
imp 14548 14555
imp 14556 89
= 7 14544
imp 14558 89
all 14559
imp 14560 89
+ 14549 5
= 597 14562
imp 14563 89
all 14564
imp 14565 89
imp 14566 89
imp 14561 14567
imp 14568 89
= 588 1
imp 14569 14570
imp 14557 14571
* 4718 597
s 14573
= 184 14574
imp 14575 89
all 14576
imp 14577 89
* 1 14574
+ 14579 17
= 545 14580
imp 14581 89
all 14582
imp 14583 89
imp 14584 89
imp 14578 14585
imp 14586 89
= 7 14574
imp 14588 89
all 14589
imp 14590 89
+ 14579 5
= 545 14592
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
imp 14591 14597
imp 14598 89
imp 14599 119
imp 14587 14600
all 14601
spec 14382 629 14403
spec 14602 685 14603
spec 14572 1 14604
* 5904 545
s 14606
= 2787 14607
imp 14608 89
all 14609
imp 14610 89
* 1 14607
+ 14612 588
= 685 14613
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
imp 14611 14618
imp 14619 89
+ 5904 1
= 14621 5904
imp 14622 89
all 14623
imp 14624 89
+ 3712 1
= 14626 3712
imp 14627 89
all 14628
imp 14629 89
* 3712 685
s 14631
= 7 14632
imp 14633 89
all 14634
imp 14635 89
* 1 14632
+ 14637 5
= 588 14638
imp 14639 89
all 14640
imp 14641 89
imp 14642 89
imp 14636 14643
imp 14644 89
imp 14645 14569
imp 14630 14646
spec 13734 629 2550
spec 14647 685 14648
spec 107 1609 2550
mp 14625 14649 14650
mp 14620 14651 2550
mp 14542 14605 14652
* 14244 255
s 14654
= 184 14655
imp 14656 89
all 14657
imp 14658 89
* 1 14655
+ 14660 17
= 597 14661
imp 14662 89
all 14663
imp 14664 89
imp 14665 89
imp 14659 14666
imp 14667 89
subst 14668 17 588 2550 2550
mp 14530 14653 14669
subst 14515 685 1 14670 2550
subst 14279 255 5 14500 14671
subst 14260 588 17 14261 14672
mp 442 2550 14673
intro 14674
mp 13655 14241 14675
intro 14676
dne 14677
intro 14678
intro 14679
intro 14680
gen 14681
gen 14682
gen 14683
mp 5912 2550 14684
mp 12869 14685 2550
intro 14686
mp 12872 13653 14687
intro 14688
mp 12875 13583 14689
intro 14690
mp 12878 13525 14691
intro 14692
mp 13523 13524 14693
intro 14694
intro 14695
mp 13340 2550 2550
intro 14697
intro 14698
mp 13342 2550 14699
intro 14700
dne 14701
mp 13340 14696 14702
intro 14703
mp 12869 2550 2550
intro 14705
intro 14706
mp 13342 2550 14707
intro 14708
dne 14709
mp 12869 14704 14710
intro 14711
mp 13343 14712 2550
mp 13463 2550 14713
intro 14714
gen 14715
mp 13345 2550 14716
intro 14717
dne 14718
mp 13433 2550 14719
intro 14720
gen 14721
mp 13348 13404 14722
intro 14723
dne 14724
mp 12884 13332 14725
intro 14726
mp 12887 12958 14727
intro 14728
mp 12957 2550 14729
intro 14730
gen 14731
mp 12907 12921 14732
intro 14733
dne 14734
intro 14735
mp 1266 2550 2550
intro 14737
intro 14738
mp 1268 2550 14739
intro 14740
dne 14741
mp 1266 14736 14742
intro 14743
mp 1251 2550 2550
intro 14745
intro 14746
mp 1268 2550 14747
intro 14748
dne 14749
mp 1251 14744 14750
intro 14751
mp 1269 2550 2550
intro 14753
intro 14754
mp 1271 2550 14755
intro 14756
dne 14757
mp 1269 14752 14758
intro 14759
mp 403 2550 2550
intro 14761
intro 14762
mp 1271 2550 14763
intro 14764
dne 14765
mp 403 14760 14766
intro 14767
mp 1272 2550 2550
intro 14769
intro 14770
mp 1274 2550 14771
intro 14772
dne 14773
mp 1272 14768 14774
intro 14775
mp 386 2550 2550
intro 14777
intro 14778
mp 1274 2550 14779
intro 14780
dne 14781
mp 386 14776 14782
intro 14783
mp 1275 14784 2550
mp 12890 2550 14785
intro 14786
gen 14787
mp 1277 2550 14788
intro 14789
dne 14790
mp 12856 2550 14791
intro 14792
gen 14793
mp 1280 2550 14794
intro 14795
dne 14796
intro 14797
gen 14798
gen 14799
mp 1333 12823 14800
intro 14801
imp 14378 89
all 14803
imp 1218 89
all 14805
imp 14806 89
= 2166 315
imp 14808 89
all 14809
imp 14810 89
imp 14811 89
imp 313 14812
imp 14813 89
imp 14814 89
all 14815
imp 14816 89
all 14817
spec 543 597 2550
spec 14818 255 14819
spec 14807 5 14820
= 7 964
imp 14822 89
all 14823
imp 14824 89
+ 13059 5
= 597 14826
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
imp 14825 14831
imp 14832 89
= 184 13121
imp 14834 89
all 14835
imp 14836 89
+ 13126 17
= 545 14838
imp 14839 89
all 14840
imp 14841 89
imp 14842 89
imp 14837 14843
imp 14844 89
= 7 13121
imp 14846 89
all 14847
imp 14848 89
+ 13126 5
= 545 14850
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 14849 14855
imp 14856 89
imp 14857 119
imp 14845 14858
= 7 13176
imp 14860 89
all 14861
imp 14862 89
+ 13181 5
= 685 14864
imp 14865 89
all 14866
imp 14867 89
imp 14868 89
imp 14863 14869
imp 14870 89
imp 14871 119
imp 13189 14872
all 14873
= 7 13224
imp 14875 89
all 14876
imp 14877 89
+ 13229 5
= 588 14879
imp 14880 89
all 14881
imp 14882 89
imp 14883 89
imp 14878 14884
imp 14885 89
imp 14886 119
imp 13237 14887
all 14888
all 14889
= 2166 344
imp 14891 89
all 14892
imp 14893 89
imp 14894 89
imp 342 14895
imp 14896 89
= 2166 356
imp 14898 89
all 14899
imp 14900 89
imp 14901 89
imp 355 14902
imp 14903 89
imp 14904 119
imp 14897 14905
all 14906
all 14907
all 14908
spec 369 255 2550
spec 14909 142 14910
spec 14890 17 14911
spec 14874 1 14912
spec 14859 5 14913
= 449 142
imp 14915 89
all 14916
imp 14917 89
= 254 255
imp 14919 89
all 14920
imp 14921 89
imp 13994 14857
imp 14922 14923
imp 13731 1186
imp 1171 14925
all 14926
spec 14927 17 2550
spec 14924 1 14928
mp 14918 14929 2550
mp 14378 14930 2550
mp 14833 14914 14931
mp 13067 14932 2550
subst 13994 1 5 14933 2550
mp 13775 2550 14934
intro 14935
gen 14936
mp 14804 14821 14937
intro 14938
dne 14939
intro 14940
intro 14941
intro 14942
gen 14943
gen 14944
gen 14945
gen 14946
gen 14947
gen 14948
gen 14949
mp 1243 14802 14950
intro 14951
imp 948 907
imp 868 14953
all 14954
+ 255 17
+ 14956 1
= 14957 5
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
imp 14955 14962
imp 14963 89
imp 14964 89
imp 868 14965
imp 14966 89
imp 14967 89
all 14968
+ 9839 1
= 14970 5
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
imp 910 14975
imp 14976 89
imp 14977 89
imp 868 14978
imp 14979 89
imp 14980 89
all 14981
imp 14982 89
spec 920 128 2550
spec 14983 5 14984
imp 7631 13365
all 14986
all 14987
imp 14988 89
imp 708 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
imp 1186 1139
imp 1171 14998
all 14999
all 15000
imp 15001 89
all 15002
= 8 255
imp 15004 89
all 15005
imp 15006 89
imp 15007 907
imp 868 15008
all 15009
imp 1218 1139
imp 7631 15011
all 15012
all 15013
imp 15014 89
all 15015
imp 15016 89
imp 8360 15017
imp 15010 15018
imp 868 15019
= 3491 5
imp 15021 89
all 15022
imp 15023 89
imp 13731 1139
imp 1076 15025
all 15026
all 15027
imp 15028 89
all 15029
imp 15030 89
imp 15024 15031
imp 910 15032
imp 868 15033
all 15034
= 3519 5
imp 15036 89
all 15037
imp 15038 89
imp 14071 1139
imp 1076 15040
all 15041
all 15042
imp 15043 89
all 15044
imp 15045 89
imp 15039 15046
imp 910 15047
imp 868 15048
all 15049
all 15050
spec 1152 142 2550
spec 15051 127 15052
spec 15035 17 15053
spec 15020 1 15054
mp 868 15055 2550
mp 14955 15056 2550
= 2601 14956
imp 15058 89
all 15059
imp 15060 89
= 8356 9839
imp 15062 89
all 15063
imp 15064 89
imp 14974 8360
imp 15065 15066
= 3491 17
imp 15068 89
all 15069
imp 15070 89
imp 123 15024
imp 15071 15072
all 15073
spec 140 142 2550
spec 15074 4252 15075
spec 15067 1 15076
= 4252 4252
spec 15059 5 2550
refl 4252
law 15080
mp 15078 15079 15081
intro 15082
mp 15061 15077 15083
mp 14961 15084 2550
mp 6504 15057 15085
= 184 685
imp 15087 89
all 15088
imp 15089 89
imp 13731 322
imp 15090 15091
all 15092
all 15093
imp 15094 89
imp 1566 15095
imp 15096 89
imp 15097 89
all 15098
imp 15099 89
imp 15100 89
all 15101
imp 15102 89
* 256 127
s 15104
= 254 15105
imp 15106 89
all 15107
imp 15108 89
* 1 15105
+ 15110 142
= 5 15111
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
imp 15109 15116
imp 15117 89
= 7 961
imp 15119 89
all 15120
imp 15121 89
* 1 961
+ 15123 5
= 142 15124
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
imp 15122 15129
imp 15130 89
= 127 15124
imp 15132 89
all 15133
imp 15134 89
imp 15135 89
imp 15122 15136
imp 15137 89
imp 15131 15138
imp 7631 15139
all 15140
all 15141
imp 15142 89
imp 15118 15143
imp 15144 89
imp 15145 89
all 15146
imp 15007 996
imp 868 15148
all 15149
imp 8364 1062
imp 868 15151
all 15152
* 598 142
s 15154
= 184 15155
imp 15156 89
all 15157
imp 15158 89
* 1 15155
+ 15160 17
= 5 15161
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
imp 15159 15166
imp 15167 89
= 255 1084
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
imp 1082 15173
imp 15174 89
imp 15175 1098
imp 15090 15176
all 15177
all 15178
imp 15179 89
imp 15168 15180
imp 15181 89
imp 15182 89
all 15183
imp 15184 89
imp 903 15185
imp 15153 15186
imp 1058 15187
imp 903 952
imp 868 15189
all 15190
= 5 13060
imp 15192 89
all 15193
imp 15194 89
imp 15195 89
imp 13058 15196
imp 15197 89
= 597 1179
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
imp 1177 15203
imp 15204 89
= 127 1179
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
imp 1177 15210
imp 15211 89
imp 15205 15212
imp 1076 15213
all 15214
all 15215
imp 15216 89
imp 15198 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
imp 948 15222
imp 15191 15223
imp 944 15224
all 15225
spec 1114 1 2550
spec 1113 5 15227
spec 15226 127 15228
spec 15188 17 15229
mp 864 15230 2550
mp 15150 15231 2550
= 14970 17
imp 15233 89
all 15234
imp 15235 89
= 128 9839
imp 15237 89
all 15238
imp 15239 89
= 143 9844
imp 15241 89
all 15242
imp 15243 89
+ 9844 1
= 15245 5
imp 15246 89
all 15247
imp 15248 89
imp 15249 1124
imp 15244 15250
spec 6507 14956 6508
spec 15251 5 15252
+ 17 255
= 15254 14956
spec 15238 255 2550
spec 3565 255 3566
mp 15255 15256 15257
intro 15258
mp 15240 15253 15259
mp 15236 15260 2550
mp 132 15232 15261
= 184 588
imp 15263 89
all 15264
imp 15265 89
imp 13959 322
imp 15266 15267
all 15268
all 15269
imp 15270 89
imp 9411 15271
imp 15272 89
imp 15273 89
all 15274
imp 15275 89
imp 15276 89
all 15277
imp 15278 89
spec 15277 1 2550
imp 1218 15138
imp 7631 15281
all 15282
all 15283
imp 15284 89
imp 15118 15285
imp 15286 89
spec 15098 17 2550
mp 15118 2550 2550
* 276 597
s 15290
= 7 15291
imp 15292 89
all 15293
imp 15294 89
* 1 15291
+ 15296 5
= 255 15297
imp 15298 89
all 15299
imp 15300 89
imp 15301 89
imp 15295 15302
imp 15303 89
= 142 15297
imp 15305 89
all 15306
imp 15307 89
imp 15308 89
imp 15295 15309
imp 15310 89
imp 15304 15311
imp 8147 15312
= 255 1179
imp 15314 89
all 15315
imp 15316 89
imp 15317 89
imp 1177 15318
imp 15319 89
imp 15205 15320
imp 15266 15321
all 15322
spec 15323 5 2550
spec 15313 1 15324
mp 7631 15325 2550
* 276 588
s 15327
= 7 15328
imp 15329 89
all 15330
imp 15331 89
* 1 15328
+ 15333 5
= 2166 15334
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
imp 15332 15339
imp 15340 89
imp 15341 15304
imp 8147 15342
imp 13959 15205
imp 15266 15344
all 15345
spec 15346 5 2550
spec 15343 1 15347
mp 7631 15348 2550
mp 1218 15349 2550
mp 15131 15326 15350
intro 15351
intro 15352
gen 15353
gen 15354
mp 15284 15289 15355
intro 15356
mp 15287 15288 15357
intro 15358
mp 15100 15280 15359
intro 15360
intro 15361
mp 15142 2550 2550
intro 15363
intro 15364
mp 15144 2550 15365
intro 15366
dne 15367
mp 15142 15362 15368
intro 15369
intro 15289
intro 15371
mp 15144 2550 15372
intro 15373
dne 15374
mp 15118 15370 15375
intro 15376
mp 15145 15377 2550
mp 15279 2550 15378
intro 15379
gen 15380
mp 15147 15262 15381
intro 15382
dne 15383
mp 15103 2550 15384
intro 15385
gen 15386
mp 15003 15086 15387
intro 15388
dne 15389
intro 15390
mp 14961 2550 2550
intro 15392
intro 15393
mp 14963 2550 15394
intro 15395
dne 15396
mp 14961 15391 15397
intro 15398
mp 14955 2550 2550
intro 15400
intro 15401
mp 14963 2550 15402
intro 15403
dne 15404
mp 14955 15399 15405
intro 15406
mp 14964 2550 2550
intro 15408
intro 15409
mp 14966 2550 15410
intro 15411
dne 15412
mp 14964 15407 15413
intro 15414
mp 868 2550 2550
intro 15416
intro 15417
mp 14966 2550 15418
intro 15419
dne 15420
mp 868 15415 15421
intro 15422
mp 14967 15423 2550
mp 14997 2550 15424
intro 15425
gen 15426
mp 14969 14985 15427
intro 15428
dne 15429
gen 15430
gen 15431
gen 15432
gen 15433
mp 1203 14952 15434
intro 15435
imp 1186 15138
imp 1923 15437
all 15438
all 15439
imp 15440 89
all 15441
imp 15442 89
imp 903 15443
all 15444
spec 15444 5 2550
mp 7405 15446 7423
intro 15447
= 184 253
imp 15449 89
all 15450
imp 15451 89
imp 15452 15437
all 15453
all 15454
imp 15455 89
all 15456
imp 15457 89
imp 1003 15458
imp 15444 15459
all 15460
= 2 17
imp 15462 89
all 15463
imp 15464 89
= 184 0
imp 15466 89
all 15467
imp 15468 89
imp 15469 1140
all 15470
all 15471
imp 15472 89
all 15473
imp 15474 89
imp 15465 15475
ind 15444
= 597 15124
imp 15478 89
all 15479
imp 15480 89
imp 15481 89
imp 15122 15482
imp 15483 89
= 0 315
imp 15485 89
all 15486
imp 15487 89
imp 15488 89
imp 313 15489
imp 15490 89
imp 15484 15491
imp 15469 15492
all 15493
all 15494
spec 15473 0 2550
= 184 17
imp 15497 89
all 15498
imp 15499 89
spec 196 5 2550
= 449 0
imp 15502 89
all 15503
imp 15504 89
imp 112 7532
imp 15505 15506
= 254 17
imp 15508 89
all 15509
imp 15510 89
imp 123 8307
imp 15511 15512
all 15513
spec 140 6 2550
spec 15514 0 15515
spec 15507 5 15516
mp 15469 15517 2550
spec 112 5 2550
mp 15465 15518 15519
mp 15500 15501 15520
intro 15521
dne 15522
intro 15523
intro 15524
gen 15525
gen 15526
mp 15495 15496 15527
intro 15528
intro 15529
mp 15476 15477 15530
mp 903 2550 2550
= 184 256
imp 15533 89
all 15534
imp 15535 89
imp 1218 1098
imp 15536 15537
all 15538
all 15539
imp 15540 89
all 15541
imp 15542 89
= 545 15297
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
imp 15295 15548
imp 15549 89
imp 15550 89
all 15551
imp 1186 89
all 15553
imp 15554 89
= 588 315
imp 15556 89
all 15557
imp 15558 89
imp 15559 89
imp 313 15560
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
all 15565
spec 543 255 2550
spec 15566 142 15567
spec 15555 5 15568
= 184 598
imp 15570 89
all 15571
imp 15572 89
imp 13731 15212
imp 15573 15574
all 15575
all 15576
imp 15577 89
all 15578
imp 15579 89
= 184 13969
imp 15581 89
all 15582
imp 15583 89
+ 13974 17
= 5 15585
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
imp 15584 15590
imp 15591 89
imp 15320 15212
imp 1171 15593
all 15594
all 15595
imp 15596 89
imp 15592 15597
imp 15598 89
imp 15599 89
all 15600
imp 15007 1990
imp 868 15602
all 15603
* 256 597
s 15605
= 184 15606
imp 15607 89
all 15608
imp 15609 89
* 1 15606
+ 15611 17
= 5 15612
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
imp 15610 15617
imp 15618 89
= 597 1211
imp 15620 89
all 15621
imp 15622 89
imp 15623 89
imp 1209 15624
imp 15625 89
= 127 1211
imp 15627 89
all 15628
imp 15629 89
imp 15630 89
imp 1209 15631
imp 15632 89
imp 15626 15633
imp 7631 15634
all 15635
all 15636
imp 15637 89
imp 15619 15638
imp 15639 89
imp 15640 89
all 15641
imp 15642 89
imp 15007 15643
imp 15604 15644
imp 7578 15645
imp 903 2674
imp 868 15647
all 15648
= 5 13768
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
imp 13766 15654
imp 15655 89
= 545 13724
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
imp 13722 15661
imp 15662 89
= 127 13724
imp 15664 89
all 15665
imp 15666 89
imp 15667 89
imp 13722 15668
imp 15669 89
imp 15663 15670
imp 1076 15671
all 15672
all 15673
imp 15674 89
imp 15656 15675
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
imp 8364 15680
imp 15649 15681
imp 7598 15682
all 15683
= 685 1084
imp 15685 89
all 15686
imp 15687 89
imp 15688 89
imp 1082 15689
imp 15690 89
imp 15691 1098
imp 1076 15692
all 15693
all 15694
imp 15695 89
imp 1072 15696
imp 15697 89
imp 15698 89
all 15699
imp 15700 89
imp 903 15701
imp 1065 15702
imp 1058 15703
all 15704
all 15705
spec 1114 5 2550
spec 15706 127 15707
spec 15684 17 15708
spec 15646 1 15709
mp 944 15710 2550
= 8 545
imp 15712 89
all 15713
imp 15714 89
imp 15715 1990
imp 868 15716
spec 15717 1 2550
mp 868 15718 2550
= 143 597
imp 15720 89
all 15721
imp 15722 89
imp 6504 123
imp 7503 15724
spec 140 1 2550
spec 139 127 15726
spec 15725 255 15727
mp 948 15728 2550
mp 15723 15729 2550
mp 8364 15719 15730
intro 15731
intro 15732
gen 15733
mp 955 15711 15734
= 3491 142
imp 15736 89
all 15737
imp 15738 89
= 25 685
imp 15740 89
all 15741
imp 15742 89
imp 15039 123
imp 15743 15744
spec 139 597 15726
spec 15745 127 15746
* 253 545
s 15748
= 7 15749
imp 15750 89
all 15751
imp 15752 89
* 1 15749
+ 15754 5
= 685 15755
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
imp 15753 15760
imp 15761 89
= 8 685
imp 15763 89
all 15764
imp 15765 89
imp 15762 15766
= 8 588
imp 15768 89
all 15769
imp 15770 89
imp 1218 15771
all 15772
= 8 2166
imp 15774 89
all 15775
imp 15776 89
imp 14814 15777
all 15778
all 15779
spec 1119 597 2550
spec 15780 255 15781
spec 15773 17 15782
spec 15767 1 15783
mp 15550 15784 2550
mp 15715 15747 15785
mp 15739 15786 2550
mp 948 15735 15787
= 184 546
imp 15789 89
all 15790
imp 15791 89
imp 13959 15633
imp 15792 15793
all 15794
all 15795
imp 15796 89
all 15797
imp 15798 89
spec 15797 1 2550
= 5 255
imp 15801 89
= 449 545
imp 15803 89
all 15804
imp 15805 89
= 597 14879
imp 15807 89
all 15808
imp 15809 89
imp 15810 89
imp 14878 15811
imp 15812 89
= 142 14879
imp 15814 89
all 15815
imp 15816 89
imp 15817 89
imp 14878 15818
imp 15819 89
imp 15813 15820
imp 15806 15821
= 255 13724
imp 15823 89
all 15824
imp 15825 89
imp 15826 89
imp 13722 15827
imp 15828 89
imp 15663 15829
imp 15090 15830
all 15831
spec 15832 5 2550
spec 15822 1 15833
mp 1171 15834 2550
= 7 13883
imp 15836 89
all 15837
imp 15838 89
+ 13888 5
= 1657 15840
imp 15841 89
all 15842
imp 15843 89
imp 15844 89
imp 15839 15845
imp 15846 89
imp 15847 15813
imp 15806 15848
imp 14017 15663
imp 15090 15850
all 15851
spec 15852 5 2550
spec 15849 1 15853
mp 1171 15854 2550
mp 13731 15855 2550
mp 15320 15835 15856
intro 15857
imp 1881 7532
imp 136 15859
spec 225 5 2550
spec 15860 255 15861
= 449 6
imp 15863 89
all 15864
imp 15865 89
imp 15866 136
spec 891 5 2550
spec 15867 255 15868
mp 15573 15869 2550
mp 7508 15862 15870
mp 15802 15871 2550
mp 1171 15858 15872
mp 15212 2550 15873
intro 15874
* 6 685
s 15876
= 184 15877
imp 15878 89
all 15879
imp 15880 89
* 1 15877
+ 15882 17
= 142 15883
imp 15884 89
all 15885
imp 15886 89
imp 15887 89
imp 15881 15888
imp 15889 89
subst 1809 5 255 2550 5573
* 598 588
s 15892
= 7 15893
imp 15894 89
all 15895
imp 15896 89
* 1 15893
+ 15898 5
= 2166 15899
imp 15900 89
all 15901
imp 15902 89
imp 15903 89
imp 15897 15904
imp 15905 89
* 546 685
s 15907
= 7 15908
imp 15909 89
all 15910
imp 15911 89
* 1 15908
+ 15913 5
= 142 15914
imp 15915 89
all 15916
imp 15917 89
imp 15918 89
imp 15912 15919
imp 15920 89
= 254 15893
imp 15922 89
all 15923
imp 15924 89
+ 15898 142
= 2166 15926
imp 15927 89
all 15928
imp 15929 89
imp 15930 89
imp 15925 15931
imp 15932 89
* 546 2166
s 15934
= 1554 15935
imp 15936 89
all 15937
imp 15938 89
* 1 15935
+ 15940 255
= 1657 15941
imp 15942 89
all 15943
imp 15944 89
imp 15945 89
imp 15939 15946
imp 15947 89
= 7 15935
imp 15949 89
all 15950
imp 15951 89
+ 15940 5
= 1657 15953
imp 15954 89
all 15955
imp 15956 89
imp 15957 89
imp 15952 15958
imp 15959 89
imp 15960 12476
imp 15948 15961
* 755 1657
s 15963
= 184 15964
imp 15965 89
all 15966
imp 15967 89
* 1 15964
+ 15969 17
= 2264 15970
imp 15971 89
all 15972
imp 15973 89
imp 15974 89
imp 15968 15975
imp 15976 89
= 7 15964
imp 15978 89
all 15979
imp 15980 89
+ 15969 5
= 2264 15982
imp 15983 89
all 15984
imp 15985 89
imp 15986 89
imp 15981 15987
imp 15988 89
imp 15989 119
imp 15977 15990
all 15991
* 276 2264
s 15993
= 184 15994
imp 15995 89
all 15996
imp 15997 89
* 1 15994
+ 15999 17
= 2614 16000
imp 16001 89
all 16002
imp 16003 89
imp 16004 89
imp 15998 16005
imp 16006 89
= 7 15994
imp 16008 89
all 16009
imp 16010 89
+ 15999 5
= 2614 16012
imp 16013 89
all 16014
imp 16015 89
imp 16016 89
imp 16011 16017
imp 16018 89
imp 16019 119
imp 16007 16020
all 16021
all 16022
= 2778 344
imp 16024 89
all 16025
imp 16026 89
imp 16027 89
imp 342 16028
imp 16029 89
= 2778 356
imp 16031 89
all 16032
imp 16033 89
imp 16034 89
imp 355 16035
imp 16036 89
imp 16037 119
imp 16030 16038
all 16039
all 16040
all 16041
spec 369 588 2550
spec 16042 685 16043
spec 16023 255 16044
spec 15992 127 16045
spec 15962 1 16046
mp 15933 16047 2550
mp 15906 16048 2550
subst 15921 127 1 16049 2550
intro 16050
* 6 2166
s 16052
= 184 16053
imp 16054 89
all 16055
imp 16056 89
* 1 16053
+ 16058 17
= 1657 16059
imp 16060 89
all 16061
imp 16062 89
imp 16063 89
imp 16057 16064
imp 16065 89
refl 255
law 16067
subst 7930 255 5 15891 16068
subst 16066 5 255 16069 2550
mp 15906 16051 16070
subst 15890 255 5 15891 16071
mp 15212 2550 16072
intro 16073
mp 15802 15875 16074
intro 16075
dne 16076
intro 16077
intro 16078
gen 16079
gen 16080
mp 15577 15800 16081
intro 16082
intro 16083
mp 15596 2550 2550
intro 16085
intro 16086
mp 15598 2550 16087
intro 16088
dne 16089
mp 15596 16084 16090
intro 16091
mp 15592 2550 2550
intro 16093
intro 16094
mp 15598 2550 16095
intro 16096
dne 16097
mp 15592 16092 16098
intro 16099
mp 15599 16100 2550
mp 15799 2550 16101
intro 16102
gen 16103
mp 15601 15788 16104
intro 16105
dne 16106
mp 15580 2550 16107
intro 16108
gen 16109
mp 15552 15569 16110
intro 16111
dne 16112
mp 15543 2550 16113
intro 16114
gen 16115
mp 15442 15532 16116
intro 16117
dne 16118
intro 16119
= 25 183
imp 16121 89
all 16122
imp 16123 89
imp 201 123
imp 16124 16125
spec 139 208 15726
spec 16126 17 16127
spec 117 1 2550
mp 117 16128 16129
mp 1003 16130 2550
mp 903 16120 16131
intro 16132
intro 16133
gen 16134
mp 15461 15531 16135
mp 15445 15448 16136
intro 16137
intro 16138
intro 16139
gen 16140
gen 16141
gen 16142
gen 16143
mp 1153 15436 16144
intro 16145
mp 319 2550 2550
intro 16147
intro 16148
mp 321 2550 16149
intro 16150
dne 16151
+ 5 314
= 16153 142
spec 7501 314 2550
* 5 338
+ 17 16156
= 16157 1
subst 3954 142 315 2550 5058
spec 7963 314 7964
subst 16158 315 142 16159 16160
mp 16154 16155 16161
intro 16162
mp 7503 2550 16163
intro 16164
gen 16165
mp 318 16152 16166
intro 16167
dne 16168
intro 16169
gen 16170
gen 16171
gen 16172
gen 16173
mp 1120 16146 16174
intro 16175
* 14485 1
* 13969 17
s 16178
= 16177 16179
imp 16180 89
all 16181
imp 16182 89
imp 1832 16183
all 16184
imp 16185 89
all 16186
imp 219 952
imp 868 16188
all 16189
* 6 597
s 16191
* 16192 1
* 15291 17
s 16194
= 16193 16195
imp 16196 89
all 16197
imp 16198 89
imp 1003 16199
all 16200
imp 16201 89
all 16202
imp 16203 89
imp 16190 16204
imp 944 16205
spec 1020 17 2550
spec 16206 5 16207
mp 1058 16208 2550
mp 1065 16209 2550
= 449 13969
imp 16211 89
all 16212
imp 16213 89
+ 13974 127
= 5 16215
imp 16216 89
all 16217
imp 16218 89
imp 16219 89
imp 16214 16220
imp 16221 89
imp 1186 15212
imp 1171 16223
all 16224
all 16225
imp 16226 89
imp 16222 16227
imp 16228 89
imp 16229 89
all 16230
imp 16231 89
* 338 5
s 16233
* 337 255
+ 16235 17
* 16234 16236
+ 255 16237
= 16238 344
imp 16239 89
all 16240
imp 16241 89
imp 16242 89
imp 342 16243
imp 16244 89
* 15606 127
s 16246
* 15605 545
+ 16248 142
* 16247 16249
+ 545 16250
= 16251 1084
imp 16252 89
all 16253
imp 16254 89
imp 16255 89
imp 1082 16256
imp 16257 89
imp 1091 16258
imp 1076 16259
all 16260
all 16261
imp 16262 89
imp 16245 16263
imp 16264 89
s 323
* 308 142
+ 16267 5
* 16266 16268
+ 142 16269
spec 16230 16270 2550
= 25 337
imp 16272 89
all 16273
imp 16274 89
imp 136 15866
spec 190 5 2550
spec 16276 308 16277
= 143 337
imp 16279 89
all 16280
imp 16281 89
imp 6504 136
imp 8351 16283
= 143 17
imp 16285 89
all 16286
imp 16287 89
imp 123 1124
imp 16288 16289
all 16290
spec 140 5 2550
spec 16291 127 16292
spec 16284 308 16293
mp 7417 16294 2550
+ 13526 1
= 16296 337
imp 16297 89
all 16298
imp 16299 89
= 143 13526
imp 16301 89
all 16302
imp 16303 89
= 2601 13549
imp 16305 89
all 16306
imp 16307 89
+ 13549 1
= 16309 5
imp 16310 89
all 16311
imp 16312 89
imp 16313 6504
imp 16308 16314
= 8356 17
imp 16316 89
all 16317
imp 16318 89
imp 123 8360
imp 16319 16320
all 16321
* 51 127
spec 140 127 2550
spec 16322 16323 16324
spec 16315 308 16325
= 127 16323
spec 12477 16323 12478
= 1 13526
spec 56 127 2550
refl 16323
law 16331
subst 16329 16323 127 16330 16332
mp 16327 16328 16333
mp 16304 16326 16334
= 143 142
imp 16336 89
all 16337
imp 16338 89
= 16309 261
imp 16340 89
all 16341
imp 16342 89
imp 6504 16343
imp 8303 16344
= 371 256
imp 16346 89
all 16347
imp 16348 89
+ 13025 1
= 16350 694
imp 16351 89
all 16352
imp 16353 89
imp 123 16354
imp 16349 16355
all 16356
= 16350 163
imp 16358 89
all 16359
imp 16360 89
imp 123 16361
imp 1058 16362
all 16363
all 16364
spec 172 51 2550
spec 16365 183 16366
spec 16357 127 16367
spec 16345 127 16368
spec 520 17 2550
mp 8299 16369 16370
spec 107 127 2550
mp 16339 16371 16372
mp 16300 16335 16373
mp 16282 16295 16374
mp 16275 16278 16375
mp 342 2550 16376
* 1 16268
+ 16378 142
* 16379 309
+ 16380 5
= 16270 16381
spec 16240 16379 2550
s 1035
* 16384 16236
+ 255 16385
* 1 16236
+ 16387 255
* 16388 338
+ 16389 17
= 16386 16390
* 13969 1
s 16392
* 13968 597
+ 16394 5
* 16393 16395
+ 597 16396
* 1 16395
+ 16398 597
* 16399 13969
+ 16400 5
= 16397 16401
all 16402
* 15606 1
s 16404
* 15605 17
+ 16406 5
* 16405 16407
+ 17 16408
* 1 16407
+ 16410 17
* 16411 15606
+ 16412 5
= 16409 16413
all 16414
all 16415
spec 1033 308 2550
spec 16416 142 16417
spec 16403 5 16418
spec 16391 1 16419
mp 16382 16383 16420
intro 16421
mp 16242 16377 16422
intro 16423
mp 16245 2550 16424
* 1078 1
= 16426 16250
imp 16427 89
all 16428
imp 16429 89
* 13762 1
= 16431 5
imp 16432 89
all 16433
imp 16434 89
+ 685 5
= 16436 13768
imp 16437 89
all 16438
imp 16439 89
imp 16440 89
imp 13766 16441
imp 16442 89
imp 16435 16443
imp 13775 16444
+ 16394 127
* 16179 16446
= 184 13781
imp 16448 89
all 16449
imp 16450 89
+ 13786 17
= 588 16452
imp 16453 89
all 16454
imp 16455 89
imp 16456 89
imp 16451 16457
imp 16458 89
* 13781 1
= 16460 5
imp 16461 89
all 16462
imp 16463 89
+ 588 5
= 16465 16452
imp 16466 89
all 16467
imp 16468 89
imp 16469 89
imp 16451 16470
imp 16471 89
imp 16464 16472
imp 16459 16473
all 16474
= 184 15328
imp 16476 89
all 16477
imp 16478 89
+ 15333 17
= 2166 16480
imp 16481 89
all 16482
imp 16483 89
imp 16484 89
imp 16479 16485
imp 16486 89
* 15328 1
= 16488 5
imp 16489 89
all 16490
imp 16491 89
+ 2166 5
= 16493 16480
imp 16494 89
all 16495
imp 16496 89
imp 16497 89
imp 16479 16498
imp 16499 89
imp 16492 16500
imp 16487 16501
all 16502
all 16503
= 1657 344
imp 16505 89
all 16506
imp 16507 89
imp 16508 89
imp 342 16509
imp 16510 89
+ 1657 5
= 16512 344
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
imp 342 16517
imp 16518 89
imp 1039 16519
imp 16511 16520
all 16521
all 16522
all 16523
spec 1053 597 2550
spec 16524 255 16525
spec 16504 5 16526
spec 16475 1 16527
spec 16445 16447 16528
mp 1091 16529 2550
= 16426 16247
imp 16531 89
all 16532
imp 16533 89
* 598 545
s 16535
* 16536 142
s 16537
= 16431 16538
imp 16539 89
all 16540
imp 16541 89
* 16538 5
= 16431 16543
imp 16544 89
all 16545
imp 16546 89
imp 16542 16547
= 16460 17
imp 16549 89
all 16550
imp 16551 89
= 16460 69
imp 16553 89
all 16554
imp 16555 89
imp 16552 16556
all 16557
spec 888 14485 2550
spec 16558 16179 16559
spec 16548 16446 16560
* 6 545
s 16562
* 16563 1
= 16564 16538
imp 16565 89
all 16566
imp 16567 89
imp 7891 16568
spec 16569 5 2550
mp 1076 16570 2550
mp 16534 16561 16571
mp 16430 16530 16572
intro 16573
intro 16574
gen 16575
gen 16576
mp 16262 16425 16577
intro 16578
mp 16265 16271 16579
intro 16580
mp 16232 2550 16581
intro 16582
gen 16583
mp 16187 16210 16584
intro 16585
dne 16586
intro 16587
intro 16588
intro 16589
gen 16590
gen 16591
gen 16592
gen 16593
mp 1115 16176 16594
intro 16595
mp 342 2550 2550
intro 16597
intro 16598
mp 350 2550 16599
intro 16600
dne 16601
mp 342 2550 16602
mp 348 2550 2550
intro 16604
intro 16605
mp 350 2550 16606
intro 16607
dne 16608
+ 597 17
= 16610 16215
imp 16611 89
all 16612
imp 16613 89
= 16392 17
imp 16615 89
all 16616
+ 15611 142
= 9454 16618
imp 16619 89
all 16620
imp 16621 89
* 8 13969
+ 16623 127
= 16610 16624
spec 16620 8 2550
* 18 15606
+ 16627 142
= 3564 16628
* 5 13969
+ 16630 127
= 1 545
refl 597
law 16633
subst 16632 597 16631 2550 16634
* 17 15606
+ 16636 142
+ 16637 1
= 16638 16628
* 15606 5
= 1 16640
refl 16392
law 16642
subst 16641 16392 17 2550 16643
subst 1789 17 16392 16644 5442
+ 16637 16640
= 16646 1
* 1 6925
* 5 6925
+ 10077 127
+ 16649 16650
+ 5 16651
+ 3952 16652
+ 16648 16653
+ 1 16654
= 1 16628
= 16628 1
+ 16649 10077
+ 5 16658
+ 3952 16659
+ 16648 16660
+ 1 16661
+ 16662 127
* 5 6991
* 17 6991
+ 16665 11521
+ 17 16666
+ 2660 16667
+ 16664 16668
+ 5 16669
+ 16670 142
= 16671 1
+ 16661 127
+ 1 16673
+ 16669 142
+ 5 16675
= 16676 8
= 16675 1
+ 16660 127
+ 16648 16679
+ 16668 142
+ 16664 16681
+ 16664 1
= 16682 16683
= 16681 1
+ 16659 127
+ 3952 16686
+ 16667 142
+ 2660 16688
= 16689 5106
= 16688 1
+ 16658 127
+ 5 16692
+ 16666 142
+ 17 16694
= 16695 25
+ 16666 1
+ 11521 1
+ 16665 16698
= 16697 16699
* 597 545
* 127 16701
+ 16702 5
+ 16703 1
+ 16702 8
= 16704 16705
all 16706
spec 23 16649 2550
spec 16707 10077 16708
spec 16700 127 16709
refl 16693
law 16711
subst 16696 16692 16651 16710 16712
+ 16667 1
+ 17 16697
= 16714 16715
= 174 10325
all 16717
spec 23 5 2550
spec 16718 16658 16719
spec 16716 127 16720
subst 16691 16693 16652 16713 16721
refl 16687
law 16723
subst 16690 16686 16652 16722 16724
+ 16668 1
+ 2660 16714
= 16726 16727
spec 10121 16659 10122
spec 16728 127 16729
subst 16685 16687 16653 16725 16730
refl 16680
law 16732
subst 16684 16679 16653 16731 16733
+ 16669 1
+ 16664 16726
= 16735 16736
* 17 16701
+ 16738 5
+ 16739 1
+ 16738 8
= 16740 16741
all 16742
spec 23 16648 2550
spec 16743 16660 16744
spec 16737 127 16745
subst 16678 16680 16654 16734 16746
refl 16674
law 16748
subst 16677 16673 16654 16747 16749
+ 16670 1
+ 5 16735
= 16751 16752
spec 23 1 2550
spec 22 16661 16754
spec 16753 127 16755
subst 16672 16674 16655 16750 16756
= 16628 8479
= 16627 1
+ 6925 255
+ 51 16760
* 13 16761
+ 6991 597
+ 51 16763
* 12328 16764
= 16765 1
+ 16648 3952
+ 1 16767
+ 16768 16659
+ 16664 2660
+ 5 16770
+ 16771 16667
= 16772 1
+ 16767 16659
+ 1 16774
+ 16770 16667
+ 5 16776
= 16777 8
+ 16770 1
+ 16664 5106
= 16779 16780
spec 16743 3952 16744
spec 16781 16659 16782
refl 16775
law 16784
subst 16778 16774 16661 16783 16785
+ 16771 1
+ 5 16779
= 16787 16788
spec 22 16767 16754
spec 16789 16659 16790
subst 16773 16775 16662 16786 16791
* 1 16761
* 5 16761
+ 16793 16794
* 5 16764
* 17 16764
+ 16796 16797
= 16798 1
+ 16768 16794
+ 16771 16797
= 16801 16787
= 16797 1
* 5 51
* 5 16760
+ 16804 16805
* 17 16763
+ 5800 16807
= 16808 1
+ 5 16805
+ 17 16807
= 16811 25
+ 6991 1
* 17 16813
+ 16665 70
= 16814 16815
* 127 8
+ 163 877
= 16817 16818
all 16819
spec 74 5 2550
spec 16820 6925 16821
spec 16816 255 16822
refl 16810
law 16824
subst 16812 16805 16658 16823 16825
+ 1 16807
= 16808 16827
spec 53 5 2550
refl 16806
law 16830
subst 16828 16804 5 16829 16831
subst 16809 16810 16659 16826 16832
* 17 371
+ 5800 70
= 16834 16835
spec 16820 51 16821
spec 16836 16760 16837
subst 16803 16806 16659 16833 16838
refl 16800
law 16840
subst 16802 16794 16659 16839 16841
+ 1 16797
= 16798 16843
= 16796 1
* 1 16760
+ 52 16846
* 5 16763
+ 16804 16848
= 16849 1
+ 1 16846
+ 5 16848
= 16852 8
* 5 16813
+ 16664 59
= 16854 16855
spec 74 1 2550
spec 73 6925 16857
spec 16856 255 16858
refl 16851
law 16860
subst 16853 16846 16767 16859 16861
+ 1 16848
= 16849 16863
spec 53 1 2550
refl 16847
law 16866
subst 16864 52 1 16865 16867
subst 16850 16851 16768 16862 16868
* 5 371
+ 16804 59
= 16870 16871
spec 73 51 16857
spec 16872 16760 16873
subst 16845 16847 16768 16869 16874
refl 16795
law 16876
subst 16844 16793 16768 16875 16877
subst 16799 16800 16769 16842 16878
* 12328 1
+ 59 70
= 16880 16881
spec 80 1 2550
spec 79 5 16883
spec 16882 16761 16884
subst 16766 16795 16769 16879 16885
subst 16766 16769 16662 16792 16886
* 13 13969
* 12328 15606
= 16889 16880
= 15606 1
+ 16760 51
+ 16763 51
= 16893 1
+ 6925 9326
+ 6991 371
+ 51 16813
= 16896 16897
+ 16701 8
+ 16701 1
+ 5 16900
= 16899 16901
all 16902
spec 34 6925 2550
spec 16903 51 16904
spec 16898 255 16905
+ 6925 9177
+ 6991 9878
= 16908 16813
spec 11995 51 11996
refl 16907
law 16911
subst 16909 9177 9326 16910 16912
+ 16763 1
+ 6991 8356
= 16914 16915
+ 16701 5
+ 16917 1
= 16918 16899
all 16919
spec 23 6925 2550
spec 16920 255 16921
spec 16916 51 16922
subst 16894 16907 16895 16913 16923
subst 16894 16895 16761 16906 16924
s 16760
= 1 16893
+ 16760 0
s 16928
+ 16763 0
s 16930
= 16931 208
add0 16760
law 16933
refl 16929
law 16935
subst 16932 16928 16760 16934 16936
addS 16760 0
law 16938
subst 16894 16929 16926 16937 16939
refl 16892
law 16941
subst 16927 16892 16926 16940 16942
= 15606 208
= 15605 1
* 9168 255
* 9326 597
= 16947 1
+ 255 6925
spec 11995 6925 11996
+ 13549 6925
* 51 597
+ 16952 6991
+ 1 6991
= 16953 16954
spec 56 255 2550
refl 16951
law 16957
subst 16955 13549 255 16956 16958
* 9326 1
+ 55 1428
= 16960 16961
spec 3554 142 3555
spec 16962 255 16963
subst 16948 16951 16949 16959 16964
subst 16948 16949 16760 16950 16965
= 15605 5114
refl 13968
law 16968
subst 16967 253 9168 9193 16969
subst 16945 16946 16760 16966 16970
refl 13969
law 16972
subst 16944 13968 16760 16971 16973
subst 16891 16926 16892 16943 16974
subst 16891 16892 16761 16925 16975
refl 16888
law 16977
subst 16890 13969 16761 16976 16978
= 16627 15611
refl 16623
law 16981
subst 16980 8 13 12350 16982
subst 16759 16888 16762 16979 16983
subst 16759 16762 16662 16887 16984
refl 16624
law 16986
subst 16758 16623 16662 16985 16987
subst 16657 16663 16655 16757 16988
subst 16656 16624 16655 16989 16987
+ 16652 16768
+ 11521 142
+ 16665 16992
+ 17 16993
+ 16994 16771
= 16995 1
+ 3952 16651
+ 16648 16997
+ 1 16998
+ 5 16999
+ 2660 16993
+ 16664 17001
+ 5 17002
+ 17 17003
= 17004 1
+ 5 16998
+ 1 17006
+ 17 17002
+ 5 17008
= 17009 8
= 17008 1
+ 5 16997
+ 16648 17012
+ 17 17001
+ 16664 17014
= 17015 16683
+ 17 5106
+ 2660 25
= 17017 17018
all 10327
spec 34 5 2550
spec 17020 3952 17021
spec 17019 16651 17022
refl 17013
law 17024
subst 17016 17012 16653 17023 17025
+ 17 16683
+ 16664 25
= 17027 17028
spec 17020 16648 17021
spec 17029 16997 17030
subst 17011 17013 16654 17026 17031
refl 17007
law 17033
subst 17010 17006 16654 17032 17034
spec 17020 1 17021
spec 32 16998 17036
subst 17005 17007 16655 17035 17037
+ 16651 16768
+ 5 17039
+ 16993 16771
+ 17 17041
= 17042 25
= 17041 1
+ 3952 16650
+ 16648 17045
+ 1 17046
+ 16649 17047
+ 2660 16992
+ 16664 17049
+ 5 17050
+ 16665 17051
= 17052 1
+ 16649 17046
+ 1 17054
+ 16665 17050
+ 5 17056
= 17057 8
= 17056 1
+ 16649 17045
+ 16648 17060
+ 16665 17049
+ 16664 17062
= 17063 16683
+ 16665 5106
+ 16665 1
+ 2660 17066
= 17065 17067
+ 16702 1
+ 5 17069
= 16705 17070
all 17071
spec 34 16649 2550
spec 17072 3952 17073
spec 17068 16650 17074
refl 17061
law 17076
subst 17064 17060 16997 17075 17077
+ 16665 16683
+ 16664 17066
= 17079 17080
spec 17072 16648 17073
spec 17081 17045 17082
subst 17059 17061 16998 17078 17083
refl 17055
law 17085
subst 17058 17054 16998 17084 17086
+ 16665 8
+ 5 17066
= 17088 17089
spec 17072 1 17073
spec 17090 17046 17091
subst 17053 17055 16999 17087 17092
+ 16650 16768
+ 16649 17094
+ 16992 16771
+ 16665 17096
= 17097 17066
= 17096 1
+ 3952 127
+ 16648 17100
+ 1 17101
+ 10077 17102
+ 2660 142
+ 16664 17104
+ 5 17105
+ 11521 17106
= 17107 1
+ 10077 17101
+ 1 17109
+ 11521 17105
+ 5 17111
= 17112 8
= 17111 1
+ 10077 17100
+ 16648 17115
+ 11521 17104
+ 16664 17117
= 17118 16683
+ 11521 5106
+ 2660 16698
= 17120 17121
+ 11584 8
+ 11584 1
+ 5 17124
= 17123 17125
all 17126
spec 34 10077 2550
spec 17127 3952 17128
spec 17122 127 17129
refl 17116
law 17131
subst 17119 17115 17045 17130 17132
+ 11521 16683
+ 16664 16698
= 17134 17135
spec 17127 16648 17128
spec 17136 17100 17137
subst 17114 17116 17046 17133 17138
refl 17110
law 17140
subst 17113 17109 17046 17139 17141
+ 11521 8
+ 5 16698
= 17143 17144
spec 17127 1 17128
spec 17145 17101 17146
subst 17108 17110 17047 17142 17147
+ 127 16768
+ 10077 17149
+ 142 16771
+ 11521 17151
= 17152 16698
= 17151 1
+ 127 16767
+ 1 17155
+ 142 16770
+ 5 17157
= 17158 8
= 17157 1
+ 127 3952
+ 16648 17161
+ 142 2660
+ 16664 17163
= 17164 16683
spec 9255 3952 9256
refl 17162
law 17167
subst 17165 17161 17100 17166 17168
+ 142 16683
+ 16664 143
= 17170 17171
spec 9874 16648 9875
spec 17172 3952 17173
subst 17160 17162 17101 17169 17174
refl 17156
law 17176
subst 17159 17155 17101 17175 17177
spec 9874 1 9875
spec 4232 16767 17179
subst 17154 17156 17102 17178 17180
refl 17150
law 17182
subst 17153 17149 17102 17181 17183
+ 16992 1
+ 11521 143
= 17185 17186
+ 11584 5
+ 17188 1
= 17189 17123
all 17190
spec 23 10077 2550
spec 17191 127 17192
spec 17187 16768 17193
subst 17099 17150 17103 17184 17194
subst 17099 17103 17047 17148 17195
refl 17095
law 17197
subst 17098 17094 17047 17196 17198
+ 16993 1
+ 16665 17185
= 17200 17201
spec 16707 16650 16708
spec 17202 16768 17203
subst 17044 17095 17048 17199 17204
subst 17044 17048 16999 17093 17205
refl 17040
law 17207
subst 17043 17039 16999 17206 17208
+ 16994 1
+ 17 17200
= 17210 17211
spec 16718 16651 16719
spec 17212 16768 17213
subst 16996 17040 17000 17209 17214
subst 16996 17000 16655 17038 17215
+ 16652 16392
+ 16994 16640
= 17218 17210
= 16640 1
* 16761 1
* 16764 5
= 17222 1
* 16760 1
+ 55 17224
* 16763 5
+ 372 17226
= 17227 1
+ 1 17224
+ 5 17226
= 17230 8
= 17226 1
+ 7206 1428
* 6991 5
+ 17234 3805
= 17235 1
+ 16648 1428
+ 16664 3805
= 17238 16683
refl 17237
law 17240
subst 17239 1428 3952 5117 17241
= 17235 12625
= 17234 1
* 142 3952
* 255 2660
= 17246 1
* 7179 255
* 10077 1
* 5 1428
= 17249 17250
spec 85 142 7276
spec 17251 255 17252
* 1461 255
* 1426 597
= 17255 5114
refl 17254
law 17257
subst 17256 1461 7179 10176 17258
= 1 17255
spec 7375 1 7376
spec 7191 255 17261
subst 17260 17254 17245 17262 17258
subst 17247 17254 17248 17259 17263
subst 17247 17248 16648 17253 17264
* 255 3805
= 17266 1428
refl 7207
law 17268
subst 17267 1428 3952 5117 17269
* 6991 1
* 255 5113
= 17271 17272
spec 7375 255 7376
spec 17273 1 17274
subst 17244 7207 17245 17270 17275
subst 17244 17245 16648 17265 17276
refl 17233
law 17278
subst 17243 7206 16648 17277 17279
subst 17236 17237 16767 17242 17280
* 16763 1
+ 17271 5113
= 17282 17283
* 16917 1
* 16701 1
+ 17286 59
= 17285 17287
all 17288
spec 80 6925 2550
spec 17289 255 17290
spec 17284 1 17291
subst 17232 17233 16767 17281 17292
refl 17229
law 17294
subst 17231 17224 16767 17293 17295
+ 1 17226
= 17227 17297
spec 56 1 2550
refl 17225
law 17300
subst 17298 55 1 17299 17301
subst 17228 17229 16768 17296 17302
* 16764 1
+ 55 17282
= 17304 17305
spec 3554 16760 3555
spec 17306 1 17307
subst 17223 17225 16768 17303 17308
= 16640 64
subst 17310 13969 16761 16976 16643
subst 17220 17221 16768 17309 17311
refl 17217
law 17313
subst 17219 16392 16768 17312 17314
+ 1 16640
= 16646 17316
= 16637 1
= 16637 8479
= 16636 1
= 16636 70
refl 16630
law 17322
subst 17321 13969 16761 16976 17323
subst 17320 16794 16659 16839 17324
refl 16631
law 17326
subst 17319 16630 16659 17325 17327
subst 17318 16686 16652 16722 17328
+ 16631 16392
refl 17330
law 17331
subst 17317 16631 16652 17329 17332
subst 16647 17217 16991 17315 17333
subst 16647 16991 16655 17216 17334
subst 16647 16655 16624 16990 17335
subst 16639 16392 17 16645 17336
subst 16629 16631 597 16635 17337
mp 16625 16626 17338
intro 17339
mp 16622 2550 17340
intro 17341
gen 17342
mp 16617 2550 17343
intro 17344
dne 17345
mp 16614 2550 17346
intro 17347
gen 17348
mp 347 16609 17349
intro 17350
dne 17351
mp 1044 16603 17352
intro 17353
intro 17354
intro 17355
gen 17356
gen 17357
gen 17358
gen 17359
gen 17360
mp 1054 16596 17361
intro 17362
* 1154 1865
+ 127 17364
= 17365 1
* 1 6881
* 127 127
* 17 17368
* 1 17369
+ 17 2010
+ 5 17371
+ 17370 17372
+ 7259 17373
+ 17367 17374
+ 64 17375
* 5 1865
+ 17377 127
* 17378 253
+ 17379 17
= 1 17380
= 17380 1
+ 17370 17371
+ 7259 17383
+ 17367 17384
+ 64 17385
+ 17386 5
* 5 2005
* 142 142
* 127 17389
* 5 17390
+ 127 6885
+ 17391 17392
+ 7158 17393
+ 17388 17394
+ 7100 17395
+ 17396 17
= 17397 1
+ 17385 5
+ 64 17399
+ 17395 17
+ 7100 17401
+ 7100 1
= 17402 17403
= 17401 1
+ 17384 5
+ 17367 17406
+ 17394 17
+ 17388 17408
+ 17388 1
= 17409 17410
= 17408 1
+ 17383 5
+ 7259 17413
+ 17393 17
+ 7158 17415
+ 7158 1
= 17416 17417
= 17415 1
+ 17371 5
+ 17370 17420
+ 17392 17
+ 17391 17422
+ 17391 1
= 17423 17424
= 17422 1
+ 5 2010
+ 17 17427
+ 127 25
+ 17 128
= 17429 17430
spec 4233 5 4234
spec 17431 2010 17432
+ 2010 5
+ 17 17434
+ 6885 17
+ 127 17436
= 17437 128
+ 6885 1
+ 1 6885
= 17439 17440
spec 15 2010 2550
spec 17441 5 17442
refl 17435
law 17444
subst 17438 17434 17427 17443 17445
+ 17392 1
+ 127 17439
= 17447 17448
spec 4255 2010 4256
spec 17449 5 17450
subst 17426 17435 17428 17446 17451
subst 17426 17428 17372 17433 17452
refl 17421
law 17454
subst 17425 17420 17372 17453 17455
+ 17393 1
+ 17391 17447
= 17457 17458
* 255 255
* 142 17460
* 17 17461
+ 17462 5
+ 17463 1
+ 17462 8
= 17464 17465
all 17466
spec 23 17370 2550
spec 17467 17371 17468
spec 17459 5 17469
subst 17419 17421 17373 17456 17470
refl 17414
law 17472
subst 17418 17413 17373 17471 17473
+ 17394 1
+ 7158 17457
= 17475 17476
* 17 6925
+ 17478 5
+ 17479 1
+ 17478 8
= 17480 17481
all 17482
spec 23 7259 2550
spec 17483 17383 17484
spec 17477 5 17485
subst 17412 17414 17374 17474 17486
refl 17407
law 17488
subst 17411 17406 17374 17487 17489
+ 17395 1
+ 17388 17475
= 17491 17492
* 17 6839
+ 17494 5
+ 17495 1
+ 17494 8
= 17496 17497
all 17498
spec 23 17367 2550
spec 17499 17384 17500
spec 17493 5 17501
subst 17405 17407 17375 17490 17502
refl 17400
law 17504
subst 17404 17399 17375 17503 17505
+ 17396 1
+ 7100 17491
= 17507 17508
+ 17434 1
+ 2010 8
= 17510 17511
all 17512
spec 23 64 2550
spec 17513 17385 17514
spec 17509 5 17515
subst 17398 17400 17376 17506 17516
= 17380 42
= 17379 1
+ 7259 17
+ 64 17520
* 17521 3530
+ 7158 127
+ 7100 17523
* 17524 9168
= 17525 1
+ 64 17367
+ 17527 17384
+ 7100 17388
+ 17529 1
+ 7100 17410
= 17530 17531
spec 17513 17367 17514
spec 17532 17384 17533
* 64 3530
* 17520 3530
+ 17535 17536
* 7100 9168
* 17523 9168
+ 17538 17539
= 17540 1
+ 17527 17536
+ 17529 17539
= 17543 17530
= 17539 1
+ 7259 17370
+ 17546 17371
+ 7158 17391
+ 17548 1
+ 7158 17424
= 17549 17550
spec 17483 17370 17484
spec 17551 17371 17552
* 7259 3530
* 17 3530
+ 17554 17555
* 7158 9168
* 127 9168
+ 17557 17558
= 17559 1
+ 17546 17555
+ 17548 17558
= 17562 17549
= 17558 1
+ 5800 2010
+ 5374 6885
= 17566 17440
refl 17565
law 17568
subst 17567 5800 17 6148 17569
* 127 371
+ 5374 877
= 17571 17572
* 142 8
+ 1459 1461
= 17574 17575
all 17576
spec 74 17 2550
spec 17577 51 17578
spec 17573 127 17579
subst 17564 17565 17371 17570 17580
refl 17561
law 17582
subst 17563 17555 17371 17581 17583
+ 1 17558
= 17559 17585
= 17557 1
* 7259 51
* 7259 127
+ 17588 17589
* 7158 51
* 7158 142
+ 17591 17592
= 17593 1
+ 7259 17589
+ 7158 17592
= 17596 17417
= 17592 1
* 2010 127
* 1 17599
* 6885 142
* 5 17601
= 17602 59
spec 7328 127 7329
refl 17600
law 17605
subst 17603 17599 17369 17604 17606
* 7158 1
* 5 7326
= 17608 17609
spec 85 2010 7276
spec 17610 127 17611
subst 17598 17600 17370 17607 17612
refl 17595
law 17614
subst 17597 17589 17370 17613 17615
+ 1 17592
= 17593 17617
spec 53 7259 2550
refl 17590
law 17620
subst 17618 17588 7259 17619 17621
subst 17594 17595 17546 17616 17622
* 7158 371
+ 17591 17608
= 17624 17625
* 17478 8
* 17478 5
* 17478 1
+ 17628 17629
= 17627 17630
all 17631
spec 74 7259 2550
spec 17632 51 17633
spec 17626 127 17634
subst 17587 17590 17546 17623 17635
refl 17556
law 17637
subst 17586 17554 17546 17636 17638
subst 17560 17561 17547 17584 17639
* 17523 1
+ 17608 877
= 17641 17642
* 17479 1
+ 17629 59
= 17644 17645
all 17646
spec 80 7259 2550
spec 17647 17 17648
spec 17643 3530 17649
subst 17545 17556 17547 17640 17650
subst 17545 17547 17384 17553 17651
refl 17542
law 17653
subst 17544 17536 17384 17652 17654
+ 1 17539
= 17540 17656
= 17538 1
* 64 51
* 64 127
+ 17659 17660
* 7100 51
* 7100 142
+ 17662 17663
= 17664 1
+ 64 17660
+ 7100 17663
= 17667 17403
* 7100 1
* 5 70
= 17669 17670
spec 85 5 7276
spec 17671 127 17672
refl 17666
law 17674
subst 17668 17660 17367 17673 17675
+ 1 17663
= 17664 17677
spec 53 64 2550
refl 17661
law 17680
subst 17678 17659 64 17679 17681
subst 17665 17666 17527 17676 17682
* 7100 371
+ 17662 17669
= 17684 17685
* 2010 8
* 2010 5
+ 17688 7298
= 17687 17689
all 17690
spec 74 64 2550
spec 17691 51 17692
spec 17686 127 17693
subst 17658 17661 17527 17683 17694
refl 17537
law 17696
subst 17657 17535 17527 17695 17697
subst 17541 17542 17528 17655 17698
* 17524 1
+ 17669 17641
= 17700 17701
* 17434 1
+ 7298 59
= 17703 17704
all 17705
spec 80 64 2550
spec 17706 17520 17707
spec 17702 3530 17708
subst 17526 17537 17528 17699 17709
subst 17526 17528 17386 17534 17710
* 17521 276
* 17524 253
= 17713 17700
refl 17712
law 17715
subst 17714 276 3530 9958 17716
* 1 253
= 17379 17718
= 17378 1
+ 64 7259
+ 17721 17
+ 7100 7158
+ 17723 1
+ 7100 17417
= 17724 17725
spec 17513 7259 17514
spec 17726 17 17727
= 17378 3564
= 17377 1
* 1 17427
* 5 25
+ 7100 59
= 17732 17733
spec 73 5 16857
spec 17734 2010 17735
= 17377 59
= 1865 1
= 1865 42
refl 1023
law 17740
subst 17739 933 2010 7268 17741
subst 17738 17434 17427 17443 17742
refl 1026
law 17744
subst 17737 1023 17427 17743 17745
subst 17730 17731 17721 17736 17746
refl 1027
law 17748
subst 17729 1026 17721 17747 17749
subst 17720 17722 17521 17728 17750
refl 1028
law 17752
subst 17719 1027 17521 17751 17753
subst 17519 17712 17522 17717 17754
subst 17519 17522 17386 17711 17755
refl 1029
law 17757
subst 17518 1028 17386 17756 17758
subst 17382 17387 17376 17517 17759
subst 17381 1029 17376 17760 17758
+ 17370 17427
+ 7259 17762
+ 17367 17763
+ 64 17764
+ 17 17765
+ 17 6885
+ 17391 17767
+ 7158 17768
+ 17388 17769
+ 7100 17770
+ 127 17771
= 17772 1
+ 17 17764
+ 64 17774
+ 127 17770
+ 7100 17776
= 17777 17403
= 17776 1
+ 17 17763
+ 17367 17780
+ 127 17769
+ 17388 17782
= 17783 17410
= 17782 1
+ 17 17762
+ 7259 17786
+ 127 17768
+ 7158 17788
= 17789 17417
= 17788 1
+ 17370 17428
+ 127 17767
+ 17391 17793
= 17794 17424
refl 17792
law 17796
subst 17795 17428 17372 17433 17797
+ 127 17424
+ 17391 128
= 17799 17800
spec 4233 17370 4234
spec 17801 17427 17802
subst 17791 17792 17373 17798 17803
refl 17787
law 17805
subst 17790 17786 17373 17804 17806
+ 127 17417
+ 7158 128
= 17808 17809
spec 4233 7259 4234
spec 17810 17762 17811
subst 17785 17787 17374 17807 17812
refl 17781
law 17814
subst 17784 17780 17374 17813 17815
+ 127 17410
+ 17388 128
= 17817 17818
spec 4233 17367 4234
spec 17819 17763 17820
subst 17779 17781 17375 17816 17821
refl 17775
law 17823
subst 17778 17774 17375 17822 17824
+ 127 17403
+ 7100 128
= 17826 17827
spec 4233 64 4234
spec 17828 17764 17829
subst 17773 17775 17376 17825 17830
= 17365 128
= 17364 1
+ 1 6787
+ 51 17834
* 17835 17427
+ 5 6882
+ 51 17837
* 17838 17767
= 17839 1
+ 17367 17546
+ 64 17841
+ 17427 17842
+ 17388 17548
+ 7100 17844
+ 17767 17845
= 17846 1
+ 17370 2010
+ 7259 17848
+ 17367 17849
+ 64 17850
+ 5 17851
+ 17391 6885
+ 7158 17853
+ 17388 17854
+ 7100 17855
+ 17 17856
= 17857 1
+ 5 17850
+ 64 17859
+ 17 17855
+ 7100 17861
= 17862 17403
= 17861 1
+ 5 17849
+ 17367 17865
+ 17 17854
+ 17388 17867
= 17868 17410
= 17867 1
+ 5 17848
+ 7259 17871
+ 17 17853
+ 7158 17873
= 17874 17417
+ 17 17424
+ 17391 25
= 17876 17877
spec 17020 17370 17021
spec 17878 2010 17879
refl 17872
law 17881
subst 17875 17871 17762 17880 17882
+ 17 17417
+ 7158 25
= 17884 17885
spec 17020 7259 17021
spec 17886 17848 17887
subst 17870 17872 17763 17883 17888
refl 17866
law 17890
subst 17869 17865 17763 17889 17891
+ 17 17410
+ 17388 25
= 17893 17894
spec 17020 17367 17021
spec 17895 17849 17896
subst 17864 17866 17764 17892 17897
refl 17860
law 17899
subst 17863 17859 17764 17898 17900
+ 17 17403
+ 7100 25
= 17902 17903
spec 17020 64 17021
spec 17904 17850 17905
subst 17858 17860 17765 17901 17906
+ 2010 17842
+ 5 17908
+ 6885 17845
+ 17 17910
= 17911 25
= 17910 1
+ 2010 17841
+ 64 17914
+ 6885 17844
+ 7100 17916
= 17917 17403
= 17916 1
+ 2010 17546
+ 17367 17920
+ 6885 17548
+ 17388 17922
= 17923 17410
= 17922 1
+ 2010 17370
+ 7259 17926
+ 6885 17391
+ 7158 17928
= 17929 17417
spec 17441 17370 17442
refl 17927
law 17932
subst 17930 17926 17848 17931 17933
+ 6885 17417
+ 7158 17439
= 17935 17936
+ 6925 8
+ 6925 1
+ 5 17939
= 17938 17940
all 17941
spec 34 2010 2550
spec 17942 7259 17943
spec 17937 17370 17944
subst 17925 17927 17849 17934 17945
refl 17921
law 17947
subst 17924 17920 17849 17946 17948
+ 6885 17410
+ 17388 17439
= 17950 17951
spec 17942 17367 17943
spec 17952 17546 17953
subst 17919 17921 17850 17949 17954
refl 17915
law 17956
subst 17918 17914 17850 17955 17957
+ 6885 17403
+ 7100 17439
= 17959 17960
spec 17942 64 17943
spec 17961 17841 17962
subst 17913 17915 17851 17958 17963
refl 17909
law 17965
subst 17912 17908 17851 17964 17966
+ 17767 1
+ 17 17439
= 17968 17969
spec 16718 2010 16719
spec 17970 17842 17971
subst 17847 17909 17852 17967 17972
subst 17847 17852 17765 17907 17973
* 51 17427
* 17834 17427
+ 17975 17976
* 51 17767
* 17837 17767
+ 17978 17979
= 17980 1
+ 17427 17976
+ 17767 17979
= 17983 17968
= 17979 1
+ 17367 17370
+ 17721 17986
+ 17388 17391
+ 17723 17988
= 17989 1
+ 7259 17986
+ 64 17991
+ 7158 17988
+ 7100 17993
= 17994 17403
+ 7158 17410
+ 17388 17417
= 17996 17997
+ 17478 1
+ 5 17999
= 17481 18000
all 18001
spec 34 7259 2550
spec 18002 17367 18003
spec 17998 17370 18004
refl 17992
law 18006
subst 17995 17991 17841 18005 18007
spec 17726 17986 17727
subst 17990 17992 17842 18008 18009
* 6787 17427
+ 17731 18011
* 5 17767
* 6882 17767
+ 18013 18014
= 18015 1
+ 17721 18011
+ 17723 18014
= 18018 17724
= 18014 1
* 6787 5
* 6787 2010
+ 18021 18022
* 6882 17
* 6882 6885
+ 18024 18025
= 18026 1
+ 17367 18022
+ 17388 18025
= 18029 17410
= 18025 1
* 127 2010
* 1 18032
* 142 6885
* 5 18034
= 18035 59
= 18034 1
* 933 127
* 1864 142
= 18039 7179
refl 18038
law 18041
subst 18040 933 2010 7268 18042
= 1 18039
* 142 877
= 7246 18045
spec 7192 17 7193
spec 18046 127 18047
subst 18044 18038 18032 18048 18042
subst 18037 18038 17599 18043 18049
subst 18037 17599 17369 17604 18050
refl 18033
law 18052
subst 18036 18032 17369 18051 18053
spec 7275 2010 7277
subst 18031 18033 17370 18054 18055
refl 18028
law 18057
subst 18030 18022 17370 18056 18058
+ 1 18025
= 18026 18060
= 18024 1
* 1 163
* 5 161
= 18064 59
refl 18063
law 18066
subst 18065 163 6881 7182 18067
spec 7275 5 7277
subst 18062 18063 17367 18068 18069
refl 18023
law 18071
subst 18061 18021 17367 18070 18072
subst 18027 18028 17986 18059 18073
* 6882 25
+ 18024 7273
= 18075 18076
* 2000 8
* 2000 5
* 2000 1
+ 18079 18080
= 18078 18081
all 18082
spec 74 6787 2550
spec 18083 5 18084
spec 18077 2010 18085
subst 18020 18023 17986 18074 18086
refl 18017
law 18088
subst 18019 18011 17986 18087 18089
+ 1 18014
= 18015 18091
refl 18012
law 18093
subst 18092 17731 17721 17736 18094
subst 18016 18017 17987 18090 18095
* 17837 1
+ 59 7273
= 18097 18098
spec 79 6787 16883
spec 18099 17427 18100
subst 17985 18012 17987 18096 18101
subst 17985 17987 17842 18010 18102
refl 17982
law 18104
subst 17984 17976 17842 18103 18105
+ 1 17979
= 17980 18107
= 17978 1
* 51 2010
+ 372 18110
* 51 6885
+ 13025 18112
= 18113 1
+ 5 18110
+ 17 18112
= 18116 25
spec 56 2010 2550
refl 18115
law 18119
subst 18117 18110 2010 18118 18120
+ 1 18112
= 18113 18122
spec 56 5 2550
refl 18111
law 18125
subst 18123 372 5 18124 18126
subst 18114 18115 17427 18121 18127
* 51 25
+ 13025 55
= 18129 18130
* 51 8
+ 372 55
= 18132 18133
all 18134
spec 74 51 2550
spec 18135 5 18136
spec 18131 2010 18137
subst 18109 18111 17427 18128 18138
refl 17977
law 18140
subst 18108 17975 17427 18139 18141
subst 17981 17982 17843 18106 18142
* 17838 1
+ 55 18097
= 18144 18145
spec 3554 17834 3555
spec 18146 17427 18147
subst 17840 17977 17843 18143 18148
subst 17840 17843 17765 17974 18149
* 17835 1023
* 17838 1865
= 18152 18144
refl 18151
law 18154
subst 18153 1023 17427 17743 18155
* 1 1865
= 17364 18157
= 1154 1
+ 17834 51
+ 17837 51
= 18161 1
+ 51 6787
+ 1 18163
+ 5 371
= 18165 4291
spec 34 1 2550
spec 33 51 18167
spec 18166 6787 18168
+ 6787 51
+ 1 18170
+ 6882 51
+ 5 18172
= 18173 8
+ 6882 1
+ 1 6882
= 18175 18176
spec 15 6787 2550
spec 18177 51 18178
refl 18171
law 18180
subst 18174 18170 18163 18179 18181
+ 17837 1
+ 5 18175
= 18183 18184
spec 22 6787 16754
spec 18185 51 18186
subst 18162 18171 18164 18182 18187
subst 18162 18164 17835 18169 18188
s 17834
= 1 18161
+ 17834 0
s 18192
+ 17837 0
s 18194
= 18195 208
add0 17834
law 18197
refl 18193
law 18199
subst 18196 18192 17834 18198 18200
addS 17834 0
law 18202
subst 18162 18193 18190 18201 18203
refl 18160
law 18205
subst 18191 18160 18190 18204 18206
= 1154 208
= 261 1
* 9168 5
= 18210 1
+ 372 1459
= 18212 1
+ 1 877
+ 5 1459
= 18215 8
refl 18214
law 18217
subst 18216 877 6787 7282 18218
+ 1 1459
= 18212 18220
refl 3548
law 18222
subst 18221 55 1 17299 18223
subst 18213 18214 17834 18219 18224
* 9168 1
+ 55 1461
= 18226 18227
spec 3554 127 3555
spec 18228 1 18229
subst 18211 3548 17834 18225 18230
= 261 64
refl 281
law 18233
subst 18232 276 3530 9958 18234
subst 18209 3547 17834 18231 18235
refl 1022
law 18237
subst 18208 281 17834 18236 18238
subst 18159 18190 18160 18207 18239
subst 18159 18160 17835 18189 18240
refl 1024
law 18242
subst 18158 1022 17835 18241 18243
subst 17833 18151 17836 18156 18244
subst 17833 17836 17765 18150 18245
refl 1025
law 18247
subst 17832 1024 17765 18246 18248
subst 17366 17766 17376 17831 18249
subst 17366 17376 1029 17761 18250
gen 18251
gen 18252
gen 18253
gen 18254
mp 1034 17363 18255
intro 18256
imp 1003 16183
all 18258
imp 18259 89
all 18260
imp 18261 89
imp 219 18262
all 18263
spec 18263 1 2550
spec 107 1 2550
mp 107 18265 18266
intro 18267
imp 293 16183
all 18269
imp 18270 89
all 18271
imp 18272 89
imp 249 18273
imp 18263 18274
all 18275
= 7 0
imp 18277 89
all 18278
imp 18279 89
imp 18280 1012
all 18281
imp 18282 89
all 18283
imp 18284 89
imp 112 18285
ind 18263
s 8373
* 18288 1
* 309 0
s 18290
= 18289 18291
imp 18292 89
all 18293
imp 18294 89
imp 18280 18295
all 18296
spec 18283 0 2550
spec 196 1 2550
imp 112 201
imp 15469 18300
spec 7535 0 7536
spec 18301 1 18302
mp 18280 18303 2550
mp 112 18304 6524
mp 195 18299 18305
intro 18306
dne 18307
intro 18308
gen 18309
mp 18297 18298 18310
intro 18311
intro 18312
mp 18286 18287 18313
spec 16126 5 16127
mp 117 18315 16129
mp 249 18316 2550
mp 219 2550 18317
* 15606 17
s 18319
= 16193 18320
imp 18321 89
all 18322
imp 18323 89
imp 7516 18324
all 18325
imp 18326 89
all 18327
imp 18328 89
* 964 5
= 18330 16393
imp 18331 89
all 18332
imp 18333 89
imp 18334 89
all 18335
* 1078 5
= 18337 16405
imp 18338 89
all 18339
imp 18340 89
imp 18341 89
all 18342
imp 18343 89
imp 1832 18344
imp 16339 18345
imp 15604 18346
imp 7578 18347
imp 8364 2674
imp 868 18349
all 18350
* 1173 5
s 16431
= 18352 18353
imp 18354 89
all 18355
imp 18356 89
imp 18357 89
all 18358
imp 18359 89
imp 249 18360
imp 7503 18361
imp 18351 18362
imp 7598 18363
all 18364
imp 948 2906
imp 868 18366
all 18367
* 1205 5
* 13224 1
s 18370
= 18369 18371
imp 18372 89
all 18373
imp 18374 89
imp 18375 89
all 18376
imp 18377 89
imp 249 18378
imp 959 18379
imp 18368 18380
imp 7627 18381
all 18382
all 18383
spec 980 127 2550
spec 18384 17 18385
spec 18365 17 18386
spec 18348 5 18387
mp 944 18388 2550
mp 955 18389 2550
spec 107 17 2550
mp 7409 18390 18391
mp 1226 18392 2550
* 16536 17
s 18394
= 16564 18395
imp 18396 89
all 18397
imp 18398 89
imp 8823 18399
all 18400
imp 18401 89
all 18402
imp 18403 89
= 7 598
imp 18405 89
all 18406
imp 18407 89
* 15877 1
* 15908 17
s 18410
= 18409 18411
imp 18412 89
all 18413
imp 18414 89
imp 18408 18415
all 18416
imp 18417 89
all 18418
imp 18419 89
* 142 18395
+ 18421 17
* 16536 18422
s 18423
= 16564 18424
imp 18425 89
all 18426
imp 18427 89
imp 8823 18428
all 18429
* 17 16393
+ 18431 1
spec 18418 18432 2550
* 1205 1
= 18434 5
imp 18435 89
all 18436
imp 18437 89
s 16640
* 16247 18439
* 127 18439
+ 18441 5
* 15606 18442
s 18443
= 1 18424
* 16536 1
s 18446
* 142 18447
+ 18448 1
* 16536 18449
s 18450
* 16538 18447
= 18451 18452
* 15908 1
s 18454
* 5 18455
+ 18456 1
* 15908 18457
s 18458
* 15908 5
s 18460
* 18461 18455
= 18459 18462
all 18463
spec 991 15606 2550
spec 18464 127 18465
spec 18453 5 18466
refl 18444
law 18468
subst 18445 18444 18440 18467 18469
imp 7753 89
* 16538 18395
= 16564 18472
imp 18473 89
all 18474
imp 18475 89
* 15908 255
s 18477
= 18434 18478
imp 18479 89
all 18480
imp 18481 89
* 18478 5
= 18434 18483
imp 18484 89
all 18485
imp 18486 89
imp 18482 18487
= 16488 17
imp 18489 89
all 18490
imp 18491 89
= 16488 69
imp 18493 89
all 18494
imp 18495 89
imp 18492 18496
all 18497
* 208 597
s 18499
spec 888 18500 2550
spec 18498 16247 18501
spec 18488 18439 18502
= 18409 18478
imp 18504 89
all 18505
imp 18506 89
imp 7891 18507
spec 18508 1 2550
spec 225 1 2550
spec 224 142 18510
spec 890 142 7517
mp 8823 18512 2550
mp 15007 18511 18513
mp 18471 18514 2550
mp 1873 18509 18515
mp 16568 18503 18516
mp 18476 2550 18517
intro 18518
* 15908 127
s 18520
* 18478 18521
= 18409 18522
imp 18523 89
all 18524
imp 18525 89
subst 5714 1 142 2550 5718
* 598 685
s 18528
* 18529 1
= 18530 5
imp 18531 89
all 18532
imp 18533 89
* 18439 16247
= 1 18472
* 16538 1
* 1 16538
= 18537 18538
spec 66 16247 2550
spec 18539 18439 18540
refl 18440
law 18542
subst 18536 18440 18535 18541 18543
* 13176 1
= 18545 18395
imp 18546 89
all 18547
imp 18548 89
= 18530 18521
imp 18550 89
all 18551
imp 18552 89
* 18521 5
= 18530 18554
imp 18555 89
all 18556
imp 18557 89
imp 18553 18558
* 546 588
s 18560
* 18561 1
= 18562 17
imp 18563 89
all 18564
imp 18565 89
= 18562 69
imp 18567 89
all 18568
imp 18569 89
imp 18566 18570
all 18571
spec 888 13121 2550
spec 18572 18439 18573
spec 18559 16247 18574
* 13121 17
= 18576 18439
spec 18547 17 2550
mp 18577 18578 2550
intro 18579
mp 18549 18575 18580
subst 18534 18535 18440 18544 18581
subst 18526 142 1 18527 18582
mp 18476 2550 18583
intro 18584
mp 18471 18519 18585
intro 18586
dne 18587
subst 18438 18440 18444 18470 18588
intro 18589
gen 18590
mp 18430 18433 18591
intro 18592
mp 18420 2550 18593
intro 18594
gen 18595
mp 18333 2550 18596
intro 18597
dne 18598
mp 18404 2550 18599
intro 18600
gen 18601
mp 18336 18393 18602
intro 18603
dne 18604
mp 18329 2550 18605
intro 18606
gen 18607
mp 18261 18318 18608
intro 18609
dne 18610
intro 18611
intro 18612
gen 18613
mp 18276 18314 18614
mp 18264 18268 18615
intro 18616
intro 18617
gen 18618
gen 18619
mp 1021 18257 18620
intro 18621
s 163
* 17 18623
+ 18624 5
* 127 18625
s 18626
= 18627 1
* 17 17
* 5 18629
* 1 18630
+ 6784 7100
+ 18631 18632
+ 51 18633
s 933
* 18635 18623
= 1 18636
= 18636 1
+ 51 7100
+ 51 6784
* 18639 18640
+ 51 2010
+ 51 6881
* 18642 18643
= 18644 1
+ 18631 7100
+ 18640 18646
* 5 17369
+ 18648 2010
+ 18643 18649
= 18650 1
+ 6784 18646
+ 51 18652
+ 6881 18649
+ 51 18654
= 18655 371
+ 18648 1
+ 6881 18657
+ 6881 1
+ 18648 18659
= 18658 18660
+ 2005 8
+ 2005 1
+ 5 18663
= 18662 18664
all 18665
spec 34 6784 2550
spec 18666 18631 18667
spec 18661 7100 18668
refl 18653
law 18670
subst 18656 18652 18633 18669 18671
+ 18643 1
+ 51 18659
= 18673 18674
spec 4293 6784 4294
spec 18675 18646 18676
subst 18651 18653 18634 18672 18677
* 51 18640
* 7100 18640
+ 18679 18680
* 51 18643
* 2010 18643
+ 18682 18683
= 18684 1
+ 18640 18680
+ 18643 18683
= 18687 18673
= 18683 1
+ 7100 18631
+ 2010 1
+ 1 2010
= 18691 18692
spec 15 7100 2550
spec 18693 18631 18694
* 7100 6784
+ 17662 18696
* 2010 51
* 2010 6881
+ 18698 18699
= 18700 1
+ 7100 18696
+ 2010 18699
= 18703 18691
= 18699 1
* 1 18629
* 5 18706
* 5 17368
* 17 18708
= 18709 1
* 64 18629
spec 17671 18629 17672
* 59 18629
* 69 17368
* 1 17368
= 18714 18715
= 70 6784
spec 66 5 2550
spec 18717 1 18718
refl 18713
law 18720
subst 18716 59 64 18719 18721
= 1 18714
spec 7173 1 7174
spec 84 18629 18724
subst 18723 18713 18707 18725 18721
subst 18710 18713 18711 18722 18726
subst 18710 18711 18631 18712 18727
* 17 6784
* 5 18729
* 127 6881
* 17 18731
= 18732 70
= 18731 1
* 6784 17
spec 7305 17 7306
* 70 17
* 163 127
= 18738 6787
refl 18737
law 18740
subst 18739 70 6784 6790 18741
= 1 18738
spec 7172 17 7316
subst 18743 18737 18729 18744 18741
subst 18734 18737 18735 18742 18745
subst 18734 18735 18706 18736 18746
refl 18730
law 18748
subst 18733 18729 18706 18747 18749
spec 11657 6784 11658
subst 18705 18730 18707 18750 18751
subst 18705 18707 18631 18728 18752
refl 18702
law 18754
subst 18704 18696 18631 18753 18755
+ 1 18699
= 18700 18757
spec 53 7100 2550
refl 18697
law 18760
subst 18758 17662 7100 18759 18761
subst 18701 18702 18690 18756 18762
* 2010 371
+ 18698 7298
= 18764 18765
* 6885 8
+ 7160 7326
= 18767 18768
all 18769
spec 74 7100 2550
spec 18770 51 18771
spec 18766 6784 18772
subst 18689 18697 18690 18763 18773
subst 18689 18690 18646 18695 18774
refl 18686
law 18776
subst 18688 18680 18646 18775 18777
+ 1 18683
= 18684 18779
= 18682 1
* 51 51
* 51 6784
+ 18782 18783
* 51 6881
+ 18782 18785
= 18786 1
+ 51 18783
+ 51 18785
= 18789 371
spec 56 6784 2550
refl 18788
law 18792
subst 18790 18783 6784 18791 18793
+ 1 18785
= 18786 18795
spec 56 51 2550
refl 18784
law 18798
subst 18796 18782 51 18797 18799
subst 18787 18788 18640 18794 18800
* 51 371
+ 18782 55
= 18802 18803
spec 18135 51 18136
spec 18804 6784 18805
subst 18781 18784 18640 18801 18806
refl 18681
law 18808
subst 18780 18679 18640 18807 18809
subst 18685 18686 18647 18778 18810
* 18642 1
+ 55 7298
= 18812 18813
spec 3554 7100 3555
spec 18814 18640 18815
subst 18645 18681 18647 18811 18816
subst 18645 18647 18634 18678 18817
* 18639 982
* 18642 18623
= 18820 18812
= 18623 1
+ 6784 51
+ 1 6881
= 18659 18824
spec 15 6784 2550
spec 18825 51 18826
s 6784
+ 6881 51
= 1 18829
= 18829 1
+ 6784 0
s 18832
+ 6881 0
s 18834
= 18835 208
add0 6784
law 18837
refl 18833
law 18839
subst 18836 18832 6784 18838 18840
addS 6784 0
law 18842
subst 18831 18833 18828 18841 18843
refl 18823
law 18845
subst 18830 18823 18828 18844 18846
= 18623 208
refl 982
law 18849
subst 18848 70 6784 6790 18850
subst 18822 18828 18823 18847 18851
subst 18822 18823 18640 18827 18852
refl 18819
law 18854
subst 18821 982 18640 18853 18855
* 1 18623
= 18636 18857
= 18635 1
+ 7100 51
spec 18693 51 18694
s 7100
+ 2010 51
= 1 18863
= 18863 1
+ 7100 0
s 18866
+ 2010 0
s 18868
= 18869 208
add0 7100
law 18871
refl 18867
law 18873
subst 18870 18866 7100 18872 18874
addS 7100 0
law 18876
subst 18865 18867 18862 18875 18877
refl 18860
law 18879
subst 18864 18860 18862 18878 18880
= 18635 208
refl 987
law 18883
subst 18882 69 7100 11663 18884
subst 18859 18862 18860 18881 18885
subst 18859 18860 18639 18861 18886
refl 988
law 18888
subst 18858 987 18639 18887 18889
subst 18638 18819 18641 18856 18890
subst 18638 18641 18634 18818 18891
subst 18637 988 18634 18892 18889
+ 18633 51
+ 6881 2010
+ 18648 18895
+ 18896 51
= 18897 1
+ 51 18632
+ 18631 18899
+ 18648 371
+ 51 18657
= 18901 18902
* 17 17390
+ 18904 8
+ 18904 1
+ 5 18906
= 18905 18907
all 18908
spec 34 18631 2550
spec 18909 51 18910
spec 18903 18632 18911
+ 18632 51
+ 18631 18913
+ 18895 51
+ 18648 18915
= 18916 18657
= 18915 1
+ 6784 18639
+ 6881 371
= 18920 18674
spec 18666 51 18667
spec 18921 7100 18922
+ 6784 18860
+ 6881 18863
= 18925 18659
refl 18924
law 18927
subst 18926 18860 18639 18861 18928
+ 18895 1
+ 6881 18691
= 18930 18931
+ 2005 5
+ 18933 1
= 18934 18662
all 18935
spec 23 6784 2550
spec 18936 7100 18937
spec 18932 51 18938
subst 18918 18924 18919 18929 18939
subst 18918 18919 18899 18923 18940
refl 18914
law 18942
subst 18917 18913 18899 18941 18943
+ 18896 1
+ 18648 18930
= 18945 18946
+ 18904 5
+ 18948 1
= 18949 18905
all 18950
spec 23 18631 2550
spec 18951 18632 18952
spec 18947 51 18953
subst 18898 18914 18900 18944 18954
subst 18898 18900 18634 18912 18955
s 18633
= 1 18897
+ 18633 0
s 18959
+ 18896 0
s 18961
= 18962 208
add0 18633
law 18964
refl 18960
law 18966
subst 18963 18959 18633 18965 18967
addS 18633 0
law 18969
subst 18898 18960 18957 18968 18970
refl 18894
law 18972
subst 18958 18894 18957 18971 18973
= 18627 208
= 18626 1
* 1 7100
+ 18977 5
+ 1 18978
* 17 18979
* 5 2010
+ 18981 17
+ 5 18982
* 127 18983
= 18984 1
* 17 18978
+ 70 18986
* 127 18982
+ 163 18988
= 18989 1
+ 6784 18986
+ 6881 18988
= 18992 18659
= 18988 1
* 17 18977
+ 18995 69
* 127 18981
+ 18997 933
= 18998 1
+ 18631 69
+ 18648 933
= 19001 18657
refl 19000
law 19003
subst 19002 69 7100 11663 19004
+ 1 933
= 18998 19006
= 18997 1
* 17 7100
* 1 19009
* 5 18032
= 19011 59
= 18032 1
* 7100 17
spec 11657 17 11658
* 69 17
= 18038 6787
refl 19016
law 19018
subst 19017 69 7100 11663 19019
= 1 18038
spec 11668 17 11669
subst 19021 19016 19009 19022 19019
subst 19013 19016 19014 19020 19023
subst 19013 19014 18630 19015 19024
refl 19010
law 19026
subst 19012 19009 18630 19025 19027
* 6784 7100
spec 7305 7100 7306
* 70 7100
* 163 2010
= 19032 7259
refl 19031
law 19034
subst 19033 70 6784 6790 19035
= 1 19032
spec 7172 7100 7316
subst 19037 19031 18995 19038 19035
subst 19008 19031 19029 19036 19039
subst 19008 19029 19010 19030 19040
subst 19008 19010 18631 19028 19041
refl 18996
law 19043
subst 19007 18995 18631 19042 19044
subst 18999 19000 18646 19005 19045
+ 18981 1
* 127 19047
+ 18997 877
= 19048 19049
spec 17577 18977 17578
spec 19050 5 19051
subst 18994 18996 18646 19046 19052
refl 18991
law 19054
subst 18993 18986 18646 19053 19055
+ 1 18988
= 18989 19057
refl 18987
law 19059
subst 19058 70 6784 6790 19060
subst 18990 18991 18652 19056 19061
spec 17577 1 17578
spec 16819 18978 19063
subst 18985 18987 18652 19062 19064
subst 18985 18652 18633 18669 19065
= 18626 877
= 18625 1
+ 18978 1
+ 18982 5
= 19070 1
+ 18977 13
+ 18981 8
+ 5 19047
= 19073 19074
* 17 6885
+ 19076 8
+ 19076 1
+ 5 19078
= 19077 19079
all 19080
spec 34 18977 2550
spec 19081 1 19082
spec 19075 5 19083
+ 18977 8
+ 18981 18
= 19086 19047
refl 19085
law 19088
subst 19087 8 13 12350 19089
+ 18982 1
+ 18981 25
= 19091 19092
+ 19076 5
+ 19094 1
= 19095 19077
all 19096
spec 23 18977 2550
spec 19097 5 19098
spec 19093 1 19099
subst 19071 19085 19072 19090 19100
subst 19071 19072 18979 19084 19101
= 18625 13
= 18624 1
* 5 18640
* 17 18643
= 19106 1
+ 5 18977
spec 7963 18977 7964
* 5 6784
+ 16804 19110
* 17 6881
+ 5800 19112
= 19113 1
+ 5 19110
+ 17 19112
= 19116 25
= 19112 1
* 64 17
spec 17671 17 17672
* 59 17
* 69 127
= 19122 6787
refl 19121
law 19124
subst 19123 59 64 18719 19125
= 1 19122
spec 84 17 18724
subst 19127 19121 19110 19128 19125
subst 19118 19121 19119 19126 19129
subst 19118 19119 18977 19120 19130
refl 19115
law 19132
subst 19117 19110 18977 19131 19133
+ 1 19112
= 19113 19135
refl 19111
law 19137
subst 19136 16804 5 16829 19138
subst 19114 19115 19108 19134 19139
spec 16836 6784 16837
subst 19107 19111 19108 19140 19141
subst 19107 19108 18978 19109 19142
= 18624 70
refl 983
law 19145
subst 19144 982 18640 18853 19146
subst 19104 19105 18978 19143 19147
refl 984
law 19149
subst 19103 983 18978 19148 19150
subst 19068 19069 18979 19102 19151
refl 985
law 19153
subst 19067 984 18979 19152 19154
subst 18976 18980 18633 19066 19155
refl 986
law 19157
subst 18975 985 18633 19156 19158
subst 18628 18957 18894 18974 19159
subst 18628 18894 18634 18956 19160
subst 18628 18634 988 18893 19161
gen 19162
gen 19163
gen 19164
mp 992 18622 19165
intro 19166
* 15291 5
* 13121 1
s 19169
= 19168 19170
imp 19171 89
all 19172
imp 19173 89
imp 19174 89
all 19175
imp 19176 89
= 58 255
imp 19178 89
all 19179
spec 15603 208 2550
spec 520 1 2550
mp 520 19181 19182
= 128 142
imp 19184 89
all 19185
imp 19186 89
spec 7524 127 7537
+ 208 5
= 19189 17
spec 1001 5 2550
+ 6 17
= 19192 1
+ 51 13
+ 183 5
= 1 19195
= 19195 1
+ 3528 5
= 19198 1
+ 51 18
= 19200 371
refl 4291
law 19202
subst 19201 8 13 12350 19203
+ 3528 1
+ 51 25
= 19205 19206
spec 4293 5 4294
spec 19207 1 19208
subst 19199 4291 19194 19204 19209
= 19195 13
= 183 1
+ 5 51
spec 7963 51 7964
= 1 3563
= 3563 1
s 5812
= 3572 208
refl 19217
law 19219
subst 19218 5812 5 5814 19220
addS 5 0
law 19222
subst 19216 19217 6 19221 19223
refl 19213
law 19225
subst 19215 19213 6 19224 19226
subst 19212 19213 3550 19214 19227
refl 7
law 19229
subst 19211 6 3550 19228 19230
subst 19197 4290 19194 19210 19231
subst 19196 7 19194 19232 19230
+ 371 5
spec 4293 1 4294
spec 4292 5 19235
= 19192 42
= 6 1
+ 1 51
spec 15 1 2550
spec 14 51 19240
= 1 19213
= 19213 1
+ 1 0
s 19244
= 19217 208
add0 1
law 19247
refl 19245
law 19249
subst 19246 19244 1 19248 19250
addS 1 0
law 19252
subst 19243 19245 208 19251 19253
refl 19239
law 19255
subst 19242 19239 208 19254 19256
subst 19238 19239 371 19241 19257
refl 19189
law 19259
subst 19237 208 371 19258 19260
subst 19193 19234 19194 19236 19261
subst 19193 19194 7 19233 19262
subst 19193 7 17 2550 19263
mp 19190 19191 19264
intro 19265
mp 1003 19188 19266
mp 19187 19267 2550
mp 1832 19183 19268
* 15749 5
s 18545
= 19270 19271
imp 19272 89
all 19273
imp 19274 89
imp 19275 89
all 19276
imp 19277 89
* 15291 1
* 15290 15290
* 15290 19280
s 19281
= 19279 19282
imp 19283 89
all 19284
= 371 15290
imp 19286 89
all 19287
imp 19288 89
spec 931 960 2550
= 371 261
imp 19291 89
all 19292
imp 19293 89
imp 868 19294
imp 8303 19295
spec 875 183 2550
spec 19296 255 19297
mp 8299 19298 16370
mp 7598 19299 2550
mp 19289 19290 19300
* 256 685
s 19302
* 19303 5
s 18530
= 19304 19305
imp 19306 89
all 19307
imp 19308 89
imp 19309 89
all 19310
imp 19311 89
* 253 17
* 253 15748
* 19313 19314
+ 19315 5
* 15749 19316
= 19317 19271
imp 19318 89
all 19319
imp 19320 89
* 276 15290
* 2563 19322
+ 19323 1
spec 19310 19324 2550
* 15291 19324
* 13121 19323
s 19327
= 19326 19328
spec 19319 19323 2550
= 19317 1
* 15291 19323
+ 19332 19279
* 15749 19315
+ 19334 19270
= 19335 1
+ 19332 19282
* 15748 15748
* 15748 19338
s 19339
+ 19334 19340
= 19341 1
* 1077 19323
s 19343
+ 19332 19344
* 13761 19315
s 19346
+ 19334 19347
= 19348 1
+ 15291 1077
* 19350 19323
s 19351
+ 15749 13761
* 19353 19315
s 19354
* 1 19315
s 19356
= 19355 19357
= 1 13176
= 13176 1
+ 276 183
* 19361 597
s 19362
+ 253 276
* 19364 545
s 19365
= 19366 1
+ 15290 1077
s 19368
= 1 19353
+ 15749 1
+ 15748 1
s 19372
= 19371 19373
spec 11 15290 2550
spec 19374 1077 19375
refl 19350
law 19377
subst 19370 19350 19369 19376 19378
= 19366 208
* 19364 1
+ 264 281
= 19381 19382
+ 256 5
* 19384 1
* 256 1
+ 19386 59
= 19385 19387
all 19388
spec 80 276 2550
spec 19389 183 19390
spec 19383 597 19391
refl 19363
law 19393
subst 19380 19362 19368 19392 19394
subst 19367 19369 19350 19379 19395
s 5090
= 13176 19397
+ 276 17
s 19399
= 1 19364
addS 276 17
law 19402
refl 19361
law 19404
subst 19401 19361 19400 19403 19405
= 256 208
+ 253 127
= 1 19408
refl 19399
law 19410
subst 19409 19399 142 2550 19411
refl 253
law 19413
subst 19407 142 19399 19412 19414
subst 9167 19400 19361 19406 19415
refl 13121
law 19417
subst 19398 253 19361 19416 19418
subst 19360 19363 19350 19396 19419
subst 19359 13121 19350 19420 19418
refl 19352
law 19422
subst 19358 19350 13121 19421 19423
+ 19332 19343
s 19425
+ 19334 19346
s 19427
= 19428 208
= 1 19354
* 19353 1
* 15749 1
* 13761 1
+ 19432 19433
= 19431 19434
+ 19303 5
* 19436 1
* 19303 1
+ 19438 59
= 19437 19439
all 19440
spec 80 15291 2550
spec 19441 1077 19442
spec 19435 19323 19443
refl 19351
law 19445
subst 19430 19351 19425 19444 19446
refl 19426
law 19448
subst 19429 19425 19351 19447 19449
addS 19332 19343
law 19451
subst 19349 19426 19352 19450 19452
subst 19349 19352 19328 19424 19453
+ 19334 208
= 19341 19455
= 1 19346
= 19346 1
* 183 2563
* 597 19322
* 19459 19460
* 545 19314
* 1 19462
= 19463 19339
* 276 19313
= 1 19465
= 19465 1
* 276 8385
* 276 17
* 253 19469
= 19470 264
refl 19468
law 19472
subst 19471 8385 597 2550 19473
+ 18981 6881
+ 7100 19475
+ 5 19476
= 1 19470
= 19470 1
+ 5 7100
* 3530 19480
* 9168 17371
= 19482 1
+ 19480 19475
+ 17371 1
+ 17 18691
= 19485 19486
spec 16718 7100 16719
spec 19487 19475 19488
* 51 19480
* 127 19480
+ 19490 19491
* 51 17371
* 142 17371
+ 19493 19494
= 19495 1
+ 19480 19491
+ 17371 19494
= 19498 19485
= 19494 1
+ 6881 18981
+ 1 2005
= 18663 19502
spec 15 6881 2550
spec 19503 18981 19504
* 127 7100
+ 163 19506
* 142 2010
+ 161 19508
= 19509 1
+ 6881 19506
+ 2005 19508
= 19512 18663
= 19508 1
* 5 933
* 17 1864
= 19516 70
refl 19515
law 19518
subst 19517 933 2010 7268 19519
* 6881 17
spec 7169 17 7175
* 163 17
* 161 127
= 19524 6787
refl 19523
law 19526
subst 19525 163 6881 7182 19527
= 1 19524
spec 7188 17 7194
subst 19529 19523 19506 19530 19527
subst 19514 19523 19521 19528 19531
subst 19514 19521 19515 19522 19532
subst 19514 19515 18981 19520 19533
refl 19511
law 19535
subst 19513 19506 18981 19534 19536
+ 1 19508
= 19509 19538
refl 19507
law 19540
subst 19539 163 6881 7182 19541
subst 19510 19511 19501 19537 19542
* 142 25
+ 161 1461
= 19544 19545
all 10183
spec 74 127 2550
spec 19547 5 19548
spec 19546 7100 19549
subst 19500 19507 19501 19543 19550
subst 19500 19501 19475 19505 19551
refl 19497
law 19553
subst 19499 19491 19475 19552 19554
+ 1 19494
= 19495 19556
= 19493 1
* 51 7100
+ 372 19559
+ 13025 18110
= 19561 1
+ 5 19559
+ 17 18110
= 19564 25
spec 56 7100 2550
refl 19563
law 19567
subst 19565 19559 7100 19566 19568
+ 1 18110
= 19561 19570
refl 19560
law 19572
subst 19571 372 5 18124 19573
subst 19562 19563 19480 19569 19574
spec 18131 7100 18137
subst 19558 19560 19480 19575 19576
refl 19492
law 19578
subst 19557 19490 19480 19577 19579
subst 19496 19497 19484 19555 19580
spec 18228 19480 18229
subst 19483 19492 19484 19581 19582
subst 19483 19484 19477 19489 19583
* 3530 8385
* 9168 19469
= 19586 18226
= 19469 1
* 3528 5
* 3530 17
= 19590 1
+ 372 69
+ 13025 933
= 19593 1
+ 5 69
+ 17 933
= 19596 25
refl 19595
law 19598
subst 19597 69 7100 11663 19599
= 19593 19006
refl 19592
law 19602
subst 19601 372 5 18124 19603
subst 19594 19595 19480 19600 19604
spec 3549 5 3556
subst 19591 19592 19480 19605 19606
= 19469 6784
refl 8385
law 19609
subst 19608 183 3528 3587 19610
subst 19588 19589 19480 19607 19611
refl 19585
law 19613
subst 19587 8385 19480 19612 19614
* 1 19469
= 19470 19616
subst 19617 276 3530 9958 19473
subst 19479 19585 19481 19615 19618
subst 19479 19481 19477 19584 19619
subst 19478 19468 19477 19620 19473
+ 5 6881
* 3528 19622
+ 17 2005
* 3530 19624
= 19625 1
+ 7100 18981
+ 19622 19627
+ 2010 19076
+ 19624 19629
= 19630 1
+ 6881 19627
+ 5 19632
+ 2005 19629
+ 17 19634
= 19635 25
= 19634 1
+ 7100 19501
+ 2005 19076
+ 2010 19639
= 19640 18691
refl 19638
law 19642
subst 19641 19501 19475 19505 19643
+ 2005 18691
+ 2010 18663
= 19645 19646
+ 6839 8
+ 5 10101
= 19648 19649
all 19650
spec 34 6881 2550
spec 19651 7100 19652
spec 19647 18981 19653
subst 19637 19638 19476 19644 19654
refl 19633
law 19656
subst 19636 19632 19476 19655 19657
+ 19624 1
+ 17 18663
= 19659 19660
spec 16718 6881 16719
spec 19661 19627 19662
subst 19631 19633 19477 19658 19663
* 51 19622
* 17 19622
+ 19665 19666
* 51 19624
* 127 19624
+ 19668 19669
= 19670 1
+ 19622 19666
+ 19624 19669
= 19673 19659
= 19669 1
+ 69 19112
* 127 2005
+ 933 19677
= 19678 1
+ 7100 19112
+ 2010 19677
= 19681 18691
= 19677 1
* 7100 127
spec 11657 127 11658
* 933 142
= 19686 7179
refl 19122
law 19688
subst 19687 69 7100 11663 19689
= 1 19686
spec 11668 127 11669
subst 19691 19122 19112 19692 19689
subst 19683 19122 19684 19690 19693
subst 19683 19684 18981 19685 19694
refl 19680
law 19696
subst 19682 19112 18981 19695 19697
+ 1 19677
= 19678 19699
refl 19676
law 19701
subst 19700 69 7100 11663 19702
subst 19679 19680 19627 19698 19703
* 127 25
+ 933 877
= 19705 19706
spec 17577 5 17578
spec 19707 6881 19708
subst 19675 19676 19627 19704 19709
refl 19672
law 19711
subst 19674 19666 19627 19710 19712
+ 1 19669
= 19670 19714
= 19668 1
+ 372 18785
* 51 2005
+ 13025 19718
= 19719 1
+ 5 18785
+ 17 19718
= 19722 25
spec 56 6881 2550
refl 19721
law 19725
subst 19723 18785 6881 19724 19726
+ 1 19718
= 19719 19728
refl 19717
law 19730
subst 19729 372 5 18124 19731
subst 19720 19721 19622 19727 19732
spec 18131 6881 18137
subst 19716 19717 19622 19733 19734
refl 19667
law 19736
subst 19715 19665 19622 19735 19737
subst 19671 19672 19628 19713 19738
spec 3549 19622 3556
subst 19626 19667 19628 19739 19740
subst 19626 19628 19477 19664 19741
* 3528 2563
* 3530 19313
= 19744 3547
= 19313 1
* 3530 5
* 9168 17
= 19748 1
+ 372 163
+ 13025 161
= 19751 1
+ 5 163
+ 17 161
= 19754 25
refl 19753
law 19756
subst 19755 163 6881 7182 19757
+ 1 161
= 19751 19759
refl 19750
law 19761
subst 19760 372 5 18124 19762
subst 19752 19753 19622 19758 19763
spec 18228 5 18229
subst 19749 19750 19622 19764 19765
= 19313 6784
refl 2563
law 19768
subst 19767 276 3530 9958 19769
subst 19746 19747 19622 19766 19770
refl 19743
law 19772
subst 19745 2563 19622 19771 19773
* 1 19313
= 19465 19775
refl 19459
law 19777
subst 19776 183 3528 3587 19778
subst 19467 19743 19623 19774 19779
subst 19467 19623 19477 19742 19780
subst 19467 19477 19468 19621 19781
subst 19467 19468 15290 19474 19782
subst 19466 19459 15290 19783 19778
* 15748 1
= 19785 19339
= 1 19462
= 19462 1
* 597 276
* 19789 15290
* 545 253
* 19791 15748
* 1 15748
= 19792 19793
spec 5091 276 5092
refl 19790
law 19796
subst 19794 19789 15290 19795 19797
= 1 19792
* 19791 1
* 545 264
= 19800 19801
spec 11563 276 11564
spec 19802 15290 19803
subst 19799 19790 19460 19804 19797
subst 19788 19790 19280 19798 19805
refl 19460
law 19807
subst 19787 19460 19280 19806 19808
refl 19281
law 19810
subst 19786 19280 19460 19809 19811
subst 19464 15290 19459 19784 19812
* 19313 1
* 13761 19814
* 19465 3937
= 19815 19816
* 13780 59
* 261 3825
= 19818 19819
all 19820
* 12891 59
* 694 70
= 19822 19823
all 19824
all 19825
spec 939 183 2550
spec 19826 597 19827
spec 19821 2563 19828
spec 19817 19322 19829
subst 19458 19461 19281 19813 19830
refl 19343
law 19832
subst 19457 19343 19281 19831 19833
refl 19337
law 19835
subst 19456 19281 19343 19834 19836
subst 19342 19345 19328 19454 19837
+ 19334 1
= 19335 19839
refl 19333
law 19841
subst 19840 19279 19282 2550 19842
subst 19336 19337 19328 19838 19843
+ 19315 1
* 15749 19845
+ 19334 19432
= 19846 19847
* 19303 8
+ 19304 19438
= 19849 19850
all 19851
spec 74 15291 2550
spec 19852 19323 19853
spec 19848 1 19854
subst 19331 19333 19328 19844 19855
mp 19329 19330 19856
intro 19857
mp 19321 19325 19858
intro 19859
mp 19312 2550 19860
intro 19861
gen 19862
mp 19285 19301 19863
intro 19864
dne 19865
mp 19278 2550 19866
intro 19867
gen 19868
mp 19180 19269 19869
intro 19870
dne 19871
mp 19177 2550 19872
intro 19873
gen 19874
mp 248 2550 19875
intro 19876
dne 19877
intro 19878
intro 19879
intro 19880
intro 19881
gen 19882
gen 19883
gen 19884
gen 19885
mp 981 19167 19886
intro 19887
* 1864 69
= 19889 1
* 127 83
* 127 69
* 142 19892
= 19893 1
* 127 17670
* 161 163
= 1 19896
spec 7188 70 7194
refl 935
law 19899
subst 19897 935 19895 19898 19900
= 19893 1461
= 19892 1
* 17 163
= 1 19904
= 19904 1
= 19904 70
refl 17670
law 19908
subst 19907 70 6784 6790 19909
subst 19906 19110 18977 19131 19910
subst 19905 17670 18977 19911 19909
* 17 64
= 19506 1
* 1 69
= 19515 59
refl 19915
law 19917
subst 19916 69 7100 11663 19918
* 6784 5
spec 7305 5 7306
* 70 5
= 19523 6784
refl 19922
law 19924
subst 19923 70 6784 6790 19925
= 1 19523
spec 7172 5 7316
subst 19927 19922 19913 19928 19925
subst 19914 19922 19920 19926 19929
subst 19914 19920 19915 19921 19930
subst 19914 19915 18977 19919 19931
= 19892 877
refl 83
law 19934
subst 19933 59 64 18719 19935
subst 19903 19913 18977 19932 19936
subst 19903 18977 17670 19912 19937
refl 19891
law 19939
subst 19902 83 17670 19938 19940
subst 19894 19895 935 19901 19941
spec 18046 59 18047
subst 19890 19891 935 19942 19943
gen 19944
gen 19945
gen 19946
gen 19947
mp 940 19888 19948
intro 19949
* 17 18629
s 19951
= 8388 19952
imp 19953 89
all 19954
imp 19955 89
s 59
* 6 19957
= 19958 926
spec 19954 19957 2550
s 64
* 208 19961
* 1 1
* 1 19963
s 19964
= 19962 19965
* 6 5
s 19967
* 14244 19968
= 19969 1
+ 19963 19964
+ 19963 19971
+ 19963 19972
+ 1 19973
+ 1 19974
+ 1 19975
+ 51 19976
+ 51 19977
* 208 208
* 208 19979
s 19980
* 6 6
* 6 19982
s 19983
= 1 19984
= 19984 1
+ 19977 51
+ 924 925
+ 924 19988
+ 924 19989
+ 5 19990
+ 5 19991
+ 5 19992
+ 51 19993
+ 19994 51
= 19995 1
+ 19976 51
+ 51 19997
+ 19993 51
+ 51 19999
= 20000 371
= 19999 1
+ 51 19975
+ 1 20003
spec 18166 19975 18168
+ 19975 51
+ 1 20006
+ 19992 51
+ 5 20008
= 20009 8
= 20008 1
+ 51 19974
+ 1 20012
spec 18166 19974 18168
+ 19974 51
+ 1 20015
+ 19991 51
+ 5 20017
= 20018 8
= 20017 1
+ 51 19973
+ 1 20021
spec 18166 19973 18168
+ 19973 51
+ 1 20024
+ 19990 51
+ 5 20026
= 20027 8
= 20026 1
+ 51 19972
+ 19963 20030
+ 924 371
+ 924 1
+ 51 20033
= 20032 20034
+ 18629 8
+ 18629 1
+ 5 20037
= 20036 20038
all 20039
spec 34 19963 2550
spec 20040 51 20041
spec 20035 19972 20042
+ 19972 51
+ 19963 20044
+ 19989 51
+ 924 20046
= 20047 20033
= 20046 1
+ 51 19971
+ 19963 20050
spec 20035 19971 20042
+ 19971 51
+ 19963 20053
+ 19988 51
+ 924 20055
= 20056 20033
= 20055 1
+ 51 19964
+ 19963 20059
spec 20035 19964 20042
+ 19964 51
+ 19963 20062
+ 925 51
+ 924 20064
= 20065 20033
+ 925 1
+ 1 925
= 20067 20068
spec 15 19964 2550
spec 20069 51 20070
refl 20063
law 20072
subst 20066 20062 20059 20071 20073
+ 19988 1
+ 924 20067
= 20075 20076
+ 18629 5
+ 20078 1
= 20079 20036
all 20080
spec 23 19963 2550
spec 20081 19964 20082
spec 20077 51 20083
subst 20058 20063 20060 20074 20084
subst 20058 20060 20050 20061 20085
refl 20054
law 20087
subst 20057 20053 20050 20086 20088
+ 19989 1
+ 924 20075
= 20090 20091
spec 20081 19971 20082
spec 20092 51 20093
subst 20049 20054 20051 20089 20094
subst 20049 20051 20030 20052 20095
refl 20045
law 20097
subst 20048 20044 20030 20096 20098
+ 19990 1
+ 924 20090
= 20100 20101
spec 20081 19972 20082
spec 20102 51 20103
subst 20029 20045 20031 20099 20104
subst 20029 20031 20021 20043 20105
refl 20025
law 20107
subst 20028 20024 20021 20106 20108
+ 19991 1
+ 5 20100
= 20110 20111
spec 22 19973 16754
spec 20112 51 20113
subst 20020 20025 20022 20109 20114
subst 20020 20022 20012 20023 20115
refl 20016
law 20117
subst 20019 20015 20012 20116 20118
+ 19992 1
+ 5 20110
= 20120 20121
spec 22 19974 16754
spec 20122 51 20123
subst 20011 20016 20013 20119 20124
subst 20011 20013 20003 20014 20125
refl 20007
law 20127
subst 20010 20006 20003 20126 20128
+ 19993 1
+ 5 20120
= 20130 20131
spec 22 19975 16754
spec 20132 51 20133
subst 20002 20007 20004 20129 20134
subst 20002 20004 19977 20005 20135
refl 19998
law 20137
subst 20001 19997 19977 20136 20138
+ 19994 1
+ 51 20130
= 20140 20141
spec 4293 19976 4294
spec 20142 51 20143
subst 19996 19998 19978 20139 20144
s 19977
= 1 19995
+ 19977 0
s 20148
+ 19994 0
s 20150
= 20151 208
add0 19977
law 20153
refl 20149
law 20155
subst 20152 20148 19977 20154 20156
addS 19977 0
law 20158
subst 19996 20149 20146 20157 20159
refl 19987
law 20161
subst 20147 19987 20146 20160 20162
= 19984 208
= 19983 1
+ 1 19963
+ 1 20166
+ 51 20167
* 371 20168
+ 5 924
+ 5 20170
+ 51 20171
* 3550 20172
= 20173 1
+ 1 19972
+ 20168 20175
+ 5 19989
+ 20172 20177
= 20178 1
+ 20167 20175
+ 51 20180
+ 20171 20177
+ 51 20182
= 20183 371
= 20182 1
+ 20166 20175
+ 1 20186
+ 20170 20177
+ 5 20188
= 20189 8
= 20188 1
+ 19963 20175
+ 1 20192
+ 924 20177
+ 5 20194
= 20195 8
+ 924 8
+ 5 20033
= 20197 20198
spec 20040 1 20041
spec 20199 19972 20200
refl 20193
law 20202
subst 20196 20192 19974 20201 20203
+ 20170 1
= 20205 20198
spec 22 19963 16754
spec 20206 20175 20207
subst 20191 20193 19975 20204 20208
refl 20187
law 20210
subst 20190 20186 19975 20209 20211
+ 20171 1
+ 5 20205
= 20213 20214
spec 22 20166 16754
spec 20215 20175 20216
subst 20185 20187 19976 20212 20217
refl 20181
law 20219
subst 20184 20180 19976 20218 20220
+ 20172 1
+ 51 20213
= 20222 20223
spec 4293 20167 4294
spec 20224 20175 20225
subst 20179 20181 19977 20221 20226
* 51 20168
* 1 20168
+ 20228 20229
* 51 20172
* 5 20172
+ 20231 20232
= 20233 1
+ 20168 20229
+ 20172 20232
= 20236 20222
= 20232 1
* 1 20167
+ 52 20239
* 5 20171
+ 16804 20241
= 20242 1
+ 1 20239
+ 5 20241
= 20245 8
= 20241 1
* 1 20166
+ 19963 20248
* 5 20170
+ 924 20250
= 20251 20033
* 5 8
+ 924 59
= 20253 20254
spec 73 1 16857
spec 20255 19963 20256
refl 20249
law 20258
subst 20252 20248 19971 20257 20259
spec 20255 20166 20256
subst 20247 20249 19972 20260 20261
refl 20244
law 20263
subst 20246 20239 19972 20262 20264
+ 1 20241
= 20242 20266
refl 20240
law 20268
subst 20267 52 1 16865 20269
subst 20243 20244 20175 20265 20270
spec 16872 20167 16873
subst 20238 20240 20175 20271 20272
refl 20235
law 20274
subst 20237 20229 20175 20273 20275
+ 1 20232
= 20233 20277
= 20231 1
* 51 20167
+ 18782 20280
* 51 20171
+ 18782 20282
= 20283 1
+ 51 20280
+ 51 20282
= 20286 371
= 20282 1
* 51 20166
+ 55 20289
* 51 20170
+ 372 20291
= 20292 1
+ 1 20289
+ 5 20291
= 20295 8
= 20291 1
* 51 19963
+ 55 20298
* 51 924
+ 372 20300
= 20301 1
+ 1 20298
+ 5 20300
= 20304 8
spec 56 19963 2550
refl 20303
law 20307
subst 20305 20298 19963 20306 20308
+ 1 20300
= 20301 20310
refl 20299
law 20312
subst 20311 55 1 17299 20313
subst 20302 20303 20166 20309 20314
spec 18135 1 18136
spec 18134 19963 20316
subst 20297 20299 20166 20315 20317
refl 20294
law 20319
subst 20296 20289 20166 20318 20320
+ 1 20291
= 20292 20322
refl 20290
law 20324
subst 20323 55 1 17299 20325
subst 20293 20294 20167 20321 20326
spec 18134 20166 20316
subst 20288 20290 20167 20327 20328
refl 20285
law 20330
subst 20287 20280 20167 20329 20331
+ 1 20282
= 20283 20333
refl 20281
law 20335
subst 20334 18782 51 18797 20336
subst 20284 20285 20168 20332 20337
spec 18804 20167 18805
subst 20279 20281 20168 20338 20339
refl 20230
law 20341
subst 20278 20228 20168 20340 20342
subst 20234 20235 20176 20276 20343
spec 3554 1 3555
spec 3553 20168 20345
subst 20174 20230 20176 20344 20346
subst 20174 20176 19977 20227 20347
* 371 19979
* 3550 19982
= 20350 3551
= 19982 1
* 371 371
* 3550 3550
= 20354 1
+ 371 20166
spec 4292 20166 19235
* 1 371
+ 18802 20358
* 51 3550
* 5 3550
+ 20360 20361
= 20362 1
+ 371 20358
+ 3550 20361
= 20365 4290
= 20361 1
+ 52 19963
+ 16804 924
+ 1 924
= 20369 20370
refl 20368
law 20372
subst 20371 52 1 16865 20373
spec 16872 1 16873
subst 20367 20368 20166 20374 20375
refl 20364
law 20377
subst 20366 20358 20166 20376 20378
+ 1 20361
= 20362 20380
= 20360 1
+ 18782 372
= 20383 1
+ 51 55
+ 51 372
= 20386 371
refl 20385
law 20388
subst 20387 55 1 17299 20389
+ 1 372
= 20383 20391
refl 18803
law 20393
subst 20392 18782 51 18797 20394
subst 20384 20385 371 20390 20395
spec 18804 1 18805
subst 20382 18803 371 20396 20397
refl 20359
law 20399
subst 20381 18802 371 20398 20400
subst 20363 20364 20356 20379 20401
spec 3553 371 20345
subst 20355 20359 20356 20402 20403
subst 20355 20356 20168 20357 20404
* 371 208
* 3550 6
= 20407 3551
refl 20406
law 20409
subst 20408 208 371 19258 20410
* 1 6
= 19982 20412
refl 19979
law 20414
subst 20413 208 371 19258 20415
subst 20352 20406 20353 20411 20416
subst 20352 20353 20168 20405 20417
refl 20349
law 20419
subst 20351 19979 20168 20418 20420
* 1 19982
= 19983 20422
refl 19980
law 20424
subst 20423 208 371 19258 20425
subst 20165 20349 20169 20421 20426
subst 20165 20169 19977 20348 20427
refl 19981
law 20429
subst 20164 19980 19977 20428 20430
subst 19986 20146 19987 20163 20431
subst 19986 19987 19978 20145 20432
subst 19985 19981 19978 20433 20430
+ 51 371
+ 51 20166
* 20435 20436
+ 51 3550
+ 51 20170
* 20438 20439
= 20440 1
+ 1 20175
+ 51 20442
+ 20436 20443
+ 5 20177
+ 51 20445
+ 20439 20446
= 20447 1
+ 20166 20443
+ 51 20449
+ 20170 20446
+ 51 20451
= 20452 371
= 20451 1
+ 19963 20443
+ 1 20455
+ 924 20446
+ 5 20457
= 20458 8
= 20457 1
+ 19963 20442
+ 51 20461
+ 924 20445
+ 51 20463
= 20464 371
= 20463 1
spec 20199 20175 20200
subst 20466 20193 19975 20204 20467
refl 20462
law 20469
subst 20465 20461 19975 20468 20470
spec 20035 20442 20042
subst 20460 20462 20003 20471 20472
refl 20456
law 20474
subst 20459 20455 20003 20473 20475
spec 20206 20443 20207
subst 20454 20456 20004 20476 20477
subst 20454 20004 19977 20005 20478
refl 20450
law 20480
subst 20453 20449 19977 20479 20481
+ 20439 1
+ 51 20205
= 20483 20484
spec 4293 20166 4294
spec 20485 20443 20486
subst 20448 20450 19978 20482 20487
* 51 20436
* 371 20436
+ 20489 20490
* 51 20439
* 3550 20439
+ 20492 20493
= 20494 1
+ 20436 20490
+ 20439 20493
= 20497 20483
= 20493 1
+ 1 19971
+ 20436 20500
+ 5 19988
+ 20439 20502
= 20503 1
+ 20166 20500
+ 51 20505
+ 20170 20502
+ 51 20507
= 20508 371
= 20507 1
+ 19963 20500
+ 1 20511
+ 924 20502
+ 5 20513
= 20514 8
spec 20199 19971 20200
refl 20512
law 20517
subst 20515 20511 20175 20516 20518
spec 20206 20500 20207
subst 20510 20512 20442 20519 20520
refl 20506
law 20522
subst 20509 20505 20442 20521 20523
spec 20485 20500 20486
subst 20504 20506 20443 20524 20525
* 1 20436
+ 20489 20527
* 5 20439
+ 20492 20529
= 20530 1
+ 20436 20527
+ 20439 20529
= 20533 20483
= 20529 1
+ 52 20248
+ 16804 20250
= 20537 1
+ 1 20248
+ 5 20250
= 20540 8
refl 20539
law 20542
subst 20541 20248 19971 20257 20543
+ 1 20250
= 20537 20545
refl 20536
law 20547
subst 20546 52 1 16865 20548
subst 20538 20539 20500 20544 20549
spec 16872 20166 16873
subst 20535 20536 20500 20550 20551
refl 20532
law 20553
subst 20534 20527 20500 20552 20554
+ 1 20529
= 20530 20556
= 20492 1
+ 18782 20289
+ 18782 20291
= 20560 1
+ 51 20289
+ 51 20291
= 20563 371
refl 20562
law 20565
subst 20564 20289 20166 20318 20566
= 20560 20322
refl 20559
law 20569
subst 20568 18782 51 18797 20570
subst 20561 20562 20436 20567 20571
spec 18804 20166 18805
subst 20558 20559 20436 20572 20573
refl 20528
law 20575
subst 20557 20489 20436 20574 20576
subst 20531 20532 20501 20555 20577
spec 3553 20436 20345
subst 20499 20528 20501 20578 20579
subst 20499 20501 20443 20526 20580
refl 20496
law 20582
subst 20498 20490 20443 20581 20583
+ 1 20493
= 20494 20585
refl 20491
law 20587
subst 20586 20489 20436 20574 20588
subst 20495 20496 20444 20584 20589
* 20438 1
+ 55 3551
= 20591 20592
spec 3554 371 3555
spec 20593 20436 20594
subst 20441 20491 20444 20590 20595
subst 20441 20444 19978 20488 20596
* 208 1
s 20598
* 20435 20599
* 20438 19968
= 20601 20591
= 19968 1
+ 20166 51
+ 20170 51
= 20605 1
+ 51 19963
+ 1 20607
spec 18166 19963 18168
+ 19963 51
+ 1 20610
+ 924 51
+ 5 20612
= 20613 8
= 20033 20370
spec 15 19963 2550
spec 20615 51 20616
refl 20611
law 20618
subst 20614 20610 20607 20617 20619
spec 20206 51 20207
subst 20606 20611 20608 20620 20621
subst 20606 20608 20436 20609 20622
s 20166
= 1 20605
+ 20166 0
s 20626
+ 20170 0
s 20628
= 20629 208
add0 20166
law 20631
refl 20627
law 20633
subst 20630 20626 20166 20632 20634
addS 20166 0
law 20636
subst 20606 20627 20624 20635 20637
refl 20604
law 20639
subst 20625 20604 20624 20638 20640
= 19968 208
= 19967 1
* 371 1
* 3550 5
= 20645 1
+ 55 19963
+ 372 924
= 20648 20370
refl 20647
law 20650
subst 20649 55 1 17299 20651
spec 3553 1 20345
subst 20646 20647 20166 20652 20653
= 19967 64
refl 20598
law 20656
subst 20655 208 371 19258 20657
subst 20643 20644 20166 20654 20658
refl 20599
law 20660
subst 20642 20598 20166 20659 20661
subst 20603 20624 20604 20641 20662
subst 20603 20604 20436 20623 20663
refl 20600
law 20665
subst 20602 20599 20436 20664 20666
* 1 19968
= 19969 20668
s 208
= 14244 1
+ 371 51
+ 3550 51
= 20673 1
+ 51 19239
+ 51 19213
= 20676 371
refl 20675
law 20678
subst 20677 19239 371 19241 20679
spec 4292 51 19235
subst 20674 20675 20435 20680 20681
s 371
= 1 20673
+ 371 0
s 20685
+ 3550 0
s 20687
= 20688 208
add0 371
law 20690
refl 20686
law 20692
subst 20689 20685 371 20691 20693
addS 371 0
law 20695
subst 20674 20686 20683 20694 20696
refl 20672
law 20698
subst 20684 20672 20683 20697 20699
= 14244 208
refl 20670
law 20702
subst 20701 208 371 19258 20703
subst 20671 20683 20672 20700 20704
subst 20671 20672 20435 20682 20705
* 20670 20599
refl 20707
law 20708
subst 20669 20670 20435 20706 20709
subst 19970 20600 20437 20667 20710
subst 19970 20437 19978 20597 20711
subst 19970 19978 19981 20434 20712
subst 19966 208 5 8792 20713
mp 19959 19960 20714
intro 20715
mp 19956 2550 20716
intro 20717
gen 20718
mp 211 8785 20719
intro 20720
dne 20721
intro 20722
gen 20723
mp 932 19950 20724
intro 20725
spec 213 1 2550
mp 207 20727 8648
intro 20728
gen 20729
mp 923 20726 20730
intro 20731
= 8 276
imp 20733 89
all 20734
imp 20735 89
imp 20736 907
imp 868 20737
all 20738
imp 20739 911
imp 20740 89
imp 20741 89
imp 868 20742
imp 20743 89
imp 20744 89
all 20745
imp 20746 89
imp 919 20747
all 20748
imp 1389 907
imp 868 20750
all 20751
imp 20752 215
imp 20753 89
imp 20754 89
imp 868 20755
imp 20756 89
imp 20757 89
all 20758
imp 20759 89
ind 919
= 59 183
imp 20762 89
all 20763
imp 20764 89
imp 1389 20765
imp 868 20766
all 20767
imp 117 89
imp 20768 20769
imp 20770 89
imp 20771 89
imp 520 20772
imp 20773 89
spec 20758 208 2550
mp 520 2550 19182
= 371 0
imp 20777 89
all 20778
imp 20779 89
spec 196 0 2550
spec 8312 1 8313
spec 8311 0 20782
mp 868 20783 2550
mp 1389 20784 2550
mp 20780 20781 20785
intro 20786
dne 20787
intro 20788
intro 20789
gen 20790
mp 20768 2550 20791
mp 117 20792 16129
intro 20793
mp 20771 20776 20794
intro 20795
mp 20774 20775 20796
intro 20797
mp 20760 20761 20798
= 8 253
imp 20800 89
all 20801
imp 20802 89
imp 20803 907
imp 868 20804
all 20805
imp 1124 89
imp 20806 20807
imp 20808 89
imp 20809 89
imp 868 20810
imp 20811 89
imp 20812 89
all 20813
imp 20814 89
* 5 183
= 371 20816
imp 20817 89
all 20818
imp 20819 89
* 17 276
= 59 20821
imp 20822 89
all 20823
imp 20824 89
imp 20736 20825
imp 868 20826
all 20827
= 128 20816
imp 20829 89
all 20830
imp 20831 89
imp 20832 89
imp 20828 20833
imp 20834 89
imp 20835 89
imp 20820 20836
imp 20837 89
spec 20813 20412 2550
spec 875 1 2550
spec 874 6 20840
mp 868 20841 2550
spec 520 5 2550
mp 8668 20842 20843
mp 20820 2550 20844
= 1 183
imp 20846 89
= 70 163
imp 20848 89
all 20849
imp 20850 89
imp 3681 20851
spec 887 5 6576
spec 20852 183 20853
imp 948 996
imp 868 20855
spec 20856 1 2550
mp 868 20857 2550
spec 890 17 7517
spec 224 183 18510
mp 20736 20860 2550
mp 20847 20861 2550
mp 293 20859 20862
mp 903 20858 20863
mp 907 20854 20864
mp 20825 2550 20865
intro 20866
= 64 20816
spec 20823 5 2550
= 6784 20821
subst 5714 1 183 2550 5718
* 1 276
= 281 20872
spec 66 183 2550
spec 20873 5 20874
subst 20870 183 1 20871 20875
mp 20868 20869 20876
intro 20877
mp 20825 2550 20878
intro 20879
mp 20847 20867 20880
intro 20881
dne 20882
intro 20883
intro 20884
gen 20885
mp 20828 2550 20886
= 8 20816
imp 20888 89
all 20889
imp 20890 89
spec 6507 1 6508
spec 16290 20412 20892
mp 136 20893 2550
spec 898 1 2550
spec 897 6 20895
mp 8668 20896 20843
mp 20891 20894 20897
mp 20832 20887 20898
intro 20899
mp 20835 20845 20900
intro 20901
mp 20838 20839 20902
intro 20903
intro 20904
mp 136 2550 2550
intro 20906
intro 20907
mp 912 2550 20908
intro 20909
dne 20910
mp 136 20905 20911
intro 20912
mp 910 2550 2550
intro 20914
intro 20915
mp 912 2550 20916
intro 20917
dne 20918
mp 910 20913 20919
intro 20920
mp 913 2550 2550
intro 20922
intro 20923
mp 915 2550 20924
intro 20925
dne 20926
mp 913 20921 20927
intro 20928
mp 915 2550 15418
intro 20930
dne 20931
mp 868 20929 20932
intro 20933
mp 916 20934 2550
mp 20815 2550 20935
intro 20936
gen 20937
mp 918 2550 20938
intro 20939
dne 20940
intro 20941
gen 20942
mp 20749 20799 20943
gen 20944
mp 921 20732 20945
intro 20946
+ 5800 1
= 20948 69
imp 20949 89
all 20950
imp 20951 89
= 25 5800
imp 20953 89
all 20954
imp 20955 89
= 128 5374
imp 20957 89
all 20958
imp 20959 89
+ 5374 1
= 20961 5
imp 20962 89
all 20963
imp 20964 89
imp 20965 136
imp 20960 20966
spec 16291 16804 16292
spec 20967 59 20968
= 5 16804
imp 1880 136
spec 125 5 2550
spec 20971 16804 20972
= 1 5800
refl 16804
law 20975
subst 20974 16804 5 16829 20976
mp 20970 20973 20977
mp 20956 20969 20978
= 20961 163
imp 20980 89
all 20981
imp 20982 89
imp 868 20983
imp 7409 20984
= 162 1459
imp 20986 89
all 20987
imp 20988 89
imp 123 20989
imp 16339 20990
all 20991
= 7892 163
imp 20993 89
all 20994
imp 20995 89
imp 123 20996
imp 8355 20997
all 20998
all 20999
spec 172 5 2550
spec 21000 5 21001
spec 20992 51 21002
spec 20985 1 21003
mp 7405 21004 7423
mp 868 21005 2550
mp 20952 20979 21006
intro 21007
gen 21008
gen 21009
mp 899 20947 21010
intro 21011
+ 3563 1
= 21013 19213
imp 21014 89
all 21015
imp 21016 89
= 4253 18
imp 21018 89
all 21019
imp 21020 89
imp 21021 16288
all 21022
spec 181 5 2550
spec 21023 1 21024
spec 179 51 21025
= 184 19213
imp 21027 89
all 21028
imp 21029 89
= 21013 183
imp 21031 89
all 21032
imp 21033 89
+ 3568 1
= 21035 276
imp 21036 89
all 21037
imp 21038 89
= 21035 5
imp 21040 89
all 21041
imp 21042 89
imp 7532 21043
imp 21039 21044
+ 9173 1
= 21046 17
imp 21047 89
all 21048
imp 21049 89
= 21046 5
imp 21051 89
all 21052
imp 21053 89
imp 123 21054
imp 21050 21055
all 21056
spec 140 19213 2550
spec 21057 6 21058
spec 21045 19239 21059
= 19213 6
imp 19216 21043
spec 125 19213 2550
spec 21062 6 21063
refl 6
law 21065
subst 20846 6 3550 19228 21066
subst 19216 3550 6 21067 19214
mp 21061 21064 21068
mp 21034 21060 21069
= 7 19213
imp 21071 89
all 21072
imp 21073 89
imp 201 7532
imp 8372 21075
spec 15514 208 15515
spec 21076 19239 21077
mp 188 21078 2550
= 208 19239
imp 19238 201
spec 125 208 2550
spec 21081 19239 21082
subst 19242 19239 371 19241 19256
subst 19238 371 19239 21084 19258
mp 21080 21083 21085
mp 21074 21079 21086
mp 21030 21070 21087
mp 21017 21026 21088
intro 21089
gen 21090
gen 21091
mp 892 21012 21092
intro 21093
= 1461 933
imp 21095 89
all 21096
imp 21097 89
* 127 64
= 21099 69
spec 21096 64 2550
* 142 7100
= 21102 1
* 877 5
* 1459 17
= 21105 6784
refl 21104
law 21107
subst 21106 877 17 2550 21108
= 1 21105
spec 7288 5 7289
subst 21110 21104 21099 21111 21108
subst 21103 21104 69 21109 21112
mp 21100 21101 21113
intro 21114
mp 21098 2550 21115
intro 21116
gen 21117
mp 880 2550 21118
intro 21119
dne 21120
intro 21121
gen 21122
gen 21123
gen 21124
mp 889 21094 21125
intro 21126
+ 18782 1
= 21128 69
imp 21129 89
all 21130
imp 21131 89
= 371 18782
imp 21133 89
all 21134
imp 21135 89
= 21128 5
imp 21137 89
all 21138
imp 21139 89
imp 21140 868
imp 21136 21141
spec 8312 18782 8313
spec 21142 59 21143
= 51 18782
= 51 1
imp 21146 868
spec 125 51 2550
spec 21147 18782 21148
= 1 18782
refl 18782
law 21151
subst 21150 18782 51 18797 21152
mp 21145 21149 21153
mp 21136 21144 21154
= 21128 163
imp 21156 89
all 21157
imp 21158 89
imp 868 21159
imp 1058 21160
= 16350 1459
imp 21162 89
all 21163
imp 21164 89
imp 123 21165
imp 944 21166
all 21167
spec 16365 5 16366
spec 21168 51 21169
spec 21161 1 21170
mp 864 21171 2550
mp 868 21172 2550
mp 21132 21155 21173
intro 21174
intro 21175
gen 21176
gen 21177
mp 876 21127 21178
intro 21179
s 387
s 21181
= 21182 379
imp 21183 89
all 21184
imp 21185 89
imp 21186 89
imp 377 21187
imp 21188 89
= 21182 396
imp 21190 89
all 21191
imp 21192 89
imp 21193 89
imp 394 21194
imp 21195 89
= 21182 344
imp 21197 89
all 21198
imp 21199 89
imp 21200 89
imp 342 21201
imp 21202 89
= 21182 417
imp 21204 89
all 21205
imp 21206 89
imp 21207 89
imp 415 21208
imp 21209 89
= 21182 435
imp 21211 89
all 21212
imp 21213 89
imp 21214 89
imp 433 21215
imp 21216 89
imp 21210 21217
imp 21203 21218
imp 482 21219
all 21220
all 21221
all 21222
imp 21196 89
imp 21223 21224
imp 21225 89
imp 21226 89
imp 21196 21227
imp 21228 89
imp 21229 89
imp 21189 21230
imp 21231 89
imp 21232 89
all 21233
imp 21234 89
spec 858 21182 2550
s 18782
= 371 21237
imp 21238 89
all 21239
imp 21240 89
* 1 21237
+ 21242 0
= 21182 21243
imp 21244 89
all 21245
imp 21246 89
imp 21247 89
imp 21241 21248
imp 21249 89
* 387 51
s 21251
= 388 21252
imp 21253 89
all 21254
imp 21255 89
* 1 21252
+ 21257 51
= 21182 21258
imp 21259 89
all 21260
imp 21261 89
imp 21262 89
imp 21256 21263
imp 21264 89
* 276 51
s 21266
= 184 21267
imp 21268 89
all 21269
imp 21270 89
* 1 21267
+ 21272 17
= 21182 21273
imp 21274 89
all 21275
imp 21276 89
imp 21277 89
imp 21271 21278
imp 21279 89
* 404 51
s 21281
= 7 21282
imp 21283 89
all 21284
imp 21285 89
* 1 21282
+ 21287 5
= 21182 21288
imp 21289 89
all 21290
imp 21291 89
imp 21292 89
imp 21286 21293
imp 21294 89
* 427 51
s 21296
= 426 21297
imp 21298 89
all 21299
imp 21300 89
* 1 21297
+ 21302 18
= 21182 21303
imp 21304 89
all 21305
imp 21306 89
imp 21307 89
imp 21301 21308
imp 21309 89
imp 21295 21310
imp 21280 21311
imp 482 21312
all 21313
all 21314
all 21315
imp 21265 89
imp 21316 21317
imp 21318 89
imp 21319 89
imp 21265 21320
imp 21321 89
imp 21322 89
imp 21250 21323
imp 21324 89
spec 21233 51 2550
+ 51 51
= 21327 21237
spec 21239 51 2550
= 1 21237
= 21237 1
= 1 21327
= 21327 1
+ 51 0
s 21334
= 21335 208
add0 51
law 21337
refl 21335
law 21339
subst 21336 21334 51 21338 21340
addS 51 0
law 21342
subst 21333 21335 387 21341 21343
refl 21327
law 21345
subst 21332 21327 387 21344 21346
= 21237 208
refl 21237
law 21349
subst 21348 18782 51 18797 21350
subst 21331 387 21327 21347 21351
subst 21330 21237 21327 21352 21350
mp 21328 21329 21353
intro 21354
mp 21241 2550 21355
* 387 21237
+ 21357 0
= 21182 21358
spec 21245 387 2550
= 21182 1
+ 51 21327
+ 51 21362
= 1 21358
= 21358 1
+ 21363 0
add0 21363
law 21367
= 21358 19244
= 21357 1
* 21327 21327
= 21371 1
+ 21327 21327
+ 21327 1
= 21374 20435
spec 4293 51 4294
spec 21375 21327 21376
* 51 21327
+ 21378 21378
= 21379 1
+ 21327 21378
= 21381 21374
= 21378 1
+ 18782 18782
= 21384 1
+ 51 18782
= 21386 371
refl 21386
law 21388
subst 21387 18782 51 18797 21389
+ 1 18782
= 21384 21391
refl 21384
law 21393
subst 21392 18782 51 18797 21394
subst 21385 21386 21327 21390 21395
spec 18804 51 18805
subst 21383 21384 21327 21396 21397
refl 21381
law 21399
subst 21382 21378 21327 21398 21400
+ 1 21378
= 21379 21402
refl 21379
law 21404
subst 21403 21378 21327 21398 21405
subst 21380 21381 21373 21401 21406
* 21327 1
+ 55 55
= 21408 21409
spec 3554 51 3555
spec 21410 21327 21411
subst 21372 21379 21373 21407 21412
subst 21372 21373 21363 21377 21413
* 21327 21237
= 21415 21408
refl 21415
law 21417
subst 21416 21237 21327 21352 21418
= 21357 21242
refl 21357
law 21421
subst 21420 387 21327 21347 21422
subst 21370 21415 21371 21419 21423
subst 21370 21371 21363 21414 21424
refl 21358
law 21426
subst 21369 21357 21363 21425 21427
subst 21365 21366 21363 21368 21428
subst 21364 21358 21363 21429 21427
+ 21362 51
= 21431 1
+ 21327 51
+ 51 21433
= 21434 371
spec 21375 51 21376
refl 21434
law 21437
subst 21435 21433 21362 21436 21438
+ 21362 1
+ 51 21374
= 21440 21441
spec 4293 21327 4294
spec 21442 51 21443
subst 21432 21434 21363 21439 21444
s 21362
= 1 21431
+ 21362 0
s 21448
= 21449 208
add0 21362
law 21451
refl 21449
law 21453
subst 21450 21448 21362 21452 21454
addS 21362 0
law 21456
subst 21432 21449 21446 21455 21457
refl 21431
law 21459
subst 21447 21431 21446 21458 21460
= 21182 208
= 21181 1
s 21327
= 1 21433
= 21433 1
+ 21327 0
s 21467
= 21468 208
add0 21327
law 21470
refl 21468
law 21472
subst 21469 21467 21327 21471 21473
addS 21327 0
law 21475
subst 21466 21468 21464 21474 21476
refl 21433
law 21478
subst 21465 21433 21464 21477 21479
= 21181 208
refl 21181
law 21482
subst 21481 387 21327 21347 21483
subst 21463 21464 21433 21480 21484
subst 21463 21433 21362 21436 21485
refl 21182
law 21487
subst 21462 21181 21362 21486 21488
subst 21361 21446 21431 21461 21489
subst 21361 21431 21363 21445 21490
subst 21361 21363 21358 21430 21491
mp 21359 21360 21492
intro 21493
mp 21247 21356 21494
intro 21495
mp 21250 2550 21496
+ 387 51
= 21498 21252
spec 21254 51 2550
= 21498 1
= 1 21252
= 21252 1
= 21252 208
= 21251 1
* 21327 51
= 21506 1
spec 21410 51 21411
subst 21507 21384 21327 21396 21508
= 21251 52
refl 21251
law 21511
subst 21510 387 21327 21347 21512
subst 21505 21506 21327 21509 21513
refl 21252
law 21515
subst 21504 21251 21327 21514 21516
subst 21503 21464 21433 21480 21517
subst 21503 21433 21362 21436 21518
subst 21502 21252 21362 21519 21516
= 21498 19239
refl 21498
law 21522
subst 21521 387 21327 21347 21523
subst 21501 21433 21362 21436 21524
subst 21501 21362 21252 21520 21525
mp 21499 21500 21526
intro 21527
mp 21256 2550 21528
* 51 21252
+ 21530 51
= 21182 21531
spec 21260 51 2550
= 1 21531
= 21531 1
= 21531 19239
= 21530 1
* 51 21362
= 21538 1
+ 18782 21378
= 21540 1
+ 51 21378
= 21542 371
refl 21542
law 21544
subst 21543 21378 21327 21398 21545
= 21540 21402
refl 21540
law 21548
subst 21547 18782 51 18797 21549
subst 21541 21542 21362 21546 21550
spec 18804 21327 18805
subst 21539 21540 21362 21551 21552
= 21530 55
refl 21530
law 21555
subst 21554 21252 21362 21519 21556
subst 21537 21538 21362 21553 21557
refl 21531
law 21559
subst 21536 21530 21362 21558 21560
subst 21535 21431 21363 21445 21561
subst 21534 21531 21363 21562 21560
subst 21361 21363 21531 21563 21491
mp 21532 21533 21564
intro 21565
mp 21262 21529 21566
intro 21567
mp 21265 2550 21568
= 405 276
imp 21570 89
all 21571
imp 21572 89
spec 196 183 2550
= 13115 51
imp 21575 89
all 21576
imp 21577 89
imp 868 13291
imp 21578 21579
spec 13304 51 13306
spec 21580 183 21581
mp 482 21582 2550
mp 8299 21583 16370
mp 21573 21574 21584
intro 21585
dne 21586
intro 21587
intro 21588
intro 21589
gen 21590
gen 21591
gen 21592
mp 21316 2550 21593
mp 21265 21594 21568
intro 21595
mp 21319 21569 21596
intro 21597
mp 21322 21497 21598
intro 21599
mp 21325 21326 21600
intro 21601
mp 21235 21236 21602
intro 21603
mp 860 21180 21604
intro 21605
imp 409 21219
all 21607
all 21608
all 21609
imp 21189 89
imp 21610 21611
imp 21612 89
imp 21613 89
imp 21196 21614
imp 21615 89
imp 21616 89
imp 21189 21617
imp 21618 89
imp 21619 89
all 21620
imp 21621 89
spec 843 21182 2550
imp 409 21312
all 21624
all 21625
all 21626
imp 21250 89
imp 21627 21628
imp 21629 89
imp 21630 89
imp 21265 21631
imp 21632 89
imp 21633 89
imp 21250 21634
imp 21635 89
spec 21620 51 2550
= 2 276
imp 21638 89
all 21639
imp 21640 89
= 13115 0
imp 21642 89
all 21643
imp 21644 89
imp 112 13291
imp 21645 21646
spec 13304 0 13306
spec 21647 183 21648
mp 409 21649 2550
spec 112 183 2550
mp 21641 21650 21651
mp 21573 21574 21652
intro 21653
dne 21654
intro 21655
intro 21656
intro 21657
gen 21658
gen 21659
gen 21660
mp 21627 2550 21661
mp 21250 21662 21496
intro 21663
mp 21630 21569 21664
intro 21665
mp 21633 21497 21666
intro 21667
mp 21636 21637 21668
intro 21669
mp 21622 21623 21670
intro 21671
mp 845 21606 21672
intro 21673
spec 828 1 2550
mp 754 2550 2550
intro 21676
intro 21677
mp 827 21675 21678
intro 21679
dne 21680
gen 21681
mp 830 21674 21682
intro 21683
= 254 1296
imp 21685 89
all 21686
imp 21687 89
+ 1301 142
= 17 21689
imp 21690 89
all 21691
imp 21692 89
imp 21693 89
imp 21688 21694
imp 21695 89
imp 21696 89
imp 1290 21697
imp 21698 89
imp 21699 89
imp 403 21700
imp 21701 89
imp 21702 89
imp 386 21703
imp 21704 89
imp 21705 89
all 21706
imp 21707 89
imp 21708 89
all 21709
imp 21710 89
imp 5675 119
imp 21711 21712
all 21713
all 21714
imp 21715 89
imp 825 21716
imp 21717 89
imp 828 21718
all 21719
imp 476 119
imp 5708 21721
all 21722
all 21723
= 254 390
imp 21725 89
all 21726
imp 21727 89
+ 395 142
= 17 21729
imp 21730 89
all 21731
imp 21732 89
imp 21733 89
imp 21728 21734
imp 21735 89
imp 21736 89
imp 486 21737
imp 21738 89
imp 21739 89
imp 403 21740
imp 21741 89
imp 21742 89
imp 386 21743
imp 21744 89
imp 21745 89
all 21746
imp 21747 89
imp 21748 89
all 21749
imp 21750 89
imp 513 119
imp 21751 21752
all 21753
all 21754
imp 21755 89
imp 21724 21756
imp 21757 89
ind 828
spec 477 1 2550
mp 476 21760 2550
subst 5714 1 0 21761 5718
subst 1880 0 1 21762 9140
intro 21763
intro 21764
gen 21765
gen 21766
mp 21724 2550 21767
spec 515 5 2550
mp 21751 21769 2550
subst 1880 51 1 5719 21770
intro 21771
intro 21772
gen 21773
gen 21774
mp 21755 21768 21775
intro 21776
mp 21758 21759 21777
mp 825 2550 2550
intro 21779
intro 21780
mp 827 2550 21781
intro 21782
dne 21783
mp 825 2550 21784
= 127 8
imp 21786 89
imp 4528 21787
imp 21788 89
imp 21789 89
imp 4490 21790
imp 21791 89
imp 21792 89
all 21793
imp 21794 89
imp 21795 89
all 21796
imp 6186 670
imp 21798 89
imp 21799 89
imp 5473 21800
imp 21801 89
imp 21802 89
all 21803
imp 21804 89
imp 21805 89
all 21806
imp 21807 89
imp 1648 21808
spec 683 17 2550
spec 21809 5 21810
mp 21711 21811 2550
= 127 17
= 142 8
imp 21814 89
imp 9512 21815
imp 21816 89
imp 21817 89
imp 2519 21818
imp 21819 89
imp 21820 89
all 21821
imp 21822 89
imp 21823 89
all 21824
= 1554 5915
imp 21826 89
all 21827
imp 21828 89
+ 5920 255
= 17 21830
imp 21831 89
all 21832
imp 21833 89
imp 21834 89
imp 21829 21835
imp 21836 89
imp 21837 89
imp 5912 21838
imp 21839 89
imp 21840 89
imp 403 21841
imp 21842 89
imp 21843 89
imp 386 21844
imp 21845 89
imp 21846 89
all 21847
imp 21848 89
imp 21849 89
all 21850
imp 21851 89
imp 13881 444
all 21853
all 21854
all 21855
* 5904 5
s 21857
= 449 21858
imp 21859 89
all 21860
imp 21861 89
* 1 21858
+ 21863 127
= 17 21864
imp 21865 89
all 21866
imp 21867 89
imp 21868 89
imp 21862 21869
imp 21870 89
imp 21871 89
imp 21856 21872
imp 21873 89
imp 21874 89
imp 403 21875
imp 21876 89
imp 21877 89
imp 386 21878
imp 21879 89
imp 21880 89
all 21881
imp 21882 89
imp 21883 89
all 21884
imp 21885 89
imp 21886 670
imp 21887 89
imp 21888 89
imp 5529 21889
imp 21890 89
imp 21891 89
all 21892
imp 21893 89
imp 21894 89
all 21895
imp 21896 89
imp 6051 21897
spec 683 142 2550
spec 21898 17 21899
mp 21852 21900 2550
= 142 127
= 255 142
subst 3954 142 8 2550 5058
= 3564 18
= 2135 2491
imp 21906 89
all 21907
imp 21908 89
+ 2496 597
= 17 21910
imp 21911 89
all 21912
imp 21913 89
imp 21914 89
imp 21909 21915
imp 21916 89
imp 21917 89
imp 2489 21918
imp 21919 89
imp 21920 89
imp 403 21921
imp 21922 89
imp 21923 89
imp 386 21924
imp 21925 89
imp 21926 89
all 21927
imp 21928 89
imp 21929 89
all 21930
imp 21931 89
= 4001 2749
imp 21933 89
all 21934
imp 21935 89
+ 2754 545
= 17 21937
imp 21938 89
all 21939
imp 21940 89
imp 21941 89
imp 21936 21942
imp 21943 89
imp 21944 89
imp 2745 21945
imp 21946 89
imp 21947 89
imp 403 21948
imp 21949 89
imp 21950 89
imp 386 21951
imp 21952 89
imp 21953 89
all 21954
imp 21955 89
imp 21956 89
all 21957
imp 21958 89
imp 5556 12476
imp 21959 21960
= 254 2790
imp 21962 89
all 21963
imp 21964 89
+ 2795 142
= 17 21966
imp 21967 89
all 21968
imp 21969 89
imp 21970 89
imp 21965 21971
imp 21972 89
imp 21973 89
imp 2786 21974
imp 21975 89
imp 21976 89
imp 403 21977
imp 21978 89
imp 21979 89
imp 386 21980
imp 21981 89
imp 21982 89
all 21983
imp 21984 89
imp 21985 89
all 21986
imp 21987 89
= 449 2790
imp 21989 89
all 21990
imp 21991 89
+ 2795 127
= 17 21993
imp 21994 89
all 21995
imp 21996 89
imp 21997 89
imp 21992 21998
imp 21999 89
imp 22000 89
imp 2786 22001
imp 22002 89
imp 22003 89
imp 403 22004
imp 22005 89
imp 22006 89
imp 386 22007
imp 22008 89
imp 22009 89
all 22010
imp 22011 89
imp 22012 89
all 22013
imp 22014 89
imp 22015 119
imp 21988 22016
all 22017
all 22018
= 254 3714
imp 22020 89
all 22021
imp 22022 89
+ 3719 142
= 17 22024
imp 22025 89
all 22026
imp 22027 89
imp 22028 89
imp 22023 22029
imp 22030 89
imp 22031 89
imp 3711 22032
imp 22033 89
imp 22034 89
imp 403 22035
imp 22036 89
imp 22037 89
imp 386 22038
imp 22039 89
imp 22040 89
all 22041
imp 22042 89
imp 22043 89
all 22044
imp 22045 89
imp 3742 119
imp 22046 22047
all 22048
all 22049
imp 22050 89
imp 22019 22051
mp 22019 2550 2550
intro 22053
intro 22054
mp 22052 2550 22055
intro 22056
dne 22057
spec 22018 127 22058
spec 21961 5 22059
mp 21932 22060 2550
mp 2519 22061 2550
refl 127
law 22063
subst 7753 127 5 22062 22064
= 25 18
= 1554 6065
imp 22067 89
all 22068
imp 22069 89
+ 6070 255
= 17 22071
imp 22072 89
all 22073
imp 22074 89
imp 22075 89
imp 22070 22076
imp 22077 89
imp 22078 89
imp 6063 22079
imp 22080 89
imp 22081 89
imp 403 22082
imp 22083 89
imp 22084 89
imp 386 22085
imp 22086 89
imp 22087 89
all 22088
imp 22089 89
imp 22090 89
all 22091
imp 22092 89
= 2135 21858
imp 22094 89
all 22095
imp 22096 89
+ 21863 597
= 17 22098
imp 22099 89
all 22100
imp 22101 89
imp 22102 89
imp 22097 22103
imp 22104 89
imp 22105 89
imp 21856 22106
imp 22107 89
imp 22108 89
imp 403 22109
imp 22110 89
imp 22111 89
imp 386 22112
imp 22113 89
imp 22114 89
all 22115
imp 22116 89
imp 22117 89
all 22118
imp 22119 89
imp 21886 2479
imp 22120 22121
mp 22050 2550 2550
intro 22123
intro 22124
mp 22052 2550 22125
intro 22126
dne 22127
spec 22049 17 22128
spec 22122 1 22129
mp 22093 22130 2550
mp 9512 22131 2550
subst 1789 17 1 22132 5442
refl 8
law 22134
subst 22066 1 17 22133 22135
subst 21905 5 127 22065 22136
subst 12513 8 142 21904 22137
subst 14334 9238 142 22138 2550
intro 22139
mp 21814 2550 2550
intro 22141
intro 22142
mp 21816 2550 22143
intro 22144
dne 22145
mp 21814 22140 22146
intro 22147
mp 9512 2550 2550
intro 22149
intro 22150
mp 21816 2550 22151
intro 22152
dne 22153
mp 9512 22148 22154
intro 22155
mp 21817 2550 2550
intro 22157
intro 22158
mp 21819 2550 22159
intro 22160
dne 22161
mp 21817 22156 22162
intro 22163
mp 2519 2550 2550
intro 22165
intro 22166
mp 21819 2550 22167
intro 22168
dne 22169
mp 2519 22164 22170
intro 22171
mp 21820 22172 2550
mp 21903 2550 22173
intro 22174
gen 22175
mp 21822 2550 22176
intro 22177
dne 22178
mp 21902 2550 22179
intro 22180
gen 22181
mp 21825 21901 22182
intro 22183
dne 22184
intro 22185
mp 21786 2550 2550
intro 22187
intro 22188
mp 21788 2550 22189
intro 22190
dne 22191
mp 21786 22186 22192
intro 22193
mp 4528 2550 2550
intro 22195
intro 22196
mp 21788 2550 22197
intro 22198
dne 22199
mp 4528 22194 22200
intro 22201
mp 21789 2550 2550
intro 22203
intro 22204
mp 21791 2550 22205
intro 22206
dne 22207
mp 21789 22202 22208
intro 22209
mp 4490 2550 2550
intro 22211
intro 22212
mp 21791 2550 22213
intro 22214
dne 22215
mp 4490 22210 22216
intro 22217
mp 21792 22218 2550
mp 21813 2550 22219
intro 22220
gen 22221
mp 21794 2550 22222
intro 22223
dne 22224
mp 37 2550 22225
intro 22226
gen 22227
mp 21797 21812 22228
intro 22229
dne 22230
intro 22231
intro 22232
gen 22233
gen 22234
mp 21715 21785 22235
intro 22236
intro 22237
gen 22238
mp 21720 21778 22239
mp 829 21684 22240
intro 22241
imp 21797 89
imp 6186 21815
imp 22244 89
imp 22245 89
imp 5473 22246
imp 22247 89
imp 22248 89
all 22249
imp 22250 89
imp 22251 89
all 22252
imp 22253 89
= 255 8
imp 22255 89
imp 9512 22256
imp 22257 89
imp 22258 89
imp 2519 22259
imp 22260 89
imp 22261 89
all 22262
imp 22263 89
imp 22264 89
all 22265
imp 22266 89
* 638 127
s 22268
= 7 22269
imp 22270 89
all 22271
imp 22272 89
* 1 22269
+ 22274 5
= 142 22275
imp 22276 89
all 22277
imp 22278 89
imp 22279 89
imp 22273 22280
imp 22281 89
imp 22282 89
all 22283
imp 1233 89
all 22285
imp 22286 89
= 597 315
imp 22288 89
all 22289
imp 22290 89
imp 22291 89
imp 313 22292
imp 22293 89
imp 22294 89
all 22295
imp 22296 89
all 22297
spec 543 17 2550
spec 22298 5 22299
spec 22287 253 22300
= 597 8
imp 22302 89
imp 21886 22303
imp 22304 89
imp 22305 89
imp 5529 22306
imp 22307 89
imp 22308 89
all 22309
imp 22310 89
imp 22311 89
all 22312
imp 22313 89
= 255 25
imp 22315 89
imp 9512 22316
imp 22317 89
imp 22318 89
imp 5500 22319
imp 22320 89
imp 22321 89
all 22322
imp 22323 89
spec 22312 5 2550
spec 22322 1 2550
= 255 379
imp 22327 89
all 22328
imp 22329 89
imp 22330 89
imp 377 22331
imp 22332 89
= 255 396
imp 22334 89
all 22335
imp 22336 89
imp 22337 89
imp 394 22338
imp 22339 89
= 685 344
imp 22341 89
all 22342
imp 22343 89
imp 22344 89
imp 342 22345
imp 22346 89
= 685 417
imp 22348 89
all 22349
imp 22350 89
imp 22351 89
imp 415 22352
imp 22353 89
= 685 435
imp 22355 89
all 22356
imp 22357 89
imp 22358 89
imp 433 22359
imp 22360 89
imp 22354 22361
imp 22347 22362
imp 2170 22363
all 22364
all 22365
all 22366
= 255 2429
imp 22368 89
all 22369
imp 22370 89
imp 22371 89
imp 2428 22372
imp 22373 89
imp 22374 89
imp 22367 22375
imp 22376 89
imp 22377 89
imp 22340 22378
imp 22379 89
imp 22380 89
imp 22333 22381
imp 22382 89
imp 22383 89
all 22384
imp 22385 89
spec 5471 127 2550
s 16323
= 371 22388
imp 22389 89
all 22390
imp 22391 89
* 1 22388
+ 22393 0
= 142 22394
imp 22395 89
all 22396
imp 22397 89
imp 22398 89
imp 22392 22399
imp 22400 89
* 387 127
s 22402
= 388 22403
imp 22404 89
all 22405
imp 22406 89
* 1 22403
+ 22408 51
= 142 22409
imp 22410 89
all 22411
imp 22412 89
imp 22413 89
imp 22407 22414
imp 22415 89
= 184 15291
imp 22417 89
all 22418
imp 22419 89
+ 15296 17
= 545 22421
imp 22422 89
all 22423
imp 22424 89
imp 22425 89
imp 22420 22426
imp 22427 89
* 404 597
s 22429
= 7 22430
imp 22431 89
all 22432
imp 22433 89
* 1 22430
+ 22435 5
= 545 22436
imp 22437 89
all 22438
imp 22439 89
imp 22440 89
imp 22434 22441
imp 22442 89
* 427 597
s 22444
= 426 22445
imp 22446 89
all 22447
imp 22448 89
* 1 22445
+ 22450 18
= 545 22451
imp 22452 89
all 22453
imp 22454 89
imp 22455 89
imp 22449 22456
imp 22457 89
imp 22443 22458
imp 22428 22459
imp 592 22460
all 22461
all 22462
all 22463
* 598 127
s 22465
= 184 22466
imp 22467 89
all 22468
imp 22469 89
* 1 22466
+ 22471 17
= 142 22472
imp 22473 89
all 22474
imp 22475 89
imp 22476 89
imp 22470 22477
imp 22478 89
imp 22479 89
imp 22464 22480
imp 22481 89
imp 22482 89
imp 22416 22483
imp 22484 89
imp 22485 89
imp 22401 22486
imp 22487 89
spec 22384 17 2550
mp 22401 2550 2550
mp 22416 2550 2550
= 13115 5904
imp 22492 89
all 22493
imp 22494 89
= 449 15749
imp 22496 89
all 22497
imp 22498 89
+ 15754 127
= 685 22500
imp 22501 89
all 22502
imp 22503 89
imp 22504 89
imp 22499 22505
imp 22506 89
* 556 545
s 22508
= 7 22509
imp 22510 89
all 22511
imp 22512 89
* 1 22509
+ 22514 5
= 685 22515
imp 22516 89
all 22517
imp 22518 89
imp 22519 89
imp 22513 22520
imp 22521 89
* 557 545
s 22523
= 13151 22524
imp 22525 89
all 22526
imp 22527 89
* 1 22524
+ 22529 150
= 685 22530
imp 22531 89
all 22532
imp 22533 89
imp 22534 89
imp 22528 22535
imp 22536 89
imp 22522 22537
imp 22507 22538
imp 22495 22539
= 13170 3712
imp 22541 89
all 22542
imp 22543 89
= 184 19303
imp 22545 89
all 22546
imp 22547 89
* 1 19303
+ 22549 17
= 588 22550
imp 22551 89
all 22552
imp 22553 89
imp 22554 89
imp 22548 22555
imp 22556 89
* 764 685
s 22558
= 7 22559
imp 22560 89
all 22561
imp 22562 89
* 1 22559
+ 22564 5
= 588 22565
imp 22566 89
all 22567
imp 22568 89
imp 22569 89
imp 22563 22570
imp 22571 89
* 1294 685
s 22573
= 426 22574
imp 22575 89
all 22576
imp 22577 89
* 1 22574
+ 22579 18
= 588 22580
imp 22581 89
all 22582
imp 22583 89
imp 22584 89
imp 22578 22585
imp 22586 89
imp 22572 22587
imp 22557 22588
imp 22544 22589
all 22590
* 404 588
s 22592
= 7 22593
imp 22594 89
all 22595
imp 22596 89
* 1 22593
+ 22598 5
= 2166 22599
imp 22600 89
all 22601
imp 22602 89
imp 22603 89
imp 22597 22604
imp 22605 89
* 427 588
s 22607
= 426 22608
imp 22609 89
all 22610
imp 22611 89
* 1 22608
+ 22613 18
= 2166 22614
imp 22615 89
all 22616
imp 22617 89
imp 22618 89
imp 22612 22619
imp 22620 89
imp 22606 22621
imp 16487 22622
imp 6097 22623
all 22624
all 22625
spec 22626 17 2550
spec 22591 5 22627
spec 22540 1 22628
= 4242 1609
imp 22630 89
all 22631
imp 22632 89
= 13115 2166
imp 22634 89
all 22635
imp 22636 89
+ 2166 1
= 22638 5
imp 22639 89
all 22640
imp 22641 89
imp 22642 13291
imp 22637 22643
spec 13304 685 13306
spec 22644 1282 22645
mp 592 22646 2550
= 2787 1609
imp 22648 89
all 22649
imp 22650 89
= 4242 629
imp 22652 89
all 22653
imp 22654 89
= 22638 2747
imp 22656 89
all 22657
imp 22658 89
= 2936 5
imp 22660 89
all 22661
imp 22662 89
imp 22663 22642
imp 22659 22664
+ 1657 1
= 22666 17
imp 22667 89
all 22668
imp 22669 89
= 22666 5
imp 22671 89
all 22672
imp 22673 89
imp 123 22674
imp 22670 22675
all 22676
spec 140 685 2550
spec 22677 755 22678
spec 22665 1282 22679
spec 117 685 2550
mp 22655 22680 22681
= 2787 629
imp 22683 89
all 22684
imp 22685 89
imp 22663 22663
imp 14452 22687
= 3084 17
imp 22689 89
all 22690
imp 22691 89
imp 123 14460
imp 22692 22693
all 22694
spec 140 755 2550
spec 22695 755 22696
spec 22688 1282 22697
spec 107 755 2550
mp 22686 22698 22699
spec 117 755 2550
mp 22651 22700 22701
mp 22651 22682 22702
mp 22633 22647 22703
mp 1613 22629 22704
mp 22428 22705 2550
mp 22443 22706 2550
intro 22707
intro 22708
intro 22709
gen 22710
gen 22711
gen 22712
mp 22464 2550 22713
mp 22479 22714 2550
intro 22715
mp 22482 22491 22716
intro 22717
mp 22485 22490 22718
intro 22719
mp 22488 22489 22720
intro 22721
mp 22386 22387 22722
intro 22723
mp 5473 2550 22724
imp 4494 22363
all 22726
all 22727
all 22728
= 184 4500
imp 22730 89
all 22731
imp 22732 89
+ 4505 17
= 255 22734
imp 22735 89
all 22736
imp 22737 89
imp 22738 89
imp 22733 22739
imp 22740 89
imp 22741 89
imp 22729 22742
imp 22743 89
imp 22744 89
imp 22340 22745
imp 22746 89
imp 22747 89
imp 22333 22748
imp 22749 89
imp 22750 89
all 22751
imp 22752 89
spec 6184 127 2550
imp 633 22460
all 22755
all 22756
all 22757
imp 22758 22283
imp 22759 89
imp 22760 89
imp 22416 22761
imp 22762 89
imp 22763 89
imp 22401 22764
imp 22765 89
spec 22751 17 2550
= 13115 2747
imp 22768 89
all 22769
imp 22770 89
imp 22663 13291
imp 22771 22772
spec 13304 755 13306
spec 22773 1282 22774
mp 633 22775 2550
mp 22651 22776 22701
mp 1613 22629 22777
mp 22428 22778 2550
mp 22443 22779 2550
intro 22780
intro 22781
intro 22782
gen 22783
gen 22784
gen 22785
mp 22758 2550 22786
mp 22282 22787 2550
intro 22788
mp 22760 22491 22789
intro 22790
mp 22763 22490 22791
intro 22792
mp 22766 22767 22793
intro 22794
mp 22753 22754 22795
intro 22796
mp 6186 2550 22797
* 1618 127
s 22799
= 426 22800
imp 22801 89
all 22802
imp 22803 89
* 1 22800
+ 22805 18
= 142 22806
imp 22807 89
all 22808
imp 22809 89
imp 22810 89
imp 22804 22811
imp 22812 89
= 1554 22800
imp 22814 89
all 22815
imp 22816 89
+ 22805 255
= 142 22818
imp 22819 89
all 22820
imp 22821 89
imp 22822 89
imp 22817 22823
imp 22824 89
* 5913 142
s 22826
= 2135 22827
imp 22828 89
all 22829
imp 22830 89
* 1 22827
+ 22832 597
= 255 22833
imp 22834 89
all 22835
imp 22836 89
imp 22837 89
imp 22831 22838
imp 22839 89
= 7 22827
imp 22841 89
all 22842
imp 22843 89
+ 22832 5
= 255 22845
imp 22846 89
all 22847
imp 22848 89
imp 22849 89
imp 22844 22850
imp 22851 89
imp 22852 4099
imp 22840 22853
* 6021 255
s 22855
= 184 22856
imp 22857 89
all 22858
imp 22859 89
* 1 22856
+ 22861 17
= 597 22862
imp 22863 89
all 22864
imp 22865 89
imp 22866 89
imp 22860 22867
imp 22868 89
= 7 22856
imp 22870 89
all 22871
imp 22872 89
+ 22861 5
= 597 22874
imp 22875 89
all 22876
imp 22877 89
imp 22878 89
imp 22873 22879
imp 22880 89
imp 22881 119
imp 22869 22882
all 22883
imp 15550 119
imp 22428 22885
all 22886
all 22887
= 685 356
imp 22889 89
all 22890
imp 22891 89
imp 22892 89
imp 355 22893
imp 22894 89
imp 22895 119
imp 22347 22896
all 22897
all 22898
all 22899
spec 369 127 2550
spec 22900 17 22901
spec 22888 764 22902
spec 22884 142 22903
spec 22854 8 22904
mp 22825 22905 2550
+ 638 1
= 22907 638
imp 22908 89
all 22909
imp 22910 89
+ 547 1
= 22912 547
imp 22913 89
all 22914
imp 22915 89
* 546 142
s 22917
= 449 22918
imp 22919 89
all 22920
imp 22921 89
* 1 22918
+ 22923 127
= 255 22924
imp 22925 89
all 22926
imp 22927 89
imp 22928 89
imp 22922 22929
imp 22930 89
* 547 142
s 22932
= 7 22933
imp 22934 89
all 22935
imp 22936 89
* 1 22933
+ 22938 5
= 255 22939
imp 22940 89
all 22941
imp 22942 89
imp 22943 89
imp 22937 22944
imp 22945 89
= 13151 22827
imp 22947 89
all 22948
imp 22949 89
+ 22832 150
= 255 22951
imp 22952 89
all 22953
imp 22954 89
imp 22955 89
imp 22950 22956
imp 22957 89
imp 22946 22958
imp 22931 22959
imp 22916 22960
+ 1282 1
= 22962 1282
imp 22963 89
all 22964
imp 22965 89
* 755 255
s 22967
= 184 22968
imp 22969 89
all 22970
imp 22971 89
* 1 22968
+ 22973 17
= 597 22974
imp 22975 89
all 22976
imp 22977 89
imp 22978 89
imp 22972 22979
imp 22980 89
* 1282 255
s 22982
= 7 22983
imp 22984 89
all 22985
imp 22986 89
* 1 22983
+ 22988 5
= 597 22989
imp 22990 89
all 22991
imp 22992 89
imp 22993 89
imp 22987 22994
imp 22995 89
= 426 22856
imp 22997 89
all 22998
imp 22999 89
+ 22861 18
= 597 23001
imp 23002 89
all 23003
imp 23004 89
imp 23005 89
imp 23000 23006
imp 23007 89
imp 22996 23008
imp 22981 23009
imp 22966 23010
all 23011
imp 1613 22460
all 23013
all 23014
spec 23015 255 2550
spec 23012 5 23016
spec 22961 1 23017
spec 107 764 2550
mp 22911 23018 23019
mp 22479 23020 2550
mp 22282 23021 2550
mp 22813 22906 23022
mp 21814 22798 23023
intro 23024
mp 22245 22725 23025
intro 23026
mp 22248 22326 23027
intro 23028
mp 22324 22325 23029
intro 23030
mp 22314 2550 23031
intro 23032
gen 23033
mp 22284 22301 23034
intro 23035
dne 23036
mp 22267 2550 23037
intro 23038
gen 23039
mp 12907 12921 23040
intro 23041
dne 23042
intro 23043
mp 572 2550 2550
intro 23045
intro 23046
mp 574 2550 23047
intro 23048
dne 23049
mp 572 23044 23050
intro 23051
mp 555 2550 2550
intro 23053
intro 23054
mp 574 2550 23055
intro 23056
dne 23057
mp 555 23052 23058
intro 23059
mp 575 2550 2550
intro 23061
intro 23062
mp 577 2550 23063
intro 23064
dne 23065
mp 575 23060 23066
intro 23067
mp 577 2550 14763
intro 23069
dne 23070
mp 403 23068 23071
intro 23072
mp 578 2550 2550
intro 23074
intro 23075
mp 580 2550 23076
intro 23077
dne 23078
mp 578 23073 23079
intro 23080
mp 580 2550 14779
intro 23082
dne 23083
mp 386 23081 23084
intro 23085
mp 581 23086 2550
mp 22254 2550 23087
intro 23088
gen 23089
mp 583 2550 23090
intro 23091
dne 23092
mp 22243 2550 23093
intro 23094
gen 23095
mp 586 2550 23096
intro 23097
dne 23098
intro 23099
gen 23100
gen 23101
mp 684 22242 23102
intro 23103
imp 331 89
all 23105
+ 1035 5
= 23107 17
imp 23108 89
all 23109
imp 23110 89
imp 23111 89
imp 355 23112
imp 23113 89
imp 23114 89
all 23115
imp 23116 89
* 208 5
spec 532 23118 2550
spec 23117 17 23119
imp 363 89
all 23121
imp 23122 89
spec 23121 1 2550
= 23107 255
imp 23125 89
all 23126
imp 23127 89
imp 23128 89
imp 355 23129
imp 23130 89
imp 23131 363
* 961 1
+ 23133 5
= 23134 597
imp 23135 89
all 23136
imp 23137 89
imp 23138 89
imp 15122 23139
imp 23140 89
imp 23141 15484
all 23142
= 324 545
imp 23144 89
all 23145
imp 23146 89
imp 23147 89
imp 313 23148
imp 23149 89
= 545 315
imp 23151 89
all 23152
imp 23153 89
imp 23154 89
imp 313 23155
imp 23156 89
imp 23150 23157
all 23158
all 23159
spec 537 127 2550
spec 23160 17 23161
spec 23143 5 23162
spec 23132 1 23163
mp 331 23164 2550
mp 322 23124 23165
intro 23166
mp 23123 2550 23167
intro 23168
gen 23169
mp 23106 23120 23170
intro 23171
dne 23172
gen 23173
gen 23174
gen 23175
mp 544 23104 23176
intro 23177
mp 313 2550 2550
intro 23179
intro 23180
mp 330 2550 23181
intro 23182
dne 23183
mp 313 2550 23184
mp 328 2550 2550
intro 23186
intro 23187
mp 330 2550 23188
intro 23189
dne 23190
spec 346 1 2550
+ 16233 17
= 23193 42
= 1035 343
spec 66 309 2550
spec 23195 1 23196
refl 324
law 23198
subst 23194 323 314 23197 23199
= 1 23193
subst 23201 324 142 2550 23199
subst 4099 324 315 23200 23202
mp 316 23192 23203
intro 23204
mp 348 2550 23205
intro 23206
gen 23207
mp 327 23191 23208
intro 23209
dne 23210
mp 319 23185 23211
intro 23212
intro 23213
gen 23214
gen 23215
gen 23216
gen 23217
mp 538 23178 23218
intro 23219
= 294 183
imp 23221 89
all 23222
imp 23223 89
imp 23224 89
imp 293 23225
imp 23226 89
imp 23227 89
all 23228
imp 23229 89
imp 531 23230
all 23231
= 8797 0
imp 23233 89
all 23234
imp 23235 89
imp 23236 89
imp 8796 23237
imp 23238 89
imp 23239 89
all 23240
imp 23241 89
ind 531
+ 58 0
= 23244 0
imp 23245 89
all 23246
imp 23247 89
imp 23248 89
imp 520 23249
imp 23250 89
spec 23240 0 2550
* 208 0
+ 23253 0
= 23254 0
spec 23246 0 2550
* 6 0
+ 23257 0
= 23258 1
mul0 208
law 23260
add0 23253
law 23262
subst 23259 23253 0 23261 23263
mp 23255 23256 23264
intro 23265
mp 23248 20776 23266
intro 23267
mp 23251 23252 23268
intro 23269
mp 23242 23243 23270
+ 264 5
= 23272 276
imp 23273 89
all 23274
imp 23275 89
imp 23276 89
imp 7516 23277
imp 23278 89
imp 23279 89
all 23280
imp 23281 89
mp 525 2550 2550
intro 23283
intro 23284
mp 527 2550 23285
intro 23286
dne 23287
+ 19386 5
= 23289 253
imp 23290 89
all 23291
imp 23292 89
imp 23293 89
imp 8823 23294
imp 23295 89
imp 23296 89
all 23297
imp 23298 89
= 6 276
imp 23300 89
+ 13305 1
= 23302 253
imp 23303 89
all 23304
imp 23305 89
+ 264 183
= 23307 276
imp 23308 89
all 23309
imp 23310 89
imp 23311 89
imp 23306 23312
imp 23313 89
spec 23297 6 2550
imp 19212 89
= 405 5
imp 23317 89
all 23318
imp 23319 89
imp 23316 23320
imp 7532 23321
spec 225 6 2550
spec 23322 276 23323
mp 15452 23324 2550
mp 23301 23325 2550
mp 23306 2550 23326
+ 281 6
= 23328 183
spec 23309 1 2550
+ 261 183
= 23331 1
s 294
+ 261 17
s 23334
= 23335 208
refl 23333
law 23337
subst 23336 294 17 2550 23338
addS 281 5
law 23340
subst 23332 23333 183 23339 23341
mp 23329 23330 23342
intro 23343
mp 23311 23327 23344
intro 23345
mp 23314 23315 23346
intro 23347
mp 23299 2550 23348
intro 23349
+ 264 0
= 23351 276
imp 23352 89
all 23353
imp 23354 89
imp 23355 89
imp 8303 23356
imp 23357 89
spec 23297 0 2550
spec 520 127 2550
mp 8303 2550 23360
* 276 208
+ 23362 0
= 23363 183
spec 23353 208 2550
* 253 6
+ 23366 0
= 23367 1
+ 281 276
+ 261 253
= 23370 1
+ 64 1
+ 64 183
= 23372 23373
= 1 253
subst 20846 6 276 2550 21066
refl 276
law 23377
subst 23375 276 6 23376 23378
+ 58 6
refl 23380
law 23381
subst 23374 6 276 23379 23382
subst 23371 23328 183 23342 23383
mulS 276 1
law 23385
add0 23362
law 23387
subst 23368 23362 23369 23386 23388
subst 23368 23369 183 23384 23389
mp 23364 23365 23390
intro 23391
mp 23355 23361 23392
intro 23393
mp 23358 23359 23394
intro 23395
mp 23299 2550 23396
intro 23397
mp 23301 23350 23398
intro 23399
dne 23400
mp 23299 2550 23401
intro 23402
gen 23403
mp 524 23288 23404
intro 23405
dne 23406
intro 23407
mp 293 2550 2550
intro 23409
intro 23410
mp 527 2550 23411
intro 23412
dne 23413
mp 293 23408 23414
mp 23282 2550 23415
intro 23416
gen 23417
mp 530 2550 23418
intro 23419
dne 23420
intro 23421
gen 23422
mp 23232 23271 23423
gen 23424
mp 533 23220 23425
intro 23426
gen 8674
mp 521 23427 23428
intro 23429
= 5 51
= 17 51
= 254 13041
imp 23433 89
all 23434
imp 23435 89
+ 13046 142
= 127 23437
imp 23438 89
all 23439
imp 23440 89
imp 23441 89
imp 23436 23442
imp 23443 89
imp 13633 2479
imp 23444 23445
= 184 22403
imp 23447 89
all 23448
imp 23449 89
+ 22408 17
= 142 23451
imp 23452 89
all 23453
imp 23454 89
imp 23455 89
imp 23450 23456
imp 23457 89
= 7 22403
imp 23459 89
all 23460
imp 23461 89
+ 22408 5
= 142 23463
imp 23464 89
all 23465
imp 23466 89
imp 23467 89
imp 23462 23468
imp 23469 89
imp 23470 119
imp 23458 23471
all 23472
= 597 356
imp 23474 89
all 23475
imp 23476 89
imp 23477 89
imp 355 23478
imp 23479 89
imp 23480 119
imp 13484 23481
all 23482
all 23483
all 23484
spec 369 5 2550
spec 23485 1 23486
spec 367 51 23487
spec 23473 17 23488
spec 23446 51 23489
mp 498 23490 2550
mp 403 23491 2550
intro 23492
mp 498 2550 2550
intro 23494
intro 23495
mp 500 2550 23496
intro 23497
dne 23498
mp 498 23493 23499
intro 23500
mp 486 2550 2550
intro 23502
intro 23503
mp 500 2550 23504
intro 23505
dne 23506
mp 486 23501 23507
intro 23508
mp 501 2550 2550
intro 23510
intro 23511
mp 503 2550 23512
intro 23513
dne 23514
mp 501 23509 23515
intro 23516
mp 503 2550 14763
intro 23518
dne 23519
mp 403 23517 23520
intro 23521
mp 504 2550 2550
intro 23523
intro 23524
mp 506 2550 23525
intro 23526
dne 23527
mp 504 23522 23528
intro 23529
mp 506 2550 14779
intro 23531
dne 23532
mp 386 23530 23533
intro 23534
mp 507 23535 2550
mp 23432 2550 23536
intro 23537
gen 23538
mp 509 2550 23539
intro 23540
dne 23541
mp 23431 2550 23542
intro 23543
gen 23544
mp 512 2550 23545
intro 23546
dne 23547
intro 23548
gen 23549
mp 516 23430 23550
intro 23551
= 254 13026
imp 23553 89
all 23554
imp 23555 89
+ 13031 142
= 127 23557
imp 23558 89
all 23559
imp 23560 89
imp 23561 89
imp 23556 23562
imp 23563 89
imp 13575 2479
imp 23564 23565
= 184 22388
imp 23567 89
all 23568
imp 23569 89
+ 22393 17
= 142 23571
imp 23572 89
all 23573
imp 23574 89
imp 23575 89
imp 23570 23576
imp 23577 89
= 7 22388
imp 23579 89
all 23580
imp 23581 89
+ 22393 5
= 142 23583
imp 23584 89
all 23585
imp 23586 89
imp 23587 89
imp 23582 23588
imp 23589 89
imp 23590 119
imp 23578 23591
all 23592
spec 367 0 23487
spec 23593 17 23594
spec 23566 0 23595
mp 461 23596 2550
mp 386 23597 2550
intro 23598
mp 461 2550 2550
intro 23600
intro 23601
mp 463 2550 23602
intro 23603
dne 23604
mp 461 23599 23605
intro 23606
mp 448 2550 2550
intro 23608
intro 23609
mp 463 2550 23610
intro 23611
dne 23612
mp 448 23607 23613
intro 23614
mp 464 2550 2550
intro 23616
intro 23617
mp 466 2550 23618
intro 23619
dne 23620
mp 464 23615 23621
intro 23622
mp 466 2550 14763
intro 23624
dne 23625
mp 403 23623 23626
intro 23627
mp 467 2550 2550
intro 23629
intro 23630
mp 469 2550 23631
intro 23632
dne 23633
mp 467 23628 23634
intro 23635
mp 469 2550 14779
intro 23637
dne 23638
mp 386 23636 23639
intro 23640
mp 470 23641 2550
mp 1788 2550 23642
intro 23643
gen 23644
mp 472 2550 23645
intro 23646
dne 23647
mp 1808 2550 23648
intro 23649
gen 23650
mp 475 2550 23651
intro 23652
dne 23653
intro 23654
gen 23655
mp 478 23552 23656
intro 23657
+ 1035 17
= 23659 255
imp 23660 89
all 23661
imp 23662 89
imp 23663 89
imp 342 23664
imp 23665 89
+ 16392 127
= 23667 597
imp 23668 89
all 23669
imp 23670 89
imp 23671 89
imp 16214 23672
imp 23673 89
+ 16392 5
= 23675 597
imp 23676 89
all 23677
imp 23678 89
imp 23679 89
imp 13973 23680
imp 23681 89
imp 23682 1880
imp 23674 23683
+ 16404 17
= 23685 545
imp 23686 89
all 23687
imp 23688 89
imp 23689 89
imp 15610 23690
imp 23691 89
= 7 15606
imp 23693 89
all 23694
imp 23695 89
+ 16404 5
= 23697 545
imp 23698 89
all 23699
imp 23700 89
imp 23701 89
imp 23696 23702
imp 23703 89
imp 23704 119
imp 23692 23705
all 23706
= 282 685
imp 23708 89
all 23709
imp 23710 89
imp 23711 89
imp 280 23712
imp 23713 89
= 294 685
imp 23715 89
all 23716
imp 23717 89
imp 23718 89
imp 293 23719
imp 23720 89
imp 23721 119
imp 23714 23722
all 23723
all 23724
spec 306 142 2550
spec 23725 308 23726
spec 23707 5 23727
spec 23684 1 23728
imp 13982 23682
+ 16426 5
= 23731 545
imp 23732 89
all 23733
imp 23734 89
imp 23735 89
imp 1082 23736
imp 23737 89
imp 1091 23738
all 23739
= 685 315
imp 23741 89
all 23742
imp 23743 89
imp 23744 89
imp 313 23745
imp 23746 89
= 324 685
imp 23748 89
all 23749
imp 23750 89
imp 23751 89
imp 313 23752
imp 23753 89
imp 23747 23754
all 23755
all 23756
spec 335 142 2550
spec 23757 127 23758
spec 23740 17 23759
spec 23730 5 23760
mp 351 23761 2550
mp 23666 23729 23762
spec 23730 1 23760
mp 363 23764 2550
mp 23131 23763 23765
intro 23766
intro 23767
gen 23768
gen 23769
gen 23770
gen 23771
gen 23772
mp 370 23658 23773
intro 23774
mp 321 2550 23181
intro 23776
dne 23777
mp 313 2550 23778
spec 23661 1 2550
= 23193 1
subst 23781 315 142 16159 23200
mp 325 23780 23782
intro 23783
mp 23663 2550 23784
intro 23785
gen 23786
mp 318 16152 23787
intro 23788
dne 23789
mp 328 23779 23790
intro 23791
intro 23792
gen 23793
gen 23794
gen 23795
gen 23796
mp 336 23775 23797
intro 23798
imp 266 89
all 23800
= 262 23334
= 8479 3564
imp 23803 21902
spec 8485 17 8486
spec 23804 261 23805
+ 12891 142
= 23807 1
+ 19386 127
+ 12891 127
= 23809 23810
= 449 256
imp 23812 89
all 23813
imp 23814 89
= 254 598
imp 23816 89
all 23817
imp 23818 89
+ 694 127
= 23820 597
+ 19386 142
= 23822 597
imp 23823 219
imp 23821 23824
imp 23819 23825
= 1554 546
imp 23827 89
all 23828
imp 23829 89
+ 599 142
= 23831 545
* 598 1
+ 23833 255
= 23834 545
imp 23835 219
imp 23832 23836
imp 23830 23837
all 23838
= 2135 755
imp 23840 89
all 23841
imp 23842 89
+ 2175 255
= 23844 685
* 546 1
+ 23846 17
= 23847 685
imp 23848 219
imp 23845 23849
imp 23843 23850
all 23851
all 23852
= 254 629
imp 23854 89
all 23855
imp 23856 89
+ 2136 127
= 23858 588
* 755 1
+ 23860 17
= 23861 588
imp 23862 219
imp 23859 23863
imp 23857 23864
all 23865
all 23866
all 23867
all 8414
spec 274 255 2550
spec 23869 142 23870
spec 23868 17 23871
spec 23853 127 23872
spec 23839 1 23873
spec 23826 5 23874
mp 23815 23875 2550
mp 266 23876 2550
mp 263 23877 2550
mp 123 6409 23878
= 1554 598
imp 23880 89
all 23881
imp 23882 89
= 23807 597
= 23809 597
imp 23885 903
imp 23884 23886
imp 23883 23887
= 2135 546
imp 23889 89
all 23890
imp 23891 89
+ 599 255
= 23893 545
+ 23833 142
= 23895 545
imp 23896 219
imp 23894 23897
imp 23892 23898
all 23899
= 4001 755
imp 23901 89
all 23902
imp 23903 89
+ 2175 597
= 23905 685
imp 23906 23849
imp 23904 23907
all 23908
all 23909
spec 23868 127 23871
spec 23910 17 23911
spec 23900 5 23912
spec 23888 1 23913
mp 260 23914 2550
mp 263 23915 2550
mp 266 23916 2550
mp 219 23879 23917
subst 1809 5 1 23918 5573
subst 5714 1 5 23919 5718
refl 23334
law 23921
subst 23811 5 1 23920 23922
= 1 23820
refl 265
law 23925
subst 23924 265 255 2550 23926
subst 14334 265 23334 23923 23927
subst 23808 255 23334 23928 2550
mp 23802 23806 23929
mp 21813 2550 23930
intro 23931
gen 23932
mp 23801 2550 23933
intro 23934
dne 23935
mp 37 2550 23936
intro 23937
gen 23938
mp 285 2550 23939
intro 23940
dne 23941
intro 23942
mp 298 2550 2550
intro 23944
intro 23945
mp 300 2550 23946
intro 23947
dne 23948
mp 298 23943 23949
intro 23950
mp 300 2550 23411
intro 23952
dne 23953
mp 293 23951 23954
intro 23955
mp 301 23956 2550
intro 23957
mp 286 2550 2550
intro 23959
intro 23960
mp 288 2550 23961
intro 23962
dne 23963
mp 286 23958 23964
intro 23965
intro 8839
intro 23967
mp 288 2550 23968
intro 23969
dne 23970
mp 280 23966 23971
intro 23972
mp 289 23973 2550
intro 23974
intro 23975
gen 23976
gen 23977
gen 23978
gen 23979
mp 307 23799 23980
intro 23981
s 23807
+ 23983 1
= 23984 23807
imp 23985 89
all 23986
imp 23987 89
spec 196 262 2550
+ 23820 1
= 23990 23807
imp 23991 89
all 23992
imp 23993 89
= 23984 23820
imp 23995 89
all 23996
imp 23997 89
+ 22465 255
s 23999
+ 24000 1
* 598 17
+ 24002 142
= 24001 24003
imp 24004 89
all 24005
imp 24006 89
+ 24003 1
= 24008 5
imp 24009 89
all 24010
imp 24011 89
= 24001 5
imp 24013 89
all 24014
imp 24015 89
imp 24012 24016
imp 24007 24017
+ 22917 597
s 24019
+ 24020 1
= 24021 17
imp 24022 89
all 24023
imp 24024 89
= 24021 5
imp 24026 89
all 24027
imp 24028 89
imp 123 24029
imp 24025 24030
all 24031
s 262
spec 140 24033 2550
spec 24032 265 24034
spec 24018 262 24035
+ 12891 256
+ 24037 1
= 24038 23820
imp 24039 89
all 24040
imp 24041 89
= 23984 24037
imp 24043 89
all 24044
imp 24045 89
+ 22465 598
= 24001 24047
imp 24048 89
all 24049
imp 24050 89
+ 24047 1
= 24052 5
imp 24053 89
all 24054
imp 24055 89
imp 24056 24016
imp 24051 24057
spec 24032 23370 24034
spec 24058 265 24059
+ 12891 253
+ 24061 1
= 24062 24037
imp 24063 89
all 24064
imp 24065 89
= 23984 24061
imp 24067 89
all 24068
imp 24069 89
+ 22465 256
= 24001 24071
imp 24072 89
all 24073
imp 24074 89
+ 24071 1
= 24076 5
imp 24077 89
all 24078
imp 24079 89
imp 24080 24016
imp 24075 24081
+ 261 276
spec 24032 24083 24034
spec 24082 23370 24084
= 24033 24083
= 23983 1
imp 24087 24016
spec 125 24033 2550
spec 24088 24083 24089
= 1 24061
addS 261 127
law 24092
refl 24083
law 24094
subst 24091 24083 24033 24093 24095
mp 24086 24090 24096
mp 24070 24085 24097
+ 12891 1
= 24099 12891
imp 24100 89
all 24101
imp 24102 89
+ 22465 1
= 24104 22465
imp 24105 89
all 24106
imp 24107 89
+ 22465 5
= 24076 24109
imp 24110 89
all 24111
imp 24112 89
imp 8547 24113
imp 24108 24114
+ 22917 1
= 24116 22917
imp 24117 89
all 24118
imp 24119 89
+ 22917 17
+ 24121 1
+ 22917 5
= 24122 24123
imp 24124 89
all 24125
imp 24126 89
imp 123 24127
imp 24120 24128
all 24129
+ 22967 1
= 24131 127
imp 24132 89
all 24133
imp 24134 89
+ 22967 17
+ 24136 1
= 24137 150
imp 24138 89
all 24139
imp 24140 89
imp 123 24141
imp 24135 24142
all 24143
all 24144
spec 159 261 2550
spec 24145 261 24146
spec 24130 276 24147
spec 24115 253 24148
spec 107 261 2550
mp 24103 24149 24150
mp 260 24151 2550
mp 24066 24098 24152
mp 24046 24060 24153
+ 694 1
= 24155 23820
imp 24156 89
all 24157
imp 24158 89
= 24038 694
imp 24160 89
all 24161
imp 24162 89
= 24052 24002
imp 24164 89
all 24165
imp 24166 89
+ 24002 1
= 24168 5
imp 24169 89
all 24170
imp 24171 89
imp 24172 24056
imp 24167 24173
+ 22917 546
+ 24175 1
= 24176 17
imp 24177 89
all 24178
imp 24179 89
= 24176 5
imp 24181 89
all 24182
imp 24183 89
imp 123 24184
imp 24180 24185
all 24186
spec 140 23370 2550
spec 24187 264 24188
spec 24174 265 24189
* 256 183
+ 24191 1
= 24192 694
imp 24193 89
all 24194
imp 24195 89
= 24038 24191
imp 24197 89
all 24198
imp 24199 89
* 598 276
= 24052 24201
imp 24202 89
all 24203
imp 24204 89
+ 24201 1
= 24206 5
imp 24207 89
all 24208
imp 24209 89
imp 24210 24056
imp 24205 24211
spec 24187 23366 24188
spec 24212 264 24213
= 23370 23366
= 24037 1
imp 24216 24056
spec 125 23370 2550
spec 24217 23366 24218
= 1 24191
mulS 253 5
law 24221
refl 23366
law 24223
subst 24220 23366 23370 24222 24224
mp 24215 24219 24225
mp 24200 24214 24226
= 1554 256
imp 24228 89
all 24229
imp 24230 89
= 2135 598
imp 24232 89
all 24233
imp 24234 89
= 24206 599
imp 24236 89
all 24237
imp 24238 89
imp 7532 24239
imp 24235 24240
= 4001 546
imp 24242 89
all 24243
imp 24244 89
* 546 17
+ 24246 1
= 24247 2175
imp 24248 89
all 24249
imp 24250 89
imp 123 24251
imp 24245 24252
all 24253
= 2746 127
imp 24255 89
all 24256
imp 24257 89
* 755 17
+ 24259 1
= 24260 163
imp 24261 89
all 24262
imp 24263 89
imp 123 24264
imp 24258 24265
all 24266
all 24267
spec 172 253 2550
spec 24268 253 24269
spec 24254 6 24270
spec 24241 1 24271
spec 107 253 2550
mp 24231 24272 24273
mp 201 24274 2550
mp 24196 24227 24275
mp 24163 24190 24276
= 265 265
spec 24157 17 2550
mp 24278 24279 23926
intro 24280
mp 24159 24277 24281
mp 24042 24154 24282
mp 23998 24036 24283
= 265 262
= 23820 1
imp 24286 24012
spec 125 265 2550
spec 24287 262 24288
= 1 23807
refl 262
law 24291
subst 24290 262 255 2550 24292
subst 24286 255 262 24293 2550
mp 24285 24289 24294
mp 23994 24284 24295
mp 23988 23989 24296
intro 24297
imp 219 89
spec 251 1 2550
spec 250 5 24300
mp 24299 24301 2550
mp 201 24298 24302
intro 24303
dne 24304
intro 24305
intro 24306
intro 24307
gen 24308
gen 24309
gen 24310
gen 24311
gen 24312
gen 24313
mp 275 23982 24314
intro 24315
imp 5714 89
spec 224 5 18510
mp 219 24318 12605
spec 20971 1 20972
subst 5714 1 5 2550 5718
mp 119 24320 24321
mp 123 2550 24322
intro 24323
mp 24317 24319 24324
intro 24325
gen 24326
gen 24327
mp 252 24316 24328
intro 24329
imp 132 89
= 236 235
= 235 7135
imp 24333 7573
imp 19187 24334
= 7135 236
imp 24336 1879
imp 16288 24337
all 24338
spec 241 5 2550
spec 24339 17 24340
spec 24335 1 24341
imp 20807 948
spec 221 17 2550
spec 24343 5 24344
mp 24331 24345 2550
mp 959 24342 24346
* 127 6
= 1 24348
refl 235
law 24350
subst 24349 235 236 2550 24351
mp 24332 24347 24352
subst 1809 5 17 24353 5573
mp 37 2550 24354
intro 24355
= 7135 235
imp 24357 21813
imp 147 24358
* 142 208
= 24360 236
imp 24361 8113
imp 6500 24362
all 24363
spec 241 17 2550
spec 24364 5 24365
spec 24359 1 24366
mp 132 24367 2550
mp 237 24368 2550
mp 37 2550 24369
intro 24370
mp 24331 24356 24371
intro 24372
dne 24373
intro 24374
gen 24375
gen 24376
gen 24377
mp 245 24330 24378
intro 24379
= 20412 0
= 142 143
= 1 2598
refl 3573
law 24384
subst 24383 3573 127 5581 24385
subst 24382 0 1 6443 24386
subst 12476 128 17 2550 24387
intro 24388
= 23372 0
= 17403 0
imp 24391 206
spec 233 64 2550
spec 24392 1 24393
+ 7100 5
= 24395 1
= 1 20816
mulS 1 5
law 24398
refl 20412
law 24400
subst 24397 20412 23372 24399 24401
subst 24396 20412 0 2550 24402
mp 24390 24394 24403
mp 206 24389 24404
intro 24405
+ 24348 20412
+ 24348 0
= 24407 24408
+ 1 20816
= 24410 19244
= 20816 0
imp 24411 24412
+ 1 20821
= 24414 13
= 20821 5
imp 24415 24416
all 24417
spec 46 20412 2550
spec 24418 0 24419
spec 24413 24348 24420
* 142 183
+ 24422 20816
= 24423 1
* 128 6
* 4252 183
= 24426 1
* 17 6
* 127 183
= 24429 1
+ 24422 0
= 1 24431
add0 24348
law 24433
refl 24408
law 24435
subst 24432 24408 24348 24434 24436
= 1 24422
refl 24348
law 24439
subst 24438 24348 24428 2550 24440
subst 24430 24348 24408 24437 24441
* 1 183
= 24426 24443
refl 24425
law 24445
subst 24444 128 17 2550 24446
subst 24427 24428 24408 24442 24447
+ 6881 127
+ 64 24449
+ 1 24450
= 1 24426
* 3564 3550
+ 5 142
* 24454 3528
= 24455 1
+ 1 64
+ 24457 24449
+ 19480 1
+ 5 17403
= 24459 24460
spec 22 64 16754
spec 24461 24449 24462
* 1 3550
* 127 3550
+ 24464 24465
* 5 3528
* 142 3528
+ 24467 24468
= 24469 1
+ 24457 24465
+ 19480 24468
= 24472 24459
= 24468 1
+ 127 6881
spec 9255 6881 9256
+ 5374 163
+ 5367 161
= 24478 1
+ 127 163
+ 142 161
= 24481 143
refl 24480
law 24483
subst 24482 163 6881 7182 24484
= 24478 19759
refl 24477
law 24487
subst 24486 5374 127 5593 24488
subst 24479 24480 24475 24485 24489
* 142 371
+ 5367 1461
= 24491 24492
spec 19547 51 19548
spec 24493 5 24494
subst 24474 24477 24475 24490 24495
subst 24474 24475 24449 24476 24496
refl 24471
law 24498
subst 24473 24465 24449 24497 24499
+ 1 24468
= 24469 24501
= 24467 1
+ 52 64
+ 16804 7100
+ 1 7100
= 24505 24506
refl 24504
law 24508
subst 24507 52 1 16865 24509
spec 16872 5 16873
subst 24503 24504 24457 24510 24511
refl 24466
law 24513
subst 24502 24464 24457 24512 24514
subst 24470 24471 24458 24500 24515
* 24454 1
+ 59 1461
= 24517 24518
spec 79 127 16883
spec 24519 3550 24520
subst 24456 24466 24458 24516 24521
subst 24456 24458 24451 24463 24522
* 3564 6
* 24454 183
= 24525 24517
refl 24524
law 24527
subst 24526 6 3550 19228 24528
spec 9255 1 9256
subst 24444 128 3564 24530 24446
subst 24427 24524 24453 24529 24531
subst 24427 24453 24451 24523 24532
subst 24452 24425 24451 24533 24446
+ 24449 24457
+ 2005 142
+ 24536 19480
= 24537 1
+ 64 127
+ 1 24539
+ 6881 24540
+ 7100 142
+ 5 24542
+ 2005 24543
= 24544 1
+ 6881 24539
+ 1 24546
+ 2005 24542
+ 5 24548
= 24549 8
+ 2005 17403
+ 7100 18663
= 24551 24552
spec 19651 64 19652
spec 24553 127 24554
refl 24547
law 24556
subst 24550 24546 24450 24555 24557
spec 19651 1 19652
spec 18665 24539 24559
subst 24545 24547 24451 24558 24560
+ 127 24457
+ 6881 24562
+ 142 19480
+ 2005 24564
= 24565 18663
= 24564 1
+ 127 64
+ 1 24568
+ 142 7100
+ 5 24570
= 24571 8
spec 9255 64 9256
refl 24569
law 24574
subst 24572 24568 24539 24573 24575
spec 4232 64 17179
subst 24567 24569 24540 24576 24577
refl 24563
law 24579
subst 24566 24562 24540 24578 24580
+ 24536 1
+ 2005 143
= 24582 24583
+ 6839 5
+ 24585 1
= 24586 19648
all 24587
spec 23 6881 2550
spec 24588 127 24589
spec 24584 24457 24590
subst 24538 24563 24541 24581 24591
subst 24538 24541 24451 24561 24592
+ 24449 20412
+ 24536 20816
= 24595 24582
= 20816 1
= 20816 59
subst 24598 6 3550 19228 24401
subst 24597 24464 24457 24512 24599
refl 24594
law 24601
subst 24596 20412 24457 24600 24602
= 24423 24410
= 24422 1
= 24422 1461
subst 24606 6 3550 19228 24440
subst 24605 24465 24449 24497 24607
refl 24407
law 24609
subst 24604 24348 24449 24608 24610
subst 24424 24594 24535 24603 24611
subst 24424 24535 24451 24593 24612
subst 24424 24451 24425 24534 24613
subst 24424 24425 24408 24448 24614
mp 24409 24421 24615
mp 24381 24406 24616
mp 21813 2550 24617
intro 24618
gen 24619
mp 131 2550 24620
intro 24621
dne 24622
intro 24623
intro 24624
gen 24625
gen 24626
gen 24627
mp 242 24380 24628
intro 24629
+ 5 208
= 24631 0
= 208 0
imp 24632 24633
imp 232 24634
all 24635
= 19244 0
imp 24637 8625
ind 232
mp 24638 24639 8641
= 9 0
nz 8
law 24642
= 425 1
+ 17 6
= 1 24645
addS 5 1
law 24647
refl 24631
law 24649
subst 24646 24631 9 24648 24650
subst 24644 24631 0 2550 24651
mp 24641 24643 24652
intro 24653
dne 24654
intro 24655
intro 24656
gen 24657
mp 24636 24640 24658
gen 24659
mp 234 24630 24660
intro 24661
spec 15514 1 15515
spec 7534 5 24663
spec 15860 1 15861
mp 123 24665 2550
mp 202 24666 2550
mp 201 24664 24667
mp 219 24668 2550
mp 15500 15501 24669
intro 24670
dne 24671
intro 24672
intro 24673
gen 24674
gen 24675
mp 230 24662 24676
intro 24677
mp 207 20727 2550
= 254 127
imp 24680 89
all 24681
imp 24682 89
spec 24681 1 2550
+ 253 5
= 24685 1
= 1 148
refl 150
law 24688
subst 24687 150 17 2550 24689
subst 1789 17 150 24690 5442
= 24685 143
+ 51 3564
+ 127 208
+ 142 6
= 1 24695
= 24695 1
+ 142 3550
= 24698 1
+ 51 4252
= 24700 371
refl 4228
law 24702
subst 24701 128 3564 24530 24703
spec 9870 1 9876
subst 24699 4228 24693 24704 24705
= 24695 143
refl 24694
law 24708
subst 24707 208 371 19258 24709
subst 24697 4227 24693 24706 24710
subst 24696 24694 24693 24711 24709
+ 9168 5
= 24713 1
+ 9168 1
= 24715 9869
spec 4293 127 4294
spec 24716 1 24717
subst 24714 4228 24693 24704 24718
= 24685 13
refl 449
law 24721
subst 24720 276 3530 9958 24722
subst 24686 4288 24693 24719 24723
subst 24686 24693 24694 24712 24724
subst 24692 208 5 8792 24725
subst 24686 150 17 24691 24726
mp 7525 24684 24727
intro 24728
mp 24683 2550 24729
intro 24730
gen 24731
mp 211 24679 24732
intro 24733
dne 24734
mp 7528 2550 24735
intro 24736
= 127 128
= 1 3573
refl 3571
law 24740
subst 24739 3571 17 3577 24741
subst 24738 0 1 6443 24742
subst 2479 25 5 2550 24743
mp 37 2550 24744
intro 24745
dne 24746
mp 7528 2550 24747
intro 24748
mp 207 24737 24749
intro 24750
dne 24751
mp 7528 2550 24752
intro 24753
gen 24754
mp 122 2550 24755
intro 24756
dne 24757
intro 24758
intro 24759
gen 24760
gen 24761
mp 226 24678 24762
intro 24763
imp 201 89
= 8 183
imp 24766 89
all 24767
imp 24768 89
imp 24765 24769
all 24770
imp 221 24771
all 24772
imp 112 89
imp 24774 1389
all 24775
ind 221
mp 112 2550 6524
intro 24778
dne 24779
intro 24780
gen 24781
mp 24776 24777 24782
spec 190 1 2550
spec 189 17 24784
spec 24343 1 2550
imp 1124 8335
spec 190 17 2550
spec 24787 1 24788
mp 136 24789 2550
subst 8307 208 5 8792 24790
mp 7528 2550 24791
intro 24792
mp 911 24786 24793
mp 903 24785 24794
subst 20803 208 5 8792 24795
mp 7432 2550 24796
intro 24797
gen 24798
mp 211 24679 24799
intro 24800
dne 24801
mp 24769 2550 24802
intro 24803
spec 112 6 2550
subst 20736 0 1 6443 24805
mp 24769 2550 24806
intro 24807
mp 207 24804 24808
intro 24809
dne 24810
intro 24811
gen 24812
intro 24813
gen 24814
mp 24773 24783 24815
mp 222 24764 24816
intro 24817
imp 24633 89
= 6 208
imp 24820 89
all 24821
imp 24822 89
imp 24819 24823
imp 213 24824
all 24825
imp 8625 89
= 0 208
imp 24828 89
all 24829
imp 24830 89
imp 24827 24831
ind 213
mp 8625 2550 6527
intro 24834
dne 24835
intro 24836
mp 24832 24833 24837
= 208 208
spec 24821 1 2550
refl 208
law 24841
mp 24839 24840 24842
intro 24843
intro 24844
intro 24845
gen 24846
mp 24826 24838 24847
mp 214 24818 24848
intro 24849
mp 201 24664 2550
spec 125 1 2550
spec 124 5 24852
subst 1809 5 1 2550 5573
mp 5714 24853 24854
mp 219 24851 24855
mp 15500 15501 24856
intro 24857
intro 24858
gen 24859
gen 24860
mp 205 24850 24861
intro 24862
nz 1
law 24864
= 24631 5812
+ 1 6
= 24867 19244
= 6 0
imp 24868 24869
+ 1 183
= 24871 13
= 183 5
imp 24872 24873
all 24874
spec 46 208 2550
spec 24875 0 24876
spec 24870 5 24877
= 24645 1
= 1 3571
refl 5812
law 24881
subst 24880 5812 5 5814 24882
subst 19197 5 5812 24883 2550
+ 17 3550
= 24885 1
+ 17 371
= 24887 19206
spec 17020 51 17021
spec 24888 1 24889
subst 24886 4291 19194 19204 24890
= 24645 25
subst 24892 208 371 19258 24650
subst 24879 18165 19194 24891 24893
subst 24879 19194 7 19233 24894
subst 24879 7 5812 24884 24895
mp 24866 24878 24896
mp 24633 24865 24897
mp 89 2550 24898
intro 24899
gen 24900
mp 194 2550 24901
intro 24902
dne 24903
intro 24904
gen 24905
mp 197 24863 24906
intro 24907
spec 8370 1 2550
+ 276 5
= 24910 208
= 1 150
refl 25
law 24913
subst 24912 25 5 2550 24914
subst 1809 5 25 24915 5573
= 24910 1
+ 51 42
s 25
= 1 13150
= 13150 1
+ 42 51
+ 5807 51
= 24923 1
+ 1 3528
spec 18166 17 18168
+ 1 3563
+ 5 3568
= 24928 8
refl 24927
law 24930
subst 24929 3563 3528 3567 24931
+ 5807 1
= 24933 10326
spec 22 17 16754
spec 24934 51 24935
subst 24924 24927 24925 24932 24936
subst 24924 24925 24918 24926 24937
s 42
= 1 24923
+ 42 0
s 24941
+ 5807 0
s 24943
= 24944 208
add0 42
law 24946
refl 24942
law 24948
subst 24945 24941 42 24947 24949
addS 42 0
law 24951
subst 24924 24942 24939 24950 24952
refl 24922
law 24954
subst 24940 24922 24939 24953 24955
= 13150 208
refl 24919
law 24958
subst 24957 25 42 11927 24959
subst 24921 24939 24922 24956 24960
subst 24921 24922 24918 24938 24961
subst 24920 24919 24918 24962 24959
+ 3530 5
= 24964 1
+ 51 150
= 24966 371
refl 19206
law 24968
subst 24967 25 42 11927 24969
spec 4289 1 4295
subst 24965 19206 24918 24970 24971
= 24910 13
refl 184
law 24974
subst 24973 183 3528 3587 24975
subst 24917 19205 24918 24972 24976
subst 24917 24918 24919 24963 24977
subst 24911 25 5 24916 24978
mp 185 24909 24979
intro 24980
mp 8372 2550 24981
intro 24982
gen 24983
mp 122 2550 24984
intro 24985
dne 24986
intro 24987
gen 24988
gen 24989
mp 191 24908 24990
intro 24991
spec 145 1 2550
+ 128 5
= 24994 18
= 4253 128
= 4252 127
imp 24996 24997
= 14957 8
= 14956 5
imp 24999 25000
all 25001
spec 40 128 2550
spec 25002 17 25003
spec 24998 5 25004
+ 4252 17
= 25006 1
+ 1 5807
+ 148 5
= 1 25009
= 25009 1
+ 12172 5
= 25012 1
+ 5 3564
spec 32 127 17036
+ 17 4252
= 25016 25
refl 10326
law 25018
subst 25017 128 3564 24530 25019
+ 12172 1
+ 17 143
= 25021 25022
spec 16718 127 16719
spec 25023 1 25024
subst 25013 10326 25014 25020 25025
subst 25013 25014 25008 25015 25026
= 25009 13
refl 174
law 25029
subst 25028 150 5807 12197 25030
subst 25011 24933 25008 25027 25031
subst 25010 174 25008 25032 25030
+ 3564 5
+ 24454 17
= 25035 1
+ 1 150
+ 5 148
= 25038 8
refl 25037
law 25040
subst 25039 150 5807 12197 25041
+ 24454 1
= 25043 4231
spec 22 127 16754
spec 25044 5 25045
subst 25036 25037 25008 25042 25046
= 25006 42
refl 24994
law 25049
subst 25048 128 3564 24530 25050
subst 25007 25034 25008 25047 25051
subst 25007 25008 174 25033 25052
subst 25007 174 18 2550 25053
mp 24995 25005 25054
mp 129 24993 25055
intro 25056
mp 147 2550 25057
intro 25058
gen 25059
mp 177 2550 25060
intro 25061
dne 25062
intro 25063
gen 25064
gen 25065
gen 25066
mp 182 24992 25067
intro 25068
+ 4530 1
= 25070 161
imp 25071 89
all 25072
imp 25073 89
+ 9003 1
= 25075 4530
imp 25076 89
all 25077
imp 25078 89
+ 6881 1461
+ 4530 25080
= 25081 161
spec 25077 25080 2550
+ 2005 64
+ 9003 25084
= 25085 6787
= 1 16610
refl 1040
law 25088
subst 25087 1040 142 2550 25089
subst 3954 142 1040 25090 5058
* 16610 5
+ 2005 25092
+ 9003 25093
* 16610 1
= 25094 25095
= 1 4252
refl 128
law 25098
subst 25097 128 17 2550 25099
subst 1789 17 128 25100 5442
= 25094 1
+ 6881 6839
+ 3952 25103
+ 64 25104
* 1040 128
* 16610 4252
= 1 25107
= 25107 1
+ 5 255
* 25110 3564
+ 17 597
* 25112 24454
= 25113 1
+ 64 6881
+ 3952 6839
+ 25115 25116
+ 7100 2005
+ 2660 6849
+ 25118 25119
= 25120 1
+ 6881 25116
+ 64 25122
+ 2005 25119
+ 7100 25124
= 25125 17403
+ 2005 5106
+ 2660 18663
= 25127 25128
spec 19651 3952 19652
spec 25129 6839 25130
refl 25123
law 25132
subst 25126 25122 25104 25131 25133
+ 25118 1
= 25135 24552
spec 17513 6881 17514
spec 25136 25116 25137
subst 25121 25123 25105 25134 25138
* 5 3564
* 255 3564
+ 25140 25141
* 17 24454
* 597 24454
+ 25143 25144
= 25145 1
+ 25115 25141
+ 25118 25144
= 25148 25135
= 25144 1
+ 1428 4530
+ 3805 9003
= 25152 1
+ 3952 4530
+ 2660 9003
= 25155 5106
spec 5115 127 5116
refl 25154
law 25158
subst 25156 4530 6839 25157 25159
+ 1 9003
= 25152 25161
refl 25151
law 25163
subst 25162 1428 3952 5117 25164
subst 25153 25154 25116 25160 25165
spec 10186 127 10361
subst 25150 25151 25116 25166 25167
refl 25147
law 25169
subst 25149 25141 25116 25168 25170
+ 1 25144
= 25145 25172
= 25143 1
+ 59 6881
+ 69 2005
= 25176 19502
refl 25175
law 25178
subst 25177 59 64 18719 25179
spec 16820 1 16821
spec 72 127 25181
subst 25174 25175 25115 25180 25182
refl 25142
law 25184
subst 25173 25140 25115 25183 25185
subst 25146 25147 25117 25171 25186
* 25112 1
+ 70 5113
= 25188 25189
* 150 1
+ 877 59
= 25191 25192
all 25193
spec 80 5 2550
spec 25194 255 25195
spec 25190 3564 25196
subst 25114 25142 25117 25187 25197
subst 25114 25117 25105 25139 25198
* 25110 128
* 25112 4252
= 25201 25188
refl 25200
law 25203
subst 25202 128 3564 24530 25204
* 1 4252
= 25107 25206
spec 11995 5 11996
refl 25106
law 25209
subst 25207 1040 25110 25208 25210
subst 25109 25200 25111 25205 25211
subst 25109 25111 25105 25199 25212
subst 25108 25106 25105 25213 25210
+ 3952 6881
+ 64 25215
+ 6839 25216
+ 2660 2005
+ 7100 25218
+ 6849 25219
= 25220 1
+ 6839 25215
+ 64 25222
+ 6849 25218
+ 7100 25224
= 25225 17403
= 25224 1
+ 6839 6881
+ 3952 25228
+ 6849 2005
+ 2660 25230
= 25231 5106
+ 1 6849
= 10105 25233
spec 15 6839 2550
spec 25234 6881 25235
refl 25229
law 25237
subst 25232 25228 25103 25236 25238
+ 6849 5106
+ 2660 10105
= 25240 25241
+ 6954 8
+ 6954 1
+ 5 25244
= 25243 25245
all 25246
spec 34 6839 2550
spec 25247 3952 25248
spec 25242 6881 25249
subst 25227 25229 25104 25239 25250
refl 25223
law 25252
subst 25226 25222 25104 25251 25253
+ 6849 17403
+ 7100 10105
= 25255 25256
spec 25247 64 25248
spec 25257 25215 25258
subst 25221 25223 25105 25254 25259
* 1040 1
+ 6881 25261
+ 6839 25262
+ 6849 25093
= 25264 10105
= 25093 1
+ 64 3952
+ 6881 25267
+ 7100 2660
+ 2005 25269
= 25270 1
+ 6881 3952
+ 64 25272
+ 2005 2660
+ 7100 25274
= 25275 17403
spec 19503 3952 19504
refl 25273
law 25278
subst 25276 25272 25215 25277 25279
spec 24553 3952 24554
subst 25271 25273 25216 25280 25281
= 25093 18663
= 25092 1
* 25110 1
* 25112 5
= 25286 1
+ 59 1428
+ 69 3805
= 25289 1
+ 64 1428
+ 7100 3805
= 25292 17403
refl 25291
law 25294
subst 25293 1428 3952 5117 25295
= 25289 12625
refl 25288
law 25298
subst 25297 59 64 18719 25299
subst 25290 25291 25267 25296 25300
spec 25190 1 25196
subst 25287 25288 25267 25301 25302
= 25092 64
refl 25261
law 25305
subst 25304 1040 25110 25208 25306
subst 25284 25285 25267 25303 25307
refl 25262
law 25309
subst 25283 25261 25267 25308 25310
subst 25266 25268 25216 25282 25311
refl 25263
law 25313
subst 25265 25262 25216 25312 25314
+ 1 25093
= 25094 25316
+ 4530 25262
refl 25318
law 25319
subst 25317 4530 6839 25157 25320
subst 25102 25263 25217 25315 25321
subst 25102 25217 25105 25260 25322
subst 25102 25105 25106 25214 25323
subst 25096 128 17 25101 25324
subst 25086 1040 142 25091 25325
mp 25082 25083 25326
intro 25327
mp 25079 2550 25328
intro 25329
gen 25330
mp 131 2550 25331
intro 25332
dne 25333
mp 25074 2550 25334
intro 25335
gen 25336
mp 146 2550 25337
intro 25338
dne 25339
intro 25340
intro 25341
gen 25342
gen 25343
gen 25344
gen 25345
mp 173 25069 25346
intro 25347
+ 4423 1
= 25349 148
imp 25350 89
all 25351
imp 25352 89
+ 597 142
+ 25354 1
= 25355 4423
imp 25356 89
all 25357
imp 25358 89
+ 4423 8
= 25360 148
spec 25357 8 2550
+ 25354 18
= 25363 3564
+ 16610 1
= 25363 25365
= 25363 1
+ 5 9709
+ 1 25368
+ 1040 128
+ 16610 4252
= 1 25371
= 25371 1
+ 25110 3564
+ 25112 24454
= 25375 1
+ 1 9709
+ 5 25377
spec 32 9709 17036
+ 255 3564
+ 5 25380
+ 597 24454
+ 17 25382
= 25383 25
= 25382 1
+ 1 4423
+ 5 25354
= 25387 8
spec 11995 127 11996
refl 25386
law 25390
subst 25388 4423 9709 25389 25391
+ 545 8
+ 5 3491
= 25393 25394
all 25395
spec 34 255 2550
spec 25396 1 25397
spec 11885 127 25398
subst 25385 25386 25377 25392 25399
refl 25381
law 25401
subst 25384 25380 25377 25400 25402
+ 25112 1
+ 17 8356
= 25404 25405
spec 16718 255 16719
spec 25406 3564 25407
subst 25376 25381 25378 25403 25408
subst 25376 25378 25369 25379 25409
+ 25110 128
+ 25112 4252
= 25412 25404
refl 25411
law 25414
subst 25413 128 3564 24530 25415
+ 1 4252
= 25371 25417
refl 25370
law 25419
subst 25418 1040 25110 25208 25420
subst 25373 25411 25374 25416 25421
subst 25373 25374 25369 25410 25422
subst 25372 25370 25369 25423 25420
+ 9709 13
+ 9807 12328
= 25426 1
+ 1 25110
+ 127 25428
+ 5 25112
+ 142 25430
= 25431 1
+ 127 25110
+ 1 25433
+ 142 25112
+ 5 25435
= 25436 8
+ 142 25
= 25438 25022
spec 9874 5 9875
spec 25439 255 25440
refl 25434
law 25442
subst 25437 25433 25368 25441 25443
spec 4232 25110 17179
subst 25432 25434 25369 25444 25445
+ 255 13
+ 127 25447
+ 597 12328
+ 142 25449
= 25450 143
= 25449 1
+ 1 1040
+ 5 16610
= 25454 8
refl 25453
law 25456
subst 25455 1040 25110 25208 25457
spec 11885 5 25398
subst 25452 25453 25428 25458 25459
refl 25448
law 25461
subst 25451 25447 25428 25460 25462
+ 9807 1
+ 142 8356
= 25464 25465
spec 9892 255 9893
spec 25466 13 25467
subst 25427 25448 25429 25463 25468
subst 25427 25429 25369 25446 25469
+ 9709 8
+ 9807 18
= 25472 25464
refl 25471
law 25474
subst 25473 8 13 12350 25475
+ 1 18
= 25363 25477
refl 25360
law 25479
subst 25478 4423 9709 25389 25480
subst 25367 25471 25425 25476 25481
subst 25367 25425 25369 25470 25482
subst 25367 25369 25370 25424 25483
subst 25366 128 17 25101 25484
subst 25364 1040 142 25091 25485
mp 25361 25362 25486
intro 25487
mp 25359 2550 25488
intro 25489
gen 25490
mp 131 2550 25491
intro 25492
dne 25493
mp 25353 2550 25494
intro 25495
gen 25496
mp 146 2550 25497
intro 25498
dne 25499
intro 25500
intro 25501
gen 25502
gen 25503
gen 25504
gen 25505
mp 160 25348 25506
intro 25507
= 4230 17
spec 8353 8 2550
+ 255 18
= 25511 1
= 25511 13
= 1 14956
subst 25514 4252 127 2550 15081
subst 7753 127 4252 25515 22064
+ 1 24454
+ 14956 5
= 1 25518
= 25518 1
+ 15254 5
= 25521 1
+ 5 8479
spec 32 142 17036
+ 17 1040
= 25525 25
spec 9174 1 9175
refl 4231
law 25528
subst 25526 143 8479 25527 25529
+ 15254 1
+ 17 2601
= 25531 25532
spec 16718 142 16719
spec 25533 1 25534
subst 25522 4231 25523 25530 25535
subst 25522 25523 25517 25524 25536
= 25518 13
spec 9174 5 9175
refl 4253
law 25540
subst 25538 4252 24454 25539 25541
subst 25520 25043 25517 25537 25542
subst 25519 4253 25517 25543 25541
+ 142 13
+ 255 12328
= 25546 1
+ 5 14956
= 25548 8
refl 25417
law 25550
subst 25549 4252 24454 25539 25551
spec 11886 1 11887
spec 9873 5 25553
subst 25547 25417 25517 25552 25554
= 25511 2601
refl 4230
law 25557
subst 25556 8 13 12350 25558
subst 25512 25545 25517 25555 25559
subst 25512 25517 4253 25544 25560
subst 25513 4252 127 25516 25561
subst 25512 128 17 25101 25562
mp 25509 25510 25563
intro 25564
mp 8355 2550 25565
intro 25566
gen 25567
mp 131 2550 25568
intro 25569
dne 25570
mp 16288 2550 25571
intro 25572
gen 25573
mp 131 2550 25574
intro 25575
dne 25576
intro 25577
intro 25578
gen 25579
gen 25580
gen 25581
mp 141 25508 25582
intro 25583
= 5812 1
spec 121 0 2550
= 3571 1
subst 25587 5 1 2550 5814
mp 25585 25586 25588
intro 25589
intro 25590
gen 25591
gen 25592
mp 126 25584 25593
intro 25594
= 19239 208
spec 115 51 2550
= 1 6
subst 25598 208 371 19258 24842
subst 19243 371 208 25599 19241
mp 25596 25597 25600
intro 25601
gen 25602
mp 118 25595 25603
intro 25604
spec 110 1 2550
mp 3 25606 8040
intro 25607
gen 25608
mp 113 25605 25609
intro 25610
= 19244 1
spec 105 0 2550
mp 25612 25613 19248
intro 25614
gen 25615
mp 108 25611 25616
intro 25617
* 1 0
= 25619 0
spec 100 0 2550
mul0 1
law 25622
mp 25620 25621 25623
intro 25624
gen 25625
mp 103 25618 25626
intro 25627
spec 95 1 2550
mp 56 25629 17299
intro 25630
gen 25631
mp 98 25628 25632
intro 25633
spec 90 51 2550
mp 53 25635 16865
intro 25636
gen 25637
mp 93 25634 25638
intro 25639
* 69 208
* 17 236
= 25641 25642
imp 84 25643
all 25644
* 59 0
* 5 25619
= 25646 25647
ind 84
* 69 0
= 25650 1
= 5802 70
= 1 8627
refl 25619
law 25654
subst 25653 25619 0 25623 25655
refl 8627
law 25657
subst 25652 0 25619 25656 25658
= 1 5802
mul0 5
law 25661
subst 25660 8627 0 25662 25658
subst 6518 8627 25647 25659 25663
mul0 59
law 25665
subst 25651 0 25647 25664 25666
mp 25648 25649 25667
* 933 6
= 25669 1
+ 82 69
* 933 5
+ 25672 933
= 25673 1
+ 83 69
+ 19892 933
= 25676 1
+ 59 5
* 17 25678
+ 69 17
* 127 25680
= 25681 877
= 1 24428
mulS 5 1
law 25684
refl 236
law 25686
subst 25683 236 25678 25685 25687
refl 25679
law 25689
subst 25682 25678 236 25688 25690
= 1 25681
* 127 1774
+ 19892 877
= 25693 25694
spec 17577 59 17578
spec 25695 5 25696
subst 25692 25679 25675 25697 25690
subst 25677 25679 25642 25691 25698
= 25673 19006
refl 25671
law 25701
subst 25700 82 83 2550 25702
subst 25674 25675 25642 25699 25703
mulS 69 1
law 25705
subst 25670 25671 25642 25704 25706
intro 25707
gen 25708
mp 25645 25668 25709
gen 25710
gen 25711
mp 87 25640 25712
intro 25713
* 9238 5
= 25715 1
* 1 18
* 5 9238
= 25718 1
+ 6784 64
+ 6881 7100
= 25721 1
+ 70 64
+ 163 7100
= 25724 6478
spec 66 1 2550
spec 65 5 25726
refl 25723
law 25728
subst 25725 64 59 25727 25729
= 25721 24506
spec 65 17 25726
refl 25720
law 25733
subst 25731 6784 70 25732 25734
subst 25722 25723 77 25730 25735
* 5 128
+ 6881 59
= 25737 25738
spec 73 17 16857
spec 25739 5 25740
subst 25719 25720 77 25736 25741
* 9238 1
* 1 9238
= 25743 25744
spec 66 18 2550
spec 25745 1 25746
subst 25716 25717 77 25742 25747
gen 25748
gen 25749
gen 25750
mp 81 25714 25751
intro 25752
* 17 24631
+ 69 235
= 25754 25755
imp 72 25756
all 25757
* 5 19244
+ 59 8627
= 25759 25760
ind 72
* 17 5812
= 25763 1
= 69 1
+ 59 0
+ 69 0
= 25767 1774
refl 25766
law 25769
subst 25768 0 8627 25663 25770
= 1 25767
add0 59
law 25773
subst 25772 25766 59 25774 25770
subst 25765 25766 25760 25771 25775
= 25763 70
refl 25759
law 25778
subst 25777 19244 1 19248 25779
subst 25764 59 25760 25776 25780
mp 25761 25762 25781
* 127 24645
= 25783 1
* 17 9
* 127 425
= 25786 1
+ 68 17
+ 9240 127
= 25789 1
+ 71 17
+ 933 163
+ 25792 127
= 25793 1
+ 70 17
+ 69 25795
+ 163 127
+ 933 25797
= 25798 1833
mulS 17 1
law 25800
subst 24349 235 25795 25801 24351
refl 25796
law 25803
subst 25799 25795 235 25802 25804
+ 25792 1
+ 933 6478
= 25806 25807
+ 8094 1
+ 1864 8
= 25809 25810
all 25811
spec 23 69 2550
spec 25812 70 25813
spec 25808 17 25814
subst 25794 25796 25755 25805 25815
= 25789 3564
refl 25788
law 25818
subst 25817 68 71 2550 25819
subst 25790 25791 25755 25816 25820
mulS 17 8
law 25822
subst 25787 25788 25755 25821 25823
= 25783 877
refl 25754
law 25826
subst 25825 24631 9 24648 25827
subst 25784 25785 25755 25824 25828
intro 25829
gen 25830
mp 25758 25782 25831
gen 25832
gen 25833
mp 75 25753 25834
intro 25835
= 236 23118
imp 65 25837
all 25838
= 25619 48
ind 65
= 8627 1
subst 6463 48 0 6461 6465
subst 25842 0 48 25843 25623
mp 25840 25841 25844
= 24428 1
= 25680 1
+ 64 5
* 6 17
= 1 25849
spec 62 1 2550
spec 61 5 25851
refl 23118
law 25853
subst 25850 23118 25848 25852 25854
= 25680 42
refl 25678
law 25857
subst 25856 59 64 2550 25858
subst 25847 25848 23118 25855 25859
subst 25846 25678 23118 25860 25685
intro 25861
gen 25862
mp 25839 25845 25863
gen 25864
mp 67 25836 25865
intro 25866
* 6 208
+ 236 208
= 25868 25869
imp 61 25870
all 25871
+ 25619 0
= 23253 25873
ind 61
= 23257 1
+ 8627 0
= 1 25877
add0 25619
law 25879
refl 25873
law 25881
subst 25878 25873 25619 25880 25882
subst 6518 25619 25873 25883 25656
subst 25876 0 25873 25884 23261
mp 25874 25875 25885
* 183 6
= 25887 1
+ 8385 183
= 25889 1
+ 60 6
+ 69 5
+ 25892 183
= 25893 1
+ 60 5
s 25895
+ 25892 17
s 25897
= 25898 1
+ 25678 1
s 25900
+ 25680 5
s 25902
= 25903 1
+ 25678 208
+ 25680 6
= 25906 24867
refl 25905
law 25908
subst 25907 25678 236 25688 25909
= 1 25906
addS 25678 1
law 25912
subst 25911 25905 25901 25913 25909
subst 25904 25905 25869 25910 25914
= 25898 208
+ 25892 1
+ 1774 5
= 25917 25918
+ 1023 1
+ 1833 5
= 25920 25921
all 25922
spec 29 59 2550
spec 25923 1 25924
spec 25919 5 25925
refl 25896
law 25927
subst 25916 25895 25900 25926 25928
subst 25899 25901 25869 25915 25929
addS 60 5
law 25931
subst 25894 25896 25869 25930 25932
= 25889 24871
subst 25934 58 60 2550 23382
subst 25890 25891 25869 25933 25935
mulS 6 1
law 25937
subst 25888 23380 25869 25936 25938
intro 25939
gen 25940
mp 25872 25886 25941
gen 25942
mp 63 25867 25943
intro 25944
* 51 208
= 25946 208
imp 56 25947
all 25948
* 51 0
= 25950 0
ind 56
mul0 51
law 25953
mp 25951 25952 25954
* 51 6
= 25956 1
+ 55 51
+ 372 51
= 25959 1
+ 55 0
s 25961
+ 372 0
s 25963
= 25964 1
s 55
= 373 208
refl 25966
law 25968
subst 25967 55 1 2550 25969
= 25964 208
add0 55
law 25972
refl 25962
law 25974
subst 25971 25961 55 25973 25975
subst 25965 25966 208 25970 25976
addS 55 0
law 25978
subst 25960 25962 208 25977 25979
mulS 51 1
law 25981
subst 25957 25958 208 25980 25982
intro 25983
gen 25984
mp 25949 25955 25985
mp 57 25945 25986
intro 25987
= 16804 1
+ 25619 1
+ 8627 5
= 25991 1
= 25991 13
refl 25990
law 25994
subst 25993 25619 0 25623 25995
subst 25992 2 1 8040 25996
mulS 1 0
law 25998
subst 25989 25990 1 25997 25999
gen 26000
mp 54 25988 26001
intro 26002
* 0 208
= 26004 0
imp 49 26005
all 26006
* 0 0
= 26008 0
ind 49
mul0 0
law 26011
mp 26009 26010 26012
* 0 6
= 26014 1
+ 48 0
+ 6462 0
= 26017 1
add0 48
law 26019
subst 26018 48 0 2550 26020
mulS 0 1
law 26022
subst 26015 26016 0 26021 26023
intro 26024
gen 26025
mp 26007 26013 26026
mp 50 26003 26027
intro 26028
= 128 25
imp 26030 21813
= 143 8
imp 26032 8113
all 26033
spec 40 17 2550
spec 26034 5 26035
spec 26031 1 26036
= 150 1
spec 14 5 19240
subst 5808 13 8 26039 2550
subst 26038 42 8 26040 11927
mp 36 26037 26041
intro 26042
gen 26043
gen 26044
gen 26045
mp 47 26029 26046
intro 26047
+ 17 208
= 26049 24631
imp 26050 37
imp 38 26051
all 26052
= 5812 19244
imp 26054 119
ind 38
subst 25587 19244 1 19248 2550
subst 1880 5812 1 26057 24883
intro 26058
mp 26055 26056 26059
= 24919 9
inj 25 8
law 26062
+ 127 6
= 26064 1
subst 26065 24631 9 24648 2550
= 1 26064
addS 17 1
law 26068
refl 26049
law 26070
subst 26067 26049 24919 26069 26071
subst 24921 26049 9 26066 26072
mp 26061 26063 26073
mp 36 2550 26074
intro 26075
intro 26076
gen 26077
mp 26053 26060 26078
gen 26079
gen 26080
mp 41 26048 26081
intro 26082
+ 127 18
= 26084 1
+ 9238 5
= 26086 1
+ 12328 1
+ 9253 1
= 26089 17430
spec 16718 17 16719
spec 26090 1 26091
= 26086 13
spec 3565 5 3566
refl 19
law 26095
subst 26093 18 12328 26094 26096
subst 26087 26088 31 26092 26097
= 1 26086
+ 9238 1
= 26100 17429
spec 4255 5 4256
spec 26101 1 26102
subst 26099 19 20 26103 26096
subst 26085 19 31 26098 26104
gen 26105
gen 26106
gen 26107
mp 35 26083 26108
intro 26109
+ 17 13
+ 150 17
= 1 26112
spec 4255 1 4256
spec 16717 5 26114
refl 26
law 26116
subst 26113 26 26111 26115 26117
= 26084 128
refl 20
law 26120
subst 26119 8 13 12350 26121
subst 26085 26111 26 26118 26122
subst 26087 20 26 26123 26103
gen 26124
gen 26125
gen 26126
mp 30 26110 26127
intro 26128
+ 18 208
+ 17 24631
= 26130 26131
imp 21 26132
all 26133
+ 8 0
+ 5 19244
= 26135 26136
ind 21
+ 18 0
= 26139 1
= 18 25
= 1 5812
refl 19244
law 26143
subst 26142 19244 1 19248 26144
subst 26141 1 19244 26145 22135
add0 8
law 26147
subst 26140 8 26136 26146 26148
mp 26137 26138 26149
+ 9238 6
= 26151 1
s 19
s 26086
= 26154 1
s 20
s 26084
= 26157 1
+ 17 9
+ 127 425
= 26160 128
refl 26159
law 26162
subst 26161 9 24631 24651 26163
= 1 26160
addS 17 8
law 26166
subst 26165 26159 26156 26167 26163
subst 26158 26159 26131 26164 26168
= 26154 208
refl 26153
law 26171
subst 26170 19 20 2550 26172
subst 26155 26156 26131 26169 26173
addS 18 1
law 26175
subst 26152 26153 26131 26174 26176
intro 26177
gen 26178
mp 26134 26150 26179
gen 26180
gen 26181
mp 24 26129 26182
intro 26183
= 24631 19189
imp 14 26185
all 26186
= 19244 2
ind 14
= 1 12382
refl 2
law 26191
subst 26190 2 1 8040 26192
subst 25585 1 2 26193 19248
mp 26188 26189 26194
s 13
= 1 19192
spec 11 1 2550
spec 10 5 26198
subst 26197 19189 26196 26199 19260
= 425 208
refl 9
law 26202
subst 26201 8 13 2550 26203
subst 24644 26196 19189 26200 26204
subst 24879 9 19189 26205 24648
intro 26206
gen 26207
mp 26187 26195 26208
gen 26209
mp 16 26184 26210
intro 26211
+ 6 208
s 24631
= 26213 26214
imp 10 26215
all 26216
+ 208 0
= 26218 19245
ind 10
+ 6 0
= 26221 1
subst 24820 1 19244 26145 24842
add0 208
law 26224
subst 26222 208 19245 26223 26225
mp 26219 26220 26226
+ 183 6
= 26228 1
s 7
s 19195
= 26231 1
s 9
s 425
= 26234 208
refl 26233
law 26236
subst 26235 9 24631 24651 26237
= 26231 208
refl 26230
law 26240
subst 26239 7 9 2550 26241
subst 26232 26233 26214 26238 26242
addS 6 1
law 26244
subst 26229 26230 26214 26243 26245
intro 26246
gen 26247
mp 26217 26227 26248
gen 26249
mp 12 26212 26250
intro 26251
+ 0 208
= 26253 208
imp 3 26254
all 26255
+ 0 0
= 26257 0
ind 3
add0 0
law 26260
mp 26258 26259 26261
+ 0 6
= 26263 1
s 2
s 12382
= 26266 208
refl 26265
law 26268
subst 26267 2 1 2550 26269
addS 0 1
law 26271
subst 26264 26265 208 26270 26272
intro 26273
gen 26274
mp 26256 26262 26275
mp 4 26252 26276"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 1
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 5
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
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
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 10
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 13
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 6
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 1 result4
    (link Peanis.Theory.pa target part4.rest 5 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 3 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 2 result13
    (link Peanis.Theory.pa target part13.rest 10 result14
    (link Peanis.Theory.pa target part14.rest 13 result15
    (link Peanis.Theory.pa target part15.rest 6 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (Nat.succ n9)) + n12) = (n1 + (n5 * n0))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (n1 + (n5 * n0))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n1 + (n5 * n0))) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((n4 * n7) = n2) → False)) → False) → (((((∀ n7 : Nat, (((n4 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n2) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n4) → False)) → False)))) → False)) → False) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3))))))))) → (((∃ n5 : Nat, ((n4 * n5) = n2)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n3)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (∃ n6 : Nat, ((n5 * n6) = n4))))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (Nat.succ n9)) + n12) = (n1 + (n5 * n0)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (n1 + (n5 * n0))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n1 + (n5 * n0))) * n8))) + n6))))))))) → ((∃ n7 : Nat, ((n4 * n7) = n2)) ∧ ((∃ n7 : Nat, ((n4 * n7) = n6)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n2)) → ((∃ n8 : Nat, ((n7 * n8) = n6)) → (∃ n8 : Nat, ((n7 * n8) = n4)))))))))))))))))) :=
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
