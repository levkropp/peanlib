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
  peanis_table% "v n6
s 0
v n0
+ 1 2
v n7
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
* 10 2
= 11 0
imp 12 6
all 13
imp 14 6
v n5
= 11 16
imp 17 6
all 18
imp 19 6
v n1
* 21 2
= 22 4
imp 23 6
all 24
imp 25 6
= 22 0
imp 27 6
all 28
imp 29 6
= 22 16
imp 31 6
all 32
imp 33 6
imp 30 34
imp 26 35
all 36
imp 37 6
imp 20 38
imp 39 6
imp 40 6
imp 15 41
imp 42 6
z
s 44
+ 45 2
* 45 21
s 47
= 46 48
imp 49 6
all 50
imp 51 6
v n2
* 2 48
+ 54 44
= 53 55
imp 56 6
all 57
imp 58 6
imp 59 6
imp 52 60
imp 61 6
s 45
+ 63 2
* 63 21
s 65
= 64 66
imp 67 6
all 68
imp 69 6
* 2 66
+ 71 45
= 53 72
imp 73 6
all 74
imp 75 6
imp 76 6
imp 70 77
imp 78 6
v n3
s 80
s 81
+ 82 2
v n9
= 83 84
imp 85 6
all 86
imp 87 6
s 53
+ 89 2
* 81 10
s 91
= 90 92
imp 93 6
all 94
imp 95 6
* 2 92
+ 97 53
= 16 98
imp 99 6
all 100
imp 101 6
imp 102 6
imp 96 103
imp 104 6
s 21
+ 106 2
* 82 10
s 108
= 107 109
imp 110 6
all 111
imp 112 6
* 2 109
+ 114 21
= 16 115
imp 116 6
all 117
imp 118 6
imp 119 6
imp 113 120
imp 121 6
+ 53 21
s 123
+ 124 2
s 82
* 126 10
s 127
= 125 128
imp 129 6
all 130
imp 131 6
* 2 128
+ 133 123
= 16 134
imp 135 6
all 136
imp 137 6
imp 138 6
imp 132 139
imp 140 6
imp 122 141
imp 105 142
imp 88 143
all 144
all 145
all 146
s 16
+ 148 2
* 1 21
s 150
= 149 151
imp 152 6
all 153
imp 154 6
* 2 151
+ 156 16
= 53 157
imp 158 6
all 159
imp 160 6
imp 161 6
imp 155 162
imp 163 6
imp 164 6
imp 147 165
imp 166 6
imp 167 6
imp 79 168
imp 169 6
imp 170 6
imp 62 171
imp 172 6
imp 173 6
all 174
imp 175 6
imp 176 6
all 177
imp 178 6
v n11
= 83 180
imp 181 6
all 182
imp 183 6
imp 184 143
all 185
all 186
all 187
s 10
+ 189 2
v n8
s 191
* 192 21
s 193
= 190 194
imp 195 6
all 196
imp 197 6
* 2 194
+ 199 10
= 53 200
imp 201 6
all 202
imp 203 6
imp 204 6
imp 198 205
imp 206 6
imp 207 6
imp 188 208
imp 209 6
imp 210 6
imp 79 211
imp 212 6
imp 213 6
imp 62 214
imp 215 6
imp 216 6
all 217
imp 218 6
imp 219 6
all 220
imp 221 6
v n10
= 83 223
imp 224 6
all 225
imp 226 6
imp 227 143
all 228
all 229
all 230
+ 81 2
s 4
* 233 21
s 234
= 232 235
imp 236 6
all 237
imp 238 6
* 2 235
+ 240 80
= 53 241
imp 242 6
all 243
imp 244 6
imp 245 6
imp 239 246
imp 247 6
imp 248 6
imp 231 249
imp 250 6
imp 251 6
imp 79 252
imp 253 6
imp 254 6
imp 62 255
imp 256 6
imp 257 6
all 258
imp 259 6
imp 260 6
all 261
imp 262 6
* 80 2
= 264 53
imp 265 6
all 266
imp 267 6
= 264 21
imp 269 6
all 270
imp 271 6
= 22 80
imp 273 6
all 274
imp 275 6
= 22 53
imp 277 6
all 278
imp 279 6
= 22 10
imp 281 6
all 282
imp 283 6
imp 280 284
imp 276 285
all 286
imp 287 6
imp 272 288
imp 289 6
imp 290 6
imp 268 291
imp 292 6
imp 263 293
imp 222 294
imp 179 295
imp 43 296
imp 9 297
all 298
all 299
all 300
all 301
all 302
all 303
all 304"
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
= 246 5
imp 247 89
all 248
imp 249 89
imp 250 212
all 251
= 246 6
imp 253 89
all 254
imp 255 89
all 256
s 127
= 7 258
imp 259 89
all 260
imp 261 89
* 258 1
+ 263 5
= 264 17
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 271 89
all 272
imp 273 89
all 274
all 275
= 7 127
imp 277 89
all 278
imp 279 89
+ 69 1
= 281 127
imp 282 89
imp 280 283
imp 284 89
imp 285 89
all 286
imp 287 89
imp 288 89
all 289
imp 290 89
imp 250 291
all 292
all 293
* 51 5
s 295
= 246 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 0
= 17 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
s 51
+ 310 1
* 310 5
s 312
= 311 313
imp 314 89
all 315
imp 316 89
* 1 313
+ 318 51
= 17 319
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
s 258
+ 327 1
= 328 0
imp 329 89
all 330
imp 331 89
* 258 142
s 333
= 184 334
imp 335 89
all 336
imp 337 89
v n5
* 1 334
+ 340 17
= 339 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 338 346
imp 347 89
* 327 142
s 349
= 7 350
imp 351 89
all 352
imp 353 89
* 1 350
+ 355 5
= 339 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 354 361
imp 362 89
s 18
+ 364 1
s 327
* 366 142
s 367
= 365 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 18
= 339 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 363 381
imp 348 382
imp 332 383
all 384
all 385
all 386
imp 309 89
imp 387 388
imp 389 89
imp 390 89
imp 326 391
imp 392 89
imp 393 89
imp 309 394
imp 395 89
imp 396 89
all 397
imp 398 89
imp 399 89
all 400
imp 401 89
= 328 51
imp 403 89
all 404
imp 405 89
imp 406 383
all 407
all 408
all 409
imp 326 89
imp 410 411
imp 412 89
imp 413 89
imp 326 414
imp 415 89
imp 416 89
imp 309 417
imp 418 89
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
* 183 127
s 426
= 7 427
imp 428 89
all 429
imp 430 89
* 427 1
+ 432 5
= 433 142
imp 434 89
all 435
imp 436 89
imp 437 89
imp 431 438
imp 439 89
* 1 427
+ 441 5
= 142 442
imp 443 89
all 444
imp 445 89
imp 446 89
imp 431 447
imp 448 89
imp 440 449
all 450
all 451
all 452
all 453
imp 449 89
all 455
imp 456 89
all 457
all 458
all 459
= 246 17
imp 461 89
all 462
imp 463 89
= 246 69
imp 465 89
all 466
imp 467 89
imp 250 468
imp 464 469
all 470
all 471
* 127 1
= 473 17
imp 474 89
all 475
imp 476 89
= 473 69
imp 478 89
all 479
imp 480 89
imp 477 481
all 482
all 483
all 484
imp 188 123
all 486
all 487
= 25 69
imp 489 89
all 490
imp 491 89
imp 250 492
all 493
all 494
= 8 127
imp 496 89
all 497
imp 498 89
= 59 17
imp 500 89
all 501
imp 502 89
imp 499 503
imp 250 504
all 505
imp 136 89
imp 506 507
imp 508 89
imp 509 89
imp 250 510
imp 511 89
imp 512 89
all 513
imp 514 89
all 515
all 516
* 5 5
* 5 518
s 519
= 58 520
imp 521 89
all 522
imp 523 89
imp 250 524
all 525
* 127 17
* 527 59
* 163 70
= 528 529
all 530
all 531
all 532
all 533
= 246 142
imp 535 89
all 536
imp 537 89
= 8 142
imp 539 89
all 540
imp 541 89
= 59 339
imp 543 89
all 544
imp 545 89
imp 542 546
imp 250 547
all 548
= 25 127
imp 550 89
all 551
imp 552 89
= 7 17
imp 554 89
all 555
imp 556 89
* 183 339
s 558
* 559 5
* 258 339
s 561
* 562 1
s 563
= 560 564
imp 565 89
all 566
imp 567 89
imp 568 89
all 569
imp 570 89
imp 557 571
imp 553 572
imp 549 573
imp 538 574
all 575
all 576
all 577
all 578
s 70
* 5 580
+ 581 1
* 17 582
s 583
s 69
* 585 580
= 584 586
all 587
all 588
all 589
= 59 127
imp 591 89
all 592
imp 593 89
imp 219 594
imp 250 595
all 596
* 6 142
s 598
* 599 1
* 334 17
s 601
= 600 602
imp 603 89
all 604
imp 605 89
imp 280 606
all 607
imp 608 89
all 609
imp 610 89
imp 597 611
imp 464 612
all 613
all 614
s 263
+ 527 5
* 616 617
+ 17 618
* 1 617
+ 620 17
* 621 258
+ 622 5
= 619 623
all 624
all 625
all 626
all 627
* 334 1
= 629 5
imp 630 89
all 631
imp 632 89
+ 339 5
= 634 341
imp 635 89
all 636
imp 637 89
imp 638 89
imp 338 639
imp 640 89
imp 633 641
imp 348 642
all 643
all 644
all 645
all 646
all 647
= 246 127
imp 649 89
all 650
imp 651 89
= 59 142
imp 653 89
all 654
imp 655 89
imp 499 656
imp 250 657
all 658
= 5 341
imp 660 89
all 661
imp 662 89
imp 663 89
imp 338 664
imp 665 89
= 184 339
imp 667 89
all 668
imp 669 89
v n6
* 183 671
s 672
= 7 673
imp 674 89
all 675
imp 676 89
v n7
* 1 673
+ 679 5
= 678 680
imp 681 89
all 682
imp 683 89
imp 684 89
imp 677 685
imp 686 89
= 127 680
imp 688 89
all 689
imp 690 89
imp 691 89
imp 677 692
imp 693 89
imp 687 694
imp 670 695
all 696
all 697
imp 698 89
imp 666 699
imp 700 89
imp 701 89
all 702
imp 703 89
imp 499 704
imp 659 705
imp 652 706
all 707
all 708
all 709
all 710
imp 449 542
all 712
all 713
all 714
all 715
imp 215 557
all 717
all 718
s 142
+ 720 1
s 339
= 721 722
imp 723 89
all 724
imp 725 89
* 720 5
+ 727 127
= 728 339
* 720 1
+ 730 17
= 731 339
imp 732 219
imp 729 733
imp 726 734
all 735
all 736
all 737
all 738
all 739
all 740
= 184 258
imp 742 89
all 743
imp 744 89
+ 263 17
= 746 142
imp 747 89
all 748
imp 749 89
imp 750 89
imp 745 751
imp 752 89
= 264 142
imp 754 89
all 755
imp 756 89
imp 757 89
imp 262 758
imp 759 89
imp 760 119
imp 753 761
all 762
all 763
all 764
all 765
imp 449 440
all 767
all 768
all 769
all 770
= 7 334
imp 772 89
all 773
imp 774 89
+ 340 5
= 339 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 775 781
imp 782 89
imp 783 119
imp 348 784
all 785
all 786
all 787
all 788
all 789
= 143 5
imp 791 89
all 792
imp 793 89
* 183 142
s 795
= 7 796
imp 797 89
all 798
imp 799 89
* 1 796
+ 801 5
= 127 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 800 807
imp 808 89
imp 687 809
imp 670 810
all 811
all 812
imp 813 89
all 814
imp 815 89
imp 794 816
imp 506 817
imp 250 818
all 819
all 820
all 821
all 822
+ 258 1
s 727
= 824 825
imp 826 89
all 827
imp 828 89
* 1 825
+ 830 127
= 17 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 829 836
imp 837 89
= 184 671
imp 839 89
all 840
imp 841 89
* 183 678
s 843
= 7 844
imp 845 89
all 846
imp 847 89
v n8
* 1 844
+ 850 5
= 849 851
imp 852 89
all 853
imp 854 89
imp 855 89
imp 848 856
imp 857 89
imp 858 449
imp 842 859
all 860
all 861
imp 862 89
imp 838 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 868 89
all 869
imp 870 89
all 871
all 872
all 873
all 874
* 183 849
s 876
= 7 877
imp 878 89
all 879
imp 880 89
v n9
* 1 877
+ 883 5
= 882 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 881 889
imp 890 89
imp 891 687
imp 670 892
all 893
all 894
= 184 127
imp 896 89
all 897
imp 898 89
= 339 802
imp 900 89
all 901
imp 902 89
imp 903 89
imp 800 904
imp 905 89
imp 906 687
imp 899 907
imp 895 908
all 909
all 910
all 911
all 912
all 913
all 914
all 915
s 678
= 328 917
imp 918 89
all 919
imp 920 89
imp 921 383
all 922
all 923
all 924
s 720
* 926 5
s 927
= 824 928
imp 929 89
all 930
imp 931 89
* 1 928
+ 933 127
= 17 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 932 939
imp 940 89
imp 941 89
imp 925 942
imp 943 89
imp 944 89
imp 326 945
imp 946 89
imp 947 89
imp 309 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 953 89
all 954
imp 955 89
= 328 849
imp 957 89
all 958
imp 959 89
imp 960 383
all 961
all 962
all 963
* 722 5
s 965
= 824 966
imp 967 89
all 968
imp 969 89
* 1 966
+ 971 127
= 17 972
imp 973 89
all 974
imp 975 89
imp 976 89
imp 970 977
imp 978 89
imp 979 89
imp 964 980
imp 981 89
imp 982 89
imp 326 983
imp 984 89
imp 985 89
imp 309 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 991 89
all 992
imp 993 89
s 849
s 995
= 328 996
imp 997 89
all 998
imp 999 89
imp 1000 383
all 1001
all 1002
all 1003
+ 127 142
s 1005
+ 1006 1
s 722
s 1008
* 1009 5
s 1010
= 1007 1011
imp 1012 89
all 1013
imp 1014 89
* 1 1011
+ 1016 1005
= 17 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1015 1022
imp 1023 89
imp 1024 89
imp 1004 1025
imp 1026 89
imp 1027 89
imp 326 1028
imp 1029 89
imp 1030 89
imp 309 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
imp 994 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
imp 956 1045
all 1046
all 1047
imp 956 89
all 1049
imp 1050 89
all 1051
= 328 678
imp 1053 89
all 1054
imp 1055 89
imp 1056 383
all 1057
all 1058
all 1059
imp 838 89
imp 1060 1061
imp 1062 89
imp 1063 89
imp 326 1064
imp 1065 89
imp 1066 89
imp 309 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
all 1078
= 824 296
imp 1080 89
all 1081
imp 1082 89
+ 301 127
= 17 1084
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1083 1089
imp 1090 89
imp 1091 89
imp 387 1092
imp 1093 89
imp 1094 89
imp 326 1095
imp 1096 89
imp 1097 89
imp 309 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 206
all 1107
= 824 313
imp 1109 89
all 1110
imp 1111 89
+ 318 127
= 17 1113
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
imp 1112 1118
imp 1119 89
imp 1120 89
imp 410 1121
imp 1122 89
imp 1123 89
imp 326 1124
imp 1125 89
imp 1126 89
imp 309 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
= 1 51
imp 1135 1136
all 1137
s 917
= 328 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 383
all 1144
all 1145
all 1146
s 926
* 1148 5
s 1149
= 824 1150
imp 1151 89
all 1152
imp 1153 89
* 1 1150
+ 1155 127
= 17 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1154 1161
imp 1162 89
imp 1163 89
imp 1147 1164
imp 1165 89
imp 1166 89
imp 326 1167
imp 1168 89
imp 1169 89
imp 309 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
= 328 882
imp 1179 89
all 1180
imp 1181 89
imp 1182 383
all 1183
all 1184
all 1185
s 671
* 1187 5
s 1188
= 721 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 142
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 326 1206
imp 1207 89
imp 1208 89
imp 309 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
s 882
= 328 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 383
all 1223
all 1224
all 1225
s 1187
* 1227 5
s 1228
= 824 1229
imp 1230 89
all 1231
imp 1232 89
* 1 1229
+ 1234 127
= 17 1235
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
imp 1233 1240
imp 1241 89
imp 1242 89
imp 1226 1243
imp 1244 89
imp 1245 89
imp 326 1246
imp 1247 89
imp 1248 89
imp 309 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
= 17 8
imp 1258 89
imp 1257 1259
imp 1260 89
imp 1261 89
imp 1217 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1178 1270
all 1271
all 1272
= 721 966
imp 1274 89
all 1275
imp 1276 89
+ 971 142
= 17 1278
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 1277 1283
imp 1284 89
imp 1285 89
imp 964 1286
imp 1287 89
imp 1288 89
imp 326 1289
imp 1290 89
imp 1291 89
imp 309 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 994 119
imp 1300 1301
all 1302
all 1303
= 328 995
imp 1305 89
all 1306
imp 1307 89
imp 1308 383
all 1309
all 1310
all 1311
* 1008 5
s 1313
= 721 1314
imp 1315 89
all 1316
imp 1317 89
* 1 1314
+ 1319 142
= 17 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1318 1325
imp 1326 89
imp 1327 89
imp 1312 1328
imp 1329 89
imp 1330 89
imp 326 1331
imp 1332 89
imp 1333 89
imp 309 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
= 824 1314
imp 1343 89
all 1344
imp 1345 89
+ 1319 127
= 17 1347
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
imp 1346 1352
imp 1353 89
imp 1354 89
imp 1312 1355
imp 1356 89
imp 1357 89
imp 326 1358
imp 1359 89
imp 1360 89
imp 309 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 119
imp 1342 1370
all 1371
all 1372
imp 1373 89
imp 1304 1374
imp 1375 89
all 1376
all 1304
imp 594 503
imp 656 1379
all 1380
imp 1381 89
imp 503 1382
imp 1383 89
imp 1384 89
imp 594 1385
imp 1386 89
imp 656 503
imp 594 1388
all 1389
imp 1390 89
imp 594 1391
imp 1392 89
imp 1393 89
imp 503 1394
imp 1395 89
imp 1387 1396
all 1397
all 1398
all 1399
imp 231 89
all 1401
imp 1402 89
imp 1403 206
all 1404
= 473 18
imp 1406 89
all 1407
imp 1408 89
= 473 5
imp 1410 89
all 1411
imp 1412 89
imp 1409 1413
imp 477 1414
all 1415
all 1416
all 1417
imp 1409 477
imp 1413 1419
all 1420
all 1421
all 1422
+ 17 163
+ 0 473
= 1424 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
= 70 5
imp 1433 89
all 1434
imp 1435 89
imp 1432 1436
all 1437
all 1438
* 339 5
+ 142 1440
* 339 1
+ 127 1442
= 1441 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
+ 127 1440
+ 17 1442
= 1451 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
= 1441 1452
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1459 1466
imp 1450 1467
all 1468
all 1469
all 1470
all 1471
* 142 5
+ 127 1473
* 142 1
+ 17 1475
= 1474 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
+ 17 1473
+ 127 1475
= 1484 1485
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1483 1492
all 1493
all 1494
all 1495
= 1475 127
imp 1497 89
all 1498
imp 1499 89
imp 1483 1459
imp 1500 1501
all 1502
all 1503
all 1504
all 1505
imp 1436 1432
all 1507
all 1508
imp 546 503
imp 656 1510
all 1511
imp 1512 89
imp 656 1513
imp 1514 89
imp 1515 89
imp 594 1516
imp 1517 89
imp 594 1510
all 1519
imp 1520 89
imp 656 1521
imp 1522 89
imp 1523 89
imp 503 1524
imp 1525 89
imp 1518 1526
imp 1450 1527
all 1528
all 1529
all 1530
all 1531
+ 142 127
s 1533
+ 1534 1
= 1535 1011
imp 1536 89
all 1537
imp 1538 89
+ 1016 1533
= 17 1540
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
imp 1539 1545
imp 1546 89
imp 1547 89
imp 1004 1548
imp 1549 89
imp 1550 89
imp 326 1551
imp 1552 89
imp 1553 89
imp 309 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1369 1562
imp 1300 1563
all 1564
all 1565
all 1566
+ 722 1
= 1568 1189
imp 1569 89
all 1570
imp 1571 89
+ 1194 339
= 17 1573
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
imp 1572 1578
imp 1579 89
imp 1580 89
imp 1186 1581
imp 1582 89
imp 1583 89
imp 326 1584
imp 1585 89
imp 1586 89
imp 309 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
= 721 1229
imp 1596 89
all 1597
imp 1598 89
+ 1234 142
= 17 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1599 1605
imp 1606 89
imp 1607 89
imp 1226 1608
imp 1609 89
imp 1610 89
imp 326 1611
imp 1612 89
imp 1613 89
imp 309 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
s 1218
= 328 1623
imp 1624 89
all 1625
imp 1626 89
imp 1627 383
all 1628
all 1629
all 1630
s 1227
* 1632 5
s 1633
= 824 1634
imp 1635 89
all 1636
imp 1637 89
* 1 1634
+ 1639 127
= 17 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 1638 1645
imp 1646 89
imp 1647 89
imp 1631 1648
imp 1649 89
imp 1650 89
imp 326 1651
imp 1652 89
imp 1653 89
imp 309 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
= 1 18
imp 1662 1663
imp 1622 1664
imp 1595 1665
all 1666
all 1667
all 1668
all 1669
v n11
+ 1671 849
s 1672
= 328 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 383
all 1678
all 1679
all 1680
* 678 142
* 671 127
+ 1682 1683
s 1684
+ 1685 1
+ 849 339
s 1687
s 1688
* 1689 5
s 1690
= 1686 1691
imp 1692 89
all 1693
imp 1694 89
* 1 1691
+ 1696 1684
= 17 1697
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 1695 1702
imp 1703 89
imp 1704 89
imp 1681 1705
imp 1706 89
imp 1707 89
imp 326 1708
imp 1709 89
imp 1710 89
imp 309 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
s 1673
= 328 1720
imp 1721 89
all 1722
imp 1723 89
imp 1724 383
all 1725
all 1726
all 1727
* 678 127
* 671 1533
+ 1729 1730
s 1731
+ 1732 1
s 1689
* 1734 5
s 1735
= 1733 1736
imp 1737 89
all 1738
imp 1739 89
* 1 1736
+ 1741 1731
= 17 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
imp 1740 1747
imp 1748 89
imp 1749 89
imp 1728 1750
imp 1751 89
imp 1752 89
imp 326 1753
imp 1754 89
imp 1755 89
imp 309 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 1719 1765
imp 1766 89
imp 1369 1767
imp 1300 1768
all 1769
all 1770
all 1771
imp 1369 1772
imp 1300 1773
all 1774
all 1775
all 1776
imp 503 503
imp 102 1778
all 1779
imp 1780 89
imp 92 1781
imp 1782 89
imp 1783 89
imp 102 1784
imp 1785 89
all 1786
= 17 0
= 1 127
imp 1788 1789
+ 473 5
= 1791 142
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 280 1796
imp 1797 89
imp 652 1798
imp 1799 89
imp 1790 1800
imp 1801 89
imp 285 1802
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
imp 557 1816
imp 1817 89
imp 464 1818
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
+ 527 1
= 1833 142
imp 1834 89
imp 1832 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 652 1840
imp 1841 89
imp 1828 1842
imp 1843 89
imp 285 1844
all 1845
all 1846
all 1847
all 1848
imp 1808 206
imp 464 288
imp 1851 89
imp 1850 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
all 1857
all 1858
= 824 339
imp 1860 89
all 1861
imp 1862 89
* 142 127
+ 1864 17
= 1865 339
imp 1866 89
imp 1863 1867
imp 1868 89
= 7 339
imp 1870 89
all 1871
imp 1872 89
+ 1473 1
= 1874 339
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
imp 1802 285
imp 1844 1892
imp 652 1893
all 1894
all 1895
all 1896
all 1897
imp 1802 282
imp 1844 1899
all 1900
all 1901
all 1902
all 1903
+ 142 473
= 1424 1905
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
+ 1475 17
= 1924 127
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 1923 1929
imp 1930 89
imp 538 1931
imp 1932 89
imp 1919 1933
imp 1934 89
imp 546 1388
all 1936
imp 1937 89
imp 594 1938
imp 1939 89
imp 1940 89
imp 656 1941
imp 1942 89
imp 1526 1943
imp 1935 1944
all 1945
all 1946
all 1947
all 1948
imp 1387 89
all 1950
imp 1951 89
imp 553 1952
all 1953
all 1954
all 1955
all 1952
all 1957
imp 1436 1413
imp 477 1959
all 1960
all 1961
all 1962
* 527 1
= 1964 163
imp 1965 89
all 1966
imp 1967 89
imp 1436 1968
all 1969
all 1970
all 1971
imp 1788 89
imp 1968 1436
imp 1973 1974
all 1975
all 1976
all 1977
= 473 339
imp 1979 89
all 1980
imp 1981 89
= 473 142
imp 1983 89
all 1984
imp 1985 89
= 59 671
imp 1987 89
all 1988
imp 1989 89
imp 546 656
imp 1990 1991
all 1992
imp 1993 89
imp 1986 1994
imp 1995 89
imp 1996 89
imp 1982 1997
imp 1998 89
* 17 339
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
imp 119 1436
all 2023
all 2024
imp 503 1136
imp 594 2026
all 2027
= 55 17
imp 2029 89
all 2030
imp 2031 89
= 59 51
imp 2033 89
all 2034
imp 2035 89
imp 503 2036
imp 594 2037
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
imp 594 1136
imp 503 2049
all 2050
= 59 527
imp 2052 89
all 2053
imp 2054 89
imp 2055 594
imp 594 2055
imp 2057 89
imp 2056 2058
imp 2059 89
imp 2051 2060
all 2061
all 2062
all 2063
imp 656 2026
all 2065
imp 2028 2066
imp 477 2067
all 2068
all 2069
all 2070
imp 546 2049
all 2072
= 59 1864
imp 2074 89
all 2075
imp 2076 89
imp 2077 503
imp 546 2078
all 2079
imp 2080 89
imp 2055 2081
imp 2082 89
imp 2083 89
imp 656 2084
imp 2085 89
imp 1943 2086
imp 2073 2087
all 2088
all 2089
all 2090
all 2091
imp 207 123
imp 1436 2093
all 2094
all 2095
= 48 5
imp 2097 89
all 2098
imp 2099 89
imp 2100 206
all 2101
imp 503 119
imp 1436 2103
all 2104
all 2105
imp 2036 1136
all 2107
imp 2028 2051
all 2109
all 2110
imp 656 1136
imp 594 2112
all 2113
imp 503 2112
all 2115
imp 2114 2116
imp 1483 2117
all 2118
all 2119
all 2120
imp 1369 2028
imp 1300 2122
all 2123
all 2124
all 2125
= 328 1671
imp 2127 89
all 2128
imp 2129 89
imp 2130 383
all 2131
all 2132
all 2133
+ 1187 1
* 995 5
s 2136
= 2135 2137
imp 2138 89
all 2139
imp 2140 89
* 1 2137
+ 2142 671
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
imp 326 2154
imp 2155 89
imp 2156 89
imp 309 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
v n10
= 328 2166
imp 2167 89
all 2168
imp 2169 89
imp 2170 383
all 2171
all 2172
all 2173
* 917 5
s 2175
= 1568 2176
imp 2177 89
all 2178
imp 2179 89
* 1 2176
+ 2181 339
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
imp 326 2193
imp 2194 89
imp 2195 89
imp 309 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
+ 2166 1671
= 328 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 383
all 2210
all 2211
all 2212
+ 678 849
s 2214
* 2215 5
s 2216
= 721 2217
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
imp 326 2234
imp 2235 89
imp 2236 89
imp 309 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 546 1379
all 2246
imp 2247 89
imp 503 2248
imp 2249 89
imp 2250 89
imp 656 2251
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
* 678 2264
+ 1671 2265
= 328 2266
imp 2267 89
all 2268
imp 2269 89
imp 2270 383
all 2271
all 2272
all 2273
* 142 882
+ 849 2275
s 2276
* 2277 5
s 2278
= 824 2279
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
imp 326 2296
imp 2297 89
imp 2298 89
imp 309 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 503 656
imp 1990 2308
all 2309
imp 2310 89
imp 1413 2311
imp 2312 89
imp 2313 89
imp 1982 2314
imp 2315 89
imp 2307 2316
all 2317
all 2318
imp 1387 2319
imp 1217 2320
imp 2204 2321
all 2322
all 2323
all 2324
all 2325
all 2326
= 70 142
imp 2328 89
all 2329
imp 2330 89
= 70 127
imp 2332 89
all 2333
imp 2334 89
imp 656 594
imp 546 2336
all 2337
imp 2338 89
imp 2335 2339
imp 2340 89
imp 2341 89
imp 2331 2342
imp 2343 89
imp 1943 119
imp 2344 2345
all 2346
all 2347
all 2348
all 2349
= 2135 678
imp 2351 89
all 2352
imp 2353 89
= 1475 671
imp 2355 89
all 2356
imp 2357 89
= 1475 339
imp 2359 89
all 2360
imp 2361 89
= 59 678
imp 2363 89
all 2364
imp 2365 89
imp 1990 546
imp 2366 2367
all 2368
imp 2369 89
imp 2362 2370
imp 2371 89
imp 2372 89
imp 2358 2373
imp 2374 89
= 721 2137
imp 2376 89
all 2377
imp 2378 89
+ 2142 142
= 17 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2379 2385
imp 2386 89
imp 2387 89
imp 2134 2388
imp 2389 89
imp 2390 89
imp 326 2391
imp 2392 89
imp 2393 89
imp 309 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
= 824 2176
imp 2403 89
all 2404
imp 2405 89
+ 2181 127
= 17 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 2406 2412
imp 2413 89
imp 2414 89
imp 2174 2415
imp 2416 89
imp 2417 89
imp 326 2418
imp 2419 89
imp 2420 89
imp 309 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 594 2308
all 2430
imp 2431 89
imp 1413 2432
imp 2433 89
imp 2434 89
imp 477 2435
imp 2436 89
imp 2429 2437
imp 2402 2438
imp 1595 2439
imp 2375 2440
imp 2354 2441
all 2442
all 2443
all 2444
all 2445
all 2446
all 2447
= 2135 917
imp 2449 89
all 2450
imp 2451 89
imp 2452 2441
all 2453
all 2454
all 2455
all 2456
all 2457
all 2458
imp 2448 2459
all 2460
= 2135 0
imp 2462 89
all 2463
imp 2464 89
imp 2465 2441
all 2466
all 2467
all 2468
all 2469
all 2470
all 2471
ind 2448
= 2135 671
imp 2474 89
all 2475
imp 2476 89
hyp
spec 196 339 2478
= 2 671
imp 2480 89
all 2481
imp 2482 89
+ 917 1
= 2484 0
imp 2485 89
all 2486
imp 2487 89
= 2484 5
imp 2489 89
all 2490
imp 2491 89
imp 112 2492
imp 2488 2493
+ 995 1
= 2495 17
imp 2496 89
all 2497
imp 2498 89
= 2495 5
imp 2500 89
all 2501
imp 2502 89
imp 123 2503
imp 2499 2504
all 2505
spec 140 722 2478
spec 2506 0 2507
spec 2494 339 2508
mp 2465 2509 2478
spec 112 339 2478
mp 2483 2510 2511
mp 2477 2479 2512
intro 2513
dne 2514
intro 2515
intro 2516
intro 2517
intro 2518
intro 2519
gen 2520
gen 2521
gen 2522
gen 2523
gen 2524
gen 2525
mp 2472 2473 2526
= 339 0
imp 2528 89
= 7 849
imp 2530 89
all 2531
imp 2532 89
* 678 5
+ 2534 1
= 2535 671
imp 2536 89
imp 2533 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
= 246 671
imp 2545 89
all 2546
imp 2547 89
= 281 678
imp 2549 89
imp 280 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 250 2558
spec 293 142 2478
spec 2559 339 2560
= 0 339
imp 2562 89
= 0 1
imp 2564 89
imp 2565 250
imp 112 2566
spec 225 0 2478
spec 2567 339 2568
mp 2483 2569 2511
refl 0
law 2571
subst 206 0 339 2478 2572
mp 2528 2478 2573
intro 2574
mp 2563 2570 2575
mp 2548 2561 2576
= 1475 17
imp 2578 89
all 2579
imp 2580 89
imp 594 546
imp 656 2582
all 2583
imp 2584 89
imp 2581 2585
imp 2586 89
imp 2587 89
imp 1500 2588
imp 2589 89
= 1442 142
imp 2591 89
all 2592
imp 2593 89
= 1442 127
imp 2595 89
all 2596
imp 2597 89
imp 656 1990
imp 546 2599
all 2600
imp 2601 89
imp 2598 2602
imp 2603 89
imp 2604 89
imp 2594 2605
imp 2606 89
spec 1078 1 2478
* 671 1
= 2609 339
imp 2610 89
all 2611
imp 2612 89
= 2609 142
imp 2614 89
all 2615
imp 2616 89
imp 546 2366
imp 1990 2618
all 2619
imp 2620 89
imp 2617 2621
imp 2622 89
imp 2623 89
imp 2613 2624
imp 2625 89
v n14
* 849 2627
+ 678 2628
= 328 2629
imp 2630 89
all 2631
imp 2632 89
imp 2633 383
all 2634
all 2635
all 2636
* 339 1671
+ 142 2638
s 2639
* 2640 5
s 2641
= 2135 2642
imp 2643 89
all 2644
imp 2645 89
* 1 2642
+ 2647 671
= 17 2648
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
imp 2646 2653
imp 2654 89
imp 2655 89
imp 2637 2656
imp 2657 89
imp 2658 89
imp 326 2659
imp 2660 89
imp 2661 89
imp 309 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
v n15
* 882 2671
+ 849 2672
= 328 2673
imp 2674 89
all 2675
imp 2676 89
imp 2677 383
all 2678
all 2679
all 2680
* 671 2264
+ 339 2682
s 2683
* 2684 5
s 2685
= 824 2686
imp 2687 89
all 2688
imp 2689 89
* 1 2686
+ 2691 127
= 17 2692
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 2690 2697
imp 2698 89
imp 2699 89
imp 2681 2700
imp 2701 89
imp 2702 89
imp 326 2703
imp 2704 89
imp 2705 89
imp 309 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
* 678 1
= 2715 671
imp 2716 89
all 2717
imp 2718 89
= 2715 5
imp 2720 89
all 2721
imp 2722 89
= 59 849
imp 2724 89
all 2725
imp 2726 89
imp 503 2727
imp 2366 2728
all 2729
imp 2730 89
imp 2723 2731
imp 2732 89
imp 2733 89
imp 2719 2734
imp 2735 89
imp 2714 2736
v n16
* 678 2738
+ 882 2739
= 328 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 383
all 2745
all 2746
all 2747
v n13
* 142 2749
+ 671 2750
s 2751
* 2752 5
s 2753
= 824 2754
imp 2755 89
all 2756
imp 2757 89
* 1 2754
+ 2759 127
= 17 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2758 2765
imp 2766 89
imp 2767 89
imp 2748 2768
imp 2769 89
imp 2770 89
imp 326 2771
imp 2772 89
imp 2773 89
imp 309 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
* 849 1
= 2783 678
imp 2784 89
all 2785
imp 2786 89
= 2783 5
imp 2788 89
all 2789
imp 2790 89
= 59 882
imp 2792 89
all 2793
imp 2794 89
imp 503 2795
imp 2727 2796
all 2797
imp 2798 89
imp 2791 2799
imp 2800 89
imp 2801 89
imp 2787 2802
imp 2803 89
imp 2782 2804
all 2805
= 2609 5
imp 2807 89
all 2808
imp 2809 89
imp 503 2366
imp 1990 2811
all 2812
imp 2813 89
imp 2810 2814
imp 2815 89
imp 2816 89
imp 2613 2817
imp 2818 89
= 328 2627
imp 2820 89
all 2821
imp 2822 89
imp 2823 383
all 2824
all 2825
all 2826
s 1671
* 2828 5
s 2829
= 2484 2830
imp 2831 89
all 2832
imp 2833 89
* 1 2830
+ 2835 678
= 17 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 2834 2841
imp 2842 89
imp 2843 89
imp 2827 2844
imp 2845 89
imp 2846 89
imp 326 2847
imp 2848 89
imp 2849 89
imp 309 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
= 328 2671
imp 2859 89
all 2860
imp 2861 89
imp 2862 383
all 2863
all 2864
all 2865
s 2264
* 2867 5
s 2868
= 2495 2869
imp 2870 89
all 2871
imp 2872 89
* 1 2869
+ 2874 849
= 17 2875
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
imp 2873 2880
imp 2881 89
imp 2882 89
imp 2866 2883
imp 2884 89
imp 2885 89
imp 326 2886
imp 2887 89
imp 2888 89
imp 309 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2366 1379
all 2898
imp 2899 89
imp 503 2900
imp 2901 89
imp 2902 89
imp 1990 2903
imp 2904 89
v n17
* 678 2906
+ 2166 2907
= 328 2908
imp 2909 89
all 2910
imp 2911 89
imp 2912 383
all 2913
all 2914
all 2915
* 142 2627
+ 678 2917
s 2918
* 2919 5
s 2920
= 824 2921
imp 2922 89
all 2923
imp 2924 89
* 1 2921
+ 2926 127
= 17 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2925 2932
imp 2933 89
imp 2934 89
imp 2916 2935
imp 2936 89
imp 2937 89
imp 326 2938
imp 2939 89
imp 2940 89
imp 309 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
= 473 849
imp 2950 89
all 2951
imp 2952 89
imp 2795 2308
all 2954
imp 2955 89
imp 1413 2956
imp 2957 89
imp 2958 89
imp 2953 2959
imp 2960 89
imp 2949 2961
all 2962
all 2963
imp 2905 2964
imp 1300 2965
imp 2897 2966
= 328 2738
imp 2968 89
all 2969
imp 2970 89
imp 2971 383
all 2972
all 2973
all 2974
+ 1218 1
s 2749
* 2977 5
s 2978
= 2976 2979
imp 2980 89
all 2981
imp 2982 89
* 1 2979
+ 2984 882
= 17 2985
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 2983 2990
imp 2991 89
imp 2992 89
imp 2975 2993
imp 2994 89
imp 2995 89
imp 326 2996
imp 2997 89
imp 2998 89
imp 309 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 2727 1379
all 3008
imp 3009 89
imp 503 3010
imp 3011 89
imp 3012 89
imp 2366 3013
imp 3014 89
v n18
* 678 3016
+ 1671 3017
= 328 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 383
all 3023
all 3024
all 3025
* 142 2671
+ 849 3027
s 3028
* 3029 5
s 3030
= 824 3031
imp 3032 89
all 3033
imp 3034 89
* 1 3031
+ 3036 127
= 17 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3035 3042
imp 3043 89
imp 3044 89
imp 3026 3045
imp 3046 89
imp 3047 89
imp 326 3048
imp 3049 89
imp 3050 89
imp 309 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
= 473 882
imp 3060 89
all 3061
imp 3062 89
= 59 2166
imp 3064 89
all 3065
imp 3066 89
imp 3067 2308
all 3068
imp 3069 89
imp 1413 3070
imp 3071 89
imp 3072 89
imp 3063 3073
imp 3074 89
imp 3059 3075
all 3076
all 3077
imp 3015 3078
imp 1217 3079
imp 3007 3080
all 3081
= 328 2906
imp 3083 89
all 3084
imp 3085 89
imp 3086 383
all 3087
all 3088
all 3089
s 2627
* 3091 5
s 3092
= 1568 3093
imp 3094 89
all 3095
imp 3096 89
* 1 3093
+ 3098 339
= 17 3099
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
imp 3097 3104
imp 3105 89
imp 3106 89
imp 3090 3107
imp 3108 89
imp 3109 89
imp 326 3110
imp 3111 89
imp 3112 89
imp 309 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
= 721 2176
imp 3122 89
all 3123
imp 3124 89
+ 2181 142
= 17 3126
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 3125 3131
imp 3132 89
imp 3133 89
imp 2174 3134
imp 3135 89
imp 3136 89
imp 326 3137
imp 3138 89
imp 3139 89
imp 309 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
v n19
* 678 3149
+ 2264 3150
= 328 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 383
all 3156
all 3157
all 3158
* 142 2738
+ 882 3160
s 3161
* 3162 5
s 3163
= 824 3164
imp 3165 89
all 3166
imp 3167 89
* 1 3164
+ 3169 127
= 17 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
imp 3168 3175
imp 3176 89
imp 3177 89
imp 3159 3178
imp 3179 89
imp 3180 89
imp 326 3181
imp 3182 89
imp 3183 89
imp 309 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 2316
all 3193
all 3194
imp 1387 3195
imp 3148 3196
imp 3121 3197
all 3198
all 3199
= 328 3016
imp 3201 89
all 3202
imp 3203 89
imp 3204 383
all 3205
all 3206
all 3207
s 2671
* 3209 5
s 3210
= 1568 3211
imp 3212 89
all 3213
imp 3214 89
* 1 3211
+ 3216 339
= 17 3217
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 3215 3222
imp 3223 89
imp 3224 89
imp 3208 3225
imp 3226 89
imp 3227 89
imp 326 3228
imp 3229 89
imp 3230 89
imp 309 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
v n20
* 678 3240
+ 1671 3241
= 328 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 383
all 3247
all 3248
all 3249
* 142 2906
+ 849 3251
s 3252
* 3253 5
s 3254
= 824 3255
imp 3256 89
all 3257
imp 3258 89
* 1 3255
+ 3260 127
= 17 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 3259 3266
imp 3267 89
imp 3268 89
imp 3250 3269
imp 3270 89
imp 3271 89
imp 326 3272
imp 3273 89
imp 3274 89
imp 309 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 2316
all 3284
all 3285
imp 1387 3286
imp 1217 3287
imp 3239 3288
all 3289
all 3290
all 3291
spec 2326 849 2478
spec 3292 5 3293
spec 3200 142 3294
spec 3082 1 3295
spec 2967 339 3296
mp 2858 3297 2478
mp 1075 3298 2478
imp 1990 2366
imp 503 3300
all 3301
imp 3302 89
imp 2613 3303
imp 3304 89
imp 3305 89
imp 2810 3306
imp 3307 89
imp 2366 503
imp 594 3309
all 3310
imp 3311 89
imp 1990 3312
imp 3313 89
imp 3314 89
imp 503 3315
imp 3316 89
imp 3317 2905
spec 1399 1 2478
spec 1398 142 3319
spec 3318 339 3320
= 328 2264
imp 3322 89
all 3323
imp 3324 89
imp 3325 383
all 3326
all 3327
all 3328
* 1218 5
s 3330
= 2495 3331
imp 3332 89
all 3333
imp 3334 89
* 1 3331
+ 3336 849
= 17 3337
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
imp 3335 3342
imp 3343 89
imp 3344 89
imp 3329 3345
imp 3346 89
imp 3347 89
imp 326 3348
imp 3349 89
imp 3350 89
imp 309 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
= 2715 17
imp 3360 89
all 3361
imp 3362 89
= 2715 882
imp 3364 89
all 3365
imp 3366 89
imp 3067 2727
imp 594 3368
all 3369
imp 3370 89
imp 3367 3371
imp 3372 89
imp 3373 89
imp 3363 3374
imp 3375 89
= 184 2166
imp 3377 89
all 3378
imp 3379 89
= 824 1671
imp 3381 89
all 3382
imp 3383 89
= 2783 127
imp 3385 89
all 3386
imp 3387 89
= 2783 2166
imp 3389 89
all 3390
imp 3391 89
= 59 1671
imp 3393 89
all 3394
imp 3395 89
imp 3396 2795
imp 656 3397
all 3398
imp 3399 89
imp 3392 3400
imp 3401 89
imp 3402 89
imp 3388 3403
imp 3404 89
= 328 2749
imp 3406 89
all 3407
imp 3408 89
imp 3409 383
all 3410
all 3411
all 3412
s 2166
* 3414 5
s 3415
= 2976 3416
imp 3417 89
all 3418
imp 3419 89
* 1 3416
+ 3421 882
= 17 3422
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 3420 3427
imp 3428 89
imp 3429 89
imp 3413 3430
imp 3431 89
imp 3432 89
imp 326 3433
imp 3434 89
imp 3435 89
imp 309 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
= 824 2869
imp 3445 89
all 3446
imp 3447 89
+ 2874 127
= 17 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3448 3454
imp 3455 89
imp 3456 89
imp 2866 3457
imp 3458 89
imp 3459 89
imp 326 3460
imp 3461 89
imp 3462 89
imp 309 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 594 2728
all 3472
imp 3473 89
imp 2723 3474
imp 3475 89
imp 3476 89
imp 3363 3477
imp 3478 89
imp 3471 3479
imp 1300 3480
imp 3444 3481
imp 3405 3482
imp 3384 3483
= 721 2264
imp 3485 89
all 3486
imp 3487 89
* 882 1
= 3489 142
imp 3490 89
all 3491
imp 3492 89
= 3489 1671
imp 3494 89
all 3495
imp 3496 89
= 59 2264
imp 3498 89
all 3499
imp 3500 89
imp 3501 3067
imp 546 3502
all 3503
imp 3504 89
imp 3497 3505
imp 3506 89
imp 3507 89
imp 3493 3508
imp 3509 89
+ 3414 1
= 3511 2830
imp 3512 89
all 3513
imp 3514 89
+ 2835 2166
= 17 3516
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
imp 3515 3521
imp 3522 89
imp 3523 89
imp 2827 3524
imp 3525 89
imp 3526 89
imp 326 3527
imp 3528 89
imp 3529 89
imp 309 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
= 824 2979
imp 3539 89
all 3540
imp 3541 89
+ 2984 127
= 17 3543
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 3542 3548
imp 3549 89
imp 3550 89
imp 2975 3551
imp 3552 89
imp 3553 89
imp 326 3554
imp 3555 89
imp 3556 89
imp 309 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
= 2783 17
imp 3566 89
all 3567
imp 3568 89
imp 594 2796
all 3570
imp 3571 89
imp 2791 3572
imp 3573 89
imp 3574 89
imp 3569 3575
imp 3576 89
imp 3565 3577
imp 1217 3578
imp 3538 3579
imp 3510 3580
imp 3488 3581
all 3582
= 1568 2749
imp 3584 89
all 3585
imp 3586 89
* 2166 1
= 3588 339
imp 3589 89
all 3590
imp 3591 89
= 3588 2264
imp 3593 89
all 3594
imp 3595 89
= 59 2749
imp 3597 89
all 3598
imp 3599 89
imp 3600 3396
imp 1990 3601
all 3602
imp 3603 89
imp 3596 3604
imp 3605 89
imp 3606 89
imp 3592 3607
imp 3608 89
= 1568 2869
imp 3610 89
all 3611
imp 3612 89
+ 2874 339
= 17 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 3613 3619
imp 3620 89
imp 3621 89
imp 2866 3622
imp 3623 89
imp 3624 89
imp 326 3625
imp 3626 89
imp 3627 89
imp 309 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
= 824 3093
imp 3637 89
all 3638
imp 3639 89
+ 3098 127
= 17 3641
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 3640 3646
imp 3647 89
imp 3648 89
imp 3090 3649
imp 3650 89
imp 3651 89
imp 326 3652
imp 3653 89
imp 3654 89
imp 309 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 2437
imp 3148 3664
imp 3636 3665
imp 3609 3666
imp 3587 3667
all 3668
all 3669
= 2135 2627
imp 3671 89
all 3672
imp 3673 89
= 1475 2749
imp 3675 89
all 3676
imp 3677 89
= 59 2627
imp 3679 89
all 3680
imp 3681 89
imp 3682 546
imp 2366 3683
all 3684
imp 3685 89
imp 3678 3686
imp 3687 89
imp 3688 89
imp 2358 3689
imp 3690 89
= 824 3211
imp 3692 89
all 3693
imp 3694 89
+ 3216 127
= 17 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 3695 3701
imp 3702 89
imp 3703 89
imp 3208 3704
imp 3705 89
imp 3706 89
imp 326 3707
imp 3708 89
imp 3709 89
imp 309 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3718 2437
imp 2402 3719
imp 1595 3720
imp 3691 3721
imp 3674 3722
all 3723
all 3724
all 3725
= 2484 2671
imp 3727 89
all 3728
imp 3729 89
= 1475 678
imp 3731 89
all 3732
imp 3733 89
imp 2727 2367
all 3735
imp 3736 89
imp 2362 3737
imp 3738 89
imp 3739 89
imp 3734 3740
imp 3741 89
= 721 3331
imp 3743 89
all 3744
imp 3745 89
+ 3336 142
= 17 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3746 3752
imp 3753 89
imp 3754 89
imp 3329 3755
imp 3756 89
imp 3757 89
imp 326 3758
imp 3759 89
imp 3760 89
imp 309 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 2438
imp 1595 3770
imp 3742 3771
imp 3730 3772
all 3773
all 3774
all 3775
all 3776
= 2135 2738
imp 3778 89
all 3779
imp 3780 89
imp 3781 2441
all 3782
all 3783
all 3784
all 3785
all 3786
spec 3787 5 2478
spec 3777 849 3788
spec 3726 671 3789
spec 3670 339 3790
spec 3583 1 3791
spec 3484 142 3792
+ 882 1
= 3794 2166
imp 3795 89
all 3796
imp 3797 89
= 184 882
imp 3799 89
all 3800
imp 3801 89
= 824 2166
imp 3803 89
all 3804
imp 3805 89
+ 2166 1
= 3807 5
imp 3808 89
all 3809
imp 3810 89
= 824 5
imp 3812 89
all 3813
imp 3814 89
imp 3811 3815
imp 3806 3816
= 721 17
imp 3818 89
all 3819
imp 3820 89
= 721 5
imp 3822 89
all 3823
imp 3824 89
imp 123 3825
imp 3821 3826
all 3827
spec 140 6 2478
spec 3828 849 3829
spec 3817 882 3830
mp 3802 3831 2478
= 2976 3414
imp 3833 89
all 3834
imp 3835 89
= 3511 6
imp 3837 89
all 3838
imp 3839 89
imp 3840 3811
spec 487 849 2478
spec 3841 882 3842
mp 3836 3843 2478
mp 3798 3832 3844
mp 3380 3793 3845
= 2715 849
imp 3847 89
all 3848
imp 3849 89
imp 2795 3368
all 3851
imp 3852 89
imp 3367 3853
imp 3854 89
imp 3855 89
imp 3850 3856
imp 3857 89
* 2166 5
+ 882 3859
+ 127 3588
= 3860 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
* 1671 5
+ 2166 3869
* 1671 1
+ 142 3871
= 3870 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3396 503
imp 3067 3880
all 3881
imp 3882 89
imp 3067 3883
imp 3884 89
imp 3885 89
imp 2795 3886
imp 3887 89
imp 656 3880
all 3889
imp 3890 89
imp 3067 3891
imp 3892 89
imp 3893 89
imp 594 3894
imp 3895 89
imp 3888 3896
imp 3879 3897
* 2264 5
+ 1671 3899
* 2264 1
+ 127 3901
= 3900 3902
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3501 503
imp 3396 3910
all 3911
imp 3912 89
imp 3396 3913
imp 3914 89
imp 3915 89
imp 3067 3916
imp 3917 89
imp 594 3910
all 3919
imp 3920 89
imp 3396 3921
imp 3922 89
imp 3923 89
imp 503 3924
imp 3925 89
imp 3918 3926
imp 3909 3927
all 3928
* 2749 5
+ 142 3930
* 2749 1
+ 127 3932
= 3931 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3600 503
imp 656 3941
all 3942
imp 3943 89
imp 3501 3944
imp 3945 89
imp 3946 89
imp 594 3947
imp 3948 89
imp 594 3941
all 3950
imp 3951 89
imp 3501 3952
imp 3953 89
imp 3954 89
imp 503 3955
imp 3956 89
imp 3949 3957
imp 3940 3958
all 3959
all 3960
spec 1531 849 2478
spec 3961 678 3962
spec 3929 5 3963
spec 3898 671 3964
* 882 0
+ 849 3966
+ 17 3489
= 3967 3968
imp 3969 89
all 3970
imp 3971 89
spec 3866 0 2478
* 849 0
+ 678 3974
* 849 17
+ 5 3976
= 3975 3977
spec 3970 17 2478
= 3967 1
= 849 1
+ 3976 5
* 882 127
+ 3983 17
= 3984 1
* 17 849
+ 5 3986
+ 17 3983
= 1 3988
= 3988 25
* 1 882
= 3489 3991
spec 66 849 2478
spec 3992 17 3993
refl 3977
law 3995
subst 3990 3976 3986 3994 3996
subst 3989 3977 3987 3997 3996
+ 3986 5
* 127 882
+ 4000 1
+ 1 4000
= 4001 4002
spec 15 3986 2478
spec 4003 5 4004
= 3984 42
refl 3982
law 4007
subst 4006 3976 3986 3994 4008
subst 3985 3999 3987 4005 4009
subst 3985 3987 3977 3998 4010
= 1 3984
subst 4012 3982 678 2478 4008
subst 3981 3982 3977 4011 4013
+ 678 0
add0 678
law 4016
+ 849 1
= 3967 4018
mul0 849
law 4020
refl 3975
law 4022
subst 4019 3974 0 4021 4023
subst 3980 4015 678 4017 4024
subst 3980 678 3977 4014 4025
mp 3978 3979 4026
intro 4027
mp 3972 3973 4028
intro 4029
mp 3868 3965 4030
imp 2795 2727
imp 3067 4032
all 4033
imp 4034 89
imp 3850 4035
imp 4036 89
imp 4037 89
imp 3367 4038
imp 4039 89
imp 3067 503
imp 3396 4041
all 4042
imp 4043 89
imp 2795 4044
imp 4045 89
imp 4046 89
imp 3067 4047
imp 4048 89
imp 4049 3888
imp 3501 1379
all 4051
imp 4052 89
imp 503 4053
imp 4054 89
imp 4055 89
imp 3396 4056
imp 4057 89
imp 4058 3926
all 4059
spec 1399 849 2478
spec 4060 678 4061
spec 4050 671 4062
mp 4040 4063 2478
mp 3858 4031 4064
mp 3376 3846 4065
mp 3359 4066 2478
mp 1075 4067 2478
mp 2858 4068 2478
mp 3308 3321 4069
mp 2819 3299 4070
spec 2806 17 4071
spec 2737 127 4072
= 328 671
imp 4074 89
all 4075
imp 4076 89
imp 4077 383
all 4078
all 4079
all 4080
* 258 5
s 4082
= 2484 4083
imp 4084 89
all 4085
imp 4086 89
* 1 4083
+ 4088 678
= 17 4089
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
imp 4087 4094
imp 4095 89
imp 4096 89
imp 4081 4097
imp 4098 89
imp 4099 89
imp 326 4100
imp 4101 89
imp 4102 89
imp 309 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
subst 3981 3982 3987 4010 4013
subst 4111 678 3987 4112 2478
mp 2670 4073 4113
mp 2626 2478 4114
intro 4115
gen 4116
mp 1077 2608 4117
intro 4118
dne 4119
intro 4120
mp 2536 2478 2478
intro 4122
intro 4123
mp 2538 2478 4124
intro 4125
dne 4126
mp 2536 4121 4127
intro 4128
mp 2533 2478 2478
intro 4130
intro 4131
mp 2538 2478 4132
intro 4133
dne 4134
mp 2533 4129 4135
intro 4136
mp 2539 4137 2478
mp 2607 2478 4138
intro 4139
gen 4140
mp 2541 2478 4141
intro 4142
dne 4143
mp 2590 2478 4144
intro 4145
gen 4146
mp 2544 2577 4147
intro 4148
dne 4149
mp 2437 2478 4150
intro 4151
= 1475 5
imp 4153 89
all 4154
imp 4155 89
imp 503 2582
all 4157
imp 4158 89
imp 2581 4159
imp 4160 89
imp 4161 89
imp 4156 4162
imp 4163 89
= 721 296
imp 4165 89
all 4166
imp 4167 89
+ 301 142
= 17 4169
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 4168 4174
imp 4175 89
imp 4176 89
imp 387 4177
imp 4178 89
imp 4179 89
imp 326 4180
imp 4181 89
imp 4182 89
imp 309 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
spec 1107 5 2478
= 1568 4083
imp 4193 89
all 4194
imp 4195 89
+ 4088 339
= 17 4197
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
imp 4196 4202
imp 4203 89
imp 4204 89
imp 4081 4205
imp 4206 89
imp 4207 89
imp 326 4208
imp 4209 89
imp 4210 89
imp 309 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
subst 4219 339 0 2478 2478
mp 4191 4192 4220
refl 5
law 4222
subst 1809 5 0 4221 4223
imp 102 1379
all 4225
imp 4226 89
imp 503 4227
imp 4228 89
imp 4229 89
imp 102 4230
imp 4231 89
= 824 2137
imp 4233 89
all 4234
imp 4235 89
+ 2142 127
= 17 4237
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
imp 4236 4242
imp 4243 89
imp 4244 89
imp 2134 4245
imp 4246 89
imp 4247 89
imp 326 4248
imp 4249 89
imp 4250 89
imp 309 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 119
imp 2402 4260
= 824 3331
imp 4262 89
all 4263
imp 4264 89
+ 3336 127
= 17 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 4265 4271
imp 4272 89
imp 4273 89
imp 3329 4274
imp 4275 89
imp 4276 89
imp 326 4277
imp 4278 89
imp 4279 89
imp 309 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 119
imp 3769 4289
all 4290
spec 1304 142 2478
spec 4291 1 4292
spec 4261 17 4293
mp 2429 4294 2478
= 2135 4083
imp 4296 89
all 4297
imp 4298 89
+ 4088 671
= 17 4300
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
imp 4299 4305
imp 4306 89
imp 4307 89
imp 4081 4308
imp 4309 89
imp 4310 89
imp 326 4311
imp 4312 89
imp 4313 89
imp 309 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
= 1 339
= 1475 0
imp 4324 89
all 4325
imp 4326 89
imp 102 2367
all 4328
imp 4329 89
imp 2362 4330
imp 4331 89
imp 4332 89
imp 4327 4333
imp 4334 89
= 1442 0
imp 4336 89
all 4337
imp 4338 89
= 1442 339
imp 4340 89
all 4341
imp 4342 89
imp 1990 1990
imp 102 4344
all 4345
imp 4346 89
imp 4343 4347
imp 4348 89
imp 4349 89
imp 4339 4350
imp 4351 89
= 2609 0
imp 4353 89
all 4354
imp 4355 89
= 2609 671
imp 4357 89
all 4358
imp 4359 89
imp 2366 2366
imp 102 4361
all 4362
imp 4363 89
imp 4360 4364
imp 4365 89
imp 4366 89
imp 4356 4367
imp 4368 89
imp 102 3309
all 4370
imp 4371 89
imp 1990 4372
imp 4373 89
imp 4374 89
imp 102 4375
imp 4376 89
= 339 1
imp 4377 4378
imp 4369 4379
= 70 0
imp 4381 89
all 4382
imp 4383 89
= 70 678
imp 4385 89
all 4386
imp 4387 89
imp 2727 594
imp 102 4389
all 4390
imp 4391 89
imp 4388 4392
imp 4393 89
imp 4394 89
imp 4384 4395
imp 4396 89
imp 2727 503
imp 102 4398
all 4399
imp 4400 89
imp 2366 4401
imp 4402 89
imp 4403 89
imp 102 4404
imp 4405 89
imp 4406 119
imp 4397 4407
all 4408
imp 102 2336
all 4410
imp 4411 89
imp 2335 4412
imp 4413 89
imp 4414 89
imp 4384 4415
imp 4416 89
imp 102 1388
all 4418
imp 4419 89
imp 594 4420
imp 4421 89
imp 4422 89
imp 102 4423
imp 4424 89
imp 4425 119
imp 4417 4426
all 4427
all 4428
spec 2349 0 2478
spec 4429 142 4430
spec 4409 142 4431
spec 4380 127 4432
spec 1786 142 2478
mp 4352 4433 4434
= 1442 5
imp 4436 89
all 4437
imp 4438 89
= 1442 671
imp 4440 89
all 4441
imp 4442 89
imp 2366 1990
imp 503 4444
all 4445
imp 4446 89
imp 4443 4447
imp 4448 89
imp 4449 89
imp 4439 4450
imp 4451 89
subst 4452 339 0 2478 2478
mp 4335 4435 4453
refl 142
law 4455
subst 4323 142 127 4454 4456
subst 4322 127 142 4457 2478
mp 2204 4295 4458
spec 1786 1 2478
subst 4232 1 17 4459 4460
subst 4164 0 5 4224 4461
mp 2437 2478 4462
intro 4463
mp 2529 4152 4464
intro 4465
dne 4466
intro 4467
intro 4468
intro 4469
intro 4470
intro 4471
gen 4472
gen 4473
gen 4474
gen 4475
gen 4476
gen 4477
intro 4478
gen 4479
mp 2461 2527 4480
intro 4481
imp 594 1880
imp 1413 4483
spec 2105 5 2478
spec 4484 1 4485
mp 1940 2478 2478
intro 4487
intro 4488
mp 1942 2478 4489
intro 4490
dne 4491
mp 1937 2478 2478
intro 4493
intro 4494
mp 1939 4492 4495
intro 4496
dne 4497
spec 1936 5 4498
mp 2331 2478 2478
intro 4500
intro 4501
mp 2343 2478 4502
intro 4503
dne 4504
mp 2331 4499 4505
mp 2341 2478 2478
intro 4507
intro 4508
mp 2343 2478 4509
intro 4510
dne 4511
mp 2335 2478 2478
intro 4513
intro 4514
mp 2340 4512 4515
intro 4516
dne 4517
mp 2335 4506 4518
mp 1436 4486 4519
mp 2338 2478 2478
intro 4521
intro 4522
mp 2340 4512 4523
intro 4524
dne 4525
spec 2337 1 4526
mp 656 2478 2478
intro 4528
intro 4529
mp 1942 2478 4530
intro 4531
dne 4532
mp 656 4527 4533
mp 594 2478 2478
intro 4535
intro 4536
mp 1939 4492 4537
intro 4538
dne 4539
mp 594 4534 4540
mp 503 4520 4541
intro 4542
intro 4543
gen 4544
gen 4545
gen 4546
gen 4547
mp 2350 4482 4548
intro 4549
* 917 2264
+ 1671 4551
= 328 4552
imp 4553 89
all 4554
imp 4555 89
imp 4556 383
all 4557
all 4558
all 4559
* 720 882
+ 849 4561
s 4562
* 4563 5
s 4564
= 824 4565
imp 4566 89
all 4567
imp 4568 89
* 1 4565
+ 4570 127
= 17 4571
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 4569 4576
imp 4577 89
imp 4578 89
imp 4560 4579
imp 4580 89
imp 4581 89
imp 326 4582
imp 4583 89
imp 4584 89
imp 309 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 2316
all 4594
imp 2318 4595
all 4596
* 0 1671
+ 2166 4598
= 328 4599
imp 4600 89
all 4601
imp 4602 89
imp 4603 383
all 4604
all 4605
all 4606
* 0 849
+ 678 4608
s 4609
* 4610 5
s 4611
= 824 4612
imp 4613 89
all 4614
imp 4615 89
* 1 4612
+ 4617 127
= 17 4618
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
imp 4616 4623
imp 4624 89
imp 4625 89
imp 4607 4626
imp 4627 89
imp 4628 89
imp 326 4629
imp 4630 89
imp 4631 89
imp 309 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 503 594
imp 546 4641
all 4642
imp 4643 89
imp 1436 4644
imp 4645 89
imp 4646 89
imp 2331 4647
imp 4648 89
imp 4640 4649
all 4650
ind 2318
= 127 1
imp 4259 4653
imp 2165 4654
spec 4291 17 4292
spec 4655 1 4656
mp 2204 4657 2478
= 721 4083
imp 4659 89
all 4660
imp 4661 89
+ 4088 142
= 17 4663
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 4662 4668
imp 4669 89
imp 4670 89
imp 4081 4671
imp 4672 89
imp 4673 89
imp 326 4674
imp 4675 89
imp 4676 89
imp 309 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
* 0 339
+ 142 4686
* 0 671
+ 339 4688
= 4689 1
+ 142 0
add0 142
law 4692
+ 339 1
= 4689 4694
spec 49 339 2478
refl 4687
law 4697
subst 4695 4686 0 4696 4698
subst 4690 4691 142 4693 4699
subst 4685 4687 142 4700 2478
mp 2429 4658 4701
subst 2316 17 1 4702 2478
intro 4703
gen 4704
mp 4651 4652 4705
* 849 2749
+ 2264 4707
= 328 4708
imp 4709 89
all 4710
imp 4711 89
imp 4712 383
all 4713
all 4714
all 4715
* 339 2166
+ 882 4717
s 4718
* 4719 5
s 4720
= 824 4721
imp 4722 89
all 4723
imp 4724 89
* 1 4721
+ 4726 127
= 17 4727
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
imp 4725 4732
imp 4733 89
imp 4734 89
imp 4716 4735
imp 4736 89
imp 4737 89
imp 326 4738
imp 4739 89
imp 4740 89
imp 309 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
* 5 671
+ 339 4752
spec 1078 4753 2478
imp 2366 2582
all 4755
imp 4756 89
imp 2581 4757
imp 4758 89
imp 4759 89
imp 2358 4760
imp 4761 89
imp 503 546
imp 2366 4763
all 4764
imp 4765 89
imp 4156 4766
imp 4767 89
imp 4768 89
imp 2358 4769
imp 4770 89
+ 4708 2749
= 328 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 383
all 4777
all 4778
all 4779
+ 4718 2166
s 4781
* 4782 5
s 4783
= 721 4784
imp 4785 89
all 4786
imp 4787 89
* 1 4784
+ 4789 142
= 17 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
imp 4788 4795
imp 4796 89
imp 4797 89
imp 4780 4798
imp 4799 89
imp 4800 89
imp 326 4801
imp 4802 89
imp 4803 89
imp 309 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
= 2495 3416
imp 4813 89
all 4814
imp 4815 89
+ 3421 849
= 17 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4816 4822
imp 4823 89
imp 4824 89
imp 3413 4825
imp 4826 89
imp 4827 89
imp 326 4828
imp 4829 89
imp 4830 89
imp 309 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
= 2976 2830
imp 4840 89
all 4841
imp 4842 89
+ 2835 882
= 17 4844
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
imp 4843 4849
imp 4850 89
imp 4851 89
imp 2827 4852
imp 4853 89
imp 4854 89
imp 326 4855
imp 4856 89
imp 4857 89
imp 309 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
* 882 2627
+ 2749 4867
= 328 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 383
all 4873
all 4874
all 4875
* 671 1671
+ 2166 4877
s 4878
* 4879 5
s 4880
= 721 4881
imp 4882 89
all 4883
imp 4884 89
* 1 4881
+ 4886 142
= 17 4887
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 4885 4892
imp 4893 89
imp 4894 89
imp 4876 4895
imp 4896 89
imp 4897 89
imp 326 4898
imp 4899 89
imp 4900 89
imp 309 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
+ 4868 2627
= 328 4910
imp 4911 89
all 4912
imp 4913 89
imp 4914 383
all 4915
all 4916
all 4917
+ 4878 1671
s 4919
* 4920 5
s 4921
= 1568 4922
imp 4923 89
all 4924
imp 4925 89
* 1 4922
+ 4927 339
= 17 4928
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 4926 4933
imp 4934 89
imp 4935 89
imp 4918 4936
imp 4937 89
imp 4938 89
imp 326 4939
imp 4940 89
imp 4941 89
imp 309 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 2727 1388
all 4951
imp 4952 89
imp 594 4953
imp 4954 89
imp 4955 89
imp 2366 4956
imp 4957 89
imp 3015 4958
imp 4950 4959
imp 4909 4960
imp 4866 4961
= 3511 2869
imp 4963 89
all 4964
imp 4965 89
+ 2874 2166
= 17 4967
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
imp 4966 4972
imp 4973 89
imp 4974 89
imp 2866 4975
imp 4976 89
imp 4977 89
imp 326 4978
imp 4979 89
imp 4980 89
imp 309 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
* 2166 2671
+ 2627 4990
= 328 4991
imp 4992 89
all 4993
imp 4994 89
imp 4995 383
all 4996
all 4997
all 4998
s 2266
* 5000 5
s 5001
= 1568 5002
imp 5003 89
all 5004
imp 5005 89
* 1 5002
+ 5007 339
= 17 5008
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 5006 5013
imp 5014 89
imp 5015 89
imp 4999 5016
imp 5017 89
imp 5018 89
imp 326 5019
imp 5020 89
imp 5021 89
imp 309 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
+ 4991 2671
= 328 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 383
all 5036
all 5037
all 5038
+ 2266 2264
s 5040
* 5041 5
s 5042
= 721 5043
imp 5044 89
all 5045
imp 5046 89
* 1 5043
+ 5048 142
= 17 5049
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
imp 5047 5054
imp 5055 89
imp 5056 89
imp 5039 5057
imp 5058 89
imp 5059 89
imp 326 5060
imp 5061 89
imp 5062 89
imp 309 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 2795 1388
all 5072
imp 5073 89
imp 594 5074
imp 5075 89
imp 5076 89
imp 2727 5077
imp 5078 89
imp 2795 1379
all 5080
imp 5081 89
imp 503 5082
imp 5083 89
imp 5084 89
imp 2727 5085
imp 5086 89
imp 5079 5087
imp 5071 5088
imp 5030 5089
imp 4989 5090
all 5091
+ 2828 1
= 5093 2979
imp 5094 89
all 5095
imp 5096 89
+ 2984 1671
= 17 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 5097 5103
imp 5104 89
imp 5105 89
imp 2975 5106
imp 5107 89
imp 5108 89
imp 326 5109
imp 5110 89
imp 5111 89
imp 309 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
* 1671 2738
+ 2671 5121
= 328 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 383
all 5127
all 5128
all 5129
s 4708
* 5131 5
s 5132
= 1568 5133
imp 5134 89
all 5135
imp 5136 89
* 1 5133
+ 5138 339
= 17 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 5137 5144
imp 5145 89
imp 5146 89
imp 5130 5147
imp 5148 89
imp 5149 89
imp 326 5150
imp 5151 89
imp 5152 89
imp 309 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
+ 5122 2738
= 328 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 383
all 5167
all 5168
all 5169
s 4772
* 5171 5
s 5172
= 721 5173
imp 5174 89
all 5175
imp 5176 89
* 1 5173
+ 5178 142
= 17 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5177 5184
imp 5185 89
imp 5186 89
imp 5170 5187
imp 5188 89
imp 5189 89
imp 326 5190
imp 5191 89
imp 5192 89
imp 309 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 3067 1388
all 5202
imp 5203 89
imp 594 5204
imp 5205 89
imp 5206 89
imp 2795 5207
imp 5208 89
imp 3067 1379
all 5210
imp 5211 89
imp 503 5212
imp 5213 89
imp 5214 89
imp 2795 5215
imp 5216 89
imp 5209 5217
imp 5201 5218
imp 5161 5219
imp 5120 5220
all 5221
all 5222
= 2135 3093
imp 5224 89
all 5225
imp 5226 89
+ 3098 671
= 17 5228
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
imp 5227 5233
imp 5234 89
imp 5235 89
imp 3090 5236
imp 5237 89
imp 5238 89
imp 326 5239
imp 5240 89
imp 5241 89
imp 309 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
* 2264 2906
+ 2738 5251
= 328 5252
imp 5253 89
all 5254
imp 5255 89
imp 5256 383
all 5257
all 5258
all 5259
s 4868
* 5261 5
s 5262
= 1568 5263
imp 5264 89
all 5265
imp 5266 89
* 1 5263
+ 5268 339
= 17 5269
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 5267 5274
imp 5275 89
imp 5276 89
imp 5260 5277
imp 5278 89
imp 5279 89
imp 326 5280
imp 5281 89
imp 5282 89
imp 309 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
+ 5252 2906
= 328 5292
imp 5293 89
all 5294
imp 5295 89
imp 5296 383
all 5297
all 5298
all 5299
s 4910
* 5301 5
s 5302
= 721 5303
imp 5304 89
all 5305
imp 5306 89
* 1 5303
+ 5308 142
= 17 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 5307 5314
imp 5315 89
imp 5316 89
imp 5300 5317
imp 5318 89
imp 5319 89
imp 326 5320
imp 5321 89
imp 5322 89
imp 309 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 2254
imp 5291 5332
imp 5250 5333
all 5334
all 5335
all 5336
= 2135 3211
imp 5338 89
all 5339
imp 5340 89
+ 3216 671
= 17 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5341 5347
imp 5348 89
imp 5349 89
imp 3208 5350
imp 5351 89
imp 5352 89
imp 326 5353
imp 5354 89
imp 5355 89
imp 309 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
+ 2166 3016
= 328 5365
imp 5366 89
all 5367
imp 5368 89
imp 5369 383
all 5370
all 5371
all 5372
+ 678 2671
s 5374
* 5375 5
s 5376
= 721 5377
imp 5378 89
all 5379
imp 5380 89
* 1 5377
+ 5382 142
= 17 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5381 5388
imp 5389 89
imp 5390 89
imp 5373 5391
imp 5392 89
imp 5393 89
imp 326 5394
imp 5395 89
imp 5396 89
imp 309 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 2254
imp 2204 5406
imp 5364 5407
all 5408
all 5409
all 5410
all 5411
* 17 678
+ 671 5413
spec 2262 678 2478
spec 5412 5414 5415
spec 5337 339 5416
spec 5223 1 5417
spec 5092 5 5418
spec 4962 127 5419
mp 4839 5420 2478
mp 4749 5421 2478
+ 671 843
+ 5414 678
* 258 849
+ 678 5425
= 5426 1
+ 671 678
+ 5413 5428
* 127 849
+ 678 5430
+ 5431 849
= 1 5432
= 5432 1
+ 5413 671
+ 5435 678
+ 5430 678
+ 5437 1
+ 678 1
+ 5430 5439
= 5438 5440
+ 2275 5
+ 5442 1
+ 2275 8
= 5443 5444
all 5445
spec 23 5413 2478
spec 5446 671 5447
spec 5441 678 5448
+ 1 849
= 5432 5450
+ 1 678
= 5439 5452
spec 15 671 2478
spec 5453 5413 5454
refl 5424
law 5456
subst 5451 5414 5435 5455 5457
subst 5434 5436 5429 5449 5458
subst 5433 5424 5429 5459 5457
+ 5413 678
+ 671 5461
+ 5430 1
+ 678 5463
= 5464 5440
+ 849 8
+ 5 4018
= 5466 5467
all 5468
spec 34 671 2478
spec 5469 5413 5470
spec 5465 678 5471
= 5426 5439
= 5425 1
+ 51 17
* 5475 678
+ 51 127
* 5477 849
= 5478 1
+ 678 5413
= 4018 5450
spec 15 678 2478
spec 5481 5413 5482
* 51 678
+ 5484 5413
* 51 849
+ 5486 5430
+ 1 5430
= 5487 5488
spec 56 678 2478
refl 5485
law 5491
subst 5489 5484 678 5490 5492
* 5477 1
+ 55 473
= 5494 5495
+ 51 5
* 5497 1
+ 55 59
= 5498 5499
all 5500
spec 80 51 2478
spec 5501 17 5502
spec 5496 678 5503
subst 5479 5485 5480 5493 5504
subst 5479 5480 5461 5483 5505
* 1 849
= 5425 5507
= 258 1
+ 17 51
+ 1 127
= 128 5511
spec 15 17 2478
spec 5512 51 5513
+ 127 51
= 1 5515
= 5515 1
+ 17 0
s 5518
+ 127 0
s 5520
= 5521 208
add0 17
law 5523
refl 5519
law 5525
subst 5522 5518 17 5524 5526
addS 17 0
law 5528
subst 5517 5519 183 5527 5529
refl 5510
law 5531
subst 5516 5510 183 5530 5532
subst 5509 5510 5475 5514 5533
refl 843
law 5535
subst 5508 183 5475 5534 5536
subst 5474 5476 5461 5506 5537
refl 5423
law 5539
subst 5473 843 5461 5538 5540
subst 5427 5462 5429 5472 5541
subst 5427 5429 5424 5460 5542
subst 4219 5423 5424 5543 2478
mp 4812 5422 5544
= 824 4881
imp 5546 89
all 5547
imp 5548 89
+ 4886 127
= 17 5550
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
imp 5549 5555
imp 5556 89
imp 5557 89
imp 4876 5558
imp 5559 89
imp 5560 89
imp 326 5561
imp 5562 89
imp 5563 89
imp 309 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
= 1442 678
imp 5573 89
all 5574
imp 5575 89
imp 503 1990
imp 2727 5577
all 5578
imp 5579 89
imp 4439 5580
imp 5581 89
imp 5582 89
imp 5576 5583
imp 5584 89
imp 5572 5585
spec 5586 1 2478
mp 4749 5587 2478
mp 4771 5545 5588
mp 4762 2478 5589
intro 5590
gen 5591
mp 4751 4754 5592
intro 5593
dne 5594
intro 5595
gen 5596
intro 5597
gen 5598
mp 4597 4706 5599
intro 5600
intro 5601
intro 5602
gen 5603
gen 5604
gen 5605
gen 5606
gen 5607
mp 2327 4550 5608
intro 5609
= 142 0
imp 5611 89
= 339 208
imp 5613 89
all 5614
spec 213 142 2478
mp 5612 5616 2478
= 70 339
imp 5618 89
all 5619
imp 5620 89
imp 1990 2336
all 5622
imp 5623 89
imp 2335 5624
imp 5625 89
imp 5626 89
imp 5621 5627
imp 5628 89
= 473 671
imp 5630 89
all 5631
imp 5632 89
imp 2366 1991
all 5634
imp 5635 89
imp 1986 5636
imp 5637 89
imp 5638 89
imp 5633 5639
imp 5640 89
= 328 3091
imp 5642 89
all 5643
imp 5644 89
imp 5645 383
all 5646
all 5647
all 5648
s 2828
* 5650 5
s 5651
= 824 5652
imp 5653 89
all 5654
imp 5655 89
* 1 5652
+ 5657 127
= 17 5658
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
imp 5656 5663
imp 5664 89
imp 5665 89
imp 5649 5666
imp 5667 89
imp 5668 89
imp 326 5669
imp 5670 89
imp 5671 89
imp 309 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
spec 1078 917 2478
imp 2727 546
imp 1990 5684
all 5685
imp 5686 89
imp 3734 5687
imp 5688 89
imp 5689 89
imp 2362 5690
imp 5691 89
imp 2795 503
imp 2366 5693
all 5694
imp 5695 89
imp 2727 5696
imp 5697 89
imp 5698 89
imp 1990 5699
imp 5700 89
imp 2795 3309
all 5702
imp 5703 89
imp 1990 5704
imp 5705 89
imp 5706 89
imp 2727 5707
imp 5708 89
imp 5701 5709
imp 594 4398
all 5711
imp 5712 89
imp 2366 5713
imp 5714 89
imp 5715 89
imp 503 5716
imp 5717 89
imp 3015 5718
all 5719
spec 1399 142 2478
spec 5720 671 5721
spec 5710 127 5722
* 671 5
= 1475 5724
imp 5725 89
all 5726
imp 5727 89
* 678 17
= 59 5729
imp 5730 89
all 5731
imp 5732 89
imp 5733 5684
all 5734
imp 5735 89
imp 3734 5736
imp 5737 89
imp 5738 89
imp 5728 5739
imp 5740 89
* 849 5
+ 5729 5742
+ 671 2783
= 5743 5744
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
* 849 127
* 882 5
+ 5752 5753
+ 678 3489
= 5754 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
= 59 5752
imp 5763 89
all 5764
imp 5765 89
imp 5766 5693
all 5767
imp 5768 89
imp 2727 5769
imp 5770 89
imp 5771 89
imp 5733 5772
imp 5773 89
imp 5774 5701
imp 5762 5775
* 882 142
+ 5777 3859
= 5778 3861
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
= 59 5777
imp 5786 89
all 5787
imp 5788 89
imp 5789 4041
all 5790
imp 5791 89
imp 2795 5792
imp 5793 89
imp 5794 89
imp 5766 5795
imp 5796 89
imp 594 4041
all 5798
imp 5799 89
imp 2795 5800
imp 5801 89
imp 5802 89
imp 503 5803
imp 5804 89
imp 5797 5805
imp 5785 5806
all 5807
+ 142 3869
+ 127 3871
= 5809 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 594 3880
all 5818
imp 5819 89
imp 3067 5820
imp 5821 89
imp 5822 89
imp 503 5823
imp 5824 89
imp 3896 5825
imp 5817 5826
all 5827
all 5828
spec 1531 671 2478
spec 5829 1442 5830
spec 5808 142 5831
spec 5776 127 5832
+ 5724 5729
+ 339 2715
= 5834 5835
imp 5836 89
all 5837
imp 5838 89
spec 5749 5 2478
+ 1442 5724
* 671 0
+ 142 5842
= 5841 5843
spec 5837 0 2478
* 678 0
+ 1 5846
= 5834 5847
* 1 339
+ 5724 5849
+ 2627 849
s 5851
= 328 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 383
all 5857
all 5858
all 5859
+ 5777 5430
s 5861
+ 5862 1
+ 1671 339
s 5864
s 5865
* 5866 5
s 5867
= 5863 5868
imp 5869 89
all 5870
imp 5871 89
* 1 5868
+ 5873 5861
= 17 5874
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
imp 5872 5879
imp 5880 89
imp 5881 89
imp 5860 5882
imp 5883 89
imp 5884 89
imp 326 5885
imp 5886 89
imp 5887 89
imp 309 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
= 2484 5868
imp 5897 89
all 5898
imp 5899 89
+ 5873 678
= 17 5901
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 5900 5906
imp 5907 89
imp 5908 89
imp 5860 5909
imp 5910 89
imp 5911 89
imp 326 5912
imp 5913 89
imp 5914 89
imp 309 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
+ 2671 882
s 5924
= 328 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 383
all 5930
all 5931
all 5932
+ 2264 671
s 5934
s 5935
* 5936 5
s 5937
= 2495 5938
imp 5939 89
all 5940
imp 5941 89
* 1 5938
+ 5943 849
= 17 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5942 5949
imp 5950 89
imp 5951 89
imp 5933 5952
imp 5953 89
imp 5954 89
imp 326 5955
imp 5956 89
imp 5957 89
imp 309 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
= 824 5938
imp 5967 89
all 5968
imp 5969 89
+ 5943 127
= 17 5971
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
imp 5970 5976
imp 5977 89
imp 5978 89
imp 5933 5979
imp 5980 89
imp 5981 89
imp 326 5982
imp 5983 89
imp 5984 89
imp 309 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 4378
imp 5966 5994
+ 2738 2166
s 5996
= 328 5997
imp 5998 89
all 5999
imp 6000 89
imp 6001 383
all 6002
all 6003
all 6004
+ 2749 678
s 6006
s 6007
* 6008 5
s 6009
= 721 6010
imp 6011 89
all 6012
imp 6013 89
* 1 6010
+ 6015 142
= 17 6016
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 6014 6021
imp 6022 89
imp 6023 89
imp 6005 6024
imp 6025 89
imp 6026 89
imp 326 6027
imp 6028 89
imp 6029 89
imp 309 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
= 824 6010
imp 6039 89
all 6040
imp 6041 89
+ 6015 127
= 17 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 6042 6048
imp 6049 89
imp 6050 89
imp 6005 6051
imp 6052 89
imp 6053 89
imp 326 6054
imp 6055 89
imp 6056 89
imp 309 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 119
imp 6038 6066
all 6067
+ 849 17
s 6069
spec 1304 6070 2478
spec 6068 142 6071
spec 5995 5850 6072
= 2495 4083
imp 6074 89
all 6075
imp 6076 89
+ 4088 849
= 17 6078
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 6077 6083
imp 6084 89
imp 6085 89
imp 4081 6086
imp 6087 89
imp 6088 89
imp 326 6089
imp 6090 89
imp 6091 89
imp 309 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
+ 1 882
+ 882 127
s 6102
= 6101 6103
= 1 849
refl 678
law 6106
subst 6105 678 183 2478 6107
+ 258 882
= 6109 1
+ 17 849
+ 51 6111
= 1 6103
= 6103 1
+ 6111 51
+ 127 882
+ 6116 51
= 6117 1
+ 51 849
+ 17 6119
+ 127 246
+ 51 128
= 6121 6122
+ 142 8
+ 5 143
= 6124 6125
all 6126
spec 34 17 2478
spec 6127 51 6128
spec 6123 849 6129
+ 849 51
+ 17 6131
+ 882 51
+ 127 6133
= 6134 128
= 3794 6101
spec 15 849 2478
spec 6136 51 6137
refl 6132
law 6139
subst 6135 6131 6119 6138 6140
+ 6116 1
+ 127 3794
= 6142 6143
+ 142 5
+ 6145 1
= 6146 6124
all 6147
spec 23 17 2478
spec 6148 849 6149
spec 6144 51 6150
subst 6118 6132 6120 6141 6151
subst 6118 6120 6112 6130 6152
s 6111
= 1 6117
+ 6111 0
s 6156
+ 6116 0
s 6158
= 6159 208
add0 6111
law 6161
refl 6157
law 6163
subst 6160 6156 6111 6162 6164
addS 6111 0
law 6166
subst 6118 6157 6154 6165 6167
refl 6115
law 6169
subst 6155 6115 6154 6168 6170
= 6103 208
spec 6136 17 6137
refl 6070
law 6174
subst 6172 6069 6111 6173 6175
subst 6114 6154 6115 6171 6176
subst 6114 6115 6112 6153 6177
subst 6113 6070 6112 6178 6175
+ 5475 849
+ 5477 1
= 6181 6122
+ 5497 1
+ 51 8
= 6183 6184
all 6185
spec 23 51 2478
spec 6186 17 6187
spec 6182 849 6188
= 6109 6101
+ 183 849
refl 6191
law 6192
subst 6190 183 5475 5534 6193
subst 6110 6180 6112 6189 6194
subst 6110 6112 6070 6179 6195
subst 6104 183 678 6108 6196
subst 6100 2214 6070 6197 2478
mp 5923 6073 6198
s 5852
= 328 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 383
all 6205
all 6206
all 6207
* 882 849
+ 142 849
* 127 6210
+ 6209 6211
s 6212
+ 6213 1
s 5866
* 6215 5
s 6216
= 6214 6217
imp 6218 89
all 6219
imp 6220 89
* 1 6217
+ 6222 6212
= 17 6223
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 6221 6228
imp 6229 89
imp 6230 89
imp 6208 6231
imp 6232 89
imp 6233 89
imp 326 6234
imp 6235 89
imp 6236 89
imp 309 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
imp 5896 6246
= 2495 1314
imp 6248 89
all 6249
imp 6250 89
+ 1319 849
= 17 6252
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
imp 6251 6257
imp 6258 89
imp 6259 89
imp 1312 6260
imp 6261 89
imp 6262 89
imp 326 6263
imp 6264 89
imp 6265 89
imp 309 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
* 2166 339
+ 6275 1864
s 6276
+ 6277 1
= 6278 5938
imp 6279 89
all 6280
imp 6281 89
+ 5943 6276
= 17 6283
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 6282 6288
imp 6289 89
imp 6290 89
imp 5933 6291
imp 6292 89
imp 6293 89
imp 326 6294
imp 6295 89
imp 6296 89
imp 309 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
s 5925
= 328 6306
imp 6307 89
all 6308
imp 6309 89
imp 6310 383
all 6311
all 6312
all 6313
* 2166 127
+ 339 127
* 142 6316
+ 6315 6317
s 6318
+ 6319 1
s 5936
* 6321 5
s 6322
= 6320 6323
imp 6324 89
all 6325
imp 6326 89
* 1 6323
+ 6328 6318
= 17 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6327 6334
imp 6335 89
imp 6336 89
imp 6314 6337
imp 6338 89
imp 6339 89
imp 326 6340
imp 6341 89
imp 6342 89
imp 309 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 6305 6352
imp 6353 89
imp 1257 6354
imp 1595 6355
= 328 3414
imp 6357 89
all 6358
imp 6359 89
imp 6360 383
all 6361
all 6362
all 6363
* 1139 5
s 6365
= 824 6366
imp 6367 89
all 6368
imp 6369 89
* 1 6366
+ 6371 127
= 17 6372
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
imp 6370 6377
imp 6378 89
imp 6379 89
imp 6364 6380
imp 6381 89
imp 6382 89
imp 326 6383
imp 6384 89
imp 6385 89
imp 309 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
* 1671 142
* 339 127
+ 6395 6396
s 6397
+ 6398 1
= 6399 6010
imp 6400 89
all 6401
imp 6402 89
+ 6015 6397
= 17 6404
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 6403 6409
imp 6410 89
imp 6411 89
imp 6005 6412
imp 6413 89
imp 6414 89
imp 326 6415
imp 6416 89
imp 6417 89
imp 309 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
s 5997
= 328 6427
imp 6428 89
all 6429
imp 6430 89
imp 6431 383
all 6432
all 6433
all 6434
* 1671 127
* 339 1533
+ 6436 6437
s 6438
+ 6439 1
s 6008
* 6441 5
s 6442
= 6440 6443
imp 6444 89
all 6445
imp 6446 89
* 1 6443
+ 6448 6438
= 17 6449
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
imp 6447 6454
imp 6455 89
imp 6456 89
imp 6435 6457
imp 6458 89
imp 6459 89
imp 326 6460
imp 6461 89
imp 6462 89
imp 309 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
imp 6426 6472
imp 6473 89
imp 6394 6474
imp 3148 6475
all 6476
+ 2906 849
s 6478
= 328 6479
imp 6480 89
all 6481
imp 6482 89
imp 6483 383
all 6484
all 6485
all 6486
* 2264 142
+ 6488 1683
s 6489
+ 6490 1
+ 2627 339
s 6492
s 6493
* 6494 5
s 6495
= 6491 6496
imp 6497 89
all 6498
imp 6499 89
* 1 6496
+ 6501 6489
= 17 6502
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
imp 6500 6507
imp 6508 89
imp 6509 89
imp 6487 6510
imp 6511 89
imp 6512 89
imp 326 6513
imp 6514 89
imp 6515 89
imp 309 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
s 6479
= 328 6525
imp 6526 89
all 6527
imp 6528 89
imp 6529 383
all 6530
all 6531
all 6532
* 2264 127
+ 6534 1730
s 6535
+ 6536 1
s 6494
* 6538 5
s 6539
= 6537 6540
imp 6541 89
all 6542
imp 6543 89
* 1 6540
+ 6545 6535
= 17 6546
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 6544 6551
imp 6552 89
imp 6553 89
imp 6533 6554
imp 6555 89
imp 6556 89
imp 326 6557
imp 6558 89
imp 6559 89
imp 309 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 6524 6569
imp 6570 89
imp 1369 6571
imp 1300 6572
all 6573
all 6574
= 328 3209
imp 6576 89
all 6577
imp 6578 89
imp 6579 383
all 6580
all 6581
all 6582
s 2867
* 6584 5
s 6585
= 824 6586
imp 6587 89
all 6588
imp 6589 89
* 1 6586
+ 6591 127
= 17 6592
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
imp 6590 6597
imp 6598 89
imp 6599 89
imp 6583 6600
imp 6601 89
imp 6602 89
imp 326 6603
imp 6604 89
imp 6605 89
imp 309 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
+ 3016 849
s 6615
= 328 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 383
all 6621
all 6622
all 6623
* 2749 142
+ 6625 1683
s 6626
+ 6627 1
+ 2671 339
s 6629
s 6630
* 6631 5
s 6632
= 6628 6633
imp 6634 89
all 6635
imp 6636 89
* 1 6633
+ 6638 6626
= 17 6639
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 6637 6644
imp 6645 89
imp 6646 89
imp 6624 6647
imp 6648 89
imp 6649 89
imp 326 6650
imp 6651 89
imp 6652 89
imp 309 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
s 6616
= 328 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 383
all 6667
all 6668
all 6669
* 2749 127
+ 6671 1730
s 6672
+ 6673 1
s 6631
* 6675 5
s 6676
= 6674 6677
imp 6678 89
all 6679
imp 6680 89
* 1 6677
+ 6682 6672
= 17 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 6681 6688
imp 6689 89
imp 6690 89
imp 6670 6691
imp 6692 89
imp 6693 89
imp 326 6694
imp 6695 89
imp 6696 89
imp 309 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
imp 6661 6706
imp 6707 89
imp 1369 6708
imp 1300 6709
all 6710
all 6711
all 6712
imp 6614 6713
imp 4989 6714
= 721 2979
imp 6716 89
all 6717
imp 6718 89
+ 2984 142
= 17 6720
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 6719 6725
imp 6726 89
imp 6727 89
imp 2975 6728
imp 6729 89
imp 6730 89
imp 326 6731
imp 6732 89
imp 6733 89
imp 309 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
s 2738
= 328 6743
imp 6744 89
all 6745
imp 6746 89
imp 6747 383
all 6748
all 6749
all 6750
s 2977
* 6752 5
s 6753
= 824 6754
imp 6755 89
all 6756
imp 6757 89
* 1 6754
+ 6759 127
= 17 6760
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 6758 6765
imp 6766 89
imp 6767 89
imp 6751 6768
imp 6769 89
imp 6770 89
imp 326 6771
imp 6772 89
imp 6773 89
imp 309 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
+ 3149 849
s 6783
= 328 6784
imp 6785 89
all 6786
imp 6787 89
imp 6788 383
all 6789
all 6790
all 6791
+ 2738 339
s 6793
s 6794
* 6795 5
s 6796
= 1686 6797
imp 6798 89
all 6799
imp 6800 89
* 1 6797
+ 6802 1684
= 17 6803
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
imp 6801 6808
imp 6809 89
imp 6810 89
imp 6792 6811
imp 6812 89
imp 6813 89
imp 326 6814
imp 6815 89
imp 6816 89
imp 309 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
s 6784
= 328 6826
imp 6827 89
all 6828
imp 6829 89
imp 6830 383
all 6831
all 6832
all 6833
s 6795
* 6835 5
s 6836
= 1733 6837
imp 6838 89
all 6839
imp 6840 89
* 1 6837
+ 6842 1731
= 17 6843
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
imp 6841 6848
imp 6849 89
imp 6850 89
imp 6834 6851
imp 6852 89
imp 6853 89
imp 326 6854
imp 6855 89
imp 6856 89
imp 309 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 6825 6866
imp 6867 89
imp 1369 6868
imp 1300 6869
all 6870
all 6871
all 6872
imp 6782 6873
imp 6742 6874
all 6875
spec 1776 849 2478
spec 6876 671 6877
spec 6715 1 6878
mp 4866 6879 2478
mp 5680 6880 2478
spec 6575 17 6881
spec 6477 5 6882
spec 6356 339 6883
mp 1300 6884 2478
= 2976 4083
imp 6886 89
all 6887
imp 6888 89
+ 4088 882
= 17 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6889 6895
imp 6896 89
imp 6897 89
imp 4081 6898
imp 6899 89
imp 6900 89
imp 326 6901
imp 6902 89
imp 6903 89
imp 309 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
subst 6912 678 183 2478 2478
mp 6274 6885 6913
mp 5896 2478 2478
intro 6915
intro 6916
mp 6247 6914 6917
intro 6918
dne 6919
mp 5896 6199 6920
subst 4323 142 5850 6921 4456
= 5834 1
+ 5849 4752
+ 5850 5842
+ 5729 4752
+ 6926 5846
= 1 6927
= 6927 1
+ 6924 0
add0 6924
law 6931
+ 6924 5842
+ 4752 5413
+ 6934 5846
+ 6934 1
= 6935 6936
mul0 671
law 6938
refl 6933
law 6940
subst 6937 5842 0 6939 6941
= 6927 5847
= 6926 1
+ 4752 5849
+ 5413 1
+ 1 5413
= 6946 6947
spec 15 4752 2478
spec 6948 5849 6949
+ 1 4752
= 6926 6951
* 1 678
= 2715 6953
spec 66 671 2478
spec 6954 5 6955
refl 5850
law 6957
subst 6952 5724 4752 6956 6958
subst 6944 6945 6924 6950 6959
refl 6925
law 6961
subst 6943 5850 6924 6960 6962
subst 6929 6933 6930 6942 6963
subst 6929 6930 6924 6932 6964
subst 6928 6925 6924 6965 6962
+ 5849 5724
+ 4752 5729
+ 4752 1
= 6968 6969
refl 6967
law 6971
subst 6970 5724 4752 6956 6972
+ 1 5729
= 5834 6974
* 1 671
= 2609 6976
spec 66 339 2478
spec 6977 1 6978
refl 5841
law 6980
subst 6975 1442 5849 6979 6981
subst 6923 6967 6924 6973 6982
subst 6923 6924 6925 6966 6983
subst 5848 5850 142 6922 6984
mp 5844 5845 6985
intro 6986
mp 5839 5840 6987
intro 6988
mp 5751 5833 6989
imp 5733 546
imp 2727 6991
all 6992
imp 6993 89
imp 5728 6994
imp 6995 89
imp 6996 89
imp 3734 6997
imp 6998 89
imp 5766 503
imp 2795 7000
all 7001
imp 7002 89
imp 5733 7003
imp 7004 89
imp 7005 89
imp 2727 7006
imp 7007 89
imp 7008 5774
imp 5217 5805
all 7010
spec 1399 671 2478
spec 7011 1442 7012
spec 7009 127 7013
imp 2366 546
imp 2727 7015
all 7016
imp 7017 89
imp 2358 7018
imp 7019 89
imp 7020 89
imp 3734 7021
imp 7022 89
imp 2727 2026
all 7024
imp 2795 2049
all 7026
imp 2795 4398
all 7028
imp 7029 89
imp 2366 7030
imp 7031 89
imp 7032 89
imp 2727 7033
imp 7034 89
imp 7035 7008
imp 7027 7036
imp 3067 2049
all 7038
imp 3067 5693
all 7040
imp 7041 89
imp 2727 7042
imp 7043 89
imp 7044 89
imp 2795 7045
imp 7046 89
= 59 3976
imp 7048 89
all 7049
imp 7050 89
= 59 3983
imp 7052 89
all 7053
imp 7054 89
imp 7055 503
imp 3067 7056
all 7057
imp 7058 89
imp 7051 7059
imp 7060 89
imp 7061 89
imp 2795 7062
imp 7063 89
imp 7047 7064
imp 7039 7065
all 7066
imp 3396 2049
all 7068
imp 3396 1388
all 7070
imp 7071 89
imp 594 7072
imp 7073 89
imp 7074 89
imp 3067 7075
imp 7076 89
imp 3396 2078
all 7078
imp 7079 89
imp 2055 7080
imp 7081 89
imp 7082 89
imp 3067 7083
imp 7084 89
imp 7077 7085
imp 7069 7086
all 7087
all 7088
spec 2091 671 2478
spec 7089 339 7090
spec 7067 1 7091
spec 7037 127 7092
imp 2795 2026
all 7094
imp 6614 7095
imp 4989 7096
imp 6782 2028
imp 6742 7098
all 7099
spec 2125 849 2478
spec 7100 671 7101
spec 7097 1 7102
mp 4866 7103 2478
mp 5680 7104 2478
mp 7025 7093 7105
mp 7023 7106 2478
mp 6999 7014 7107
mp 5741 6990 7108
mp 5692 5723 7109
mp 3742 2478 7110
intro 7111
gen 7112
mp 5682 5683 7113
intro 7114
dne 7115
mp 5641 2478 7116
intro 7117
gen 7118
mp 1077 2608 7119
intro 7120
dne 7121
mp 5629 2478 7122
intro 7123
gen 7124
mp 5615 5617 7125
intro 7126
dne 7127
mp 2253 2478 7128
intro 7129
imp 1990 503
imp 656 7131
all 7132
imp 7133 89
imp 546 7134
imp 7135 89
imp 7136 89
imp 594 7137
imp 7138 89
imp 1990 1388
all 7140
imp 7141 89
imp 594 7142
imp 7143 89
imp 7144 89
imp 546 7145
imp 7146 89
imp 7139 7147
imp 2253 1526
all 7149
spec 1399 5 2478
spec 7150 127 7151
spec 7148 1 7152
+ 339 5724
+ 142 2609
= 7154 7155
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 546 7131
all 7163
imp 7164 89
imp 546 7165
imp 7166 89
imp 7167 89
imp 656 7168
imp 7169 89
imp 7170 7139
imp 7162 7171
+ 671 2534
+ 127 2715
= 7173 7174
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 1990 3309
all 7182
imp 7183 89
imp 1990 7184
imp 7185 89
imp 7186 89
imp 546 7187
imp 7188 89
imp 7189 3317
imp 7181 7190
all 7191
+ 142 5742
+ 127 2783
= 7193 7194
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 656 4398
all 7202
imp 7203 89
imp 2366 7204
imp 7205 89
imp 7206 89
imp 594 7207
imp 7208 89
imp 7209 5718
imp 7201 7210
all 7211
all 7212
spec 1531 127 2478
spec 7213 17 7214
spec 7192 5 7215
spec 7172 1 7216
* 142 51
+ 127 7218
= 7219 1476
imp 7220 89
all 7221
imp 7222 89
spec 1448 51 2478
* 127 51
+ 17 7225
* 127 0
+ 5 7227
= 7226 7228
spec 7221 0 2478
+ 1 7218
* 142 0
+ 17 7232
= 7231 7233
= 1568 296
imp 7235 89
all 7236
imp 7237 89
+ 301 339
= 17 7239
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
imp 7238 7244
imp 7245 89
imp 7246 89
imp 387 7247
imp 7248 89
imp 7249 89
imp 326 7250
imp 7251 89
imp 7252 89
imp 309 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
spec 1107 17 2478
subst 4322 142 0 2478 2478
mp 7261 7262 7263
refl 17
law 7265
subst 1789 17 0 7264 7266
+ 0 7218
+ 1 7232
= 7268 7269
= 1568 3331
imp 7271 89
all 7272
imp 7273 89
+ 3336 339
= 17 7275
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7274 7280
imp 7281 89
imp 7282 89
imp 3329 7283
imp 7284 89
imp 7285 89
imp 326 7286
imp 7287 89
imp 7288 89
imp 309 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 4288 1880
imp 7297 7298
= 721 3416
imp 7300 89
all 7301
imp 7302 89
+ 3421 142
= 17 7304
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
imp 7303 7309
imp 7310 89
imp 7311 89
imp 3413 7312
imp 7313 89
imp 7314 89
imp 326 7315
imp 7316 89
imp 7317 89
imp 309 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
= 824 3416
imp 7327 89
all 7328
imp 7329 89
+ 3421 127
= 17 7331
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
imp 7330 7336
imp 7337 89
imp 7338 89
imp 3413 7339
imp 7340 89
imp 7341 89
imp 326 7342
imp 7343 89
imp 7344 89
imp 309 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 119
imp 7326 7354
all 7355
spec 1304 339 2478
spec 7356 5 7357
spec 7299 127 7358
+ 142 339
+ 1 671
= 7361 671
subst 4323 142 0 2478 4456
spec 3 339 2478
subst 7362 0 142 7363 7364
subst 4219 7360 339 7365 2478
mp 2402 7359 7366
mp 2165 7367 2478
subst 1809 5 127 7368 4223
= 7268 1
+ 127 7227
+ 142 7232
= 1 7372
= 7372 1
add0 127
law 7375
= 7372 143
mul0 127
law 7378
refl 7371
law 7380
subst 7377 7227 0 7379 7381
subst 7374 5520 127 7376 7382
subst 7373 7371 127 7383 7381
+ 0 127
spec 3 127 2478
= 7268 2
spec 53 127 2478
+ 0 7225
refl 7389
law 7390
subst 7387 7225 127 7388 7391
subst 7370 7385 127 7386 7392
subst 7370 127 7371 7384 7393
subst 7270 127 5 7369 7394
subst 7234 0 17 7267 7395
mp 7229 7230 7396
intro 7397
mp 7223 7224 7398
intro 7399
mp 1450 7217 7400
imp 1990 1510
all 7402
imp 7403 89
imp 656 7404
imp 7405 89
imp 7406 89
imp 546 7407
imp 7408 89
imp 7409 7170
imp 2905 3317
all 7411
spec 1399 127 2478
spec 7412 17 7413
spec 7410 1 7414
mp 1943 7415 2478
mp 1518 7401 7416
mp 1526 7153 7417
mp 2253 2478 7418
intro 7419
mp 5612 7130 7420
intro 7421
dne 7422
intro 7423
intro 7424
intro 7425
intro 7426
gen 7427
gen 7428
gen 7429
gen 7430
gen 7431
gen 7432
mp 2263 5610 7433
intro 7434
= 824 1011
imp 7436 89
all 7437
imp 7438 89
+ 1016 127
= 17 7440
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
imp 7439 7445
imp 7446 89
imp 7447 89
imp 1004 7448
imp 7449 89
imp 7450 89
imp 326 7451
imp 7452 89
imp 7453 89
imp 309 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 2028
imp 1342 7463
all 7464
all 7465
imp 2125 7466
all 7467
imp 1135 2028
imp 4191 7469
all 7470
all 7471
ind 2125
= 1 5
spec 1137 1 2478
mp 1135 7475 2478
refl 1
law 7477
subst 7474 1 51 7476 7478
spec 2107 1 2478
mp 2036 7480 2478
intro 7481
intro 7482
gen 7483
subst 2066 51 1 7479 7484
intro 7485
intro 7486
gen 7487
gen 7488
mp 7472 7473 7489
= 824 1189
imp 7491 89
all 7492
imp 7493 89
+ 1194 127
= 17 7495
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
imp 7494 7500
imp 7501 89
imp 7502 89
imp 1186 7503
imp 7504 89
imp 7505 89
imp 326 7506
imp 7507 89
imp 7508 89
imp 309 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
all 7518
spec 1078 17 2478
imp 656 2049
all 7521
imp 2066 2116
spec 2110 5 2478
spec 7523 17 7524
imp 546 1136
imp 594 7526
all 7527
imp 503 7526
all 7529
imp 7528 7530
imp 1459 7531
+ 127 5724
+ 17 2609
= 7533 7534
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 1990 1136
imp 594 7542
all 7543
imp 503 7542
all 7545
imp 7544 7546
imp 7541 7547
all 7548
spec 2120 17 2478
spec 7549 1 7550
spec 7532 5 7551
+ 5 7225
+ 17 473
= 7553 7554
imp 7555 89
all 7556
imp 7557 89
spec 1490 51 2478
* 17 51
+ 1 7560
* 17 0
+ 5 7562
= 7561 7563
spec 7556 0 2478
= 7553 1
+ 5 127
= 7567 1
+ 17 7227
= 1 7569
= 7569 1
+ 5 0
add0 5
law 7573
= 7569 25
mul0 17
law 7576
refl 7563
law 7578
subst 7575 7562 0 7577 7579
subst 7571 7572 5 7574 7580
subst 7570 7563 5 7581 7579
= 721 1634
imp 7583 89
all 7584
imp 7585 89
+ 1639 142
= 17 7587
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
imp 7586 7592
imp 7593 89
imp 7594 89
imp 1631 7595
imp 7596 89
imp 7597 89
imp 326 7598
imp 7599 89
imp 7600 89
imp 309 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
= 1568 1229
imp 7610 89
all 7611
imp 7612 89
+ 1234 339
= 17 7614
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 7613 7619
imp 7620 89
imp 7621 89
imp 1226 7622
imp 7623 89
imp 7624 89
imp 326 7625
imp 7626 89
imp 7627 89
imp 309 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
= 2135 6366
imp 7637 89
all 7638
imp 7639 89
+ 6371 671
= 17 7641
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 7640 7646
imp 7647 89
imp 7648 89
imp 6364 7649
imp 7650 89
imp 7651 89
imp 326 7652
imp 7653 89
imp 7654 89
imp 309 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
s 3414
= 328 7664
imp 7665 89
all 7666
imp 7667 89
imp 7668 383
all 7669
all 7670
all 7671
s 1139
* 7673 5
s 7674
= 824 7675
imp 7676 89
all 7677
imp 7678 89
* 1 7675
+ 7680 127
= 17 7681
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
imp 7679 7686
imp 7687 89
imp 7688 89
imp 7672 7689
imp 7690 89
imp 7691 89
imp 326 7692
imp 7693 89
imp 7694 89
imp 309 7695
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
= 1 7567
imp 7703 7704
imp 7663 7705
imp 3148 7706
= 1568 2137
imp 7708 89
all 7709
imp 7710 89
+ 2142 339
= 17 7712
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
imp 7711 7717
imp 7718 89
imp 7719 89
imp 2134 7720
imp 7721 89
imp 7722 89
imp 326 7723
imp 7724 89
imp 7725 89
imp 309 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
= 328 2828
imp 7735 89
all 7736
imp 7737 89
imp 7738 383
all 7739
all 7740
all 7741
* 996 5
s 7743
= 721 7744
imp 7745 89
all 7746
imp 7747 89
* 1 7744
+ 7749 142
= 17 7750
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
imp 7748 7755
imp 7756 89
imp 7757 89
imp 7742 7758
imp 7759 89
imp 7760 89
imp 326 7761
imp 7762 89
imp 7763 89
imp 309 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
= 328 5650
imp 7773 89
all 7774
imp 7775 89
imp 7776 383
all 7777
all 7778
all 7779
s 996
* 7781 5
s 7782
= 824 7783
imp 7784 89
all 7785
imp 7786 89
* 1 7783
+ 7788 127
= 17 7789
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
imp 7787 7794
imp 7795 89
imp 7796 89
imp 7780 7797
imp 7798 89
imp 7799 89
imp 326 7800
imp 7801 89
imp 7802 89
imp 309 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 1663
imp 7772 7812
imp 7734 7813
all 7814
= 328 2867
imp 7816 89
all 7817
imp 7818 89
imp 7819 383
all 7820
all 7821
all 7822
* 1623 5
s 7824
= 721 7825
imp 7826 89
all 7827
imp 7828 89
* 1 7825
+ 7830 142
= 17 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 7829 7836
imp 7837 89
imp 7838 89
imp 7823 7839
imp 7840 89
imp 7841 89
imp 326 7842
imp 7843 89
imp 7844 89
imp 309 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
= 328 6584
imp 7854 89
all 7855
imp 7856 89
imp 7857 383
all 7858
all 7859
all 7860
s 1623
* 7862 5
s 7863
= 824 7864
imp 7865 89
all 7866
imp 7867 89
* 1 7864
+ 7869 127
= 17 7870
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
imp 7868 7875
imp 7876 89
imp 7877 89
imp 7861 7878
imp 7879 89
imp 7880 89
imp 326 7881
imp 7882 89
imp 7883 89
imp 309 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 1663
imp 7853 7893
imp 7297 7894
all 7895
all 7896
spec 1669 127 2478
spec 7897 1 7898
spec 7815 17 7899
spec 7707 5 7900
mp 7517 7901 2478
mp 7636 7902 2478
mp 7609 7903 2478
subst 1809 5 42 7904 4223
subst 7568 5 7563 7582 7905
= 7553 8
spec 53 17 2478
refl 7561
law 7909
subst 7907 7560 17 7908 7910
subst 7566 42 7563 7906 7911
mp 7564 7565 7912
intro 7913
mp 7558 7559 7914
intro 7915
mp 1492 7552 7916
imp 6394 2028
imp 3148 7918
= 824 7744
imp 7920 89
all 7921
imp 7922 89
+ 7749 127
= 17 7924
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 7923 7929
imp 7930 89
imp 7931 89
imp 7742 7932
imp 7933 89
imp 7934 89
imp 326 7935
imp 7936 89
imp 7937 89
imp 309 7938
imp 7939 89
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
imp 7946 2028
imp 2402 7947
all 7948
spec 7949 1 2478
spec 7919 17 7950
mp 7517 7951 2478
mp 7636 7952 2478
mp 2116 7917 7953
mp 2114 7525 7954
mp 7522 2478 7955
intro 7956
gen 7957
mp 7519 7520 7958
intro 7959
dne 7960
intro 7961
intro 7962
gen 7963
gen 7964
intro 7965
gen 7966
mp 7468 7490 7967
mp 2126 7435 7968
intro 7969
imp 656 7526
spec 7971 1 2478
+ 142 69
+ 0 70
= 7973 7974
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
spec 1438 1 2478
spec 1437 17 7982
+ 127 69
= 7984 7974
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
+ 127 70
= 7973 7992
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
+ 339 163
= 8000 1905
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
+ 142 163
= 8008 7554
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
= 8000 7554
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8015 8022
imp 8007 8023
+ 671 1473
= 8025 1485
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
= 8025 1476
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 1483 8039
imp 8032 8040
all 8041
spec 1471 1 2478
spec 1470 17 8043
spec 8042 5 8044
spec 8024 0 8045
+ 142 70
= 7984 8047
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8015 1912
spec 1495 1 2478
spec 1494 5 8056
spec 8055 17 8057
+ 142 1442
= 1451 8059
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
+ 142 5724
= 8067 7534
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 8074 8015
imp 5621 8075
+ 127 2534
+ 17 2715
= 8077 8078
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
imp 8085 1483
imp 5633 8086
all 8087
spec 1505 1 2478
spec 1504 127 8089
spec 8088 5 8090
spec 8076 17 8091
mp 656 8092 2478
= 7154 7534
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
+ 17 5724
+ 339 2609
= 8101 8102
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 8100 8109
+ 17 2534
= 8111 7174
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
imp 8085 8118
all 8119
spec 1495 127 2478
spec 8120 17 8121
spec 8110 5 8122
mp 1450 8123 2478
mp 8066 8093 8124
mp 8054 8058 8125
mp 7999 8046 8126
spec 1508 1 2478
spec 1507 5 8128
mp 503 8129 2478
mp 7991 8127 8130
mp 7981 7983 8131
mp 594 7972 8132
mp 656 8133 2478
intro 8134
intro 8135
gen 8136
intro 8137
intro 8138
gen 8139
gen 8140
gen 8141
mp 2121 7970 8142
intro 8143
spec 7521 1 2478
mp 594 8145 2478
mp 503 8146 2478
intro 8147
intro 8148
gen 8149
intro 8150
gen 8151
gen 8152
mp 2111 8144 8153
intro 8154
spec 2105 1 2478
spec 2104 51 8156
mp 2036 8157 2478
spec 97 1 2478
mp 97 8158 8159
intro 8160
gen 8161
mp 2108 8155 8162
intro 8163
imp 1808 89
imp 499 1880
imp 136 8166
spec 229 5 2478
spec 8167 1 8168
imp 207 136
imp 1413 8170
spec 2095 5 2478
spec 8171 1 8172
mp 1436 8173 2478
mp 207 8174 2478
mp 123 8169 8175
spec 2095 1 2478
spec 2094 5 8177
mp 503 8178 2478
mp 8165 8179 2478
mp 219 8176 8180
mp 119 2478 8181
intro 8182
subst 1809 5 0 2478 4223
subst 119 0 5 8184 2478
intro 8185
= 48 17
imp 8187 89
all 8188
imp 8189 89
spec 2101 5 2478
subst 594 1 0 2478 2478
mp 8190 8191 8192
mp 1808 8186 8193
subst 7474 1 5 8194 7478
mp 119 2478 8195
intro 8196
mp 207 8183 8197
intro 8198
dne 8199
mp 119 2478 8200
intro 8201
subst 7474 1 0 2478 7478
subst 1880 0 1 8203 2478
intro 8204
spec 2101 1 2478
subst 503 5 0 2478 2478
mp 2100 8206 8207
mp 206 8205 8208
mp 119 2478 8209
intro 8210
mp 8165 8202 8211
intro 8212
dne 8213
intro 8214
intro 8215
gen 8216
gen 8217
mp 2106 8164 8218
intro 8219
spec 49 1 2478
* 0 5
= 1 8222
refl 48
law 8224
subst 8223 48 5 2478 8225
subst 1880 48 0 8221 8226
mp 1808 2478 8227
intro 8228
gen 8229
mp 2099 2478 8230
intro 8231
dne 8232
intro 8233
gen 8234
mp 2102 8220 8235
intro 8236
+ 163 1
= 8238 17
imp 8239 89
all 8240
imp 8241 89
= 128 163
imp 8243 89
all 8244
imp 8245 89
= 143 161
imp 8247 89
all 8248
imp 8249 89
= 162 5
imp 8251 89
all 8252
imp 8253 89
imp 8254 794
imp 8250 8255
= 4694 17
imp 8257 89
all 8258
imp 8259 89
= 4694 5
imp 8261 89
all 8262
imp 8263 89
imp 123 8264
imp 8260 8265
all 8266
spec 140 17 2478
spec 8267 70 8268
spec 8256 5 8269
= 143 1473
imp 8271 89
all 8272
imp 8273 89
imp 250 8274
spec 494 17 2478
spec 8275 1 8276
spec 2567 1 2568
spec 112 1 2478
mp 112 8278 8279
subst 206 0 1 2478 2572
mp 206 2478 8281
intro 8282
mp 2565 8280 8283
mp 250 8277 8284
mp 8246 8270 8285
= 163 1
imp 8287 8254
spec 125 70 2478
spec 8288 5 8289
mp 1433 8290 2478
mp 8242 8286 8291
intro 8292
= 163 473
refl 70
law 8295
subst 8294 1 0 2478 8296
subst 8287 7562 0 7577 8297
= 1 163
subst 8299 70 5 2478 8296
subst 1880 70 0 8298 8300
mp 1808 2478 8301
intro 8302
mp 207 8293 8303
mp 132 2478 8304
intro 8305
gen 8306
mp 1435 2478 8307
intro 8308
dne 8309
intro 8310
intro 8311
gen 8312
gen 8313
mp 2096 8237 8314
intro 8315
mp 656 2478 4533
= 70 1473
imp 8318 89
all 8319
imp 8320 89
imp 2331 8321
spec 484 1 2478
spec 483 17 8323
spec 8322 5 8324
mp 594 8325 4540
mp 2055 2478 8326
imp 546 594
imp 1990 8328
all 8329
imp 8330 89
imp 2331 8331
imp 8332 89
imp 8333 89
imp 5621 8334
mp 8333 2478 2478
intro 8336
intro 8337
mp 8335 2478 8338
intro 8339
dne 8340
mp 8330 2478 2478
intro 8342
intro 8343
mp 8332 8341 8344
intro 8345
dne 8346
spec 8329 1 8347
mp 546 8348 2478
imp 2077 656
imp 656 2077
imp 8351 89
imp 8350 8352
* 339 142
= 59 8354
imp 8355 89
all 8356
imp 8357 89
imp 8358 546
imp 546 8358
imp 8360 89
imp 8359 8361
imp 8362 89
imp 7530 8363
* 671 17
= 59 8365
imp 8366 89
all 8367
imp 8368 89
imp 8369 1990
imp 1990 8369
imp 8371 89
imp 8370 8372
imp 8373 89
imp 2051 8374
all 8375
spec 2063 127 2478
spec 8376 17 8377
spec 8364 1 8378
imp 1990 2112
all 8380
= 70 671
imp 8382 89
all 8383
imp 8384 89
imp 2366 2026
all 8386
imp 8387 2028
imp 8385 8388
spec 2070 1 2478
spec 2069 142 8390
spec 8389 17 8391
mp 546 8392 2478
mp 8381 8393 2478
mp 2116 8379 8394
mp 8350 2478 2478
intro 8396
intro 8397
mp 8353 8395 8398
intro 8399
dne 8400
mp 2077 8401 2478
mp 656 8349 8402
intro 8403
intro 8404
gen 8405
mp 2080 8327 8406
intro 8407
mp 2083 8317 8408
intro 8409
intro 8410
intro 8411
gen 8412
gen 8413
gen 8414
gen 8415
mp 2092 8316 8416
intro 8417
imp 4439 1436
imp 5621 8419
spec 1962 1 2478
spec 1961 127 8421
spec 8420 17 8422
mp 656 8423 2478
mp 1500 8424 2478
mp 594 8145 8425
mp 503 8426 2478
intro 8427
intro 8428
gen 8429
intro 8430
intro 8431
gen 8432
gen 8433
gen 8434
mp 2071 8418 8435
intro 8436
= 59 163
imp 8438 89
all 8439
imp 8440 89
imp 594 2036
imp 503 8442
all 8443
imp 8444 89
imp 2032 8445
imp 8446 89
imp 8447 89
imp 97 8448
imp 8449 89
= 55 127
imp 8451 89
all 8452
imp 8453 89
imp 656 2036
imp 594 8455
all 8456
imp 8457 89
imp 8454 8458
imp 8459 89
imp 8460 89
imp 2032 8461
imp 8462 89
= 59 161
imp 8464 89
all 8465
imp 8466 89
= 59 7218
imp 8468 89
all 8469
imp 8470 89
imp 2077 8471
imp 8467 8472
imp 8463 8473
= 55 142
imp 8475 89
all 8476
imp 8477 89
imp 546 2036
imp 656 8479
all 8480
imp 8481 89
imp 8478 8482
imp 8483 89
imp 8484 89
imp 8454 8485
imp 8486 89
= 59 7560
imp 8488 89
all 8489
imp 8490 89
imp 2009 8491
imp 2014 8492
imp 8487 8493
all 8494
imp 1990 656
imp 546 8496
all 8497
imp 8498 89
imp 1982 8499
imp 8500 89
imp 8501 89
imp 1986 8502
imp 8503 89
imp 2004 2014
imp 2009 8505
imp 8504 8506
all 8507
all 8508
spec 2021 1 2478
spec 2020 5 8510
spec 8509 51 8511
spec 8495 17 8512
spec 8474 1 8513
spec 2047 1 2478
spec 2046 5 8515
mp 2051 8516 2478
mp 8450 8514 8517
* 1 17
= 8519 70
spec 8439 17 2478
* 1 127
= 473 8522
spec 66 17 2478
spec 8523 1 8524
subst 8299 70 8519 8525 8296
mp 8520 8521 8526
intro 8527
mp 8441 8518 8528
mp 2055 8529 2478
subst 1436 7560 17 7908 8530
intro 8531
mp 2056 2478 8532
mp 594 8325 2478
intro 8534
mp 2057 8533 8535
intro 8536
intro 8537
gen 8538
gen 8539
gen 8540
mp 2064 8437 8541
intro 8542
spec 97 5 2478
mp 2032 2478 8544
mp 97 2478 8159
spec 2024 1 2478
spec 2023 51 8547
mp 1136 8548 8147
intro 8549
intro 8550
gen 8551
mp 2039 8546 8552
intro 8553
mp 2042 8545 8554
intro 8555
intro 8556
gen 8557
gen 8558
mp 2048 8543 8559
intro 8560
spec 92 5 2478
subst 1413 5 1 2478 8562
intro 8563
gen 8564
gen 8565
mp 2025 8561 8566
intro 8567
* 127 671
= 59 8569
imp 8570 89
all 8571
imp 8572 89
* 127 339
= 59 8574
imp 8575 89
all 8576
imp 8577 89
* 142 678
= 59 8579
imp 8580 89
all 8581
imp 8582 89
* 142 671
= 59 8584
imp 8585 89
all 8586
imp 8587 89
imp 8588 503
imp 8583 8589
all 8590
imp 8591 89
imp 8578 8592
imp 8593 89
imp 8594 89
imp 8573 8595
imp 8596 89
imp 8597 89
all 8598
* 339 849
= 59 8600
imp 8601 89
all 8602
imp 8603 89
imp 8604 1379
all 8605
imp 8606 89
imp 503 8607
imp 8608 89
imp 8609 89
imp 8583 8610
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
* 5 127
* 5 142
spec 1957 8617 2478
spec 8615 8616 8618
* 127 142
= 70 8620
imp 8621 89
all 8622
imp 8623 89
= 473 8574
imp 8625 89
all 8626
imp 8627 89
= 473 8569
imp 8629 89
all 8630
imp 8631 89
mp 8594 2478 2478
intro 8633
intro 8634
mp 8596 2478 8635
intro 8636
dne 8637
mp 8591 2478 2478
intro 8639
intro 8640
mp 8593 8638 8641
intro 8642
dne 8643
spec 8590 17 8644
= 2000 2000
spec 8630 339 2478
refl 2000
law 8648
mp 8646 8647 8649
intro 8650
mp 8632 8645 8651
= 2005 2005
spec 8626 142 2478
refl 2005
law 8655
mp 8653 8654 8656
intro 8657
mp 8628 8652 8658
* 142 339
= 473 8660
imp 8661 89
all 8662
imp 8663 89
= 70 8660
imp 8665 89
all 8666
imp 8667 89
imp 1413 4156
imp 1500 8669
= 1442 17
imp 8671 89
all 8672
imp 8673 89
imp 1436 4439
imp 8674 8675
all 8676
spec 1962 17 2478
spec 8677 5 8678
spec 8670 8620 8679
= 473 8584
imp 8681 89
all 8682
imp 8683 89
= 473 8579
imp 8685 89
all 8686
imp 8687 89
* 339 678
= 59 8689
imp 8690 89
all 8691
imp 8692 89
imp 8693 594
imp 8604 8694
= 70 8584
imp 8696 89
all 8697
imp 8698 89
all 8695
imp 8700 89
imp 8699 8701
= 70 8579
imp 8703 89
all 8704
imp 8705 89
imp 8702 89
imp 8707 89
imp 8706 8708
mp 8707 2478 2478
intro 8710
intro 8711
mp 8709 2478 8712
intro 8713
dne 8714
mp 8700 2478 2478
intro 8716
intro 8717
mp 8702 8715 8718
intro 8719
dne 8720
spec 8695 17 8721
mp 8688 8722 2478
mp 8684 8723 2478
mp 477 8680 8724
* 339 671
= 59 8726
imp 8727 89
all 8728
imp 8729 89
* 339 17
* 8731 1
= 8732 1440
imp 8733 89
all 8734
imp 8735 89
imp 1436 8736
* 8365 1
= 8738 5724
imp 8739 89
all 8740
imp 8741 89
imp 1436 8742
all 8743
spec 1971 127 2478
spec 8744 1 8745
spec 8737 142 8746
imp 2727 4444
all 8748
imp 8749 89
imp 4443 8750
imp 8751 89
imp 8752 89
imp 5576 8753
mp 8752 2478 2478
intro 8755
intro 8756
mp 8754 2478 8757
intro 8758
dne 8759
mp 8749 2478 2478
intro 8761
intro 8762
mp 8751 8760 8763
intro 8764
dne 8765
spec 8748 1 8766
* 1473 1
= 8768 8579
imp 8769 89
all 8770
imp 8771 89
imp 1917 89
imp 8736 1436
imp 5612 8774
imp 8742 1436
imp 2529 8776
all 8777
spec 1977 127 2478
spec 8778 1 8779
spec 8775 671 8780
mp 8773 8781 2478
= 1 1473
refl 473
law 8784
subst 8783 473 5 2478 8785
mp 8706 2478 2478
intro 8787
intro 8788
mp 8709 2478 8789
intro 8790
dne 8791
subst 8604 5 473 8786 8792
mp 8772 8782 8793
mp 2366 8767 8794
= 8768 8584
imp 8796 89
all 8797
imp 8798 89
spec 8775 339 8780
mp 8773 8800 2478
mp 8699 2478 2478
intro 8802
intro 8803
mp 8702 8715 8804
intro 8805
dne 8806
subst 8693 5 473 8786 8807
mp 8799 8801 8808
mp 1990 8795 8809
mp 546 8747 8810
subst 8730 473 5 2478 8811
mp 8668 8725 8812
mp 8664 2478 8813
intro 8814
gen 8815
mp 1412 8659 8816
intro 8817
dne 8818
mp 8624 2478 8819
intro 8820
gen 8821
mp 8599 8619 8822
intro 8823
dne 8824
mp 2014 2478 8825
intro 8826
* 5 17
= 1 2010
= 8522 0
spec 49 17 2478
subst 8830 0 5 8184 8831
refl 8828
law 8833
subst 8829 8828 0 8832 8834
spec 102 1 2478
subst 1436 0 8828 8835 8836
mp 2014 2478 8837
intro 8838
mp 8165 8827 8839
intro 8840
dne 8841
intro 8842
intro 8843
intro 8844
gen 8845
gen 8846
gen 8847
gen 8848
gen 8849
mp 2022 8568 8850
intro 8851
spec 475 1 2478
= 142 208
imp 8854 89
all 8855
spec 213 127 2478
mp 8773 8857 2478
= 163 17
* 163 208
= 8860 235
* 161 208
* 127 208
= 8862 8863
= 161 127
imp 8864 8865
* 6396 208
= 8867 236
= 6396 5
imp 8868 8869
all 8870
spec 244 163 2478
spec 8871 17 8872
spec 8866 1 8873
* 161 1
= 8875 473
* 161 339
= 8877 1
* 1864 5
* 8354 17
= 8880 1
= 1442 5849
spec 66 142 2478
spec 8882 17 8883
subst 8881 161 2005 8884 2478
* 5 8620
= 1 8880
* 8620 5
* 8660 17
= 8889 1
* 127 8617
* 142 2000
= 8892 1
* 8616 142
* 2005 1
* 17 1475
= 8895 8896
* 163 1
* 127 59
= 8898 8899
all 8900
spec 86 5 2478
spec 8901 127 8902
spec 8897 142 8903
* 163 142
= 8877 5849
* 1 142
= 1475 8907
spec 66 127 2478
spec 8908 5 8909
refl 8905
law 8911
subst 8906 163 8616 8910 8912
= 1 8877
* 142 70
= 8875 8915
* 1440 1
* 339 59
= 8917 8918
all 8919
spec 86 127 2478
spec 8920 5 8921
spec 8916 142 8922
subst 8914 8905 8891 8923 8912
subst 8893 8905 8894 8913 8924
subst 8893 8894 8886 8904 8925
* 127 1473
* 142 8731
= 8928 1475
spec 8882 5 8883
refl 8927
law 8931
subst 8929 1473 8617 8930 8932
* 8660 1
* 142 1442
= 8934 8935
spec 8920 142 8921
spec 8936 5 8937
subst 8890 8927 8891 8933 8938
subst 8890 8891 8886 8926 8939
= 8880 8519
spec 8882 127 8883
refl 8879
law 8943
subst 8941 1864 8620 8942 8944
subst 8881 8888 8886 8940 8945
subst 8887 8879 8886 8946 8944
subst 8878 8894 8886 8904 8913
subst 8878 8886 8879 8947 8948
subst 8878 8879 2005 8885 8949
subst 8876 142 208 2478 8950
mp 8861 8874 8951
mp 8859 2478 8952
intro 8953
gen 8954
mp 8856 8858 8955
intro 8956
dne 8957
mp 1433 8853 8958
intro 8959
mp 477 2478 8960
intro 8961
gen 8962
mp 1967 2478 8963
intro 8964
dne 8965
intro 8966
intro 8967
gen 8968
gen 8969
gen 8970
mp 1978 8852 8971
intro 8972
* 1864 1
= 8974 161
imp 8975 89
all 8976
imp 8977 89
spec 8976 1 2478
= 8879 1
* 127 70
* 142 163
= 8982 1475
refl 8981
law 8984
subst 8983 70 5 2478 8985
* 1 2010
= 1 8982
= 8982 1
* 127 8519
* 142 8616
= 8991 1
* 1 527
* 5 1864
= 8994 59
spec 8908 17 8909
refl 8993
law 8997
subst 8995 527 2010 8996 8998
* 8522 17
* 8617 1
* 5 1475
= 9001 9002
spec 86 1 2478
spec 85 127 9004
spec 9003 17 9005
* 473 17
* 1473 127
= 9008 8522
spec 8908 1 8909
refl 9007
law 9011
subst 9009 473 8522 9010 9012
= 1 9008
* 142 59
= 8768 9015
spec 8920 1 8921
spec 9016 17 9017
subst 9014 9007 8990 9018 9012
subst 8992 9007 9000 9013 9019
subst 8992 9000 8993 9006 9020
subst 8992 8993 8987 8999 9021
subst 8983 70 8519 8525 8985
subst 8989 8990 8987 9022 9023
subst 8988 8981 8987 9024 8985
* 2010 1
= 8888 1
* 17 8522
= 8891 1
* 8519 127
* 8616 1
* 5 473
= 9031 9032
spec 85 17 9004
spec 9033 127 9034
* 70 127
= 8905 8907
refl 9036
law 9038
subst 9037 70 8519 8525 9039
= 1 8905
all 9016
spec 86 17 2478
spec 9042 1 9043
spec 8900 127 9044
subst 9041 9036 9028 9045 9039
subst 9029 9036 9030 9040 9046
subst 9029 9030 8987 9035 9047
* 17 473
= 8927 473
refl 9049
law 9051
subst 9050 473 8522 9010 9052
* 8620 1
* 127 1475
= 9054 9055
spec 9042 127 9043
spec 9056 1 9057
subst 9027 9049 9028 9053 9058
subst 9027 9028 8987 9048 9059
= 8879 64
refl 1964
law 9062
subst 9061 527 2010 8996 9063
subst 8980 9026 8987 9060 9064
subst 8980 8987 8981 9025 9065
subst 8980 8981 163 8986 9066
mp 1965 8979 9067
intro 9068
mp 8978 2478 9069
intro 9070
gen 9071
mp 1435 2478 9072
intro 9073
dne 9074
intro 9075
gen 9076
gen 9077
gen 9078
mp 1972 8973 9079
intro 9080
= 9015 17
spec 2596 59 2478
* 339 69
= 9084 1
* 8731 5
= 9086 1
= 9086 64
refl 8768
law 9089
subst 9088 1473 127 2478 9090
subst 9087 473 17 2478 9091
= 1 9086
* 339 70
= 8732 9094
* 5724 1
* 671 59
= 9096 9097
all 9098
spec 86 142 2478
spec 9099 5 9100
spec 9095 1 9101
subst 9093 8768 9015 9102 9090
subst 9085 8768 17 9092 9103
mp 9082 9083 9104
intro 9105
mp 2598 2478 9106
intro 9107
gen 9108
mp 476 2478 9109
intro 9110
dne 9111
mp 2581 2478 9112
intro 9113
gen 9114
mp 476 2478 9115
intro 9116
dne 9117
intro 9118
intro 9119
gen 9120
gen 9121
gen 9122
mp 1963 9081 9123
intro 9124
= 25 17
imp 9126 89
all 9127
imp 9128 89
= 128 127
imp 9130 89
all 9131
imp 9132 89
imp 2253 89
all 9134
imp 9135 89
imp 9133 9136
= 25 142
imp 9138 89
all 9139
imp 9140 89
imp 9141 1952
all 9142
spec 1955 5 2478
spec 9143 5 9144
spec 9137 1 9145
spec 107 5 2478
mp 9129 9146 9147
gen 9148
gen 9149
mp 1958 9125 9150
intro 9151
= 25 258
imp 9153 89
all 9154
imp 9155 89
imp 9156 1952
all 9157
all 9158
imp 1955 9159
all 9160
= 25 0
imp 9162 89
all 9163
imp 9164 89
imp 9165 1952
all 9166
all 9167
ind 1955
imp 594 1778
all 9170
imp 9171 89
imp 92 9172
imp 9173 89
imp 9174 89
imp 503 9175
imp 9176 89
spec 1950 1 2478
= 70 17
imp 9179 89
all 9180
imp 9181 89
imp 594 594
imp 503 9183
all 9184
imp 9185 89
imp 9182 9186
imp 9187 89
imp 9188 89
imp 1436 9189
imp 9190 89
spec 1404 5 2478
mp 9165 9192 2478
subst 1809 5 0 9193 4223
subst 9191 0 5 9194 4460
mp 9177 9178 9195
intro 9196
intro 9197
gen 9198
gen 9199
mp 9168 9169 9200
imp 1788 7474
= 1791 17
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
imp 280 9207
imp 9208 89
imp 652 9209
imp 9210 89
imp 9202 9211
imp 9212 89
imp 9213 89
all 9214
spec 1826 1 2478
spec 1825 5 9216
imp 1943 89
all 9218
imp 9219 89
imp 1526 89
all 9221
= 25 339
imp 9223 89
all 9224
imp 9225 89
imp 9226 1952
= 25 671
imp 9228 89
all 9229
imp 9230 89
imp 9231 1952
all 9232
spec 9233 1 2478
spec 9227 17 9234
= 7 720
imp 9236 89
all 9237
imp 9238 89
spec 487 1 2478
spec 486 127 9240
= 128 720
imp 9242 89
all 9243
imp 9244 89
imp 794 201
imp 1923 9246
= 824 17
imp 9248 89
all 9249
imp 9250 89
imp 123 3815
imp 9251 9252
all 9253
spec 140 208 2478
spec 9254 17 9255
spec 9247 258 9256
mp 9210 2478 2478
intro 9258
intro 9259
mp 9212 2478 9260
intro 9261
dne 9262
= 0 17
imp 9264 89
= 2 127
imp 9266 89
all 9267
imp 9268 89
spec 2567 17 2568
spec 112 17 2478
mp 9269 9270 9271
subst 206 0 17 2478 2572
mp 1788 2478 9273
intro 9274
mp 9265 9272 9275
mp 652 9263 9276
mp 280 2478 2478
intro 9278
intro 9279
mp 9208 9277 9280
intro 9281
dne 9282
mp 280 9257 9283
mp 9245 9284 2478
mp 9239 9241 9285
mp 542 9235 9286
imp 7409 89
all 9288
imp 9289 89
spec 9288 1 2478
= 17 127
imp 5611 9292
= 246 339
imp 9294 89
all 9295
imp 9296 89
+ 1442 127
= 9298 142
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
imp 1863 9303
imp 9304 89
imp 9297 9305
imp 9306 89
imp 9293 9307
imp 9308 89
imp 7139 7409
imp 9309 9310
= 5 142
imp 2528 9312
+ 2609 17
= 9314 339
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
imp 842 9319
imp 9320 89
imp 2548 9321
imp 9322 89
imp 9313 9323
imp 9324 89
imp 2366 7131
all 9326
imp 9327 89
imp 546 9328
imp 9329 89
imp 9330 89
imp 1990 9331
imp 9332 89
imp 3317 9333
imp 9325 9334
all 9335
= 671 0
imp 9337 1918
= 246 678
imp 9339 89
all 9340
imp 9341 89
= 184 678
imp 9343 89
all 9344
imp 9345 89
+ 2715 17
= 9347 127
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
imp 9346 9352
imp 9353 89
imp 9342 9354
imp 9355 89
imp 9338 9356
imp 9357 89
imp 5718 4958
imp 9358 9359
all 9360
all 9361
spec 1948 127 2478
spec 9362 17 9363
spec 9336 5 9364
spec 9311 1 9365
mp 1935 9366 2478
mp 1526 9367 2478
mp 1943 9291 9368
intro 9369
mp 9290 2478 9370
intro 9371
gen 9372
mp 9222 9287 9373
intro 9374
dne 9375
mp 9220 2478 9376
intro 9377
gen 9378
mp 9215 9217 9379
intro 9380
dne 9381
mp 1952 2478 9382
intro 9383
subst 9191 0 5 8184 4460
mp 9177 9178 9385
intro 9386
mp 1952 2478 9387
intro 9388
mp 8165 9384 9389
intro 9390
dne 9391
intro 9392
gen 9393
gen 9394
intro 9395
gen 9396
mp 9161 9201 9397
mp 1956 9152 9398
intro 9399
imp 7170 7409
imp 1990 1379
all 9402
imp 9403 89
imp 503 9404
imp 9405 89
imp 9406 89
imp 546 9407
imp 9408 89
imp 594 7131
all 9410
imp 9411 89
imp 546 9412
imp 9413 89
imp 9414 89
imp 503 9415
imp 9416 89
imp 9409 9417
all 9418
spec 1399 17 2478
spec 9419 127 9420
spec 9401 1 9421
= 8067 8102
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 7139 7170
imp 9429 9430
+ 339 2534
= 9432 7174
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 546 3309
all 9440
imp 9441 89
imp 1990 9442
imp 9443 89
imp 9444 89
imp 656 9445
imp 9446 89
imp 9447 3317
imp 9439 9448
all 9449
spec 7213 5 7214
spec 9450 17 9451
spec 9431 1 9452
imp 5611 1789
+ 1442 5
= 9455 142
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
imp 1873 9460
imp 9461 89
imp 9297 9462
imp 9463 89
imp 9454 9464
imp 9465 89
imp 9466 8109
= 1 142
imp 1808 9468
= 1811 339
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
imp 557 9474
imp 9475 89
imp 464 9476
imp 9477 89
imp 9469 9478
imp 9479 89
+ 671 473
= 1424 9481
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 9480 9488
all 9489
spec 1915 17 2478
spec 9490 127 9491
spec 9467 5 9492
mp 1935 9493 2478
mp 8066 9453 9494
mp 1526 9495 2478
mp 1518 9422 9496
intro 9497
intro 9498
gen 9499
gen 9500
gen 9501
gen 9502
mp 1949 9400 9503
intro 9504
imp 1788 206
= 8238 142
imp 9507 89
imp 1832 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 652 9513
imp 9514 89
imp 9506 9515
imp 9516 89
imp 9517 89
all 9518
= 281 339
imp 9520 89
imp 280 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 464 9526
imp 9527 89
imp 1850 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
spec 1858 17 2478
spec 9533 5 9534
+ 339 1475
= 1474 9536
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
spec 9541 1 2478
+ 5 70
+ 127 7562
= 9545 9546
spec 1907 0 2478
= 1424 1
+ 163 17
= 9550 1
+ 142 7227
= 1 9552
= 9552 1
= 9552 143
refl 9546
law 9556
subst 9555 7562 0 7577 9557
subst 9554 5520 127 7376 9558
subst 9553 9546 127 9559 9557
= 5 127
imp 1788 9561
+ 473 17
= 9563 142
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
imp 899 9568
imp 9569 89
imp 652 9570
imp 9571 89
imp 9562 9572
imp 9573 89
imp 1917 1808
= 162 339
imp 9576 89
imp 1873 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 538 9582
imp 9583 89
imp 9575 9584
imp 9585 89
imp 1917 9468
+ 1475 5
= 9588 339
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 1832 9593
imp 9594 89
imp 538 9595
imp 9596 89
imp 9587 9597
imp 9598 89
imp 9599 9507
imp 9586 9600
imp 5611 1808
= 7 671
imp 9603 89
all 9604
imp 9605 89
+ 8731 1
= 9607 671
imp 9608 89
imp 9606 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 9297 9614
imp 9615 89
imp 9602 9616
imp 9617 89
imp 5611 4323
= 9455 671
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
imp 1873 9624
imp 9625 89
imp 9297 9626
imp 9627 89
imp 9619 9628
imp 9629 89
imp 9630 1875
imp 9618 9631
all 9632
= 1833 678
imp 9634 89
imp 1832 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
imp 652 9640
imp 9641 89
imp 1828 9642
imp 9643 89
= 1 671
imp 1788 9645
= 1791 678
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
imp 280 9651
imp 9652 89
imp 652 9653
imp 9654 89
imp 9646 9655
imp 9656 89
= 281 671
imp 9657 9658
imp 9644 9659
all 9660
all 9661
spec 1903 127 2478
spec 9662 17 9663
spec 9633 1 9664
spec 9601 5 9665
mp 9517 9666 2478
mp 9574 9667 2478
subst 9551 127 9546 9560 9668
+ 8519 5
= 1 9550
= 9550 42
refl 1811
law 9673
subst 9672 70 8519 8525 9674
subst 9671 1811 9670 9675 9674
+ 5 8519
= 25 42
spec 15 5 2478
spec 9678 8519 9679
= 1424 25
refl 9545
law 9682
subst 9681 70 8519 8525 9683
subst 9549 9677 9670 9680 9684
subst 9549 9670 1811 9676 9685
subst 9549 1811 9546 9669 9686
mp 9547 9548 9687
intro 9688
mp 1909 9544 9689
intro 9690
mp 9543 2478 9691
intro 9692
gen 9693
mp 9519 9535 9694
intro 9695
dne 9696
intro 9697
gen 9698
gen 9699
gen 9700
mp 1916 9505 9701
intro 9702
imp 1917 1788
+ 1864 1
= 9705 339
imp 9706 89
imp 1873 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 538 9712
imp 9713 89
imp 9704 9714
imp 9715 89
imp 9599 1837
imp 9716 9717
imp 538 9718
imp 9630 1878
imp 9618 9720
imp 9297 9721
all 9722
imp 9658 89
imp 280 9724
imp 9725 89
imp 9657 9726
imp 9644 9727
imp 652 9728
all 9729
all 9730
spec 1897 127 2478
spec 9731 17 9732
spec 9723 5 9733
spec 9719 1 9734
mp 652 9735 9276
mp 1844 9736 2478
mp 1802 9737 2478
mp 282 2478 2478
intro 9739
intro 9740
mp 284 9738 9741
intro 9742
dne 9743
mp 282 2478 9744
intro 9745
= 617 1
mp 1790 2478 2478
intro 9748
intro 9749
mp 1801 2478 9750
intro 9751
dne 9752
mp 1788 9753 2478
spec 3 1 2478
= 617 13
= 527 1
spec 49 5 2478
= 527 8519
refl 69
law 9760
subst 9759 17 0 2478 9761
subst 9757 8222 0 9758 9762
refl 281
law 9764
subst 9756 69 0 9763 9765
subst 9747 2 1 9755 9766
subst 9747 1 127 9754 9767
mp 282 2478 9768
intro 9769
mp 1973 9746 9770
intro 9771
dne 9772
intro 9773
intro 9774
gen 9775
gen 9776
gen 9777
gen 9778
mp 1904 9703 9779
intro 9780
mp 1841 2478 2478
intro 9782
intro 9783
mp 1843 2478 9784
intro 9785
dne 9786
mp 652 9787 2478
= 617 142
imp 9789 89
imp 1923 9790
imp 9791 89
= 1924 339
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
imp 1923 9797
imp 9798 89
imp 1863 9794
imp 9800 89
+ 8354 1
= 9802 671
imp 9803 89
imp 9606 9804
imp 9805 89
imp 1918 89
imp 4653 9807
+ 1864 5
= 9809 339
imp 9810 89
imp 670 9811
imp 9812 89
= 824 671
imp 9814 89
all 9815
imp 9816 89
+ 8354 17
= 9818 671
imp 9819 89
imp 9817 9820
imp 9821 89
+ 1440 1
= 9823 671
imp 9824 89
imp 9606 9825
imp 9826 89
= 142 5
imp 9828 1881
imp 9829 89
imp 9827 9830
imp 9822 9831
= 721 678
imp 9833 89
all 9834
imp 9835 89
* 671 339
+ 9837 127
= 9838 678
imp 9839 89
imp 9836 9840
imp 9841 89
= 7 678
imp 9843 89
all 9844
imp 9845 89
+ 5724 1
= 9847 678
imp 9848 89
imp 9846 9849
imp 9850 89
= 339 5
imp 4653 89
imp 9852 9853
imp 9854 89
imp 9851 9855
imp 9842 9856
all 9857
= 824 849
imp 9859 89
all 9860
imp 9861 89
* 678 671
+ 9863 17
= 9864 849
imp 9865 89
imp 9862 9866
imp 9867 89
= 2535 849
imp 9869 89
imp 2533 9870
imp 9871 89
= 671 5
imp 9873 1881
imp 9874 89
imp 9872 9875
imp 9868 9876
all 9877
all 9878
= 824 882
imp 9880 89
all 9881
imp 9882 89
+ 5752 17
= 9884 882
imp 9885 89
imp 9883 9886
imp 9887 89
= 7 882
imp 9889 89
all 9890
imp 9891 89
+ 5742 1
= 9893 882
imp 9894 89
imp 9892 9895
imp 9896 89
imp 9897 1883
imp 9888 9898
all 9899
all 9900
all 9901
= 1865 2166
imp 9903 89
imp 1863 9904
imp 9905 89
= 1874 2166
imp 9907 89
imp 1873 9908
imp 9909 89
imp 9910 1883
imp 9906 9911
all 9912
all 9913
all 9914
all 9915
spec 1890 339 2478
spec 9916 142 9917
spec 9902 127 9918
spec 9879 5 9919
spec 9858 1 9920
spec 9832 17 9921
mp 9813 9922 2478
mp 9801 9923 2478
mp 1918 2478 2478
intro 9925
intro 9926
mp 9808 9924 9927
intro 9928
dne 9929
subst 9806 5 17 9930 2478
intro 9931
mp 1863 2478 2478
mp 9793 9933 2478
intro 9934
mp 9801 9932 9935
mp 1869 2478 9936
intro 9937
gen 9938
mp 9795 2478 9939
intro 9940
dne 9941
intro 9942
mp 9796 2478 2478
intro 9944
intro 9945
mp 9798 2478 9946
intro 9947
dne 9948
mp 9796 9943 9949
intro 9950
mp 1923 2478 2478
intro 9952
intro 9953
mp 9798 2478 9954
intro 9955
dne 9956
mp 1923 9951 9957
intro 9958
imp 1917 9312
imp 538 9799
imp 9961 89
imp 9960 9962
mp 9961 2478 2478
intro 9964
intro 9965
mp 9963 2478 9966
intro 9967
dne 9968
mp 538 9969 2478
mp 9799 9959 9970
intro 9971
mp 1834 2478 2478
intro 9973
intro 9974
mp 1836 2478 9975
intro 9976
dne 9977
mp 1834 9972 9978
intro 9979
mp 1832 2478 2478
intro 9981
intro 9982
mp 1836 2478 9983
intro 9984
dne 9985
mp 1832 9980 9986
intro 9987
mp 1837 9988 2478
mp 9792 2478 9989
intro 9990
gen 9991
mp 1839 9788 9992
intro 9993
dne 9994
intro 9995
intro 9996
intro 9997
gen 9998
gen 9999
gen 10000
gen 10001
mp 1898 9781 10002
intro 10003
spec 251 142 2478
= 246 258
imp 10006 89
all 10007
imp 10008 89
= 246 720
imp 10010 89
all 10011
imp 10012 89
imp 3825 250
imp 10013 10014
imp 123 250
imp 464 10016
all 10017
spec 140 51 2478
spec 10018 183 10019
spec 10015 142 10020
imp 112 256
spec 190 0 2478
spec 10022 17 10023
mp 9269 10024 9271
mp 10009 10021 10025
intro 9933
intro 10027
mp 1868 2478 10028
intro 10029
dne 10030
mp 1863 10026 10031
mp 9297 10005 10032
= 142 17
imp 1879 89
imp 10034 10035
imp 10036 89
= 721 6
imp 10038 89
all 10039
imp 10040 89
* 208 142
+ 10042 127
= 10043 671
imp 10044 89
imp 10041 10045
imp 10046 89
* 208 17
+ 10048 5
= 10049 671
imp 10050 89
imp 188 10051
imp 10052 89
= 128 339
imp 10054 89
all 10055
imp 10056 89
= 4694 127
imp 10058 89
all 10059
imp 10060 89
+ 671 1
= 10062 5
imp 10063 89
all 10064
imp 10065 89
= 8 671
imp 10067 89
all 10068
imp 10069 89
imp 10070 4378
imp 10066 10071
spec 229 142 2478
spec 10072 17 10073
= 824 183
imp 10075 89
all 10076
imp 10077 89
* 6 127
+ 10079 17
= 10080 678
+ 58 142
= 10082 678
imp 10083 542
imp 10081 10084
imp 10078 10085
= 721 258
imp 10087 89
all 10088
imp 10089 89
* 183 5
+ 10091 127
= 10092 849
* 183 1
+ 10094 339
= 10095 849
imp 10096 219
imp 10093 10097
imp 10090 10098
all 10099
= 1568 720
imp 10101 89
all 10102
imp 10103 89
+ 4082 142
= 10105 882
= 746 882
imp 10107 219
imp 10106 10108
imp 10104 10109
all 10110
all 10111
= 728 2166
= 731 2166
imp 10114 219
imp 10113 10115
imp 726 10116
all 10117
all 10118
all 10119
= 728 1671
= 731 1671
imp 10122 219
imp 10121 10123
imp 726 10124
all 10125
all 10126
all 10127
all 10128
spec 740 671 2478
spec 10129 1 10130
spec 10120 5 10131
spec 10112 127 10132
spec 10100 17 10133
spec 10086 142 10134
mp 188 10135 2478
mp 10050 10136 2478
mp 10044 10137 2478
mp 10061 10074 10138
= 1568 183
imp 10140 89
all 10141
imp 10142 89
* 6 339
+ 10144 142
= 10145 678
+ 58 17
= 10147 678
imp 10148 10070
imp 10146 10149
imp 10143 10150
= 2135 258
imp 10152 89
all 10153
imp 10154 89
+ 10091 339
= 10156 849
+ 10094 127
= 10158 849
imp 10159 219
imp 10157 10160
imp 10155 10161
all 10162
= 2484 720
imp 10164 89
all 10165
imp 10166 89
+ 4082 671
= 10168 882
imp 10169 10108
imp 10167 10170
all 10171
all 10172
spec 10120 127 10131
spec 10173 5 10174
spec 10163 142 10175
spec 10151 17 10176
mp 10041 10177 2478
mp 10044 10178 2478
mp 10050 10179 2478
mp 10057 10139 10180
mp 10034 2478 10181
+ 10042 5
= 10043 10183
+ 1 142
= 10185 42
imp 10186 10034
+ 1 339
= 10188 13
imp 10189 9852
all 10190
spec 46 127 2478
spec 10191 5 10192
spec 10187 10042 10193
= 10145 1
= 678 1
= 10080 10147
subst 4323 142 17 10181 4456
refl 10049
law 10199
subst 10197 17 142 10198 10200
= 1 10080
subst 10202 10049 671 2478 10200
subst 10196 10049 10183 10201 10203
subst 10195 671 10183 10204 2478
mp 10184 10194 10205
mp 1879 10182 10206
intro 10207
intro 10208
mp 10050 2478 2478
intro 10210
intro 10211
mp 10052 2478 10212
intro 10213
dne 10214
mp 10050 10209 10215
intro 10216
mp 188 2478 2478
intro 10218
intro 10219
mp 10052 2478 10220
intro 10221
dne 10222
mp 188 10217 10223
intro 10224
+ 8522 17
= 10226 678
imp 10227 89
imp 3815 10228
imp 10229 89
subst 10230 339 208 2478 2478
mp 10053 10225 10231
intro 10232
mp 10044 2478 2478
intro 10234
intro 10235
mp 10046 2478 10236
intro 10237
dne 10238
mp 10044 10233 10239
intro 10240
mp 10041 2478 2478
intro 10242
intro 10243
mp 10046 2478 10244
intro 10245
dne 10246
mp 10041 10241 10247
intro 10248
= 1568 5
imp 10250 89
all 10251
imp 10252 89
+ 5849 142
= 10254 678
imp 10255 89
imp 10253 10256
imp 10257 89
subst 10258 339 208 2478 2478
mp 10047 10249 10259
mp 10037 2478 10260
intro 10261
gen 10262
mp 5615 10033 10263
intro 10264
dne 10265
intro 10266
intro 10267
gen 10268
gen 10269
gen 10270
gen 10271
gen 10272
gen 10273
mp 1891 10004 10274
intro 10275
= 281 142
imp 10277 89
imp 280 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
imp 250 10286
spec 293 5 2478
spec 10287 1 10288
mp 250 10289 8284
imp 9519 89
imp 1917 206
imp 1878 89
all 10293
imp 10294 89
imp 538 10295
imp 10296 89
imp 10292 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
spec 10300 5 2478
imp 1837 9716
imp 1878 9618
all 10305
imp 9726 9644
all 10307
all 10308
spec 1848 127 2478
spec 10309 17 10310
spec 10306 5 10311
spec 10304 1 10312
mp 285 10313 2478
mp 1844 10303 10314
intro 10315
mp 10302 2478 10316
intro 10317
gen 10318
mp 287 2478 10319
intro 10320
dne 10321
mp 10291 2478 10322
intro 10323
gen 10324
mp 290 10290 10325
intro 10326
dne 10327
mp 1857 2478 10328
intro 10329
= 0 0
imp 206 10331
* 5 0
+ 10333 1
= 10334 17
imp 10335 89
imp 557 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 250 10341
imp 10342 89
imp 10332 10343
imp 10344 89
spec 1855 0 2478
intro 2572
mp 10332 2478 10347
imp 250 2565
spec 204 0 2478
spec 10349 1 10350
mp 250 10351 2478
mp 2564 10352 8203
intro 10353
dne 10354
intro 10355
mp 10342 10348 10356
intro 10357
mp 10345 10346 10358
intro 10359
mp 1857 2478 10360
intro 10361
mp 207 10330 10362
intro 10363
dne 10364
gen 10365
gen 10366
mp 1859 10276 10367
intro 10368
spec 10349 17 10350
= 246 183
imp 10371 89
all 10372
imp 10373 89
imp 201 250
imp 10374 10375
spec 10018 208 10019
spec 10376 17 10377
spec 10022 1 10023
mp 112 10379 8279
mp 256 10378 10380
mp 284 2478 9280
intro 10382
dne 10383
mp 280 10381 10384
mp 652 10370 10385
subst 1789 17 0 2478 7266
mp 9264 10386 10387
intro 10388
dne 10389
intro 10390
mp 1828 2478 10391
spec 1838 1 2478
mp 285 10393 2478
intro 10394
intro 10395
mp 1841 10392 10396
intro 10397
intro 10398
gen 10399
gen 10400
gen 10401
gen 10402
mp 1849 10369 10403
intro 10404
imp 1802 89
all 10406
imp 10407 89
imp 9599 89
all 10409
imp 10410 89
spec 10409 1 2478
imp 1837 9599
imp 1878 9630
all 10414
imp 9726 9657
all 10416
all 10417
spec 1806 127 2478
spec 10418 17 10419
spec 10415 5 10420
spec 10413 1 10421
mp 285 10422 2478
mp 1802 10412 10423
intro 10424
mp 10411 2478 10425
intro 10426
gen 10427
mp 287 2478 10428
intro 10429
dne 10430
mp 10408 2478 10431
intro 10432
gen 10433
mp 290 10290 10434
intro 10435
dne 10436
mp 1825 2478 10437
intro 10438
= 5 5
imp 206 10440
+ 59 17
= 10442 17
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
imp 201 10447
imp 10448 89
imp 250 10449
imp 10450 89
imp 10441 10451
imp 10452 89
spec 1823 5 2478
intro 4223
mp 10441 2478 10455
mp 10450 10456 10356
intro 10457
mp 10453 10454 10458
intro 10459
mp 1825 2478 10460
intro 10461
mp 207 10439 10462
intro 10463
dne 10464
gen 10465
gen 10466
mp 1827 10405 10467
intro 10468
mp 1790 2478 10391
mp 280 2478 10384
spec 1793 5 2478
mp 284 2478 9741
intro 10473
dne 10474
mp 282 10472 10475
intro 10476
mp 1795 10471 10477
intro 10478
intro 10479
mp 1799 10470 10480
intro 10481
intro 10482
gen 10483
gen 10484
gen 10485
gen 10486
mp 1807 10469 10487
intro 10488
mp 102 2478 8836
spec 92 1 2478
mp 92 2478 10491
intro 2478
intro 10493
gen 10494
mp 1780 10492 10495
intro 10496
mp 1783 10490 10497
intro 10498
gen 10499
mp 1787 10489 10500
intro 10501
+ 1671 995
s 10503
= 328 10504
imp 10505 89
all 10506
imp 10507 89
imp 10508 383
all 10509
all 10510
all 10511
+ 849 722
s 10513
s 10514
* 10515 5
s 10516
= 1686 10517
imp 10518 89
all 10519
imp 10520 89
* 1 10517
+ 10522 1684
= 17 10523
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
imp 10521 10528
imp 10529 89
imp 10530 89
imp 10512 10531
imp 10532 89
imp 10533 89
imp 326 10534
imp 10535 89
imp 10536 89
imp 309 10537
imp 10538 89
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
s 10504
= 328 10546
imp 10547 89
all 10548
imp 10549 89
imp 10550 383
all 10551
all 10552
all 10553
s 10515
* 10555 5
s 10556
= 1733 10557
imp 10558 89
all 10559
imp 10560 89
* 1 10557
+ 10562 1731
= 17 10563
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
imp 10561 10568
imp 10569 89
imp 10570 89
imp 10554 10571
imp 10572 89
imp 10573 89
imp 326 10574
imp 10575 89
imp 10576 89
imp 309 10577
imp 10578 89
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
all 10583
imp 10584 89
imp 10585 89
imp 10545 10586
imp 10587 89
imp 7462 10588
imp 1342 10589
all 10590
all 10591
imp 1771 10592
all 10593
+ 2166 0
s 10595
= 328 10596
imp 10597 89
all 10598
imp 10599 89
imp 10600 383
all 10601
all 10602
all 10603
* 671 142
+ 10605 6396
s 10606
+ 10607 1
s 4015
s 10609
* 10610 5
s 10611
= 10608 10612
imp 10613 89
all 10614
imp 10615 89
* 1 10612
+ 10617 10606
= 17 10618
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
imp 10616 10623
imp 10624 89
imp 10625 89
imp 10604 10626
imp 10627 89
imp 10628 89
imp 326 10629
imp 10630 89
imp 10631 89
imp 309 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
s 10596
= 328 10641
imp 10642 89
all 10643
imp 10644 89
imp 10645 383
all 10646
all 10647
all 10648
+ 1683 6437
s 10650
+ 10651 1
s 10610
* 10653 5
s 10654
= 10652 10655
imp 10656 89
all 10657
imp 10658 89
* 1 10655
+ 10660 10650
= 17 10661
imp 10662 89
all 10663
imp 10664 89
imp 10665 89
imp 10659 10666
imp 10667 89
imp 10668 89
imp 10649 10669
imp 10670 89
imp 10671 89
imp 326 10672
imp 10673 89
imp 10674 89
imp 309 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
imp 10640 10684
imp 10685 89
imp 1135 10686
imp 4191 10687
all 10688
all 10689
ind 1771
+ 1671 0
s 10692
= 328 10693
imp 10694 89
all 10695
imp 10696 89
imp 10697 383
all 10698
all 10699
all 10700
+ 849 0
s 10702
s 10703
* 10704 5
s 10705
= 824 10706
imp 10707 89
all 10708
imp 10709 89
* 1 10706
+ 10711 127
= 17 10712
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
imp 10710 10717
imp 10718 89
imp 10719 89
imp 10701 10720
imp 10721 89
imp 10722 89
imp 326 10723
imp 10724 89
imp 10725 89
imp 309 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
+ 163 70
+ 161 163
= 1 10736
+ 1475 163
= 10738 127
mp 4191 4192 2478
subst 1809 5 0 10740 4223
+ 7232 473
= 10742 127
+ 7232 7225
= 10744 1
+ 0 17
spec 3 17 2478
+ 0 7560
= 7389 2
refl 10748
law 10750
subst 10749 7560 17 7908 10751
+ 1 7225
= 10744 10753
+ 7227 7560
refl 10755
law 10756
subst 10754 7227 0 7379 10757
subst 10745 10748 10746 10752 10758
subst 10745 10746 17 10747 10759
subst 10743 51 1 7479 10760
subst 10739 0 5 10741 10761
refl 10735
law 10763
subst 10737 10735 17 10762 10764
s 4691
= 722 1
+ 51 142
+ 339 0
s 10769
= 1 10770
= 10770 1
+ 142 51
= 4694 10188
spec 15 142 2478
spec 10774 51 10775
+ 339 51
= 1 10777
= 10777 1
= 10770 208
refl 10766
law 10781
subst 10780 4691 142 4693 10782
addS 142 0
law 10784
subst 10779 10766 720 10783 10785
refl 10773
law 10787
subst 10778 10773 720 10786 10788
subst 10772 720 10773 10789 10783
subst 10772 10773 10768 10776 10790
subst 10771 10766 10768 10791 10782
subst 10767 10773 10768 10776 10789
subst 10767 10768 10766 10792 10793
subst 4322 720 10766 10794 2478
subst 10734 17 10735 10765 10795
mp 10640 2478 10796
s 10693
= 328 10798
imp 10799 89
all 10800
imp 10801 89
imp 10802 383
all 10803
all 10804
all 10805
s 10704
* 10807 5
s 10808
= 824 10809
imp 10810 89
all 10811
imp 10812 89
* 1 10809
+ 10814 127
= 17 10815
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
imp 10813 10820
imp 10821 89
imp 10822 89
imp 10806 10823
imp 10824 89
imp 10825 89
imp 326 10826
imp 10827 89
imp 10828 89
imp 309 10829
imp 10830 89
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
all 10835
imp 10836 89
+ 127 17
+ 473 68
* 127 18
+ 1473 10840
= 1 10841
* 127 13
+ 1473 10843
= 10844 1533
* 127 2
+ 1475 10846
= 10847 1533
+ 0 51
* 127 10849
+ 7218 10850
= 10851 1
+ 17 127
= 1 1533
= 143 10185
spec 15 127 2478
spec 10855 17 10856
refl 10838
law 10858
subst 10854 10838 10853 10857 10859
* 17 10849
+ 127 10861
+ 142 10850
= 10863 143
= 10850 1
= 10850 473
spec 3 51 2478
refl 10861
law 10868
subst 10866 10849 51 10867 10869
subst 10865 7560 17 7908 10870
refl 10862
law 10872
subst 10864 10861 17 10871 10873
+ 1 10850
= 10851 10875
+ 7225 10861
refl 10877
law 10878
subst 10876 7225 127 7388 10879
subst 10852 10862 10838 10874 10880
subst 10852 10838 10853 10857 10881
subst 10852 10853 10838 10860 10882
subst 10848 51 1 7479 10883
subst 10845 0 5 10741 10884
refl 10839
law 10886
subst 10842 10839 10838 10885 10887
+ 678 671
s 10889
+ 10890 1
= 10891 4083
imp 10892 89
all 10893
imp 10894 89
+ 4088 10889
= 17 10896
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
imp 10895 10901
imp 10902 89
imp 10903 89
imp 4081 10904
imp 10905 89
imp 10906 89
imp 326 10907
imp 10908 89
imp 10909 89
imp 309 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
all 10916
imp 10917 89
s 10766
= 1008 1
+ 51 10768
s 10770
= 1 10922
= 10922 1
+ 10768 51
+ 51 339
+ 10926 51
= 10927 1
+ 51 10773
+ 51 10777
= 10930 246
refl 10929
law 10932
subst 10931 10773 10768 10776 10933
+ 10926 1
+ 51 4694
= 10935 10936
spec 6186 142 6187
spec 10937 51 10938
subst 10928 10929 10921 10934 10939
s 10768
= 1 10927
+ 10768 0
s 10943
+ 10926 0
s 10945
= 10946 208
add0 10768
law 10948
refl 10944
law 10950
subst 10947 10943 10768 10949 10951
addS 10768 0
law 10953
subst 10928 10944 10941 10952 10954
refl 10925
law 10956
subst 10942 10925 10941 10955 10957
= 10922 208
refl 10919
law 10960
subst 10959 10766 10768 10791 10961
subst 10924 10941 10925 10958 10962
subst 10924 10925 10921 10940 10963
subst 10923 10919 10921 10964 10961
= 1008 208
refl 926
law 10967
subst 10966 720 10768 10793 10968
subst 10920 10941 10925 10958 10969
subst 10920 10925 10921 10940 10970
subst 10920 10921 10919 10965 10971
= 1568 6366
imp 10973 89
all 10974
imp 10975 89
+ 6371 339
= 17 10977
imp 10978 89
all 10979
imp 10980 89
imp 10981 89
imp 10976 10982
imp 10983 89
imp 10984 89
imp 6364 10985
imp 10986 89
imp 10987 89
imp 326 10988
imp 10989 89
imp 10990 89
imp 309 10991
imp 10992 89
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
all 10997
imp 10998 89
= 2135 2176
imp 11000 89
all 11001
imp 11002 89
+ 2181 671
= 17 11004
imp 11005 89
all 11006
imp 11007 89
imp 11008 89
imp 11003 11009
imp 11010 89
imp 11011 89
imp 2174 11012
imp 11013 89
imp 11014 89
imp 326 11015
imp 11016 89
imp 11017 89
imp 309 11018
imp 11019 89
imp 11020 89
all 11021
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
= 2484 2137
imp 11027 89
all 11028
imp 11029 89
+ 2142 678
= 17 11031
imp 11032 89
all 11033
imp 11034 89
imp 11035 89
imp 11030 11036
imp 11037 89
imp 11038 89
imp 2134 11039
imp 11040 89
imp 11041 89
imp 326 11042
imp 11043 89
imp 11044 89
imp 309 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
+ 678 127
s 11054
+ 11055 1
= 11056 7783
imp 11057 89
all 11058
imp 11059 89
+ 7788 11054
= 17 11061
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
imp 11060 11066
imp 11067 89
imp 11068 89
imp 7780 11069
imp 11070 89
imp 11071 89
imp 326 11072
imp 11073 89
imp 11074 89
imp 309 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 7946 11083
imp 11053 11084
= 824 7825
imp 11086 89
all 11087
imp 11088 89
+ 7830 127
= 17 11090
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
imp 11089 11095
imp 11096 89
imp 11097 89
imp 7823 11098
imp 11099 89
imp 11100 89
imp 326 11101
imp 11102 89
imp 11103 89
imp 309 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
= 1535 7864
imp 11113 89
all 11114
imp 11115 89
+ 7869 1533
= 17 11117
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
imp 11116 11122
imp 11123 89
imp 11124 89
imp 7861 11125
imp 11126 89
imp 11127 89
imp 326 11128
imp 11129 89
imp 11130 89
imp 309 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 11112 11139
imp 3769 11140
all 11141
spec 1566 142 2478
spec 11142 127 11143
spec 11085 17 11144
mp 11026 11145 2478
mp 10999 11146 2478
subst 10918 926 10919 10972 11147
subst 10837 10838 10839 10888 11148
mp 10683 10797 11149
intro 11150
intro 11151
intro 11152
gen 11153
gen 11154
mp 10690 10691 11155
+ 2264 1218
s 11157
= 328 11158
imp 11159 89
all 11160
imp 11161 89
imp 11162 383
all 11163
all 11164
all 11165
* 849 339
+ 11167 1682
s 11168
+ 11169 1
+ 882 1187
s 11171
s 11172
* 11173 5
s 11174
= 11170 11175
imp 11176 89
all 11177
imp 11178 89
* 1 11175
+ 11180 11168
= 17 11181
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
imp 11179 11186
imp 11187 89
imp 11188 89
imp 11166 11189
imp 11190 89
imp 11191 89
imp 326 11192
imp 11193 89
imp 11194 89
imp 309 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
s 11158
= 328 11204
imp 11205 89
all 11206
imp 11207 89
imp 11208 383
all 11209
all 11210
all 11211
* 849 142
+ 339 142
* 678 11214
+ 11213 11215
s 11216
+ 11217 1
s 11173
* 11219 5
s 11220
= 11218 11221
imp 11222 89
all 11223
imp 11224 89
* 1 11221
+ 11226 11216
= 17 11227
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
imp 11225 11232
imp 11233 89
imp 11234 89
imp 11212 11235
imp 11236 89
imp 11237 89
imp 326 11238
imp 11239 89
imp 11240 89
imp 309 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
all 11247
imp 11248 89
imp 11249 89
imp 11203 11250
imp 11251 89
+ 2264 882
s 11253
= 328 11254
imp 11255 89
all 11256
imp 11257 89
imp 11258 383
all 11259
all 11260
all 11261
* 678 339
+ 5752 11263
s 11264
+ 11265 1
+ 882 671
s 11267
s 11268
* 11269 5
s 11270
= 11266 11271
imp 11272 89
all 11273
imp 11274 89
* 1 11271
+ 11276 11264
= 17 11277
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
imp 11275 11282
imp 11283 89
imp 11284 89
imp 11262 11285
imp 11286 89
imp 11287 89
imp 326 11288
imp 11289 89
imp 11290 89
imp 309 11291
imp 11292 89
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
s 11254
= 328 11300
imp 11301 89
all 11302
imp 11303 89
imp 11304 383
all 11305
all 11306
all 11307
+ 127 339
* 678 11309
+ 11167 11310
s 11311
+ 11312 1
s 11269
* 11314 5
s 11315
= 11313 11316
imp 11317 89
all 11318
imp 11319 89
* 1 11316
+ 11321 11311
= 17 11322
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
imp 11320 11327
imp 11328 89
imp 11329 89
imp 11308 11330
imp 11331 89
imp 11332 89
imp 326 11333
imp 11334 89
imp 11335 89
imp 309 11336
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
imp 11299 11345
imp 11346 89
+ 2749 3414
s 11348
= 328 11349
imp 11350 89
all 11351
imp 11352 89
imp 11353 383
all 11354
all 11355
all 11356
+ 2166 917
s 11358
s 11359
* 11360 5
s 11361
= 824 11362
imp 11363 89
all 11364
imp 11365 89
* 1 11362
+ 11367 127
= 17 11368
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
imp 11366 11373
imp 11374 89
imp 11375 89
imp 11357 11376
imp 11377 89
imp 11378 89
imp 326 11379
imp 11380 89
imp 11381 89
imp 309 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
* 142 42
+ 8731 11391
+ 8731 1473
+ 1683 8731
= 1 11394
+ 1683 1442
* 339 7567
+ 1683 11397
= 11396 11398
refl 11392
law 11400
subst 11399 42 5 7905 11401
refl 11393
law 11403
subst 11395 11393 11392 11402 11404
* 882 671
+ 142 671
* 849 11407
+ 11406 11408
s 11409
+ 11410 1
= 11411 4083
imp 11412 89
all 11413
imp 11414 89
+ 4088 11409
= 17 11416
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
imp 11415 11421
imp 11422 89
imp 11423 89
imp 4081 11424
imp 11425 89
imp 11426 89
imp 326 11427
imp 11428 89
imp 11429 89
imp 309 11430
imp 11431 89
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
+ 671 127
s 11439
s 11440
+ 671 258
s 11442
+ 678 142
s 11444
s 11445
= 11446 1
+ 127 671
+ 51 11448
+ 51 11449
+ 678 720
s 11451
= 1 11452
= 11452 1
+ 11449 51
+ 142 678
+ 51 11456
+ 11457 51
= 11458 1
+ 11448 51
+ 51 11460
+ 11456 51
+ 51 11462
= 11463 246
= 11462 1
+ 51 671
+ 127 11466
+ 142 246
+ 51 143
= 11468 11469
+ 339 8
+ 5 4694
= 11471 11472
all 11473
spec 34 127 2478
spec 11474 51 11475
spec 11470 671 11476
+ 671 51
+ 127 11478
+ 678 51
+ 142 11480
= 11481 143
spec 5453 51 5454
refl 11479
law 11484
subst 11482 11478 11466 11483 11485
+ 11456 1
+ 142 5439
= 11487 11488
+ 634 1
= 11490 11471
all 11491
spec 23 127 2478
spec 11492 671 11493
spec 11489 51 11494
subst 11465 11479 11467 11486 11495
subst 11465 11467 11449 11477 11496
refl 11461
law 11498
subst 11464 11460 11449 11497 11499
+ 11457 1
+ 51 11487
= 11501 11502
spec 6186 11448 6187
spec 11503 51 11504
subst 11459 11461 11450 11500 11505
s 11449
= 1 11458
+ 11449 0
s 11509
+ 11457 0
s 11511
= 11512 208
add0 11449
law 11514
refl 11510
law 11516
subst 11513 11509 11449 11515 11517
addS 11449 0
law 11519
subst 11459 11510 11507 11518 11520
refl 11455
law 11522
subst 11508 11455 11507 11521 11523
= 11452 208
= 11451 1
+ 671 5477
+ 678 10768
= 11528 1
+ 51 11439
+ 51 11444
= 11531 246
spec 5453 127 5454
refl 11530
law 11534
subst 11532 11439 11448 11533 11535
+ 678 246
+ 51 5439
= 11537 11538
spec 5469 51 5470
spec 11539 127 11540
subst 11529 11530 11449 11536 11541
= 11451 5439
= 720 1
spec 10855 51 10856
= 1 10773
= 10773 1
= 10766 208
refl 5521
law 11549
subst 11548 5520 127 7376 11550
addS 127 0
law 11552
subst 11547 5521 258 11551 11553
refl 5515
law 11555
subst 11546 5515 258 11554 11556
subst 11544 5515 5477 11545 11557
refl 11442
law 11559
subst 11543 258 5477 11558 11560
subst 11526 11527 11449 11542 11561
refl 11443
law 11563
subst 11525 11442 11449 11562 11564
subst 11454 11507 11455 11524 11565
subst 11454 11455 11450 11506 11566
subst 11453 11443 11450 11567 11564
= 11446 208
= 11445 1
s 11448
= 1 11462
+ 11448 0
s 11573
+ 11456 0
s 11575
= 11576 208
add0 11448
law 11578
refl 11574
law 11580
subst 11577 11573 11448 11579 11581
addS 11448 0
law 11583
subst 11465 11574 11571 11582 11584
refl 11460
law 11586
subst 11572 11460 11571 11585 11587
= 11445 208
refl 11440
law 11590
subst 11589 11439 11448 11533 11591
subst 11570 11571 11460 11588 11592
subst 11570 11460 11449 11497 11593
refl 11441
law 11595
subst 11569 11440 11449 11594 11596
subst 11447 11507 11455 11524 11597
subst 11447 11455 11450 11506 11598
subst 11447 11450 11443 11568 11599
mp 11344 2478 2478
intro 11601
intro 11602
mp 11346 2478 11603
intro 11604
dne 11605
subst 11438 11441 11443 11600 11606
subst 11390 11392 11393 11405 11607
mp 11203 2478 11608
s 11349
= 328 11610
imp 11611 89
all 11612
imp 11613 89
imp 11614 383
all 11615
all 11616
all 11617
s 11360
* 11619 5
s 11620
= 824 11621
imp 11622 89
all 11623
imp 11624 89
* 1 11621
+ 11626 127
= 17 11627
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
imp 11625 11632
imp 11633 89
imp 11634 89
imp 11618 11635
imp 11636 89
imp 11637 89
imp 326 11638
imp 11639 89
imp 11640 89
imp 309 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
+ 1442 161
+ 11650 11392
* 142 18
+ 1440 11652
* 339 10838
+ 8365 11654
= 1 11655
* 339 128
+ 2609 11657
+ 5724 6396
+ 11659 11398
= 11658 11660
* 671 7567
+ 127 7567
* 339 11663
+ 11662 11664
= 11665 1
+ 2005 2000
+ 2005 11667
+ 5849 11668
+ 8907 11669
= 1 11660
= 11660 1
+ 5849 2005
+ 8907 11667
+ 11673 11674
+ 4752 8574
* 5 339
+ 8574 8569
+ 11677 11678
+ 11676 11679
= 11680 1
+ 8907 11668
+ 5849 11682
+ 11677 1
+ 4752 11684
+ 11677 6969
= 11685 11686
+ 5413 8
+ 5 6946
= 11688 11689
all 11690
spec 34 5849 2478
spec 11691 8907 11692
spec 11687 11668 11693
+ 2005 11674
+ 5849 11695
+ 8574 11679
+ 4752 11697
= 11698 6969
+ 8574 11684
+ 8574 1
+ 11677 11701
= 11700 11702
+ 8584 8
+ 8584 1
+ 5 11705
= 11704 11706
all 11707
spec 34 2005 2478
spec 11708 8907 11709
spec 11703 11667 11710
refl 11696
law 11712
subst 11699 11695 11682 11711 11713
+ 11676 1
+ 4752 11701
= 11715 11716
+ 5413 5
+ 11718 1
= 11719 11688
all 11720
spec 23 5849 2478
spec 11721 2005 11722
spec 11717 11674 11723
subst 11681 11696 11683 11714 11724
subst 11681 11683 11670 11694 11725
+ 11673 11392
+ 11676 11398
= 11728 11715
= 11398 1
+ 8907 2005
+ 2000 11731
+ 11677 8574
+ 8569 11733
= 11734 1
+ 2000 2005
+ 8907 11736
+ 8569 8574
+ 11677 11738
= 11739 11684
+ 8569 1
+ 1 8569
= 11741 11742
spec 15 2000 2478
spec 11743 2005 11744
refl 11737
law 11746
subst 11740 11736 11667 11745 11747
+ 8569 11684
+ 11677 11741
= 11749 11750
+ 8579 8
+ 8579 1
+ 5 11753
= 11752 11754
all 11755
spec 34 2000 2478
spec 11756 8907 11757
spec 11751 2005 11758
subst 11735 11737 11674 11748 11759
+ 2000 11391
+ 8569 11397
= 11762 11741
= 11397 1
+ 1475 161
+ 1440 6396
= 11766 1
+ 8907 161
+ 11677 6396
= 11769 11684
refl 11768
law 11771
subst 11770 161 2005 8884 11772
+ 1 6396
= 11766 11774
spec 8882 1 8883
refl 11765
law 11777
subst 11775 1475 8907 11776 11778
subst 11767 11768 11731 11773 11779
* 339 8
+ 1440 1442
= 11781 11782
* 671 8
+ 5724 2609
= 11784 11785
all 11786
spec 74 142 2478
spec 11787 1 11788
spec 11783 17 11789
subst 11764 11765 11731 11780 11790
refl 11761
law 11792
subst 11763 11391 11731 11791 11793
+ 1 11397
= 11398 11795
spec 6977 17 6978
subst 11796 8731 2000 11797 11401
subst 11730 11761 11732 11794 11798
subst 11730 11732 11674 11760 11799
refl 11727
law 11801
subst 11729 11392 11674 11800 11802
+ 1 11398
= 11660 11804
= 11659 1
+ 5849 161
+ 4752 6396
= 11808 6969
refl 11807
law 11810
subst 11809 161 2005 8884 11811
= 11659 11774
refl 11650
law 11814
subst 11813 1442 5849 6979 11815
subst 11806 11807 11673 11812 11816
refl 11651
law 11818
subst 11805 11650 11673 11817 11819
subst 11672 11727 11675 11803 11820
subst 11672 11675 11670 11726 11821
subst 11671 11651 11670 11822 11819
+ 5849 2000
+ 2005 2005
+ 8907 11825
+ 11824 11826
+ 4752 8569
+ 8574 8574
+ 11677 11829
+ 11828 11830
= 11831 1
+ 2000 11826
+ 5849 11833
+ 8569 11830
+ 4752 11835
= 11836 6969
= 11835 1
+ 2000 11825
+ 8907 11839
+ 8569 11829
+ 11677 11841
= 11842 11684
= 11841 1
+ 2005 11736
+ 8574 11738
= 11846 11701
refl 11845
law 11848
subst 11847 11736 11667 11745 11849
+ 8569 11701
+ 8574 11741
= 11851 11852
spec 11756 2005 11757
spec 11853 2005 11854
subst 11844 11845 11668 11850 11855
refl 11840
law 11857
subst 11843 11839 11668 11856 11858
spec 11751 11825 11758
subst 11838 11840 11682 11859 11860
refl 11834
law 11862
subst 11837 11833 11682 11861 11863
+ 11828 1
+ 4752 11741
= 11865 11866
spec 11721 2000 11722
spec 11867 11826 11868
subst 11832 11834 11683 11864 11869
subst 11832 11683 11670 11694 11870
+ 17 42
* 142 11872
+ 11824 11873
+ 11828 11664
= 11875 11865
= 11664 1
+ 17 17
+ 1 11878
* 142 11879
+ 127 127
+ 5 11881
* 339 11882
= 11883 1
* 142 11878
+ 1475 11885
* 339 11881
+ 1440 11887
= 11888 1
+ 8907 11885
+ 11677 11887
= 11891 11684
= 11887 1
+ 161 161
+ 6396 6396
= 11895 1
+ 2005 161
+ 8574 6396
= 11898 11701
refl 11897
law 11900
subst 11899 161 2005 8884 11901
= 11895 11774
refl 11894
law 11904
subst 11903 161 2005 8884 11905
subst 11896 11897 11825 11902 11906
+ 6396 1442
= 11657 11908
spec 11787 17 11788
spec 11909 17 11910
subst 11893 11894 11825 11907 11911
refl 11890
law 11913
subst 11892 11885 11825 11912 11914
+ 1 11887
= 11888 11916
refl 11886
law 11918
subst 11917 1475 8907 11776 11919
subst 11889 11890 11826 11915 11920
spec 11783 11878 11789
subst 11884 11886 11826 11921 11922
= 11664 1442
+ 127 8
+ 5 128
= 11925 11926
spec 6127 1 6128
spec 11927 17 11928
refl 11873
law 11930
subst 11924 11872 11879 11929 11931
subst 11877 11880 11826 11923 11932
refl 11874
law 11934
subst 11876 11873 11826 11933 11935
+ 1 11664
= 11665 11937
* 339 42
= 11662 1
+ 1442 8731
+ 5724 1683
= 11942 1
+ 5849 8731
+ 4752 1683
= 11945 6969
refl 11944
law 11947
subst 11946 8731 2000 11797 11948
+ 1 1683
= 11942 11950
refl 11941
law 11952
subst 11951 1442 5849 6979 11953
subst 11943 11944 11824 11949 11954
* 678 8
+ 2534 2715
= 11956 11957
all 11958
spec 74 339 2478
spec 11959 1 11960
spec 11786 17 11961
subst 11940 11941 11824 11955 11962
+ 11939 11873
refl 11964
law 11965
subst 11938 11939 11824 11963 11966
subst 11666 11874 11827 11936 11967
subst 11666 11827 11670 11871 11968
subst 11666 11670 11651 11823 11969
subst 11661 42 5 7905 11970
refl 11653
law 11972
subst 11656 11653 11651 11971 11973
* 849 671
+ 5777 11975
+ 11976 11409
s 11977
+ 11978 1
= 11979 4083
imp 11980 89
all 11981
imp 11982 89
+ 4088 11977
= 17 11984
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
imp 11983 11989
imp 11990 89
imp 11991 89
imp 4081 11992
imp 11993 89
imp 11994 89
imp 326 11995
imp 11996 89
imp 11997 89
imp 309 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
s 11441
s 11443
s 11446
= 12009 1
+ 51 11450
s 11452
= 1 12012
= 12012 1
+ 11450 51
+ 51 11457
+ 12016 51
= 12017 1
+ 51 11455
+ 51 11458
= 12020 246
refl 12019
law 12022
subst 12021 11455 11450 11506 12023
+ 12016 1
+ 51 11501
= 12025 12026
spec 6186 11449 6187
spec 12027 51 12028
subst 12018 12019 12011 12024 12029
s 11450
= 1 12017
+ 11450 0
s 12033
+ 12016 0
s 12035
= 12036 208
add0 11450
law 12038
refl 12034
law 12040
subst 12037 12033 11450 12039 12041
addS 11450 0
law 12043
subst 12018 12034 12031 12042 12044
refl 12015
law 12046
subst 12032 12015 12031 12045 12047
= 12012 208
refl 12008
law 12050
subst 12049 11443 11450 11567 12051
subst 12014 12031 12015 12048 12052
subst 12014 12015 12011 12030 12053
subst 12013 12008 12011 12054 12051
= 12009 208
refl 12007
law 12057
subst 12056 11441 11450 11599 12058
subst 12010 12031 12015 12048 12059
subst 12010 12015 12011 12030 12060
subst 12010 12011 12008 12055 12061
+ 2749 2166
s 12063
= 328 12064
imp 12065 89
all 12066
imp 12067 89
imp 12068 383
all 12069
all 12070
all 12071
s 11976
+ 12073 1
+ 2166 678
s 12075
s 12076
* 12077 5
s 12078
= 12074 12079
imp 12080 89
all 12081
imp 12082 89
* 1 12079
+ 12084 11976
= 17 12085
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
imp 12083 12090
imp 12091 89
imp 12092 89
imp 12072 12093
imp 12094 89
imp 12095 89
imp 326 12096
imp 12097 89
imp 12098 89
imp 309 12099
imp 12100 89
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
s 12064
= 328 12108
imp 12109 89
all 12110
imp 12111 89
imp 12112 383
all 12113
all 12114
all 12115
s 12077
* 12117 5
s 12118
= 824 12119
imp 12120 89
all 12121
imp 12122 89
* 1 12119
+ 12124 127
= 17 12125
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
imp 12123 12130
imp 12131 89
imp 12132 89
imp 12116 12133
imp 12134 89
imp 12135 89
imp 326 12136
imp 12137 89
imp 12138 89
imp 309 12139
imp 12140 89
imp 12141 89
all 12142
imp 12143 89
imp 12144 89
all 12145
imp 12146 89
s 12108
= 328 12148
imp 12149 89
all 12150
imp 12151 89
imp 12152 383
all 12153
all 12154
all 12155
+ 11976 127
s 12157
+ 12158 1
s 12117
* 12160 5
s 12161
= 12159 12162
imp 12163 89
all 12164
imp 12165 89
* 1 12162
+ 12167 12157
= 17 12168
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
imp 12166 12173
imp 12174 89
imp 12175 89
imp 12156 12176
imp 12177 89
imp 12178 89
imp 326 12179
imp 12180 89
imp 12181 89
imp 309 12182
imp 12183 89
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
imp 12147 12190
imp 12107 12191
+ 2627 1671
s 12193
= 328 12194
imp 12195 89
all 12196
imp 12197 89
imp 12198 383
all 12199
all 12200
all 12201
* 1720 5
s 12203
= 721 12204
imp 12205 89
all 12206
imp 12207 89
* 1 12204
+ 12209 142
= 17 12210
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
imp 12208 12215
imp 12216 89
imp 12217 89
imp 12202 12218
imp 12219 89
imp 12220 89
imp 326 12221
imp 12222 89
imp 12223 89
imp 309 12224
imp 12225 89
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
all 12230
imp 12231 89
s 12194
= 328 12233
imp 12234 89
all 12235
imp 12236 89
imp 12237 383
all 12238
all 12239
all 12240
s 1720
* 12242 5
s 12243
= 824 12244
imp 12245 89
all 12246
imp 12247 89
* 1 12244
+ 12249 127
= 17 12250
imp 12251 89
all 12252
imp 12253 89
imp 12254 89
imp 12248 12255
imp 12256 89
imp 12257 89
imp 12241 12258
imp 12259 89
imp 12260 89
imp 326 12261
imp 12262 89
imp 12263 89
imp 309 12264
imp 12265 89
imp 12266 89
all 12267
imp 12268 89
imp 12269 89
all 12270
imp 12271 89
s 12233
= 328 12273
imp 12274 89
all 12275
imp 12276 89
imp 12277 383
all 12278
all 12279
all 12280
s 12242
* 12282 5
s 12283
= 1535 12284
imp 12285 89
all 12286
imp 12287 89
* 1 12284
+ 12289 1533
= 17 12290
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
imp 12288 12295
imp 12296 89
imp 12297 89
imp 12281 12298
imp 12299 89
imp 12300 89
imp 326 12301
imp 12302 89
imp 12303 89
imp 309 12304
imp 12305 89
imp 12306 89
all 12307
imp 12308 89
imp 12309 89
all 12310
imp 12311 89
imp 12272 12312
imp 12232 12313
all 12314
spec 1566 11440 2478
spec 12315 11650 12316
spec 12192 11392 12317
mp 11299 2478 2478
intro 12319
intro 12320
mp 11346 2478 12321
intro 12322
dne 12323
mp 11299 12318 12324
mp 11344 12325 11606
subst 12006 12007 12008 12062 12326
subst 11649 11651 11653 11974 12327
mp 11249 11609 12328
intro 12329
intro 12330
+ 5777 5752
s 12332
+ 12333 1
= 12334 12079
imp 12335 89
all 12336
imp 12337 89
+ 12084 12332
= 17 12339
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
imp 12338 12344
imp 12345 89
imp 12346 89
imp 12072 12347
imp 12348 89
imp 12349 89
imp 326 12350
imp 12351 89
imp 12352 89
imp 309 12353
imp 12354 89
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
all 12359
imp 12360 89
* 849 1533
+ 3983 12362
s 12363
+ 12364 1
= 12365 12119
imp 12366 89
all 12367
imp 12368 89
+ 12124 12363
= 17 12370
imp 12371 89
all 12372
imp 12373 89
imp 12374 89
imp 12369 12375
imp 12376 89
imp 12377 89
imp 12116 12378
imp 12379 89
imp 12380 89
imp 326 12381
imp 12382 89
imp 12383 89
imp 309 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
imp 12361 12393
imp 12394 89
imp 6394 12395
imp 3148 12396
* 2166 142
+ 12398 3983
s 12399
+ 12400 1
= 12401 12204
imp 12402 89
all 12403
imp 12404 89
+ 12209 12399
= 17 12406
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
imp 12405 12411
imp 12412 89
imp 12413 89
imp 12202 12414
imp 12415 89
imp 12416 89
imp 326 12417
imp 12418 89
imp 12419 89
imp 309 12420
imp 12421 89
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
all 12426
imp 12427 89
* 882 1533
+ 6315 12429
s 12430
+ 12431 1
= 12432 12244
imp 12433 89
all 12434
imp 12435 89
+ 12249 12430
= 17 12437
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
imp 12436 12442
imp 12443 89
imp 12444 89
imp 12241 12445
imp 12446 89
imp 12447 89
imp 326 12448
imp 12449 89
imp 12450 89
imp 309 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
imp 12428 12460
imp 12461 89
imp 7946 12462
imp 2402 12463
all 12464
spec 12465 1 2478
spec 12397 17 12466
mp 7517 12467 2478
mp 7636 12468 2478
mp 11347 12331 12469
mp 11252 2478 12470
intro 12471
gen 12472
mp 7519 7520 12473
intro 12474
dne 12475
intro 12476
intro 12477
gen 12478
gen 12479
intro 12480
gen 12481
mp 10594 11156 12482
intro 12483
intro 12484
gen 12485
gen 12486
gen 12487
mp 1777 10502 12488
intro 12489
s 11214
+ 12491 1
= 12492 1634
imp 12493 89
all 12494
imp 12495 89
+ 1639 11214
= 17 12497
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
imp 12496 12502
imp 12503 89
imp 12504 89
imp 1631 12505
imp 12506 89
imp 12507 89
imp 326 12508
imp 12509 89
imp 12510 89
imp 309 12511
imp 12512 89
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
all 12517
imp 12518 89
= 721 7675
imp 12520 89
all 12521
imp 12522 89
+ 7680 142
= 17 12524
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
imp 12523 12529
imp 12530 89
imp 12531 89
imp 7672 12532
imp 12533 89
imp 12534 89
imp 326 12535
imp 12536 89
imp 12537 89
imp 309 12538
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
imp 7703 119
imp 12546 12547
= 721 7783
imp 12549 89
all 12550
imp 12551 89
+ 7788 142
= 17 12553
imp 12554 89
all 12555
imp 12556 89
imp 12557 89
imp 12552 12558
imp 12559 89
imp 12560 89
imp 7780 12561
imp 12562 89
imp 12563 89
imp 326 12564
imp 12565 89
imp 12566 89
imp 309 12567
imp 12568 89
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
all 12573
imp 12574 89
imp 7811 119
imp 12575 12576
all 12577
spec 1304 327 2478
spec 12578 1 12579
spec 12548 18 12580
mp 1662 12581 2478
+ 11440 1
= 12583 7675
imp 12584 89
all 12585
imp 12586 89
+ 7680 11439
= 17 12588
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
imp 12587 12593
imp 12594 89
imp 12595 89
imp 7672 12596
imp 12597 89
imp 12598 89
imp 326 12599
imp 12600 89
imp 12601 89
imp 309 12602
imp 12603 89
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
imp 6394 12610
imp 11026 12611
= 1535 7783
imp 12613 89
all 12614
imp 12615 89
+ 7788 1533
= 17 12617
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
imp 12616 12622
imp 12623 89
imp 12624 89
imp 7780 12625
imp 12626 89
imp 12627 89
imp 326 12628
imp 12629 89
imp 12630 89
imp 309 12631
imp 12632 89
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 7946 12639
imp 2402 12640
all 12641
spec 1566 127 2478
spec 12642 17 12643
spec 12612 5 12644
mp 1595 12645 2478
mp 1622 12646 2478
mp 12519 12582 12647
intro 12648
intro 12649
intro 12650
gen 12651
gen 12652
gen 12653
gen 12654
mp 1670 12490 12655
intro 12656
= 1007 1634
imp 12658 89
all 12659
imp 12660 89
+ 1639 1005
= 17 12662
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
imp 12661 12667
imp 12668 89
imp 12669 89
imp 1631 12670
imp 12671 89
imp 12672 89
imp 326 12673
imp 12674 89
imp 12675 89
imp 309 12676
imp 12677 89
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
imp 12684 89
imp 7517 12685
imp 12686 89
imp 12687 89
all 12688
= 1007 7675
imp 12690 89
all 12691
imp 12692 89
+ 7680 1005
= 17 12694
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
imp 12693 12699
imp 12700 89
imp 12701 89
imp 7672 12702
imp 12703 89
imp 12704 89
imp 326 12705
imp 12706 89
imp 12707 89
imp 309 12708
imp 12709 89
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
imp 2429 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 1257 12722
spec 1047 17 2478
spec 12723 1 12724
mp 1369 12725 2478
s 11309
+ 12727 1
= 12728 7675
imp 12729 89
all 12730
imp 12731 89
+ 7680 11309
= 17 12733
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
imp 12732 12738
imp 12739 89
imp 12740 89
imp 7672 12741
imp 12742 89
imp 12743 89
imp 326 12744
imp 12745 89
imp 12746 89
imp 309 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
all 12753
imp 12754 89
imp 2429 119
imp 3148 12756
all 4261
spec 1304 127 2478
spec 12758 1 12759
spec 12757 17 12760
mp 7517 2478 2478
intro 12762
intro 12763
mp 12686 2478 12764
intro 12765
dne 12766
mp 7517 12761 12767
mp 1595 12768 2478
mp 12684 2478 2478
intro 12770
intro 12771
mp 12686 2478 12772
intro 12773
dne 12774
subst 12755 1 17 12769 12775
mp 12519 2478 12776
intro 12777
gen 12778
mp 12689 12726 12779
intro 12780
dne 12781
intro 12782
intro 12783
gen 12784
gen 12785
gen 12786
mp 1567 12657 12787
intro 12788
spec 1437 5 7982
+ 339 473
= 8008 12791
imp 12792 89
all 12793
imp 12794 89
imp 12795 89
all 12796
imp 12797 89
imp 8022 8015
imp 12798 12799
+ 339 1473
= 12801 1485
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
all 12806
imp 12807 89
= 12801 1476
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
imp 1483 12815
imp 12808 12816
all 12817
spec 1470 5 8043
spec 12818 17 12819
spec 12800 0 12820
= 1424 12791
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
all 12826
imp 12827 89
imp 8022 12828
spec 1494 17 8056
spec 12829 5 12830
imp 8100 8022
imp 5621 12832
spec 8088 17 8090
spec 12833 5 12834
mp 1515 2478 2478
intro 12836
intro 12837
mp 1517 2478 12838
intro 12839
dne 12840
mp 1514 12841 4530
intro 12842
dne 12843
mp 656 12835 12844
mp 1450 12845 2478
mp 7999 12831 12846
mp 8054 12821 12847
spec 1507 17 8128
mp 1517 2478 4537
intro 12850
dne 12851
mp 594 12849 12852
mp 7981 12848 12853
mp 7991 12790 12854
mp 503 2478 12855
mp 656 2478 12844
imp 1990 594
imp 546 12858
all 12859
imp 12860 89
imp 5621 12861
imp 12862 89
imp 12863 89
imp 2331 12864
mp 12863 2478 2478
intro 12866
intro 12867
mp 12865 2478 12868
intro 12869
dne 12870
mp 12860 2478 2478
intro 12872
intro 12873
mp 12862 12871 12874
intro 12875
dne 12876
spec 12859 1 12877
+ 339 69
= 12879 7974
imp 12880 89
all 12881
imp 12882 89
imp 12883 89
all 12884
imp 12885 89
spec 1437 127 7982
= 12879 8047
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
+ 671 163
= 12895 12791
imp 12896 89
all 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
= 12895 7554
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 8022 12909
imp 12902 12910
+ 678 1473
= 12912 1485
imp 12913 89
all 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
= 12912 1476
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
imp 1483 12926
imp 12919 12927
all 12928
spec 1470 127 8043
spec 12929 17 12930
spec 12911 0 12931
+ 339 70
= 7973 12933
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
spec 12829 127 12830
= 9432 8078
imp 12942 89
all 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12948 8022
imp 8385 12949
= 473 678
imp 12951 89
all 12952
imp 12953 89
+ 127 5742
+ 17 2783
= 12955 12956
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 12963 1483
imp 12954 12964
all 12965
spec 1504 142 8089
spec 12966 17 12967
spec 12950 127 12968
mp 546 12969 2478
= 7173 8078
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
all 12975
imp 12976 89
+ 671 2715
= 8111 12978
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
all 12983
imp 12984 89
imp 12977 12985
+ 17 5742
= 12987 7194
imp 12988 89
all 12989
imp 12990 89
imp 12991 89
all 12992
imp 12993 89
imp 12963 12994
all 12995
spec 1495 142 2478
spec 12996 127 12997
spec 12986 17 12998
mp 7162 12999 2478
mp 9429 12970 13000
mp 12940 12941 13001
mp 12894 12932 13002
mp 594 12849 2478
mp 7981 13003 13004
mp 12886 12887 13005
mp 656 12878 13006
mp 546 13007 2478
intro 13008
intro 13009
gen 13010
mp 1520 12857 13011
intro 13012
mp 1523 12856 13013
intro 13014
intro 13015
intro 13016
gen 13017
gen 13018
gen 13019
gen 13020
mp 1532 12789 13021
intro 13022
+ 0 1475
= 1474 13024
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
= 7569 1425
imp 13032 89
all 13033
imp 13034 89
spec 13029 0 2478
= 7563 7974
spec 13033 1 2478
+ 0 163
= 1 13039
= 13039 1
+ 0 8519
spec 3 8519 2478
= 13039 2
refl 7974
law 13045
subst 13044 70 8519 8525 13046
subst 13041 13042 8519 13043 13047
subst 13040 7974 8519 13048 13046
subst 8287 8519 7974 13049 8525
subst 1880 70 7974 13050 8300
subst 7571 5 7974 13051 7581
mp 13037 13038 13052
intro 13053
mp 13035 13036 13054
intro 13055
mp 13031 2478 13056
intro 13057
gen 13058
mp 1435 2478 13059
intro 13060
dne 13061
intro 13062
gen 13063
gen 13064
mp 1509 13023 13065
intro 13066
+ 127 2609
= 8067 13068
imp 13069 89
all 13070
imp 13071 89
imp 13072 89
all 13073
imp 13074 89
+ 142 2715
= 9432 13076
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
all 13081
imp 13082 89
+ 671 5742
+ 339 2783
= 13084 13085
imp 13086 89
all 13087
imp 13088 89
imp 13089 89
all 13090
imp 13091 89
* 678 527
+ 339 13093
= 13094 13076
imp 13095 89
all 13096
imp 13097 89
spec 13090 69 2478
* 671 69
+ 142 13100
* 671 70
+ 127 13102
= 13101 13103
spec 13096 70 2478
= 13094 1
* 8365 5
+ 142 13107
* 1729 17
+ 339 13109
= 13110 1
+ 339 8365
= 13112 1
= 8067 1
+ 127 8738
* 1729 5
+ 142 13116
= 13117 1
* 17 671
* 1 13119
+ 13120 127
* 678 163
+ 142 13122
= 1 13123
= 13123 1
+ 127 13120
spec 10855 13120 10856
= 13123 143
= 13122 1
* 671 8519
* 678 8616
= 13131 1
* 1 8365
* 5 1729
= 13134 59
spec 6954 17 6955
refl 13133
law 13137
subst 13135 8365 13119 13136 13138
* 6976 17
* 5 678
* 13141 1
* 5 2715
= 13142 13143
spec 85 671 9004
spec 13144 17 13145
* 2609 17
* 2534 127
= 13148 8522
spec 6954 1 6955
refl 13147
law 13151
subst 13149 2609 6976 13150 13152
= 1 13148
* 2534 1
* 678 59
= 13155 13156
* 5742 1
* 849 59
= 13158 13159
all 13160
spec 86 671 2478
spec 13161 1 13162
spec 13157 17 13163
subst 13154 13147 13130 13164 13152
subst 13132 13147 13140 13153 13165
subst 13132 13140 13133 13146 13166
subst 13132 13133 13120 13139 13167
= 13122 2715
refl 13102
law 13170
subst 13169 70 8519 8525 13171
subst 13129 13130 13120 13168 13172
refl 13103
law 13174
subst 13128 13102 13120 13173 13175
subst 13125 13126 13121 13127 13176
subst 13124 13103 13121 13177 13175
= 13117 143
= 13116 1
* 13119 1
* 127 678
* 13182 5
= 13183 1
* 17 6976
* 127 13141
= 13186 1
* 8519 671
spec 9033 671 9034
* 70 671
* 163 678
= 13191 6953
refl 13190
law 13193
subst 13192 70 8519 8525 13194
= 1 13191
spec 8900 671 9044
subst 13196 13190 13185 13197 13194
subst 13187 13190 13188 13195 13198
subst 13187 13188 13120 13189 13199
* 17 2609
* 127 2534
= 13202 473
refl 13201
law 13204
subst 13203 2609 6976 13150 13205
* 13182 1
* 127 2715
= 13207 13208
spec 9042 671 9043
spec 13209 1 13210
subst 13184 13201 13185 13206 13211
subst 13184 13185 13120 13200 13212
= 13116 64
refl 8738
law 13215
subst 13214 8365 13119 13136 13216
subst 13180 13181 13120 13213 13217
refl 13115
law 13219
subst 13179 8738 13120 13218 13220
subst 13118 13126 13121 13127 13221
subst 13118 13121 13103 13178 13222
+ 142 64
= 8067 13224
= 1 1729
refl 8365
law 13227
subst 13226 8365 339 2478 13228
refl 1443
law 13230
subst 13225 339 8365 13229 13231
subst 13114 13115 13103 13223 13232
subst 13113 1443 13103 13233 2478
+ 339 8519
= 13110 13235
refl 13108
law 13237
subst 13236 8365 339 2478 13238
subst 13111 1441 13103 13234 13239
* 5 13119
+ 13241 142
= 1 13110
+ 142 13241
spec 10774 13241 10775
= 13110 4694
= 13109 1
* 13119 5
* 13182 17
= 13249 1
* 17 4752
* 127 5413
= 13252 1
* 8828 671
= 9026 9049
spec 8901 17 8902
spec 13255 671 13256
* 69 671
* 527 678
= 13259 6953
spec 8523 5 8524
refl 13258
law 13262
subst 13260 69 8828 13261 13263
= 1 13259
= 1964 8981
spec 9042 5 9043
spec 13266 671 13267
subst 13265 13258 13251 13268 13263
subst 13253 13258 13254 13264 13269
subst 13253 13254 13241 13257 13270
* 17 5724
* 127 5729
= 13273 473
refl 13272
law 13275
subst 13274 5724 4752 6956 13276
spec 13209 5 13210
subst 13250 13272 13251 13277 13278
subst 13250 13251 13241 13271 13279
= 13109 8519
refl 13107
law 13282
subst 13281 8365 13119 13136 13283
subst 13247 13248 13241 13280 13284
subst 13246 13107 13241 13285 13238
subst 13111 13244 13242 13245 13286
subst 13243 13108 13242 13287 13238
= 13094 4694
= 13093 1
* 671 8828
* 678 2010
= 13292 1
* 5 8365
* 17 1729
= 13295 70
refl 13294
law 13297
subst 13296 8365 13119 13136 13298
* 4752 17
* 5413 1
* 17 2715
= 13301 13302
spec 8901 671 8902
spec 13303 17 13304
* 5724 17
* 5729 127
= 13307 8522
refl 13306
law 13309
subst 13308 5724 4752 6956 13310
= 1 13307
* 5729 1
* 678 70
= 13313 13314
spec 13161 5 13162
spec 13315 17 13316
subst 13312 13306 13291 13317 13310
subst 13293 13306 13300 13311 13318
subst 13293 13300 13294 13305 13319
subst 13293 13294 13241 13299 13320
= 13093 2715
refl 13100
law 13323
subst 13322 69 8828 13261 13324
subst 13290 13291 13241 13321 13325
refl 13101
law 13327
subst 13289 13100 13241 13326 13328
subst 13106 13244 13242 13245 13329
subst 13106 13242 13108 13288 13330
subst 13106 13108 13103 13240 13331
mp 13104 13105 13332
intro 13333
mp 13098 13099 13334
intro 13335
mp 13092 2478 13336
intro 13337
gen 13338
mp 1446 2478 13339
intro 13340
dne 13341
mp 13083 2478 13342
intro 13343
gen 13344
mp 1449 2478 13345
intro 13346
dne 13347
mp 13075 2478 13348
intro 13349
gen 13350
mp 1499 2478 13351
intro 13352
dne 13353
intro 13354
intro 13355
gen 13356
gen 13357
gen 13358
gen 13359
mp 1506 13067 13360
intro 13361
spec 9427 1 2478
= 1476 1474
spec 8061 5 2478
+ 142 8731
= 1 13366
refl 1474
law 13368
subst 13367 1474 1476 2478 13369
mp 13364 13365 13370
intro 13371
mp 8063 13363 13372
intro 13373
mp 9429 2478 13374
intro 13375
gen 13376
mp 1479 2478 13377
intro 13378
dne 13379
mp 8066 2478 13380
intro 13381
gen 13382
mp 1482 2478 13383
intro 13384
dne 13385
intro 13386
gen 13387
gen 13388
gen 13389
mp 1496 13362 13390
intro 13391
= 7154 13068
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
= 7173 13076
imp 13400 89
all 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
+ 678 5742
= 13407 13085
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
+ 849 5753
+ 671 3489
= 13415 13416
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
* 849 148
+ 678 13424
= 13425 13085
imp 13426 89
all 13427
imp 13428 89
spec 13421 150 2478
* 678 150
+ 671 13431
* 678 25
+ 142 13433
= 13432 13434
spec 13427 25 2478
= 13425 1
+ 671 1729
+ 13438 2534
+ 678 11213
+ 13440 3976
= 13441 1
+ 339 5729
+ 13443 2534
+ 671 5752
+ 13445 3976
= 13446 1
+ 9432 5729
+ 671 3976
+ 13449 5752
= 13450 1
+ 13076 5729
+ 339 5742
+ 13453 5752
= 13454 1
+ 5413 142
+ 6953 13456
* 849 150
+ 339 13458
= 1 13459
= 13459 1
+ 6953 5413
+ 142 13462
* 5 849
+ 13464 5430
+ 339 13465
= 13466 1
+ 142 5413
+ 6953 13468
+ 339 5430
+ 13464 13470
+ 13464 1
= 13471 13472
spec 10774 5413 10775
refl 13469
law 13475
subst 13473 13468 13456 13474 13476
+ 339 13472
+ 13464 4694
= 13478 13479
+ 671 8
+ 5 10062
= 13481 13482
all 13483
spec 34 142 2478
spec 13484 6953 13485
spec 13480 5413 13486
subst 13467 13469 13457 13477 13487
= 13459 4694
= 13458 1
* 678 42
* 849 7567
= 13492 1
+ 2715 5729
+ 5742 5752
= 13495 1
+ 6953 5729
+ 13464 5752
= 13498 13472
= 2783 5507
spec 66 678 2478
spec 13500 17 13501
refl 13497
law 13503
subst 13499 5729 5413 13502 13504
+ 1 5752
= 13495 13506
spec 13500 1 13501
refl 13494
law 13509
subst 13507 2715 6953 13508 13510
subst 13496 13497 13462 13505 13511
* 849 8
+ 5742 2783
= 13513 13514
* 882 8
+ 5753 3489
= 13516 13517
all 13518
spec 74 678 2478
spec 13519 1 13520
spec 13515 17 13521
subst 13493 13494 13462 13512 13522
= 13458 2783
spec 5512 1 5513
refl 13433
law 13526
subst 13524 25 42 13525 13527
subst 13490 13491 13462 13523 13528
refl 13434
law 13530
subst 13489 13433 13462 13529 13531
subst 13461 13463 13457 13488 13532
subst 13460 13434 13457 13533 13531
+ 6953 142
+ 13535 5413
+ 13464 339
+ 13537 5430
= 13538 1
+ 13537 1
= 13540 13479
* 17 882
+ 13542 5
+ 13543 1
+ 13542 8
= 13544 13545
all 13546
spec 23 6953 2478
spec 13547 142 13548
spec 13541 5413 13549
subst 13539 13469 13457 13477 13550
+ 13535 5729
+ 13537 5752
= 13553 13540
refl 13552
law 13555
subst 13554 5729 5413 13502 13556
= 13454 13506
= 13453 1
+ 142 6953
spec 10774 6953 10775
= 13453 4694
refl 13076
law 13563
subst 13562 2715 6953 13508 13564
subst 13559 13560 13535 13561 13565
refl 13452
law 13567
subst 13558 13076 13535 13566 13568
subst 13455 13552 13536 13557 13569
subst 13455 13536 13457 13551 13570
subst 13455 13457 13434 13534 13571
= 13450 13506
refl 13448
law 13574
subst 13573 9432 13076 2478 13575
subst 13451 13452 13434 13572 13576
+ 5413 339
+ 13141 13578
= 1 13450
+ 13141 339
+ 13581 5413
+ 3986 671
+ 13583 5430
= 13584 1
+ 339 5413
+ 13141 13586
+ 671 5430
+ 3986 13588
+ 3986 1
= 13589 13590
= 10062 7361
spec 15 339 2478
spec 13592 5413 13593
refl 13587
law 13595
subst 13591 13586 13578 13594 13596
+ 13583 1
+ 3986 10062
= 13598 13599
+ 4000 5
+ 13601 1
+ 4000 8
= 13602 13603
all 13604
spec 23 13141 2478
spec 13605 339 13606
spec 13600 5413 13607
subst 13585 13587 13579 13597 13608
+ 13581 5729
+ 13583 5752
= 13611 13598
refl 13610
law 13613
subst 13612 5729 5413 13502 13614
= 13449 1
+ 339 13141
spec 13592 13141 13593
= 13449 10062
spec 13500 5 13501
refl 9432
law 13621
subst 13619 2534 13141 13620 13622
subst 13616 13617 13581 13618 13623
subst 13573 9432 13581 13624 13575
subst 13451 13610 13582 13615 13625
subst 13451 13582 13579 13609 13626
subst 13580 13448 13579 13627 13575
+ 13578 13141
+ 5430 671
+ 13630 3986
= 13631 1
+ 5413 13581
+ 5430 13590
+ 3986 5463
= 13634 13635
+ 2275 1
+ 5 13637
= 5444 13638
all 13639
spec 34 5413 2478
spec 13640 13141 13641
spec 13636 339 13642
+ 5413 13617
+ 671 3986
+ 5430 13645
= 13646 5463
refl 13644
law 13648
subst 13647 13617 13581 13618 13649
+ 13630 1
+ 5430 10062
= 13651 13652
spec 5446 339 5447
spec 13653 13141 13654
subst 13632 13644 13633 13650 13655
subst 13632 13633 13579 13643 13656
+ 13578 2534
+ 13630 3976
= 13659 13651
refl 13658
law 13661
subst 13660 2534 13141 13620 13662
+ 1 3976
= 13446 13664
= 13445 1
= 13445 10062
refl 13443
law 13668
subst 13667 5729 5413 13502 13669
subst 13666 13586 13578 13594 13670
refl 13444
law 13672
subst 13665 13443 13578 13671 13673
subst 13447 13658 13629 13663 13674
subst 13447 13629 13579 13657 13675
subst 13447 13579 13448 13628 13676
subst 13447 13448 13434 13577 13677
= 13441 13664
refl 13439
law 13680
subst 13679 13438 13443 2478 13681
subst 13442 13444 13434 13678 13682
+ 13182 671
+ 13141 13684
= 1 13441
+ 13684 13141
* 142 849
+ 13688 678
+ 13689 3986
= 13690 1
+ 13141 671
+ 13182 13692
+ 13688 13590
+ 13688 1
+ 3986 13695
= 13694 13696
* 339 882
+ 13698 8
+ 13698 1
+ 5 13700
= 13699 13701
all 13702
spec 34 13182 2478
spec 13703 13141 13704
spec 13697 671 13705
+ 671 13141
+ 13182 13707
+ 678 3986
+ 13688 13709
= 13710 13695
spec 5453 13141 5454
refl 13708
law 13713
subst 13711 13707 13692 13712 13714
+ 13689 1
+ 13688 5439
= 13716 13717
+ 13698 5
+ 13719 1
= 13720 13699
all 13721
spec 23 13182 2478
spec 13722 671 13723
spec 13718 13141 13724
subst 13691 13708 13693 13715 13725
subst 13691 13693 13685 13706 13726
+ 13684 2534
+ 13689 3976
= 13729 13716
refl 13728
law 13731
subst 13730 2534 13141 13620 13732
= 13440 1
+ 671 13182
spec 5453 13182 5454
= 13440 5439
spec 13500 127 13501
refl 13438
law 13739
subst 13737 1729 13182 13738 13740
subst 13734 13735 13684 13736 13741
subst 13679 13438 13684 13742 13681
subst 13442 13728 13687 13733 13743
subst 13442 13687 13685 13727 13744
subst 13686 13439 13685 13745 13681
+ 13141 13182
+ 671 13747
+ 3986 13688
+ 678 13749
= 13750 1
+ 13141 13735
+ 678 13688
+ 3986 13753
= 13754 13590
refl 13752
law 13756
subst 13755 13735 13684 13736 13757
+ 678 13590
+ 3986 5439
= 13759 13760
spec 5469 13141 5470
spec 13761 13182 13762
subst 13751 13752 13685 13758 13763
= 13425 5439
= 13424 1
* 678 7567
+ 17 142
* 849 13768
= 13769 1
+ 2534 1729
+ 3976 11213
= 13772 1
+ 13141 1729
+ 3986 11213
= 13775 13590
refl 13774
law 13777
subst 13776 1729 13182 13738 13778
+ 1 11213
= 13772 13780
refl 13771
law 13782
subst 13781 2534 13141 13620 13783
subst 13773 13774 13747 13779 13784
* 849 25
+ 3976 2783
= 13786 13787
spec 13519 5 13520
spec 13788 127 13789
subst 13770 13771 13747 13785 13790
= 13424 2783
spec 10855 5 10856
refl 13431
law 13794
subst 13792 150 7567 13793 13795
subst 13766 13767 13747 13791 13796
refl 13432
law 13798
subst 13765 13431 13747 13797 13799
subst 13437 13748 13685 13764 13800
subst 13437 13685 13439 13746 13801
subst 13437 13439 13434 13683 13802
mp 13435 13436 13803
intro 13804
mp 13429 13430 13805
intro 13806
mp 13423 2478 13807
intro 13808
gen 13809
mp 13079 2478 13810
intro 13811
dne 13812
mp 13414 2478 13813
intro 13814
gen 13815
mp 13082 2478 13816
intro 13817
dne 13818
mp 13406 2478 13819
intro 13820
gen 13821
mp 1446 2478 13822
intro 13823
dne 13824
mp 13399 2478 13825
intro 13826
gen 13827
mp 1449 2478 13828
intro 13829
dne 13830
intro 13831
intro 13832
gen 13833
gen 13834
gen 13835
gen 13836
mp 1472 13392 13837
intro 13838
+ 127 161
= 1475 13840
imp 13841 89
all 13842
imp 13843 89
= 1475 161
imp 13845 89
all 13846
imp 13847 89
= 1442 6145
imp 13849 89
all 13850
imp 13851 89
imp 13852 2594
imp 4439 13853
= 2609 18
imp 13855 89
all 13856
imp 13857 89
= 2609 17
imp 13859 89
all 13860
imp 13861 89
imp 13858 13862
imp 2810 13863
all 13864
spec 1422 127 2478
spec 13865 17 13866
spec 13854 163 13867
= 163 163
spec 13846 5 2478
refl 163
law 13871
mp 13869 13870 13872
intro 13873
mp 13848 13868 13874
= 473 1424
spec 13842 1 2478
= 1473 1
= 1 13840
refl 1424
law 13880
subst 13879 1424 1425 2478 13881
+ 0 1473
= 1 13883
= 13883 1
+ 0 8522
spec 3 8522 2478
= 13883 2
refl 1425
law 13889
subst 13888 473 8522 9010 13890
subst 13885 13886 8522 13887 13891
subst 13884 1425 8522 13892 13890
subst 13878 8522 1425 13893 9010
subst 13878 1425 1424 13882 13894
mp 13876 13877 13895
intro 13896
mp 13844 13875 13897
mp 1500 2478 13898
intro 13899
gen 13900
mp 1428 2478 13901
intro 13902
dne 13903
mp 477 2478 13904
intro 13905
gen 13906
mp 1431 2478 13907
intro 13908
dne 13909
intro 13910
gen 13911
gen 13912
mp 1439 13839 13913
intro 13914
+ 5 17
= 473 13916
imp 13917 89
all 13918
imp 13919 89
= 1475 18
imp 13921 89
all 13922
imp 13923 89
imp 13924 4156
imp 2581 13925
= 1442 18
imp 13927 89
all 13928
imp 13929 89
imp 13930 4439
imp 8674 13931
all 13932
spec 1417 17 2478
spec 13933 1 13934
spec 13926 5 13935
mp 1413 13936 2478
spec 9678 1 9679
subst 4156 8 13 13938 2478
mp 13920 13937 13939
intro 13940
intro 13941
gen 13942
gen 13943
gen 13944
mp 1423 13915 13945
intro 13946
= 1475 10838
imp 13948 89
all 13949
+ 1533 1
= 13951 142
imp 13952 89
all 13953
imp 13954 89
spec 102 142 2478
subst 2810 0 17 10387 13956
intro 13957
= 128 0
imp 13959 89
all 13960
imp 13961 89
spec 1404 17 2478
+ 1005 1
+ 0 142
= 13964 13965
imp 13966 89
all 13967
imp 13968 89
+ 0 5
= 6146 13970
imp 13971 89
all 13972
imp 13973 89
= 143 0
imp 13975 89
all 13976
imp 13977 89
imp 13974 13978
= 11490 18
imp 13980 89
all 13981
imp 13982 89
imp 13983 8260
all 13984
spec 181 17 2478
spec 13985 0 13986
spec 13979 127 13987
= 13951 13965
imp 13989 89
all 13990
imp 13991 89
= 13964 1533
imp 13993 89
all 13994
imp 13995 89
+ 7360 1
= 13997 11214
imp 13998 89
all 13999
imp 14000 89
+ 11214 1
= 14002 5
imp 14003 89
all 14004
imp 14005 89
= 13997 5
imp 14007 89
all 14008
imp 14009 89
imp 14006 14010
imp 14001 14011
+ 339 671
+ 14013 1
= 14014 17
imp 14015 89
all 14016
imp 14017 89
= 14014 5
imp 14019 89
all 14020
imp 14021 89
imp 123 14022
imp 14018 14023
all 14024
spec 140 10853 2478
spec 14025 10838 14026
spec 14012 7385 14027
= 10853 10838
= 1005 1
imp 14030 14010
spec 125 10853 2478
spec 14031 10838 14032
mp 14029 14033 10860
mp 13996 14028 14034
= 143 13965
imp 14036 89
all 14037
imp 14038 89
= 14002 339
imp 14040 89
all 14041
imp 14042 89
imp 8264 14006
imp 14043 14044
+ 671 339
+ 14046 1
= 14047 17
imp 14048 89
all 14049
imp 14050 89
= 14047 5
imp 14052 89
all 14053
imp 14054 89
imp 123 14055
imp 14051 14056
all 14057
spec 140 10838 2478
spec 14058 127 14059
spec 14045 7385 14060
mp 13955 14061 2478
= 127 7385
= 142 1
imp 14064 8264
spec 125 127 2478
spec 14065 7385 14066
= 1 13965
refl 7385
law 14069
subst 14068 7385 127 7386 14070
mp 14063 14067 14071
mp 14039 14062 14072
mp 13992 14035 14073
mp 13969 13988 14074
mp 13962 13963 14075
mp 1788 13958 14076
intro 14077
= 9823 142
imp 14079 89
all 14080
imp 14081 89
= 13951 1440
imp 14083 89
all 14084
imp 14085 89
= 14002 8365
imp 14087 89
all 14088
imp 14089 89
+ 8365 1
= 14091 5
imp 14092 89
all 14093
imp 14094 89
imp 14095 14006
imp 14090 14096
spec 14058 1475 14059
spec 14097 127 14098
= 10838 1475
= 1533 1
imp 14101 14006
spec 125 10838 2478
spec 14102 1475 14103
= 1 1440
refl 1475
law 14106
subst 14105 1475 10838 2478 14107
mp 14100 14104 14108
mp 14086 14099 14109
= 9607 142
imp 14111 89
all 14112
imp 14113 89
= 9823 8731
imp 14115 89
all 14116
imp 14117 89
= 14091 1683
imp 14119 89
all 14120
imp 14121 89
+ 1683 1
= 14123 5
imp 14124 89
all 14125
imp 14126 89
imp 14127 14095
imp 14122 14128
+ 1729 1
= 14130 17
imp 14131 89
all 14132
imp 14133 89
= 14130 5
imp 14135 89
all 14136
imp 14137 89
imp 123 14138
imp 14134 14139
all 14140
spec 140 1475 2478
spec 14141 1473 14142
spec 14129 127 14143
= 4694 339
imp 14145 89
all 14146
imp 14147 89
= 10062 671
imp 14149 89
all 14150
imp 14151 89
= 14091 5724
imp 14153 89
all 14154
imp 14155 89
imp 123 14156
imp 14152 14157
= 5439 678
imp 14159 89
all 14160
imp 14161 89
+ 5729 1
= 14163 2534
imp 14164 89
all 14165
imp 14166 89
imp 123 14167
imp 14162 14168
all 14169
= 4018 127
imp 14171 89
all 14172
imp 14173 89
+ 3976 1
= 14175 163
imp 14176 89
all 14177
imp 14178 89
imp 123 14179
imp 14174 14180
all 14181
all 14182
spec 172 142 2478
spec 14183 142 14184
spec 14170 1 14185
spec 14158 5 14186
spec 107 142 2478
mp 14148 14187 14188
imp 507 499
spec 221 5 2478
spec 14190 1 14191
mp 215 14192 2478
mp 219 14189 14193
mp 14118 14144 14194
= 1473 127
= 8731 1
imp 14197 14127
spec 125 1473 2478
spec 14198 127 14199
mp 14196 14200 2478
mp 14114 14195 14201
mp 14082 14110 14202
mp 13955 14078 14203
mp 2598 2478 14204
intro 14205
spec 2615 1 2478
= 8059 1533
+ 1 5724
= 14209 10185
= 5724 142
imp 14210 14211
= 6974 13
= 5729 5
imp 14213 14214
all 14215
spec 46 1442 2478
spec 14216 127 14217
spec 14212 142 14218
= 7154 1
+ 8731 1442
+ 1683 5724
= 14222 1
* 339 25
* 671 150
= 14225 1
= 14225 2609
refl 14224
law 14228
subst 14227 25 5 2478 14229
subst 14226 1440 1533 2478 14230
= 1 14225
* 671 128
+ 1683 2609
= 14233 14234
spec 11959 17 11960
spec 14235 1 14236
subst 14232 14224 14221 14237 14229
subst 14223 14224 1533 14231 14238
= 7154 14209
= 1 1683
refl 8731
law 14242
subst 14241 8731 142 2478 14243
refl 8059
law 14245
subst 14240 142 8731 14244 14246
subst 14220 14221 1533 14239 14247
mp 14208 14219 14248
mp 2595 14207 14249
intro 14250
mp 2617 2478 14251
intro 14252
gen 14253
mp 122 2478 14254
intro 14255
dne 14256
mp 2598 2478 14257
intro 14258
mp 215 14206 14259
intro 14260
dne 14261
mp 2598 2478 14262
intro 14263
gen 14264
mp 13950 2478 14265
intro 14266
dne 14267
mp 2581 2478 14268
intro 14269
gen 14270
mp 476 2478 14271
intro 14272
dne 14273
intro 14274
intro 14275
gen 14276
gen 14277
gen 14278
mp 1418 13947 14279
intro 14280
spec 229 1 2478
spec 228 0 14282
mp 1403 14283 2478
mp 112 14284 8279
intro 14285
gen 14286
mp 1405 14281 14287
intro 14288
mp 1384 2478 2478
intro 14290
intro 14291
mp 1386 2478 14292
intro 14293
dne 14294
mp 503 2478 2478
intro 14296
intro 14297
mp 1383 14295 14298
intro 14299
dne 14300
mp 503 2478 14301
mp 1386 2478 4537
intro 14303
dne 14304
mp 594 2478 14305
mp 656 4527 2478
mp 594 14307 2478
intro 14308
intro 14309
gen 14310
mp 1390 14306 14311
intro 14312
mp 1393 14302 14313
intro 14314
intro 14315
gen 14316
gen 14317
gen 14318
mp 1400 14289 14319
intro 14320
spec 1376 1 2478
mp 1304 2478 2478
intro 14323
intro 14324
mp 1375 14322 14325
intro 14326
dne 14327
gen 14328
mp 1378 14321 14329
intro 14330
= 721 1011
imp 14332 89
all 14333
imp 14334 89
+ 1016 142
= 17 14336
imp 14337 89
all 14338
imp 14339 89
imp 14340 89
imp 14335 14341
imp 14342 89
imp 14343 89
imp 1004 14344
imp 14345 89
imp 14346 89
imp 326 14347
imp 14348 89
imp 14349 89
imp 309 14350
imp 14351 89
imp 14352 89
all 14353
imp 14354 89
imp 14355 89
all 14356
imp 14357 89
imp 7462 119
imp 14358 14359
all 14360
all 14361
imp 14362 89
imp 1373 14363
imp 14364 89
imp 1376 14365
all 14366
imp 1106 119
imp 4191 14368
all 14369
all 14370
= 721 313
imp 14372 89
all 14373
imp 14374 89
+ 318 142
= 17 14376
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
imp 14375 14381
imp 14382 89
imp 14383 89
imp 410 14384
imp 14385 89
imp 14386 89
imp 326 14387
imp 14388 89
imp 14389 89
imp 309 14390
imp 14391 89
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
all 14396
imp 14397 89
imp 1135 119
imp 14398 14399
all 14400
all 14401
imp 14402 89
imp 14371 14403
imp 14404 89
ind 1376
spec 1107 1 2478
mp 1106 14407 2478
subst 7474 1 0 14408 7478
subst 1880 0 1 14409 10740
intro 14410
intro 14411
gen 14412
gen 14413
mp 14371 2478 14414
spec 1137 5 2478
mp 14398 14416 2478
subst 1880 51 1 7479 14417
intro 14418
intro 14419
gen 14420
gen 14421
mp 14402 14415 14422
intro 14423
mp 14405 14406 14424
mp 1373 2478 2478
intro 14426
intro 14427
mp 1375 2478 14428
intro 14429
dne 14430
mp 1373 2478 14431
= 127 8
imp 14433 89
imp 6394 14434
imp 14435 89
imp 14436 89
imp 3148 14437
imp 14438 89
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
all 14443
imp 7946 1259
imp 14445 89
imp 14446 89
imp 2402 14447
imp 14448 89
imp 14449 89
all 14450
imp 14451 89
imp 14452 89
all 14453
imp 14454 89
imp 1662 14455
spec 1272 17 2478
spec 14456 5 14457
mp 14358 14458 2478
= 127 17
= 142 8
imp 14461 89
imp 11112 14462
imp 14463 89
imp 14464 89
imp 3769 14465
imp 14466 89
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
all 14471
= 1568 7675
imp 14473 89
all 14474
imp 14475 89
+ 7680 339
= 17 14477
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
imp 14476 14482
imp 14483 89
imp 14484 89
imp 7672 14485
imp 14486 89
imp 14487 89
imp 326 14488
imp 14489 89
imp 14490 89
imp 309 14491
imp 14492 89
imp 14493 89
all 14494
imp 14495 89
imp 14496 89
all 14497
imp 14498 89
= 328 2977
imp 14500 89
all 14501
imp 14502 89
imp 14503 383
all 14504
all 14505
all 14506
* 7664 5
s 14508
= 824 14509
imp 14510 89
all 14511
imp 14512 89
* 1 14509
+ 14514 127
= 17 14515
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
imp 14513 14520
imp 14521 89
imp 14522 89
imp 14507 14523
imp 14524 89
imp 14525 89
imp 326 14526
imp 14527 89
imp 14528 89
imp 309 14529
imp 14530 89
imp 14531 89
all 14532
imp 14533 89
imp 14534 89
all 14535
imp 14536 89
imp 14537 1259
imp 14538 89
imp 14539 89
imp 7326 14540
imp 14541 89
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
all 14546
imp 14547 89
imp 7811 14548
spec 1272 142 2478
spec 14549 17 14550
mp 14499 14551 2478
= 142 127
= 339 142
= 671 1
subst 4323 142 8 2478 4456
= 5511 18
= 2135 3331
imp 14558 89
all 14559
imp 14560 89
+ 3336 671
= 17 14562
imp 14563 89
all 14564
imp 14565 89
imp 14566 89
imp 14561 14567
imp 14568 89
imp 14569 89
imp 3329 14570
imp 14571 89
imp 14572 89
imp 326 14573
imp 14574 89
imp 14575 89
imp 309 14576
imp 14577 89
imp 14578 89
all 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
= 2484 3416
imp 14585 89
all 14586
imp 14587 89
+ 3421 678
= 17 14589
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
imp 14588 14594
imp 14595 89
imp 14596 89
imp 3413 14597
imp 14598 89
imp 14599 89
imp 326 14600
imp 14601 89
imp 14602 89
imp 309 14603
imp 14604 89
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
imp 7353 14064
imp 14611 14612
= 721 2830
imp 14614 89
all 14615
imp 14616 89
+ 2835 142
= 17 14618
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
imp 14617 14623
imp 14624 89
imp 14625 89
imp 2827 14626
imp 14627 89
imp 14628 89
imp 326 14629
imp 14630 89
imp 14631 89
imp 309 14632
imp 14633 89
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
all 14638
imp 14639 89
= 824 2830
imp 14641 89
all 14642
imp 14643 89
+ 2835 127
= 17 14645
imp 14646 89
all 14647
imp 14648 89
imp 14649 89
imp 14644 14650
imp 14651 89
imp 14652 89
imp 2827 14653
imp 14654 89
imp 14655 89
imp 326 14656
imp 14657 89
imp 14658 89
imp 309 14659
imp 14660 89
imp 14661 89
all 14662
imp 14663 89
imp 14664 89
all 14665
imp 14666 89
imp 14667 119
imp 14640 14668
all 14669
all 14670
= 721 5652
imp 14672 89
all 14673
imp 14674 89
+ 5657 142
= 17 14676
imp 14677 89
all 14678
imp 14679 89
imp 14680 89
imp 14675 14681
imp 14682 89
imp 14683 89
imp 5649 14684
imp 14685 89
imp 14686 89
imp 326 14687
imp 14688 89
imp 14689 89
imp 309 14690
imp 14691 89
imp 14692 89
all 14693
imp 14694 89
imp 14695 89
all 14696
imp 14697 89
imp 5680 119
imp 14698 14699
all 14700
all 14701
imp 14702 89
imp 14671 14703
mp 14671 2478 2478
intro 14705
intro 14706
mp 14704 2478 14707
intro 14708
dne 14709
spec 14670 127 14710
spec 14613 5 14711
mp 14584 14712 2478
mp 3769 14713 2478
refl 127
law 14715
subst 9468 127 5 14714 14716
= 25 18
= 1568 7825
imp 14719 89
all 14720
imp 14721 89
+ 7830 339
= 17 14723
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
imp 14722 14728
imp 14729 89
imp 14730 89
imp 7823 14731
imp 14732 89
imp 14733 89
imp 326 14734
imp 14735 89
imp 14736 89
imp 309 14737
imp 14738 89
imp 14739 89
all 14740
imp 14741 89
imp 14742 89
all 14743
imp 14744 89
= 2135 14509
imp 14746 89
all 14747
imp 14748 89
+ 14514 671
= 17 14750
imp 14751 89
all 14752
imp 14753 89
imp 14754 89
imp 14749 14755
imp 14756 89
imp 14757 89
imp 14507 14758
imp 14759 89
imp 14760 89
imp 326 14761
imp 14762 89
imp 14763 89
imp 309 14764
imp 14765 89
imp 14766 89
all 14767
imp 14768 89
imp 14769 89
all 14770
imp 14771 89
imp 14537 4653
imp 14772 14773
mp 14702 2478 2478
intro 14775
intro 14776
mp 14704 2478 14777
intro 14778
dne 14779
spec 14701 17 14780
spec 14774 1 14781
mp 14745 14782 2478
mp 11112 14783 2478
subst 1789 17 1 14784 7266
refl 8
law 14786
subst 14718 1 17 14785 14787
subst 14557 5 127 14717 14788
subst 14101 8 142 14556 14789
subst 14555 10838 142 14790 2478
intro 14791
mp 14461 2478 2478
intro 14793
intro 14794
mp 14463 2478 14795
intro 14796
dne 14797
mp 14461 14792 14798
intro 14799
mp 11112 2478 2478
intro 14801
intro 14802
mp 14463 2478 14803
intro 14804
dne 14805
mp 11112 14800 14806
intro 14807
mp 14464 2478 2478
intro 14809
intro 14810
mp 14466 2478 14811
intro 14812
dne 14813
mp 14464 14808 14814
intro 14815
mp 3769 2478 2478
intro 14817
intro 14818
mp 14466 2478 14819
intro 14820
dne 14821
mp 3769 14816 14822
intro 14823
mp 14467 14824 2478
mp 14554 2478 14825
intro 14826
gen 14827
mp 14469 2478 14828
intro 14829
dne 14830
mp 14553 2478 14831
intro 14832
gen 14833
mp 14472 14552 14834
intro 14835
dne 14836
intro 14837
mp 14433 2478 2478
intro 14839
intro 14840
mp 14435 2478 14841
intro 14842
dne 14843
mp 14433 14838 14844
intro 14845
mp 6394 2478 2478
intro 14847
intro 14848
mp 14435 2478 14849
intro 14850
dne 14851
mp 6394 14846 14852
intro 14853
mp 14436 2478 2478
intro 14855
intro 14856
mp 14438 2478 14857
intro 14858
dne 14859
mp 14436 14854 14860
intro 14861
mp 3148 2478 2478
intro 14863
intro 14864
mp 14438 2478 14865
intro 14866
dne 14867
mp 3148 14862 14868
intro 14869
mp 14439 14870 2478
mp 14460 2478 14871
intro 14872
gen 14873
mp 14441 2478 14874
intro 14875
dne 14876
mp 37 2478 14877
intro 14878
gen 14879
mp 14444 14459 14880
intro 14881
dne 14882
intro 14883
intro 14884
gen 14885
gen 14886
mp 14362 14432 14887
intro 14888
intro 14889
gen 14890
mp 14367 14425 14891
mp 1377 14331 14892
intro 14893
imp 14444 89
imp 7946 14462
imp 14896 89
imp 14897 89
imp 2402 14898
imp 14899 89
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
all 14904
imp 14905 89
* 722 17
s 14907
= 7 14908
imp 14909 89
all 14910
imp 14911 89
* 1 14908
+ 14913 5
= 127 14914
imp 14915 89
all 14916
imp 14917 89
imp 14918 89
imp 14912 14919
imp 14920 89
imp 14921 89
all 14922
= 339 442
imp 14924 89
all 14925
imp 14926 89
imp 14927 89
imp 431 14928
imp 14929 89
imp 14930 89
all 14931
imp 14932 89
all 14933
spec 459 5 2478
spec 14934 1 14935
spec 457 127 14936
= 339 8
imp 14938 89
imp 11112 14939
imp 14940 89
imp 14941 89
imp 3769 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
imp 14947 89
all 14948
imp 14949 89
* 1227 127
s 14951
= 7 14952
imp 14953 89
all 14954
imp 14955 89
* 1 14952
+ 14957 5
= 142 14958
imp 14959 89
all 14960
imp 14961 89
imp 14962 89
imp 14956 14963
imp 14964 89
imp 14965 89
all 14966
imp 906 89
all 14968
imp 14969 89
= 671 442
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
imp 431 14975
imp 14976 89
imp 14977 89
all 14978
imp 14979 89
all 14980
spec 459 17 2478
spec 14981 5 14982
spec 14970 720 14983
= 671 8
imp 14985 89
imp 14537 14986
imp 14987 89
imp 14988 89
imp 7326 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
= 339 25
imp 14998 89
imp 11112 14999
imp 15000 89
imp 15001 89
imp 7297 15002
imp 15003 89
imp 15004 89
all 15005
imp 15006 89
spec 14995 5 2478
spec 15005 1 2478
= 339 302
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
imp 300 15014
imp 15015 89
= 339 319
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
imp 317 15021
imp 15022 89
= 849 341
imp 15024 89
all 15025
imp 15026 89
imp 15027 89
imp 338 15028
imp 15029 89
= 849 356
imp 15031 89
all 15032
imp 15033 89
imp 15034 89
imp 354 15035
imp 15036 89
= 849 374
imp 15038 89
all 15039
imp 15040 89
imp 15041 89
imp 372 15042
imp 15043 89
imp 15037 15044
imp 15030 15045
imp 2170 15046
all 15047
all 15048
all 15049
= 339 2407
imp 15051 89
all 15052
imp 15053 89
imp 15054 89
imp 2406 15055
imp 15056 89
imp 15057 89
imp 15050 15058
imp 15059 89
imp 15060 89
imp 15023 15061
imp 15062 89
imp 15063 89
imp 15016 15064
imp 15065 89
imp 15066 89
all 15067
imp 15068 89
spec 2400 127 2478
* 51 127
s 15071
= 246 15072
imp 15073 89
all 15074
imp 15075 89
* 1 15072
+ 15077 0
= 142 15078
imp 15079 89
all 15080
imp 15081 89
imp 15082 89
imp 15076 15083
imp 15084 89
* 310 127
s 15086
= 311 15087
imp 15088 89
all 15089
imp 15090 89
* 1 15087
+ 15092 51
= 142 15093
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
imp 15091 15098
imp 15099 89
* 258 671
s 15101
= 184 15102
imp 15103 89
all 15104
imp 15105 89
* 1 15102
+ 15107 17
= 678 15108
imp 15109 89
all 15110
imp 15111 89
imp 15112 89
imp 15106 15113
imp 15114 89
* 327 671
s 15116
= 7 15117
imp 15118 89
all 15119
imp 15120 89
* 1 15117
+ 15122 5
= 678 15123
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
imp 15121 15128
imp 15129 89
* 366 671
s 15131
= 365 15132
imp 15133 89
all 15134
imp 15135 89
* 1 15132
+ 15137 18
= 678 15138
imp 15139 89
all 15140
imp 15141 89
imp 15142 89
imp 15136 15143
imp 15144 89
imp 15130 15145
imp 15115 15146
imp 1182 15147
all 15148
all 15149
all 15150
* 1187 127
s 15152
= 184 15153
imp 15154 89
all 15155
imp 15156 89
* 1 15153
+ 15158 17
= 142 15159
imp 15160 89
all 15161
imp 15162 89
imp 15163 89
imp 15157 15164
imp 15165 89
imp 15166 89
imp 15151 15167
imp 15168 89
imp 15169 89
imp 15100 15170
imp 15171 89
imp 15172 89
imp 15085 15173
imp 15174 89
spec 15067 17 2478
mp 15085 2478 2478
mp 15100 2478 2478
+ 926 1
= 15179 7664
imp 15180 89
all 15181
imp 15182 89
* 720 678
s 15184
= 824 15185
imp 15186 89
all 15187
imp 15188 89
* 1 15185
+ 15190 127
= 849 15191
imp 15192 89
all 15193
imp 15194 89
imp 15195 89
imp 15189 15196
imp 15197 89
* 926 678
s 15199
= 7 15200
imp 15201 89
all 15202
imp 15203 89
* 1 15200
+ 15205 5
= 849 15206
imp 15207 89
all 15208
imp 15209 89
imp 15210 89
imp 15204 15211
imp 15212 89
s 150
+ 15214 1
* 1148 678
s 15216
= 15215 15217
imp 15218 89
all 15219
imp 15220 89
* 1 15217
+ 15222 150
= 849 15223
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
imp 15221 15228
imp 15229 89
imp 15213 15230
imp 15198 15231
imp 15183 15232
+ 1008 1
= 15234 5650
imp 15235 89
all 15236
imp 15237 89
* 722 849
s 15239
= 184 15240
imp 15241 89
all 15242
imp 15243 89
* 1 15240
+ 15245 17
= 882 15246
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
imp 15244 15251
imp 15252 89
* 1008 849
s 15254
= 7 15255
imp 15256 89
all 15257
imp 15258 89
* 1 15255
+ 15260 5
= 882 15261
imp 15262 89
all 15263
imp 15264 89
imp 15265 89
imp 15259 15266
imp 15267 89
* 1009 849
s 15269
= 365 15270
imp 15271 89
all 15272
imp 15273 89
* 1 15270
+ 15275 18
= 882 15276
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
imp 15274 15281
imp 15282 89
imp 15268 15283
imp 15253 15284
imp 15238 15285
all 15286
* 258 882
s 15288
= 184 15289
imp 15290 89
all 15291
imp 15292 89
* 1 15289
+ 15294 17
= 2166 15295
imp 15296 89
all 15297
imp 15298 89
imp 15299 89
imp 15293 15300
imp 15301 89
* 327 882
s 15303
= 7 15304
imp 15305 89
all 15306
imp 15307 89
* 1 15304
+ 15309 5
= 2166 15310
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
imp 15308 15315
imp 15316 89
* 366 882
s 15318
= 365 15319
imp 15320 89
all 15321
imp 15322 89
* 1 15319
+ 15324 18
= 2166 15325
imp 15326 89
all 15327
imp 15328 89
imp 15329 89
imp 15323 15330
imp 15331 89
imp 15317 15332
imp 15302 15333
imp 7857 15334
all 15335
all 15336
spec 15337 17 2478
spec 15287 5 15338
spec 15233 1 15339
= 3794 1623
imp 15341 89
all 15342
imp 15343 89
= 15179 2166
imp 15345 89
all 15346
imp 15347 89
= 15179 5
imp 15349 89
all 15350
imp 15351 89
imp 3811 15352
imp 15348 15353
= 15234 17
imp 15355 89
all 15356
imp 15357 89
= 15234 5
imp 15359 89
all 15360
imp 15361 89
imp 123 15362
imp 15358 15363
all 15364
s 183
spec 140 15366 2478
spec 15365 849 15367
spec 15354 996 15368
mp 1182 15369 2478
= 2976 1623
imp 15371 89
all 15372
imp 15373 89
= 3794 1218
imp 15375 89
all 15376
imp 15377 89
= 3807 3414
imp 15379 89
all 15380
imp 15381 89
= 3511 5
imp 15383 89
all 15384
imp 15385 89
imp 15386 3811
imp 15382 15387
+ 1671 1
= 15389 17
imp 15390 89
all 15391
imp 15392 89
= 15389 5
imp 15394 89
all 15395
imp 15396 89
imp 123 15397
imp 15393 15398
all 15399
spec 140 849 2478
spec 15400 995 15401
spec 15388 996 15402
spec 117 849 2478
mp 15378 15403 15404
= 2976 1218
imp 15406 89
all 15407
imp 15408 89
= 3511 3414
imp 15410 89
all 15411
imp 15412 89
imp 15386 15386
imp 15413 15414
= 5093 17
imp 15416 89
all 15417
imp 15418 89
= 5093 5
imp 15420 89
all 15421
imp 15422 89
imp 123 15423
imp 15419 15424
all 15425
spec 140 995 2478
spec 15426 995 15427
spec 15415 996 15428
spec 107 995 2478
mp 15409 15429 15430
spec 117 995 2478
mp 15374 15431 15432
mp 15374 15405 15433
mp 15344 15370 15434
mp 1627 15340 15435
mp 15115 15436 2478
mp 15130 15437 2478
intro 15438
intro 15439
intro 15440
gen 15441
gen 15442
gen 15443
mp 15151 2478 15444
mp 15166 15445 2478
intro 15446
mp 15169 15178 15447
intro 15448
mp 15172 15177 15449
intro 15450
mp 15175 15176 15451
intro 15452
mp 15069 15070 15453
intro 15454
mp 2402 2478 15455
imp 6360 15046
all 15457
all 15458
all 15459
= 184 6366
imp 15461 89
all 15462
imp 15463 89
+ 6371 17
= 339 15465
imp 15466 89
all 15467
imp 15468 89
imp 15469 89
imp 15464 15470
imp 15471 89
imp 15472 89
imp 15460 15473
imp 15474 89
imp 15475 89
imp 15023 15476
imp 15477 89
imp 15478 89
imp 15016 15479
imp 15480 89
imp 15481 89
all 15482
imp 15483 89
spec 7944 127 2478
imp 1222 15147
all 15486
all 15487
all 15488
imp 15489 14966
imp 15490 89
imp 15491 89
imp 15100 15492
imp 15493 89
imp 15494 89
imp 15085 15495
imp 15496 89
spec 15482 17 2478
= 15179 3414
imp 15499 89
all 15500
imp 15501 89
imp 15386 15352
imp 15502 15503
spec 15365 995 15367
spec 15504 996 15505
mp 1222 15506 2478
mp 15374 15507 15432
mp 1627 15340 15508
mp 15115 15509 2478
mp 15130 15510 2478
intro 15511
intro 15512
intro 15513
gen 15514
gen 15515
gen 15516
mp 15489 2478 15517
mp 14965 15518 2478
intro 15519
mp 15491 15178 15520
intro 15521
mp 15494 15177 15522
intro 15523
mp 15497 15498 15524
intro 15525
mp 15484 15485 15526
intro 15527
mp 7946 2478 15528
* 1632 127
s 15530
= 365 15531
imp 15532 89
all 15533
imp 15534 89
* 1 15531
+ 15536 18
= 142 15537
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
imp 15535 15542
imp 15543 89
= 1568 15531
imp 15545 89
all 15546
imp 15547 89
+ 15536 339
= 142 15549
imp 15550 89
all 15551
imp 15552 89
imp 15553 89
imp 15548 15554
imp 15555 89
* 7673 142
s 15557
= 2135 15558
imp 15559 89
all 15560
imp 15561 89
* 1 15558
+ 15563 671
= 339 15564
imp 15565 89
all 15566
imp 15567 89
imp 15568 89
imp 15562 15569
imp 15570 89
= 7 15558
imp 15572 89
all 15573
imp 15574 89
+ 15563 5
= 339 15576
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
imp 15575 15581
imp 15582 89
imp 15583 4378
imp 15571 15584
* 7781 339
s 15586
= 184 15587
imp 15588 89
all 15589
imp 15590 89
* 1 15587
+ 15592 17
= 671 15593
imp 15594 89
all 15595
imp 15596 89
imp 15597 89
imp 15591 15598
imp 15599 89
= 7 15587
imp 15601 89
all 15602
imp 15603 89
+ 15592 5
= 671 15605
imp 15606 89
all 15607
imp 15608 89
imp 15609 89
imp 15604 15610
imp 15611 89
imp 15612 119
imp 15600 15613
all 15614
= 7 15102
imp 15616 89
all 15617
imp 15618 89
+ 15107 5
= 678 15620
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
imp 15619 15625
imp 15626 89
imp 15627 119
imp 15115 15628
all 15629
all 15630
= 849 776
imp 15632 89
all 15633
imp 15634 89
imp 15635 89
imp 775 15636
imp 15637 89
imp 15638 119
imp 15030 15639
all 15640
all 15641
all 15642
spec 789 127 2478
spec 15643 17 15644
spec 15631 1008 15645
spec 15615 142 15646
spec 15585 8 15647
mp 15556 15648 2478
+ 1227 1
= 15650 1227
imp 15651 89
all 15652
imp 15653 89
+ 1139 1
= 15655 1139
imp 15656 89
all 15657
imp 15658 89
* 917 142
s 15660
= 824 15661
imp 15662 89
all 15663
imp 15664 89
* 1 15661
+ 15666 127
= 339 15667
imp 15668 89
all 15669
imp 15670 89
imp 15671 89
imp 15665 15672
imp 15673 89
* 1139 142
s 15675
= 7 15676
imp 15677 89
all 15678
imp 15679 89
* 1 15676
+ 15681 5
= 339 15682
imp 15683 89
all 15684
imp 15685 89
imp 15686 89
imp 15680 15687
imp 15688 89
= 15215 15558
imp 15690 89
all 15691
imp 15692 89
+ 15563 150
= 339 15694
imp 15695 89
all 15696
imp 15697 89
imp 15698 89
imp 15693 15699
imp 15700 89
imp 15689 15701
imp 15674 15702
imp 15659 15703
+ 996 1
= 15705 996
imp 15706 89
all 15707
imp 15708 89
* 995 339
s 15710
= 184 15711
imp 15712 89
all 15713
imp 15714 89
* 1 15711
+ 15716 17
= 671 15717
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
imp 15715 15722
imp 15723 89
* 996 339
s 15725
= 7 15726
imp 15727 89
all 15728
imp 15729 89
* 1 15726
+ 15731 5
= 671 15732
imp 15733 89
all 15734
imp 15735 89
imp 15736 89
imp 15730 15737
imp 15738 89
= 365 15587
imp 15740 89
all 15741
imp 15742 89
+ 15592 18
= 671 15744
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
imp 15743 15749
imp 15750 89
imp 15739 15751
imp 15724 15752
imp 15709 15753
all 15754
imp 1627 15147
all 15756
all 15757
spec 15758 339 2478
spec 15755 5 15759
spec 15704 1 15760
spec 107 1008 2478
mp 15654 15761 15762
mp 15166 15763 2478
mp 14965 15764 2478
mp 15544 15649 15765
mp 14461 15529 15766
intro 15767
mp 14897 15456 15768
intro 15769
mp 14900 15009 15770
intro 15771
mp 15007 15008 15772
intro 15773
mp 14997 2478 15774
intro 15775
gen 15776
mp 14967 14984 15777
intro 15778
dne 15779
mp 14950 2478 15780
intro 15781
gen 15782
mp 14923 14937 15783
intro 15784
dne 15785
intro 15786
mp 1163 2478 2478
intro 15788
intro 15789
mp 1165 2478 15790
intro 15791
dne 15792
mp 1163 15787 15793
intro 15794
mp 1147 2478 2478
intro 15796
intro 15797
mp 1165 2478 15798
intro 15799
dne 15800
mp 1147 15795 15801
intro 15802
mp 1166 2478 2478
intro 15804
intro 15805
mp 1168 2478 15806
intro 15807
dne 15808
mp 1166 15803 15809
intro 15810
mp 326 2478 2478
intro 15812
intro 15813
mp 1168 2478 15814
intro 15815
dne 15816
mp 326 15811 15817
intro 15818
mp 1169 2478 2478
intro 15820
intro 15821
mp 1171 2478 15822
intro 15823
dne 15824
mp 1169 15819 15825
intro 15826
mp 309 2478 2478
intro 15828
intro 15829
mp 1171 2478 15830
intro 15831
dne 15832
mp 309 15827 15833
intro 15834
mp 1172 15835 2478
mp 14906 2478 15836
intro 15837
gen 15838
mp 1174 2478 15839
intro 15840
dne 15841
mp 14895 2478 15842
intro 15843
gen 15844
mp 1177 2478 15845
intro 15846
dne 15847
intro 15848
gen 15849
gen 15850
mp 1273 14894 15851
intro 15852
= 5 51
= 17 51
* 310 17
s 15856
= 721 15857
imp 15858 89
all 15859
imp 15860 89
* 1 15857
+ 15862 142
= 127 15863
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 15861 15868
imp 15869 89
= 7 15857
imp 15871 89
all 15872
imp 15873 89
+ 15862 5
= 127 15875
imp 15876 89
all 15877
imp 15878 89
imp 15879 89
imp 15874 15880
imp 15881 89
imp 15882 4653
imp 15870 15883
= 184 15087
imp 15885 89
all 15886
imp 15887 89
+ 15092 17
= 142 15889
imp 15890 89
all 15891
imp 15892 89
imp 15893 89
imp 15888 15894
imp 15895 89
= 7 15087
imp 15897 89
all 15898
imp 15899 89
+ 15092 5
= 142 15901
imp 15902 89
all 15903
imp 15904 89
imp 15905 89
imp 15900 15906
imp 15907 89
imp 15908 119
imp 15896 15909
all 15910
= 671 341
imp 15912 89
all 15913
imp 15914 89
imp 15915 89
imp 338 15916
imp 15917 89
= 671 776
imp 15919 89
all 15920
imp 15921 89
imp 15922 89
imp 775 15923
imp 15924 89
imp 15925 119
imp 15918 15926
all 15927
all 15928
all 15929
spec 789 5 2478
spec 15930 1 15931
spec 787 51 15932
spec 15911 17 15933
spec 15884 51 15934
mp 1120 15935 2478
mp 326 15936 2478
intro 15937
mp 1120 2478 2478
intro 15939
intro 15940
mp 1122 2478 15941
intro 15942
dne 15943
mp 1120 15938 15944
intro 15945
mp 410 2478 2478
intro 15947
intro 15948
mp 1122 2478 15949
intro 15950
dne 15951
mp 410 15946 15952
intro 15953
mp 1123 2478 2478
intro 15955
intro 15956
mp 1125 2478 15957
intro 15958
dne 15959
mp 1123 15954 15960
intro 15961
mp 1125 2478 15814
intro 15963
dne 15964
mp 326 15962 15965
intro 15966
mp 1126 2478 2478
intro 15968
intro 15969
mp 1128 2478 15970
intro 15971
dne 15972
mp 1126 15967 15973
intro 15974
mp 1128 2478 15830
intro 15976
dne 15977
mp 309 15975 15978
intro 15979
mp 1129 15980 2478
mp 15855 2478 15981
intro 15982
gen 15983
mp 1131 2478 15984
intro 15985
dne 15986
mp 15854 2478 15987
intro 15988
gen 15989
mp 1134 2478 15990
intro 15991
dne 15992
intro 15993
gen 15994
mp 1138 15853 15995
intro 15996
* 51 17
s 15998
= 721 15999
imp 16000 89
all 16001
imp 16002 89
* 1 15999
+ 16004 142
= 127 16005
imp 16006 89
all 16007
imp 16008 89
imp 16009 89
imp 16003 16010
imp 16011 89
= 7 15999
imp 16013 89
all 16014
imp 16015 89
+ 16004 5
= 127 16017
imp 16018 89
all 16019
imp 16020 89
imp 16021 89
imp 16016 16022
imp 16023 89
imp 16024 4653
imp 16012 16025
= 184 15072
imp 16027 89
all 16028
imp 16029 89
+ 15077 17
= 142 16031
imp 16032 89
all 16033
imp 16034 89
imp 16035 89
imp 16030 16036
imp 16037 89
= 7 15072
imp 16039 89
all 16040
imp 16041 89
+ 15077 5
= 142 16043
imp 16044 89
all 16045
imp 16046 89
imp 16047 89
imp 16042 16048
imp 16049 89
imp 16050 119
imp 16038 16051
all 16052
spec 787 0 15932
spec 16053 17 16054
spec 16026 0 16055
mp 1091 16056 2478
mp 309 16057 2478
intro 16058
mp 1091 2478 2478
intro 16060
intro 16061
mp 1093 2478 16062
intro 16063
dne 16064
mp 1091 16059 16065
intro 16066
mp 387 2478 2478
intro 16068
intro 16069
mp 1093 2478 16070
intro 16071
dne 16072
mp 387 16067 16073
intro 16074
mp 1094 2478 2478
intro 16076
intro 16077
mp 1096 2478 16078
intro 16079
dne 16080
mp 1094 16075 16081
intro 16082
mp 1096 2478 15814
intro 16084
dne 16085
mp 326 16083 16086
intro 16087
mp 1097 2478 2478
intro 16089
intro 16090
mp 1099 2478 16091
intro 16092
dne 16093
mp 1097 16088 16094
intro 16095
mp 1099 2478 15830
intro 16097
dne 16098
mp 309 16096 16099
intro 16100
mp 1100 16101 2478
mp 1788 2478 16102
intro 16103
gen 16104
mp 1102 2478 16105
intro 16106
dne 16107
mp 1808 2478 16108
intro 16109
gen 16110
mp 1105 2478 16111
intro 16112
dne 16113
intro 16114
gen 16115
mp 1108 15997 16116
intro 16117
imp 1078 1051
all 16119
imp 1106 89
all 16121
imp 16122 89
ind 1078
spec 16121 0 2478
mp 402 16125 2478
intro 16126
mp 16123 16124 16127
spec 1051 1 2478
intro 16129
gen 16130
mp 16120 16128 16131
mp 1079 16118 16132
intro 16133
imp 1178 89
all 16135
imp 16136 89
imp 1051 16137
all 16138
imp 1135 89
all 16140
imp 16141 89
ind 1051
spec 16140 51 2478
mp 425 16144 2478
intro 16145
mp 16142 16143 16146
imp 7462 89
all 16148
imp 16149 89
imp 12689 89
imp 1369 16151
spec 1047 5 2478
spec 16152 1 16153
mp 956 16154 2478
imp 1662 89
all 16156
imp 16157 89
spec 16156 13 2478
mp 1039 2478 2478
intro 16160
intro 16161
mp 1041 2478 16162
intro 16163
dne 16164
mp 1039 16159 16165
intro 16166
mp 16158 2478 16167
intro 16168
gen 16169
mp 1044 16155 16170
intro 16171
dne 16172
mp 16150 2478 16173
intro 16174
gen 16175
mp 1050 2478 16176
intro 16177
dne 16178
intro 16179
gen 16180
mp 16139 16147 16181
mp 1052 16134 16182
intro 16183
= 12728 1634
imp 16185 89
all 16186
imp 16187 89
+ 1639 11309
= 17 16189
imp 16190 89
all 16191
imp 16192 89
imp 16193 89
imp 16188 16194
imp 16195 89
imp 16196 89
imp 1631 16197
imp 16198 89
imp 16199 89
imp 326 16200
imp 16201 89
imp 16202 89
imp 309 16203
imp 16204 89
imp 16205 89
all 16206
imp 16207 89
imp 16208 89
all 16209
imp 16210 89
imp 16211 89
imp 7517 16212
imp 16213 89
imp 16214 89
all 16215
imp 16216 89
+ 11571 1
= 16218 7675
imp 16219 89
all 16220
imp 16221 89
+ 7680 11448
= 17 16223
imp 16224 89
all 16225
imp 16226 89
imp 16227 89
imp 16222 16228
imp 16229 89
imp 16230 89
imp 7672 16231
imp 16232 89
imp 16233 89
imp 326 16234
imp 16235 89
imp 16236 89
imp 309 16237
imp 16238 89
imp 16239 89
all 16240
imp 16241 89
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
imp 2429 16246
imp 16247 89
imp 16248 89
all 16249
imp 16250 89
+ 127 678
s 16252
+ 16253 1
= 16254 7783
imp 16255 89
all 16256
imp 16257 89
+ 7788 16252
= 17 16259
imp 16260 89
all 16261
imp 16262 89
imp 16263 89
imp 16258 16264
imp 16265 89
imp 16266 89
imp 7780 16267
imp 16268 89
imp 16269 89
imp 326 16270
imp 16271 89
imp 16272 89
imp 309 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 16278 89
all 16279
imp 16280 89
imp 16281 89
imp 4259 16282
imp 16283 89
imp 16284 89
all 16285
imp 16286 89
spec 16285 1 2478
= 142 302
imp 16289 89
all 16290
imp 16291 89
imp 16292 89
imp 300 16293
imp 16294 89
= 142 319
imp 16296 89
all 16297
imp 16298 89
imp 16299 89
imp 317 16300
imp 16301 89
= 678 341
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
imp 338 16307
imp 16308 89
= 678 356
imp 16310 89
all 16311
imp 16312 89
imp 16313 89
imp 354 16314
imp 16315 89
= 678 374
imp 16317 89
all 16318
imp 16319 89
imp 16320 89
imp 372 16321
imp 16322 89
imp 16316 16323
imp 16309 16324
imp 1182 16325
all 16326
all 16327
all 16328
= 184 1189
imp 16330 89
all 16331
imp 16332 89
+ 1194 17
= 142 16334
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
imp 16333 16339
imp 16340 89
imp 16341 89
imp 16329 16342
imp 16343 89
imp 16344 89
imp 16302 16345
imp 16346 89
imp 16347 89
imp 16295 16348
imp 16349 89
imp 16350 89
all 16351
imp 16352 89
spec 2427 17 2478
= 246 15999
imp 16355 89
all 16356
imp 16357 89
+ 16004 0
= 127 16359
imp 16360 89
all 16361
imp 16362 89
imp 16363 89
imp 16358 16364
imp 16365 89
= 311 15857
imp 16367 89
all 16368
imp 16369 89
+ 15862 51
= 127 16371
imp 16372 89
all 16373
imp 16374 89
imp 16375 89
imp 16370 16376
imp 16377 89
= 184 562
imp 16379 89
all 16380
imp 16381 89
* 1 562
+ 16383 17
= 671 16384
imp 16385 89
all 16386
imp 16387 89
imp 16388 89
imp 16382 16389
imp 16390 89
* 327 339
s 16392
= 7 16393
imp 16394 89
all 16395
imp 16396 89
* 1 16393
+ 16398 5
= 671 16399
imp 16400 89
all 16401
imp 16402 89
imp 16403 89
imp 16397 16404
imp 16405 89
* 366 339
s 16407
= 365 16408
imp 16409 89
all 16410
imp 16411 89
* 1 16408
+ 16413 18
= 671 16414
imp 16415 89
all 16416
imp 16417 89
imp 16418 89
imp 16412 16419
imp 16420 89
imp 16406 16421
imp 16391 16422
imp 960 16423
all 16424
all 16425
all 16426
imp 16427 14922
imp 16428 89
imp 16429 89
imp 16378 16430
imp 16431 89
imp 16432 89
imp 16366 16433
imp 16434 89
spec 16351 5 2478
mp 16366 2478 2478
mp 16378 2478 2478
= 15179 1218
imp 16439 89
all 16440
imp 16441 89
* 720 671
s 16443
= 824 16444
imp 16445 89
all 16446
imp 16447 89
* 1 16444
+ 16449 127
= 678 16450
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
imp 16448 16455
imp 16456 89
* 926 671
s 16458
= 7 16459
imp 16460 89
all 16461
imp 16462 89
* 1 16459
+ 16464 5
= 678 16465
imp 16466 89
all 16467
imp 16468 89
imp 16469 89
imp 16463 16470
imp 16471 89
* 1148 671
s 16473
= 15215 16474
imp 16475 89
all 16476
imp 16477 89
* 1 16474
+ 16479 150
= 678 16480
imp 16481 89
all 16482
imp 16483 89
imp 16484 89
imp 16478 16485
imp 16486 89
imp 16472 16487
imp 16457 16488
imp 16442 16489
= 15234 3414
imp 16491 89
all 16492
imp 16493 89
* 722 678
s 16495
= 184 16496
imp 16497 89
all 16498
imp 16499 89
* 1 16496
+ 16501 17
= 849 16502
imp 16503 89
all 16504
imp 16505 89
imp 16506 89
imp 16500 16507
imp 16508 89
* 1008 678
s 16510
= 7 16511
imp 16512 89
all 16513
imp 16514 89
* 1 16511
+ 16516 5
= 849 16517
imp 16518 89
all 16519
imp 16520 89
imp 16521 89
imp 16515 16522
imp 16523 89
* 1009 678
s 16525
= 365 16526
imp 16527 89
all 16528
imp 16529 89
* 1 16526
+ 16531 18
= 849 16532
imp 16533 89
all 16534
imp 16535 89
imp 16536 89
imp 16530 16537
imp 16538 89
imp 16524 16539
imp 16509 16540
imp 16494 16541
all 16542
s 5425
= 184 16544
imp 16545 89
all 16546
imp 16547 89
* 1 16544
+ 16549 17
= 882 16550
imp 16551 89
all 16552
imp 16553 89
imp 16554 89
imp 16548 16555
imp 16556 89
* 327 849
s 16558
= 7 16559
imp 16560 89
all 16561
imp 16562 89
* 1 16559
+ 16564 5
= 882 16565
imp 16566 89
all 16567
imp 16568 89
imp 16569 89
imp 16563 16570
imp 16571 89
* 366 849
s 16573
= 365 16574
imp 16575 89
all 16576
imp 16577 89
* 1 16574
+ 16579 18
= 882 16580
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
imp 16578 16585
imp 16586 89
imp 16572 16587
imp 16557 16588
imp 7738 16589
all 16590
all 16591
spec 16592 17 2478
spec 16543 5 16593
spec 16490 1 16594
= 4018 995
imp 16596 89
all 16597
imp 16598 89
= 15179 882
imp 16600 89
all 16601
imp 16602 89
= 3794 5
imp 16604 89
all 16605
imp 16606 89
imp 16607 15352
imp 16603 16608
spec 15365 678 15367
spec 16609 917 16610
mp 960 16611 2478
spec 117 678 2478
mp 16599 16612 16613
mp 1308 16595 16614
mp 16391 16615 2478
mp 16406 16616 2478
intro 16617
intro 16618
intro 16619
gen 16620
gen 16621
gen 16622
mp 16427 2478 16623
mp 14921 16624 2478
intro 16625
mp 16429 16438 16626
intro 16627
mp 16432 16437 16628
intro 16629
mp 16435 16436 16630
intro 16631
mp 16353 16354 16632
intro 16633
mp 2429 2478 16634
= 184 1623
imp 16636 89
all 16637
imp 16638 89
imp 687 449
imp 16639 16640
all 16641
all 16642
imp 16643 89
imp 16230 16644
imp 16645 89
imp 16646 89
all 16647
imp 16648 89
imp 16649 89
all 16650
= 184 7664
imp 16652 89
all 16653
imp 16654 89
imp 16655 859
all 16656
all 16657
imp 16658 89
imp 7796 16659
imp 16660 89
imp 16661 89
all 16662
imp 16663 89
imp 16664 89
all 16665
imp 16666 89
imp 891 449
imp 842 16668
all 16669
all 16670
imp 16671 89
imp 838 16672
imp 16673 89
imp 16674 89
all 16675
imp 16676 89
imp 16677 89
all 16678
imp 16679 89
all 16680
= 2166 851
imp 16682 89
all 16683
imp 16684 89
imp 16685 89
imp 848 16686
imp 16687 89
imp 16688 449
imp 842 16689
all 16690
all 16691
imp 16692 89
imp 838 16693
imp 16694 89
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
all 16699
imp 16700 89
all 16701
all 16702
spec 874 17 2478
spec 16703 5 16704
spec 16681 926 16705
spec 16667 5511 16706
s 11456
+ 16708 1
= 16709 7783
imp 16710 89
all 16711
imp 16712 89
+ 7788 11456
= 17 16714
imp 16715 89
all 16716
imp 16717 89
imp 16718 89
imp 16713 16719
imp 16720 89
imp 16721 89
imp 7780 16722
imp 16723 89
imp 16724 89
imp 326 16725
imp 16726 89
imp 16727 89
imp 309 16728
imp 16729 89
imp 16730 89
all 16731
imp 16732 89
imp 16733 89
all 16734
imp 16735 89
+ 339 849
s 16737
+ 16738 1
= 16739 7864
imp 16740 89
all 16741
imp 16742 89
+ 7869 16737
= 17 16744
imp 16745 89
all 16746
imp 16747 89
imp 16748 89
imp 16743 16749
imp 16750 89
imp 16751 89
imp 7861 16752
imp 16753 89
imp 16754 89
imp 326 16755
imp 16756 89
imp 16757 89
imp 309 16758
imp 16759 89
imp 16760 89
all 16761
imp 16762 89
imp 16763 89
all 16764
imp 16765 89
= 127 302
imp 16767 89
all 16768
imp 16769 89
imp 16770 89
imp 300 16771
imp 16772 89
= 127 319
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
imp 317 16778
imp 16779 89
= 671 356
imp 16781 89
all 16782
imp 16783 89
imp 16784 89
imp 354 16785
imp 16786 89
= 671 374
imp 16788 89
all 16789
imp 16790 89
imp 16791 89
imp 372 16792
imp 16793 89
imp 16787 16794
imp 15918 16795
imp 7776 16796
all 16797
all 16798
all 16799
= 127 16714
imp 16801 89
all 16802
imp 16803 89
imp 16804 89
imp 16713 16805
imp 16806 89
imp 16807 89
imp 16800 16808
imp 16809 89
imp 16810 89
imp 16780 16811
imp 16812 89
imp 16813 89
imp 16773 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
spec 16764 5 2478
spec 16817 1 2478
* 51 142
s 16822
= 246 16823
imp 16824 89
all 16825
imp 16826 89
* 1 16823
+ 16828 0
= 339 16829
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
imp 16827 16834
imp 16835 89
= 246 1139
imp 16837 89
all 16838
imp 16839 89
= 246 996
imp 16841 89
all 16842
imp 16843 89
* 51 339
s 16845
= 7 16846
imp 16847 89
all 16848
imp 16849 89
* 1 16846
+ 16851 5
= 671 16852
imp 16853 89
all 16854
imp 16855 89
imp 16856 89
imp 16850 16857
imp 16858 89
imp 16859 16024
imp 16844 16860
spec 16642 0 2478
spec 16861 0 16862
spec 256 1187 2478
mp 16840 16863 16864
mp 16836 16865 2478
mp 309 2478 16866
* 310 142
s 16868
= 311 16869
imp 16870 89
all 16871
imp 16872 89
* 1 16869
+ 16874 51
= 339 16875
imp 16876 89
all 16877
imp 16878 89
imp 16879 89
imp 16873 16880
imp 16881 89
= 311 1139
imp 16883 89
all 16884
imp 16885 89
= 311 996
imp 16887 89
all 16888
imp 16889 89
* 310 339
s 16891
= 7 16892
imp 16893 89
all 16894
imp 16895 89
* 1 16892
+ 16897 5
= 671 16898
imp 16899 89
all 16900
imp 16901 89
imp 16902 89
imp 16896 16903
imp 16904 89
imp 16905 15882
imp 16890 16906
spec 16642 51 2478
spec 16907 51 16908
= 246 917
imp 16910 89
all 16911
imp 16912 89
= 311 6
imp 16914 89
all 16915
imp 16916 89
imp 250 16917
spec 190 51 2478
spec 16918 1187 16919
spec 256 671 2478
mp 16913 16920 16921
mp 16886 16909 16922
mp 16882 16923 2478
mp 326 2478 16924
= 17 882
imp 16926 89
* 366 678
s 16928
= 365 16929
imp 16930 89
all 16931
imp 16932 89
* 1 16929
+ 16934 18
= 849 16935
imp 16936 89
all 16937
imp 16938 89
imp 16939 89
imp 16933 16940
imp 16941 89
+ 366 1
= 16943 7664
imp 16944 89
all 16945
imp 16946 89
+ 1148 1
= 16948 5650
imp 16949 89
all 16950
imp 16951 89
* 1148 849
s 16953
= 7 16954
imp 16955 89
all 16956
imp 16957 89
* 1 16954
+ 16959 5
= 882 16960
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
imp 16958 16965
imp 16966 89
* 1148 339
s 16968
= 7 16969
imp 16970 89
all 16971
imp 16972 89
* 1 16969
+ 16974 5
= 671 16975
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
imp 16973 16980
imp 16981 89
imp 16967 16982
imp 16952 16983
= 184 6584
imp 16985 89
all 16986
imp 16987 89
* 183 882
s 16989
= 7 16990
imp 16991 89
all 16992
imp 16993 89
* 1 16990
+ 16995 5
= 2166 16996
imp 16997 89
all 16998
imp 16999 89
imp 17000 89
imp 16994 17001
imp 17002 89
imp 17003 687
imp 16988 17004
all 17005
spec 17006 15366 2478
spec 16984 8 17007
= 16948 6
imp 17009 89
all 17010
imp 17011 89
imp 15352 17012
spec 190 15366 2478
spec 17013 1218 17014
mp 6360 17015 2478
mp 16947 17008 17016
* 327 678
s 17018
= 7 17019
imp 17020 89
all 17021
imp 17022 89
* 1 17019
+ 17024 5
= 849 17025
imp 17026 89
all 17027
imp 17028 89
imp 17029 89
imp 17023 17030
imp 17031 89
* 258 678
s 17033
= 184 17034
imp 17035 89
all 17036
imp 17037 89
* 1 17034
+ 17039 17
= 849 17040
imp 17041 89
all 17042
imp 17043 89
imp 17044 89
imp 17038 17045
imp 17046 89
= 15179 2828
imp 17048 89
all 17049
imp 17050 89
* 720 849
s 17052
= 824 17053
imp 17054 89
all 17055
imp 17056 89
* 1 17053
+ 17058 127
= 882 17059
imp 17060 89
all 17061
imp 17062 89
imp 17063 89
imp 17057 17064
imp 17065 89
* 926 849
s 17067
= 7 17068
imp 17069 89
all 17070
imp 17071 89
* 1 17068
+ 17073 5
= 882 17074
imp 17075 89
all 17076
imp 17077 89
imp 17078 89
imp 17072 17079
imp 17080 89
= 15215 16954
imp 17082 89
all 17083
imp 17084 89
+ 16959 150
= 882 17086
imp 17087 89
all 17088
imp 17089 89
imp 17090 89
imp 17085 17091
imp 17092 89
imp 17081 17093
imp 17066 17094
imp 17051 17095
= 15234 2867
imp 17097 89
all 17098
imp 17099 89
* 722 882
s 17101
= 184 17102
imp 17103 89
all 17104
imp 17105 89
* 1 17102
+ 17107 17
= 2166 17108
imp 17109 89
all 17110
imp 17111 89
imp 17112 89
imp 17106 17113
imp 17114 89
* 1008 882
s 17116
= 7 17117
imp 17118 89
all 17119
imp 17120 89
* 1 17117
+ 17122 5
= 2166 17123
imp 17124 89
all 17125
imp 17126 89
imp 17127 89
imp 17121 17128
imp 17129 89
* 1009 882
s 17131
= 365 17132
imp 17133 89
all 17134
imp 17135 89
* 1 17132
+ 17137 18
= 2166 17138
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
imp 17136 17143
imp 17144 89
imp 17130 17145
imp 17115 17146
imp 17100 17147
all 17148
* 258 2166
s 17150
= 184 17151
imp 17152 89
all 17153
imp 17154 89
* 1 17151
+ 17156 17
= 1671 17157
imp 17158 89
all 17159
imp 17160 89
imp 17161 89
imp 17155 17162
imp 17163 89
* 327 2166
s 17165
= 7 17166
imp 17167 89
all 17168
imp 17169 89
* 1 17166
+ 17171 5
= 1671 17172
imp 17173 89
all 17174
imp 17175 89
imp 17176 89
imp 17170 17177
imp 17178 89
* 366 2166
s 17180
= 365 17181
imp 17182 89
all 17183
imp 17184 89
* 1 17181
+ 17186 18
= 1671 17187
imp 17188 89
all 17189
imp 17190 89
imp 17191 89
imp 17185 17192
imp 17193 89
imp 17179 17194
imp 17164 17195
imp 14503 17196
all 17197
all 17198
spec 17199 17 2478
spec 17149 5 17200
spec 17096 1 17201
mp 6360 17202 2478
= 824 7664
imp 17204 89
all 17205
imp 17206 89
all 17006
= 184 6752
imp 17209 89
all 17210
imp 17211 89
* 183 2166
s 17213
= 7 17214
imp 17215 89
all 17216
imp 17217 89
* 1 17214
+ 17219 5
= 1671 17220
imp 17221 89
all 17222
imp 17223 89
imp 17224 89
imp 17218 17225
imp 17226 89
imp 17227 858
imp 17212 17228
all 17229
all 17230
= 721 5650
imp 17232 89
all 17233
imp 17234 89
* 720 339
s 17236
= 7 17237
imp 17238 89
all 17239
imp 17240 89
* 1 17237
+ 17242 5
= 671 17243
imp 17244 89
all 17245
imp 17246 89
imp 17247 89
imp 17241 17248
imp 17249 89
= 7 17053
imp 17251 89
all 17252
imp 17253 89
+ 17058 5
= 882 17255
imp 17256 89
all 17257
imp 17258 89
imp 17259 89
imp 17254 17260
imp 17261 89
imp 17250 17262
imp 17235 17263
imp 17231 17264
s 3091
= 184 17266
imp 17267 89
all 17268
imp 17269 89
* 183 1671
s 17271
= 7 17272
imp 17273 89
all 17274
imp 17275 89
* 1 17272
+ 17277 5
= 2264 17278
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
imp 17276 17283
imp 17284 89
imp 17285 891
imp 17270 17286
all 17287
all 17288
imp 687 17003
imp 16988 17290
imp 17289 17291
all 17292
* 183 2264
s 17294
= 7 17295
imp 17296 89
all 17297
imp 17298 89
* 1 17295
+ 17300 5
= 2749 17301
imp 17302 89
all 17303
imp 17304 89
imp 17305 89
imp 17299 17306
imp 17307 89
imp 17308 17003
imp 670 17309
all 17310
all 17311
imp 858 17227
imp 899 17313
imp 17312 17314
all 17315
all 17316
* 183 2749
s 17318
= 7 17319
imp 17320 89
all 17321
imp 17322 89
* 1 17319
+ 17324 5
= 2627 17325
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
imp 17323 17330
imp 17331 89
= 1671 680
imp 17333 89
all 17334
imp 17335 89
imp 17336 89
imp 677 17337
imp 17338 89
imp 17332 17339
imp 670 17340
all 17341
all 17342
= 882 802
imp 17344 89
all 17345
imp 17346 89
imp 17347 89
imp 800 17348
imp 17349 89
imp 17350 17285
imp 899 17351
imp 17343 17352
all 17353
all 17354
all 17355
* 183 2627
s 17357
= 7 17358
imp 17359 89
all 17360
imp 17361 89
* 1 17358
+ 17363 5
= 2671 17364
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
imp 17362 17369
imp 17370 89
imp 17371 687
imp 670 17372
all 17373
all 17374
imp 906 17308
imp 899 17376
imp 17375 17377
all 17378
all 17379
all 17380
all 17381
= 2738 884
imp 17383 89
all 17384
imp 17385 89
imp 17386 89
imp 881 17387
imp 17388 89
imp 17389 687
imp 670 17390
all 17391
all 17392
= 2627 680
imp 17394 89
all 17395
imp 17396 89
imp 17397 89
imp 677 17398
imp 17399 89
imp 906 17400
imp 899 17401
imp 17393 17402
all 17403
all 17404
all 17405
all 17406
all 17407
spec 915 678 2478
spec 17408 671 17409
spec 17382 142 17410
spec 17356 127 17411
spec 17317 1623 17412
spec 17293 17 17413
spec 17265 5 17414
mp 17208 17415 2478
= 824 327
imp 17417 89
all 17418
imp 17419 89
= 721 926
imp 17421 89
all 17422
imp 17423 89
imp 15352 3825
imp 17424 17425
= 1568 17
imp 17427 89
all 17428
imp 17429 89
imp 123 10253
imp 17430 17431
all 17432
spec 140 183 2478
spec 17433 15366 17434
spec 17426 1623 17435
spec 117 183 2478
mp 17420 17436 17437
mp 7668 17438 2478
mp 17207 17416 17439
mp 348 17440 2478
mp 17047 17203 17441
= 15179 5650
imp 17443 89
all 17444
imp 17445 89
* 926 339
s 17447
= 7 17448
imp 17449 89
all 17450
imp 17451 89
* 1 17448
+ 17453 5
= 671 17454
imp 17455 89
all 17456
imp 17457 89
imp 17458 89
imp 17452 17459
imp 17460 89
imp 17461 17081
imp 17446 17462
imp 17231 17463
spec 17293 183 17413
spec 17464 1 17465
mp 17208 17466 2478
mp 7668 17467 2478
mp 363 17468 2478
mp 17032 17442 17469
mp 16942 17017 17470
intro 17471
= 15179 6
imp 17473 89
all 17474
imp 17475 89
imp 3825 17476
spec 190 183 2478
spec 17477 882 17478
= 128 2166
imp 17480 89
all 17481
imp 17482 89
imp 9853 3825
imp 794 17484
spec 225 17 2478
spec 17485 882 17486
= 824 3414
imp 17488 89
all 17489
imp 17490 89
imp 10041 794
spec 487 17 2478
spec 17492 882 17493
imp 17476 3825
spec 487 183 2478
spec 17495 1218 17496
mp 7668 17497 2478
mp 17491 17494 17498
mp 17483 17487 17499
mp 16927 17500 2478
mp 3806 17479 17501
mp 6360 17472 17502
mp 381 2478 17503
intro 17504
s 10838
+ 17506 1
s 6
s 17508
* 17509 339
s 17510
= 17507 17511
imp 17512 89
all 17513
imp 17514 89
* 1 17511
+ 17516 10838
= 671 17517
imp 17518 89
all 17519
imp 17520 89
imp 17521 89
imp 17515 17522
imp 17523 89
subst 1789 17 882 2478 7266
s 13916
+ 17526 1
s 5650
* 17528 339
s 17529
= 17527 17530
imp 17531 89
all 17532
imp 17533 89
* 1 17530
+ 17535 13916
= 671 17536
imp 17537 89
all 17538
imp 17539 89
imp 17540 89
imp 17534 17541
imp 17542 89
* 3414 142
s 17544
= 184 17545
imp 17546 89
all 17547
imp 17548 89
* 1 17545
+ 17550 17
= 339 17551
imp 17552 89
all 17553
imp 17554 89
imp 17555 89
imp 17549 17556
imp 17557 89
= 2135 17545
imp 17559 89
all 17560
imp 17561 89
+ 17550 671
= 339 17563
imp 17564 89
all 17565
imp 17566 89
imp 17567 89
imp 17562 17568
imp 17569 89
* 2828 339
s 17571
= 2484 17572
imp 17573 89
all 17574
imp 17575 89
* 1 17572
+ 17577 678
= 671 17578
imp 17579 89
all 17580
imp 17581 89
imp 17582 89
imp 17576 17583
imp 17584 89
= 7 17572
imp 17586 89
all 17587
imp 17588 89
+ 17577 5
= 671 17590
imp 17591 89
all 17592
imp 17593 89
imp 17594 89
imp 17589 17595
imp 17596 89
imp 17597 14555
imp 17585 17598
* 2867 671
s 17600
= 184 17601
imp 17602 89
all 17603
imp 17604 89
* 1 17601
+ 17606 17
= 678 17607
imp 17608 89
all 17609
imp 17610 89
imp 17611 89
imp 17605 17612
imp 17613 89
= 7 17601
imp 17615 89
all 17616
imp 17617 89
+ 17606 5
= 678 17619
imp 17620 89
all 17621
imp 17622 89
imp 17623 89
imp 17618 17624
imp 17625 89
imp 17626 119
imp 17614 17627
all 17628
= 7 17034
imp 17630 89
all 17631
imp 17632 89
+ 17039 5
= 849 17634
imp 17635 89
all 17636
imp 17637 89
imp 17638 89
imp 17633 17639
imp 17640 89
imp 17641 119
imp 17047 17642
all 17643
all 17644
= 882 341
imp 17646 89
all 17647
imp 17648 89
imp 17649 89
imp 338 17650
imp 17651 89
= 882 776
imp 17653 89
all 17654
imp 17655 89
imp 17656 89
imp 775 17657
imp 17658 89
imp 17659 119
imp 17652 17660
all 17661
all 17662
all 17663
spec 789 142 2478
spec 17664 127 17665
spec 17645 882 17666
spec 17629 339 17667
spec 17599 5 17668
* 3414 678
s 17670
= 2135 17671
imp 17672 89
all 17673
imp 17674 89
* 1 17671
+ 17676 671
= 849 17677
imp 17678 89
all 17679
imp 17680 89
imp 17681 89
imp 17675 17682
imp 17683 89
= 3511 7664
imp 17685 89
all 17686
imp 17687 89
= 5093 5650
imp 17689 89
all 17690
imp 17691 89
* 2828 849
s 17693
= 7 17694
imp 17695 89
all 17696
imp 17697 89
* 1 17694
+ 17699 5
= 882 17700
imp 17701 89
all 17702
imp 17703 89
imp 17704 89
imp 17698 17705
imp 17706 89
imp 17707 17597
imp 17692 17708
spec 17006 882 2478
spec 17709 339 17710
= 5093 2828
imp 17712 89
all 17713
imp 17714 89
imp 15423 15423
imp 17715 17716
+ 2867 1
= 17718 17
imp 17719 89
all 17720
imp 17721 89
= 17718 5
imp 17723 89
all 17724
imp 17725 89
imp 123 17726
imp 17722 17727
all 17728
spec 140 1218 2478
spec 17729 1218 17730
spec 17717 1623 17731
spec 107 1218 2478
mp 15413 17732 17733
spec 117 1218 2478
mp 17688 17734 17735
mp 17688 17711 17736
mp 17684 17737 2478
mp 17570 17669 17738
s 10144
= 824 17740
imp 17741 89
all 17742
imp 17743 89
* 1 17740
+ 17745 127
= 671 17746
imp 17747 89
all 17748
imp 17749 89
imp 17750 89
imp 17744 17751
imp 17752 89
subst 17753 17 882 2478 2478
mp 17558 17739 17754
+ 678 5
s 17756
+ 17757 1
= 17758 17530
imp 17759 89
all 17760
imp 17761 89
+ 17535 17756
= 671 17763
imp 17764 89
all 17765
imp 17766 89
imp 17767 89
imp 17762 17768
imp 17769 89
* 7664 142
s 17771
= 7 17772
imp 17773 89
all 17774
imp 17775 89
* 1 17772
+ 17777 5
= 339 17778
imp 17779 89
all 17780
imp 17781 89
imp 17782 89
imp 17776 17783
imp 17784 89
= 2976 17772
imp 17786 89
all 17787
imp 17788 89
+ 17777 882
= 339 17790
imp 17791 89
all 17792
imp 17793 89
imp 17794 89
imp 17789 17795
imp 17796 89
* 5650 339
s 17798
= 3511 17799
imp 17800 89
all 17801
imp 17802 89
* 1 17799
+ 17804 2166
= 671 17805
imp 17806 89
all 17807
imp 17808 89
imp 17809 89
imp 17803 17810
imp 17811 89
= 7 17799
imp 17813 89
all 17814
imp 17815 89
+ 17804 5
= 671 17817
imp 17818 89
all 17819
imp 17820 89
imp 17821 89
imp 17816 17822
imp 17823 89
= 882 1
imp 17824 17825
imp 17812 17826
* 6584 671
s 17828
= 184 17829
imp 17830 89
all 17831
imp 17832 89
* 1 17829
+ 17834 17
= 678 17835
imp 17836 89
all 17837
imp 17838 89
imp 17839 89
imp 17833 17840
imp 17841 89
= 7 17829
imp 17843 89
all 17844
imp 17845 89
+ 17834 5
= 678 17847
imp 17848 89
all 17849
imp 17850 89
imp 17851 89
imp 17846 17852
imp 17853 89
imp 17854 119
imp 17842 17855
all 17856
spec 17645 1218 17666
spec 17857 849 17858
spec 17827 1 17859
* 7664 678
s 17861
= 2976 17862
imp 17863 89
all 17864
imp 17865 89
* 1 17862
+ 17867 882
= 849 17868
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
imp 17866 17873
imp 17874 89
+ 7664 1
= 17876 7664
imp 17877 89
all 17878
imp 17879 89
+ 5650 1
= 17881 5650
imp 17882 89
all 17883
imp 17884 89
* 5650 849
s 17886
= 7 17887
imp 17888 89
all 17889
imp 17890 89
* 1 17887
+ 17892 5
= 882 17893
imp 17894 89
all 17895
imp 17896 89
imp 17897 89
imp 17891 17898
imp 17899 89
imp 17900 17824
imp 17885 17901
spec 17006 1218 2478
spec 17902 849 17903
spec 107 1623 2478
mp 17880 17904 17905
mp 17875 17906 2478
mp 17797 17860 17907
* 17508 339
s 17909
= 184 17910
imp 17911 89
all 17912
imp 17913 89
* 1 17910
+ 17915 17
= 671 17916
imp 17917 89
all 17918
imp 17919 89
imp 17920 89
imp 17914 17921
imp 17922 89
subst 17923 17 882 2478 2478
mp 17785 17908 17924
subst 17770 849 1 17925 2478
subst 17543 339 5 17755 17926
subst 17524 882 17 17525 17927
mp 381 2478 17928
intro 17929
mp 16927 17505 17930
intro 17931
dne 17932
intro 17933
intro 17934
intro 17935
gen 17936
gen 17937
gen 17938
mp 7672 2478 17939
mp 16230 17940 2478
intro 17941
mp 16233 16925 17942
intro 17943
mp 16236 16867 17944
intro 17945
mp 16239 16821 17946
intro 17947
mp 16819 16820 17948
intro 17949
intro 17950
mp 16643 2478 2478
intro 17952
intro 17953
mp 16645 2478 17954
intro 17955
dne 17956
mp 16643 17951 17957
intro 17958
mp 16230 2478 2478
intro 17960
intro 17961
mp 16645 2478 17962
intro 17963
dne 17964
mp 16230 17959 17965
intro 17966
mp 16646 17967 2478
mp 16766 2478 17968
intro 17969
gen 17970
mp 16648 2478 17971
intro 17972
dne 17973
mp 16736 2478 17974
intro 17975
gen 17976
mp 16651 16707 17977
intro 17978
dne 17979
mp 16245 16635 17980
intro 17981
mp 16248 16288 17982
intro 17983
mp 16287 2478 17984
intro 17985
gen 17986
mp 14923 14937 17987
intro 17988
dne 17989
intro 17990
mp 941 2478 2478
intro 17992
intro 17993
mp 943 2478 17994
intro 17995
dne 17996
mp 941 17991 17997
intro 17998
mp 925 2478 2478
intro 18000
intro 18001
mp 943 2478 18002
intro 18003
dne 18004
mp 925 17999 18005
intro 18006
mp 944 2478 2478
intro 18008
intro 18009
mp 946 2478 18010
intro 18011
dne 18012
mp 944 18007 18013
intro 18014
mp 946 2478 15814
intro 18016
dne 18017
mp 326 18015 18018
intro 18019
mp 947 2478 2478
intro 18021
intro 18022
mp 949 2478 18023
intro 18024
dne 18025
mp 947 18020 18026
intro 18027
mp 949 2478 15830
intro 18029
dne 18030
mp 309 18028 18031
intro 18032
mp 950 18033 2478
mp 16251 2478 18034
intro 18035
gen 18036
mp 952 2478 18037
intro 18038
dne 18039
mp 16217 2478 18040
intro 18041
gen 18042
mp 955 2478 18043
intro 18044
dne 18045
intro 18046
gen 18047
gen 18048
mp 1048 16184 18049
intro 18050
imp 17641 89
all 18052
imp 891 89
all 18054
imp 18055 89
= 2166 442
imp 18057 89
all 18058
imp 18059 89
imp 18060 89
imp 431 18061
imp 18062 89
imp 18063 89
all 18064
imp 18065 89
all 18066
spec 459 671 2478
spec 18067 339 18068
spec 18056 5 18069
= 7 562
imp 18071 89
all 18072
imp 18073 89
+ 16383 5
= 671 18075
imp 18076 89
all 18077
imp 18078 89
imp 18079 89
imp 18074 18080
imp 18081 89
= 184 16444
imp 18083 89
all 18084
imp 18085 89
+ 16449 17
= 678 18087
imp 18088 89
all 18089
imp 18090 89
imp 18091 89
imp 18086 18092
imp 18093 89
= 7 16444
imp 18095 89
all 18096
imp 18097 89
+ 16449 5
= 678 18099
imp 18100 89
all 18101
imp 18102 89
imp 18103 89
imp 18098 18104
imp 18105 89
imp 18106 119
imp 18094 18107
= 7 16496
imp 18109 89
all 18110
imp 18111 89
+ 16501 5
= 849 18113
imp 18114 89
all 18115
imp 18116 89
imp 18117 89
imp 18112 18118
imp 18119 89
imp 18120 119
imp 16509 18121
all 18122
= 7 16544
imp 18124 89
all 18125
imp 18126 89
+ 16549 5
= 882 18128
imp 18129 89
all 18130
imp 18131 89
imp 18132 89
imp 18127 18133
imp 18134 89
imp 18135 119
imp 16557 18136
all 18137
all 18138
= 2166 341
imp 18140 89
all 18141
imp 18142 89
imp 18143 89
imp 338 18144
imp 18145 89
= 2166 776
imp 18147 89
all 18148
imp 18149 89
imp 18150 89
imp 775 18151
imp 18152 89
imp 18153 119
imp 18146 18154
all 18155
all 18156
all 18157
spec 789 339 2478
spec 18158 142 18159
spec 18139 17 18160
spec 18123 1 18161
spec 18108 5 18162
= 824 142
imp 18164 89
all 18165
imp 18166 89
= 721 339
imp 18168 89
all 18169
imp 18170 89
imp 17262 18106
imp 18171 18172
imp 17003 858
imp 842 18174
all 18175
spec 18176 17 2478
spec 18173 1 18177
mp 18167 18178 2478
mp 17641 18179 2478
mp 18082 18163 18180
mp 16391 18181 2478
subst 17262 1 5 18182 2478
mp 17047 2478 18183
intro 18184
gen 18185
mp 18053 18070 18186
intro 18187
dne 18188
intro 18189
intro 18190
intro 18191
gen 18192
gen 18193
gen 18194
gen 18195
gen 18196
gen 18197
gen 18198
mp 916 18051 18199
intro 18200
imp 542 503
imp 250 18202
all 18203
+ 339 17
+ 18205 1
= 18206 5
imp 18207 89
all 18208
imp 18209 89
imp 18210 89
imp 18204 18211
imp 18212 89
imp 18213 89
imp 250 18214
imp 18215 89
imp 18216 89
all 18217
+ 11439 1
= 18219 5
imp 18220 89
all 18221
imp 18222 89
imp 18223 89
imp 506 18224
imp 18225 89
imp 18226 89
imp 250 18227
imp 18228 89
imp 18229 89
all 18230
imp 18231 89
spec 516 128 2478
spec 18232 5 18233
imp 9346 16668
all 18235
all 18236
imp 18237 89
imp 1285 18238
imp 18239 89
imp 18240 89
all 18241
imp 18242 89
imp 18243 89
all 18244
imp 18245 89
imp 858 809
imp 842 18247
all 18248
all 18249
imp 18250 89
all 18251
= 8 339
imp 18253 89
all 18254
imp 18255 89
imp 18256 503
imp 250 18257
all 18258
imp 891 809
imp 9346 18260
all 18261
all 18262
imp 18263 89
all 18264
imp 18265 89
imp 10066 18266
imp 18259 18267
imp 250 18268
= 5439 5
imp 18270 89
all 18271
imp 18272 89
imp 17003 809
imp 670 18274
all 18275
all 18276
imp 18277 89
all 18278
imp 18279 89
imp 18273 18280
imp 506 18281
imp 250 18282
all 18283
= 4018 5
imp 18285 89
all 18286
imp 18287 89
imp 17339 809
imp 670 18289
all 18290
all 18291
imp 18292 89
all 18293
imp 18294 89
imp 18288 18295
imp 506 18296
imp 250 18297
all 18298
all 18299
spec 822 142 2478
spec 18300 127 18301
spec 18284 17 18302
spec 18269 1 18303
mp 250 18304 2478
mp 18204 18305 2478
= 4694 18205
imp 18307 89
all 18308
imp 18309 89
= 10062 11439
imp 18311 89
all 18312
imp 18313 89
imp 18223 10066
imp 18314 18315
= 5439 17
imp 18317 89
all 18318
imp 18319 89
imp 123 18273
imp 18320 18321
all 18322
spec 140 142 2478
spec 18323 6145 18324
spec 18316 1 18325
= 6145 6145
spec 18308 5 2478
refl 6145
law 18329
mp 18327 18328 18330
intro 18331
mp 18310 18326 18332
mp 18210 18333 2478
mp 8264 18306 18334
= 184 849
imp 18336 89
all 18337
imp 18338 89
imp 17003 449
imp 18339 18340
all 18341
all 18342
imp 18343 89
imp 1580 18344
imp 18345 89
imp 18346 89
all 18347
imp 18348 89
imp 18349 89
all 18350
imp 18351 89
* 722 127
s 18353
= 721 18354
imp 18355 89
all 18356
imp 18357 89
* 1 18354
+ 18359 142
= 5 18360
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
imp 18358 18365
imp 18366 89
= 7 559
imp 18368 89
all 18369
imp 18370 89
* 1 559
+ 18372 5
= 142 18373
imp 18374 89
all 18375
imp 18376 89
imp 18377 89
imp 18371 18378
imp 18379 89
= 127 18373
imp 18381 89
all 18382
imp 18383 89
imp 18384 89
imp 18371 18385
imp 18386 89
imp 18380 18387
imp 9346 18388
all 18389
all 18390
imp 18391 89
imp 18367 18392
imp 18393 89
imp 18394 89
all 18395
imp 18256 594
imp 250 18397
all 18398
imp 10070 656
imp 250 18400
all 18401
* 1187 142
s 18403
= 184 18404
imp 18405 89
all 18406
imp 18407 89
* 1 18404
+ 18409 17
= 5 18410
imp 18411 89
all 18412
imp 18413 89
imp 18414 89
imp 18408 18415
imp 18416 89
= 339 680
imp 18418 89
all 18419
imp 18420 89
imp 18421 89
imp 677 18422
imp 18423 89
imp 18424 694
imp 18339 18425
all 18426
all 18427
imp 18428 89
imp 18417 18429
imp 18430 89
imp 18431 89
all 18432
imp 18433 89
imp 499 18434
imp 18402 18435
imp 652 18436
imp 499 546
imp 250 18438
all 18439
= 5 16384
imp 18441 89
all 18442
imp 18443 89
imp 18444 89
imp 16382 18445
imp 18446 89
= 671 851
imp 18448 89
all 18449
imp 18450 89
imp 18451 89
imp 848 18452
imp 18453 89
= 127 851
imp 18455 89
all 18456
imp 18457 89
imp 18458 89
imp 848 18459
imp 18460 89
imp 18454 18461
imp 670 18462
all 18463
all 18464
imp 18465 89
imp 18447 18466
imp 18467 89
imp 18468 89
all 18469
imp 18470 89
imp 542 18471
imp 18440 18472
imp 538 18473
all 18474
spec 710 1 2478
spec 709 5 18476
spec 18475 127 18477
spec 18437 17 18478
mp 464 18479 2478
mp 18399 18480 2478
= 18219 17
imp 18482 89
all 18483
imp 18484 89
= 128 11439
imp 18486 89
all 18487
imp 18488 89
= 143 11444
imp 18490 89
all 18491
imp 18492 89
+ 11444 1
= 18494 5
imp 18495 89
all 18496
imp 18497 89
imp 18498 794
imp 18493 18499
spec 8267 18205 8268
spec 18500 5 18501
+ 17 339
= 18503 18205
spec 18487 339 2478
spec 5512 339 5513
mp 18504 18505 18506
intro 18507
mp 18489 18502 18508
mp 18485 18509 2478
mp 132 18481 18510
imp 17227 449
imp 3802 18512
all 18513
all 18514
imp 18515 89
imp 11011 18516
imp 18517 89
imp 18518 89
all 18519
imp 18520 89
imp 18521 89
all 18522
imp 18523 89
spec 18522 1 2478
imp 891 18387
imp 9346 18526
all 18527
all 18528
imp 18529 89
imp 18367 18530
imp 18531 89
spec 18347 17 2478
mp 18367 2478 2478
= 339 15620
imp 18535 89
all 18536
imp 18537 89
imp 18538 89
imp 15619 18539
imp 18540 89
= 142 15620
imp 18542 89
all 18543
imp 18544 89
imp 18545 89
imp 15619 18546
imp 18547 89
imp 18541 18548
imp 9862 18549
= 339 851
imp 18551 89
all 18552
imp 18553 89
imp 18554 89
imp 848 18555
imp 18556 89
imp 18454 18557
imp 3802 18558
all 18559
spec 18560 5 2478
spec 18550 1 18561
mp 9346 18562 2478
= 7 15289
imp 18564 89
all 18565
imp 18566 89
+ 15294 5
= 2166 18568
imp 18569 89
all 18570
imp 18571 89
imp 18572 89
imp 18567 18573
imp 18574 89
imp 18575 18541
imp 9862 18576
imp 17227 18454
imp 3802 18578
all 18579
spec 18580 5 2478
spec 18577 1 18581
mp 9346 18582 2478
mp 891 18583 2478
mp 18380 18563 18584
intro 18585
intro 18586
gen 18587
gen 18588
mp 18529 18534 18589
intro 18590
mp 18532 18533 18591
intro 18592
mp 18349 18525 18593
intro 18594
intro 18595
mp 18391 2478 2478
intro 18597
intro 18598
mp 18393 2478 18599
intro 18600
dne 18601
mp 18391 18596 18602
intro 18603
intro 18534
intro 18605
mp 18393 2478 18606
intro 18607
dne 18608
mp 18367 18604 18609
intro 18610
mp 18394 18611 2478
mp 18524 2478 18612
intro 18613
gen 18614
mp 18396 18511 18615
intro 18616
dne 18617
mp 18352 2478 18618
intro 18619
gen 18620
mp 18252 18335 18621
intro 18622
dne 18623
intro 18624
mp 18210 2478 2478
intro 18626
intro 18627
mp 18212 2478 18628
intro 18629
dne 18630
mp 18210 18625 18631
intro 18632
mp 18204 2478 2478
intro 18634
intro 18635
mp 18212 2478 18636
intro 18637
dne 18638
mp 18204 18633 18639
intro 18640
mp 18213 2478 2478
intro 18642
intro 18643
mp 18215 2478 18644
intro 18645
dne 18646
mp 18213 18641 18647
intro 18648
mp 250 2478 2478
intro 18650
intro 18651
mp 18215 2478 18652
intro 18653
dne 18654
mp 250 18649 18655
intro 18656
mp 18216 18657 2478
mp 18246 2478 18658
intro 18659
gen 18660
mp 18218 18234 18661
intro 18662
dne 18663
gen 18664
gen 18665
gen 18666
gen 18667
mp 875 18201 18668
intro 18669
imp 858 18387
imp 1923 18671
all 18672
all 18673
imp 18674 89
all 18675
imp 18676 89
imp 499 18677
all 18678
spec 18678 5 2478
mp 9129 18680 9147
intro 18681
= 184 720
imp 18683 89
all 18684
imp 18685 89
imp 18686 18671
all 18687
all 18688
imp 18689 89
all 18690
imp 18691 89
imp 280 18692
imp 18678 18693
all 18694
= 2 17
imp 18696 89
all 18697
imp 18698 89
= 184 0
imp 18700 89
all 18701
imp 18702 89
imp 18703 810
all 18704
all 18705
imp 18706 89
all 18707
imp 18708 89
imp 18699 18709
ind 18678
= 671 18373
imp 18712 89
all 18713
imp 18714 89
imp 18715 89
imp 18371 18716
imp 18717 89
= 0 442
imp 18719 89
all 18720
imp 18721 89
imp 18722 89
imp 431 18723
imp 18724 89
imp 18718 18725
imp 18703 18726
all 18727
all 18728
spec 18707 0 2478
= 184 17
imp 18731 89
all 18732
imp 18733 89
spec 196 5 2478
= 824 0
imp 18736 89
all 18737
imp 18738 89
imp 112 3815
imp 18739 18740
spec 3828 0 3829
spec 18741 5 18742
mp 18703 18743 2478
spec 112 5 2478
mp 18699 18744 18745
mp 18734 18735 18746
intro 18747
dne 18748
intro 18749
intro 18750
gen 18751
gen 18752
mp 18729 18730 18753
intro 18754
intro 18755
mp 18710 18711 18756
mp 499 2478 2478
= 184 722
imp 18759 89
all 18760
imp 18761 89
imp 891 694
imp 18762 18763
all 18764
all 18765
imp 18766 89
all 18767
imp 18768 89
imp 15627 89
all 18770
imp 858 89
all 18772
imp 18773 89
= 882 442
imp 18775 89
all 18776
imp 18777 89
imp 18778 89
imp 431 18779
imp 18780 89
imp 18781 89
all 18782
imp 18783 89
all 18784
spec 459 339 2478
spec 18785 142 18786
spec 18774 5 18787
= 184 1187
imp 18789 89
all 18790
imp 18791 89
imp 17003 18461
imp 18792 18793
all 18794
all 18795
imp 18796 89
all 18797
imp 18798 89
= 184 17237
imp 18800 89
all 18801
imp 18802 89
+ 17242 17
= 5 18804
imp 18805 89
all 18806
imp 18807 89
imp 18808 89
imp 18803 18809
imp 18810 89
imp 18557 18461
imp 842 18812
all 18813
all 18814
imp 18815 89
imp 18811 18816
imp 18817 89
imp 18818 89
all 18819
imp 18256 1990
imp 250 18821
all 18822
* 722 671
s 18824
= 184 18825
imp 18826 89
all 18827
imp 18828 89
* 1 18825
+ 18830 17
= 5 18831
imp 18832 89
all 18833
imp 18834 89
imp 18835 89
imp 18829 18836
imp 18837 89
= 671 884
imp 18839 89
all 18840
imp 18841 89
imp 18842 89
imp 881 18843
imp 18844 89
= 127 884
imp 18846 89
all 18847
imp 18848 89
imp 18849 89
imp 881 18850
imp 18851 89
imp 18845 18852
imp 9346 18853
all 18854
all 18855
imp 18856 89
imp 18838 18857
imp 18858 89
imp 18859 89
all 18860
imp 18861 89
imp 18256 18862
imp 18823 18863
imp 9297 18864
imp 499 2366
imp 250 18866
all 18867
= 5 17040
imp 18869 89
all 18870
imp 18871 89
imp 18872 89
imp 17038 18873
imp 18874 89
= 678 16996
imp 18876 89
all 18877
imp 18878 89
imp 18879 89
imp 16994 18880
imp 18881 89
= 127 16996
imp 18883 89
all 18884
imp 18885 89
imp 18886 89
imp 16994 18887
imp 18888 89
imp 18882 18889
imp 670 18890
all 18891
all 18892
imp 18893 89
imp 18875 18894
imp 18895 89
imp 18896 89
all 18897
imp 18898 89
imp 10070 18899
imp 18868 18900
imp 2548 18901
all 18902
= 849 680
imp 18904 89
all 18905
imp 18906 89
imp 18907 89
imp 677 18908
imp 18909 89
imp 18910 694
imp 670 18911
all 18912
all 18913
imp 18914 89
imp 666 18915
imp 18916 89
imp 18917 89
all 18918
imp 18919 89
imp 499 18920
imp 659 18921
imp 652 18922
all 18923
all 18924
spec 710 5 2478
spec 18925 127 18926
spec 18903 17 18927
spec 18865 1 18928
mp 538 18929 2478
= 8 678
imp 18931 89
all 18932
imp 18933 89
imp 18934 1990
imp 250 18935
spec 18936 1 2478
mp 250 18937 2478
= 143 671
imp 18939 89
all 18940
imp 18941 89
imp 8264 123
imp 9226 18943
spec 140 1 2478
spec 139 127 18945
spec 18944 339 18946
mp 542 18947 2478
mp 18942 18948 2478
mp 10070 18938 18949
intro 18950
intro 18951
gen 18952
mp 549 18930 18953
= 5439 142
imp 18955 89
all 18956
imp 18957 89
= 25 849
imp 18959 89
all 18960
imp 18961 89
imp 18288 123
imp 18962 18963
spec 139 671 18945
spec 18964 127 18965
= 7 15185
imp 18967 89
all 18968
imp 18969 89
+ 15190 5
= 849 18971
imp 18972 89
all 18973
imp 18974 89
imp 18975 89
imp 18970 18976
imp 18977 89
= 8 849
imp 18979 89
all 18980
imp 18981 89
imp 18978 18982
= 8 882
imp 18984 89
all 18985
imp 18986 89
imp 891 18987
all 18988
= 8 2166
imp 18990 89
all 18991
imp 18992 89
imp 18063 18993
all 18994
all 18995
spec 715 671 2478
spec 18996 339 18997
spec 18989 17 18998
spec 18983 1 18999
mp 15627 19000 2478
mp 18934 18966 19001
mp 18958 19002 2478
mp 542 18954 19003
= 184 917
imp 19005 89
all 19006
imp 19007 89
imp 17227 18852
imp 19008 19009
all 19010
all 19011
imp 19012 89
all 19013
imp 19014 89
spec 19013 1 2478
= 5 339
imp 19017 89
= 824 678
imp 19019 89
all 19020
imp 19021 89
= 671 18128
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
imp 18127 19027
imp 19028 89
= 142 18128
imp 19030 89
all 19031
imp 19032 89
imp 19033 89
imp 18127 19034
imp 19035 89
imp 19029 19036
imp 19022 19037
= 339 16996
imp 19039 89
all 19040
imp 19041 89
imp 19042 89
imp 16994 19043
imp 19044 89
imp 18882 19045
imp 18339 19046
all 19047
spec 19048 5 2478
spec 19038 1 19049
mp 842 19050 2478
= 7 17151
imp 19052 89
all 19053
imp 19054 89
+ 17156 5
= 1671 19056
imp 19057 89
all 19058
imp 19059 89
imp 19060 89
imp 19055 19061
imp 19062 89
imp 19063 19029
imp 19022 19064
imp 17285 18882
imp 18339 19066
all 19067
spec 19068 5 2478
spec 19065 1 19069
mp 842 19070 2478
mp 17003 19071 2478
mp 18557 19051 19072
intro 19073
imp 1881 3815
imp 136 19075
spec 225 5 2478
spec 19076 339 19077
= 824 6
imp 19079 89
all 19080
imp 19081 89
imp 19082 136
spec 487 5 2478
spec 19083 339 19084
mp 18792 19085 2478
mp 9231 19078 19086
mp 19018 19087 2478
mp 842 19074 19088
mp 18461 2478 19089
intro 19090
* 6 849
s 19092
= 184 19093
imp 19094 89
all 19095
imp 19096 89
* 1 19093
+ 19098 17
= 142 19099
imp 19100 89
all 19101
imp 19102 89
imp 19103 89
imp 19097 19104
imp 19105 89
subst 1809 5 339 2478 4223
* 1187 882
s 19108
= 7 19109
imp 19110 89
all 19111
imp 19112 89
* 1 19109
+ 19114 5
= 2166 19115
imp 19116 89
all 19117
imp 19118 89
imp 19119 89
imp 19113 19120
imp 19121 89
* 917 849
s 19123
= 7 19124
imp 19125 89
all 19126
imp 19127 89
* 1 19124
+ 19129 5
= 142 19130
imp 19131 89
all 19132
imp 19133 89
imp 19134 89
imp 19128 19135
imp 19136 89
= 721 19109
imp 19138 89
all 19139
imp 19140 89
+ 19114 142
= 2166 19142
imp 19143 89
all 19144
imp 19145 89
imp 19146 89
imp 19141 19147
imp 19148 89
* 917 2166
s 19150
= 1568 19151
imp 19152 89
all 19153
imp 19154 89
* 1 19151
+ 19156 339
= 1671 19157
imp 19158 89
all 19159
imp 19160 89
imp 19161 89
imp 19155 19162
imp 19163 89
= 7 19151
imp 19165 89
all 19166
imp 19167 89
+ 19156 5
= 1671 19169
imp 19170 89
all 19171
imp 19172 89
imp 19173 89
imp 19168 19174
imp 19175 89
imp 19176 14064
imp 19164 19177
* 995 1671
s 19179
= 184 19180
imp 19181 89
all 19182
imp 19183 89
* 1 19180
+ 19185 17
= 2264 19186
imp 19187 89
all 19188
imp 19189 89
imp 19190 89
imp 19184 19191
imp 19192 89
= 7 19180
imp 19194 89
all 19195
imp 19196 89
+ 19185 5
= 2264 19198
imp 19199 89
all 19200
imp 19201 89
imp 19202 89
imp 19197 19203
imp 19204 89
imp 19205 119
imp 19193 19206
all 19207
* 258 2264
s 19209
= 184 19210
imp 19211 89
all 19212
imp 19213 89
* 1 19210
+ 19215 17
= 2749 19216
imp 19217 89
all 19218
imp 19219 89
imp 19220 89
imp 19214 19221
imp 19222 89
= 7 19210
imp 19224 89
all 19225
imp 19226 89
+ 19215 5
= 2749 19228
imp 19229 89
all 19230
imp 19231 89
imp 19232 89
imp 19227 19233
imp 19234 89
imp 19235 119
imp 19223 19236
all 19237
all 19238
= 2627 341
imp 19240 89
all 19241
imp 19242 89
imp 19243 89
imp 338 19244
imp 19245 89
= 2627 776
imp 19247 89
all 19248
imp 19249 89
imp 19250 89
imp 775 19251
imp 19252 89
imp 19253 119
imp 19246 19254
all 19255
all 19256
all 19257
spec 789 882 2478
spec 19258 849 19259
spec 19239 339 19260
spec 19208 127 19261
spec 19178 1 19262
mp 19149 19263 2478
mp 19122 19264 2478
subst 19137 127 1 19265 2478
intro 19266
* 6 2166
s 19268
= 184 19269
imp 19270 89
all 19271
imp 19272 89
* 1 19269
+ 19274 17
= 1671 19275
imp 19276 89
all 19277
imp 19278 89
imp 19279 89
imp 19273 19280
imp 19281 89
refl 339
law 19283
subst 9645 339 5 19107 19284
subst 19282 5 339 19285 2478
mp 19122 19267 19286
subst 19106 339 5 19107 19287
mp 18461 2478 19288
intro 19289
mp 19018 19091 19290
intro 19291
dne 19292
intro 19293
intro 19294
gen 19295
gen 19296
mp 18796 19016 19297
intro 19298
intro 19299
mp 18815 2478 2478
intro 19301
intro 19302
mp 18817 2478 19303
intro 19304
dne 19305
mp 18815 19300 19306
intro 19307
mp 18811 2478 2478
intro 19309
intro 19310
mp 18817 2478 19311
intro 19312
dne 19313
mp 18811 19308 19314
intro 19315
mp 18818 19316 2478
mp 19015 2478 19317
intro 19318
gen 19319
mp 18820 19004 19320
intro 19321
dne 19322
mp 18799 2478 19323
intro 19324
gen 19325
mp 18771 18788 19326
intro 19327
dne 19328
mp 18769 2478 19329
intro 19330
gen 19331
mp 18676 18758 19332
intro 19333
dne 19334
intro 19335
= 25 183
imp 19337 89
all 19338
imp 19339 89
imp 201 123
imp 19340 19341
spec 139 208 18945
spec 19342 17 19343
spec 117 1 2478
mp 117 19344 19345
mp 280 19346 2478
mp 499 19336 19347
intro 19348
intro 19349
gen 19350
mp 18695 18757 19351
mp 18679 18682 19352
intro 19353
intro 19354
intro 19355
gen 19356
gen 19357
gen 19358
gen 19359
mp 823 18670 19360
intro 19361
+ 629 5
= 19363 339
imp 19364 89
all 19365
imp 19366 89
imp 19367 89
imp 775 19368
imp 19369 89
+ 629 17
= 19371 339
imp 19372 89
all 19373
imp 19374 89
imp 19375 89
imp 338 19376
imp 19377 89
= 824 17237
imp 19379 89
all 19380
imp 19381 89
* 17237 1
+ 19383 127
= 19384 671
imp 19385 89
all 19386
imp 19387 89
imp 19388 89
imp 19382 19389
imp 19390 89
+ 19383 5
= 19392 671
imp 19393 89
all 19394
imp 19395 89
imp 19396 89
imp 17241 19397
imp 19398 89
imp 19399 1880
imp 19391 19400
* 18825 1
+ 19402 17
= 19403 678
imp 19404 89
all 19405
imp 19406 89
imp 19407 89
imp 18829 19408
imp 19409 89
= 7 18825
imp 19411 89
all 19412
imp 19413 89
+ 19402 5
= 19415 678
imp 19416 89
all 19417
imp 19418 89
imp 19419 89
imp 19414 19420
imp 19421 89
imp 19422 119
imp 19410 19423
all 19424
= 746 849
imp 19426 89
all 19427
imp 19428 89
imp 19429 89
imp 745 19430
imp 19431 89
= 264 849
imp 19433 89
all 19434
imp 19435 89
imp 19436 89
imp 262 19437
imp 19438 89
imp 19439 119
imp 19432 19440
all 19441
all 19442
spec 765 142 2478
spec 19443 426 19444
spec 19425 5 19445
spec 19401 1 19446
imp 17250 19399
* 673 1
+ 19449 5
= 19450 678
imp 19451 89
all 19452
imp 19453 89
imp 19454 89
imp 677 19455
imp 19456 89
imp 687 19457
all 19458
= 849 442
imp 19460 89
all 19461
imp 19462 89
imp 19463 89
imp 431 19464
imp 19465 89
= 433 849
imp 19467 89
all 19468
imp 19469 89
imp 19470 89
imp 431 19471
imp 19472 89
imp 19466 19473
all 19474
all 19475
spec 770 142 2478
spec 19476 127 19477
spec 19459 17 19478
spec 19448 5 19479
mp 348 19480 2478
mp 19378 19447 19481
spec 19448 1 19479
mp 783 19483 2478
mp 19370 19482 19484
intro 19485
intro 19486
gen 19487
gen 19488
gen 19489
gen 19490
gen 19491
mp 790 19362 19492
intro 19493
mp 431 2478 2478
intro 19495
intro 19496
mp 448 2478 19497
intro 19498
dne 19499
mp 431 2478 19500
mp 446 2478 2478
intro 19502
intro 19503
mp 448 2478 19504
intro 19505
dne 19506
spec 19373 1 2478
* 334 5
+ 19509 17
= 19510 1
subst 4323 142 442 2478 4456
= 19510 42
= 629 340
spec 66 427 2478
spec 19514 1 19515
refl 433
law 19517
subst 19513 432 441 19516 19518
subst 19511 442 142 19512 19519
mp 434 19508 19520
intro 19521
mp 19375 2478 19522
intro 19523
gen 19524
mp 445 19507 19525
intro 19526
dne 19527
mp 437 19501 19528
intro 19529
intro 19530
gen 19531
gen 19532
gen 19533
gen 19534
mp 771 19494 19535
intro 19536
imp 732 89
all 19538
+ 727 17
= 728 19540
= 10185 5511
imp 19542 14553
spec 10191 17 10192
spec 19543 727 19544
+ 14907 142
= 19546 1
* 722 1
+ 19548 127
+ 14907 127
= 19549 19550
= 824 722
imp 19552 89
all 19553
imp 19554 89
= 721 1187
imp 19556 89
all 19557
imp 19558 89
+ 965 127
= 19560 671
+ 19548 142
= 19562 671
imp 19563 219
imp 19561 19564
imp 19559 19565
= 1568 917
imp 19567 89
all 19568
imp 19569 89
+ 1188 142
= 19571 678
* 1187 1
+ 19573 339
= 19574 678
imp 19575 219
imp 19572 19576
imp 19570 19577
all 19578
= 2135 995
imp 19580 89
all 19581
imp 19582 89
+ 2175 339
= 19584 849
* 917 1
+ 19586 17
= 19587 849
imp 19588 219
imp 19585 19589
imp 19583 19590
all 19591
all 19592
= 721 1218
imp 19594 89
all 19595
imp 19596 89
+ 2136 127
= 19598 882
* 995 1
+ 19600 17
= 19601 882
imp 19602 219
imp 19599 19603
imp 19597 19604
all 19605
all 19606
all 19607
all 10120
spec 740 339 2478
spec 19609 142 19610
spec 19608 17 19611
spec 19593 127 19612
spec 19579 1 19613
spec 19566 5 19614
mp 19555 19615 2478
mp 732 19616 2478
mp 729 19617 2478
mp 123 8169 19618
= 1568 1187
imp 19620 89
all 19621
imp 19622 89
= 19546 671
= 19549 671
imp 19625 499
imp 19624 19626
imp 19623 19627
+ 1188 339
= 19629 678
+ 19573 142
= 19631 678
imp 19632 219
imp 19630 19633
imp 2452 19634
all 19635
= 2484 995
imp 19637 89
all 19638
imp 19639 89
+ 2175 671
= 19641 849
imp 19642 19589
imp 19640 19643
all 19644
all 19645
spec 19608 127 19611
spec 19646 17 19647
spec 19636 5 19648
spec 19628 1 19649
mp 726 19650 2478
mp 729 19651 2478
mp 732 19652 2478
mp 219 19619 19653
subst 1809 5 1 19654 4223
subst 7474 1 5 19655 7478
refl 19540
law 19657
subst 19551 5 1 19656 19658
= 1 19560
refl 731
law 19661
subst 19660 731 339 2478 19662
subst 14555 731 19540 19659 19663
subst 19547 339 19540 19664 2478
mp 19541 19545 19665
mp 14460 2478 19666
intro 19667
gen 19668
mp 19539 2478 19669
intro 19670
dne 19671
mp 37 2478 19672
intro 19673
gen 19674
mp 749 2478 19675
intro 19676
dne 19677
intro 19678
mp 757 2478 2478
intro 19680
intro 19681
mp 759 2478 19682
intro 19683
dne 19684
mp 757 19679 19685
intro 19686
mp 262 2478 2478
intro 19688
intro 19689
mp 759 2478 19690
intro 19691
dne 19692
mp 262 19687 19693
intro 19694
mp 760 19695 2478
intro 19696
mp 750 2478 2478
intro 19698
intro 19699
mp 752 2478 19700
intro 19701
dne 19702
mp 750 19697 19703
intro 19704
mp 745 2478 2478
intro 19706
intro 19707
mp 752 2478 19708
intro 19709
dne 19710
mp 745 19705 19711
intro 19712
mp 753 19713 2478
intro 19714
intro 19715
gen 19716
gen 19717
gen 19718
gen 19719
mp 766 19537 19720
intro 19721
s 19546
+ 19723 1
= 19724 19546
imp 19725 89
all 19726
imp 19727 89
spec 196 728 2478
+ 19560 1
= 19730 19546
imp 19731 89
all 19732
imp 19733 89
= 19724 19560
imp 19735 89
all 19736
imp 19737 89
+ 15152 339
s 19739
+ 19740 1
* 1187 17
+ 19742 142
= 19741 19743
imp 19744 89
all 19745
imp 19746 89
+ 19743 1
= 19748 5
imp 19749 89
all 19750
imp 19751 89
= 19741 5
imp 19753 89
all 19754
imp 19755 89
imp 19752 19756
imp 19747 19757
+ 15660 671
s 19759
+ 19760 1
= 19761 17
imp 19762 89
all 19763
imp 19764 89
= 19761 5
imp 19766 89
all 19767
imp 19768 89
imp 123 19769
imp 19765 19770
all 19771
s 728
spec 140 19773 2478
spec 19772 731 19774
spec 19758 728 19775
+ 14907 722
+ 19777 1
= 19778 19560
imp 19779 89
all 19780
imp 19781 89
= 19724 19777
imp 19783 89
all 19784
imp 19785 89
+ 15152 1187
= 19741 19787
imp 19788 89
all 19789
imp 19790 89
+ 19787 1
= 19792 5
imp 19793 89
all 19794
imp 19795 89
imp 19796 19756
imp 19791 19797
+ 727 720
spec 19772 19799 19774
spec 19798 731 19800
+ 14907 720
+ 19802 1
= 19803 19777
imp 19804 89
all 19805
imp 19806 89
= 19724 19802
imp 19808 89
all 19809
imp 19810 89
+ 15152 722
= 19741 19812
imp 19813 89
all 19814
imp 19815 89
+ 19812 1
= 19817 5
imp 19818 89
all 19819
imp 19820 89
imp 19821 19756
imp 19816 19822
+ 727 258
spec 19772 19824 19774
spec 19823 19799 19825
= 19773 19824
= 19723 1
imp 19828 19756
spec 125 19773 2478
spec 19829 19824 19830
= 1 19802
addS 727 127
law 19833
refl 19824
law 19835
subst 19832 19824 19773 19834 19836
mp 19827 19831 19837
mp 19811 19826 19838
+ 14907 1
= 19840 14907
imp 19841 89
all 19842
imp 19843 89
+ 15152 1
= 19845 15152
imp 19846 89
all 19847
imp 19848 89
+ 15152 5
= 19817 19850
imp 19851 89
all 19852
imp 19853 89
imp 10253 19854
imp 19849 19855
+ 15660 1
= 19857 15660
imp 19858 89
all 19859
imp 19860 89
+ 15660 17
+ 19862 1
+ 15660 5
= 19863 19864
imp 19865 89
all 19866
imp 19867 89
imp 123 19868
imp 19861 19869
all 19870
+ 15710 1
= 19872 127
imp 19873 89
all 19874
imp 19875 89
+ 15710 17
+ 19877 1
= 19878 150
imp 19879 89
all 19880
imp 19881 89
imp 123 19882
imp 19876 19883
all 19884
all 19885
spec 159 727 2478
spec 19886 727 19887
spec 19871 258 19888
spec 19856 720 19889
spec 107 727 2478
mp 19844 19890 19891
mp 726 19892 2478
mp 19807 19839 19893
mp 19786 19801 19894
+ 965 1
= 19896 19560
imp 19897 89
all 19898
imp 19899 89
= 19778 965
imp 19901 89
all 19902
imp 19903 89
= 19792 19742
imp 19905 89
all 19906
imp 19907 89
+ 19742 1
= 19909 5
imp 19910 89
all 19911
imp 19912 89
imp 19913 19796
imp 19908 19914
+ 15660 917
+ 19916 1
= 19917 17
imp 19918 89
all 19919
imp 19920 89
= 19917 5
imp 19922 89
all 19923
imp 19924 89
imp 123 19925
imp 19921 19926
all 19927
spec 140 19799 2478
spec 19928 730 19929
spec 19915 731 19930
* 722 183
+ 19932 1
= 19933 965
imp 19934 89
all 19935
imp 19936 89
= 19778 19932
imp 19938 89
all 19939
imp 19940 89
* 1187 258
= 19792 19942
imp 19943 89
all 19944
imp 19945 89
+ 19942 1
= 19947 5
imp 19948 89
all 19949
imp 19950 89
imp 19951 19796
imp 19946 19952
* 720 6
spec 19928 19954 19929
spec 19953 730 19955
= 19799 19954
= 19777 1
imp 19958 19796
spec 125 19799 2478
spec 19959 19954 19960
= 1 19932
mulS 720 5
law 19963
refl 19954
law 19965
subst 19962 19954 19799 19964 19966
mp 19957 19961 19967
mp 19941 19956 19968
= 1568 722
imp 19970 89
all 19971
imp 19972 89
= 2135 1187
imp 19974 89
all 19975
imp 19976 89
= 19947 1188
imp 19978 89
all 19979
imp 19980 89
imp 3815 19981
imp 19977 19982
= 2484 917
imp 19984 89
all 19985
imp 19986 89
* 917 17
+ 19988 1
= 19989 2175
imp 19990 89
all 19991
imp 19992 89
imp 123 19993
imp 19987 19994
all 19995
= 2495 127
imp 19997 89
all 19998
imp 19999 89
* 995 17
+ 20001 1
= 20002 163
imp 20003 89
all 20004
imp 20005 89
imp 123 20006
imp 20000 20007
all 20008
all 20009
spec 172 720 2478
spec 20010 720 20011
spec 19996 6 20012
spec 19983 1 20013
spec 107 720 2478
mp 19973 20014 20015
mp 201 20016 2478
mp 19937 19969 20017
mp 19904 19931 20018
= 731 731
spec 19898 17 2478
mp 20020 20021 19662
intro 20022
mp 19900 20019 20023
mp 19782 19895 20024
mp 19738 19776 20025
= 731 728
= 19560 1
imp 20028 19752
spec 125 731 2478
spec 20029 728 20030
= 1 19546
refl 728
law 20033
subst 20032 728 339 2478 20034
subst 20028 339 728 20035 2478
mp 20027 20031 20036
mp 19734 20026 20037
mp 19728 19729 20038
intro 20039
imp 219 89
spec 718 1 2478
spec 717 5 20042
mp 20041 20043 2478
mp 201 20040 20044
intro 20045
dne 20046
intro 20047
intro 20048
intro 20049
gen 20050
gen 20051
gen 20052
gen 20053
gen 20054
gen 20055
mp 741 19722 20056
intro 20057
imp 7474 89
spec 225 1 2478
spec 224 5 20060
mp 219 20061 14193
imp 1880 136
spec 125 5 2478
spec 20063 1 20064
subst 7474 1 5 2478 7478
mp 119 20065 20066
mp 123 2478 20067
intro 20068
mp 20059 20062 20069
intro 20070
gen 20071
gen 20072
mp 719 20058 20073
intro 20074
+ 5 441
= 20076 142
spec 9224 441 2478
* 5 334
+ 17 20079
= 20080 1
spec 9678 441 9679
subst 20081 442 142 19512 20082
mp 20077 20078 20083
intro 20084
mp 9226 2478 20085
intro 20086
gen 20087
mp 445 19507 20088
intro 20089
dne 20090
intro 20091
gen 20092
gen 20093
gen 20094
gen 20095
mp 716 20075 20096
intro 20097
* 17740 1
* 17237 17
s 20100
= 20099 20101
imp 20102 89
all 20103
imp 20104 89
imp 1832 20105
all 20106
imp 20107 89
all 20108
imp 219 546
imp 250 20110
all 20111
* 6 671
s 20113
* 20114 1
* 15102 17
s 20116
= 20115 20117
imp 20118 89
all 20119
imp 20120 89
imp 280 20121
all 20122
imp 20123 89
all 20124
imp 20125 89
imp 20112 20126
imp 538 20127
spec 614 17 2478
spec 20128 5 20129
mp 652 20130 2478
mp 659 20131 2478
+ 17242 127
= 5 20133
imp 20134 89
all 20135
imp 20136 89
imp 20137 89
imp 19382 20138
imp 20139 89
imp 858 18461
imp 842 20141
all 20142
all 20143
imp 20144 89
imp 20140 20145
imp 20146 89
imp 20147 89
all 20148
imp 20149 89
s 19509
* 333 339
+ 20152 17
* 20151 20153
+ 339 20154
= 20155 341
imp 20156 89
all 20157
imp 20158 89
imp 20159 89
imp 338 20160
imp 20161 89
* 18825 127
s 20163
* 18824 678
+ 20165 142
* 20164 20166
+ 678 20167
= 20168 680
imp 20169 89
all 20170
imp 20171 89
imp 20172 89
imp 677 20173
imp 20174 89
imp 687 20175
imp 670 20176
all 20177
all 20178
imp 20179 89
imp 20162 20180
imp 20181 89
s 432
* 426 142
+ 20184 5
* 20183 20185
+ 142 20186
spec 20148 20187 2478
= 25 333
imp 20189 89
all 20190
imp 20191 89
imp 136 19082
spec 190 5 2478
spec 20193 426 20194
= 143 333
imp 20196 89
all 20197
imp 20198 89
imp 8264 136
imp 10057 20200
= 143 17
imp 20202 89
all 20203
imp 20204 89
imp 123 794
imp 20205 20206
all 20207
spec 140 5 2478
spec 20208 127 20209
spec 20201 426 20210
mp 9141 20211 2478
+ 16822 1
= 20213 333
imp 20214 89
all 20215
imp 20216 89
= 143 16822
imp 20218 89
all 20219
imp 20220 89
= 4694 16845
imp 20222 89
all 20223
imp 20224 89
+ 16845 1
= 20226 5
imp 20227 89
all 20228
imp 20229 89
imp 20230 8264
imp 20225 20231
= 10062 17
imp 20233 89
all 20234
imp 20235 89
imp 123 10066
imp 20236 20237
all 20238
spec 140 127 2478
spec 20239 15071 20240
spec 20232 426 20241
= 127 15071
spec 14065 15071 14066
= 1 16822
spec 56 127 2478
refl 15071
law 20247
subst 20245 15071 127 20246 20248
mp 20243 20244 20249
mp 20221 20242 20250
= 143 142
imp 20252 89
all 20253
imp 20254 89
= 20226 727
imp 20256 89
all 20257
imp 20258 89
imp 8264 20259
imp 10013 20260
= 246 722
imp 20262 89
all 20263
imp 20264 89
+ 15998 1
= 20266 965
imp 20267 89
all 20268
imp 20269 89
imp 123 20270
imp 20265 20271
all 20272
= 20266 163
imp 20274 89
all 20275
imp 20276 89
imp 123 20277
imp 652 20278
all 20279
all 20280
spec 172 51 2478
spec 20281 183 20282
spec 20273 127 20283
spec 20261 127 20284
spec 256 17 2478
mp 10009 20285 20286
spec 107 127 2478
mp 20255 20287 20288
mp 20217 20251 20289
mp 20199 20212 20290
mp 20192 20195 20291
mp 338 2478 20292
* 1 20185
+ 20294 142
* 20295 427
+ 20296 5
= 20187 20297
spec 20157 20295 2478
s 629
* 20300 20153
+ 339 20301
* 1 20153
+ 20303 339
* 20304 334
+ 20305 17
= 20302 20306
s 19383
* 17236 671
+ 20309 5
* 20308 20310
+ 671 20311
* 1 20310
+ 20313 671
* 20314 17237
+ 20315 5
= 20312 20316
all 20317
s 19402
* 18824 17
+ 20320 5
* 20319 20321
+ 17 20322
* 1 20321
+ 20324 17
* 20325 18825
+ 20326 5
= 20323 20327
all 20328
all 20329
spec 627 426 2478
spec 20330 142 20331
spec 20318 5 20332
spec 20307 1 20333
mp 20298 20299 20334
intro 20335
mp 20159 20293 20336
intro 20337
mp 20162 2478 20338
= 19449 20167
imp 20340 89
all 20341
imp 20342 89
* 17034 1
= 20344 5
imp 20345 89
all 20346
imp 20347 89
+ 849 5
= 20349 17040
imp 20350 89
all 20351
imp 20352 89
imp 20353 89
imp 17038 20354
imp 20355 89
imp 20348 20356
imp 17047 20357
+ 20309 127
* 20101 20359
= 184 17053
imp 20361 89
all 20362
imp 20363 89
+ 17058 17
= 882 20365
imp 20366 89
all 20367
imp 20368 89
imp 20369 89
imp 20364 20370
imp 20371 89
* 17053 1
= 20373 5
imp 20374 89
all 20375
imp 20376 89
+ 882 5
= 20378 20365
imp 20379 89
all 20380
imp 20381 89
imp 20382 89
imp 20364 20383
imp 20384 89
imp 20377 20385
imp 20372 20386
all 20387
* 15289 1
= 20389 5
imp 20390 89
all 20391
imp 20392 89
+ 2166 5
= 20394 15295
imp 20395 89
all 20396
imp 20397 89
imp 20398 89
imp 15293 20399
imp 20400 89
imp 20393 20401
imp 15302 20402
all 20403
all 20404
= 1671 341
imp 20406 89
all 20407
imp 20408 89
imp 20409 89
imp 338 20410
imp 20411 89
+ 1671 5
= 20413 341
imp 20414 89
all 20415
imp 20416 89
imp 20417 89
imp 338 20418
imp 20419 89
imp 633 20420
imp 20412 20421
all 20422
all 20423
all 20424
spec 647 671 2478
spec 20425 339 20426
spec 20405 5 20427
spec 20388 1 20428
spec 20358 20360 20429
mp 687 20430 2478
= 19449 20164
imp 20432 89
all 20433
imp 20434 89
* 1187 678
s 20436
* 20437 142
s 20438
= 20344 20439
imp 20440 89
all 20441
imp 20442 89
* 20439 5
= 20344 20444
imp 20445 89
all 20446
imp 20447 89
imp 20443 20448
= 20373 17
imp 20450 89
all 20451
imp 20452 89
= 20373 69
imp 20454 89
all 20455
imp 20456 89
imp 20453 20457
all 20458
spec 484 17740 2478
spec 20459 20101 20460
spec 20449 20359 20461
* 6 678
s 20463
* 20464 1
= 20465 20439
imp 20466 89
all 20467
imp 20468 89
imp 9606 20469
spec 20470 5 2478
mp 670 20471 2478
mp 20435 20462 20472
mp 20343 20431 20473
intro 20474
intro 20475
gen 20476
gen 20477
mp 20179 20339 20478
intro 20479
mp 20182 20188 20480
intro 20481
mp 20150 2478 20482
intro 20483
gen 20484
mp 20109 20132 20485
intro 20486
dne 20487
intro 20488
intro 20489
intro 20490
gen 20491
gen 20492
gen 20493
gen 20494
mp 711 20098 20495
intro 20496
mp 338 2478 2478
intro 20498
intro 20499
mp 347 2478 20500
intro 20501
dne 20502
mp 338 2478 20503
mp 345 2478 2478
intro 20505
intro 20506
mp 347 2478 20507
intro 20508
dne 20509
+ 671 17
= 20511 20133
imp 20512 89
all 20513
imp 20514 89
= 19383 17
imp 20516 89
all 20517
+ 18830 142
= 11054 20519
imp 20520 89
all 20521
imp 20522 89
* 8 17237
+ 20524 127
= 20511 20525
spec 20521 8 2478
* 18 18825
+ 20528 142
= 5511 20529
* 5 17237
+ 20531 127
= 1 678
refl 671
law 20534
subst 20533 671 20532 2478 20535
* 17 18825
+ 20537 142
+ 20538 1
= 20539 20529
* 18825 5
= 1 20541
refl 19383
law 20543
subst 20542 19383 17 2478 20544
subst 1789 17 19383 20545 7266
+ 20538 20541
= 20547 1
* 1 8660
* 5 8660
+ 11677 127
+ 20550 20551
+ 5 20552
+ 5849 20553
+ 20549 20554
+ 1 20555
= 1 20529
= 20529 1
+ 20550 11677
+ 5 20559
+ 5849 20560
+ 20549 20561
+ 1 20562
+ 20563 127
* 5 8726
* 17 8726
+ 20566 13119
+ 17 20567
+ 4752 20568
+ 20565 20569
+ 5 20570
+ 20571 142
= 20572 1
+ 20562 127
+ 1 20574
+ 20570 142
+ 5 20576
= 20577 8
= 20576 1
+ 20561 127
+ 20549 20580
+ 20569 142
+ 20565 20582
+ 20565 1
= 20583 20584
= 20582 1
+ 20560 127
+ 5849 20587
+ 20568 142
+ 4752 20589
= 20590 6969
= 20589 1
+ 20559 127
+ 5 20593
+ 20567 142
+ 17 20595
= 20596 25
+ 20567 1
+ 13119 1
+ 20566 20599
= 20598 20600
* 671 678
* 127 20602
+ 20603 5
+ 20604 1
+ 20603 8
= 20605 20606
all 20607
spec 23 20550 2478
spec 20608 11677 20609
spec 20601 127 20610
refl 20594
law 20612
subst 20597 20593 20552 20611 20613
+ 20568 1
+ 17 20598
= 20615 20616
= 174 11925
all 20618
spec 23 5 2478
spec 20619 20559 20620
spec 20617 127 20621
subst 20592 20594 20553 20614 20622
refl 20588
law 20624
subst 20591 20587 20553 20623 20625
+ 20569 1
+ 4752 20615
= 20627 20628
spec 11721 20560 11722
spec 20629 127 20630
subst 20586 20588 20554 20626 20631
refl 20581
law 20633
subst 20585 20580 20554 20632 20634
+ 20570 1
+ 20565 20627
= 20636 20637
* 17 20602
+ 20639 5
+ 20640 1
+ 20639 8
= 20641 20642
all 20643
spec 23 20549 2478
spec 20644 20561 20645
spec 20638 127 20646
subst 20579 20581 20555 20635 20647
refl 20575
law 20649
subst 20578 20574 20555 20648 20650
+ 20571 1
+ 5 20636
= 20652 20653
spec 23 1 2478
spec 22 20562 20655
spec 20654 127 20656
subst 20573 20575 20556 20651 20657
= 20529 10185
= 20528 1
+ 8660 339
+ 51 20661
* 13 20662
+ 8726 671
+ 51 20664
* 13916 20665
= 20666 1
+ 20549 5849
+ 1 20668
+ 20669 20560
+ 20565 4752
+ 5 20671
+ 20672 20568
= 20673 1
+ 20668 20560
+ 1 20675
+ 20671 20568
+ 5 20677
= 20678 8
+ 20671 1
+ 20565 6969
= 20680 20681
spec 20644 5849 20645
spec 20682 20560 20683
refl 20676
law 20685
subst 20679 20675 20562 20684 20686
+ 20672 1
+ 5 20680
= 20688 20689
spec 22 20668 20655
spec 20690 20560 20691
subst 20674 20676 20563 20687 20692
* 1 20662
* 5 20662
+ 20694 20695
* 5 20665
* 17 20665
+ 20697 20698
= 20699 1
+ 20669 20695
+ 20672 20698
= 20702 20688
= 20698 1
* 5 51
* 5 20661
+ 20705 20706
* 17 20664
+ 7560 20708
= 20709 1
+ 5 20706
+ 17 20708
= 20712 25
+ 8726 1
* 17 20714
+ 20566 70
= 20715 20716
* 127 8
+ 163 473
= 20718 20719
all 20720
spec 74 5 2478
spec 20721 8660 20722
spec 20717 339 20723
refl 20711
law 20725
subst 20713 20706 20559 20724 20726
+ 1 20708
= 20709 20728
spec 53 5 2478
refl 20707
law 20731
subst 20729 20705 5 20730 20732
subst 20710 20711 20560 20727 20733
* 17 246
+ 7560 70
= 20735 20736
spec 20721 51 20722
spec 20737 20661 20738
subst 20704 20707 20560 20734 20739
refl 20701
law 20741
subst 20703 20695 20560 20740 20742
+ 1 20698
= 20699 20744
= 20697 1
* 1 20661
+ 52 20747
* 5 20664
+ 20705 20749
= 20750 1
+ 1 20747
+ 5 20749
= 20753 8
* 5 20714
+ 20565 59
= 20755 20756
spec 74 1 2478
spec 73 8660 20758
spec 20757 339 20759
refl 20752
law 20761
subst 20754 20747 20668 20760 20762
+ 1 20749
= 20750 20764
spec 53 1 2478
refl 20748
law 20767
subst 20765 52 1 20766 20768
subst 20751 20752 20669 20763 20769
* 5 246
+ 20705 59
= 20771 20772
spec 73 51 20758
spec 20773 20661 20774
subst 20746 20748 20669 20770 20775
refl 20696
law 20777
subst 20745 20694 20669 20776 20778
subst 20700 20701 20670 20743 20779
* 13916 1
+ 59 70
= 20781 20782
spec 80 1 2478
spec 79 5 20784
spec 20783 20662 20785
subst 20667 20696 20670 20780 20786
subst 20667 20670 20563 20693 20787
* 13 17237
* 13916 18825
= 20790 20781
= 18825 1
+ 20661 51
+ 20664 51
= 20794 1
+ 8660 10926
+ 8726 246
+ 51 20714
= 20797 20798
+ 20602 8
+ 20602 1
+ 5 20801
= 20800 20802
all 20803
spec 34 8660 2478
spec 20804 51 20805
spec 20799 339 20806
+ 8660 10777
+ 8726 11478
= 20809 20714
spec 13592 51 13593
refl 20808
law 20812
subst 20810 10777 10926 20811 20813
+ 20664 1
+ 8726 10062
= 20815 20816
+ 20602 5
+ 20818 1
= 20819 20800
all 20820
spec 23 8660 2478
spec 20821 339 20822
spec 20817 51 20823
subst 20795 20808 20796 20814 20824
subst 20795 20796 20662 20807 20825
s 20661
= 1 20794
+ 20661 0
s 20829
+ 20664 0
s 20831
= 20832 208
add0 20661
law 20834
refl 20830
law 20836
subst 20833 20829 20661 20835 20837
addS 20661 0
law 20839
subst 20795 20830 20827 20838 20840
refl 20793
law 20842
subst 20828 20793 20827 20841 20843
= 18825 208
= 18824 1
* 10768 339
* 10926 671
= 20848 1
+ 339 8660
spec 13592 8660 13593
+ 16845 8660
* 51 671
+ 20853 8726
+ 1 8726
= 20854 20855
spec 56 339 2478
refl 20852
law 20858
subst 20856 16845 339 20857 20859
* 10926 1
+ 55 1442
= 20861 20862
spec 5501 142 5502
spec 20863 339 20864
subst 20849 20852 20850 20860 20865
subst 20849 20850 20661 20851 20866
= 18824 6976
refl 17236
law 20869
subst 20868 720 10768 10793 20870
subst 20846 20847 20661 20867 20871
refl 17237
law 20873
subst 20845 17236 20661 20872 20874
subst 20792 20827 20793 20844 20875
subst 20792 20793 20662 20826 20876
refl 20789
law 20878
subst 20791 17237 20662 20877 20879
= 20528 18830
refl 20524
law 20882
subst 20881 8 13 13938 20883
subst 20660 20789 20663 20880 20884
subst 20660 20663 20563 20788 20885
refl 20525
law 20887
subst 20659 20524 20563 20886 20888
subst 20558 20564 20556 20658 20889
subst 20557 20525 20556 20890 20888
+ 20553 20669
+ 13119 142
+ 20566 20893
+ 17 20894
+ 20895 20672
= 20896 1
+ 5849 20552
+ 20549 20898
+ 1 20899
+ 5 20900
+ 4752 20894
+ 20565 20902
+ 5 20903
+ 17 20904
= 20905 1
+ 5 20899
+ 1 20907
+ 17 20903
+ 5 20909
= 20910 8
= 20909 1
+ 5 20898
+ 20549 20913
+ 17 20902
+ 20565 20915
= 20916 20584
+ 17 6969
+ 4752 25
= 20918 20919
all 11927
spec 34 5 2478
spec 20921 5849 20922
spec 20920 20552 20923
refl 20914
law 20925
subst 20917 20913 20554 20924 20926
+ 17 20584
+ 20565 25
= 20928 20929
spec 20921 20549 20922
spec 20930 20898 20931
subst 20912 20914 20555 20927 20932
refl 20908
law 20934
subst 20911 20907 20555 20933 20935
spec 20921 1 20922
spec 32 20899 20937
subst 20906 20908 20556 20936 20938
+ 20552 20669
+ 5 20940
+ 20894 20672
+ 17 20942
= 20943 25
= 20942 1
+ 5849 20551
+ 20549 20946
+ 1 20947
+ 20550 20948
+ 4752 20893
+ 20565 20950
+ 5 20951
+ 20566 20952
= 20953 1
+ 20550 20947
+ 1 20955
+ 20566 20951
+ 5 20957
= 20958 8
= 20957 1
+ 20550 20946
+ 20549 20961
+ 20566 20950
+ 20565 20963
= 20964 20584
+ 20566 6969
+ 20566 1
+ 4752 20967
= 20966 20968
+ 20603 1
+ 5 20970
= 20606 20971
all 20972
spec 34 20550 2478
spec 20973 5849 20974
spec 20969 20551 20975
refl 20962
law 20977
subst 20965 20961 20898 20976 20978
+ 20566 20584
+ 20565 20967
= 20980 20981
spec 20973 20549 20974
spec 20982 20946 20983
subst 20960 20962 20899 20979 20984
refl 20956
law 20986
subst 20959 20955 20899 20985 20987
+ 20566 8
+ 5 20967
= 20989 20990
spec 20973 1 20974
spec 20991 20947 20992
subst 20954 20956 20900 20988 20993
+ 20551 20669
+ 20550 20995
+ 20893 20672
+ 20566 20997
= 20998 20967
= 20997 1
+ 5849 127
+ 20549 21001
+ 1 21002
+ 11677 21003
+ 4752 142
+ 20565 21005
+ 5 21006
+ 13119 21007
= 21008 1
+ 11677 21002
+ 1 21010
+ 13119 21006
+ 5 21012
= 21013 8
= 21012 1
+ 11677 21001
+ 20549 21016
+ 13119 21005
+ 20565 21018
= 21019 20584
+ 13119 6969
+ 4752 20599
= 21021 21022
+ 13182 8
+ 13182 1
+ 5 21025
= 21024 21026
all 21027
spec 34 11677 2478
spec 21028 5849 21029
spec 21023 127 21030
refl 21017
law 21032
subst 21020 21016 20946 21031 21033
+ 13119 20584
+ 20565 20599
= 21035 21036
spec 21028 20549 21029
spec 21037 21001 21038
subst 21015 21017 20947 21034 21039
refl 21011
law 21041
subst 21014 21010 20947 21040 21042
+ 13119 8
+ 5 20599
= 21044 21045
spec 21028 1 21029
spec 21046 21002 21047
subst 21009 21011 20948 21043 21048
+ 127 20669
+ 11677 21050
+ 142 20672
+ 13119 21052
= 21053 20599
= 21052 1
+ 127 20668
+ 1 21056
+ 142 20671
+ 5 21058
= 21059 8
= 21058 1
+ 127 5849
+ 20549 21062
+ 142 4752
+ 20565 21064
= 21065 20584
spec 10855 5849 10856
refl 21063
law 21068
subst 21066 21062 21001 21067 21069
+ 142 20584
+ 20565 143
= 21071 21072
spec 11474 20549 11475
spec 21073 5849 21074
subst 21061 21063 21002 21070 21075
refl 21057
law 21077
subst 21060 21056 21002 21076 21078
spec 11474 1 11475
spec 6126 20668 21080
subst 21055 21057 21003 21079 21081
refl 21051
law 21083
subst 21054 21050 21003 21082 21084
+ 20893 1
+ 13119 143
= 21086 21087
+ 13182 5
+ 21089 1
= 21090 21024
all 21091
spec 23 11677 2478
spec 21092 127 21093
spec 21088 20669 21094
subst 21000 21051 21004 21085 21095
subst 21000 21004 20948 21049 21096
refl 20996
law 21098
subst 20999 20995 20948 21097 21099
+ 20894 1
+ 20566 21086
= 21101 21102
spec 20608 20551 20609
spec 21103 20669 21104
subst 20945 20996 20949 21100 21105
subst 20945 20949 20900 20994 21106
refl 20941
law 21108
subst 20944 20940 20900 21107 21109
+ 20895 1
+ 17 21101
= 21111 21112
spec 20619 20552 20620
spec 21113 20669 21114
subst 20897 20941 20901 21110 21115
subst 20897 20901 20556 20939 21116
+ 20553 19383
+ 20895 20541
= 21119 21111
= 20541 1
* 20662 1
* 20665 5
= 21123 1
* 20661 1
+ 55 21125
* 20664 5
+ 295 21127
= 21128 1
+ 1 21125
+ 5 21127
= 21131 8
= 21127 1
+ 8934 1442
* 8726 5
+ 21135 5724
= 21136 1
+ 20549 1442
+ 20565 5724
= 21139 20584
refl 21138
law 21141
subst 21140 1442 5849 6979 21142
= 21136 14209
= 21135 1
* 142 5849
* 339 4752
= 21147 1
* 8907 339
* 11677 1
* 5 1442
= 21150 21151
spec 85 142 9004
spec 21152 339 21153
* 1475 339
* 1440 671
= 21156 6976
refl 21155
law 21158
subst 21157 1475 8907 11776 21159
= 1 21156
spec 9099 1 9100
spec 8919 339 21162
subst 21161 21155 21146 21163 21159
subst 21148 21155 21149 21160 21164
subst 21148 21149 20549 21154 21165
* 339 5724
= 21167 1442
refl 8935
law 21169
subst 21168 1442 5849 6979 21170
* 8726 1
* 339 2609
= 21172 21173
spec 9099 339 9100
spec 21174 1 21175
subst 21145 8935 21146 21171 21176
subst 21145 21146 20549 21166 21177
refl 21134
law 21179
subst 21144 8934 20549 21178 21180
subst 21137 21138 20668 21143 21181
* 20664 1
+ 21172 2609
= 21183 21184
* 20818 1
* 20602 1
+ 21187 59
= 21186 21188
all 21189
spec 80 8660 2478
spec 21190 339 21191
spec 21185 1 21192
subst 21133 21134 20668 21182 21193
refl 21130
law 21195
subst 21132 21125 20668 21194 21196
+ 1 21127
= 21128 21198
spec 56 1 2478
refl 21126
law 21201
subst 21199 55 1 21200 21202
subst 21129 21130 20669 21197 21203
* 20665 1
+ 55 21183
= 21205 21206
spec 5501 20661 5502
spec 21207 1 21208
subst 21124 21126 20669 21204 21209
= 20541 64
subst 21211 17237 20662 20877 20544
subst 21121 21122 20669 21210 21212
refl 21118
law 21214
subst 21120 19383 20669 21213 21215
+ 1 20541
= 20547 21217
= 20538 1
= 20538 10185
= 20537 1
= 20537 70
refl 20531
law 21223
subst 21222 17237 20662 20877 21224
subst 21221 20695 20560 20740 21225
refl 20532
law 21227
subst 21220 20531 20560 21226 21228
subst 21219 20587 20553 20623 21229
+ 20532 19383
refl 21231
law 21232
subst 21218 20532 20553 21230 21233
subst 20548 21118 20892 21216 21234
subst 20548 20892 20556 21117 21235
subst 20548 20556 20525 20891 21236
subst 20540 19383 17 20546 21237
subst 20530 20532 671 20536 21238
mp 20526 20527 21239
intro 21240
mp 20523 2478 21241
intro 21242
gen 21243
mp 20518 2478 21244
intro 21245
dne 21246
mp 20515 2478 21247
intro 21248
gen 21249
mp 344 20510 21250
intro 21251
dne 21252
mp 638 20504 21253
intro 21254
intro 21255
intro 21256
gen 21257
gen 21258
gen 21259
gen 21260
gen 21261
mp 648 20497 21262
intro 21263
* 825 1865
+ 127 21265
= 21266 1
* 1 8616
* 127 127
* 17 21269
* 1 21270
+ 17 2010
+ 5 21272
+ 21271 21273
+ 8987 21274
+ 21268 21275
+ 64 21276
* 5 1865
+ 21278 127
* 21279 720
+ 21280 17
= 1 21281
= 21281 1
+ 21271 21272
+ 8987 21284
+ 21268 21285
+ 64 21286
+ 21287 5
* 5 2005
* 142 142
* 127 21290
* 5 21291
+ 127 8620
+ 21292 21293
+ 8886 21294
+ 21289 21295
+ 8828 21296
+ 21297 17
= 21298 1
+ 21286 5
+ 64 21300
+ 21296 17
+ 8828 21302
+ 8828 1
= 21303 21304
= 21302 1
+ 21285 5
+ 21268 21307
+ 21295 17
+ 21289 21309
+ 21289 1
= 21310 21311
= 21309 1
+ 21284 5
+ 8987 21314
+ 21294 17
+ 8886 21316
+ 8886 1
= 21317 21318
= 21316 1
+ 21272 5
+ 21271 21321
+ 21293 17
+ 21292 21323
+ 21292 1
= 21324 21325
= 21323 1
+ 5 2010
+ 17 21328
+ 127 25
+ 17 128
= 21330 21331
spec 6127 5 6128
spec 21332 2010 21333
+ 2010 5
+ 17 21335
+ 8620 17
+ 127 21337
= 21338 128
+ 8620 1
+ 1 8620
= 21340 21341
spec 15 2010 2478
spec 21342 5 21343
refl 21336
law 21345
subst 21339 21335 21328 21344 21346
+ 21293 1
+ 127 21340
= 21348 21349
spec 6148 2010 6149
spec 21350 5 21351
subst 21327 21336 21329 21347 21352
subst 21327 21329 21273 21334 21353
refl 21322
law 21355
subst 21326 21321 21273 21354 21356
+ 21294 1
+ 21292 21348
= 21358 21359
* 339 339
* 142 21361
* 17 21362
+ 21363 5
+ 21364 1
+ 21363 8
= 21365 21366
all 21367
spec 23 21271 2478
spec 21368 21272 21369
spec 21360 5 21370
subst 21320 21322 21274 21357 21371
refl 21315
law 21373
subst 21319 21314 21274 21372 21374
+ 21295 1
+ 8886 21358
= 21376 21377
* 17 8660
+ 21379 5
+ 21380 1
+ 21379 8
= 21381 21382
all 21383
spec 23 8987 2478
spec 21384 21284 21385
spec 21378 5 21386
subst 21313 21315 21275 21375 21387
refl 21308
law 21389
subst 21312 21307 21275 21388 21390
+ 21296 1
+ 21289 21376
= 21392 21393
* 17 8574
+ 21395 5
+ 21396 1
+ 21395 8
= 21397 21398
all 21399
spec 23 21268 2478
spec 21400 21285 21401
spec 21394 5 21402
subst 21306 21308 21276 21391 21403
refl 21301
law 21405
subst 21305 21300 21276 21404 21406
+ 21297 1
+ 8828 21392
= 21408 21409
+ 21335 1
+ 2010 8
= 21411 21412
all 21413
spec 23 64 2478
spec 21414 21286 21415
spec 21410 5 21416
subst 21299 21301 21277 21407 21417
= 21281 42
= 21280 1
+ 8987 17
+ 64 21421
* 21422 5477
+ 8886 127
+ 8828 21424
* 21425 10768
= 21426 1
+ 64 21268
+ 21428 21285
+ 8828 21289
+ 21430 1
+ 8828 21311
= 21431 21432
spec 21414 21268 21415
spec 21433 21285 21434
* 64 5477
* 21421 5477
+ 21436 21437
* 8828 10768
* 21424 10768
+ 21439 21440
= 21441 1
+ 21428 21437
+ 21430 21440
= 21444 21431
= 21440 1
+ 8987 21271
+ 21447 21272
+ 8886 21292
+ 21449 1
+ 8886 21325
= 21450 21451
spec 21384 21271 21385
spec 21452 21272 21453
* 8987 5477
* 17 5477
+ 21455 21456
* 8886 10768
* 127 10768
+ 21458 21459
= 21460 1
+ 21447 21456
+ 21449 21459
= 21463 21450
= 21459 1
+ 7560 2010
+ 7225 8620
= 21467 21341
refl 21466
law 21469
subst 21468 7560 17 7908 21470
* 127 246
+ 7225 473
= 21472 21473
* 142 8
+ 1473 1475
= 21475 21476
all 21477
spec 74 17 2478
spec 21478 51 21479
spec 21474 127 21480
subst 21465 21466 21272 21471 21481
refl 21462
law 21483
subst 21464 21456 21272 21482 21484
+ 1 21459
= 21460 21486
= 21458 1
* 8987 51
* 8987 127
+ 21489 21490
* 8886 51
* 8886 142
+ 21492 21493
= 21494 1
+ 8987 21490
+ 8886 21493
= 21497 21318
= 21493 1
* 2010 127
* 1 21500
* 8620 142
* 5 21502
= 21503 59
spec 9056 127 9057
refl 21501
law 21506
subst 21504 21500 21270 21505 21507
* 8886 1
* 5 9054
= 21509 21510
spec 85 2010 9004
spec 21511 127 21512
subst 21499 21501 21271 21508 21513
refl 21496
law 21515
subst 21498 21490 21271 21514 21516
+ 1 21493
= 21494 21518
spec 53 8987 2478
refl 21491
law 21521
subst 21519 21489 8987 21520 21522
subst 21495 21496 21447 21517 21523
* 8886 246
+ 21492 21509
= 21525 21526
* 21379 8
* 21379 5
* 21379 1
+ 21529 21530
= 21528 21531
all 21532
spec 74 8987 2478
spec 21533 51 21534
spec 21527 127 21535
subst 21488 21491 21447 21524 21536
refl 21457
law 21538
subst 21487 21455 21447 21537 21539
subst 21461 21462 21448 21485 21540
* 21424 1
+ 21509 473
= 21542 21543
* 21380 1
+ 21530 59
= 21545 21546
all 21547
spec 80 8987 2478
spec 21548 17 21549
spec 21544 5477 21550
subst 21446 21457 21448 21541 21551
subst 21446 21448 21285 21454 21552
refl 21443
law 21554
subst 21445 21437 21285 21553 21555
+ 1 21440
= 21441 21557
= 21439 1
* 64 51
* 64 127
+ 21560 21561
* 8828 51
* 8828 142
+ 21563 21564
= 21565 1
+ 64 21561
+ 8828 21564
= 21568 21304
* 8828 1
* 5 70
= 21570 21571
spec 85 5 9004
spec 21572 127 21573
refl 21567
law 21575
subst 21569 21561 21268 21574 21576
+ 1 21564
= 21565 21578
spec 53 64 2478
refl 21562
law 21581
subst 21579 21560 64 21580 21582
subst 21566 21567 21428 21577 21583
* 8828 246
+ 21563 21570
= 21585 21586
* 2010 8
* 2010 5
+ 21589 9026
= 21588 21590
all 21591
spec 74 64 2478
spec 21592 51 21593
spec 21587 127 21594
subst 21559 21562 21428 21584 21595
refl 21438
law 21597
subst 21558 21436 21428 21596 21598
subst 21442 21443 21429 21556 21599
* 21425 1
+ 21570 21542
= 21601 21602
* 21335 1
+ 9026 59
= 21604 21605
all 21606
spec 80 64 2478
spec 21607 21421 21608
spec 21603 5477 21609
subst 21427 21438 21429 21600 21610
subst 21427 21429 21287 21435 21611
* 21422 258
* 21425 720
= 21614 21601
refl 21613
law 21616
subst 21615 258 5477 11558 21617
* 1 720
= 21280 21619
= 21279 1
+ 64 8987
+ 21622 17
+ 8828 8886
+ 21624 1
+ 8828 21318
= 21625 21626
spec 21414 8987 21415
spec 21627 17 21628
= 21279 5511
= 21278 1
* 1 21328
* 5 25
+ 8828 59
= 21633 21634
spec 73 5 20758
spec 21635 2010 21636
= 21278 59
= 1865 1
= 1865 42
refl 617
law 21641
subst 21640 527 2010 8996 21642
subst 21639 21335 21328 21344 21643
refl 620
law 21645
subst 21638 617 21328 21644 21646
subst 21631 21632 21622 21637 21647
refl 621
law 21649
subst 21630 620 21622 21648 21650
subst 21621 21623 21422 21629 21651
refl 622
law 21653
subst 21620 621 21422 21652 21654
subst 21420 21613 21423 21618 21655
subst 21420 21423 21287 21612 21656
refl 623
law 21658
subst 21419 622 21287 21657 21659
subst 21283 21288 21277 21418 21660
subst 21282 623 21277 21661 21659
+ 21271 21328
+ 8987 21663
+ 21268 21664
+ 64 21665
+ 17 21666
+ 17 8620
+ 21292 21668
+ 8886 21669
+ 21289 21670
+ 8828 21671
+ 127 21672
= 21673 1
+ 17 21665
+ 64 21675
+ 127 21671
+ 8828 21677
= 21678 21304
= 21677 1
+ 17 21664
+ 21268 21681
+ 127 21670
+ 21289 21683
= 21684 21311
= 21683 1
+ 17 21663
+ 8987 21687
+ 127 21669
+ 8886 21689
= 21690 21318
= 21689 1
+ 21271 21329
+ 127 21668
+ 21292 21694
= 21695 21325
refl 21693
law 21697
subst 21696 21329 21273 21334 21698
+ 127 21325
+ 21292 128
= 21700 21701
spec 6127 21271 6128
spec 21702 21328 21703
subst 21692 21693 21274 21699 21704
refl 21688
law 21706
subst 21691 21687 21274 21705 21707
+ 127 21318
+ 8886 128
= 21709 21710
spec 6127 8987 6128
spec 21711 21663 21712
subst 21686 21688 21275 21708 21713
refl 21682
law 21715
subst 21685 21681 21275 21714 21716
+ 127 21311
+ 21289 128
= 21718 21719
spec 6127 21268 6128
spec 21720 21664 21721
subst 21680 21682 21276 21717 21722
refl 21676
law 21724
subst 21679 21675 21276 21723 21725
+ 127 21304
+ 8828 128
= 21727 21728
spec 6127 64 6128
spec 21729 21665 21730
subst 21674 21676 21277 21726 21731
= 21266 128
= 21265 1
+ 1 8522
+ 51 21735
* 21736 21328
+ 5 8617
+ 51 21738
* 21739 21668
= 21740 1
+ 21268 21447
+ 64 21742
+ 21328 21743
+ 21289 21449
+ 8828 21745
+ 21668 21746
= 21747 1
+ 21271 2010
+ 8987 21749
+ 21268 21750
+ 64 21751
+ 5 21752
+ 21292 8620
+ 8886 21754
+ 21289 21755
+ 8828 21756
+ 17 21757
= 21758 1
+ 5 21751
+ 64 21760
+ 17 21756
+ 8828 21762
= 21763 21304
= 21762 1
+ 5 21750
+ 21268 21766
+ 17 21755
+ 21289 21768
= 21769 21311
= 21768 1
+ 5 21749
+ 8987 21772
+ 17 21754
+ 8886 21774
= 21775 21318
+ 17 21325
+ 21292 25
= 21777 21778
spec 20921 21271 20922
spec 21779 2010 21780
refl 21773
law 21782
subst 21776 21772 21663 21781 21783
+ 17 21318
+ 8886 25
= 21785 21786
spec 20921 8987 20922
spec 21787 21749 21788
subst 21771 21773 21664 21784 21789
refl 21767
law 21791
subst 21770 21766 21664 21790 21792
+ 17 21311
+ 21289 25
= 21794 21795
spec 20921 21268 20922
spec 21796 21750 21797
subst 21765 21767 21665 21793 21798
refl 21761
law 21800
subst 21764 21760 21665 21799 21801
+ 17 21304
+ 8828 25
= 21803 21804
spec 20921 64 20922
spec 21805 21751 21806
subst 21759 21761 21666 21802 21807
+ 2010 21743
+ 5 21809
+ 8620 21746
+ 17 21811
= 21812 25
= 21811 1
+ 2010 21742
+ 64 21815
+ 8620 21745
+ 8828 21817
= 21818 21304
= 21817 1
+ 2010 21447
+ 21268 21821
+ 8620 21449
+ 21289 21823
= 21824 21311
= 21823 1
+ 2010 21271
+ 8987 21827
+ 8620 21292
+ 8886 21829
= 21830 21318
spec 21342 21271 21343
refl 21828
law 21833
subst 21831 21827 21749 21832 21834
+ 8620 21318
+ 8886 21340
= 21836 21837
+ 8660 8
+ 8660 1
+ 5 21840
= 21839 21841
all 21842
spec 34 2010 2478
spec 21843 8987 21844
spec 21838 21271 21845
subst 21826 21828 21750 21835 21846
refl 21822
law 21848
subst 21825 21821 21750 21847 21849
+ 8620 21311
+ 21289 21340
= 21851 21852
spec 21843 21268 21844
spec 21853 21447 21854
subst 21820 21822 21751 21850 21855
refl 21816
law 21857
subst 21819 21815 21751 21856 21858
+ 8620 21304
+ 8828 21340
= 21860 21861
spec 21843 64 21844
spec 21862 21742 21863
subst 21814 21816 21752 21859 21864
refl 21810
law 21866
subst 21813 21809 21752 21865 21867
+ 21668 1
+ 17 21340
= 21869 21870
spec 20619 2010 20620
spec 21871 21743 21872
subst 21748 21810 21753 21868 21873
subst 21748 21753 21666 21808 21874
* 51 21328
* 21735 21328
+ 21876 21877
* 51 21668
* 21738 21668
+ 21879 21880
= 21881 1
+ 21328 21877
+ 21668 21880
= 21884 21869
= 21880 1
+ 21268 21271
+ 21622 21887
+ 21289 21292
+ 21624 21889
= 21890 1
+ 8987 21887
+ 64 21892
+ 8886 21889
+ 8828 21894
= 21895 21304
+ 8886 21311
+ 21289 21318
= 21897 21898
+ 21379 1
+ 5 21900
= 21382 21901
all 21902
spec 34 8987 2478
spec 21903 21268 21904
spec 21899 21271 21905
refl 21893
law 21907
subst 21896 21892 21742 21906 21908
spec 21627 21887 21628
subst 21891 21893 21743 21909 21910
* 8522 21328
+ 21632 21912
* 5 21668
* 8617 21668
+ 21914 21915
= 21916 1
+ 21622 21912
+ 21624 21915
= 21919 21625
= 21915 1
* 8522 5
* 8522 2010
+ 21922 21923
* 8617 17
* 8617 8620
+ 21925 21926
= 21927 1
+ 21268 21923
+ 21289 21926
= 21930 21311
= 21926 1
* 127 2010
* 1 21933
* 142 8620
* 5 21935
= 21936 59
= 21935 1
* 527 127
* 1864 142
= 21940 8907
refl 21939
law 21942
subst 21941 527 2010 8996 21943
= 1 21940
* 142 473
= 8974 21946
spec 8920 17 8921
spec 21947 127 21948
subst 21945 21939 21933 21949 21943
subst 21938 21939 21500 21944 21950
subst 21938 21500 21270 21505 21951
refl 21934
law 21953
subst 21937 21933 21270 21952 21954
spec 9003 2010 9005
subst 21932 21934 21271 21955 21956
refl 21929
law 21958
subst 21931 21923 21271 21957 21959
+ 1 21926
= 21927 21961
= 21925 1
* 1 163
* 5 161
= 21965 59
refl 21964
law 21967
subst 21966 163 8616 8910 21968
spec 9003 5 9005
subst 21963 21964 21268 21969 21970
refl 21924
law 21972
subst 21962 21922 21268 21971 21973
subst 21928 21929 21887 21960 21974
* 8617 25
+ 21925 9001
= 21976 21977
* 2000 8
* 2000 5
* 2000 1
+ 21980 21981
= 21979 21982
all 21983
spec 74 8522 2478
spec 21984 5 21985
spec 21978 2010 21986
subst 21921 21924 21887 21975 21987
refl 21918
law 21989
subst 21920 21912 21887 21988 21990
+ 1 21915
= 21916 21992
refl 21913
law 21994
subst 21993 21632 21622 21637 21995
subst 21917 21918 21888 21991 21996
* 21738 1
+ 59 9001
= 21998 21999
spec 79 8522 20784
spec 22000 21328 22001
subst 21886 21913 21888 21997 22002
subst 21886 21888 21743 21911 22003
refl 21883
law 22005
subst 21885 21877 21743 22004 22006
+ 1 21880
= 21881 22008
= 21879 1
* 51 2010
+ 295 22011
* 51 8620
+ 15998 22013
= 22014 1
+ 5 22011
+ 17 22013
= 22017 25
spec 56 2010 2478
refl 22016
law 22020
subst 22018 22011 2010 22019 22021
+ 1 22013
= 22014 22023
spec 56 5 2478
refl 22012
law 22026
subst 22024 295 5 22025 22027
subst 22015 22016 21328 22022 22028
* 51 25
+ 15998 55
= 22030 22031
* 51 8
+ 295 55
= 22033 22034
all 22035
spec 74 51 2478
spec 22036 5 22037
spec 22032 2010 22038
subst 22010 22012 21328 22029 22039
refl 21878
law 22041
subst 22009 21876 21328 22040 22042
subst 21882 21883 21744 22007 22043
* 21739 1
+ 55 21998
= 22045 22046
spec 5501 21735 5502
spec 22047 21328 22048
subst 21741 21878 21744 22044 22049
subst 21741 21744 21666 21875 22050
* 21736 617
* 21739 1865
= 22053 22045
refl 22052
law 22055
subst 22054 617 21328 21644 22056
* 1 1865
= 21265 22058
= 825 1
+ 21735 51
+ 21738 51
= 22062 1
+ 51 8522
+ 1 22064
+ 5 246
= 22066 6184
spec 34 1 2478
spec 33 51 22068
spec 22067 8522 22069
+ 8522 51
+ 1 22071
+ 8617 51
+ 5 22073
= 22074 8
+ 8617 1
+ 1 8617
= 22076 22077
spec 15 8522 2478
spec 22078 51 22079
refl 22072
law 22081
subst 22075 22071 22064 22080 22082
+ 21738 1
+ 5 22076
= 22084 22085
spec 22 8522 20655
spec 22086 51 22087
subst 22063 22072 22065 22083 22088
subst 22063 22065 21736 22070 22089
s 21735
= 1 22062
+ 21735 0
s 22093
+ 21738 0
s 22095
= 22096 208
add0 21735
law 22098
refl 22094
law 22100
subst 22097 22093 21735 22099 22101
addS 21735 0
law 22103
subst 22063 22094 22091 22102 22104
refl 22061
law 22106
subst 22092 22061 22091 22105 22107
= 825 208
= 727 1
* 10768 5
= 22111 1
+ 295 1473
= 22113 1
+ 1 473
+ 5 1473
= 22116 8
refl 22115
law 22118
subst 22117 473 8522 9010 22119
+ 1 1473
= 22113 22121
refl 5495
law 22123
subst 22122 55 1 21200 22124
subst 22114 22115 21735 22120 22125
* 10768 1
+ 55 1475
= 22127 22128
spec 5501 127 5502
spec 22129 1 22130
subst 22112 5495 21735 22126 22131
= 727 64
refl 263
law 22134
subst 22133 258 5477 11558 22135
subst 22110 5494 21735 22132 22136
refl 616
law 22138
subst 22109 263 21735 22137 22139
subst 22060 22091 22061 22108 22140
subst 22060 22061 21736 22090 22141
refl 618
law 22143
subst 22059 616 21736 22142 22144
subst 21734 22052 21737 22057 22145
subst 21734 21737 21666 22051 22146
refl 619
law 22148
subst 21733 618 21666 22147 22149
subst 21267 21667 21277 21732 22150
subst 21267 21277 623 21662 22151
gen 22152
gen 22153
gen 22154
gen 22155
mp 628 21264 22156
intro 22157
imp 280 20105
all 22159
imp 22160 89
all 22161
imp 22162 89
imp 219 22163
all 22164
spec 22164 1 2478
spec 107 1 2478
mp 107 22166 22167
intro 22168
imp 262 20105
all 22170
imp 22171 89
all 22172
imp 22173 89
imp 557 22174
imp 22164 22175
all 22176
= 7 0
imp 22178 89
all 22179
imp 22180 89
imp 22181 606
all 22182
imp 22183 89
all 22184
imp 22185 89
imp 112 22186
ind 22164
s 10079
* 22189 1
* 427 0
s 22191
= 22190 22192
imp 22193 89
all 22194
imp 22195 89
imp 22181 22196
all 22197
spec 22184 0 2478
spec 196 1 2478
imp 112 201
imp 18703 22201
spec 9254 0 9255
spec 22202 1 22203
mp 22181 22204 2478
mp 112 22205 8279
mp 195 22200 22206
intro 22207
dne 22208
intro 22209
gen 22210
mp 22198 22199 22211
intro 22212
intro 22213
mp 22187 22188 22214
spec 19342 5 19343
mp 117 22216 19345
mp 557 22217 2478
mp 219 2478 22218
* 18825 17
s 22220
= 20115 22221
imp 22222 89
all 22223
imp 22224 89
imp 9239 22225
all 22226
imp 22227 89
all 22228
imp 22229 89
* 562 5
= 22231 20308
imp 22232 89
all 22233
imp 22234 89
imp 22235 89
all 22236
* 673 5
= 22238 20319
imp 22239 89
all 22240
imp 22241 89
imp 22242 89
all 22243
imp 22244 89
imp 1832 22245
imp 20255 22246
imp 18823 22247
imp 9297 22248
imp 10070 2366
imp 250 22250
all 22251
* 844 5
s 20344
= 22253 22254
imp 22255 89
all 22256
imp 22257 89
imp 22258 89
all 22259
imp 22260 89
imp 557 22261
imp 9226 22262
imp 22252 22263
imp 2548 22264
all 22265
imp 542 2727
imp 250 22267
all 22268
* 877 5
* 16544 1
s 22271
= 22270 22272
imp 22273 89
all 22274
imp 22275 89
imp 22276 89
all 22277
imp 22278 89
imp 557 22279
imp 553 22280
imp 22269 22281
imp 9342 22282
all 22283
all 22284
spec 578 127 2478
spec 22285 17 22286
spec 22266 17 22287
spec 22249 5 22288
mp 538 22289 2478
mp 549 22290 2478
spec 107 17 2478
mp 9133 22291 22292
mp 899 22293 2478
= 7 722
imp 22295 89
all 22296
imp 22297 89
* 20437 17
s 22299
= 20465 22300
imp 22301 89
all 22302
imp 22303 89
imp 22298 22304
all 22305
imp 22306 89
all 22307
imp 22308 89
= 7 1187
imp 22310 89
all 22311
imp 22312 89
* 19093 1
* 19124 17
s 22315
= 22314 22316
imp 22317 89
all 22318
imp 22319 89
imp 22313 22320
all 22321
imp 22322 89
all 22323
imp 22324 89
* 142 22300
+ 22326 17
* 20437 22327
s 22328
= 20465 22329
imp 22330 89
all 22331
imp 22332 89
imp 22298 22333
all 22334
* 17 20308
+ 22336 1
spec 22323 22337 2478
* 877 1
= 22339 5
imp 22340 89
all 22341
imp 22342 89
s 20541
* 20164 22344
* 127 22344
+ 22346 5
* 18825 22347
s 22348
= 1 22329
* 20437 1
s 22351
* 142 22352
+ 22353 1
* 20437 22354
s 22355
* 20439 22352
= 22356 22357
* 19124 1
s 22359
* 5 22360
+ 22361 1
* 19124 22362
s 22363
* 19124 5
s 22365
* 22366 22360
= 22364 22367
all 22368
spec 589 18825 2478
spec 22369 127 22370
spec 22358 5 22371
refl 22349
law 22373
subst 22350 22349 22345 22372 22374
imp 9468 89
* 20439 22300
= 20465 22377
imp 22378 89
all 22379
imp 22380 89
* 19124 339
s 22382
= 22339 22383
imp 22384 89
all 22385
imp 22386 89
* 22383 5
= 22339 22388
imp 22389 89
all 22390
imp 22391 89
imp 22387 22392
= 20389 17
imp 22394 89
all 22395
imp 22396 89
= 20389 69
imp 22398 89
all 22399
imp 22400 89
imp 22397 22401
all 22402
* 208 671
s 22404
spec 484 22405 2478
spec 22403 20164 22406
spec 22393 22344 22407
= 22314 22383
imp 22409 89
all 22410
imp 22411 89
imp 9606 22412
spec 22413 1 2478
spec 224 142 20060
spec 486 142 9240
mp 22298 22416 2478
mp 18256 22415 22417
mp 22376 22418 2478
mp 1873 22414 22419
mp 20469 22408 22420
mp 22381 2478 22421
intro 22422
* 19124 127
s 22424
* 22383 22425
= 22314 22426
imp 22427 89
all 22428
imp 22429 89
subst 7474 1 142 2478 7478
* 1187 849
s 22432
* 22433 1
= 22434 5
imp 22435 89
all 22436
imp 22437 89
* 22344 20164
= 1 22377
* 20439 1
* 1 20439
= 22441 22442
spec 66 20164 2478
spec 22443 22344 22444
refl 22345
law 22446
subst 22440 22345 22439 22445 22447
* 16496 1
= 22449 22300
imp 22450 89
all 22451
imp 22452 89
= 22434 22425
imp 22454 89
all 22455
imp 22456 89
* 22425 5
= 22434 22458
imp 22459 89
all 22460
imp 22461 89
imp 22457 22462
* 917 882
s 22464
* 22465 1
= 22466 17
imp 22467 89
all 22468
imp 22469 89
= 22466 69
imp 22471 89
all 22472
imp 22473 89
imp 22470 22474
all 22475
spec 484 16444 2478
spec 22476 22344 22477
spec 22463 20164 22478
* 16444 17
= 22480 22344
spec 22451 17 2478
mp 22481 22482 2478
intro 22483
mp 22453 22479 22484
subst 22438 22439 22345 22448 22485
subst 22430 142 1 22431 22486
mp 22381 2478 22487
intro 22488
mp 22376 22423 22489
intro 22490
dne 22491
subst 22343 22345 22349 22375 22492
intro 22493
gen 22494
mp 22335 22338 22495
intro 22496
mp 22325 2478 22497
intro 22498
gen 22499
mp 22234 2478 22500
intro 22501
dne 22502
mp 22309 2478 22503
intro 22504
gen 22505
mp 22237 22294 22506
intro 22507
dne 22508
mp 22230 2478 22509
intro 22510
gen 22511
mp 22162 22219 22512
intro 22513
dne 22514
intro 22515
intro 22516
gen 22517
mp 22177 22215 22518
mp 22165 22169 22519
intro 22520
intro 22521
gen 22522
gen 22523
mp 615 22158 22524
intro 22525
s 163
* 17 22527
+ 22528 5
* 127 22529
s 22530
= 22531 1
* 17 17
* 5 22533
* 1 22534
+ 8519 8828
+ 22535 22536
+ 51 22537
s 527
* 22539 22527
= 1 22540
= 22540 1
+ 51 8828
+ 51 8519
* 22543 22544
+ 51 2010
+ 51 8616
* 22546 22547
= 22548 1
+ 22535 8828
+ 22544 22550
* 5 21270
+ 22552 2010
+ 22547 22553
= 22554 1
+ 8519 22550
+ 51 22556
+ 8616 22553
+ 51 22558
= 22559 246
+ 22552 1
+ 8616 22561
+ 8616 1
+ 22552 22563
= 22562 22564
+ 2005 8
+ 2005 1
+ 5 22567
= 22566 22568
all 22569
spec 34 8519 2478
spec 22570 22535 22571
spec 22565 8828 22572
refl 22557
law 22574
subst 22560 22556 22537 22573 22575
+ 22547 1
+ 51 22563
= 22577 22578
spec 6186 8519 6187
spec 22579 22550 22580
subst 22555 22557 22538 22576 22581
* 51 22544
* 8828 22544
+ 22583 22584
* 51 22547
* 2010 22547
+ 22586 22587
= 22588 1
+ 22544 22584
+ 22547 22587
= 22591 22577
= 22587 1
+ 8828 22535
+ 2010 1
+ 1 2010
= 22595 22596
spec 15 8828 2478
spec 22597 22535 22598
* 8828 8519
+ 21563 22600
* 2010 51
* 2010 8616
+ 22602 22603
= 22604 1
+ 8828 22600
+ 2010 22603
= 22607 22595
= 22603 1
* 1 22533
* 5 22610
* 5 21269
* 17 22612
= 22613 1
* 64 22533
spec 21572 22533 21573
* 59 22533
* 69 21269
* 1 21269
= 22618 22619
= 70 8519
spec 66 5 2478
spec 22621 1 22622
refl 22617
law 22624
subst 22620 59 64 22623 22625
= 1 22618
spec 8901 1 8902
spec 84 22533 22628
subst 22627 22617 22611 22629 22625
subst 22614 22617 22615 22626 22630
subst 22614 22615 22535 22616 22631
* 17 8519
* 5 22633
* 127 8616
* 17 22635
= 22636 70
= 22635 1
* 8519 17
spec 9033 17 9034
* 70 17
* 163 127
= 22642 8522
refl 22641
law 22644
subst 22643 70 8519 8525 22645
= 1 22642
spec 8900 17 9044
subst 22647 22641 22633 22648 22645
subst 22638 22641 22639 22646 22649
subst 22638 22639 22610 22640 22650
refl 22634
law 22652
subst 22637 22633 22610 22651 22653
spec 13255 8519 13256
subst 22609 22634 22611 22654 22655
subst 22609 22611 22535 22632 22656
refl 22606
law 22658
subst 22608 22600 22535 22657 22659
+ 1 22603
= 22604 22661
spec 53 8828 2478
refl 22601
law 22664
subst 22662 21563 8828 22663 22665
subst 22605 22606 22594 22660 22666
* 2010 246
+ 22602 9026
= 22668 22669
* 8620 8
+ 8888 9054
= 22671 22672
all 22673
spec 74 8828 2478
spec 22674 51 22675
spec 22670 8519 22676
subst 22593 22601 22594 22667 22677
subst 22593 22594 22550 22599 22678
refl 22590
law 22680
subst 22592 22584 22550 22679 22681
+ 1 22587
= 22588 22683
= 22586 1
* 51 51
* 51 8519
+ 22686 22687
* 51 8616
+ 22686 22689
= 22690 1
+ 51 22687
+ 51 22689
= 22693 246
spec 56 8519 2478
refl 22692
law 22696
subst 22694 22687 8519 22695 22697
+ 1 22689
= 22690 22699
spec 56 51 2478
refl 22688
law 22702
subst 22700 22686 51 22701 22703
subst 22691 22692 22544 22698 22704
* 51 246
+ 22686 55
= 22706 22707
spec 22036 51 22037
spec 22708 8519 22709
subst 22685 22688 22544 22705 22710
refl 22585
law 22712
subst 22684 22583 22544 22711 22713
subst 22589 22590 22551 22682 22714
* 22546 1
+ 55 9026
= 22716 22717
spec 5501 8828 5502
spec 22718 22544 22719
subst 22549 22585 22551 22715 22720
subst 22549 22551 22538 22582 22721
* 22543 580
* 22546 22527
= 22724 22716
= 22527 1
+ 8519 51
+ 1 8616
= 22563 22728
spec 15 8519 2478
spec 22729 51 22730
s 8519
+ 8616 51
= 1 22733
= 22733 1
+ 8519 0
s 22736
+ 8616 0
s 22738
= 22739 208
add0 8519
law 22741
refl 22737
law 22743
subst 22740 22736 8519 22742 22744
addS 8519 0
law 22746
subst 22735 22737 22732 22745 22747
refl 22727
law 22749
subst 22734 22727 22732 22748 22750
= 22527 208
refl 580
law 22753
subst 22752 70 8519 8525 22754
subst 22726 22732 22727 22751 22755
subst 22726 22727 22544 22731 22756
refl 22723
law 22758
subst 22725 580 22544 22757 22759
* 1 22527
= 22540 22761
= 22539 1
+ 8828 51
spec 22597 51 22598
s 8828
+ 2010 51
= 1 22767
= 22767 1
+ 8828 0
s 22770
+ 2010 0
s 22772
= 22773 208
add0 8828
law 22775
refl 22771
law 22777
subst 22774 22770 8828 22776 22778
addS 8828 0
law 22780
subst 22769 22771 22766 22779 22781
refl 22764
law 22783
subst 22768 22764 22766 22782 22784
= 22539 208
refl 585
law 22787
subst 22786 69 8828 13261 22788
subst 22763 22766 22764 22785 22789
subst 22763 22764 22543 22765 22790
refl 586
law 22792
subst 22762 585 22543 22791 22793
subst 22542 22723 22545 22760 22794
subst 22542 22545 22538 22722 22795
subst 22541 586 22538 22796 22793
+ 22537 51
+ 8616 2010
+ 22552 22799
+ 22800 51
= 22801 1
+ 51 22536
+ 22535 22803
+ 22552 246
+ 51 22561
= 22805 22806
* 17 21291
+ 22808 8
+ 22808 1
+ 5 22810
= 22809 22811
all 22812
spec 34 22535 2478
spec 22813 51 22814
spec 22807 22536 22815
+ 22536 51
+ 22535 22817
+ 22799 51
+ 22552 22819
= 22820 22561
= 22819 1
+ 8519 22543
+ 8616 246
= 22824 22578
spec 22570 51 22571
spec 22825 8828 22826
+ 8519 22764
+ 8616 22767
= 22829 22563
refl 22828
law 22831
subst 22830 22764 22543 22765 22832
+ 22799 1
+ 8616 22595
= 22834 22835
+ 2005 5
+ 22837 1
= 22838 22566
all 22839
spec 23 8519 2478
spec 22840 8828 22841
spec 22836 51 22842
subst 22822 22828 22823 22833 22843
subst 22822 22823 22803 22827 22844
refl 22818
law 22846
subst 22821 22817 22803 22845 22847
+ 22800 1
+ 22552 22834
= 22849 22850
+ 22808 5
+ 22852 1
= 22853 22809
all 22854
spec 23 22535 2478
spec 22855 22536 22856
spec 22851 51 22857
subst 22802 22818 22804 22848 22858
subst 22802 22804 22538 22816 22859
s 22537
= 1 22801
+ 22537 0
s 22863
+ 22800 0
s 22865
= 22866 208
add0 22537
law 22868
refl 22864
law 22870
subst 22867 22863 22537 22869 22871
addS 22537 0
law 22873
subst 22802 22864 22861 22872 22874
refl 22798
law 22876
subst 22862 22798 22861 22875 22877
= 22531 208
= 22530 1
* 1 8828
+ 22881 5
+ 1 22882
* 17 22883
* 5 2010
+ 22885 17
+ 5 22886
* 127 22887
= 22888 1
* 17 22882
+ 70 22890
* 127 22886
+ 163 22892
= 22893 1
+ 8519 22890
+ 8616 22892
= 22896 22563
= 22892 1
* 17 22881
+ 22899 69
* 127 22885
+ 22901 527
= 22902 1
+ 22535 69
+ 22552 527
= 22905 22561
refl 22904
law 22907
subst 22906 69 8828 13261 22908
+ 1 527
= 22902 22910
= 22901 1
* 17 8828
* 1 22913
* 5 21933
= 22915 59
= 21933 1
* 8828 17
spec 13255 17 13256
* 69 17
= 21939 8522
refl 22920
law 22922
subst 22921 69 8828 13261 22923
= 1 21939
spec 13266 17 13267
subst 22925 22920 22913 22926 22923
subst 22917 22920 22918 22924 22927
subst 22917 22918 22534 22919 22928
refl 22914
law 22930
subst 22916 22913 22534 22929 22931
* 8519 8828
spec 9033 8828 9034
* 70 8828
* 163 2010
= 22936 8987
refl 22935
law 22938
subst 22937 70 8519 8525 22939
= 1 22936
spec 8900 8828 9044
subst 22941 22935 22899 22942 22939
subst 22912 22935 22933 22940 22943
subst 22912 22933 22914 22934 22944
subst 22912 22914 22535 22932 22945
refl 22900
law 22947
subst 22911 22899 22535 22946 22948
subst 22903 22904 22550 22909 22949
+ 22885 1
* 127 22951
+ 22901 473
= 22952 22953
spec 21478 22881 21479
spec 22954 5 22955
subst 22898 22900 22550 22950 22956
refl 22895
law 22958
subst 22897 22890 22550 22957 22959
+ 1 22892
= 22893 22961
refl 22891
law 22963
subst 22962 70 8519 8525 22964
subst 22894 22895 22556 22960 22965
spec 21478 1 21479
spec 20720 22882 22967
subst 22889 22891 22556 22966 22968
subst 22889 22556 22537 22573 22969
= 22530 473
= 22529 1
+ 22882 1
+ 22886 5
= 22974 1
+ 22881 13
+ 22885 8
+ 5 22951
= 22977 22978
* 17 8620
+ 22980 8
+ 22980 1
+ 5 22982
= 22981 22983
all 22984
spec 34 22881 2478
spec 22985 1 22986
spec 22979 5 22987
+ 22881 8
+ 22885 18
= 22990 22951
refl 22989
law 22992
subst 22991 8 13 13938 22993
+ 22886 1
+ 22885 25
= 22995 22996
+ 22980 5
+ 22998 1
= 22999 22981
all 23000
spec 23 22881 2478
spec 23001 5 23002
spec 22997 1 23003
subst 22975 22989 22976 22994 23004
subst 22975 22976 22883 22988 23005
= 22529 13
= 22528 1
* 5 22544
* 17 22547
= 23010 1
+ 5 22881
spec 9678 22881 9679
* 5 8519
+ 20705 23014
* 17 8616
+ 7560 23016
= 23017 1
+ 5 23014
+ 17 23016
= 23020 25
= 23016 1
* 64 17
spec 21572 17 21573
* 59 17
* 69 127
= 23026 8522
refl 23025
law 23028
subst 23027 59 64 22623 23029
= 1 23026
spec 84 17 22628
subst 23031 23025 23014 23032 23029
subst 23022 23025 23023 23030 23033
subst 23022 23023 22881 23024 23034
refl 23019
law 23036
subst 23021 23014 22881 23035 23037
+ 1 23016
= 23017 23039
refl 23015
law 23041
subst 23040 20705 5 20730 23042
subst 23018 23019 23012 23038 23043
spec 20737 8519 20738
subst 23011 23015 23012 23044 23045
subst 23011 23012 22882 23013 23046
= 22528 70
refl 581
law 23049
subst 23048 580 22544 22757 23050
subst 23008 23009 22882 23047 23051
refl 582
law 23053
subst 23007 581 22882 23052 23054
subst 22972 22973 22883 23006 23055
refl 583
law 23057
subst 22971 582 22883 23056 23058
subst 22880 22884 22537 22970 23059
refl 584
law 23061
subst 22879 583 22537 23060 23062
subst 22532 22861 22798 22878 23063
subst 22532 22798 22538 22860 23064
subst 22532 22538 586 22797 23065
gen 23066
gen 23067
gen 23068
mp 590 22526 23069
intro 23070
* 15102 5
* 16444 1
s 23073
= 23072 23074
imp 23075 89
all 23076
imp 23077 89
imp 23078 89
all 23079
imp 23080 89
= 58 339
imp 23082 89
all 23083
spec 18822 208 2478
spec 256 1 2478
mp 256 23085 23086
= 128 142
imp 23088 89
all 23089
imp 23090 89
spec 9247 127 9256
+ 208 5
= 23093 17
spec 278 5 2478
+ 6 17
= 23096 1
+ 51 13
+ 183 5
= 1 23099
= 23099 1
+ 5475 5
= 23102 1
+ 51 18
= 23104 246
refl 6184
law 23106
subst 23105 8 13 13938 23107
+ 5475 1
+ 51 25
= 23109 23110
spec 6186 5 6187
spec 23111 1 23112
subst 23103 6184 23098 23108 23113
= 23099 13
= 183 1
+ 5 51
spec 9678 51 9679
= 1 5510
= 5510 1
s 7572
= 5519 208
refl 23121
law 23123
subst 23122 7572 5 7574 23124
addS 5 0
law 23126
subst 23120 23121 6 23125 23127
refl 23117
law 23129
subst 23119 23117 6 23128 23130
subst 23116 23117 5497 23118 23131
refl 7
law 23133
subst 23115 6 5497 23132 23134
subst 23101 6183 23098 23114 23135
subst 23100 7 23098 23136 23134
+ 246 5
spec 6186 1 6187
spec 6185 5 23139
= 23096 42
= 6 1
+ 1 51
spec 15 1 2478
spec 14 51 23144
= 1 23117
= 23117 1
+ 1 0
s 23148
= 23121 208
add0 1
law 23151
refl 23149
law 23153
subst 23150 23148 1 23152 23154
addS 1 0
law 23156
subst 23147 23149 208 23155 23157
refl 23143
law 23159
subst 23146 23143 208 23158 23160
subst 23142 23143 246 23145 23161
refl 23093
law 23163
subst 23141 208 246 23162 23164
subst 23097 23138 23098 23140 23165
subst 23097 23098 7 23137 23166
subst 23097 7 17 2478 23167
mp 23094 23095 23168
intro 23169
mp 280 23092 23170
mp 23091 23171 2478
mp 1832 23087 23172
* 15185 5
s 22449
= 23174 23175
imp 23176 89
all 23177
imp 23178 89
imp 23179 89
all 23180
imp 23181 89
* 15102 1
* 15101 15101
* 15101 23184
s 23185
= 23183 23186
imp 23187 89
all 23188
= 246 15101
imp 23190 89
all 23191
imp 23192 89
spec 525 558 2478
= 246 727
imp 23195 89
all 23196
imp 23197 89
imp 250 23198
imp 10013 23199
spec 471 183 2478
spec 23200 339 23201
mp 10009 23202 20286
mp 2548 23203 2478
mp 23193 23194 23204
* 15240 5
s 22434
= 23206 23207
imp 23208 89
all 23209
imp 23210 89
imp 23211 89
all 23212
imp 23213 89
* 720 17
* 720 15184
* 23215 23216
+ 23217 5
* 15185 23218
= 23219 23175
imp 23220 89
all 23221
imp 23222 89
* 258 15101
* 4082 23224
+ 23225 1
spec 23212 23226 2478
* 15102 23226
* 16444 23225
s 23229
= 23228 23230
spec 23221 23225 2478
= 23219 1
* 15102 23225
+ 23234 23183
* 15185 23217
+ 23236 23174
= 23237 1
+ 23234 23186
* 15184 15184
* 15184 23240
s 23241
+ 23236 23242
= 23243 1
* 672 23225
s 23245
+ 23234 23246
* 17033 23217
s 23248
+ 23236 23249
= 23250 1
+ 15102 672
* 23252 23225
s 23253
+ 15185 17033
* 23255 23217
s 23256
* 1 23217
s 23258
= 23257 23259
= 1 16496
= 16496 1
+ 258 183
* 23263 671
s 23264
+ 720 258
* 23266 678
s 23267
= 23268 1
+ 15101 672
s 23270
= 1 23255
+ 15185 1
+ 15184 1
s 23274
= 23273 23275
spec 11 15101 2478
spec 23276 672 23277
refl 23252
law 23279
subst 23272 23252 23271 23278 23280
= 23268 208
* 23266 1
+ 730 263
= 23283 23284
+ 722 5
* 23286 1
+ 19548 59
= 23287 23288
all 23289
spec 80 258 2478
spec 23290 183 23291
spec 23285 671 23292
refl 23265
law 23294
subst 23282 23264 23270 23293 23295
subst 23269 23271 23252 23281 23296
s 6953
= 16496 23298
+ 258 17
s 23300
= 1 23266
addS 258 17
law 23303
refl 23263
law 23305
subst 23302 23263 23301 23304 23306
= 722 208
+ 720 127
= 1 23309
refl 23300
law 23311
subst 23310 23300 142 2478 23312
refl 720
law 23314
subst 23308 142 23300 23313 23315
subst 10767 23301 23263 23307 23316
refl 16444
law 23318
subst 23299 720 23263 23317 23319
subst 23262 23265 23252 23297 23320
subst 23261 16444 23252 23321 23319
refl 23254
law 23323
subst 23260 23252 16444 23322 23324
+ 23234 23245
s 23326
+ 23236 23248
s 23328
= 23329 208
= 1 23256
* 23255 1
* 15185 1
* 17033 1
+ 23333 23334
= 23332 23335
+ 15240 5
* 23337 1
* 15240 1
+ 23339 59
= 23338 23340
all 23341
spec 80 15102 2478
spec 23342 672 23343
spec 23336 23225 23344
refl 23253
law 23346
subst 23331 23253 23326 23345 23347
refl 23327
law 23349
subst 23330 23326 23253 23348 23350
addS 23234 23245
law 23352
subst 23251 23327 23254 23351 23353
subst 23251 23254 23230 23325 23354
+ 23236 208
= 23243 23356
= 1 23248
= 23248 1
* 183 4082
* 671 23224
* 23360 23361
* 678 23216
* 1 23363
= 23364 23241
* 258 23215
= 1 23366
= 23366 1
* 258 10091
* 258 17
* 720 23370
= 23371 730
refl 23369
law 23373
subst 23372 10091 671 2478 23374
+ 22885 8616
+ 8828 23376
+ 5 23377
= 1 23371
= 23371 1
+ 5 8828
* 5477 23381
* 10768 21272
= 23383 1
+ 23381 23376
+ 21272 1
+ 17 22595
= 23386 23387
spec 20619 8828 20620
spec 23388 23376 23389
* 51 23381
* 127 23381
+ 23391 23392
* 51 21272
* 142 21272
+ 23394 23395
= 23396 1
+ 23381 23392
+ 21272 23395
= 23399 23386
= 23395 1
+ 8616 22885
+ 1 2005
= 22567 23403
spec 15 8616 2478
spec 23404 22885 23405
* 127 8828
+ 163 23407
* 142 2010
+ 161 23409
= 23410 1
+ 8616 23407
+ 2005 23409
= 23413 22567
= 23409 1
* 5 527
* 17 1864
= 23417 70
refl 23416
law 23419
subst 23418 527 2010 8996 23420
* 8616 17
spec 8897 17 8903
* 163 17
* 161 127
= 23425 8522
refl 23424
law 23427
subst 23426 163 8616 8910 23428
= 1 23425
spec 8916 17 8922
subst 23430 23424 23407 23431 23428
subst 23415 23424 23422 23429 23432
subst 23415 23422 23416 23423 23433
subst 23415 23416 22885 23421 23434
refl 23412
law 23436
subst 23414 23407 22885 23435 23437
+ 1 23409
= 23410 23439
refl 23408
law 23441
subst 23440 163 8616 8910 23442
subst 23411 23412 23402 23438 23443
* 142 25
+ 161 1475
= 23445 23446
all 11783
spec 74 127 2478
spec 23448 5 23449
spec 23447 8828 23450
subst 23401 23408 23402 23444 23451
subst 23401 23402 23376 23406 23452
refl 23398
law 23454
subst 23400 23392 23376 23453 23455
+ 1 23395
= 23396 23457
= 23394 1
* 51 8828
+ 295 23460
+ 15998 22011
= 23462 1
+ 5 23460
+ 17 22011
= 23465 25
spec 56 8828 2478
refl 23464
law 23468
subst 23466 23460 8828 23467 23469
+ 1 22011
= 23462 23471
refl 23461
law 23473
subst 23472 295 5 22025 23474
subst 23463 23464 23381 23470 23475
spec 22032 8828 22038
subst 23459 23461 23381 23476 23477
refl 23393
law 23479
subst 23458 23391 23381 23478 23480
subst 23397 23398 23385 23456 23481
spec 22129 23381 22130
subst 23384 23393 23385 23482 23483
subst 23384 23385 23378 23390 23484
* 5477 10091
* 10768 23370
= 23487 22127
= 23370 1
* 5475 5
* 5477 17
= 23491 1
+ 295 69
+ 15998 527
= 23494 1
+ 5 69
+ 17 527
= 23497 25
refl 23496
law 23499
subst 23498 69 8828 13261 23500
= 23494 22910
refl 23493
law 23503
subst 23502 295 5 22025 23504
subst 23495 23496 23381 23501 23505
spec 5496 5 5503
subst 23492 23493 23381 23506 23507
= 23370 8519
refl 10091
law 23510
subst 23509 183 5475 5534 23511
subst 23489 23490 23381 23508 23512
refl 23486
law 23514
subst 23488 10091 23381 23513 23515
* 1 23370
= 23371 23517
subst 23518 258 5477 11558 23374
subst 23380 23486 23382 23516 23519
subst 23380 23382 23378 23485 23520
subst 23379 23369 23378 23521 23374
+ 5 8616
* 5475 23523
+ 17 2005
* 5477 23525
= 23526 1
+ 8828 22885
+ 23523 23528
+ 2010 22980
+ 23525 23530
= 23531 1
+ 8616 23528
+ 5 23533
+ 2005 23530
+ 17 23535
= 23536 25
= 23535 1
+ 8828 23402
+ 2005 22980
+ 2010 23540
= 23541 22595
refl 23539
law 23543
subst 23542 23402 23376 23406 23544
+ 2005 22595
+ 2010 22567
= 23546 23547
+ 8574 8
+ 5 11701
= 23549 23550
all 23551
spec 34 8616 2478
spec 23552 8828 23553
spec 23548 22885 23554
subst 23538 23539 23377 23545 23555
refl 23534
law 23557
subst 23537 23533 23377 23556 23558
+ 23525 1
+ 17 22567
= 23560 23561
spec 20619 8616 20620
spec 23562 23528 23563
subst 23532 23534 23378 23559 23564
* 51 23523
* 17 23523
+ 23566 23567
* 51 23525
* 127 23525
+ 23569 23570
= 23571 1
+ 23523 23567
+ 23525 23570
= 23574 23560
= 23570 1
+ 69 23016
* 127 2005
+ 527 23578
= 23579 1
+ 8828 23016
+ 2010 23578
= 23582 22595
= 23578 1
* 8828 127
spec 13255 127 13256
* 527 142
= 23587 8907
refl 23026
law 23589
subst 23588 69 8828 13261 23590
= 1 23587
spec 13266 127 13267
subst 23592 23026 23016 23593 23590
subst 23584 23026 23585 23591 23594
subst 23584 23585 22885 23586 23595
refl 23581
law 23597
subst 23583 23016 22885 23596 23598
+ 1 23578
= 23579 23600
refl 23577
law 23602
subst 23601 69 8828 13261 23603
subst 23580 23581 23528 23599 23604
* 127 25
+ 527 473
= 23606 23607
spec 21478 5 21479
spec 23608 8616 23609
subst 23576 23577 23528 23605 23610
refl 23573
law 23612
subst 23575 23567 23528 23611 23613
+ 1 23570
= 23571 23615
= 23569 1
+ 295 22689
* 51 2005
+ 15998 23619
= 23620 1
+ 5 22689
+ 17 23619
= 23623 25
spec 56 8616 2478
refl 23622
law 23626
subst 23624 22689 8616 23625 23627
+ 1 23619
= 23620 23629
refl 23618
law 23631
subst 23630 295 5 22025 23632
subst 23621 23622 23523 23628 23633
spec 22032 8616 22038
subst 23617 23618 23523 23634 23635
refl 23568
law 23637
subst 23616 23566 23523 23636 23638
subst 23572 23573 23529 23614 23639
spec 5496 23523 5503
subst 23527 23568 23529 23640 23641
subst 23527 23529 23378 23565 23642
* 5475 4082
* 5477 23215
= 23645 5494
= 23215 1
* 5477 5
* 10768 17
= 23649 1
+ 295 163
+ 15998 161
= 23652 1
+ 5 163
+ 17 161
= 23655 25
refl 23654
law 23657
subst 23656 163 8616 8910 23658
+ 1 161
= 23652 23660
refl 23651
law 23662
subst 23661 295 5 22025 23663
subst 23653 23654 23523 23659 23664
spec 22129 5 22130
subst 23650 23651 23523 23665 23666
= 23215 8519
refl 4082
law 23669
subst 23668 258 5477 11558 23670
subst 23647 23648 23523 23667 23671
refl 23644
law 23673
subst 23646 4082 23523 23672 23674
* 1 23215
= 23366 23676
refl 23360
law 23678
subst 23677 183 5475 5534 23679
subst 23368 23644 23524 23675 23680
subst 23368 23524 23378 23643 23681
subst 23368 23378 23369 23522 23682
subst 23368 23369 15101 23375 23683
subst 23367 23360 15101 23684 23679
* 15184 1
= 23686 23241
= 1 23363
= 23363 1
* 671 258
* 23690 15101
* 678 720
* 23692 15184
* 1 15184
= 23693 23694
spec 6954 258 6955
refl 23691
law 23697
subst 23695 23690 15101 23696 23698
= 1 23693
* 23692 1
* 678 730
= 23701 23702
spec 13161 258 13162
spec 23703 15101 23704
subst 23700 23691 23361 23705 23698
subst 23689 23691 23184 23699 23706
refl 23361
law 23708
subst 23688 23361 23184 23707 23709
refl 23185
law 23711
subst 23687 23184 23361 23710 23712
subst 23365 15101 23360 23685 23713
* 23215 1
* 17033 23715
* 23366 2715
= 23716 23717
* 17052 59
* 727 2783
= 23719 23720
all 23721
* 14907 59
* 965 70
= 23723 23724
all 23725
all 23726
spec 533 183 2478
spec 23727 671 23728
spec 23722 4082 23729
spec 23718 23224 23730
subst 23359 23362 23185 23714 23731
refl 23245
law 23733
subst 23358 23245 23185 23732 23734
refl 23239
law 23736
subst 23357 23185 23245 23735 23737
subst 23244 23247 23230 23355 23738
+ 23236 1
= 23237 23740
refl 23235
law 23742
subst 23741 23183 23186 2478 23743
subst 23238 23239 23230 23739 23744
+ 23217 1
* 15185 23746
+ 23236 23333
= 23747 23748
* 15240 8
+ 23206 23339
= 23750 23751
all 23752
spec 74 15102 2478
spec 23753 23225 23754
spec 23749 1 23755
subst 23233 23235 23230 23745 23756
mp 23231 23232 23757
intro 23758
mp 23223 23227 23759
intro 23760
mp 23214 2478 23761
intro 23762
gen 23763
mp 23189 23205 23764
intro 23765
dne 23766
mp 23182 2478 23767
intro 23768
gen 23769
mp 23084 23173 23770
intro 23771
dne 23772
mp 23081 2478 23773
intro 23774
gen 23775
mp 556 2478 23776
intro 23777
dne 23778
intro 23779
intro 23780
intro 23781
intro 23782
gen 23783
gen 23784
gen 23785
gen 23786
mp 579 23071 23787
intro 23788
* 1864 69
= 23790 1
* 127 83
* 127 69
* 142 23793
= 23794 1
* 127 21571
* 161 163
= 1 23797
spec 8916 70 8922
refl 529
law 23800
subst 23798 529 23796 23799 23801
= 23794 1475
= 23793 1
* 17 163
= 1 23805
= 23805 1
= 23805 70
refl 21571
law 23809
subst 23808 70 8519 8525 23810
subst 23807 23014 22881 23035 23811
subst 23806 21571 22881 23812 23810
* 17 64
= 23407 1
* 1 69
= 23416 59
refl 23816
law 23818
subst 23817 69 8828 13261 23819
* 8519 5
spec 9033 5 9034
* 70 5
= 23424 8519
refl 23823
law 23825
subst 23824 70 8519 8525 23826
= 1 23424
spec 8900 5 9044
subst 23828 23823 23814 23829 23826
subst 23815 23823 23821 23827 23830
subst 23815 23821 23816 23822 23831
subst 23815 23816 22881 23820 23832
= 23793 473
refl 83
law 23835
subst 23834 59 64 22623 23836
subst 23804 23814 22881 23833 23837
subst 23804 22881 21571 23813 23838
refl 23792
law 23840
subst 23803 83 21571 23839 23841
subst 23795 23796 529 23802 23842
spec 21947 59 21948
subst 23791 23792 529 23843 23844
gen 23845
gen 23846
gen 23847
gen 23848
mp 534 23789 23849
intro 23850
spec 251 1 2478
mp 250 23852 2478
* 17 22533
s 23854
= 10094 23855
imp 23856 89
all 23857
imp 23858 89
s 59
* 6 23860
= 23861 520
spec 23857 23860 2478
s 64
* 208 23864
* 1 1
* 1 23866
s 23867
= 23865 23868
subst 1809 5 208 2478 4223
* 6 5
s 23871
* 17508 23872
= 23873 1
+ 23866 23867
+ 23866 23875
+ 23866 23876
+ 1 23877
+ 1 23878
+ 1 23879
+ 51 23880
+ 51 23881
* 208 208
* 208 23883
s 23884
* 6 6
* 6 23886
s 23887
= 1 23888
= 23888 1
+ 23881 51
+ 518 519
+ 518 23892
+ 518 23893
+ 5 23894
+ 5 23895
+ 5 23896
+ 51 23897
+ 23898 51
= 23899 1
+ 23880 51
+ 51 23901
+ 23897 51
+ 51 23903
= 23904 246
= 23903 1
+ 51 23879
+ 1 23907
spec 22067 23879 22069
+ 23879 51
+ 1 23910
+ 23896 51
+ 5 23912
= 23913 8
= 23912 1
+ 51 23878
+ 1 23916
spec 22067 23878 22069
+ 23878 51
+ 1 23919
+ 23895 51
+ 5 23921
= 23922 8
= 23921 1
+ 51 23877
+ 1 23925
spec 22067 23877 22069
+ 23877 51
+ 1 23928
+ 23894 51
+ 5 23930
= 23931 8
= 23930 1
+ 51 23876
+ 23866 23934
+ 518 246
+ 518 1
+ 51 23937
= 23936 23938
+ 22533 8
+ 22533 1
+ 5 23941
= 23940 23942
all 23943
spec 34 23866 2478
spec 23944 51 23945
spec 23939 23876 23946
+ 23876 51
+ 23866 23948
+ 23893 51
+ 518 23950
= 23951 23937
= 23950 1
+ 51 23875
+ 23866 23954
spec 23939 23875 23946
+ 23875 51
+ 23866 23957
+ 23892 51
+ 518 23959
= 23960 23937
= 23959 1
+ 51 23867
+ 23866 23963
spec 23939 23867 23946
+ 23867 51
+ 23866 23966
+ 519 51
+ 518 23968
= 23969 23937
+ 519 1
+ 1 519
= 23971 23972
spec 15 23867 2478
spec 23973 51 23974
refl 23967
law 23976
subst 23970 23966 23963 23975 23977
+ 23892 1
+ 518 23971
= 23979 23980
+ 22533 5
+ 23982 1
= 23983 23940
all 23984
spec 23 23866 2478
spec 23985 23867 23986
spec 23981 51 23987
subst 23962 23967 23964 23978 23988
subst 23962 23964 23954 23965 23989
refl 23958
law 23991
subst 23961 23957 23954 23990 23992
+ 23893 1
+ 518 23979
= 23994 23995
spec 23985 23875 23986
spec 23996 51 23997
subst 23953 23958 23955 23993 23998
subst 23953 23955 23934 23956 23999
refl 23949
law 24001
subst 23952 23948 23934 24000 24002
+ 23894 1
+ 518 23994
= 24004 24005
spec 23985 23876 23986
spec 24006 51 24007
subst 23933 23949 23935 24003 24008
subst 23933 23935 23925 23947 24009
refl 23929
law 24011
subst 23932 23928 23925 24010 24012
+ 23895 1
+ 5 24004
= 24014 24015
spec 22 23877 20655
spec 24016 51 24017
subst 23924 23929 23926 24013 24018
subst 23924 23926 23916 23927 24019
refl 23920
law 24021
subst 23923 23919 23916 24020 24022
+ 23896 1
+ 5 24014
= 24024 24025
spec 22 23878 20655
spec 24026 51 24027
subst 23915 23920 23917 24023 24028
subst 23915 23917 23907 23918 24029
refl 23911
law 24031
subst 23914 23910 23907 24030 24032
+ 23897 1
+ 5 24024
= 24034 24035
spec 22 23879 20655
spec 24036 51 24037
subst 23906 23911 23908 24033 24038
subst 23906 23908 23881 23909 24039
refl 23902
law 24041
subst 23905 23901 23881 24040 24042
+ 23898 1
+ 51 24034
= 24044 24045
spec 6186 23880 6187
spec 24046 51 24047
subst 23900 23902 23882 24043 24048
s 23881
= 1 23899
+ 23881 0
s 24052
+ 23898 0
s 24054
= 24055 208
add0 23881
law 24057
refl 24053
law 24059
subst 24056 24052 23881 24058 24060
addS 23881 0
law 24062
subst 23900 24053 24050 24061 24063
refl 23891
law 24065
subst 24051 23891 24050 24064 24066
= 23888 208
= 23887 1
+ 1 23866
+ 1 24070
+ 51 24071
* 246 24072
+ 5 518
+ 5 24074
+ 51 24075
* 5497 24076
= 24077 1
+ 1 23876
+ 24072 24079
+ 5 23893
+ 24076 24081
= 24082 1
+ 24071 24079
+ 51 24084
+ 24075 24081
+ 51 24086
= 24087 246
= 24086 1
+ 24070 24079
+ 1 24090
+ 24074 24081
+ 5 24092
= 24093 8
= 24092 1
+ 23866 24079
+ 1 24096
+ 518 24081
+ 5 24098
= 24099 8
+ 518 8
+ 5 23937
= 24101 24102
spec 23944 1 23945
spec 24103 23876 24104
refl 24097
law 24106
subst 24100 24096 23878 24105 24107
+ 24074 1
= 24109 24102
spec 22 23866 20655
spec 24110 24079 24111
subst 24095 24097 23879 24108 24112
refl 24091
law 24114
subst 24094 24090 23879 24113 24115
+ 24075 1
+ 5 24109
= 24117 24118
spec 22 24070 20655
spec 24119 24079 24120
subst 24089 24091 23880 24116 24121
refl 24085
law 24123
subst 24088 24084 23880 24122 24124
+ 24076 1
+ 51 24117
= 24126 24127
spec 6186 24071 6187
spec 24128 24079 24129
subst 24083 24085 23881 24125 24130
* 51 24072
* 1 24072
+ 24132 24133
* 51 24076
* 5 24076
+ 24135 24136
= 24137 1
+ 24072 24133
+ 24076 24136
= 24140 24126
= 24136 1
* 1 24071
+ 52 24143
* 5 24075
+ 20705 24145
= 24146 1
+ 1 24143
+ 5 24145
= 24149 8
= 24145 1
* 1 24070
+ 23866 24152
* 5 24074
+ 518 24154
= 24155 23937
* 5 8
+ 518 59
= 24157 24158
spec 73 1 20758
spec 24159 23866 24160
refl 24153
law 24162
subst 24156 24152 23875 24161 24163
spec 24159 24070 24160
subst 24151 24153 23876 24164 24165
refl 24148
law 24167
subst 24150 24143 23876 24166 24168
+ 1 24145
= 24146 24170
refl 24144
law 24172
subst 24171 52 1 20766 24173
subst 24147 24148 24079 24169 24174
spec 20773 24071 20774
subst 24142 24144 24079 24175 24176
refl 24139
law 24178
subst 24141 24133 24079 24177 24179
+ 1 24136
= 24137 24181
= 24135 1
* 51 24071
+ 22686 24184
* 51 24075
+ 22686 24186
= 24187 1
+ 51 24184
+ 51 24186
= 24190 246
= 24186 1
* 51 24070
+ 55 24193
* 51 24074
+ 295 24195
= 24196 1
+ 1 24193
+ 5 24195
= 24199 8
= 24195 1
* 51 23866
+ 55 24202
* 51 518
+ 295 24204
= 24205 1
+ 1 24202
+ 5 24204
= 24208 8
spec 56 23866 2478
refl 24207
law 24211
subst 24209 24202 23866 24210 24212
+ 1 24204
= 24205 24214
refl 24203
law 24216
subst 24215 55 1 21200 24217
subst 24206 24207 24070 24213 24218
spec 22036 1 22037
spec 22035 23866 24220
subst 24201 24203 24070 24219 24221
refl 24198
law 24223
subst 24200 24193 24070 24222 24224
+ 1 24195
= 24196 24226
refl 24194
law 24228
subst 24227 55 1 21200 24229
subst 24197 24198 24071 24225 24230
spec 22035 24070 24220
subst 24192 24194 24071 24231 24232
refl 24189
law 24234
subst 24191 24184 24071 24233 24235
+ 1 24186
= 24187 24237
refl 24185
law 24239
subst 24238 22686 51 22701 24240
subst 24188 24189 24072 24236 24241
spec 22708 24071 22709
subst 24183 24185 24072 24242 24243
refl 24134
law 24245
subst 24182 24132 24072 24244 24246
subst 24138 24139 24080 24180 24247
spec 5501 1 5502
spec 5500 24072 24249
subst 24078 24134 24080 24248 24250
subst 24078 24080 23881 24131 24251
* 246 23883
* 5497 23886
= 24254 5498
= 23886 1
* 246 246
* 5497 5497
= 24258 1
+ 246 24070
spec 6185 24070 23139
* 1 246
+ 22706 24262
* 51 5497
* 5 5497
+ 24264 24265
= 24266 1
+ 246 24262
+ 5497 24265
= 24269 6183
= 24265 1
+ 52 23866
+ 20705 518
+ 1 518
= 24273 24274
refl 24272
law 24276
subst 24275 52 1 20766 24277
spec 20773 1 20774
subst 24271 24272 24070 24278 24279
refl 24268
law 24281
subst 24270 24262 24070 24280 24282
+ 1 24265
= 24266 24284
= 24264 1
+ 22686 295
= 24287 1
+ 51 55
+ 51 295
= 24290 246
refl 24289
law 24292
subst 24291 55 1 21200 24293
+ 1 295
= 24287 24295
refl 22707
law 24297
subst 24296 22686 51 22701 24298
subst 24288 24289 246 24294 24299
spec 22708 1 22709
subst 24286 22707 246 24300 24301
refl 24263
law 24303
subst 24285 22706 246 24302 24304
subst 24267 24268 24260 24283 24305
spec 5500 246 24249
subst 24259 24263 24260 24306 24307
subst 24259 24260 24072 24261 24308
* 246 208
* 5497 6
= 24311 5498
refl 24310
law 24313
subst 24312 208 246 23162 24314
* 1 6
= 23886 24316
refl 23883
law 24318
subst 24317 208 246 23162 24319
subst 24256 24310 24257 24315 24320
subst 24256 24257 24072 24309 24321
refl 24253
law 24323
subst 24255 23883 24072 24322 24324
* 1 23886
= 23887 24326
refl 23884
law 24328
subst 24327 208 246 23162 24329
subst 24069 24253 24073 24325 24330
subst 24069 24073 23881 24252 24331
refl 23885
law 24333
subst 24068 23884 23881 24332 24334
subst 23890 24050 23891 24067 24335
subst 23890 23891 23882 24049 24336
subst 23889 23885 23882 24337 24334
+ 51 246
+ 51 24070
* 24339 24340
+ 51 5497
+ 51 24074
* 24342 24343
= 24344 1
+ 1 24079
+ 51 24346
+ 24340 24347
+ 5 24081
+ 51 24349
+ 24343 24350
= 24351 1
+ 24070 24347
+ 51 24353
+ 24074 24350
+ 51 24355
= 24356 246
= 24355 1
+ 23866 24347
+ 1 24359
+ 518 24350
+ 5 24361
= 24362 8
= 24361 1
+ 23866 24346
+ 51 24365
+ 518 24349
+ 51 24367
= 24368 246
= 24367 1
spec 24103 24079 24104
subst 24370 24097 23879 24108 24371
refl 24366
law 24373
subst 24369 24365 23879 24372 24374
spec 23939 24346 23946
subst 24364 24366 23907 24375 24376
refl 24360
law 24378
subst 24363 24359 23907 24377 24379
spec 24110 24347 24111
subst 24358 24360 23908 24380 24381
subst 24358 23908 23881 23909 24382
refl 24354
law 24384
subst 24357 24353 23881 24383 24385
+ 24343 1
+ 51 24109
= 24387 24388
spec 6186 24070 6187
spec 24389 24347 24390
subst 24352 24354 23882 24386 24391
* 51 24340
* 246 24340
+ 24393 24394
* 51 24343
* 5497 24343
+ 24396 24397
= 24398 1
+ 24340 24394
+ 24343 24397
= 24401 24387
= 24397 1
+ 1 23875
+ 24340 24404
+ 5 23892
+ 24343 24406
= 24407 1
+ 24070 24404
+ 51 24409
+ 24074 24406
+ 51 24411
= 24412 246
= 24411 1
+ 23866 24404
+ 1 24415
+ 518 24406
+ 5 24417
= 24418 8
spec 24103 23875 24104
refl 24416
law 24421
subst 24419 24415 24079 24420 24422
spec 24110 24404 24111
subst 24414 24416 24346 24423 24424
refl 24410
law 24426
subst 24413 24409 24346 24425 24427
spec 24389 24404 24390
subst 24408 24410 24347 24428 24429
* 1 24340
+ 24393 24431
* 5 24343
+ 24396 24433
= 24434 1
+ 24340 24431
+ 24343 24433
= 24437 24387
= 24433 1
+ 52 24152
+ 20705 24154
= 24441 1
+ 1 24152
+ 5 24154
= 24444 8
refl 24443
law 24446
subst 24445 24152 23875 24161 24447
+ 1 24154
= 24441 24449
refl 24440
law 24451
subst 24450 52 1 20766 24452
subst 24442 24443 24404 24448 24453
spec 20773 24070 20774
subst 24439 24440 24404 24454 24455
refl 24436
law 24457
subst 24438 24431 24404 24456 24458
+ 1 24433
= 24434 24460
= 24396 1
+ 22686 24193
+ 22686 24195
= 24464 1
+ 51 24193
+ 51 24195
= 24467 246
refl 24466
law 24469
subst 24468 24193 24070 24222 24470
= 24464 24226
refl 24463
law 24473
subst 24472 22686 51 22701 24474
subst 24465 24466 24340 24471 24475
spec 22708 24070 22709
subst 24462 24463 24340 24476 24477
refl 24432
law 24479
subst 24461 24393 24340 24478 24480
subst 24435 24436 24405 24459 24481
spec 5500 24340 24249
subst 24403 24432 24405 24482 24483
subst 24403 24405 24347 24430 24484
refl 24400
law 24486
subst 24402 24394 24347 24485 24487
+ 1 24397
= 24398 24489
refl 24395
law 24491
subst 24490 24393 24340 24478 24492
subst 24399 24400 24348 24488 24493
* 24342 1
+ 55 5498
= 24495 24496
spec 5501 246 5502
spec 24497 24340 24498
subst 24345 24395 24348 24494 24499
subst 24345 24348 23882 24392 24500
* 208 1
s 24502
* 24339 24503
* 24342 23872
= 24505 24495
= 23872 1
+ 24070 51
+ 24074 51
= 24509 1
+ 51 23866
+ 1 24511
spec 22067 23866 22069
+ 23866 51
+ 1 24514
+ 518 51
+ 5 24516
= 24517 8
= 23937 24274
spec 15 23866 2478
spec 24519 51 24520
refl 24515
law 24522
subst 24518 24514 24511 24521 24523
spec 24110 51 24111
subst 24510 24515 24512 24524 24525
subst 24510 24512 24340 24513 24526
s 24070
= 1 24509
+ 24070 0
s 24530
+ 24074 0
s 24532
= 24533 208
add0 24070
law 24535
refl 24531
law 24537
subst 24534 24530 24070 24536 24538
addS 24070 0
law 24540
subst 24510 24531 24528 24539 24541
refl 24508
law 24543
subst 24529 24508 24528 24542 24544
= 23872 208
= 23871 1
* 246 1
* 5497 5
= 24549 1
+ 55 23866
+ 295 518
= 24552 24274
refl 24551
law 24554
subst 24553 55 1 21200 24555
spec 5500 1 24249
subst 24550 24551 24070 24556 24557
= 23871 64
refl 24502
law 24560
subst 24559 208 246 23162 24561
subst 24547 24548 24070 24558 24562
refl 24503
law 24564
subst 24546 24502 24070 24563 24565
subst 24507 24528 24508 24545 24566
subst 24507 24508 24340 24527 24567
refl 24504
law 24569
subst 24506 24503 24340 24568 24570
* 1 23872
= 23873 24572
s 208
= 17508 1
+ 246 51
+ 5497 51
= 24577 1
+ 51 23143
+ 51 23117
= 24580 246
refl 24579
law 24582
subst 24581 23143 246 23145 24583
spec 6185 51 23139
subst 24578 24579 24339 24584 24585
s 246
= 1 24577
+ 246 0
s 24589
+ 5497 0
s 24591
= 24592 208
add0 246
law 24594
refl 24590
law 24596
subst 24593 24589 246 24595 24597
addS 246 0
law 24599
subst 24578 24590 24587 24598 24600
refl 24576
law 24602
subst 24588 24576 24587 24601 24603
= 17508 208
refl 24574
law 24606
subst 24605 208 246 23162 24607
subst 24575 24587 24576 24604 24608
subst 24575 24576 24339 24586 24609
* 24574 24503
refl 24611
law 24612
subst 24573 24574 24339 24610 24613
subst 23874 24504 24341 24571 24614
subst 23874 24341 23882 24501 24615
subst 23874 23882 23885 24338 24616
subst 23869 208 5 23870 24617
mp 23862 23863 24618
intro 24619
mp 23859 2478 24620
intro 24621
gen 24622
mp 211 23853 24623
intro 24624
dne 24625
intro 24626
gen 24627
mp 526 23851 24628
intro 24629
= 8 258
imp 24631 89
all 24632
imp 24633 89
imp 24634 503
imp 250 24635
all 24636
imp 24637 507
imp 24638 89
imp 24639 89
imp 250 24640
imp 24641 89
imp 24642 89
all 24643
imp 24644 89
imp 515 24645
all 24646
imp 1403 503
imp 250 24648
all 24649
imp 24650 215
imp 24651 89
imp 24652 89
imp 250 24653
imp 24654 89
imp 24655 89
all 24656
imp 24657 89
ind 515
= 59 183
imp 24660 89
all 24661
imp 24662 89
imp 1403 24663
imp 250 24664
all 24665
imp 117 89
imp 24666 24667
imp 24668 89
imp 24669 89
imp 256 24670
imp 24671 89
spec 24656 208 2478
mp 256 2478 23086
= 246 0
imp 24675 89
all 24676
imp 24677 89
spec 196 0 2478
spec 10018 1 10019
spec 10017 0 24680
mp 250 24681 2478
mp 1403 24682 2478
mp 24678 24679 24683
intro 24684
dne 24685
intro 24686
intro 24687
gen 24688
mp 24666 2478 24689
mp 117 24690 19345
intro 24691
mp 24669 24674 24692
intro 24693
mp 24672 24673 24694
intro 24695
mp 24658 24659 24696
= 8 720
imp 24698 89
all 24699
imp 24700 89
imp 24701 503
imp 250 24702
all 24703
imp 794 89
imp 24704 24705
imp 24706 89
imp 24707 89
imp 250 24708
imp 24709 89
imp 24710 89
all 24711
imp 24712 89
* 5 183
= 246 24714
imp 24715 89
all 24716
imp 24717 89
* 17 258
= 59 24719
imp 24720 89
all 24721
imp 24722 89
imp 24634 24723
imp 250 24724
all 24725
= 128 24714
imp 24727 89
all 24728
imp 24729 89
imp 24730 89
imp 24726 24731
imp 24732 89
imp 24733 89
imp 24718 24734
imp 24735 89
spec 24711 24316 2478
spec 471 1 2478
spec 470 6 24738
mp 250 24739 2478
spec 256 5 2478
mp 10374 24740 24741
mp 24718 2478 24742
= 1 183
imp 24744 89
= 70 163
imp 24746 89
all 24747
imp 24748 89
imp 2335 24749
spec 483 5 8323
spec 24750 183 24751
imp 542 594
imp 250 24753
spec 24754 1 2478
mp 250 24755 2478
spec 486 17 9240
spec 224 183 20060
mp 24634 24758 2478
mp 24745 24759 2478
mp 262 24757 24760
mp 499 24756 24761
mp 503 24752 24762
mp 24723 2478 24763
intro 24764
= 64 24714
spec 24721 5 2478
= 8519 24719
subst 7474 1 183 2478 7478
* 1 258
= 263 24770
spec 66 183 2478
spec 24771 5 24772
subst 24768 183 1 24769 24773
mp 24766 24767 24774
intro 24775
mp 24723 2478 24776
intro 24777
mp 24745 24765 24778
intro 24779
dne 24780
intro 24781
intro 24782
gen 24783
mp 24726 2478 24784
= 8 24714
imp 24786 89
all 24787
imp 24788 89
spec 8267 1 8268
spec 20207 24316 24790
mp 136 24791 2478
spec 494 1 2478
spec 493 6 24793
mp 10374 24794 24741
mp 24789 24792 24795
mp 24730 24785 24796
intro 24797
mp 24733 24743 24798
intro 24799
mp 24736 24737 24800
intro 24801
intro 24802
mp 136 2478 2478
intro 24804
intro 24805
mp 508 2478 24806
intro 24807
dne 24808
mp 136 24803 24809
intro 24810
mp 506 2478 2478
intro 24812
intro 24813
mp 508 2478 24814
intro 24815
dne 24816
mp 506 24811 24817
intro 24818
mp 509 2478 2478
intro 24820
intro 24821
mp 511 2478 24822
intro 24823
dne 24824
mp 509 24819 24825
intro 24826
mp 511 2478 18652
intro 24828
dne 24829
mp 250 24827 24830
intro 24831
mp 512 24832 2478
mp 24713 2478 24833
intro 24834
gen 24835
mp 514 2478 24836
intro 24837
dne 24838
intro 24839
gen 24840
mp 24647 24697 24841
gen 24842
mp 517 24630 24843
intro 24844
+ 7560 1
= 24846 69
imp 24847 89
all 24848
imp 24849 89
= 25 7560
imp 24851 89
all 24852
imp 24853 89
= 128 7225
imp 24855 89
all 24856
imp 24857 89
+ 7225 1
= 24859 5
imp 24860 89
all 24861
imp 24862 89
imp 24863 136
imp 24858 24864
spec 20208 20705 20209
spec 24865 59 24866
= 5 20705
spec 20063 20705 20064
= 1 7560
refl 20705
law 24871
subst 24870 20705 5 20730 24872
mp 24868 24869 24873
mp 24854 24867 24874
= 24859 163
imp 24876 89
all 24877
imp 24878 89
imp 250 24879
imp 9133 24880
= 162 1473
imp 24882 89
all 24883
imp 24884 89
imp 123 24885
imp 20255 24886
all 24887
= 9607 163
imp 24889 89
all 24890
imp 24891 89
imp 123 24892
imp 10061 24893
all 24894
all 24895
spec 172 5 2478
spec 24896 5 24897
spec 24888 51 24898
spec 24881 1 24899
mp 9129 24900 9147
mp 250 24901 2478
mp 24850 24875 24902
intro 24903
gen 24904
gen 24905
mp 495 24845 24906
intro 24907
+ 5510 1
= 24909 23117
imp 24910 89
all 24911
imp 24912 89
= 6146 18
imp 24914 89
all 24915
imp 24916 89
imp 24917 20205
all 24918
spec 181 5 2478
spec 24919 1 24920
spec 179 51 24921
= 184 23117
imp 24923 89
all 24924
imp 24925 89
= 24909 183
imp 24927 89
all 24928
imp 24929 89
+ 5515 1
= 24931 258
imp 24932 89
all 24933
imp 24934 89
= 24931 5
imp 24936 89
all 24937
imp 24938 89
imp 3815 24939
imp 24935 24940
+ 10773 1
= 24942 17
imp 24943 89
all 24944
imp 24945 89
= 24942 5
imp 24947 89
all 24948
imp 24949 89
imp 123 24950
imp 24946 24951
all 24952
spec 140 23117 2478
spec 24953 6 24954
spec 24941 23143 24955
= 23117 6
imp 23120 24939
spec 125 23117 2478
spec 24958 6 24959
refl 6
law 24961
subst 24744 6 5497 23132 24962
subst 23120 5497 6 24963 23118
mp 24957 24960 24964
mp 24930 24956 24965
= 7 23117
imp 24967 89
all 24968
imp 24969 89
imp 201 3815
imp 10078 24971
spec 3828 208 3829
spec 24972 23143 24973
mp 188 24974 2478
= 208 23143
imp 23142 201
spec 125 208 2478
spec 24977 23143 24978
subst 23146 23143 246 23145 23160
subst 23142 246 23143 24980 23162
mp 24976 24979 24981
mp 24970 24975 24982
mp 24926 24966 24983
mp 24913 24922 24984
intro 24985
gen 24986
gen 24987
mp 488 24908 24988
intro 24989
= 1475 527
imp 24991 89
all 24992
imp 24993 89
* 127 64
= 24995 69
spec 24992 64 2478
* 142 8828
= 24998 1
* 473 5
* 1473 17
= 25001 8519
refl 25000
law 25003
subst 25002 473 17 2478 25004
= 1 25001
spec 9016 5 9017
subst 25006 25000 24995 25007 25004
subst 24999 25000 69 25005 25008
mp 24996 24997 25009
intro 25010
mp 24994 2478 25011
intro 25012
gen 25013
mp 476 2478 25014
intro 25015
dne 25016
intro 25017
gen 25018
gen 25019
gen 25020
mp 485 24990 25021
intro 25022
+ 22686 1
= 25024 69
imp 25025 89
all 25026
imp 25027 89
= 246 22686
imp 25029 89
all 25030
imp 25031 89
= 25024 5
imp 25033 89
all 25034
imp 25035 89
imp 25036 250
imp 25032 25037
spec 10018 22686 10019
spec 25038 59 25039
= 51 22686
= 51 1
imp 25042 250
spec 125 51 2478
spec 25043 22686 25044
= 1 22686
refl 22686
law 25047
subst 25046 22686 51 22701 25048
mp 25041 25045 25049
mp 25032 25040 25050
= 25024 163
imp 25052 89
all 25053
imp 25054 89
imp 250 25055
imp 652 25056
= 20266 1473
imp 25058 89
all 25059
imp 25060 89
imp 123 25061
imp 538 25062
all 25063
spec 20281 5 20282
spec 25064 51 25065
spec 25057 1 25066
mp 464 25067 2478
mp 250 25068 2478
mp 25028 25051 25069
intro 25070
intro 25071
gen 25072
gen 25073
mp 472 25023 25074
intro 25075
imp 440 89
all 25077
= 19363 17
imp 25079 89
all 25080
imp 25081 89
imp 25082 89
imp 775 25083
imp 25084 89
imp 25085 89
all 25086
imp 25087 89
* 208 5
spec 275 25089 2478
spec 25088 17 25090
imp 783 89
all 25092
imp 25093 89
spec 25092 1 2478
imp 19370 783
* 559 1
+ 25097 5
= 25098 671
imp 25099 89
all 25100
imp 25101 89
imp 25102 89
imp 18371 25103
imp 25104 89
imp 25105 18718
all 25106
= 433 678
imp 25108 89
all 25109
imp 25110 89
imp 25111 89
imp 431 25112
imp 25113 89
= 678 442
imp 25115 89
all 25116
imp 25117 89
imp 25118 89
imp 431 25119
imp 25120 89
imp 25114 25121
all 25122
all 25123
spec 453 127 2478
spec 25124 17 25125
spec 25107 5 25126
spec 25096 1 25127
mp 440 25128 2478
mp 449 25095 25129
intro 25130
mp 25094 2478 25131
intro 25132
gen 25133
mp 25078 25091 25134
intro 25135
dne 25136
gen 25137
gen 25138
gen 25139
mp 460 25076 25140
intro 25141
mp 439 2478 19497
intro 25143
dne 25144
mp 431 2478 25145
mp 437 2478 2478
intro 25147
intro 25148
mp 439 2478 25149
intro 25150
dne 25151
spec 343 1 2478
= 1 19510
subst 25154 433 142 2478 19518
subst 4378 433 442 19519 25155
mp 443 25153 25156
intro 25157
mp 345 2478 25158
intro 25159
gen 25160
mp 436 25152 25161
intro 25162
dne 25163
mp 446 25146 25164
intro 25165
intro 25166
gen 25167
gen 25168
gen 25169
gen 25170
mp 454 25142 25171
intro 25172
s 310
s 25174
= 25175 302
imp 25176 89
all 25177
imp 25178 89
imp 25179 89
imp 300 25180
imp 25181 89
= 25175 319
imp 25183 89
all 25184
imp 25185 89
imp 25186 89
imp 317 25187
imp 25188 89
= 25175 341
imp 25190 89
all 25191
imp 25192 89
imp 25193 89
imp 338 25194
imp 25195 89
= 25175 356
imp 25197 89
all 25198
imp 25199 89
imp 25200 89
imp 354 25201
imp 25202 89
= 25175 374
imp 25204 89
all 25205
imp 25206 89
imp 25207 89
imp 372 25208
imp 25209 89
imp 25203 25210
imp 25196 25211
imp 406 25212
all 25213
all 25214
all 25215
imp 25189 89
imp 25216 25217
imp 25218 89
imp 25219 89
imp 25189 25220
imp 25221 89
imp 25222 89
imp 25182 25223
imp 25224 89
imp 25225 89
all 25226
imp 25227 89
spec 423 25175 2478
s 22686
= 246 25230
imp 25231 89
all 25232
imp 25233 89
* 1 25230
+ 25235 0
= 25175 25236
imp 25237 89
all 25238
imp 25239 89
imp 25240 89
imp 25234 25241
imp 25242 89
* 310 51
s 25244
= 311 25245
imp 25246 89
all 25247
imp 25248 89
* 1 25245
+ 25250 51
= 25175 25251
imp 25252 89
all 25253
imp 25254 89
imp 25255 89
imp 25249 25256
imp 25257 89
* 258 51
s 25259
= 184 25260
imp 25261 89
all 25262
imp 25263 89
* 1 25260
+ 25265 17
= 25175 25266
imp 25267 89
all 25268
imp 25269 89
imp 25270 89
imp 25264 25271
imp 25272 89
* 327 51
s 25274
= 7 25275
imp 25276 89
all 25277
imp 25278 89
* 1 25275
+ 25280 5
= 25175 25281
imp 25282 89
all 25283
imp 25284 89
imp 25285 89
imp 25279 25286
imp 25287 89
* 366 51
s 25289
= 365 25290
imp 25291 89
all 25292
imp 25293 89
* 1 25290
+ 25295 18
= 25175 25296
imp 25297 89
all 25298
imp 25299 89
imp 25300 89
imp 25294 25301
imp 25302 89
imp 25288 25303
imp 25273 25304
imp 406 25305
all 25306
all 25307
all 25308
imp 25258 89
imp 25309 25310
imp 25311 89
imp 25312 89
imp 25258 25313
imp 25314 89
imp 25315 89
imp 25243 25316
imp 25317 89
spec 25226 51 2478
+ 51 51
= 25320 25230
spec 25232 51 2478
= 1 25230
= 25230 1
= 1 25320
= 25320 1
+ 51 0
s 25327
= 25328 208
add0 51
law 25330
refl 25328
law 25332
subst 25329 25327 51 25331 25333
addS 51 0
law 25335
subst 25326 25328 310 25334 25336
refl 25320
law 25338
subst 25325 25320 310 25337 25339
= 25230 208
refl 25230
law 25342
subst 25341 22686 51 22701 25343
subst 25324 310 25320 25340 25344
subst 25323 25230 25320 25345 25343
mp 25321 25322 25346
intro 25347
mp 25234 2478 25348
* 310 25230
+ 25350 0
= 25175 25351
spec 25238 310 2478
= 25175 1
+ 51 25320
+ 51 25355
= 1 25351
= 25351 1
+ 25356 0
add0 25356
law 25360
= 25351 23148
= 25350 1
* 25320 25320
= 25364 1
+ 25320 25320
+ 25320 1
= 25367 24339
spec 6186 51 6187
spec 25368 25320 25369
* 51 25320
+ 25371 25371
= 25372 1
+ 25320 25371
= 25374 25367
= 25371 1
+ 22686 22686
= 25377 1
+ 51 22686
= 25379 246
refl 25379
law 25381
subst 25380 22686 51 22701 25382
+ 1 22686
= 25377 25384
refl 25377
law 25386
subst 25385 22686 51 22701 25387
subst 25378 25379 25320 25383 25388
spec 22708 51 22709
subst 25376 25377 25320 25389 25390
refl 25374
law 25392
subst 25375 25371 25320 25391 25393
+ 1 25371
= 25372 25395
refl 25372
law 25397
subst 25396 25371 25320 25391 25398
subst 25373 25374 25366 25394 25399
* 25320 1
+ 55 55
= 25401 25402
spec 5501 51 5502
spec 25403 25320 25404
subst 25365 25372 25366 25400 25405
subst 25365 25366 25356 25370 25406
* 25320 25230
= 25408 25401
refl 25408
law 25410
subst 25409 25230 25320 25345 25411
= 25350 25235
refl 25350
law 25414
subst 25413 310 25320 25340 25415
subst 25363 25408 25364 25412 25416
subst 25363 25364 25356 25407 25417
refl 25351
law 25419
subst 25362 25350 25356 25418 25420
subst 25358 25359 25356 25361 25421
subst 25357 25351 25356 25422 25420
+ 25355 51
= 25424 1
+ 25320 51
+ 51 25426
= 25427 246
spec 25368 51 25369
refl 25427
law 25430
subst 25428 25426 25355 25429 25431
+ 25355 1
+ 51 25367
= 25433 25434
spec 6186 25320 6187
spec 25435 51 25436
subst 25425 25427 25356 25432 25437
s 25355
= 1 25424
+ 25355 0
s 25441
= 25442 208
add0 25355
law 25444
refl 25442
law 25446
subst 25443 25441 25355 25445 25447
addS 25355 0
law 25449
subst 25425 25442 25439 25448 25450
refl 25424
law 25452
subst 25440 25424 25439 25451 25453
= 25175 208
= 25174 1
s 25320
= 1 25426
= 25426 1
+ 25320 0
s 25460
= 25461 208
add0 25320
law 25463
refl 25461
law 25465
subst 25462 25460 25320 25464 25466
addS 25320 0
law 25468
subst 25459 25461 25457 25467 25469
refl 25426
law 25471
subst 25458 25426 25457 25470 25472
= 25174 208
refl 25174
law 25475
subst 25474 310 25320 25340 25476
subst 25456 25457 25426 25473 25477
subst 25456 25426 25355 25429 25478
refl 25175
law 25480
subst 25455 25174 25355 25479 25481
subst 25354 25439 25424 25454 25482
subst 25354 25424 25356 25438 25483
subst 25354 25356 25351 25423 25484
mp 25352 25353 25485
intro 25486
mp 25240 25349 25487
intro 25488
mp 25243 2478 25489
+ 310 51
= 25491 25245
spec 25247 51 2478
= 25491 1
= 1 25245
= 25245 1
= 25245 208
= 25244 1
* 25320 51
= 25499 1
spec 25403 51 25404
subst 25500 25377 25320 25389 25501
= 25244 52
refl 25244
law 25504
subst 25503 310 25320 25340 25505
subst 25498 25499 25320 25502 25506
refl 25245
law 25508
subst 25497 25244 25320 25507 25509
subst 25496 25457 25426 25473 25510
subst 25496 25426 25355 25429 25511
subst 25495 25245 25355 25512 25509
= 25491 23143
refl 25491
law 25515
subst 25514 310 25320 25340 25516
subst 25494 25426 25355 25429 25517
subst 25494 25355 25245 25513 25518
mp 25492 25493 25519
intro 25520
mp 25249 2478 25521
* 51 25245
+ 25523 51
= 25175 25524
spec 25253 51 2478
= 1 25524
= 25524 1
= 25524 23143
= 25523 1
* 51 25355
= 25531 1
+ 22686 25371
= 25533 1
+ 51 25371
= 25535 246
refl 25535
law 25537
subst 25536 25371 25320 25391 25538
= 25533 25395
refl 25533
law 25541
subst 25540 22686 51 22701 25542
subst 25534 25535 25355 25539 25543
spec 22708 25320 22709
subst 25532 25533 25355 25544 25545
= 25523 55
refl 25523
law 25548
subst 25547 25245 25355 25512 25549
subst 25530 25531 25355 25546 25550
refl 25524
law 25552
subst 25529 25523 25355 25551 25553
subst 25528 25424 25356 25438 25554
subst 25527 25524 25356 25555 25553
subst 25354 25356 25524 25556 25484
mp 25525 25526 25557
intro 25558
mp 25255 25522 25559
intro 25560
mp 25258 2478 25561
= 328 258
imp 25563 89
all 25564
imp 25565 89
spec 196 183 2478
= 15179 51
imp 25568 89
all 25569
imp 25570 89
imp 250 15352
imp 25571 25572
spec 15365 51 15367
spec 25573 183 25574
mp 406 25575 2478
mp 10009 25576 20286
mp 25566 25567 25577
intro 25578
dne 25579
intro 25580
intro 25581
intro 25582
gen 25583
gen 25584
gen 25585
mp 25309 2478 25586
mp 25258 25587 25561
intro 25588
mp 25312 25562 25589
intro 25590
mp 25315 25490 25591
intro 25592
mp 25318 25319 25593
intro 25594
mp 25228 25229 25595
intro 25596
mp 425 25173 25597
intro 25598
imp 332 25212
all 25600
all 25601
all 25602
imp 25182 89
imp 25603 25604
imp 25605 89
imp 25606 89
imp 25189 25607
imp 25608 89
imp 25609 89
imp 25182 25610
imp 25611 89
imp 25612 89
all 25613
imp 25614 89
spec 400 25175 2478
imp 332 25305
all 25617
all 25618
all 25619
imp 25243 89
imp 25620 25621
imp 25622 89
imp 25623 89
imp 25258 25624
imp 25625 89
imp 25626 89
imp 25243 25627
imp 25628 89
spec 25613 51 2478
= 2 258
imp 25631 89
all 25632
imp 25633 89
= 15179 0
imp 25635 89
all 25636
imp 25637 89
imp 112 15352
imp 25638 25639
spec 15365 0 15367
spec 25640 183 25641
mp 332 25642 2478
spec 112 183 2478
mp 25634 25643 25644
mp 25566 25567 25645
intro 25646
dne 25647
intro 25648
intro 25649
intro 25650
gen 25651
gen 25652
gen 25653
mp 25620 2478 25654
mp 25243 25655 25489
intro 25656
mp 25623 25562 25657
intro 25658
mp 25626 25490 25659
intro 25660
mp 25629 25630 25661
intro 25662
mp 25615 25616 25663
intro 25664
mp 402 25599 25665
intro 25666
imp 9513 89
all 25668
imp 25669 89
imp 9526 89
all 25671
imp 25672 89
= 7 183
imp 25674 89
all 25675
imp 25676 89
+ 10094 5
= 25678 142
imp 25679 89
all 25680
imp 25681 89
imp 25682 89
imp 25677 25683
imp 25684 89
imp 25685 89
all 25686
spec 275 1 2478
spec 274 17 25688
+ 4082 1
= 25690 339
imp 25691 89
imp 9239 25692
imp 25693 89
imp 25694 89
all 25695
imp 25696 89
imp 25697 89
all 25698
imp 25699 89
+ 727 1
= 25701 671
imp 25702 89
imp 22298 25703
imp 25704 89
imp 25705 89
all 25706
imp 25707 89
imp 25708 89
all 25709
imp 25710 89
spec 25709 1 2478
imp 745 25680
imp 25713 89
spec 25695 5 2478
mp 25679 19706 2478
intro 25716
mp 25714 25715 25717
intro 25718
mp 25697 25712 25719
intro 25720
mp 25711 2478 25721
intro 25722
gen 25723
mp 25681 2478 25724
intro 25725
dne 25726
intro 25727
mp 25682 2478 2478
intro 25729
intro 25730
mp 25684 2478 25731
intro 25732
dne 25733
mp 25682 25728 25734
intro 25735
mp 25677 2478 2478
intro 25737
intro 25738
mp 25684 2478 25739
intro 25740
dne 25741
mp 25677 25736 25742
intro 25743
mp 25685 25744 2478
mp 25700 2478 25745
intro 25746
gen 25747
mp 25687 25689 25748
intro 25749
dne 25750
subst 25673 208 5 23870 25751
mp 25670 2478 25752
intro 25753
gen 25754
mp 211 23853 25755
intro 25756
dne 25757
intro 25758
gen 25759
gen 25760
mp 294 25667 25761
intro 25762
= 264 183
imp 25764 89
all 25765
imp 25766 89
imp 25767 89
imp 262 25768
imp 25769 89
imp 25770 89
all 25771
imp 25772 89
imp 274 25773
all 25774
= 25678 0
imp 25776 89
all 25777
imp 25778 89
imp 25779 89
imp 25677 25780
imp 25781 89
imp 25782 89
all 25783
imp 25784 89
ind 274
+ 58 0
= 25787 0
imp 25788 89
all 25789
imp 25790 89
imp 25791 89
imp 256 25792
imp 25793 89
spec 25783 0 2478
* 208 0
+ 25796 0
= 25797 0
spec 25789 0 2478
* 6 0
+ 25800 0
= 25801 1
mul0 208
law 25803
add0 25796
law 25805
subst 25802 25796 0 25804 25806
mp 25798 25799 25807
intro 25808
mp 25791 24674 25809
intro 25810
mp 25794 25795 25811
intro 25812
mp 25785 25786 25813
+ 730 5
= 25815 258
imp 25816 89
all 25817
imp 25818 89
imp 25819 89
imp 9239 25820
imp 25821 89
imp 25822 89
all 25823
imp 25824 89
mp 268 2478 2478
intro 25826
intro 25827
mp 270 2478 25828
intro 25829
dne 25830
+ 19548 5
= 25832 720
imp 25833 89
all 25834
imp 25835 89
imp 25836 89
imp 22298 25837
imp 25838 89
imp 25839 89
all 25840
imp 25841 89
= 6 258
imp 25843 89
+ 15366 1
= 25845 720
imp 25846 89
all 25847
imp 25848 89
+ 730 183
= 25850 258
imp 25851 89
all 25852
imp 25853 89
imp 25854 89
imp 25849 25855
imp 25856 89
spec 25840 6 2478
imp 23116 89
= 328 5
imp 25860 89
all 25861
imp 25862 89
imp 25859 25863
imp 3815 25864
spec 225 6 2478
spec 25865 258 25866
mp 18686 25867 2478
mp 25844 25868 2478
mp 25849 2478 25869
+ 263 6
= 25871 183
spec 25852 1 2478
+ 727 183
= 25874 1
s 264
s 19540
= 25877 208
refl 25876
law 25879
subst 25878 264 17 2478 25880
addS 263 5
law 25882
subst 25875 25876 183 25881 25883
mp 25872 25873 25884
intro 25885
mp 25854 25870 25886
intro 25887
mp 25857 25858 25888
intro 25889
mp 25842 2478 25890
intro 25891
+ 730 0
= 25893 258
imp 25894 89
all 25895
imp 25896 89
imp 25897 89
imp 10013 25898
imp 25899 89
spec 25840 0 2478
spec 256 127 2478
mp 10013 2478 25902
* 258 208
+ 25904 0
= 25905 183
spec 25895 208 2478
+ 19954 0
= 25908 1
+ 263 258
= 19799 1
+ 64 1
+ 64 183
= 25912 25913
= 1 720
subst 24744 6 258 2478 24962
refl 258
law 25917
subst 25915 258 6 25916 25918
+ 58 6
refl 25920
law 25921
subst 25914 6 258 25919 25922
subst 25911 25871 183 25884 25923
mulS 258 1
law 25925
add0 25904
law 25927
subst 25909 25904 25910 25926 25928
subst 25909 25910 183 25924 25929
mp 25906 25907 25930
intro 25931
mp 25897 25903 25932
intro 25933
mp 25900 25901 25934
intro 25935
mp 25842 2478 25936
intro 25937
mp 25844 25892 25938
intro 25939
dne 25940
mp 25842 2478 25941
intro 25942
gen 25943
mp 267 25831 25944
intro 25945
dne 25946
intro 25947
mp 270 2478 19690
intro 25949
dne 25950
mp 262 25948 25951
mp 25825 2478 25952
intro 25953
gen 25954
mp 273 2478 25955
intro 25956
dne 25957
intro 25958
gen 25959
mp 25775 25814 25960
gen 25961
mp 276 25763 25962
intro 25963
gen 10380
mp 257 25964 25965
intro 25966
spec 213 1 2478
mp 207 25968 10354
intro 25969
gen 25970
mp 252 25967 25971
intro 25972
imp 132 89
= 236 235
= 235 8863
imp 25976 9292
imp 23091 25977
= 8863 236
imp 25979 1879
imp 20205 25980
all 25981
spec 241 5 2478
spec 25982 17 25983
spec 25978 1 25984
imp 24705 542
spec 221 17 2478
spec 25986 5 25987
mp 25974 25988 2478
mp 553 25985 25989
* 127 6
= 1 25991
refl 235
law 25993
subst 25992 235 236 2478 25994
mp 25975 25990 25995
subst 1809 5 17 25996 4223
mp 37 2478 25997
intro 25998
= 8863 235
imp 26000 14460
imp 147 26001
* 142 208
= 26003 236
imp 26004 9828
imp 8260 26005
all 26006
spec 241 17 2478
spec 26007 5 26008
spec 26002 1 26009
mp 132 26010 2478
mp 237 26011 2478
mp 37 2478 26012
intro 26013
mp 25974 25999 26014
intro 26015
dne 26016
intro 26017
gen 26018
gen 26019
gen 26020
mp 245 25973 26021
intro 26022
= 24316 0
= 142 143
= 1 4691
refl 5520
law 26027
subst 26026 5520 127 7376 26028
subst 26025 0 1 8203 26029
subst 14064 128 17 2478 26030
intro 26031
= 25912 0
= 21304 0
imp 26034 206
spec 233 64 2478
spec 26035 1 26036
+ 8828 5
= 26038 1
= 1 24714
mulS 1 5
law 26041
refl 24316
law 26043
subst 26040 24316 25912 26042 26044
subst 26039 24316 0 2478 26045
mp 26033 26037 26046
mp 206 26032 26047
intro 26048
+ 25991 24316
+ 25991 0
= 26050 26051
+ 1 24714
= 26053 23148
= 24714 0
imp 26054 26055
+ 1 24719
= 26057 13
= 24719 5
imp 26058 26059
all 26060
spec 46 24316 2478
spec 26061 0 26062
spec 26056 25991 26063
* 142 183
+ 26065 24714
= 26066 1
* 128 6
* 6145 183
= 26069 1
* 17 6
* 127 183
= 26072 1
+ 26065 0
= 1 26074
add0 25991
law 26076
refl 26051
law 26078
subst 26075 26051 25991 26077 26079
= 1 26065
refl 25991
law 26082
subst 26081 25991 26071 2478 26083
subst 26073 25991 26051 26080 26084
* 1 183
= 26069 26086
refl 26068
law 26088
subst 26087 128 17 2478 26089
subst 26070 26071 26051 26085 26090
+ 8616 127
+ 64 26092
+ 1 26093
= 1 26069
* 5511 5497
+ 5 142
* 26097 5475
= 26098 1
+ 1 64
+ 26100 26092
+ 23381 1
+ 5 21304
= 26102 26103
spec 22 64 20655
spec 26104 26092 26105
* 1 5497
* 127 5497
+ 26107 26108
* 5 5475
* 142 5475
+ 26110 26111
= 26112 1
+ 26100 26108
+ 23381 26111
= 26115 26102
= 26111 1
+ 127 8616
spec 10855 8616 10856
+ 7225 163
+ 7218 161
= 26121 1
+ 127 163
+ 142 161
= 26124 143
refl 26123
law 26126
subst 26125 163 8616 8910 26127
= 26121 23660
refl 26120
law 26130
subst 26129 7225 127 7388 26131
subst 26122 26123 26118 26128 26132
* 142 246
+ 7218 1475
= 26134 26135
spec 23448 51 23449
spec 26136 5 26137
subst 26117 26120 26118 26133 26138
subst 26117 26118 26092 26119 26139
refl 26114
law 26141
subst 26116 26108 26092 26140 26142
+ 1 26111
= 26112 26144
= 26110 1
+ 52 64
+ 20705 8828
+ 1 8828
= 26148 26149
refl 26147
law 26151
subst 26150 52 1 20766 26152
spec 20773 5 20774
subst 26146 26147 26100 26153 26154
refl 26109
law 26156
subst 26145 26107 26100 26155 26157
subst 26113 26114 26101 26143 26158
* 26097 1
+ 59 1475
= 26160 26161
spec 79 127 20784
spec 26162 5497 26163
subst 26099 26109 26101 26159 26164
subst 26099 26101 26094 26106 26165
* 5511 6
* 26097 183
= 26168 26160
refl 26167
law 26170
subst 26169 6 5497 23132 26171
spec 10855 1 10856
subst 26087 128 5511 26173 26089
subst 26070 26167 26096 26172 26174
subst 26070 26096 26094 26166 26175
subst 26095 26068 26094 26176 26089
+ 26092 26100
+ 2005 142
+ 26179 23381
= 26180 1
+ 64 127
+ 1 26182
+ 8616 26183
+ 8828 142
+ 5 26185
+ 2005 26186
= 26187 1
+ 8616 26182
+ 1 26189
+ 2005 26185
+ 5 26191
= 26192 8
+ 2005 21304
+ 8828 22567
= 26194 26195
spec 23552 64 23553
spec 26196 127 26197
refl 26190
law 26199
subst 26193 26189 26093 26198 26200
spec 23552 1 23553
spec 22569 26182 26202
subst 26188 26190 26094 26201 26203
+ 127 26100
+ 8616 26205
+ 142 23381
+ 2005 26207
= 26208 22567
= 26207 1
+ 127 64
+ 1 26211
+ 142 8828
+ 5 26213
= 26214 8
spec 10855 64 10856
refl 26212
law 26217
subst 26215 26211 26182 26216 26218
spec 6126 64 21080
subst 26210 26212 26183 26219 26220
refl 26206
law 26222
subst 26209 26205 26183 26221 26223
+ 26179 1
+ 2005 143
= 26225 26226
+ 8574 5
+ 26228 1
= 26229 23549
all 26230
spec 23 8616 2478
spec 26231 127 26232
spec 26227 26100 26233
subst 26181 26206 26184 26224 26234
subst 26181 26184 26094 26204 26235
+ 26092 24316
+ 26179 24714
= 26238 26225
= 24714 1
= 24714 59
subst 26241 6 5497 23132 26044
subst 26240 26107 26100 26155 26242
refl 26237
law 26244
subst 26239 24316 26100 26243 26245
= 26066 26053
= 26065 1
= 26065 1475
subst 26249 6 5497 23132 26083
subst 26248 26108 26092 26140 26250
refl 26050
law 26252
subst 26247 25991 26092 26251 26253
subst 26067 26237 26178 26246 26254
subst 26067 26178 26094 26236 26255
subst 26067 26094 26068 26177 26256
subst 26067 26068 26051 26091 26257
mp 26052 26064 26258
mp 26024 26049 26259
mp 14460 2478 26260
intro 26261
gen 26262
mp 131 2478 26263
intro 26264
dne 26265
intro 26266
intro 26267
gen 26268
gen 26269
gen 26270
mp 242 26023 26271
intro 26272
+ 5 208
= 26274 0
= 208 0
imp 26275 26276
imp 232 26277
all 26278
= 23148 0
imp 26280 10331
ind 232
mp 26281 26282 10347
= 9 0
nz 8
law 26285
= 364 1
+ 17 6
= 1 26288
addS 5 1
law 26290
refl 26274
law 26292
subst 26289 26274 9 26291 26293
subst 26287 26274 0 2478 26294
mp 26284 26286 26295
intro 26296
dne 26297
intro 26298
intro 26299
gen 26300
mp 26279 26283 26301
gen 26302
mp 234 26273 26303
intro 26304
spec 3828 1 3829
spec 9253 5 26306
spec 19076 1 19077
mp 123 26308 2478
mp 202 26309 2478
mp 201 26307 26310
mp 219 26311 2478
mp 18734 18735 26312
intro 26313
dne 26314
intro 26315
intro 26316
gen 26317
gen 26318
mp 230 26305 26319
intro 26320
mp 207 25968 2478
= 721 127
imp 26323 89
all 26324
imp 26325 89
spec 26324 1 2478
+ 720 5
= 26328 1
= 1 148
refl 150
law 26331
subst 26330 150 17 2478 26332
subst 1789 17 150 26333 7266
= 26328 143
+ 51 5511
+ 127 208
+ 142 6
= 1 26338
= 26338 1
+ 142 5497
= 26341 1
+ 51 6145
= 26343 246
refl 6122
law 26345
subst 26344 128 5511 26173 26346
spec 11470 1 11476
subst 26342 6122 26336 26347 26348
= 26338 143
refl 26337
law 26351
subst 26350 208 246 23162 26352
subst 26340 6121 26336 26349 26353
subst 26339 26337 26336 26354 26352
+ 10768 5
= 26356 1
+ 10768 1
= 26358 11469
spec 6186 127 6187
spec 26359 1 26360
subst 26357 6122 26336 26347 26361
= 26328 13
refl 824
law 26364
subst 26363 258 5477 11558 26365
subst 26329 6181 26336 26362 26366
subst 26329 26336 26337 26355 26367
subst 26335 208 5 23870 26368
subst 26329 150 17 26334 26369
mp 9248 26327 26370
intro 26371
mp 26326 2478 26372
intro 26373
gen 26374
mp 211 26322 26375
intro 26376
dne 26377
mp 9251 2478 26378
intro 26379
= 127 128
= 1 5520
refl 5518
law 26383
subst 26382 5518 17 5524 26384
subst 26381 0 1 8203 26385
subst 4653 25 5 2478 26386
mp 37 2478 26387
intro 26388
dne 26389
mp 9251 2478 26390
intro 26391
mp 207 26380 26392
intro 26393
dne 26394
mp 9251 2478 26395
intro 26396
gen 26397
mp 122 2478 26398
intro 26399
dne 26400
intro 26401
intro 26402
gen 26403
gen 26404
mp 226 26321 26405
intro 26406
imp 201 89
= 8 183
imp 26409 89
all 26410
imp 26411 89
imp 26408 26412
all 26413
imp 221 26414
all 26415
imp 112 89
imp 26417 1403
all 26418
ind 221
mp 112 2478 8279
intro 26421
dne 26422
intro 26423
gen 26424
mp 26419 26420 26425
spec 190 1 2478
spec 189 17 26427
spec 25986 1 2478
imp 794 10041
spec 190 17 2478
spec 26430 1 26431
mp 136 26432 2478
subst 3825 208 5 23870 26433
mp 9251 2478 26434
intro 26435
mp 507 26429 26436
mp 499 26428 26437
subst 24701 208 5 23870 26438
mp 9156 2478 26439
intro 26440
gen 26441
mp 211 26322 26442
intro 26443
dne 26444
mp 26412 2478 26445
intro 26446
spec 112 6 2478
subst 24634 0 1 8203 26448
mp 26412 2478 26449
intro 26450
mp 207 26447 26451
intro 26452
dne 26453
intro 26454
gen 26455
intro 26456
gen 26457
mp 26416 26426 26458
mp 222 26407 26459
intro 26460
imp 26276 89
= 6 208
imp 26463 89
all 26464
imp 26465 89
imp 26462 26466
imp 213 26467
all 26468
imp 10331 89
= 0 208
imp 26471 89
all 26472
imp 26473 89
imp 26470 26474
ind 213
mp 10331 2478 2572
intro 26477
dne 26478
intro 26479
mp 26475 26476 26480
= 208 208
spec 26464 1 2478
refl 208
law 26484
mp 26482 26483 26485
intro 26486
intro 26487
intro 26488
gen 26489
mp 26469 26481 26490
mp 214 26461 26491
intro 26492
mp 201 26307 2478
spec 125 1 2478
spec 124 5 26495
subst 1809 5 1 2478 4223
mp 7474 26496 26497
mp 219 26494 26498
mp 18734 18735 26499
intro 26500
intro 26501
gen 26502
gen 26503
mp 205 26493 26504
intro 26505
nz 1
law 26507
= 26274 7572
+ 1 6
= 26510 23148
= 6 0
imp 26511 26512
+ 1 183
= 26514 13
= 183 5
imp 26515 26516
all 26517
spec 46 208 2478
spec 26518 0 26519
spec 26513 5 26520
= 26288 1
= 1 5518
refl 7572
law 26524
subst 26523 7572 5 7574 26525
subst 23101 5 7572 26526 2478
+ 17 5497
= 26528 1
+ 17 246
= 26530 23110
spec 20921 51 20922
spec 26531 1 26532
subst 26529 6184 23098 23108 26533
= 26288 25
subst 26535 208 246 23162 26293
subst 26522 22066 23098 26534 26536
subst 26522 23098 7 23137 26537
subst 26522 7 7572 26527 26538
mp 26509 26521 26539
mp 26276 26508 26540
mp 89 2478 26541
intro 26542
gen 26543
mp 194 2478 26544
intro 26545
dne 26546
intro 26547
gen 26548
mp 197 26506 26549
intro 26550
spec 10076 1 2478
+ 258 5
= 26553 208
= 1 150
refl 25
law 26556
subst 26555 25 5 2478 26557
subst 1809 5 25 26558 4223
= 26553 1
+ 51 42
s 25
= 1 15214
= 15214 1
+ 42 51
+ 7567 51
= 26566 1
+ 1 5475
spec 22067 17 22069
+ 1 5510
+ 5 5515
= 26571 8
refl 26570
law 26573
subst 26572 5510 5475 5514 26574
+ 7567 1
= 26576 11926
spec 22 17 20655
spec 26577 51 26578
subst 26567 26570 26568 26575 26579
subst 26567 26568 26561 26569 26580
s 42
= 1 26566
+ 42 0
s 26584
+ 7567 0
s 26586
= 26587 208
add0 42
law 26589
refl 26585
law 26591
subst 26588 26584 42 26590 26592
addS 42 0
law 26594
subst 26567 26585 26582 26593 26595
refl 26565
law 26597
subst 26583 26565 26582 26596 26598
= 15214 208
refl 26562
law 26601
subst 26600 25 42 13525 26602
subst 26564 26582 26565 26599 26603
subst 26564 26565 26561 26581 26604
subst 26563 26562 26561 26605 26602
+ 5477 5
= 26607 1
+ 51 150
= 26609 246
refl 23110
law 26611
subst 26610 25 42 13525 26612
spec 6182 1 6188
subst 26608 23110 26561 26613 26614
= 26553 13
refl 184
law 26617
subst 26616 183 5475 5534 26618
subst 26560 23109 26561 26615 26619
subst 26560 26561 26562 26606 26620
subst 26554 25 5 26559 26621
mp 185 26552 26622
intro 26623
mp 10078 2478 26624
intro 26625
gen 26626
mp 122 2478 26627
intro 26628
dne 26629
intro 26630
gen 26631
gen 26632
mp 191 26551 26633
intro 26634
spec 145 1 2478
+ 128 5
= 26637 18
= 6146 128
= 6145 127
imp 26639 26640
= 18206 8
= 18205 5
imp 26642 26643
all 26644
spec 40 128 2478
spec 26645 17 26646
spec 26641 5 26647
+ 6145 17
= 26649 1
+ 1 7567
+ 148 5
= 1 26652
= 26652 1
+ 13768 5
= 26655 1
+ 5 5511
spec 32 127 20937
+ 17 6145
= 26659 25
refl 11926
law 26661
subst 26660 128 5511 26173 26662
+ 13768 1
+ 17 143
= 26664 26665
spec 20619 127 20620
spec 26666 1 26667
subst 26656 11926 26657 26663 26668
subst 26656 26657 26651 26658 26669
= 26652 13
refl 174
law 26672
subst 26671 150 7567 13793 26673
subst 26654 26576 26651 26670 26674
subst 26653 174 26651 26675 26673
+ 5511 5
+ 26097 17
= 26678 1
+ 1 150
+ 5 148
= 26681 8
refl 26680
law 26683
subst 26682 150 7567 13793 26684
+ 26097 1
= 26686 6125
spec 22 127 20655
spec 26687 5 26688
subst 26679 26680 26651 26685 26689
= 26649 42
refl 26637
law 26692
subst 26691 128 5511 26173 26693
subst 26650 26677 26651 26690 26694
subst 26650 26651 174 26676 26695
subst 26650 174 18 2478 26696
mp 26638 26648 26697
mp 129 26636 26698
intro 26699
mp 147 2478 26700
intro 26701
gen 26702
mp 177 2478 26703
intro 26704
dne 26705
intro 26706
gen 26707
gen 26708
gen 26709
mp 182 26635 26710
intro 26711
+ 6396 1
= 26713 161
imp 26714 89
all 26715
imp 26716 89
+ 10605 1
= 26718 6396
imp 26719 89
all 26720
imp 26721 89
+ 8616 1475
+ 6396 26723
= 26724 161
spec 26720 26723 2478
+ 2005 64
+ 10605 26727
= 26728 8522
= 1 20511
refl 634
law 26731
subst 26730 634 142 2478 26732
subst 4323 142 634 26733 4456
* 20511 5
+ 2005 26735
+ 10605 26736
* 20511 1
= 26737 26738
= 1 6145
refl 128
law 26741
subst 26740 128 17 2478 26742
subst 1789 17 128 26743 7266
= 26737 1
+ 8616 8574
+ 5849 26746
+ 64 26747
* 634 128
* 20511 6145
= 1 26750
= 26750 1
+ 5 339
* 26753 5511
+ 17 671
* 26755 26097
= 26756 1
+ 64 8616
+ 5849 8574
+ 26758 26759
+ 8828 2005
+ 4752 8584
+ 26761 26762
= 26763 1
+ 8616 26759
+ 64 26765
+ 2005 26762
+ 8828 26767
= 26768 21304
+ 2005 6969
+ 4752 22567
= 26770 26771
spec 23552 5849 23553
spec 26772 8574 26773
refl 26766
law 26775
subst 26769 26765 26747 26774 26776
+ 26761 1
= 26778 26195
spec 21414 8616 21415
spec 26779 26759 26780
subst 26764 26766 26748 26777 26781
* 5 5511
* 339 5511
+ 26783 26784
* 17 26097
* 671 26097
+ 26786 26787
= 26788 1
+ 26758 26784
+ 26761 26787
= 26791 26778
= 26787 1
+ 1442 6396
+ 5724 10605
= 26795 1
+ 5849 6396
+ 4752 10605
= 26798 6969
spec 6977 127 6978
refl 26797
law 26801
subst 26799 6396 8574 26800 26802
+ 1 10605
= 26795 26804
refl 26794
law 26806
subst 26805 1442 5849 6979 26807
subst 26796 26797 26759 26803 26808
spec 11786 127 11961
subst 26793 26794 26759 26809 26810
refl 26790
law 26812
subst 26792 26784 26759 26811 26813
+ 1 26787
= 26788 26815
= 26786 1
+ 59 8616
+ 69 2005
= 26819 23403
refl 26818
law 26821
subst 26820 59 64 22623 26822
spec 20721 1 20722
spec 72 127 26824
subst 26817 26818 26758 26823 26825
refl 26785
law 26827
subst 26816 26783 26758 26826 26828
subst 26789 26790 26760 26814 26829
* 26755 1
+ 70 2609
= 26831 26832
* 150 1
+ 473 59
= 26834 26835
all 26836
spec 80 5 2478
spec 26837 339 26838
spec 26833 5511 26839
subst 26757 26785 26760 26830 26840
subst 26757 26760 26748 26782 26841
* 26753 128
* 26755 6145
= 26844 26831
refl 26843
law 26846
subst 26845 128 5511 26173 26847
* 1 6145
= 26750 26849
spec 13592 5 13593
refl 26749
law 26852
subst 26850 634 26753 26851 26853
subst 26752 26843 26754 26848 26854
subst 26752 26754 26748 26842 26855
subst 26751 26749 26748 26856 26853
+ 5849 8616
+ 64 26858
+ 8574 26859
+ 4752 2005
+ 8828 26861
+ 8584 26862
= 26863 1
+ 8574 26858
+ 64 26865
+ 8584 26861
+ 8828 26867
= 26868 21304
= 26867 1
+ 8574 8616
+ 5849 26871
+ 8584 2005
+ 4752 26873
= 26874 6969
+ 1 8584
= 11705 26876
spec 15 8574 2478
spec 26877 8616 26878
refl 26872
law 26880
subst 26875 26871 26746 26879 26881
+ 8584 6969
+ 4752 11705
= 26883 26884
+ 8689 8
+ 8689 1
+ 5 26887
= 26886 26888
all 26889
spec 34 8574 2478
spec 26890 5849 26891
spec 26885 8616 26892
subst 26870 26872 26747 26882 26893
refl 26866
law 26895
subst 26869 26865 26747 26894 26896
+ 8584 21304
+ 8828 11705
= 26898 26899
spec 26890 64 26891
spec 26900 26858 26901
subst 26864 26866 26748 26897 26902
* 634 1
+ 8616 26904
+ 8574 26905
+ 8584 26736
= 26907 11705
= 26736 1
+ 64 5849
+ 8616 26910
+ 8828 4752
+ 2005 26912
= 26913 1
+ 8616 5849
+ 64 26915
+ 2005 4752
+ 8828 26917
= 26918 21304
spec 23404 5849 23405
refl 26916
law 26921
subst 26919 26915 26858 26920 26922
spec 26196 5849 26197
subst 26914 26916 26859 26923 26924
= 26736 22567
= 26735 1
* 26753 1
* 26755 5
= 26929 1
+ 59 1442
+ 69 5724
= 26932 1
+ 64 1442
+ 8828 5724
= 26935 21304
refl 26934
law 26937
subst 26936 1442 5849 6979 26938
= 26932 14209
refl 26931
law 26941
subst 26940 59 64 22623 26942
subst 26933 26934 26910 26939 26943
spec 26833 1 26839
subst 26930 26931 26910 26944 26945
= 26735 64
refl 26904
law 26948
subst 26947 634 26753 26851 26949
subst 26927 26928 26910 26946 26950
refl 26905
law 26952
subst 26926 26904 26910 26951 26953
subst 26909 26911 26859 26925 26954
refl 26906
law 26956
subst 26908 26905 26859 26955 26957
+ 1 26736
= 26737 26959
+ 6396 26905
refl 26961
law 26962
subst 26960 6396 8574 26800 26963
subst 26745 26906 26860 26958 26964
subst 26745 26860 26748 26903 26965
subst 26745 26748 26749 26857 26966
subst 26739 128 17 26744 26967
subst 26729 634 142 26734 26968
mp 26725 26726 26969
intro 26970
mp 26722 2478 26971
intro 26972
gen 26973
mp 131 2478 26974
intro 26975
dne 26976
mp 26717 2478 26977
intro 26978
gen 26979
mp 146 2478 26980
intro 26981
dne 26982
intro 26983
intro 26984
gen 26985
gen 26986
gen 26987
gen 26988
mp 173 26712 26989
intro 26990
+ 6316 1
= 26992 148
imp 26993 89
all 26994
imp 26995 89
+ 671 142
+ 26997 1
= 26998 6316
imp 26999 89
all 27000
imp 27001 89
+ 6316 8
= 27003 148
spec 27000 8 2478
+ 26997 18
= 27006 5511
+ 20511 1
= 27006 27008
= 27006 1
+ 5 11309
+ 1 27011
+ 634 128
+ 20511 6145
= 1 27014
= 27014 1
+ 26753 5511
+ 26755 26097
= 27018 1
+ 1 11309
+ 5 27020
spec 32 11309 20937
+ 339 5511
+ 5 27023
+ 671 26097
+ 17 27025
= 27026 25
= 27025 1
+ 1 6316
+ 5 26997
= 27030 8
spec 13592 127 13593
refl 27029
law 27033
subst 27031 6316 11309 27032 27034
+ 678 8
+ 5 5439
= 27036 27037
all 27038
spec 34 339 2478
spec 27039 1 27040
spec 13483 127 27041
subst 27028 27029 27020 27035 27042
refl 27024
law 27044
subst 27027 27023 27020 27043 27045
+ 26755 1
+ 17 10062
= 27047 27048
spec 20619 339 20620
spec 27049 5511 27050
subst 27019 27024 27021 27046 27051
subst 27019 27021 27012 27022 27052
+ 26753 128
+ 26755 6145
= 27055 27047
refl 27054
law 27057
subst 27056 128 5511 26173 27058
+ 1 6145
= 27014 27060
refl 27013
law 27062
subst 27061 634 26753 26851 27063
subst 27016 27054 27017 27059 27064
subst 27016 27017 27012 27053 27065
subst 27015 27013 27012 27066 27063
+ 11309 13
+ 11407 13916
= 27069 1
+ 1 26753
+ 127 27071
+ 5 26755
+ 142 27073
= 27074 1
+ 127 26753
+ 1 27076
+ 142 26755
+ 5 27078
= 27079 8
+ 142 25
= 27081 26665
spec 11474 5 11475
spec 27082 339 27083
refl 27077
law 27085
subst 27080 27076 27011 27084 27086
spec 6126 26753 21080
subst 27075 27077 27012 27087 27088
+ 339 13
+ 127 27090
+ 671 13916
+ 142 27092
= 27093 143
= 27092 1
+ 1 634
+ 5 20511
= 27097 8
refl 27096
law 27099
subst 27098 634 26753 26851 27100
spec 13483 5 27041
subst 27095 27096 27071 27101 27102
refl 27091
law 27104
subst 27094 27090 27071 27103 27105
+ 11407 1
+ 142 10062
= 27107 27108
spec 11492 339 11493
spec 27109 13 27110
subst 27070 27091 27072 27106 27111
subst 27070 27072 27012 27089 27112
+ 11309 8
+ 11407 18
= 27115 27107
refl 27114
law 27117
subst 27116 8 13 13938 27118
+ 1 18
= 27006 27120
refl 27003
law 27122
subst 27121 6316 11309 27032 27123
subst 27010 27114 27068 27119 27124
subst 27010 27068 27012 27113 27125
subst 27010 27012 27013 27067 27126
subst 27009 128 17 26744 27127
subst 27007 634 142 26734 27128
mp 27004 27005 27129
intro 27130
mp 27002 2478 27131
intro 27132
gen 27133
mp 131 2478 27134
intro 27135
dne 27136
mp 26996 2478 27137
intro 27138
gen 27139
mp 146 2478 27140
intro 27141
dne 27142
intro 27143
intro 27144
gen 27145
gen 27146
gen 27147
gen 27148
mp 160 26991 27149
intro 27150
= 6124 17
spec 10059 8 2478
+ 339 18
= 27154 1
= 27154 13
= 1 18205
subst 27157 6145 127 2478 18330
subst 9468 127 6145 27158 14716
+ 1 26097
+ 18205 5
= 1 27161
= 27161 1
+ 18503 5
= 27164 1
+ 5 10185
spec 32 142 20937
+ 17 634
= 27168 25
spec 10774 1 10775
refl 6125
law 27171
subst 27169 143 10185 27170 27172
+ 18503 1
+ 17 4694
= 27174 27175
spec 20619 142 20620
spec 27176 1 27177
subst 27165 6125 27166 27173 27178
subst 27165 27166 27160 27167 27179
= 27161 13
spec 10774 5 10775
refl 6146
law 27183
subst 27181 6145 26097 27182 27184
subst 27163 26686 27160 27180 27185
subst 27162 6146 27160 27186 27184
+ 142 13
+ 339 13916
= 27189 1
+ 5 18205
= 27191 8
refl 27060
law 27193
subst 27192 6145 26097 27182 27194
spec 13484 1 13485
spec 11473 5 27196
subst 27190 27060 27160 27195 27197
= 27154 4694
refl 6124
law 27200
subst 27199 8 13 13938 27201
subst 27155 27188 27160 27198 27202
subst 27155 27160 6146 27187 27203
subst 27156 6145 127 27159 27204
subst 27155 128 17 26744 27205
mp 27152 27153 27206
intro 27207
mp 10061 2478 27208
intro 27209
gen 27210
mp 131 2478 27211
intro 27212
dne 27213
mp 20205 2478 27214
intro 27215
gen 27216
mp 131 2478 27217
intro 27218
dne 27219
intro 27220
intro 27221
gen 27222
gen 27223
gen 27224
mp 141 27151 27225
intro 27226
= 7572 1
spec 121 0 2478
= 5518 1
subst 27230 5 1 2478 7574
mp 27228 27229 27231
intro 27232
intro 27233
gen 27234
gen 27235
mp 126 27227 27236
intro 27237
= 23143 208
spec 115 51 2478
= 1 6
subst 27241 208 246 23162 26485
subst 23147 246 208 27242 23145
mp 27239 27240 27243
intro 27244
gen 27245
mp 118 27238 27246
intro 27247
spec 110 1 2478
mp 3 27249 9755
intro 27250
gen 27251
mp 113 27248 27252
intro 27253
= 23148 1
spec 105 0 2478
mp 27255 27256 23152
intro 27257
gen 27258
mp 108 27254 27259
intro 27260
* 1 0
= 27262 0
spec 100 0 2478
mul0 1
law 27265
mp 27263 27264 27266
intro 27267
gen 27268
mp 103 27261 27269
intro 27270
spec 95 1 2478
mp 56 27272 21200
intro 27273
gen 27274
mp 98 27271 27275
intro 27276
spec 90 51 2478
mp 53 27278 20766
intro 27279
gen 27280
mp 93 27277 27281
intro 27282
* 69 208
* 17 236
= 27284 27285
imp 84 27286
all 27287
* 59 0
* 5 27262
= 27289 27290
ind 84
* 69 0
= 27293 1
= 7562 70
= 1 10333
refl 27262
law 27297
subst 27296 27262 0 27266 27298
refl 10333
law 27300
subst 27295 0 27262 27299 27301
= 1 7562
mul0 5
law 27304
subst 27303 10333 0 27305 27301
subst 2564 10333 27290 27302 27306
mul0 59
law 27308
subst 27294 0 27290 27307 27309
mp 27291 27292 27310
* 527 6
= 27312 1
+ 82 69
* 527 5
+ 27315 527
= 27316 1
+ 83 69
+ 23793 527
= 27319 1
+ 59 5
* 17 27321
+ 69 17
* 127 27323
= 27324 473
= 1 26071
mulS 5 1
law 27327
refl 236
law 27329
subst 27326 236 27321 27328 27330
refl 27322
law 27332
subst 27325 27321 236 27331 27333
= 1 27324
* 127 281
+ 23793 473
= 27336 27337
spec 21478 59 21479
spec 27338 5 27339
subst 27335 27322 27318 27340 27333
subst 27320 27322 27285 27334 27341
= 27316 22910
refl 27314
law 27344
subst 27343 82 83 2478 27345
subst 27317 27318 27285 27342 27346
mulS 69 1
law 27348
subst 27313 27314 27285 27347 27349
intro 27350
gen 27351
mp 27288 27311 27352
gen 27353
gen 27354
mp 87 27283 27355
intro 27356
* 10838 5
= 27358 1
* 1 18
* 5 10838
= 27361 1
+ 8519 64
+ 8616 8828
= 27364 1
+ 70 64
+ 163 8828
= 27367 8238
spec 66 1 2478
spec 65 5 27369
refl 27366
law 27371
subst 27368 64 59 27370 27372
= 27364 26149
spec 65 17 27369
refl 27363
law 27376
subst 27374 8519 70 27375 27377
subst 27365 27366 77 27373 27378
* 5 128
+ 8616 59
= 27380 27381
spec 73 17 20758
spec 27382 5 27383
subst 27362 27363 77 27379 27384
* 10838 1
* 1 10838
= 27386 27387
spec 66 18 2478
spec 27388 1 27389
subst 27359 27360 77 27385 27390
gen 27391
gen 27392
gen 27393
mp 81 27357 27394
intro 27395
* 17 26274
+ 69 235
= 27397 27398
imp 72 27399
all 27400
* 5 23148
+ 59 10333
= 27402 27403
ind 72
* 17 7572
= 27406 1
= 69 1
+ 59 0
+ 69 0
= 27410 281
refl 27409
law 27412
subst 27411 0 10333 27306 27413
= 1 27410
add0 59
law 27416
subst 27415 27409 59 27417 27413
subst 27408 27409 27403 27414 27418
= 27406 70
refl 27402
law 27421
subst 27420 23148 1 23152 27422
subst 27407 59 27403 27419 27423
mp 27404 27405 27424
* 127 26288
= 27426 1
* 17 9
* 127 364
= 27429 1
+ 68 17
+ 10840 127
= 27432 1
+ 71 17
+ 527 163
+ 27435 127
= 27436 1
+ 70 17
+ 69 27438
+ 163 127
+ 527 27440
= 27441 1833
mulS 17 1
law 27443
subst 25992 235 27438 27444 25994
refl 27439
law 27446
subst 27442 27438 235 27445 27447
+ 27435 1
+ 527 8238
= 27449 27450
+ 9809 1
+ 1864 8
= 27452 27453
all 27454
spec 23 69 2478
spec 27455 70 27456
spec 27451 17 27457
subst 27437 27439 27398 27448 27458
= 27432 5511
refl 27431
law 27461
subst 27460 68 71 2478 27462
subst 27433 27434 27398 27459 27463
mulS 17 8
law 27465
subst 27430 27431 27398 27464 27466
= 27426 473
refl 27397
law 27469
subst 27468 26274 9 26291 27470
subst 27427 27428 27398 27467 27471
intro 27472
gen 27473
mp 27401 27425 27474
gen 27475
gen 27476
mp 75 27396 27477
intro 27478
= 236 25089
imp 65 27480
all 27481
= 27262 48
ind 65
= 10333 1
subst 8223 48 0 8221 8225
subst 27485 0 48 27486 27266
mp 27483 27484 27487
= 26071 1
= 27323 1
+ 64 5
* 6 17
= 1 27492
spec 62 1 2478
spec 61 5 27494
refl 25089
law 27496
subst 27493 25089 27491 27495 27497
= 27323 42
refl 27321
law 27500
subst 27499 59 64 2478 27501
subst 27490 27491 25089 27498 27502
subst 27489 27321 25089 27503 27328
intro 27504
gen 27505
mp 27482 27488 27506
gen 27507
mp 67 27479 27508
intro 27509
* 6 208
+ 236 208
= 27511 27512
imp 61 27513
all 27514
+ 27262 0
= 25796 27516
ind 61
= 25800 1
+ 10333 0
= 1 27520
add0 27262
law 27522
refl 27516
law 27524
subst 27521 27516 27262 27523 27525
subst 2564 27262 27516 27526 27299
subst 27519 0 27516 27527 25804
mp 27517 27518 27528
* 183 6
= 27530 1
+ 10091 183
= 27532 1
+ 60 6
+ 69 5
+ 27535 183
= 27536 1
+ 60 5
s 27538
+ 27535 17
s 27540
= 27541 1
+ 27321 1
s 27543
+ 27323 5
s 27545
= 27546 1
+ 27321 208
+ 27323 6
= 27549 26510
refl 27548
law 27551
subst 27550 27321 236 27331 27552
= 1 27549
addS 27321 1
law 27555
subst 27554 27548 27544 27556 27552
subst 27547 27548 27512 27553 27557
= 27541 208
+ 27535 1
+ 281 5
= 27560 27561
+ 617 1
+ 1833 5
= 27563 27564
all 27565
spec 29 59 2478
spec 27566 1 27567
spec 27562 5 27568
refl 27539
law 27570
subst 27559 27538 27543 27569 27571
subst 27542 27544 27512 27558 27572
addS 60 5
law 27574
subst 27537 27539 27512 27573 27575
= 27532 26514
subst 27577 58 60 2478 25922
subst 27533 27534 27512 27576 27578
mulS 6 1
law 27580
subst 27531 25920 27512 27579 27581
intro 27582
gen 27583
mp 27515 27529 27584
gen 27585
mp 63 27510 27586
intro 27587
* 51 208
= 27589 208
imp 56 27590
all 27591
* 51 0
= 27593 0
ind 56
mul0 51
law 27596
mp 27594 27595 27597
* 51 6
= 27599 1
+ 55 51
+ 295 51
= 27602 1
+ 55 0
s 27604
+ 295 0
s 27606
= 27607 1
s 55
= 296 208
refl 27609
law 27611
subst 27610 55 1 2478 27612
= 27607 208
add0 55
law 27615
refl 27605
law 27617
subst 27614 27604 55 27616 27618
subst 27608 27609 208 27613 27619
addS 55 0
law 27621
subst 27603 27605 208 27620 27622
mulS 51 1
law 27624
subst 27600 27601 208 27623 27625
intro 27626
gen 27627
mp 27592 27598 27628
mp 57 27588 27629
intro 27630
= 20705 1
+ 27262 1
+ 10333 5
= 27634 1
= 27634 13
refl 27633
law 27637
subst 27636 27262 0 27266 27638
subst 27635 2 1 9755 27639
mulS 1 0
law 27641
subst 27632 27633 1 27640 27642
gen 27643
mp 54 27631 27644
intro 27645
* 0 208
= 27647 0
imp 49 27648
all 27649
* 0 0
= 27651 0
ind 49
mul0 0
law 27654
mp 27652 27653 27655
* 0 6
= 27657 1
+ 48 0
+ 8222 0
= 27660 1
add0 48
law 27662
subst 27661 48 0 2478 27663
mulS 0 1
law 27665
subst 27658 27659 0 27664 27666
intro 27667
gen 27668
mp 27650 27656 27669
mp 50 27646 27670
intro 27671
= 128 25
imp 27673 14460
= 143 8
imp 27675 9828
all 27676
spec 40 17 2478
spec 27677 5 27678
spec 27674 1 27679
= 150 1
spec 14 5 23144
subst 7568 13 8 27682 2478
subst 27681 42 8 27683 13525
mp 36 27680 27684
intro 27685
gen 27686
gen 27687
gen 27688
mp 47 27672 27689
intro 27690
+ 17 208
= 27692 26274
imp 27693 37
imp 38 27694
all 27695
= 7572 23148
imp 27697 119
ind 38
subst 27230 23148 1 23152 2478
subst 1880 7572 1 27700 26526
intro 27701
mp 27698 27699 27702
= 26562 9
inj 25 8
law 27705
+ 127 6
= 27707 1
subst 27708 26274 9 26291 2478
= 1 27707
addS 17 1
law 27711
refl 27692
law 27713
subst 27710 27692 26562 27712 27714
subst 26564 27692 9 27709 27715
mp 27704 27706 27716
mp 36 2478 27717
intro 27718
intro 27719
gen 27720
mp 27696 27703 27721
gen 27722
gen 27723
mp 41 27691 27724
intro 27725
+ 127 18
= 27727 1
+ 10838 5
= 27729 1
+ 13916 1
+ 10853 1
= 27732 21331
spec 20619 17 20620
spec 27733 1 27734
= 27729 13
spec 5512 5 5513
refl 19
law 27738
subst 27736 18 13916 27737 27739
subst 27730 27731 31 27735 27740
= 1 27729
+ 10838 1
= 27743 21330
spec 6148 5 6149
spec 27744 1 27745
subst 27742 19 20 27746 27739
subst 27728 19 31 27741 27747
gen 27748
gen 27749
gen 27750
mp 35 27726 27751
intro 27752
+ 17 13
+ 150 17
= 1 27755
spec 6148 1 6149
spec 20618 5 27757
refl 26
law 27759
subst 27756 26 27754 27758 27760
= 27727 128
refl 20
law 27763
subst 27762 8 13 13938 27764
subst 27728 27754 26 27761 27765
subst 27730 20 26 27766 27746
gen 27767
gen 27768
gen 27769
mp 30 27753 27770
intro 27771
+ 18 208
+ 17 26274
= 27773 27774
imp 21 27775
all 27776
+ 8 0
+ 5 23148
= 27778 27779
ind 21
+ 18 0
= 27782 1
= 18 25
= 1 7572
refl 23148
law 27786
subst 27785 23148 1 23152 27787
subst 27784 1 23148 27788 14787
add0 8
law 27790
subst 27783 8 27779 27789 27791
mp 27780 27781 27792
+ 10838 6
= 27794 1
s 19
s 27729
= 27797 1
s 20
s 27727
= 27800 1
+ 17 9
+ 127 364
= 27803 128
refl 27802
law 27805
subst 27804 9 26274 26294 27806
= 1 27803
addS 17 8
law 27809
subst 27808 27802 27799 27810 27806
subst 27801 27802 27774 27807 27811
= 27797 208
refl 27796
law 27814
subst 27813 19 20 2478 27815
subst 27798 27799 27774 27812 27816
addS 18 1
law 27818
subst 27795 27796 27774 27817 27819
intro 27820
gen 27821
mp 27777 27793 27822
gen 27823
gen 27824
mp 24 27772 27825
intro 27826
= 26274 23093
imp 14 27828
all 27829
= 23148 2
ind 14
= 1 13970
refl 2
law 27834
subst 27833 2 1 9755 27835
subst 27228 1 2 27836 23152
mp 27831 27832 27837
s 13
= 1 23096
spec 11 1 2478
spec 10 5 27841
subst 27840 23093 27839 27842 23164
= 364 208
refl 9
law 27845
subst 27844 8 13 2478 27846
subst 26287 27839 23093 27843 27847
subst 26522 9 23093 27848 26291
intro 27849
gen 27850
mp 27830 27838 27851
gen 27852
mp 16 27827 27853
intro 27854
+ 6 208
s 26274
= 27856 27857
imp 10 27858
all 27859
+ 208 0
= 27861 23149
ind 10
+ 6 0
= 27864 1
subst 26463 1 23148 27788 26485
add0 208
law 27867
subst 27865 208 23149 27866 27868
mp 27862 27863 27869
+ 183 6
= 27871 1
s 7
s 23099
= 27874 1
s 9
s 364
= 27877 208
refl 27876
law 27879
subst 27878 9 26274 26294 27880
= 27874 208
refl 27873
law 27883
subst 27882 7 9 2478 27884
subst 27875 27876 27857 27881 27885
addS 6 1
law 27887
subst 27872 27873 27857 27886 27888
intro 27889
gen 27890
mp 27860 27870 27891
gen 27892
mp 12 27855 27893
intro 27894
+ 0 208
= 27896 208
imp 3 27897
all 27898
+ 0 0
= 27900 0
ind 3
add0 0
law 27903
mp 27901 27902 27904
+ 0 6
= 27906 1
s 2
s 13970
= 27909 208
refl 27908
law 27911
subst 27910 2 1 2478 27912
addS 0 1
law 27914
subst 27907 27908 208 27913 27915
intro 27916
gen 27917
mp 27899 27905 27918
mp 4 27895 27919"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 3
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 13
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 8
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 6 result2
    (link Peanis.Theory.pa target part2.rest 1 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 3 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 2 result13
    (link Peanis.Theory.pa target part13.rest 9 result14
    (link Peanis.Theory.pa target part14.rest 13 result15
    (link Peanis.Theory.pa target part15.rest 8 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n1) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, (((n3 * n7) = n1) → False)) → False) → (((((∀ n7 : Nat, (((n3 * n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (Nat.succ n9)) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (Nat.succ n9)) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (Nat.succ n9)) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((n4 * n7) = n5) → False)) → False) → (((((∀ n7 : Nat, (((n4 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n4) → False)) → False)))) → False)) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n1) + n7) = n0)) → (((∃ n7 : Nat, ((n3 * n7) = n1)) ∧ ((∃ n7 : Nat, ((n3 * n7) = n2)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n1)) → ((∃ n8 : Nat, ((n7 * n8) = n2)) → (∃ n8 : Nat, ((n7 * n8) = n3))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (Nat.succ n9)) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n4))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (Nat.succ n9)) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (Nat.succ n9)) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6))))))))) → ((∃ n7 : Nat, ((n4 * n7) = n5)) ∧ ((∃ n7 : Nat, ((n4 * n7) = n6)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → ((∃ n8 : Nat, ((n7 * n8) = n6)) → (∃ n8 : Nat, ((n7 * n8) = n4))))))))))))))))))) :=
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
