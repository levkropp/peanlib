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
+ 12 2
= 183 4
imp 184 8
all 185
imp 186 8
imp 182 187
imp 141 188
all 189
all 190
all 191"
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
* 51 5
s 217
= 216 218
imp 219 89
all 220
imp 221 89
* 1 218
+ 223 0
= 17 224
imp 225 89
all 226
imp 227 89
imp 228 89
imp 222 229
imp 230 89
s 51
+ 232 1
* 232 5
s 234
= 233 235
imp 236 89
all 237
imp 238 89
* 1 235
+ 240 51
= 17 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 239 246
imp 247 89
s 112
s 249
+ 250 1
= 251 0
imp 252 89
all 253
imp 254 89
* 249 127
s 256
= 169 257
imp 258 89
all 259
imp 260 89
v n5
* 1 257
+ 263 17
= 262 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 261 269
imp 270 89
* 250 127
s 272
= 7 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 5
= 262 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
s 18
+ 287 1
s 250
* 289 127
s 290
= 288 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 18
= 262 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
imp 286 304
imp 271 305
imp 255 306
all 307
all 308
all 309
imp 231 89
imp 310 311
imp 312 89
imp 313 89
imp 248 314
imp 315 89
imp 316 89
imp 231 317
imp 318 89
imp 319 89
all 320
imp 321 89
imp 322 89
all 323
imp 324 89
= 216 6
imp 326 89
all 327
imp 328 89
all 329
= 251 51
imp 331 89
all 332
imp 333 89
imp 334 306
all 335
all 336
all 337
imp 248 89
imp 338 339
imp 340 89
imp 341 89
imp 248 342
imp 343 89
imp 344 89
imp 231 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 350 89
all 351
imp 352 89
= 7 249
imp 354 89
all 355
imp 356 89
* 249 1
+ 358 5
= 359 17
imp 360 89
all 361
imp 362 89
imp 363 89
imp 357 364
imp 365 89
imp 366 89
all 367
imp 368 89
all 369
all 370
* 168 112
s 372
= 7 373
imp 374 89
all 375
imp 376 89
* 373 1
+ 378 5
= 379 127
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
* 1 373
+ 387 5
= 127 388
imp 389 89
all 390
imp 391 89
imp 392 89
imp 377 393
imp 394 89
imp 386 395
all 396
all 397
all 398
all 399
imp 395 89
all 401
imp 402 89
all 403
all 404
all 405
= 216 17
imp 407 89
all 408
imp 409 89
= 216 5
imp 411 89
all 412
imp 413 89
= 216 69
imp 415 89
all 416
imp 417 89
imp 414 418
imp 410 419
all 420
all 421
* 112 1
= 423 17
imp 424 89
all 425
imp 426 89
= 423 69
imp 428 89
all 429
imp 430 89
imp 427 431
all 432
all 433
all 434
imp 173 108
all 436
all 437
= 25 69
imp 439 89
all 440
imp 441 89
imp 414 442
all 443
all 444
= 8 112
imp 446 89
all 447
imp 448 89
= 59 17
imp 450 89
all 451
imp 452 89
imp 449 453
imp 414 454
all 455
imp 121 89
imp 456 457
imp 458 89
imp 459 89
imp 414 460
imp 461 89
imp 462 89
all 463
imp 464 89
all 465
all 466
imp 414 197
all 468
* 5 5
* 5 470
s 471
= 58 472
imp 473 89
all 474
imp 475 89
imp 414 476
all 477
* 112 17
* 479 59
* 148 70
= 480 481
all 482
all 483
all 484
all 485
= 216 127
imp 487 89
all 488
imp 489 89
= 8 127
imp 491 89
all 492
imp 493 89
= 59 262
imp 495 89
all 496
imp 497 89
imp 494 498
imp 414 499
all 500
= 25 112
imp 502 89
all 503
imp 504 89
= 7 17
imp 506 89
all 507
imp 508 89
* 168 262
s 510
* 511 5
* 249 262
s 513
* 514 1
s 515
= 512 516
imp 517 89
all 518
imp 519 89
imp 520 89
all 521
imp 522 89
imp 509 523
imp 505 524
imp 501 525
imp 490 526
all 527
all 528
all 529
all 530
s 70
* 5 532
+ 533 1
* 17 534
s 535
s 69
* 537 532
= 536 538
all 539
all 540
all 541
= 59 112
imp 543 89
all 544
imp 545 89
imp 204 546
imp 414 547
all 548
= 7 112
imp 550 89
all 551
imp 552 89
* 6 127
s 554
* 555 1
* 257 17
s 557
= 556 558
imp 559 89
all 560
imp 561 89
imp 553 562
all 563
imp 564 89
all 565
imp 566 89
imp 549 567
imp 410 568
all 569
all 570
s 358
+ 479 5
* 572 573
+ 17 574
* 1 573
+ 576 17
* 577 249
+ 578 5
= 575 579
all 580
all 581
all 582
all 583
* 257 1
= 585 5
imp 586 89
all 587
imp 588 89
+ 262 5
= 590 264
imp 591 89
all 592
imp 593 89
imp 594 89
imp 261 595
imp 596 89
imp 589 597
imp 271 598
all 599
all 600
all 601
all 602
all 603
= 216 112
imp 605 89
all 606
imp 607 89
= 59 127
imp 609 89
all 610
imp 611 89
imp 449 612
imp 414 613
all 614
= 5 264
imp 616 89
all 617
imp 618 89
imp 619 89
imp 261 620
imp 621 89
= 169 262
imp 623 89
all 624
imp 625 89
v n6
* 168 627
s 628
= 7 629
imp 630 89
all 631
imp 632 89
v n7
* 1 629
+ 635 5
= 634 636
imp 637 89
all 638
imp 639 89
imp 640 89
imp 633 641
imp 642 89
= 112 636
imp 644 89
all 645
imp 646 89
imp 647 89
imp 633 648
imp 649 89
imp 643 650
imp 626 651
all 652
all 653
imp 654 89
imp 622 655
imp 656 89
imp 657 89
all 658
imp 659 89
imp 449 660
imp 615 661
imp 608 662
all 663
all 664
all 665
all 666
imp 395 494
all 668
all 669
all 670
all 671
imp 200 509
all 673
all 674
s 127
+ 676 1
s 262
= 677 678
imp 679 89
all 680
imp 681 89
* 676 5
+ 683 112
= 684 262
* 676 1
+ 686 17
= 687 262
imp 688 204
imp 685 689
imp 682 690
all 691
all 692
all 693
all 694
all 695
all 696
= 169 249
imp 698 89
all 699
imp 700 89
+ 358 17
= 702 127
imp 703 89
all 704
imp 705 89
imp 706 89
imp 701 707
imp 708 89
= 359 127
imp 710 89
all 711
imp 712 89
imp 713 89
imp 357 714
imp 715 89
imp 716 104
imp 709 717
all 718
all 719
all 720
all 721
imp 395 386
all 723
all 724
all 725
all 726
= 7 257
imp 728 89
all 729
imp 730 89
+ 263 5
= 262 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 731 737
imp 738 89
imp 739 104
imp 271 740
all 741
all 742
all 743
all 744
all 745
= 128 5
imp 747 89
all 748
imp 749 89
* 168 127
s 751
= 7 752
imp 753 89
all 754
imp 755 89
* 1 752
+ 757 5
= 112 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 756 763
imp 764 89
imp 643 765
imp 626 766
all 767
all 768
imp 769 89
all 770
imp 771 89
imp 750 772
imp 456 773
imp 414 774
all 775
all 776
all 777
all 778
+ 249 1
s 683
= 780 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 112
= 17 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
= 169 627
imp 795 89
all 796
imp 797 89
* 168 634
s 799
= 7 800
imp 801 89
all 802
imp 803 89
v n8
* 1 800
+ 806 5
= 805 807
imp 808 89
all 809
imp 810 89
imp 811 89
imp 804 812
imp 813 89
imp 814 395
imp 798 815
all 816
all 817
imp 818 89
imp 794 819
imp 820 89
imp 821 89
all 822
imp 823 89
imp 824 89
all 825
imp 826 89
all 827
all 828
all 829
all 830
* 168 805
s 832
= 7 833
imp 834 89
all 835
imp 836 89
v n9
* 1 833
+ 839 5
= 838 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 837 845
imp 846 89
imp 847 643
imp 626 848
all 849
all 850
= 169 112
imp 852 89
all 853
imp 854 89
= 262 758
imp 856 89
all 857
imp 858 89
imp 859 89
imp 756 860
imp 861 89
imp 862 643
imp 855 863
imp 851 864
all 865
all 866
all 867
all 868
all 869
all 870
all 871
s 634
= 251 873
imp 874 89
all 875
imp 876 89
imp 877 306
all 878
all 879
all 880
s 676
* 882 5
s 883
= 780 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 112
= 17 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
imp 897 89
imp 881 898
imp 899 89
imp 900 89
imp 248 901
imp 902 89
imp 903 89
imp 231 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
= 251 805
imp 913 89
all 914
imp 915 89
imp 916 306
all 917
all 918
all 919
* 678 5
s 921
= 780 922
imp 923 89
all 924
imp 925 89
* 1 922
+ 927 112
= 17 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 926 933
imp 934 89
imp 935 89
imp 920 936
imp 937 89
imp 938 89
imp 248 939
imp 940 89
imp 941 89
imp 231 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
s 805
s 951
= 251 952
imp 953 89
all 954
imp 955 89
imp 956 306
all 957
all 958
all 959
+ 112 127
s 961
+ 962 1
s 678
s 964
* 965 5
s 966
= 963 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 961
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 960 981
imp 982 89
imp 983 89
imp 248 984
imp 985 89
imp 986 89
imp 231 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
imp 950 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 912 1001
all 1002
all 1003
imp 912 89
all 1005
imp 1006 89
all 1007
= 251 634
imp 1009 89
all 1010
imp 1011 89
imp 1012 306
all 1013
all 1014
all 1015
imp 794 89
imp 1016 1017
imp 1018 89
imp 1019 89
imp 248 1020
imp 1021 89
imp 1022 89
imp 231 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
all 1034
= 780 218
imp 1036 89
all 1037
imp 1038 89
+ 223 112
= 17 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 1039 1045
imp 1046 89
imp 1047 89
imp 310 1048
imp 1049 89
imp 1050 89
imp 248 1051
imp 1052 89
imp 1053 89
imp 231 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 191
all 1063
= 780 235
imp 1065 89
all 1066
imp 1067 89
+ 240 112
= 17 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1068 1074
imp 1075 89
imp 1076 89
imp 338 1077
imp 1078 89
imp 1079 89
imp 248 1080
imp 1081 89
imp 1082 89
imp 231 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
= 1 51
imp 1091 1092
all 1093
s 873
= 251 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 306
all 1100
all 1101
all 1102
s 882
* 1104 5
s 1105
= 780 1106
imp 1107 89
all 1108
imp 1109 89
* 1 1106
+ 1111 112
= 17 1112
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
imp 1110 1117
imp 1118 89
imp 1119 89
imp 1103 1120
imp 1121 89
imp 1122 89
imp 248 1123
imp 1124 89
imp 1125 89
imp 231 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
= 251 838
imp 1135 89
all 1136
imp 1137 89
imp 1138 306
all 1139
all 1140
all 1141
s 627
* 1143 5
s 1144
= 677 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 127
= 17 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
imp 1158 89
imp 1142 1159
imp 1160 89
imp 1161 89
imp 248 1162
imp 1163 89
imp 1164 89
imp 231 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
s 838
= 251 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 306
all 1179
all 1180
all 1181
s 1143
* 1183 5
s 1184
= 780 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 112
= 17 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1198 89
imp 1182 1199
imp 1200 89
imp 1201 89
imp 248 1202
imp 1203 89
imp 1204 89
imp 231 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
= 17 8
imp 1214 89
imp 1213 1215
imp 1216 89
imp 1217 89
imp 1173 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1134 1226
all 1227
all 1228
= 677 922
imp 1230 89
all 1231
imp 1232 89
+ 927 127
= 17 1234
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 1233 1239
imp 1240 89
imp 1241 89
imp 920 1242
imp 1243 89
imp 1244 89
imp 248 1245
imp 1246 89
imp 1247 89
imp 231 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 950 104
imp 1256 1257
all 1258
all 1259
= 251 951
imp 1261 89
all 1262
imp 1263 89
imp 1264 306
all 1265
all 1266
all 1267
* 964 5
s 1269
= 677 1270
imp 1271 89
all 1272
imp 1273 89
* 1 1270
+ 1275 127
= 17 1276
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1274 1281
imp 1282 89
imp 1283 89
imp 1268 1284
imp 1285 89
imp 1286 89
imp 248 1287
imp 1288 89
imp 1289 89
imp 231 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
= 780 1270
imp 1299 89
all 1300
imp 1301 89
+ 1275 112
= 17 1303
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
imp 1302 1308
imp 1309 89
imp 1310 89
imp 1268 1311
imp 1312 89
imp 1313 89
imp 248 1314
imp 1315 89
imp 1316 89
imp 231 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 104
imp 1298 1326
all 1327
all 1328
imp 1329 89
imp 1260 1330
imp 1331 89
all 1332
all 1260
+ 127 112
s 1335
+ 1336 1
= 1337 967
imp 1338 89
all 1339
imp 1340 89
+ 972 1335
= 17 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1341 1347
imp 1348 89
imp 1349 89
imp 960 1350
imp 1351 89
imp 1352 89
imp 248 1353
imp 1354 89
imp 1355 89
imp 231 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1325 1364
imp 1256 1365
all 1366
all 1367
all 1368
+ 678 1
= 1370 1145
imp 1371 89
all 1372
imp 1373 89
+ 1150 262
= 17 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1374 1380
imp 1381 89
imp 1382 89
imp 1142 1383
imp 1384 89
imp 1385 89
imp 248 1386
imp 1387 89
imp 1388 89
imp 231 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
= 677 1185
imp 1398 89
all 1399
imp 1400 89
+ 1190 127
= 17 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 1409 89
imp 1182 1410
imp 1411 89
imp 1412 89
imp 248 1413
imp 1414 89
imp 1415 89
imp 231 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
s 1174
= 251 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 306
all 1430
all 1431
all 1432
s 1183
* 1434 5
s 1435
= 780 1436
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
imp 248 1453
imp 1454 89
imp 1455 89
imp 231 1456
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
= 17 0
imp 1473 89
hyp
= 112 193
imp 1476 89
all 1477
spec 198 17 1475
mp 1474 1479 1475
spec 1034 1 1475
spec 130 1 1475
+ 127 5
= 1483 1
+ 1 112
= 1 112
= 1370 1106
imp 1487 89
all 1488
imp 1489 89
+ 1111 262
= 17 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1490 1496
imp 1497 89
imp 1498 89
imp 1103 1499
imp 1500 89
imp 1501 89
imp 248 1502
imp 1503 89
imp 1504 89
imp 231 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
+ 1143 1
= 1514 884
imp 1515 89
all 1516
imp 1517 89
+ 889 627
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 1526 89
imp 881 1527
imp 1528 89
imp 1529 89
imp 248 1530
imp 1531 89
imp 1532 89
imp 231 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
+ 873 1
= 1542 1270
imp 1543 89
all 1544
imp 1545 89
+ 1275 634
= 17 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 1546 1552
imp 1553 89
imp 1554 89
imp 1268 1555
imp 1556 89
imp 1557 89
imp 248 1558
imp 1559 89
imp 1560 89
imp 231 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
= 780 967
imp 1570 89
all 1571
imp 1572 89
+ 972 112
= 17 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
imp 1573 1579
imp 1580 89
imp 1581 89
imp 960 1582
imp 1583 89
imp 1584 89
imp 248 1585
imp 1586 89
imp 1587 89
imp 231 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
+ 5 127
= 1 1597
imp 1596 1598
imp 1569 1599
imp 1256 1600
v n10
= 251 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 306
all 1607
all 1608
all 1609
* 873 5
s 1611
= 1370 1612
imp 1613 89
all 1614
imp 1615 89
* 1 1612
+ 1617 262
= 17 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1616 1623
imp 1624 89
imp 1625 89
imp 1610 1626
imp 1627 89
imp 1628 89
imp 248 1629
imp 1630 89
imp 1631 89
imp 231 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
s 1602
= 251 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 306
all 1646
all 1647
all 1648
* 1095 5
s 1650
= 677 1651
imp 1652 89
all 1653
imp 1654 89
* 1 1651
+ 1656 127
= 17 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1655 1662
imp 1663 89
imp 1664 89
imp 1649 1665
imp 1666 89
imp 1667 89
imp 248 1668
imp 1669 89
imp 1670 89
imp 231 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
s 1641
= 251 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 306
all 1685
all 1686
all 1687
s 1095
* 1689 5
s 1690
= 780 1691
imp 1692 89
all 1693
imp 1694 89
* 1 1691
+ 1696 112
= 17 1697
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 1695 1702
imp 1703 89
imp 1704 89
imp 1688 1705
imp 1706 89
imp 1707 89
imp 248 1708
imp 1709 89
imp 1710 89
imp 231 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 1465
imp 1679 1720
imp 1640 1721
all 1722
all 1723
spec 1471 5 1475
spec 1724 1 1725
spec 1469 112 1726
spec 1601 17 1727
mp 1031 1728 1475
= 251 627
imp 1730 89
all 1731
imp 1732 89
imp 1733 306
all 1734
all 1735
all 1736
* 249 5
s 1738
= 1542 1739
imp 1740 89
all 1741
imp 1742 89
* 1 1739
+ 1744 634
= 17 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1743 1750
imp 1751 89
imp 1752 89
imp 1737 1753
imp 1754 89
imp 1755 89
imp 248 1756
imp 1757 89
imp 1758 89
imp 231 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
subst 1767 127 6 1475 1475
mp 1541 1729 1768
= 1514 1739
imp 1770 89
all 1771
imp 1772 89
+ 1744 627
= 17 1774
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
imp 1773 1779
imp 1780 89
imp 1781 89
imp 1737 1782
imp 1783 89
imp 1784 89
imp 248 1785
imp 1786 89
imp 1787 89
imp 231 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
s 6
= 678 193
refl 676
law 1799
subst 1798 127 6 1475 1800
subst 1796 676 1797 1801 1475
mp 1513 1769 1802
refl 17
law 1804
subst 1486 17 1485 1803 1805
+ 1 127
= 128 1807
spec 15 112 1475
spec 1808 1 1809
subst 1484 1485 17 1806 1810
mp 114 1482 1811
intro 1812
mp 132 1475 1813
intro 1814
gen 1815
mp 1033 1481 1816
intro 1817
dne 1818
mp 117 1475 1819
intro 1820
gen 1821
mp 1478 1480 1822
intro 1823
dne 1824
mp 108 1475 1825
intro 1826
= 1 17
= 677 218
imp 1829 89
all 1830
imp 1831 89
+ 223 127
= 17 1833
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
imp 1832 1838
imp 1839 89
imp 1840 89
imp 310 1841
imp 1842 89
imp 1843 89
imp 248 1844
imp 1845 89
imp 1846 89
imp 231 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
spec 1063 5 1475
= 1370 1739
imp 1857 89
all 1858
imp 1859 89
+ 1744 262
= 17 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
imp 1860 1866
imp 1867 89
imp 1868 89
imp 1737 1869
imp 1870 89
imp 1871 89
imp 248 1872
imp 1873 89
imp 1874 89
imp 231 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
subst 1883 17 0 1475 1475
mp 1855 1856 1884
refl 5
law 1886
subst 1828 5 0 1885 1887
spec 97 1 1475
subst 204 0 5 1888 1889
mp 108 1475 1890
intro 1891
mp 1474 1827 1892
intro 1893
dne 1894
intro 1895
intro 1896
gen 1897
gen 1898
gen 1899
intro 1900
+ 262 127
s 1902
+ 1903 1
= 1904 1436
imp 1905 89
all 1906
imp 1907 89
+ 1441 1902
= 17 1909
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
imp 1908 1914
imp 1915 89
imp 1916 89
imp 1433 1917
imp 1918 89
imp 1919 89
imp 248 1920
imp 1921 89
imp 1922 89
imp 231 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
= 677 1691
imp 1932 89
all 1933
imp 1934 89
+ 1696 127
= 17 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
imp 1935 1941
imp 1942 89
imp 1943 89
imp 1688 1944
imp 1945 89
imp 1946 89
imp 248 1947
imp 1948 89
imp 1949 89
imp 231 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1719 104
imp 1958 1959
v n11
s 1961
s 1962
= 251 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 306
all 1968
all 1969
all 1970
s 952
* 1972 5
s 1973
= 677 1974
imp 1975 89
all 1976
imp 1977 89
* 1 1974
+ 1979 127
= 17 1980
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 1978 1985
imp 1986 89
imp 1987 89
imp 1971 1988
imp 1989 89
imp 1990 89
imp 248 1991
imp 1992 89
imp 1993 89
imp 231 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
= 780 1974
imp 2003 89
all 2004
imp 2005 89
+ 1979 112
= 17 2007
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
imp 2006 2012
imp 2013 89
imp 2014 89
imp 1971 2015
imp 2016 89
imp 2017 89
imp 248 2018
imp 2019 89
imp 2020 89
imp 231 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 104
imp 2002 2030
all 2031
spec 1260 250 1475
spec 2032 1 2033
spec 1960 18 2034
mp 1464 2035 1475
= 1514 1612
imp 2037 89
all 2038
imp 2039 89
+ 1617 627
= 17 2041
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
imp 2040 2046
imp 2047 89
imp 2048 89
imp 1610 2049
imp 2050 89
imp 2051 89
imp 248 2052
imp 2053 89
imp 2054 89
imp 231 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
= 780 1651
imp 2064 89
all 2065
imp 2066 89
+ 1656 112
= 17 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2067 2073
imp 2074 89
imp 2075 89
imp 1649 2076
imp 2077 89
imp 2078 89
imp 248 2079
imp 2080 89
imp 2081 89
imp 231 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
+ 627 112
s 2091
+ 2092 1
= 2093 1691
imp 2094 89
all 2095
imp 2096 89
+ 1696 2091
= 17 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 2097 2103
imp 2104 89
imp 2105 89
imp 1688 2106
imp 2107 89
imp 2108 89
imp 248 2109
imp 2110 89
imp 2111 89
imp 231 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2090 2120
imp 2063 2121
= 251 1961
imp 2123 89
all 2124
imp 2125 89
imp 2126 306
all 2127
all 2128
all 2129
* 951 5
s 2131
= 677 2132
imp 2133 89
all 2134
imp 2135 89
* 1 2132
+ 2137 127
= 17 2138
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
imp 2136 2143
imp 2144 89
imp 2145 89
imp 2130 2146
imp 2147 89
imp 2148 89
imp 248 2149
imp 2150 89
imp 2151 89
imp 231 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
= 251 1962
imp 2161 89
all 2162
imp 2163 89
imp 2164 306
all 2165
all 2166
all 2167
* 952 5
s 2169
= 780 2170
imp 2171 89
all 2172
imp 2173 89
* 1 2170
+ 2175 112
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
imp 248 2187
imp 2188 89
imp 2189 89
imp 231 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
= 1337 1974
imp 2199 89
all 2200
imp 2201 89
+ 1979 1335
= 17 2203
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 2202 2208
imp 2209 89
imp 2210 89
imp 1971 2211
imp 2212 89
imp 2213 89
imp 248 2214
imp 2215 89
imp 2216 89
imp 231 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2198 2225
imp 2160 2226
all 2227
spec 1368 112 1475
spec 2228 17 2229
spec 2122 5 2230
mp 1397 2231 1475
mp 1424 2232 1475
mp 1931 2036 2233
intro 2234
intro 2235
intro 2236
gen 2237
gen 2238
gen 2239
gen 2240
mp 1472 1901 2241
intro 2242
= 780 1145
imp 2244 89
all 2245
imp 2246 89
+ 1150 112
= 17 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2247 2253
imp 2254 89
imp 2255 89
imp 1142 2256
imp 2257 89
imp 2258 89
imp 248 2259
imp 2260 89
imp 2261 89
imp 231 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
= 963 1436
imp 2271 89
all 2272
imp 2273 89
+ 1441 961
= 17 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2274 2280
imp 2281 89
imp 2282 89
imp 1433 2283
imp 2284 89
imp 2285 89
imp 248 2286
imp 2287 89
imp 2288 89
imp 231 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 2270 2298
imp 2299 89
imp 2300 89
all 2301
= 780 1612
imp 2303 89
all 2304
imp 2305 89
+ 1617 112
= 17 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2306 2312
imp 2313 89
imp 2314 89
imp 1610 2315
imp 2316 89
imp 2317 89
imp 248 2318
imp 2319 89
imp 2320 89
imp 231 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
= 963 1691
imp 2330 89
all 2331
imp 2332 89
+ 1696 961
= 17 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2333 2339
imp 2340 89
imp 2341 89
imp 1688 2342
imp 2343 89
imp 2344 89
imp 248 2345
imp 2346 89
imp 2347 89
imp 231 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2329 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 1213 2362
spec 1003 17 1475
spec 2363 1 2364
mp 1325 2365 1475
+ 112 262
s 2367
+ 2368 1
= 2369 1691
imp 2370 89
all 2371
imp 2372 89
+ 1696 2367
= 17 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2373 2379
imp 2380 89
imp 2381 89
imp 1688 2382
imp 2383 89
imp 2384 89
imp 248 2385
imp 2386 89
imp 2387 89
imp 231 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
= 677 1612
imp 2397 89
all 2398
imp 2399 89
+ 1617 127
= 17 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2400 2406
imp 2407 89
imp 2408 89
imp 1610 2409
imp 2410 89
imp 2411 89
imp 248 2412
imp 2413 89
imp 2414 89
imp 231 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2329 104
imp 2423 2424
= 780 2132
imp 2426 89
all 2427
imp 2428 89
+ 2137 112
= 17 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 2429 2435
imp 2436 89
imp 2437 89
imp 2130 2438
imp 2439 89
imp 2440 89
imp 248 2441
imp 2442 89
imp 2443 89
imp 231 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 104
imp 2160 2453
all 2454
spec 1260 112 1475
spec 2455 1 2456
spec 2425 17 2457
mp 2270 1475 1475
intro 2459
intro 2460
mp 2299 1475 2461
intro 2462
dne 2463
mp 2270 2458 2464
mp 1397 2465 1475
mp 2297 1475 1475
intro 2467
intro 2468
mp 2299 1475 2469
intro 2470
dne 2471
subst 2396 1 17 2466 2472
mp 1931 1475 2473
intro 2474
gen 2475
mp 2302 2366 2476
intro 2477
dne 2478
intro 2479
intro 2480
gen 2481
gen 2482
gen 2483
mp 1369 2243 2484
intro 2485
spec 1332 1 1475
mp 1260 1475 1475
intro 2488
intro 2489
mp 1331 2487 2490
intro 2491
dne 2492
gen 2493
mp 1334 2486 2494
intro 2495
= 677 967
imp 2497 89
all 2498
imp 2499 89
+ 972 127
= 17 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 2500 2506
imp 2507 89
imp 2508 89
imp 960 2509
imp 2510 89
imp 2511 89
imp 248 2512
imp 2513 89
imp 2514 89
imp 231 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 1596 104
imp 2523 2524
all 2525
all 2526
imp 2527 89
imp 1329 2528
imp 2529 89
imp 1332 2530
all 2531
imp 1062 104
imp 1855 2533
all 2534
all 2535
= 677 235
imp 2537 89
all 2538
imp 2539 89
+ 240 127
= 17 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2540 2546
imp 2547 89
imp 2548 89
imp 338 2549
imp 2550 89
imp 2551 89
imp 248 2552
imp 2553 89
imp 2554 89
imp 231 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 1091 104
imp 2563 2564
all 2565
all 2566
imp 2567 89
imp 2536 2568
imp 2569 89
ind 1332
= 17 1
= 1 5
spec 1063 1 1475
mp 1062 2574 1475
refl 1
law 2576
subst 2573 1 0 2575 2577
mp 1855 1856 1475
subst 2572 0 1 2578 2579
intro 2580
intro 2581
gen 2582
gen 2583
mp 2536 1475 2584
spec 1093 1 1475
mp 1091 2586 1475
subst 2573 1 51 2587 2577
spec 1093 5 1475
mp 2563 2589 1475
subst 2572 51 1 2588 2590
intro 2591
intro 2592
gen 2593
gen 2594
mp 2567 2585 2595
intro 2596
mp 2570 2571 2597
mp 1329 1475 1475
intro 2599
intro 2600
mp 1331 1475 2601
intro 2602
dne 2603
mp 1329 1475 2604
= 112 8
imp 2606 89
imp 2090 2607
imp 2608 89
imp 2609 89
imp 2423 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2198 1215
imp 2618 89
imp 2619 89
imp 2160 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 1464 2628
spec 1228 17 1475
spec 2629 5 2630
mp 2523 2631 1475
= 112 17
v n12
= 251 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 306
all 2639
all 2640
all 2641
* 1174 5
s 2643
= 677 2644
imp 2645 89
all 2646
imp 2647 89
* 1 2644
+ 2649 127
= 17 2650
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
imp 2648 2655
imp 2656 89
imp 2657 89
imp 2642 2658
imp 2659 89
imp 2660 89
imp 248 2661
imp 2662 89
imp 2663 89
imp 231 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
s 2634
= 251 2673
imp 2674 89
all 2675
imp 2676 89
imp 2677 306
all 2678
all 2679
all 2680
* 1425 5
s 2682
= 780 2683
imp 2684 89
all 2685
imp 2686 89
* 1 2683
+ 2688 112
= 17 2689
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 2687 2694
imp 2695 89
imp 2696 89
imp 2681 2697
imp 2698 89
imp 2699 89
imp 248 2700
imp 2701 89
imp 2702 89
imp 231 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
= 127 8
imp 2712 89
imp 2711 2713
imp 2714 89
imp 2715 89
imp 2672 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
= 1370 1691
imp 2724 89
all 2725
imp 2726 89
+ 1696 262
= 17 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2727 2733
imp 2734 89
imp 2735 89
imp 1688 2736
imp 2737 89
imp 2738 89
imp 248 2739
imp 2740 89
imp 2741 89
imp 231 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
v n13
= 251 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 306
all 2756
all 2757
all 2758
* 1641 5
s 2760
= 677 2761
imp 2762 89
all 2763
imp 2764 89
* 1 2761
+ 2766 127
= 17 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2765 2772
imp 2773 89
imp 2774 89
imp 2759 2775
imp 2776 89
imp 2777 89
imp 248 2778
imp 2779 89
imp 2780 89
imp 231 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
s 2751
= 251 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 306
all 2795
all 2796
all 2797
* 1680 5
s 2799
= 780 2800
imp 2801 89
all 2802
imp 2803 89
* 1 2800
+ 2805 112
= 17 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 2804 2811
imp 2812 89
imp 2813 89
imp 2798 2814
imp 2815 89
imp 2816 89
imp 248 2817
imp 2818 89
imp 2819 89
imp 231 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 1215
imp 2829 89
imp 2830 89
imp 2789 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2029 2839
spec 1228 127 1475
spec 2840 17 2841
mp 2750 2842 1475
= 127 112
= 262 127
= 627 1
+ 112 17
= 1335 1
= 1 262
refl 127
law 2850
subst 2849 127 8 1475 2851
= 1485 18
= 1 127
= 1514 2644
imp 2855 89
all 2856
imp 2857 89
+ 2649 627
= 17 2859
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 2858 2864
imp 2865 89
imp 2866 89
imp 2642 2867
imp 2868 89
imp 2869 89
imp 248 2870
imp 2871 89
imp 2872 89
imp 231 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
= 1542 2761
imp 2882 89
all 2883
imp 2884 89
+ 2766 634
= 17 2886
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
imp 2885 2891
imp 2892 89
imp 2893 89
imp 2759 2894
imp 2895 89
imp 2896 89
imp 248 2897
imp 2898 89
imp 2899 89
imp 231 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
= 780 2761
imp 2909 89
all 2910
imp 2911 89
+ 2766 112
= 17 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2912 2918
imp 2919 89
imp 2920 89
imp 2759 2921
imp 2922 89
imp 2923 89
imp 248 2924
imp 2925 89
imp 2926 89
imp 231 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
= 127 1
imp 2935 2936
imp 2908 2937
v n14
= 251 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 306
all 2944
all 2945
all 2946
* 1962 5
s 2948
= 677 2949
imp 2950 89
all 2951
imp 2952 89
* 1 2949
+ 2954 127
= 17 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2953 2960
imp 2961 89
imp 2962 89
imp 2947 2963
imp 2964 89
imp 2965 89
imp 248 2966
imp 2967 89
imp 2968 89
imp 231 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
= 780 2949
imp 2978 89
all 2979
imp 2980 89
+ 2954 112
= 17 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2981 2987
imp 2988 89
imp 2989 89
imp 2947 2990
imp 2991 89
imp 2992 89
imp 248 2993
imp 2994 89
imp 2995 89
imp 231 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 104
imp 2977 3005
all 3006
all 3007
s 2939
= 251 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 306
all 3014
all 3015
all 3016
* 1963 5
s 3018
= 677 3019
imp 3020 89
all 3021
imp 3022 89
* 1 3019
+ 3024 127
= 17 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 3023 3030
imp 3031 89
imp 3032 89
imp 3017 3033
imp 3034 89
imp 3035 89
imp 248 3036
imp 3037 89
imp 3038 89
imp 231 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
= 780 3019
imp 3048 89
all 3049
imp 3050 89
+ 3024 112
= 17 3052
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
imp 3051 3057
imp 3058 89
imp 3059 89
imp 3017 3060
imp 3061 89
imp 3062 89
imp 248 3063
imp 3064 89
imp 3065 89
imp 231 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 104
imp 3047 3075
all 3076
all 3077
imp 3078 89
imp 3008 3079
mp 3008 1475 1475
intro 3081
intro 3082
mp 3080 1475 3083
intro 3084
dne 3085
spec 3007 112 3086
spec 2938 5 3087
mp 2881 3088 1475
mp 2672 3089 1475
refl 112
law 3091
subst 2854 112 5 3090 3092
= 25 18
= 1370 2683
imp 3095 89
all 3096
imp 3097 89
+ 2688 262
= 17 3099
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
imp 3098 3104
imp 3105 89
imp 3106 89
imp 2681 3107
imp 3108 89
imp 3109 89
imp 248 3110
imp 3111 89
imp 3112 89
imp 231 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
= 1514 2800
imp 3122 89
all 3123
imp 3124 89
+ 2805 627
= 17 3126
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 3125 3131
imp 3132 89
imp 3133 89
imp 2798 3134
imp 3135 89
imp 3136 89
imp 248 3137
imp 3138 89
imp 3139 89
imp 231 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
= 112 1
imp 2828 3149
imp 3148 3150
mp 3078 1475 1475
intro 3152
intro 3153
mp 3080 1475 3154
intro 3155
dne 3156
spec 3077 17 3157
spec 3151 1 3158
mp 3121 3159 1475
mp 2711 3160 1475
subst 1486 17 1 3161 1805
refl 8
law 3163
subst 3094 1 17 3162 3164
subst 2853 5 112 3093 3165
subst 2848 8 127 2852 3166
subst 2846 2847 127 3167 1475
intro 3168
mp 2712 1475 1475
intro 3170
intro 3171
mp 2714 1475 3172
intro 3173
dne 3174
mp 2712 3169 3175
intro 3176
mp 2711 1475 1475
intro 3178
intro 3179
mp 2714 1475 3180
intro 3181
dne 3182
mp 2711 3177 3183
intro 3184
mp 2715 1475 1475
intro 3186
intro 3187
mp 2717 1475 3188
intro 3189
dne 3190
mp 2715 3185 3191
intro 3192
mp 2672 1475 1475
intro 3194
intro 3195
mp 2717 1475 3196
intro 3197
dne 3198
mp 2672 3193 3199
intro 3200
mp 2718 3201 1475
mp 2845 1475 3202
intro 3203
gen 3204
mp 2720 1475 3205
intro 3206
dne 3207
mp 2844 1475 3208
intro 3209
gen 3210
mp 2723 2843 3211
intro 3212
dne 3213
intro 3214
mp 2606 1475 1475
intro 3216
intro 3217
mp 2608 1475 3218
intro 3219
dne 3220
mp 2606 3215 3221
intro 3222
mp 2090 1475 1475
intro 3224
intro 3225
mp 2608 1475 3226
intro 3227
dne 3228
mp 2090 3223 3229
intro 3230
mp 2609 1475 1475
intro 3232
intro 3233
mp 2611 1475 3234
intro 3235
dne 3236
mp 2609 3231 3237
intro 3238
mp 2423 1475 1475
intro 3240
intro 3241
mp 2611 1475 3242
intro 3243
dne 3244
mp 2423 3239 3245
intro 3246
mp 2612 3247 1475
mp 2633 1475 3248
intro 3249
gen 3250
mp 2614 1475 3251
intro 3252
dne 3253
mp 37 1475 3254
intro 3255
gen 3256
mp 2617 2632 3257
intro 3258
dne 3259
intro 3260
intro 3261
gen 3262
gen 3263
mp 2527 2605 3264
intro 3265
intro 3266
gen 3267
mp 2532 2598 3268
mp 1333 2496 3269
intro 3270
imp 2617 89
imp 2198 2713
imp 3273 89
imp 3274 89
imp 2160 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
* 678 17
s 3284
= 7 3285
imp 3286 89
all 3287
imp 3288 89
* 1 3285
+ 3290 5
= 112 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3289 3296
imp 3297 89
imp 3298 89
all 3299
= 262 388
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
imp 377 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
all 3310
spec 405 5 1475
spec 3311 1 3312
spec 403 112 3313
= 262 8
imp 3315 89
imp 2711 3316
imp 3317 89
imp 3318 89
imp 2672 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
* 1183 112
s 3328
= 7 3329
imp 3330 89
all 3331
imp 3332 89
* 1 3329
+ 3334 5
= 127 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3333 3340
imp 3341 89
imp 3342 89
all 3343
imp 862 89
all 3345
imp 3346 89
= 627 388
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 377 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
all 3357
spec 405 17 1475
spec 3358 5 3359
spec 3347 676 3360
= 627 8
imp 3362 89
imp 2828 3363
imp 3364 89
imp 3365 89
imp 2789 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
= 1370 2644
imp 3375 89
all 3376
imp 3377 89
+ 2649 262
= 17 3379
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
imp 3378 3384
imp 3385 89
imp 3386 89
imp 2642 3387
imp 3388 89
imp 3389 89
imp 248 3390
imp 3391 89
imp 3392 89
imp 231 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
= 262 25
imp 3402 89
imp 2711 3403
imp 3404 89
imp 3405 89
imp 3401 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
spec 3372 5 1475
spec 3409 1 1475
= 262 224
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 222 3418
imp 3419 89
= 262 241
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 239 3425
imp 3426 89
= 805 264
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 261 3432
imp 3433 89
= 805 279
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 277 3439
imp 3440 89
= 805 297
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 295 3446
imp 3447 89
imp 3441 3448
imp 3434 3449
imp 1606 3450
all 3451
all 3452
all 3453
= 262 2307
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 2306 3459
imp 3460 89
imp 3461 89
imp 3454 3462
imp 3463 89
imp 3464 89
imp 3427 3465
imp 3466 89
imp 3467 89
imp 3420 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
spec 2158 112 1475
* 51 112
s 3475
= 216 3476
imp 3477 89
all 3478
imp 3479 89
* 1 3476
+ 3481 0
= 127 3482
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
imp 3480 3487
imp 3488 89
* 232 112
s 3490
= 233 3491
imp 3492 89
all 3493
imp 3494 89
* 1 3491
+ 3496 51
= 127 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3495 3502
imp 3503 89
* 249 627
s 3505
= 169 3506
imp 3507 89
all 3508
imp 3509 89
* 1 3506
+ 3511 17
= 634 3512
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 3510 3517
imp 3518 89
* 250 627
s 3520
= 7 3521
imp 3522 89
all 3523
imp 3524 89
* 1 3521
+ 3526 5
= 634 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 3525 3532
imp 3533 89
* 289 627
s 3535
= 288 3536
imp 3537 89
all 3538
imp 3539 89
* 1 3536
+ 3541 18
= 634 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3540 3547
imp 3548 89
imp 3534 3549
imp 3519 3550
imp 1138 3551
all 3552
all 3553
all 3554
* 1143 112
s 3556
= 169 3557
imp 3558 89
all 3559
imp 3560 89
* 1 3557
+ 3562 17
= 127 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3561 3568
imp 3569 89
imp 3570 89
imp 3555 3571
imp 3572 89
imp 3573 89
imp 3504 3574
imp 3575 89
imp 3576 89
imp 3489 3577
imp 3578 89
spec 3471 17 1475
mp 3489 1475 1475
mp 3504 1475 1475
+ 882 1
= 3583 1680
imp 3584 89
all 3585
imp 3586 89
* 676 634
s 3588
= 780 3589
imp 3590 89
all 3591
imp 3592 89
* 1 3589
+ 3594 112
= 805 3595
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 3593 3600
imp 3601 89
* 882 634
s 3603
= 7 3604
imp 3605 89
all 3606
imp 3607 89
* 1 3604
+ 3609 5
= 805 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3608 3615
imp 3616 89
s 135
+ 3618 1
* 1104 634
s 3620
= 3619 3621
imp 3622 89
all 3623
imp 3624 89
* 1 3621
+ 3626 135
= 805 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 3625 3632
imp 3633 89
imp 3617 3634
imp 3602 3635
imp 3587 3636
+ 964 1
= 3638 1963
imp 3639 89
all 3640
imp 3641 89
* 678 805
s 3643
= 169 3644
imp 3645 89
all 3646
imp 3647 89
* 1 3644
+ 3649 17
= 838 3650
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 3648 3655
imp 3656 89
* 964 805
s 3658
= 7 3659
imp 3660 89
all 3661
imp 3662 89
* 1 3659
+ 3664 5
= 838 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 3663 3670
imp 3671 89
* 965 805
s 3673
= 288 3674
imp 3675 89
all 3676
imp 3677 89
* 1 3674
+ 3679 18
= 838 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 3678 3685
imp 3686 89
imp 3672 3687
imp 3657 3688
imp 3642 3689
all 3690
s 2673
= 251 3692
imp 3693 89
all 3694
imp 3695 89
* 249 838
s 3697
= 169 3698
imp 3699 89
all 3700
imp 3701 89
* 1 3698
+ 3703 17
= 1602 3704
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
imp 3702 3709
imp 3710 89
* 250 838
s 3712
= 7 3713
imp 3714 89
all 3715
imp 3716 89
* 1 3713
+ 3718 5
= 1602 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3717 3724
imp 3725 89
* 289 838
s 3727
= 288 3728
imp 3729 89
all 3730
imp 3731 89
* 1 3728
+ 3733 18
= 1602 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3732 3739
imp 3740 89
imp 3726 3741
imp 3711 3742
imp 3696 3743
all 3744
all 3745
spec 3746 17 1475
spec 3691 5 3747
spec 3637 1 3748
+ 838 1
= 3750 1425
imp 3751 89
all 3752
imp 3753 89
= 3583 1602
imp 3755 89
all 3756
imp 3757 89
+ 1602 1
= 3759 5
imp 3760 89
all 3761
imp 3762 89
= 3583 5
imp 3764 89
all 3765
imp 3766 89
imp 3763 3767
imp 3758 3768
= 3638 17
imp 3770 89
all 3771
imp 3772 89
= 3638 5
imp 3774 89
all 3775
imp 3776 89
imp 108 3777
imp 3773 3778
all 3779
s 168
spec 125 3781 1475
spec 3780 805 3782
spec 3769 952 3783
mp 1138 3784 1475
+ 1174 1
= 3786 1425
imp 3787 89
all 3788
imp 3789 89
= 3750 1174
imp 3791 89
all 3792
imp 3793 89
= 3759 1641
imp 3795 89
all 3796
imp 3797 89
+ 1641 1
= 3799 5
imp 3800 89
all 3801
imp 3802 89
imp 3803 3763
imp 3798 3804
+ 1961 1
= 3806 17
imp 3807 89
all 3808
imp 3809 89
= 3806 5
imp 3811 89
all 3812
imp 3813 89
imp 108 3814
imp 3810 3815
all 3816
spec 125 805 1475
spec 3817 951 3818
spec 3805 952 3819
spec 102 805 1475
mp 3794 3820 3821
= 3786 1174
imp 3823 89
all 3824
imp 3825 89
= 3799 1641
imp 3827 89
all 3828
imp 3829 89
imp 3803 3803
imp 3830 3831
+ 1962 1
= 3833 17
imp 3834 89
all 3835
imp 3836 89
= 3833 5
imp 3838 89
all 3839
imp 3840 89
imp 108 3841
imp 3837 3842
all 3843
spec 125 951 1475
spec 3844 951 3845
spec 3832 952 3846
spec 92 951 1475
mp 3826 3847 3848
spec 102 951 1475
mp 3790 3849 3850
mp 3790 3822 3851
mp 3754 3785 3852
mp 1429 3749 3853
mp 3519 3854 1475
mp 3534 3855 1475
intro 3856
intro 3857
intro 3858
gen 3859
gen 3860
gen 3861
mp 3555 1475 3862
mp 3570 3863 1475
intro 3864
mp 3573 3582 3865
intro 3866
mp 3576 3581 3867
intro 3868
mp 3579 3580 3869
intro 3870
mp 3473 3474 3871
intro 3872
mp 2160 1475 3873
imp 1645 3450
all 3875
all 3876
all 3877
= 169 1651
imp 3879 89
all 3880
imp 3881 89
+ 1656 17
= 262 3883
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 3882 3888
imp 3889 89
imp 3890 89
imp 3878 3891
imp 3892 89
imp 3893 89
imp 3427 3894
imp 3895 89
imp 3896 89
imp 3420 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
spec 2196 112 1475
imp 1178 3551
all 3904
all 3905
all 3906
imp 3907 3343
imp 3908 89
imp 3909 89
imp 3504 3910
imp 3911 89
imp 3912 89
imp 3489 3913
imp 3914 89
spec 3900 17 1475
= 3583 1641
imp 3917 89
all 3918
imp 3919 89
imp 3803 3767
imp 3920 3921
spec 3780 951 3782
spec 3922 952 3923
mp 1178 3924 1475
mp 3790 3925 3850
mp 1429 3749 3926
mp 3519 3927 1475
mp 3534 3928 1475
intro 3929
intro 3930
intro 3931
gen 3932
gen 3933
gen 3934
mp 3907 1475 3935
mp 3342 3936 1475
intro 3937
mp 3909 3582 3938
intro 3939
mp 3912 3581 3940
intro 3941
mp 3915 3916 3942
intro 3943
mp 3902 3903 3944
intro 3945
mp 2198 1475 3946
* 1434 112
s 3948
= 288 3949
imp 3950 89
all 3951
imp 3952 89
* 1 3949
+ 3954 18
= 127 3955
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 3953 3960
imp 3961 89
= 1370 3949
imp 3963 89
all 3964
imp 3965 89
+ 3954 262
= 127 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
imp 3966 3972
imp 3973 89
* 1689 127
s 3975
= 1514 3976
imp 3977 89
all 3978
imp 3979 89
* 1 3976
+ 3981 627
= 262 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
imp 3980 3987
imp 3988 89
= 7 3976
imp 3990 89
all 3991
imp 3992 89
+ 3981 5
= 262 3994
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3993 3999
imp 4000 89
= 262 1
imp 4001 4002
imp 3989 4003
* 1972 262
s 4005
= 169 4006
imp 4007 89
all 4008
imp 4009 89
* 1 4006
+ 4011 17
= 627 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 4010 4017
imp 4018 89
= 7 4006
imp 4020 89
all 4021
imp 4022 89
+ 4011 5
= 627 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4023 4029
imp 4030 89
imp 4031 104
imp 4019 4032
all 4033
= 7 3506
imp 4035 89
all 4036
imp 4037 89
+ 3511 5
= 634 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 4038 4044
imp 4045 89
imp 4046 104
imp 3519 4047
all 4048
all 4049
= 805 732
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 731 4055
imp 4056 89
imp 4057 104
imp 3434 4058
all 4059
all 4060
all 4061
spec 745 112 1475
spec 4062 17 4063
spec 4050 964 4064
spec 4034 127 4065
spec 4004 8 4066
mp 3974 4067 1475
+ 1183 1
= 4069 1183
imp 4070 89
all 4071
imp 4072 89
+ 1095 1
= 4074 1095
imp 4075 89
all 4076
imp 4077 89
* 873 127
s 4079
= 780 4080
imp 4081 89
all 4082
imp 4083 89
* 1 4080
+ 4085 112
= 262 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
imp 4084 4091
imp 4092 89
* 1095 127
s 4094
= 7 4095
imp 4096 89
all 4097
imp 4098 89
* 1 4095
+ 4100 5
= 262 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
imp 4099 4106
imp 4107 89
= 3619 3976
imp 4109 89
all 4110
imp 4111 89
+ 3981 135
= 262 4113
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
imp 4112 4118
imp 4119 89
imp 4108 4120
imp 4093 4121
imp 4078 4122
+ 952 1
= 4124 952
imp 4125 89
all 4126
imp 4127 89
* 951 262
s 4129
= 169 4130
imp 4131 89
all 4132
imp 4133 89
* 1 4130
+ 4135 17
= 627 4136
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
imp 4134 4141
imp 4142 89
* 952 262
s 4144
= 7 4145
imp 4146 89
all 4147
imp 4148 89
* 1 4145
+ 4150 5
= 627 4151
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 4149 4156
imp 4157 89
= 288 4006
imp 4159 89
all 4160
imp 4161 89
+ 4011 18
= 627 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 4162 4168
imp 4169 89
imp 4158 4170
imp 4143 4171
imp 4128 4172
all 4173
imp 1429 3551
all 4175
all 4176
spec 4177 262 1475
spec 4174 5 4178
spec 4123 1 4179
spec 92 964 1475
mp 4073 4180 4181
mp 3570 4182 1475
mp 3342 4183 1475
mp 3962 4068 4184
mp 2712 3947 4185
intro 4186
mp 3274 3874 4187
intro 4188
mp 3277 3413 4189
intro 4190
mp 3411 3412 4191
intro 4192
mp 3374 1475 4193
intro 4194
gen 4195
mp 3344 3361 4196
intro 4197
dne 4198
mp 3327 1475 4199
intro 4200
gen 4201
mp 3300 3314 4202
intro 4203
dne 4204
intro 4205
mp 1119 1475 1475
intro 4207
intro 4208
mp 1121 1475 4209
intro 4210
dne 4211
mp 1119 4206 4212
intro 4213
mp 1103 1475 1475
intro 4215
intro 4216
mp 1121 1475 4217
intro 4218
dne 4219
mp 1103 4214 4220
intro 4221
mp 1122 1475 1475
intro 4223
intro 4224
mp 1124 1475 4225
intro 4226
dne 4227
mp 1122 4222 4228
intro 4229
mp 248 1475 1475
intro 4231
intro 4232
mp 1124 1475 4233
intro 4234
dne 4235
mp 248 4230 4236
intro 4237
mp 1125 1475 1475
intro 4239
intro 4240
mp 1127 1475 4241
intro 4242
dne 4243
mp 1125 4238 4244
intro 4245
mp 231 1475 1475
intro 4247
intro 4248
mp 1127 1475 4249
intro 4250
dne 4251
mp 231 4246 4252
intro 4253
mp 1128 4254 1475
mp 3283 1475 4255
intro 4256
gen 4257
mp 1130 1475 4258
intro 4259
dne 4260
mp 3272 1475 4261
intro 4262
gen 4263
mp 1133 1475 4264
intro 4265
dne 4266
intro 4267
gen 4268
gen 4269
mp 1229 3271 4270
intro 4271
= 5 51
= 17 51
* 232 17
s 4275
= 677 4276
imp 4277 89
all 4278
imp 4279 89
* 1 4276
+ 4281 127
= 112 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4280 4287
imp 4288 89
= 7 4276
imp 4290 89
all 4291
imp 4292 89
+ 4281 5
= 112 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4293 4299
imp 4300 89
imp 4301 3149
imp 4289 4302
= 169 3491
imp 4304 89
all 4305
imp 4306 89
+ 3496 17
= 127 4308
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4307 4313
imp 4314 89
= 7 3491
imp 4316 89
all 4317
imp 4318 89
+ 3496 5
= 127 4320
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 4319 4325
imp 4326 89
imp 4327 104
imp 4315 4328
all 4329
= 627 264
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 261 4335
imp 4336 89
= 627 732
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 731 4342
imp 4343 89
imp 4344 104
imp 4337 4345
all 4346
all 4347
all 4348
spec 745 5 1475
spec 4349 1 4350
spec 743 51 4351
spec 4330 17 4352
spec 4303 51 4353
mp 1076 4354 1475
mp 248 4355 1475
intro 4356
mp 1076 1475 1475
intro 4358
intro 4359
mp 1078 1475 4360
intro 4361
dne 4362
mp 1076 4357 4363
intro 4364
mp 338 1475 1475
intro 4366
intro 4367
mp 1078 1475 4368
intro 4369
dne 4370
mp 338 4365 4371
intro 4372
mp 1079 1475 1475
intro 4374
intro 4375
mp 1081 1475 4376
intro 4377
dne 4378
mp 1079 4373 4379
intro 4380
mp 1081 1475 4233
intro 4382
dne 4383
mp 248 4381 4384
intro 4385
mp 1082 1475 1475
intro 4387
intro 4388
mp 1084 1475 4389
intro 4390
dne 4391
mp 1082 4386 4392
intro 4393
mp 1084 1475 4249
intro 4395
dne 4396
mp 231 4394 4397
intro 4398
mp 1085 4399 1475
mp 4274 1475 4400
intro 4401
gen 4402
mp 1087 1475 4403
intro 4404
dne 4405
mp 4273 1475 4406
intro 4407
gen 4408
mp 1090 1475 4409
intro 4410
dne 4411
intro 4412
gen 4413
mp 1094 4272 4414
intro 4415
= 5 0
* 51 17
s 4418
= 677 4419
imp 4420 89
all 4421
imp 4422 89
* 1 4419
+ 4424 127
= 112 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4423 4430
imp 4431 89
= 7 4419
imp 4433 89
all 4434
imp 4435 89
+ 4424 5
= 112 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4436 4442
imp 4443 89
imp 4444 3149
imp 4432 4445
= 169 3476
imp 4447 89
all 4448
imp 4449 89
+ 3481 17
= 127 4451
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 4450 4456
imp 4457 89
= 7 3476
imp 4459 89
all 4460
imp 4461 89
+ 3481 5
= 127 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 4462 4468
imp 4469 89
imp 4470 104
imp 4458 4471
all 4472
spec 743 0 4351
spec 4473 17 4474
spec 4446 0 4475
mp 1047 4476 1475
mp 231 4477 1475
intro 4478
mp 1047 1475 1475
intro 4480
intro 4481
mp 1049 1475 4482
intro 4483
dne 4484
mp 1047 4479 4485
intro 4486
mp 310 1475 1475
intro 4488
intro 4489
mp 1049 1475 4490
intro 4491
dne 4492
mp 310 4487 4493
intro 4494
mp 1050 1475 1475
intro 4496
intro 4497
mp 1052 1475 4498
intro 4499
dne 4500
mp 1050 4495 4501
intro 4502
mp 1052 1475 4233
intro 4504
dne 4505
mp 248 4503 4506
intro 4507
mp 1053 1475 1475
intro 4509
intro 4510
mp 1055 1475 4511
intro 4512
dne 4513
mp 1053 4508 4514
intro 4515
mp 1055 1475 4249
intro 4517
dne 4518
mp 231 4516 4519
intro 4520
mp 1056 4521 1475
mp 1473 1475 4522
intro 4523
gen 4524
mp 1058 1475 4525
intro 4526
dne 4527
mp 4417 1475 4528
intro 4529
gen 4530
mp 1061 1475 4531
intro 4532
dne 4533
intro 4534
gen 4535
mp 1064 4416 4536
intro 4537
imp 1034 1007
all 4539
imp 1062 89
all 4541
imp 4542 89
ind 1034
spec 4541 0 1475
mp 325 4545 1475
intro 4546
mp 4543 4544 4547
spec 1007 1 1475
intro 4549
gen 4550
mp 4540 4548 4551
mp 1035 4538 4552
intro 4553
imp 1134 89
all 4555
imp 4556 89
imp 1007 4557
all 4558
imp 1091 89
all 4560
imp 4561 89
ind 1007
spec 4560 51 1475
mp 353 4564 1475
intro 4565
mp 4562 4563 4566
imp 1596 89
all 4568
imp 4569 89
imp 2302 89
imp 1325 4571
spec 1003 5 1475
spec 4572 1 4573
mp 912 4574 1475
imp 1464 89
all 4576
imp 4577 89
spec 4576 13 1475
mp 995 1475 1475
intro 4580
intro 4581
mp 997 1475 4582
intro 4583
dne 4584
mp 995 4579 4585
intro 4586
mp 4578 1475 4587
intro 4588
gen 4589
mp 1000 4575 4590
intro 4591
dne 4592
mp 4570 1475 4593
intro 4594
gen 4595
mp 1006 1475 4596
intro 4597
dne 4598
intro 4599
gen 4600
mp 4559 4567 4601
mp 1008 4554 4602
intro 4603
= 2369 1436
imp 4605 89
all 4606
imp 4607 89
+ 1441 2367
= 17 4609
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 4608 4614
imp 4615 89
imp 4616 89
imp 1433 4617
imp 4618 89
imp 4619 89
imp 248 4620
imp 4621 89
imp 4622 89
imp 231 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 2270 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
+ 112 627
s 4638
+ 4639 1
= 4640 1691
imp 4641 89
all 4642
imp 4643 89
+ 1696 4638
= 17 4645
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
imp 4644 4650
imp 4651 89
imp 4652 89
imp 1688 4653
imp 4654 89
imp 4655 89
imp 248 4656
imp 4657 89
imp 4658 89
imp 231 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 2329 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
+ 112 634
s 4674
+ 4675 1
= 4676 1974
imp 4677 89
all 4678
imp 4679 89
+ 1979 4674
= 17 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4680 4686
imp 4687 89
imp 4688 89
imp 1971 4689
imp 4690 89
imp 4691 89
imp 248 4692
imp 4693 89
imp 4694 89
imp 231 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 2452 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
spec 4707 1 1475
= 127 224
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
imp 222 4715
imp 4716 89
= 127 241
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 239 4722
imp 4723 89
= 634 264
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 261 4729
imp 4730 89
= 634 279
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 277 4736
imp 4737 89
= 634 297
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 295 4743
imp 4744 89
imp 4738 4745
imp 4731 4746
imp 1138 4747
all 4748
all 4749
all 4750
= 169 1145
imp 4752 89
all 4753
imp 4754 89
+ 1150 17
= 127 4756
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 4755 4761
imp 4762 89
imp 4763 89
imp 4751 4764
imp 4765 89
imp 4766 89
imp 4724 4767
imp 4768 89
imp 4769 89
imp 4717 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
spec 2327 17 1475
= 216 4419
imp 4777 89
all 4778
imp 4779 89
+ 4424 0
= 112 4781
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 4780 4786
imp 4787 89
= 233 4276
imp 4789 89
all 4790
imp 4791 89
+ 4281 51
= 112 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
imp 4792 4798
imp 4799 89
= 169 514
imp 4801 89
all 4802
imp 4803 89
* 1 514
+ 4805 17
= 627 4806
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
imp 4804 4811
imp 4812 89
* 250 262
s 4814
= 7 4815
imp 4816 89
all 4817
imp 4818 89
* 1 4815
+ 4820 5
= 627 4821
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
imp 4819 4826
imp 4827 89
* 289 262
s 4829
= 288 4830
imp 4831 89
all 4832
imp 4833 89
* 1 4830
+ 4835 18
= 627 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 4834 4841
imp 4842 89
imp 4828 4843
imp 4813 4844
imp 916 4845
all 4846
all 4847
all 4848
imp 4849 3299
imp 4850 89
imp 4851 89
imp 4800 4852
imp 4853 89
imp 4854 89
imp 4788 4855
imp 4856 89
spec 4773 5 1475
mp 4788 1475 1475
mp 4800 1475 1475
= 3583 1174
imp 4861 89
all 4862
imp 4863 89
* 676 627
s 4865
= 780 4866
imp 4867 89
all 4868
imp 4869 89
* 1 4866
+ 4871 112
= 634 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4870 4877
imp 4878 89
* 882 627
s 4880
= 7 4881
imp 4882 89
all 4883
imp 4884 89
* 1 4881
+ 4886 5
= 634 4887
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 4885 4892
imp 4893 89
* 1104 627
s 4895
= 3619 4896
imp 4897 89
all 4898
imp 4899 89
* 1 4896
+ 4901 135
= 634 4902
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 4900 4907
imp 4908 89
imp 4894 4909
imp 4879 4910
imp 4864 4911
= 3638 1641
imp 4913 89
all 4914
imp 4915 89
* 678 634
s 4917
= 169 4918
imp 4919 89
all 4920
imp 4921 89
* 1 4918
+ 4923 17
= 805 4924
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 4922 4929
imp 4930 89
* 964 634
s 4932
= 7 4933
imp 4934 89
all 4935
imp 4936 89
* 1 4933
+ 4938 5
= 805 4939
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
imp 4937 4944
imp 4945 89
* 965 634
s 4947
= 288 4948
imp 4949 89
all 4950
imp 4951 89
* 1 4948
+ 4953 18
= 805 4954
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
imp 4952 4959
imp 4960 89
imp 4946 4961
imp 4931 4962
imp 4916 4963
all 4964
* 249 805
s 4966
= 169 4967
imp 4968 89
all 4969
imp 4970 89
* 1 4967
+ 4972 17
= 838 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4971 4978
imp 4979 89
* 250 805
s 4981
= 7 4982
imp 4983 89
all 4984
imp 4985 89
* 1 4982
+ 4987 5
= 838 4988
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
imp 4986 4993
imp 4994 89
* 289 805
s 4996
= 288 4997
imp 4998 89
all 4999
imp 5000 89
* 1 4997
+ 5002 18
= 838 5003
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
imp 5001 5008
imp 5009 89
imp 4995 5010
imp 4980 5011
imp 2164 5012
all 5013
all 5014
spec 5015 17 1475
spec 4965 5 5016
spec 4912 1 5017
+ 805 1
= 5019 951
imp 5020 89
all 5021
imp 5022 89
= 3583 838
imp 5024 89
all 5025
imp 5026 89
= 3750 5
imp 5028 89
all 5029
imp 5030 89
imp 5031 3767
imp 5027 5032
spec 3780 634 3782
spec 5033 873 5034
mp 916 5035 1475
spec 102 634 1475
mp 5023 5036 5037
mp 1264 5018 5038
mp 4813 5039 1475
mp 4828 5040 1475
intro 5041
intro 5042
intro 5043
gen 5044
gen 5045
gen 5046
mp 4849 1475 5047
mp 3298 5048 1475
intro 5049
mp 4851 4860 5050
intro 5051
mp 4854 4859 5052
intro 5053
mp 4857 4858 5054
intro 5055
mp 4775 4776 5056
intro 5057
mp 2329 1475 5058
= 169 1425
imp 5060 89
all 5061
imp 5062 89
imp 643 395
imp 5063 5064
all 5065
all 5066
imp 5067 89
imp 4652 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
all 5074
= 169 1680
imp 5076 89
all 5077
imp 5078 89
imp 5079 815
all 5080
all 5081
imp 5082 89
imp 2014 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 847 395
imp 798 5092
all 5093
all 5094
imp 5095 89
imp 794 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
all 5104
= 1602 807
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
imp 804 5110
imp 5111 89
imp 5112 395
imp 798 5113
all 5114
all 5115
imp 5116 89
imp 794 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
all 5125
all 5126
spec 830 17 1475
spec 5127 5 5128
spec 5105 882 5129
spec 5091 1485 5130
+ 127 634
s 5132
+ 5133 1
= 5134 1974
imp 5135 89
all 5136
imp 5137 89
+ 1979 5132
= 17 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 5138 5144
imp 5145 89
imp 5146 89
imp 1971 5147
imp 5148 89
imp 5149 89
imp 248 5150
imp 5151 89
imp 5152 89
imp 231 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 3696 306
all 5162
all 5163
all 5164
+ 262 805
s 5166
+ 5167 1
s 1425
* 5169 5
s 5170
= 5168 5171
imp 5172 89
all 5173
imp 5174 89
* 1 5171
+ 5176 5166
= 17 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 5175 5182
imp 5183 89
imp 5184 89
imp 5165 5185
imp 5186 89
imp 5187 89
imp 248 5188
imp 5189 89
imp 5190 89
imp 231 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
= 112 224
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 222 5204
imp 5205 89
= 112 241
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
imp 239 5211
imp 5212 89
= 627 279
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
imp 277 5218
imp 5219 89
= 627 297
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 295 5225
imp 5226 89
imp 5220 5227
imp 4337 5228
imp 1967 5229
all 5230
all 5231
all 5232
= 112 5139
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
imp 5138 5238
imp 5239 89
imp 5240 89
imp 5233 5241
imp 5242 89
imp 5243 89
imp 5213 5244
imp 5245 89
imp 5246 89
imp 5206 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
spec 5197 5 1475
spec 5250 1 1475
* 51 127
s 5255
= 216 5256
imp 5257 89
all 5258
imp 5259 89
* 1 5256
+ 5261 0
= 262 5262
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
imp 5260 5267
imp 5268 89
= 216 1095
imp 5270 89
all 5271
imp 5272 89
= 216 952
imp 5274 89
all 5275
imp 5276 89
* 51 262
s 5278
= 7 5279
imp 5280 89
all 5281
imp 5282 89
* 1 5279
+ 5284 5
= 627 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
imp 5283 5290
imp 5291 89
imp 5292 4444
imp 5277 5293
spec 5066 0 1475
spec 5294 0 5295
spec 329 1143 1475
mp 5273 5296 5297
mp 5269 5298 1475
mp 231 1475 5299
* 232 127
s 5301
= 233 5302
imp 5303 89
all 5304
imp 5305 89
* 1 5302
+ 5307 51
= 262 5308
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
imp 5306 5313
imp 5314 89
= 233 1095
imp 5316 89
all 5317
imp 5318 89
= 233 952
imp 5320 89
all 5321
imp 5322 89
* 232 262
s 5324
= 7 5325
imp 5326 89
all 5327
imp 5328 89
* 1 5325
+ 5330 5
= 627 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
imp 5329 5336
imp 5337 89
imp 5338 4301
imp 5323 5339
spec 5066 51 1475
spec 5340 51 5341
= 216 873
imp 5343 89
all 5344
imp 5345 89
= 233 6
imp 5347 89
all 5348
imp 5349 89
imp 414 5350
spec 175 51 1475
spec 5351 1143 5352
spec 329 627 1475
mp 5346 5353 5354
mp 5319 5342 5355
mp 5315 5356 1475
mp 248 1475 5357
= 17 838
imp 5359 89
* 289 634
s 5361
= 288 5362
imp 5363 89
all 5364
imp 5365 89
* 1 5362
+ 5367 18
= 805 5368
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
imp 5366 5373
imp 5374 89
+ 289 1
= 5376 1680
imp 5377 89
all 5378
imp 5379 89
+ 1104 1
= 5381 1963
imp 5382 89
all 5383
imp 5384 89
* 1104 805
s 5386
= 7 5387
imp 5388 89
all 5389
imp 5390 89
* 1 5387
+ 5392 5
= 838 5393
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 5391 5398
imp 5399 89
* 1104 262
s 5401
= 7 5402
imp 5403 89
all 5404
imp 5405 89
* 1 5402
+ 5407 5
= 627 5408
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
imp 5406 5413
imp 5414 89
imp 5400 5415
imp 5385 5416
= 169 3692
imp 5418 89
all 5419
imp 5420 89
* 168 838
s 5422
= 7 5423
imp 5424 89
all 5425
imp 5426 89
* 1 5423
+ 5428 5
= 1602 5429
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5427 5434
imp 5435 89
imp 5436 643
imp 5421 5437
all 5438
spec 5439 3781 1475
spec 5417 8 5440
= 5381 6
imp 5442 89
all 5443
imp 5444 89
imp 3767 5445
spec 175 3781 1475
spec 5446 1174 5447
mp 1645 5448 1475
mp 5380 5441 5449
* 250 634
s 5451
= 7 5452
imp 5453 89
all 5454
imp 5455 89
* 1 5452
+ 5457 5
= 805 5458
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
imp 5456 5463
imp 5464 89
* 249 634
s 5466
= 169 5467
imp 5468 89
all 5469
imp 5470 89
* 1 5467
+ 5472 17
= 805 5473
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
imp 5471 5478
imp 5479 89
= 3583 1962
imp 5481 89
all 5482
imp 5483 89
* 676 805
s 5485
= 780 5486
imp 5487 89
all 5488
imp 5489 89
* 1 5486
+ 5491 112
= 838 5492
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 5490 5497
imp 5498 89
* 882 805
s 5500
= 7 5501
imp 5502 89
all 5503
imp 5504 89
* 1 5501
+ 5506 5
= 838 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5505 5512
imp 5513 89
= 3619 5387
imp 5515 89
all 5516
imp 5517 89
+ 5392 135
= 838 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 5518 5524
imp 5525 89
imp 5514 5526
imp 5499 5527
imp 5484 5528
= 3638 2673
imp 5530 89
all 5531
imp 5532 89
* 678 838
s 5534
= 169 5535
imp 5536 89
all 5537
imp 5538 89
* 1 5535
+ 5540 17
= 1602 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 5539 5546
imp 5547 89
* 964 838
s 5549
= 7 5550
imp 5551 89
all 5552
imp 5553 89
* 1 5550
+ 5555 5
= 1602 5556
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
imp 5554 5561
imp 5562 89
* 965 838
s 5564
= 288 5565
imp 5566 89
all 5567
imp 5568 89
* 1 5565
+ 5570 18
= 1602 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5569 5576
imp 5577 89
imp 5563 5578
imp 5548 5579
imp 5533 5580
all 5581
* 249 1602
s 5583
= 169 5584
imp 5585 89
all 5586
imp 5587 89
* 1 5584
+ 5589 17
= 1961 5590
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
imp 5588 5595
imp 5596 89
* 250 1602
s 5598
= 7 5599
imp 5600 89
all 5601
imp 5602 89
* 1 5599
+ 5604 5
= 1961 5605
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
imp 5603 5610
imp 5611 89
* 289 1602
s 5613
= 288 5614
imp 5615 89
all 5616
imp 5617 89
* 1 5614
+ 5619 18
= 1961 5620
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 5618 5625
imp 5626 89
imp 5612 5627
imp 5597 5628
imp 2794 5629
all 5630
all 5631
spec 5632 17 1475
spec 5582 5 5633
spec 5529 1 5634
mp 1645 5635 1475
= 780 1680
imp 5637 89
all 5638
imp 5639 89
all 5439
s 2790
= 169 5642
imp 5643 89
all 5644
imp 5645 89
* 168 1602
s 5647
= 7 5648
imp 5649 89
all 5650
imp 5651 89
* 1 5648
+ 5653 5
= 1961 5654
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 5652 5659
imp 5660 89
imp 5661 814
imp 5646 5662
all 5663
all 5664
= 677 1963
imp 5666 89
all 5667
imp 5668 89
* 676 262
s 5670
= 7 5671
imp 5672 89
all 5673
imp 5674 89
* 1 5671
+ 5676 5
= 627 5677
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
imp 5675 5682
imp 5683 89
= 7 5486
imp 5685 89
all 5686
imp 5687 89
+ 5491 5
= 838 5689
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 5688 5694
imp 5695 89
imp 5684 5696
imp 5669 5697
imp 5665 5698
s 3009
= 169 5700
imp 5701 89
all 5702
imp 5703 89
* 168 1961
s 5705
= 7 5706
imp 5707 89
all 5708
imp 5709 89
* 1 5706
+ 5711 5
= 2634 5712
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 5710 5717
imp 5718 89
imp 5719 847
imp 5704 5720
all 5721
all 5722
imp 643 5436
imp 5421 5724
imp 5723 5725
all 5726
* 168 2634
s 5728
= 7 5729
imp 5730 89
all 5731
imp 5732 89
* 1 5729
+ 5734 5
= 2751 5735
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
imp 5733 5740
imp 5741 89
imp 5742 5436
imp 626 5743
all 5744
all 5745
imp 814 5661
imp 855 5747
imp 5746 5748
all 5749
all 5750
* 168 2751
s 5752
= 7 5753
imp 5754 89
all 5755
imp 5756 89
* 1 5753
+ 5758 5
= 2939 5759
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
imp 5757 5764
imp 5765 89
= 1961 636
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 633 5771
imp 5772 89
imp 5766 5773
imp 626 5774
all 5775
all 5776
= 838 758
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
imp 756 5782
imp 5783 89
imp 5784 5719
imp 855 5785
imp 5777 5786
all 5787
all 5788
all 5789
* 168 2939
s 5791
= 7 5792
imp 5793 89
all 5794
imp 5795 89
v n15
* 1 5792
+ 5798 5
= 5797 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 5796 5804
imp 5805 89
imp 5806 643
imp 626 5807
all 5808
all 5809
imp 862 5742
imp 855 5811
imp 5810 5812
all 5813
all 5814
all 5815
all 5816
v n16
= 5818 840
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 837 5823
imp 5824 89
imp 5825 643
imp 626 5826
all 5827
all 5828
= 2939 636
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
imp 633 5834
imp 5835 89
imp 862 5836
imp 855 5837
imp 5829 5838
all 5839
all 5840
all 5841
all 5842
all 5843
spec 871 634 1475
spec 5844 627 5845
spec 5817 127 5846
spec 5790 112 5847
spec 5751 1425 5848
spec 5727 17 5849
spec 5699 5 5850
mp 5641 5851 1475
= 780 250
imp 5853 89
all 5854
imp 5855 89
= 677 882
imp 5857 89
all 5858
imp 5859 89
= 677 5
imp 5861 89
all 5862
imp 5863 89
imp 3767 5864
imp 5860 5865
= 1370 17
imp 5867 89
all 5868
imp 5869 89
= 1370 5
imp 5871 89
all 5872
imp 5873 89
imp 108 5874
imp 5870 5875
all 5876
spec 125 168 1475
spec 5877 3781 5878
spec 5866 1425 5879
spec 102 168 1475
mp 5856 5880 5881
mp 1684 5882 1475
mp 5640 5852 5883
mp 271 5884 1475
mp 5480 5636 5885
= 3583 1963
imp 5887 89
all 5888
imp 5889 89
* 882 262
s 5891
= 7 5892
imp 5893 89
all 5894
imp 5895 89
* 1 5892
+ 5897 5
= 627 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 5896 5903
imp 5904 89
imp 5905 5514
imp 5890 5906
imp 5665 5907
spec 5727 168 5849
spec 5908 1 5909
mp 5641 5910 1475
mp 1684 5911 1475
mp 286 5912 1475
mp 5465 5886 5913
mp 5375 5450 5914
intro 5915
= 780 1602
imp 5917 89
all 5918
imp 5919 89
= 3583 6
imp 5921 89
all 5922
imp 5923 89
imp 5864 5924
spec 175 168 1475
spec 5925 838 5926
= 113 1602
imp 5928 89
all 5929
imp 5930 89
imp 3149 89
imp 5932 5864
imp 750 5933
spec 210 17 1475
spec 5934 838 5935
= 780 1641
imp 5937 89
all 5938
imp 5939 89
= 677 6
imp 5941 89
all 5942
imp 5943 89
imp 5944 750
spec 437 17 1475
spec 5945 838 5946
imp 5924 5864
spec 437 168 1475
spec 5948 1174 5949
mp 1684 5950 1475
mp 5940 5947 5951
mp 5931 5936 5952
mp 5360 5953 1475
mp 5920 5927 5954
mp 1645 5916 5955
mp 304 1475 5956
intro 5957
s 2847
+ 5959 1
s 1797
* 5961 262
s 5962
= 5960 5963
imp 5964 89
all 5965
imp 5966 89
* 1 5963
+ 5968 2847
= 627 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 5967 5974
imp 5975 89
subst 1486 17 838 1475 1805
+ 5 17
s 5978
+ 5979 1
s 1963
* 5981 262
s 5982
= 5980 5983
imp 5984 89
all 5985
imp 5986 89
* 1 5983
+ 5988 5978
= 627 5989
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
imp 5987 5994
imp 5995 89
* 1641 127
s 5997
= 169 5998
imp 5999 89
all 6000
imp 6001 89
* 1 5998
+ 6003 17
= 262 6004
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 6002 6009
imp 6010 89
= 1514 5998
imp 6012 89
all 6013
imp 6014 89
+ 6003 627
= 262 6016
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 6015 6021
imp 6022 89
* 1962 262
s 6024
= 1542 6025
imp 6026 89
all 6027
imp 6028 89
* 1 6025
+ 6030 634
= 627 6031
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
imp 6029 6036
imp 6037 89
= 7 6025
imp 6039 89
all 6040
imp 6041 89
+ 6030 5
= 627 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 6042 6048
imp 6049 89
imp 6050 2846
imp 6038 6051
* 2673 627
s 6053
= 169 6054
imp 6055 89
all 6056
imp 6057 89
* 1 6054
+ 6059 17
= 634 6060
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
imp 6058 6065
imp 6066 89
= 7 6054
imp 6068 89
all 6069
imp 6070 89
+ 6059 5
= 634 6072
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
imp 6071 6077
imp 6078 89
imp 6079 104
imp 6067 6080
all 6081
= 7 5467
imp 6083 89
all 6084
imp 6085 89
+ 5472 5
= 805 6087
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 6086 6092
imp 6093 89
imp 6094 104
imp 5480 6095
all 6096
all 6097
= 838 264
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
imp 261 6103
imp 6104 89
= 838 732
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
imp 731 6110
imp 6111 89
imp 6112 104
imp 6105 6113
all 6114
all 6115
all 6116
spec 745 127 1475
spec 6117 112 6118
spec 6098 838 6119
spec 6082 262 6120
spec 6052 5 6121
* 1641 634
s 6123
= 1514 6124
imp 6125 89
all 6126
imp 6127 89
* 1 6124
+ 6129 627
= 805 6130
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
imp 6128 6135
imp 6136 89
= 3799 1680
imp 6138 89
all 6139
imp 6140 89
= 3833 1963
imp 6142 89
all 6143
imp 6144 89
* 1962 805
s 6146
= 7 6147
imp 6148 89
all 6149
imp 6150 89
* 1 6147
+ 6152 5
= 838 6153
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
imp 6151 6158
imp 6159 89
imp 6160 6050
imp 6145 6161
spec 5439 838 1475
spec 6162 262 6163
= 3833 1962
imp 6165 89
all 6166
imp 6167 89
imp 3841 3841
imp 6168 6169
+ 2673 1
= 6171 17
imp 6172 89
all 6173
imp 6174 89
= 6171 5
imp 6176 89
all 6177
imp 6178 89
imp 108 6179
imp 6175 6180
all 6181
spec 125 1174 1475
spec 6182 1174 6183
spec 6170 1425 6184
spec 92 1174 1475
mp 3830 6185 6186
spec 102 1174 1475
mp 6141 6187 6188
mp 6141 6164 6189
mp 6137 6190 1475
mp 6023 6122 6191
* 6 262
s 6193
= 780 6194
imp 6195 89
all 6196
imp 6197 89
* 1 6194
+ 6199 112
= 627 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 6198 6205
imp 6206 89
subst 6207 17 838 1475 1475
mp 6011 6192 6208
+ 634 5
s 6210
+ 6211 1
= 6212 5983
imp 6213 89
all 6214
imp 6215 89
+ 5988 6210
= 627 6217
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
imp 6216 6222
imp 6223 89
* 1680 127
s 6225
= 7 6226
imp 6227 89
all 6228
imp 6229 89
* 1 6226
+ 6231 5
= 262 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 6230 6237
imp 6238 89
= 3786 6226
imp 6240 89
all 6241
imp 6242 89
+ 6231 838
= 262 6244
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 6243 6249
imp 6250 89
* 1963 262
s 6252
= 3799 6253
imp 6254 89
all 6255
imp 6256 89
* 1 6253
+ 6258 1602
= 627 6259
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 6257 6264
imp 6265 89
= 7 6253
imp 6267 89
all 6268
imp 6269 89
+ 6258 5
= 627 6271
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 6270 6276
imp 6277 89
= 838 1
imp 6278 6279
imp 6266 6280
* 3692 627
s 6282
= 169 6283
imp 6284 89
all 6285
imp 6286 89
* 1 6283
+ 6288 17
= 634 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6287 6294
imp 6295 89
= 7 6283
imp 6297 89
all 6298
imp 6299 89
+ 6288 5
= 634 6301
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 6300 6306
imp 6307 89
imp 6308 104
imp 6296 6309
all 6310
spec 6098 1174 6119
spec 6311 805 6312
spec 6281 1 6313
* 1680 634
s 6315
= 3786 6316
imp 6317 89
all 6318
imp 6319 89
* 1 6316
+ 6321 838
= 805 6322
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 6320 6327
imp 6328 89
+ 1680 1
= 6330 1680
imp 6331 89
all 6332
imp 6333 89
+ 1963 1
= 6335 1963
imp 6336 89
all 6337
imp 6338 89
* 1963 805
s 6340
= 7 6341
imp 6342 89
all 6343
imp 6344 89
* 1 6341
+ 6346 5
= 838 6347
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 6345 6352
imp 6353 89
imp 6354 6278
imp 6339 6355
spec 5439 1174 1475
spec 6356 805 6357
spec 92 1425 1475
mp 6334 6358 6359
mp 6329 6360 1475
mp 6251 6314 6361
* 1797 262
s 6363
= 169 6364
imp 6365 89
all 6366
imp 6367 89
* 1 6364
+ 6369 17
= 627 6370
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 6368 6375
imp 6376 89
subst 6377 17 838 1475 1475
mp 6239 6362 6378
subst 6224 805 1 6379 1475
subst 5996 262 5 6209 6380
subst 5976 838 17 5977 6381
mp 304 1475 6382
intro 6383
mp 5360 5958 6384
intro 6385
dne 6386
intro 6387
intro 6388
intro 6389
gen 6390
gen 6391
gen 6392
mp 1688 1475 6393
mp 4652 6394 1475
intro 6395
mp 4655 5358 6396
intro 6397
mp 4658 5300 6398
intro 6399
mp 4661 5254 6400
intro 6401
mp 5252 5253 6402
intro 6403
intro 6404
mp 5067 1475 1475
intro 6406
intro 6407
mp 5069 1475 6408
intro 6409
dne 6410
mp 5067 6405 6411
intro 6412
mp 4652 1475 1475
intro 6414
intro 6415
mp 5069 1475 6416
intro 6417
dne 6418
mp 4652 6413 6419
intro 6420
mp 5070 6421 1475
mp 5199 1475 6422
intro 6423
gen 6424
mp 5072 1475 6425
intro 6426
dne 6427
mp 5161 1475 6428
intro 6429
gen 6430
mp 5075 5131 6431
intro 6432
dne 6433
mp 4667 5059 6434
intro 6435
mp 4670 4710 6436
intro 6437
mp 4709 1475 6438
intro 6439
gen 6440
mp 3300 3314 6441
intro 6442
dne 6443
intro 6444
mp 897 1475 1475
intro 6446
intro 6447
mp 899 1475 6448
intro 6449
dne 6450
mp 897 6445 6451
intro 6452
mp 881 1475 1475
intro 6454
intro 6455
mp 899 1475 6456
intro 6457
dne 6458
mp 881 6453 6459
intro 6460
mp 900 1475 1475
intro 6462
intro 6463
mp 902 1475 6464
intro 6465
dne 6466
mp 900 6461 6467
intro 6468
mp 902 1475 4233
intro 6470
dne 6471
mp 248 6469 6472
intro 6473
mp 903 1475 1475
intro 6475
intro 6476
mp 905 1475 6477
intro 6478
dne 6479
mp 903 6474 6480
intro 6481
mp 905 1475 4249
intro 6483
dne 6484
mp 231 6482 6485
intro 6486
mp 906 6487 1475
mp 4673 1475 6488
intro 6489
gen 6490
mp 908 1475 6491
intro 6492
dne 6493
mp 4637 1475 6494
intro 6495
gen 6496
mp 911 1475 6497
intro 6498
dne 6499
intro 6500
gen 6501
gen 6502
mp 1004 4604 6503
intro 6504
imp 6094 89
all 6506
imp 847 89
all 6508
imp 6509 89
= 1602 388
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
imp 377 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
all 6520
spec 405 627 1475
spec 6521 262 6522
spec 6510 5 6523
= 7 514
imp 6525 89
all 6526
imp 6527 89
+ 4805 5
= 627 6529
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
imp 6528 6534
imp 6535 89
= 169 4866
imp 6537 89
all 6538
imp 6539 89
+ 4871 17
= 634 6541
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 6540 6546
imp 6547 89
= 7 4866
imp 6549 89
all 6550
imp 6551 89
+ 4871 5
= 634 6553
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 6552 6558
imp 6559 89
imp 6560 104
imp 6548 6561
= 7 4918
imp 6563 89
all 6564
imp 6565 89
+ 4923 5
= 805 6567
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 6566 6572
imp 6573 89
imp 6574 104
imp 4931 6575
all 6576
= 7 4967
imp 6578 89
all 6579
imp 6580 89
+ 4972 5
= 838 6582
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 6581 6587
imp 6588 89
imp 6589 104
imp 4980 6590
all 6591
all 6592
= 1602 264
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
imp 261 6598
imp 6599 89
= 1602 732
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 731 6605
imp 6606 89
imp 6607 104
imp 6600 6608
all 6609
all 6610
all 6611
spec 745 262 1475
spec 6612 127 6613
spec 6593 17 6614
spec 6577 1 6615
spec 6562 5 6616
= 780 127
imp 6618 89
all 6619
imp 6620 89
= 677 262
imp 6622 89
all 6623
imp 6624 89
imp 5696 6560
imp 6625 6626
imp 5436 814
imp 798 6628
all 6629
spec 6630 17 1475
spec 6627 1 6631
mp 6621 6632 1475
mp 6094 6633 1475
mp 6536 6617 6634
mp 4813 6635 1475
subst 5696 1 5 6636 1475
mp 5480 1475 6637
intro 6638
gen 6639
mp 6507 6524 6640
intro 6641
dne 6642
intro 6643
intro 6644
intro 6645
gen 6646
gen 6647
gen 6648
gen 6649
gen 6650
gen 6651
gen 6652
mp 872 6505 6653
intro 6654
imp 494 453
imp 414 6656
all 6657
+ 262 17
+ 6659 1
= 6660 5
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 6658 6665
imp 6666 89
imp 6667 89
imp 414 6668
imp 6669 89
imp 6670 89
all 6671
+ 2091 1
= 6673 5
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
imp 456 6678
imp 6679 89
imp 6680 89
imp 414 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
spec 466 113 1475
spec 6686 5 6687
= 169 634
imp 6689 89
all 6690
imp 6691 89
imp 6692 5092
all 6693
all 6694
imp 6695 89
imp 1241 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 814 765
imp 798 6705
all 6706
all 6707
imp 6708 89
all 6709
+ 262 1
= 6711 5
imp 6712 89
all 6713
imp 6714 89
= 8 262
imp 6716 89
all 6717
imp 6718 89
imp 6719 453
imp 414 6720
all 6721
+ 627 1
= 6723 5
imp 6724 89
all 6725
imp 6726 89
imp 847 765
imp 6692 6728
all 6729
all 6730
imp 6731 89
all 6732
imp 6733 89
imp 6727 6734
imp 6722 6735
imp 414 6736
+ 634 1
= 6738 5
imp 6739 89
all 6740
imp 6741 89
imp 5436 765
imp 626 6743
all 6744
all 6745
imp 6746 89
all 6747
imp 6748 89
imp 6742 6749
imp 456 6750
imp 414 6751
all 6752
= 5019 5
imp 6754 89
all 6755
imp 6756 89
imp 5773 765
imp 626 6758
all 6759
all 6760
imp 6761 89
all 6762
imp 6763 89
imp 6757 6764
imp 456 6765
imp 414 6766
all 6767
all 6768
spec 778 127 1475
spec 6769 112 6770
spec 6753 17 6771
spec 6737 1 6772
mp 414 6773 1475
mp 6658 6774 1475
= 6711 6659
imp 6776 89
all 6777
imp 6778 89
= 6723 2091
imp 6780 89
all 6781
imp 6782 89
imp 6677 6727
imp 6783 6784
= 6738 17
imp 6786 89
all 6787
imp 6788 89
imp 108 6742
imp 6789 6790
all 6791
spec 125 127 1475
spec 6792 1483 6793
spec 6785 1 6794
= 1483 1483
spec 6777 5 1475
refl 1483
law 6798
mp 6796 6797 6799
intro 6800
mp 6779 6795 6801
mp 6664 6802 1475
mp 6715 6775 6803
= 169 805
imp 6805 89
all 6806
imp 6807 89
imp 5436 395
imp 6808 6809
all 6810
all 6811
imp 6812 89
imp 1382 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
* 678 112
s 6822
= 677 6823
imp 6824 89
all 6825
imp 6826 89
* 1 6823
+ 6828 127
= 5 6829
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
imp 6827 6834
imp 6835 89
= 7 511
imp 6837 89
all 6838
imp 6839 89
* 1 511
+ 6841 5
= 127 6842
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
imp 6840 6847
imp 6848 89
= 112 6842
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
imp 6840 6854
imp 6855 89
imp 6849 6856
imp 6692 6857
all 6858
all 6859
imp 6860 89
imp 6836 6861
imp 6862 89
imp 6863 89
all 6864
imp 6719 546
imp 414 6866
all 6867
= 8 627
imp 6869 89
all 6870
imp 6871 89
imp 6872 612
imp 414 6873
all 6874
* 1143 127
s 6876
= 169 6877
imp 6878 89
all 6879
imp 6880 89
* 1 6877
+ 6882 17
= 5 6883
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
imp 6881 6888
imp 6889 89
= 262 636
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 633 6895
imp 6896 89
imp 6897 650
imp 6808 6898
all 6899
all 6900
imp 6901 89
imp 6890 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 449 6907
imp 6875 6908
imp 608 6909
imp 449 498
imp 414 6911
all 6912
= 5 4806
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
imp 4804 6918
imp 6919 89
= 627 807
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 804 6925
imp 6926 89
= 112 807
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 804 6932
imp 6933 89
imp 6927 6934
imp 626 6935
all 6936
all 6937
imp 6938 89
imp 6920 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 494 6944
imp 6913 6945
imp 490 6946
all 6947
spec 666 1 1475
spec 665 5 6949
spec 6948 112 6950
spec 6910 17 6951
mp 410 6952 1475
mp 6868 6953 1475
= 6673 17
imp 6955 89
all 6956
imp 6957 89
= 113 2091
imp 6959 89
all 6960
imp 6961 89
+ 634 127
= 128 6963
imp 6964 89
all 6965
imp 6966 89
+ 6963 1
= 6968 5
imp 6969 89
all 6970
imp 6971 89
imp 6972 750
imp 6967 6973
= 6711 17
imp 6975 89
all 6976
imp 6977 89
imp 108 6715
imp 6978 6979
all 6980
spec 125 17 1475
spec 6981 6659 6982
spec 6974 5 6983
+ 17 262
= 6985 6659
spec 6960 262 1475
= 113 1485
spec 15 17 1475
spec 6988 262 6989
mp 6986 6987 6990
intro 6991
mp 6962 6984 6992
mp 6958 6993 1475
mp 117 6954 6994
= 169 838
imp 6996 89
all 6997
imp 6998 89
imp 5661 395
imp 6999 7000
all 7001
all 7002
imp 7003 89
imp 2048 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
spec 7010 1 1475
imp 847 6856
imp 6692 7014
all 7015
all 7016
imp 7017 89
imp 6836 7018
imp 7019 89
spec 6816 17 1475
mp 6836 1475 1475
= 780 805
imp 7023 89
all 7024
imp 7025 89
= 262 4039
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
imp 4038 7031
imp 7032 89
= 127 4039
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 4038 7038
imp 7039 89
imp 7033 7040
imp 7026 7041
= 262 807
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
imp 804 7047
imp 7048 89
imp 6927 7049
imp 6999 7050
all 7051
spec 7052 5 1475
spec 7042 1 7053
mp 6692 7054 1475
= 7 3698
imp 7056 89
all 7057
imp 7058 89
+ 3703 5
= 1602 7060
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
imp 7059 7065
imp 7066 89
imp 7067 7033
imp 7026 7068
imp 5661 6927
imp 6999 7070
all 7071
spec 7072 5 1475
spec 7069 1 7073
mp 6692 7074 1475
mp 847 7075 1475
mp 6849 7055 7076
intro 7077
intro 7078
gen 7079
gen 7080
mp 7017 7022 7081
intro 7082
mp 7020 7021 7083
intro 7084
mp 6818 7013 7085
intro 7086
intro 7087
mp 6860 1475 1475
intro 7089
intro 7090
mp 6862 1475 7091
intro 7092
dne 7093
mp 6860 7088 7094
intro 7095
intro 7022
intro 7097
mp 6862 1475 7098
intro 7099
dne 7100
mp 6836 7096 7101
intro 7102
mp 6863 7103 1475
mp 7012 1475 7104
intro 7105
gen 7106
mp 6865 6995 7107
intro 7108
dne 7109
mp 6821 1475 7110
intro 7111
gen 7112
mp 6710 6804 7113
intro 7114
dne 7115
intro 7116
mp 6664 1475 1475
intro 7118
intro 7119
mp 6666 1475 7120
intro 7121
dne 7122
mp 6664 7117 7123
intro 7124
mp 6658 1475 1475
intro 7126
intro 7127
mp 6666 1475 7128
intro 7129
dne 7130
mp 6658 7125 7131
intro 7132
mp 6667 1475 1475
intro 7134
intro 7135
mp 6669 1475 7136
intro 7137
dne 7138
mp 6667 7133 7139
intro 7140
mp 414 1475 1475
intro 7142
intro 7143
mp 6669 1475 7144
intro 7145
dne 7146
mp 414 7141 7147
intro 7148
mp 6670 7149 1475
mp 6704 1475 7150
intro 7151
gen 7152
mp 6672 6688 7153
intro 7154
dne 7155
gen 7156
gen 7157
gen 7158
gen 7159
mp 831 6655 7160
intro 7161
= 169 127
imp 7163 89
all 7164
imp 7165 89
imp 814 6856
imp 7166 7167
all 7168
all 7169
imp 7170 89
all 7171
imp 7172 89
imp 449 7173
all 7174
= 25 17
imp 7176 89
all 7177
imp 7178 89
spec 7174 5 1475
spec 92 5 1475
mp 7179 7180 7181
intro 7182
= 169 676
imp 7184 89
all 7185
imp 7186 89
imp 7187 7167
all 7188
all 7189
imp 7190 89
all 7191
imp 7192 89
imp 553 7193
imp 7174 7194
all 7195
= 2 17
imp 7197 89
all 7198
imp 7199 89
= 169 0
imp 7201 89
all 7202
imp 7203 89
imp 7204 766
all 7205
all 7206
imp 7207 89
all 7208
imp 7209 89
imp 7200 7210
ind 7174
= 627 6842
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 6840 7217
imp 7218 89
= 0 388
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
imp 377 7224
imp 7225 89
imp 7219 7226
imp 7204 7227
all 7228
all 7229
spec 7208 0 1475
= 169 17
imp 7232 89
all 7233
imp 7234 89
spec 181 5 1475
= 780 0
imp 7237 89
all 7238
imp 7239 89
= 780 5
imp 7241 89
all 7242
imp 7243 89
imp 97 7244
imp 7240 7245
= 677 17
imp 7247 89
all 7248
imp 7249 89
imp 108 5864
imp 7250 7251
all 7252
spec 125 6 1475
spec 7253 0 7254
spec 7246 5 7255
mp 7204 7256 1475
spec 97 5 1475
mp 7200 7257 7258
mp 7235 7236 7259
intro 7260
dne 7261
intro 7262
intro 7263
gen 7264
gen 7265
mp 7230 7231 7266
intro 7267
intro 7268
mp 7211 7212 7269
mp 449 1475 1475
= 169 678
imp 7272 89
all 7273
imp 7274 89
imp 847 650
imp 7275 7276
all 7277
all 7278
imp 7279 89
all 7280
imp 7281 89
imp 4046 89
all 7283
imp 814 89
all 7285
imp 7286 89
= 838 388
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 377 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
all 7297
spec 405 262 1475
spec 7298 127 7299
spec 7287 5 7300
= 169 1143
imp 7302 89
all 7303
imp 7304 89
imp 5436 6934
imp 7305 7306
all 7307
all 7308
imp 7309 89
all 7310
imp 7311 89
= 169 5671
imp 7313 89
all 7314
imp 7315 89
+ 5676 17
= 5 7317
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 7316 7322
imp 7323 89
imp 7049 6934
imp 798 7325
all 7326
all 7327
imp 7328 89
imp 7324 7329
imp 7330 89
imp 7331 89
all 7332
= 216 262
imp 7334 89
all 7335
imp 7336 89
= 59 627
imp 7338 89
all 7339
imp 7340 89
imp 6719 7341
imp 414 7342
all 7343
* 678 627
s 7345
= 169 7346
imp 7347 89
all 7348
imp 7349 89
* 1 7346
+ 7351 17
= 5 7352
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 7350 7357
imp 7358 89
= 627 840
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
imp 837 7364
imp 7365 89
= 112 840
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 837 7371
imp 7372 89
imp 7366 7373
imp 6692 7374
all 7375
all 7376
imp 7377 89
imp 7359 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
imp 6719 7383
imp 7344 7384
imp 7337 7385
= 216 627
imp 7387 89
all 7388
imp 7389 89
= 59 634
imp 7391 89
all 7392
imp 7393 89
imp 449 7394
imp 414 7395
all 7396
= 5 5473
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
imp 5471 7402
imp 7403 89
= 634 5429
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
imp 5427 7409
imp 7410 89
= 112 5429
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
imp 5427 7416
imp 7417 89
imp 7411 7418
imp 626 7419
all 7420
all 7421
imp 7422 89
imp 7404 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 6872 7428
imp 7397 7429
imp 7390 7430
all 7431
= 805 636
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 633 7437
imp 7438 89
imp 7439 650
imp 626 7440
all 7441
all 7442
imp 7443 89
imp 622 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 449 7449
imp 615 7450
imp 608 7451
all 7452
all 7453
spec 666 5 1475
spec 7454 112 7455
spec 7432 17 7456
spec 7386 1 7457
mp 490 7458 1475
= 8 634
imp 7460 89
all 7461
imp 7462 89
imp 7463 7341
imp 414 7464
spec 7465 1 1475
mp 414 7466 1475
= 128 627
imp 7468 89
all 7469
imp 7470 89
= 25 262
imp 7472 89
all 7473
imp 7474 89
imp 6715 108
imp 7475 7476
spec 125 1 1475
spec 124 112 7478
spec 7477 262 7479
mp 494 7480 1475
mp 7471 7481 1475
mp 6872 7467 7482
intro 7483
intro 7484
gen 7485
mp 501 7459 7486
= 6738 127
imp 7488 89
all 7489
imp 7490 89
= 25 805
imp 7492 89
all 7493
imp 7494 89
imp 6757 108
imp 7495 7496
spec 124 627 7478
spec 7497 112 7498
= 7 3589
imp 7500 89
all 7501
imp 7502 89
+ 3594 5
= 805 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7503 7509
imp 7510 89
= 8 805
imp 7512 89
all 7513
imp 7514 89
imp 7511 7515
= 8 838
imp 7517 89
all 7518
imp 7519 89
imp 847 7520
all 7521
= 8 1602
imp 7523 89
all 7524
imp 7525 89
imp 6517 7526
all 7527
all 7528
spec 671 627 1475
spec 7529 262 7530
spec 7522 17 7531
spec 7516 1 7532
mp 4046 7533 1475
mp 7463 7499 7534
mp 7491 7535 1475
mp 494 7487 7536
= 169 873
imp 7538 89
all 7539
imp 7540 89
imp 5661 7373
imp 7541 7542
all 7543
all 7544
imp 7545 89
all 7546
imp 7547 89
spec 7546 1 1475
= 5 262
imp 7550 89
= 780 634
imp 7552 89
all 7553
imp 7554 89
= 627 6582
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
imp 6581 7560
imp 7561 89
= 127 6582
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
imp 6581 7567
imp 7568 89
imp 7562 7569
imp 7555 7570
= 262 5429
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
imp 5427 7576
imp 7577 89
imp 7411 7578
imp 6808 7579
all 7580
spec 7581 5 1475
spec 7571 1 7582
mp 798 7583 1475
= 7 5584
imp 7585 89
all 7586
imp 7587 89
+ 5589 5
= 1961 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7588 7594
imp 7595 89
imp 7596 7562
imp 7555 7597
imp 5719 7411
imp 6808 7599
all 7600
spec 7601 5 1475
spec 7598 1 7602
mp 798 7603 1475
mp 5436 7604 1475
mp 7049 7584 7605
intro 7606
= 25 627
imp 7608 89
all 7609
imp 7610 89
imp 2572 89
imp 7612 7244
imp 121 7613
spec 210 5 1475
spec 7614 262 7615
= 780 6
imp 7617 89
all 7618
imp 7619 89
imp 7620 121
spec 437 5 1475
spec 7621 262 7622
mp 7305 7623 1475
mp 7611 7616 7624
mp 7551 7625 1475
mp 798 7607 7626
mp 6934 1475 7627
intro 7628
* 6 805
s 7630
= 169 7631
imp 7632 89
all 7633
imp 7634 89
* 1 7631
+ 7636 17
= 127 7637
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 7635 7642
imp 7643 89
subst 1828 5 262 1475 1887
* 1143 838
s 7646
= 7 7647
imp 7648 89
all 7649
imp 7650 89
* 1 7647
+ 7652 5
= 1602 7653
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
imp 7651 7658
imp 7659 89
* 873 805
s 7661
= 7 7662
imp 7663 89
all 7664
imp 7665 89
* 1 7662
+ 7667 5
= 127 7668
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
imp 7666 7673
imp 7674 89
= 677 7647
imp 7676 89
all 7677
imp 7678 89
+ 7652 127
= 1602 7680
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
imp 7679 7685
imp 7686 89
* 873 1602
s 7688
= 1370 7689
imp 7690 89
all 7691
imp 7692 89
* 1 7689
+ 7694 262
= 1961 7695
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
imp 7693 7700
imp 7701 89
= 7 7689
imp 7703 89
all 7704
imp 7705 89
+ 7694 5
= 1961 7707
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
imp 7706 7712
imp 7713 89
imp 7714 2936
imp 7702 7715
* 951 1961
s 7717
= 169 7718
imp 7719 89
all 7720
imp 7721 89
* 1 7718
+ 7723 17
= 2634 7724
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
imp 7722 7729
imp 7730 89
= 7 7718
imp 7732 89
all 7733
imp 7734 89
+ 7723 5
= 2634 7736
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
imp 7735 7741
imp 7742 89
imp 7743 104
imp 7731 7744
all 7745
* 249 2634
s 7747
= 169 7748
imp 7749 89
all 7750
imp 7751 89
* 1 7748
+ 7753 17
= 2751 7754
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 7752 7759
imp 7760 89
= 7 7748
imp 7762 89
all 7763
imp 7764 89
+ 7753 5
= 2751 7766
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 7765 7771
imp 7772 89
imp 7773 104
imp 7761 7774
all 7775
all 7776
= 2939 264
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
imp 261 7782
imp 7783 89
= 2939 732
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
imp 731 7789
imp 7790 89
imp 7791 104
imp 7784 7792
all 7793
all 7794
all 7795
spec 745 838 1475
spec 7796 805 7797
spec 7777 262 7798
spec 7746 112 7799
spec 7716 1 7800
mp 7687 7801 1475
mp 7660 7802 1475
subst 7675 112 1 7803 1475
intro 7804
* 6 1602
s 7806
= 169 7807
imp 7808 89
all 7809
imp 7810 89
* 1 7807
+ 7812 17
= 1961 7813
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
imp 7811 7818
imp 7819 89
= 1 627
refl 262
law 7822
subst 7821 262 5 7645 7823
subst 7820 5 262 7824 1475
mp 7660 7805 7825
subst 7644 262 5 7645 7826
mp 6934 1475 7827
intro 7828
mp 7551 7629 7829
intro 7830
dne 7831
intro 7832
intro 7833
gen 7834
gen 7835
mp 7309 7549 7836
intro 7837
intro 7838
mp 7328 1475 1475
intro 7840
intro 7841
mp 7330 1475 7842
intro 7843
dne 7844
mp 7328 7839 7845
intro 7846
mp 7324 1475 1475
intro 7848
intro 7849
mp 7330 1475 7850
intro 7851
dne 7852
mp 7324 7847 7853
intro 7854
mp 7331 7855 1475
mp 7548 1475 7856
intro 7857
gen 7858
mp 7333 7537 7859
intro 7860
dne 7861
mp 7312 1475 7862
intro 7863
gen 7864
mp 7284 7301 7865
intro 7866
dne 7867
mp 7282 1475 7868
intro 7869
gen 7870
mp 7172 7271 7871
intro 7872
dne 7873
intro 7874
= 25 168
imp 7876 89
all 7877
imp 7878 89
imp 186 108
imp 7879 7880
spec 124 193 7478
spec 7881 17 7882
spec 102 1 1475
mp 102 7883 7884
mp 553 7885 1475
mp 449 7875 7886
intro 7887
intro 7888
gen 7889
mp 7196 7270 7890
mp 7175 7183 7891
intro 7892
intro 7893
intro 7894
gen 7895
gen 7896
gen 7897
gen 7898
mp 779 7162 7899
intro 7900
+ 585 5
= 7902 262
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 731 7907
imp 7908 89
+ 585 17
= 7910 262
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
imp 261 7915
imp 7916 89
= 780 5671
imp 7918 89
all 7919
imp 7920 89
* 5671 1
+ 7922 112
= 7923 627
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
imp 7921 7928
imp 7929 89
+ 7922 5
= 7931 627
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 5675 7936
imp 7937 89
imp 7938 2572
imp 7930 7939
* 7346 1
+ 7941 17
= 7942 634
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
imp 7350 7947
imp 7948 89
= 7 7346
imp 7950 89
all 7951
imp 7952 89
+ 7941 5
= 7954 634
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
imp 7953 7959
imp 7960 89
imp 7961 104
imp 7949 7962
all 7963
= 702 805
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
imp 701 7969
imp 7970 89
= 359 805
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 357 7976
imp 7977 89
imp 7978 104
imp 7971 7979
all 7980
all 7981
spec 721 127 1475
spec 7982 372 7983
spec 7964 5 7984
spec 7940 1 7985
imp 5684 7938
* 629 1
+ 7988 5
= 7989 634
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
imp 633 7994
imp 7995 89
imp 643 7996
all 7997
= 805 388
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
imp 377 8003
imp 8004 89
= 379 805
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
imp 377 8010
imp 8011 89
imp 8005 8012
all 8013
all 8014
spec 726 127 1475
spec 8015 112 8016
spec 7998 17 8017
spec 7987 5 8018
mp 271 8019 1475
mp 7917 7986 8020
spec 7987 1 8018
mp 739 8022 1475
mp 7909 8021 8023
intro 8024
intro 8025
gen 8026
gen 8027
gen 8028
gen 8029
gen 8030
mp 746 7901 8031
intro 8032
mp 377 1475 1475
intro 8034
intro 8035
mp 394 1475 8036
intro 8037
dne 8038
mp 377 1475 8039
mp 392 1475 1475
intro 8041
intro 8042
mp 394 1475 8043
intro 8044
dne 8045
spec 7912 1 1475
* 257 5
+ 8048 17
= 8049 1
subst 2849 127 388 1475 2851
= 8049 42
= 585 263
spec 66 373 1475
spec 8053 1 8054
refl 379
law 8056
subst 8052 378 387 8055 8057
subst 8050 388 127 8051 8058
mp 380 8047 8059
intro 8060
mp 7914 1475 8061
intro 8062
gen 8063
mp 391 8046 8064
intro 8065
dne 8066
mp 383 8040 8067
intro 8068
intro 8069
gen 8070
gen 8071
gen 8072
gen 8073
mp 727 8033 8074
intro 8075
imp 688 89
all 8077
+ 683 17
= 684 8079
= 1807 1485
imp 8081 2844
+ 1 262
= 8083 13
= 262 5
imp 8084 8085
all 8086
spec 46 112 1475
spec 8087 17 8088
spec 8082 683 8089
+ 3284 127
= 8091 1
* 678 1
+ 8093 112
+ 3284 112
= 8094 8095
imp 449 2572
imp 121 8097
spec 214 5 1475
spec 8098 1 8099
= 780 678
imp 8101 89
all 8102
imp 8103 89
= 677 1143
imp 8105 89
all 8106
imp 8107 89
+ 921 112
= 8109 627
+ 8093 127
= 8111 627
imp 8112 204
imp 8110 8113
imp 8108 8114
= 1370 873
imp 8116 89
all 8117
imp 8118 89
+ 1144 127
= 8120 634
* 1143 1
+ 8122 262
= 8123 634
imp 8124 204
imp 8121 8125
imp 8119 8126
all 8127
= 1514 951
imp 8129 89
all 8130
imp 8131 89
+ 1611 262
= 8133 805
* 873 1
+ 8135 17
= 8136 805
imp 8137 204
imp 8134 8138
imp 8132 8139
all 8140
all 8141
= 677 1174
imp 8143 89
all 8144
imp 8145 89
+ 2131 112
= 8147 838
* 951 1
+ 8149 17
= 8150 838
imp 8151 204
imp 8148 8152
imp 8146 8153
all 8154
all 8155
all 8156
= 684 1602
= 687 1602
imp 8159 204
imp 8158 8160
imp 682 8161
all 8162
all 8163
all 8164
all 8165
spec 696 262 1475
spec 8166 127 8167
spec 8157 17 8168
spec 8142 112 8169
spec 8128 1 8170
spec 8115 5 8171
mp 8104 8172 1475
mp 688 8173 1475
mp 685 8174 1475
mp 108 8100 8175
= 1370 1143
imp 8177 89
all 8178
imp 8179 89
= 8091 627
= 8094 627
imp 8182 449
imp 8181 8183
imp 8180 8184
= 1514 873
imp 8186 89
all 8187
imp 8188 89
+ 1144 262
= 8190 634
+ 8122 127
= 8192 634
imp 8193 204
imp 8191 8194
imp 8189 8195
all 8196
= 1542 951
imp 8198 89
all 8199
imp 8200 89
+ 1611 627
= 8202 805
imp 8203 8138
imp 8201 8204
all 8205
all 8206
spec 8157 112 8168
spec 8207 17 8208
spec 8197 5 8209
spec 8185 1 8210
mp 682 8211 1475
mp 685 8212 1475
mp 688 8213 1475
mp 204 8176 8214
subst 1828 5 1 8215 1887
subst 2573 1 5 8216 2577
refl 8079
law 8218
subst 8096 5 1 8217 8219
= 1 8109
refl 687
law 8222
subst 8221 687 262 1475 8223
subst 2846 687 8079 8220 8224
subst 8092 262 8079 8225 1475
mp 8080 8090 8226
mp 2633 1475 8227
intro 8228
gen 8229
mp 8078 1475 8230
intro 8231
dne 8232
mp 37 1475 8233
intro 8234
gen 8235
mp 705 1475 8236
intro 8237
dne 8238
intro 8239
mp 713 1475 1475
intro 8241
intro 8242
mp 715 1475 8243
intro 8244
dne 8245
mp 713 8240 8246
intro 8247
mp 357 1475 1475
intro 8249
intro 8250
mp 715 1475 8251
intro 8252
dne 8253
mp 357 8248 8254
intro 8255
mp 716 8256 1475
intro 8257
mp 706 1475 1475
intro 8259
intro 8260
mp 708 1475 8261
intro 8262
dne 8263
mp 706 8258 8264
intro 8265
mp 701 1475 1475
intro 8267
intro 8268
mp 708 1475 8269
intro 8270
dne 8271
mp 701 8266 8272
intro 8273
mp 709 8274 1475
intro 8275
intro 8276
gen 8277
gen 8278
gen 8279
gen 8280
mp 722 8076 8281
intro 8282
s 8091
+ 8284 1
= 8285 8091
imp 8286 89
all 8287
imp 8288 89
spec 181 684 1475
+ 8109 1
= 8291 8091
imp 8292 89
all 8293
imp 8294 89
= 8285 8109
imp 8296 89
all 8297
imp 8298 89
+ 3556 262
s 8300
+ 8301 1
* 1143 17
+ 8303 127
= 8302 8304
imp 8305 89
all 8306
imp 8307 89
+ 8304 1
= 8309 5
imp 8310 89
all 8311
imp 8312 89
= 8302 5
imp 8314 89
all 8315
imp 8316 89
imp 8313 8317
imp 8308 8318
+ 4079 627
s 8320
+ 8321 1
= 8322 17
imp 8323 89
all 8324
imp 8325 89
= 8322 5
imp 8327 89
all 8328
imp 8329 89
imp 108 8330
imp 8326 8331
all 8332
s 684
spec 125 8334 1475
spec 8333 687 8335
spec 8319 684 8336
+ 3284 678
+ 8338 1
= 8339 8109
imp 8340 89
all 8341
imp 8342 89
= 8285 8338
imp 8344 89
all 8345
imp 8346 89
+ 3556 1143
= 8302 8348
imp 8349 89
all 8350
imp 8351 89
+ 8348 1
= 8353 5
imp 8354 89
all 8355
imp 8356 89
imp 8357 8317
imp 8352 8358
+ 683 676
spec 8333 8360 8335
spec 8359 687 8361
+ 3284 676
+ 8363 1
= 8364 8338
imp 8365 89
all 8366
imp 8367 89
= 8285 8363
imp 8369 89
all 8370
imp 8371 89
+ 3556 678
= 8302 8373
imp 8374 89
all 8375
imp 8376 89
+ 8373 1
= 8378 5
imp 8379 89
all 8380
imp 8381 89
imp 8382 8317
imp 8377 8383
+ 683 249
spec 8333 8385 8335
spec 8384 8360 8386
= 8334 8385
= 8284 1
imp 8389 8317
spec 110 8334 1475
spec 8390 8385 8391
= 1 8363
addS 683 112
law 8394
refl 8385
law 8396
subst 8393 8385 8334 8395 8397
mp 8388 8392 8398
mp 8372 8387 8399
+ 3284 1
= 8401 3284
imp 8402 89
all 8403
imp 8404 89
+ 3556 1
= 8406 3556
imp 8407 89
all 8408
imp 8409 89
+ 3556 5
= 8378 8411
imp 8412 89
all 8413
imp 8414 89
imp 5874 8415
imp 8410 8416
+ 4079 1
= 8418 4079
imp 8419 89
all 8420
imp 8421 89
+ 4079 17
+ 8423 1
+ 4079 5
= 8424 8425
imp 8426 89
all 8427
imp 8428 89
imp 108 8429
imp 8422 8430
all 8431
+ 4129 1
= 8433 112
imp 8434 89
all 8435
imp 8436 89
+ 4129 17
+ 8438 1
= 8439 135
imp 8440 89
all 8441
imp 8442 89
imp 108 8443
imp 8437 8444
all 8445
all 8446
spec 144 683 1475
spec 8447 683 8448
spec 8432 249 8449
spec 8417 676 8450
spec 92 683 1475
mp 8405 8451 8452
mp 682 8453 1475
mp 8368 8400 8454
mp 8347 8362 8455
+ 921 1
= 8457 8109
imp 8458 89
all 8459
imp 8460 89
= 8339 921
imp 8462 89
all 8463
imp 8464 89
= 8353 8303
imp 8466 89
all 8467
imp 8468 89
+ 8303 1
= 8470 5
imp 8471 89
all 8472
imp 8473 89
imp 8474 8357
imp 8469 8475
+ 4079 873
+ 8477 1
= 8478 17
imp 8479 89
all 8480
imp 8481 89
= 8478 5
imp 8483 89
all 8484
imp 8485 89
imp 108 8486
imp 8482 8487
all 8488
spec 125 8360 1475
spec 8489 686 8490
spec 8476 687 8491
* 678 168
+ 8493 1
= 8494 921
imp 8495 89
all 8496
imp 8497 89
= 8339 8493
imp 8499 89
all 8500
imp 8501 89
* 1143 249
= 8353 8503
imp 8504 89
all 8505
imp 8506 89
+ 8503 1
= 8508 5
imp 8509 89
all 8510
imp 8511 89
imp 8512 8357
imp 8507 8513
* 676 6
spec 8489 8515 8490
spec 8514 686 8516
= 8360 8515
= 8338 1
imp 8519 8357
spec 110 8360 1475
spec 8520 8515 8521
= 1 8493
mulS 676 5
law 8524
refl 8515
law 8526
subst 8523 8515 8360 8525 8527
mp 8518 8522 8528
mp 8502 8517 8529
= 1370 678
imp 8531 89
all 8532
imp 8533 89
= 1514 1143
imp 8535 89
all 8536
imp 8537 89
= 8508 1144
imp 8539 89
all 8540
imp 8541 89
imp 7244 8542
imp 8538 8543
= 1542 873
imp 8545 89
all 8546
imp 8547 89
* 873 17
+ 8549 1
= 8550 1611
imp 8551 89
all 8552
imp 8553 89
imp 108 8554
imp 8548 8555
all 8556
+ 951 1
= 8558 112
imp 8559 89
all 8560
imp 8561 89
* 951 17
+ 8563 1
= 8564 148
imp 8565 89
all 8566
imp 8567 89
imp 108 8568
imp 8562 8569
all 8570
all 8571
spec 157 676 1475
spec 8572 676 8573
spec 8557 6 8574
spec 8544 1 8575
spec 92 676 1475
mp 8534 8576 8577
mp 186 8578 1475
mp 8498 8530 8579
mp 8465 8492 8580
= 687 687
spec 8459 17 1475
mp 8582 8583 8223
intro 8584
mp 8461 8581 8585
mp 8343 8456 8586
mp 8299 8337 8587
= 687 684
= 8109 1
imp 8590 8313
spec 110 687 1475
spec 8591 684 8592
= 1 8091
refl 684
law 8595
subst 8594 684 262 1475 8596
subst 8590 262 684 8597 1475
mp 8589 8593 8598
mp 8295 8588 8599
mp 8289 8290 8600
intro 8601
imp 204 89
spec 674 1 1475
spec 673 5 8604
mp 8603 8605 1475
mp 186 8602 8606
intro 8607
dne 8608
intro 8609
intro 8610
intro 8611
gen 8612
gen 8613
gen 8614
gen 8615
gen 8616
gen 8617
mp 697 8283 8618
intro 8619
imp 2573 89
spec 210 1 1475
spec 209 5 8622
imp 457 449
spec 206 5 1475
spec 8624 1 8625
mp 200 8626 1475
mp 204 8623 8627
imp 2572 121
spec 110 5 1475
spec 8629 1 8630
subst 2573 1 5 1475 2577
mp 104 8631 8632
mp 108 1475 8633
intro 8634
mp 8621 8628 8635
intro 8636
gen 8637
gen 8638
mp 675 8620 8639
intro 8640
+ 5 387
= 8642 127
spec 7473 387 1475
* 5 257
+ 17 8645
= 8646 1
= 25 42
spec 15 5 1475
spec 8648 387 8649
subst 8647 388 127 8051 8650
mp 8643 8644 8651
intro 8652
mp 7475 1475 8653
intro 8654
gen 8655
mp 391 8046 8656
intro 8657
dne 8658
intro 8659
gen 8660
gen 8661
gen 8662
gen 8663
mp 672 8641 8664
intro 8665
= 7 127
imp 8667 89
all 8668
imp 8669 89
* 6194 1
* 5671 17
s 8672
= 8671 8673
imp 8674 89
all 8675
imp 8676 89
imp 8670 8677
all 8678
imp 8679 89
all 8680
imp 204 498
imp 414 8682
all 8683
* 6 627
s 8685
* 8686 1
* 3506 17
s 8688
= 8687 8689
imp 8690 89
all 8691
imp 8692 89
imp 553 8693
all 8694
imp 8695 89
all 8696
imp 8697 89
imp 8684 8698
imp 490 8699
spec 570 17 1475
spec 8700 5 8701
mp 608 8702 1475
mp 615 8703 1475
+ 5676 112
= 5 8705
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
imp 7921 8710
imp 8711 89
imp 814 6934
imp 798 8713
all 8714
all 8715
imp 8716 89
imp 8712 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
s 8048
* 256 262
+ 8724 17
* 8723 8725
+ 262 8726
= 8727 264
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
imp 261 8732
imp 8733 89
* 7346 112
s 8735
* 7345 634
+ 8737 127
* 8736 8738
+ 634 8739
= 8740 636
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
imp 633 8745
imp 8746 89
imp 643 8747
imp 626 8748
all 8749
all 8750
imp 8751 89
imp 8734 8752
imp 8753 89
s 378
* 372 127
+ 8756 5
* 8755 8757
+ 127 8758
spec 8720 8759 1475
= 25 256
imp 8761 89
all 8762
imp 8763 89
imp 121 7620
spec 175 5 1475
spec 8765 372 8766
= 128 256
imp 8768 89
all 8769
imp 8770 89
= 25 127
imp 8772 89
all 8773
imp 8774 89
= 113 262
imp 8776 89
all 8777
imp 8778 89
imp 6715 121
imp 8779 8780
= 128 17
imp 8782 89
all 8783
imp 8784 89
imp 108 750
imp 8785 8786
all 8787
spec 125 5 1475
spec 8788 112 8789
spec 8781 372 8790
mp 8775 8791 1475
+ 5255 1
= 8793 256
imp 8794 89
all 8795
imp 8796 89
= 128 5255
imp 8798 89
all 8799
imp 8800 89
= 6711 5278
imp 8802 89
all 8803
imp 8804 89
+ 5278 1
= 8806 5
imp 8807 89
all 8808
imp 8809 89
imp 8810 6715
imp 8805 8811
= 6723 17
imp 8813 89
all 8814
imp 8815 89
imp 108 6727
imp 8816 8817
all 8818
spec 125 112 1475
spec 8819 3475 8820
spec 8812 372 8821
= 112 3475
imp 2936 6715
spec 110 112 1475
spec 8824 3475 8825
= 1 5255
spec 56 112 1475
refl 3475
law 8829
subst 8827 3475 112 8828 8830
mp 8823 8826 8831
mp 8801 8822 8832
= 128 127
imp 8834 89
all 8835
imp 8836 89
= 216 249
imp 8838 89
all 8839
imp 8840 89
= 216 676
imp 8842 89
all 8843
imp 8844 89
= 8806 683
imp 8846 89
all 8847
imp 8848 89
imp 6715 8849
imp 8845 8850
= 216 678
imp 8852 89
all 8853
imp 8854 89
+ 4418 1
= 8856 921
imp 8857 89
all 8858
imp 8859 89
imp 108 8860
imp 8855 8861
all 8862
= 8856 148
imp 8864 89
all 8865
imp 8866 89
imp 108 8867
imp 608 8868
all 8869
all 8870
spec 157 51 1475
spec 8871 168 8872
spec 8863 112 8873
spec 8851 112 8874
spec 329 17 1475
mp 8841 8875 8876
spec 92 112 1475
mp 8837 8877 8878
mp 8797 8833 8879
mp 8771 8792 8880
mp 8764 8767 8881
mp 261 1475 8882
* 1 8757
+ 8884 127
* 8885 373
+ 8886 5
= 8759 8887
spec 8729 8885 1475
s 585
* 8890 8725
+ 262 8891
* 1 8725
+ 8893 262
* 8894 257
+ 8895 17
= 8892 8896
s 7922
* 5670 627
+ 8899 5
* 8898 8900
+ 627 8901
* 1 8900
+ 8903 627
* 8904 5671
+ 8905 5
= 8902 8906
all 8907
s 7941
* 7345 17
+ 8910 5
* 8909 8911
+ 17 8912
* 1 8911
+ 8914 17
* 8915 7346
+ 8916 5
= 8913 8917
all 8918
all 8919
spec 583 372 1475
spec 8920 127 8921
spec 8908 5 8922
spec 8897 1 8923
mp 8888 8889 8924
intro 8925
mp 8731 8883 8926
intro 8927
mp 8734 1475 8928
= 7988 8739
imp 8930 89
all 8931
imp 8932 89
* 5467 1
= 8934 5
imp 8935 89
all 8936
imp 8937 89
+ 805 5
= 8939 5473
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
imp 5471 8944
imp 8945 89
imp 8938 8946
imp 5480 8947
+ 8899 112
* 8673 8949
= 169 5486
imp 8951 89
all 8952
imp 8953 89
+ 5491 17
= 838 8955
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
imp 8954 8960
imp 8961 89
* 5486 1
= 8963 5
imp 8964 89
all 8965
imp 8966 89
+ 838 5
= 8968 8955
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
imp 8954 8973
imp 8974 89
imp 8967 8975
imp 8962 8976
all 8977
* 3698 1
= 8979 5
imp 8980 89
all 8981
imp 8982 89
+ 1602 5
= 8984 3704
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
imp 3702 8989
imp 8990 89
imp 8983 8991
imp 3711 8992
all 8993
all 8994
= 1961 264
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
imp 261 9000
imp 9001 89
+ 1961 5
= 9003 264
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
imp 261 9008
imp 9009 89
imp 589 9010
imp 9002 9011
all 9012
all 9013
all 9014
spec 603 627 1475
spec 9015 262 9016
spec 8995 5 9017
spec 8978 1 9018
spec 8948 8950 9019
mp 643 9020 1475
= 7988 8736
imp 9022 89
all 9023
imp 9024 89
* 1143 634
s 9026
* 9027 127
s 9028
= 8934 9029
imp 9030 89
all 9031
imp 9032 89
* 9029 5
= 8934 9034
imp 9035 89
all 9036
imp 9037 89
imp 9033 9038
= 8963 17
imp 9040 89
all 9041
imp 9042 89
= 8963 69
imp 9044 89
all 9045
imp 9046 89
imp 9043 9047
all 9048
spec 434 6194 1475
spec 9049 8673 9050
spec 9039 8949 9051
= 7 627
imp 9053 89
all 9054
imp 9055 89
* 6 634
s 9057
* 9058 1
= 9059 9029
imp 9060 89
all 9061
imp 9062 89
imp 9056 9063
spec 9064 5 1475
mp 626 9065 1475
mp 9025 9052 9066
mp 8933 9021 9067
intro 9068
intro 9069
gen 9070
gen 9071
mp 8751 8929 9072
intro 9073
mp 8754 8760 9074
intro 9075
mp 8722 1475 9076
intro 9077
gen 9078
mp 8681 8704 9079
intro 9080
dne 9081
intro 9082
intro 9083
intro 9084
gen 9085
gen 9086
gen 9087
gen 9088
mp 667 8666 9089
intro 9090
mp 261 1475 1475
intro 9092
intro 9093
mp 270 1475 9094
intro 9095
dne 9096
mp 261 1475 9097
mp 268 1475 1475
intro 9099
intro 9100
mp 270 1475 9101
intro 9102
dne 9103
+ 627 17
= 9105 8705
imp 9106 89
all 9107
imp 9108 89
= 7922 17
imp 9110 89
all 9111
+ 634 112
+ 7351 127
= 9113 9114
imp 9115 89
all 9116
imp 9117 89
* 8 5671
+ 9119 112
= 9105 9120
spec 9116 8 1475
* 18 7346
+ 9123 127
= 1485 9124
* 5 5671
+ 9126 112
= 1 634
refl 627
law 9129
subst 9128 627 9127 1475 9130
* 17 7346
+ 9132 127
+ 9133 1
= 9134 9124
* 7346 5
= 1 9136
refl 7922
law 9138
subst 9137 7922 17 1475 9139
subst 1486 17 7922 9140 1805
+ 9133 9136
= 9142 1
* 127 262
* 1 9144
* 1 262
* 5 9144
* 5 262
+ 9148 112
+ 9147 9149
+ 5 9150
+ 9146 9151
+ 9145 9152
+ 1 9153
= 1 9124
= 9124 1
+ 9147 9148
+ 5 9157
+ 9146 9158
+ 9145 9159
+ 1 9160
+ 9161 112
* 262 627
* 5 9163
* 5 627
* 17 9163
* 17 627
+ 9166 9167
+ 17 9168
+ 9165 9169
+ 9164 9170
+ 5 9171
+ 9172 127
= 9173 1
+ 9160 112
+ 1 9175
+ 9171 127
+ 5 9177
= 9178 8
= 9177 1
+ 9159 112
+ 9145 9181
+ 9170 127
+ 9164 9183
+ 9164 1
= 9184 9185
= 9183 1
+ 9158 112
+ 9146 9188
+ 9169 127
+ 9165 9190
+ 9165 1
= 9191 9192
= 9190 1
+ 9157 112
+ 5 9195
+ 9168 127
+ 17 9197
= 9198 25
+ 9168 1
+ 9167 1
+ 9166 9201
= 9200 9202
* 627 634
* 112 9204
+ 9205 5
+ 9206 1
+ 9205 8
= 9207 9208
all 9209
spec 23 9147 1475
spec 9210 9148 9211
spec 9203 112 9212
refl 9196
law 9214
subst 9199 9195 9150 9213 9215
+ 9169 1
+ 17 9200
= 9217 9218
+ 112 8
= 159 9220
all 9221
spec 23 5 1475
spec 9222 9157 9223
spec 9219 112 9224
subst 9194 9196 9151 9216 9225
refl 9189
law 9227
subst 9193 9188 9151 9226 9228
+ 9170 1
+ 9165 9217
= 9230 9231
* 17 634
+ 9233 5
+ 9234 1
+ 9233 8
= 9235 9236
all 9237
spec 23 9146 1475
spec 9238 9158 9239
spec 9232 112 9240
subst 9187 9189 9152 9229 9241
refl 9182
law 9243
subst 9186 9181 9152 9242 9244
+ 9171 1
+ 9164 9230
= 9246 9247
* 17 9204
+ 9249 5
+ 9250 1
+ 9249 8
= 9251 9252
all 9253
spec 23 9145 1475
spec 9254 9159 9255
spec 9248 112 9256
subst 9180 9182 9153 9245 9257
refl 9176
law 9259
subst 9179 9175 9153 9258 9260
+ 9172 1
+ 5 9246
= 9262 9263
spec 23 1 1475
spec 22 9160 9265
spec 9264 112 9266
subst 9174 9176 9154 9261 9267
= 9124 1807
= 9123 1
+ 9144 262
+ 51 9271
* 13 9272
+ 9163 627
+ 51 9274
* 5978 9275
= 9276 1
+ 9145 9146
+ 1 9278
+ 9279 9158
+ 9164 9165
+ 5 9281
+ 9282 9169
= 9283 1
+ 9278 9158
+ 1 9285
+ 9281 9169
+ 5 9287
= 9288 8
+ 9281 1
+ 9164 9192
= 9290 9291
spec 9254 9146 9255
spec 9292 9158 9293
refl 9286
law 9295
subst 9289 9285 9160 9294 9296
+ 9282 1
+ 5 9290
= 9298 9299
spec 22 9278 9265
spec 9300 9158 9301
subst 9284 9286 9161 9297 9302
* 1 9272
* 5 9272
+ 9304 9305
* 5 9275
* 17 9275
+ 9307 9308
= 9309 1
+ 9279 9305
+ 9282 9308
= 9312 9298
= 9308 1
* 5 51
* 5 9271
+ 9315 9316
* 17 51
* 17 9274
+ 9318 9319
= 9320 1
+ 5 9316
+ 17 9319
= 9323 25
+ 9163 1
* 17 9325
+ 9166 70
= 9326 9327
* 112 8
+ 148 423
= 9329 9330
all 9331
spec 74 5 1475
spec 9332 9144 9333
spec 9328 262 9334
refl 9322
law 9336
subst 9324 9316 9157 9335 9337
+ 1 9319
= 9320 9339
spec 53 5 1475
refl 9317
law 9342
subst 9340 9315 5 9341 9343
subst 9321 9322 9158 9338 9344
* 17 216
+ 9318 70
= 9346 9347
spec 9332 51 9333
spec 9348 9271 9349
subst 9314 9317 9158 9345 9350
refl 9311
law 9352
subst 9313 9305 9158 9351 9353
+ 1 9308
= 9309 9355
= 9307 1
* 1 9271
+ 52 9358
* 5 9274
+ 9315 9360
= 9361 1
+ 1 9358
+ 5 9360
= 9364 8
* 5 9325
+ 9164 59
= 9366 9367
spec 74 1 1475
spec 73 9144 9369
spec 9368 262 9370
refl 9363
law 9372
subst 9365 9358 9278 9371 9373
+ 1 9360
= 9361 9375
spec 53 1 1475
refl 9359
law 9378
subst 9376 52 1 9377 9379
subst 9362 9363 9279 9374 9380
* 5 216
+ 9315 59
= 9382 9383
spec 73 51 9369
spec 9384 9271 9385
subst 9357 9359 9279 9381 9386
refl 9306
law 9388
subst 9356 9304 9279 9387 9389
subst 9310 9311 9280 9354 9390
* 5978 1
+ 59 70
= 9392 9393
spec 80 1 1475
spec 79 5 9395
spec 9394 9272 9396
subst 9277 9306 9280 9391 9397
subst 9277 9280 9161 9303 9398
* 13 5671
* 5978 7346
= 9401 9392
= 7346 1
+ 9271 51
+ 9274 51
= 9405 1
+ 51 262
+ 9144 9407
+ 9163 216
+ 51 9325
= 9409 9410
+ 9204 8
+ 9204 1
+ 5 9413
= 9412 9414
all 9415
spec 34 9144 1475
spec 9416 51 9417
spec 9411 262 9418
+ 262 51
+ 9144 9420
+ 627 51
+ 9163 9422
= 9423 9325
+ 1 627
= 6723 9425
spec 15 262 1475
spec 9426 51 9427
refl 9421
law 9429
subst 9424 9420 9407 9428 9430
+ 9274 1
+ 9163 6723
= 9432 9433
+ 9204 5
+ 9435 1
= 9436 9412
all 9437
spec 23 9144 1475
spec 9438 262 9439
spec 9434 51 9440
subst 9406 9421 9408 9431 9441
subst 9406 9408 9272 9419 9442
s 9271
= 1 9405
+ 9271 0
s 9446
+ 9274 0
s 9448
= 9449 193
add0 9271
law 9451
refl 9447
law 9453
subst 9450 9446 9271 9452 9454
addS 9271 0
law 9456
subst 9406 9447 9444 9455 9457
refl 9404
law 9459
subst 9445 9404 9444 9458 9460
= 7346 193
= 7345 1
+ 51 127
* 9464 262
* 9407 627
= 9466 1
+ 262 9144
spec 9426 9144 9427
+ 5278 9144
* 51 627
+ 9471 9163
+ 1 9163
= 9472 9473
spec 56 262 1475
refl 9470
law 9476
subst 9474 5278 262 9475 9477
* 9407 1
* 262 1
+ 55 9480
= 9479 9481
+ 51 5
* 9483 1
+ 55 59
= 9484 9485
all 9486
spec 80 51 1475
spec 9487 127 9488
spec 9482 262 9489
subst 9467 9470 9468 9478 9490
subst 9467 9468 9271 9469 9491
* 1 627
= 7345 9493
= 678 1
+ 127 51
= 6711 8083
spec 15 127 1475
spec 9497 51 9498
= 1 9420
= 9420 1
+ 127 0
s 9502
+ 262 0
s 9504
= 9505 193
add0 127
law 9507
refl 9503
law 9509
subst 9506 9502 127 9508 9510
addS 127 0
law 9512
subst 9501 9503 676 9511 9513
refl 9496
law 9515
subst 9500 9496 676 9514 9516
subst 9495 9496 9464 9499 9517
refl 5670
law 9519
subst 9494 676 9464 9518 9520
subst 9463 9465 9271 9492 9521
refl 5671
law 9523
subst 9462 5670 9271 9522 9524
subst 9403 9444 9404 9461 9525
subst 9403 9404 9272 9443 9526
refl 9400
law 9528
subst 9402 5671 9272 9527 9529
= 9123 7351
spec 8648 1 8649
refl 9119
law 9533
subst 9531 8 13 9532 9534
subst 9270 9400 9273 9530 9535
subst 9270 9273 9161 9399 9536
refl 9120
law 9538
subst 9269 9119 9161 9537 9539
subst 9156 9162 9154 9268 9540
subst 9155 9120 9154 9541 9539
+ 9151 9279
+ 9167 127
+ 9166 9544
+ 17 9545
+ 9546 9282
= 9547 1
+ 9146 9150
+ 9145 9549
+ 1 9550
+ 5 9551
+ 9165 9545
+ 9164 9553
+ 5 9554
+ 17 9555
= 9556 1
+ 5 9550
+ 1 9558
+ 17 9554
+ 5 9560
= 9561 8
= 9560 1
+ 5 9549
+ 9145 9564
+ 17 9553
+ 9164 9566
= 9567 9185
+ 17 9192
+ 9165 25
= 9569 9570
+ 5 113
= 9220 9572
all 9573
spec 34 5 1475
spec 9574 9146 9575
spec 9571 9150 9576
refl 9565
law 9578
subst 9568 9564 9152 9577 9579
+ 17 9185
+ 9164 25
= 9581 9582
spec 9574 9145 9575
spec 9583 9549 9584
subst 9563 9565 9153 9580 9585
refl 9559
law 9587
subst 9562 9558 9153 9586 9588
spec 9574 1 9575
spec 32 9550 9590
subst 9557 9559 9154 9589 9591
+ 9150 9279
+ 5 9593
+ 9545 9282
+ 17 9595
= 9596 25
= 9595 1
+ 9146 9149
+ 9145 9599
+ 1 9600
+ 9147 9601
+ 9165 9544
+ 9164 9603
+ 5 9604
+ 9166 9605
= 9606 1
+ 9147 9600
+ 1 9608
+ 9166 9604
+ 5 9610
= 9611 8
= 9610 1
+ 9147 9599
+ 9145 9614
+ 9166 9603
+ 9164 9616
= 9617 9185
+ 9166 9192
+ 9166 1
+ 9165 9620
= 9619 9621
+ 9205 1
+ 5 9623
= 9208 9624
all 9625
spec 34 9147 1475
spec 9626 9146 9627
spec 9622 9149 9628
refl 9615
law 9630
subst 9618 9614 9549 9629 9631
+ 9166 9185
+ 9164 9620
= 9633 9634
spec 9626 9145 9627
spec 9635 9599 9636
subst 9613 9615 9550 9632 9637
refl 9609
law 9639
subst 9612 9608 9550 9638 9640
+ 9166 8
+ 5 9620
= 9642 9643
spec 9626 1 9627
spec 9644 9600 9645
subst 9607 9609 9551 9641 9646
+ 9149 9279
+ 9147 9648
+ 9544 9282
+ 9166 9650
= 9651 9620
= 9650 1
+ 9146 112
+ 9145 9654
+ 1 9655
+ 9148 9656
+ 9165 127
+ 9164 9658
+ 5 9659
+ 9167 9660
= 9661 1
+ 9148 9655
+ 1 9663
+ 9167 9659
+ 5 9665
= 9666 8
= 9665 1
+ 9148 9654
+ 9145 9669
+ 9167 9658
+ 9164 9671
= 9672 9185
+ 9167 9192
+ 9165 9201
= 9674 9675
* 112 634
+ 9677 8
+ 9677 1
+ 5 9679
= 9678 9680
all 9681
spec 34 9148 1475
spec 9682 9146 9683
spec 9676 112 9684
refl 9670
law 9686
subst 9673 9669 9599 9685 9687
+ 9167 9185
+ 9164 9201
= 9689 9690
spec 9682 9145 9683
spec 9691 9654 9692
subst 9668 9670 9600 9688 9693
refl 9664
law 9695
subst 9667 9663 9600 9694 9696
+ 9167 8
+ 5 9201
= 9698 9699
spec 9682 1 9683
spec 9700 9655 9701
subst 9662 9664 9601 9697 9702
+ 112 9279
+ 9148 9704
+ 127 9282
+ 9167 9706
= 9707 9201
= 9706 1
+ 112 9278
+ 1 9710
+ 127 9281
+ 5 9712
= 9713 8
= 9712 1
+ 112 9146
+ 9145 9716
+ 127 9165
+ 9164 9718
= 9719 9185
spec 1808 9146 1809
refl 9717
law 9722
subst 9720 9716 9654 9721 9723
+ 127 9185
+ 9164 128
= 9725 9726
+ 262 8
+ 5 6711
= 9728 9729
all 9730
spec 34 112 1475
spec 9731 9145 9732
spec 9727 9146 9733
subst 9715 9717 9655 9724 9734
refl 9711
law 9736
subst 9714 9710 9655 9735 9737
+ 127 8
+ 5 128
= 9739 9740
spec 9731 1 9732
spec 9741 9278 9742
subst 9709 9711 9656 9738 9743
refl 9705
law 9745
subst 9708 9704 9656 9744 9746
+ 9544 1
+ 9167 128
= 9748 9749
+ 9677 5
+ 9751 1
= 9752 9678
all 9753
spec 23 9148 1475
spec 9754 112 9755
spec 9750 9279 9756
subst 9653 9705 9657 9747 9757
subst 9653 9657 9601 9703 9758
refl 9649
law 9760
subst 9652 9648 9601 9759 9761
+ 9545 1
+ 9166 9748
= 9763 9764
spec 9210 9149 9211
spec 9765 9279 9766
subst 9598 9649 9602 9762 9767
subst 9598 9602 9551 9647 9768
refl 9594
law 9770
subst 9597 9593 9551 9769 9771
+ 9546 1
+ 17 9763
= 9773 9774
spec 9222 9150 9223
spec 9775 9279 9776
subst 9548 9594 9552 9772 9777
subst 9548 9552 9154 9592 9778
+ 9151 7922
+ 9546 9136
= 9781 9773
= 9136 1
* 9272 1
* 9275 5
= 9785 1
* 9271 1
+ 55 9787
* 9274 5
+ 217 9789
= 9790 1
+ 1 9787
+ 5 9789
= 9793 8
= 9789 1
* 9144 1
+ 9796 9480
* 9163 5
* 627 5
+ 9798 9799
= 9800 1
+ 9145 9480
+ 9164 9799
= 9803 9185
* 627 1
= 9805 9493
spec 66 262 1475
spec 9806 1 9807
refl 9802
law 9809
subst 9804 9480 9146 9808 9810
+ 1 9799
= 9800 9812
= 9798 1
* 127 9146
* 262 9165
= 9816 1
* 1 127
* 9818 262
* 9148 1
* 5 9480
= 9820 9821
spec 86 1 1475
spec 85 127 9823
spec 9822 262 9824
* 127 1
* 9826 262
* 262 5
* 9828 627
= 9829 9493
= 9480 9146
spec 66 127 1475
spec 9831 1 9832
refl 9827
law 9834
subst 9830 9826 9818 9833 9835
= 1 9829
* 9828 1
* 262 59
= 9838 9839
* 9799 1
* 627 59
= 9841 9842
all 9843
spec 86 127 1475
spec 9844 1 9845
spec 9840 262 9846
subst 9837 9827 9815 9847 9835
subst 9817 9827 9819 9836 9848
subst 9817 9819 9145 9825 9849
* 127 9480
* 262 9799
= 9852 9480
refl 9851
law 9854
subst 9853 9480 9146 9808 9855
* 9163 1
* 262 9805
= 9857 9858
spec 9844 262 9845
spec 9859 1 9860
subst 9814 9851 9815 9856 9861
subst 9814 9815 9145 9850 9862
refl 9797
law 9864
subst 9813 9796 9145 9863 9865
subst 9801 9802 9278 9811 9866
* 9274 1
+ 9857 9805
= 9868 9869
* 9435 1
* 9204 1
+ 9872 59
= 9871 9873
all 9874
spec 80 9144 1475
spec 9875 262 9876
spec 9870 1 9877
subst 9795 9797 9278 9867 9878
refl 9792
law 9880
subst 9794 9787 9278 9879 9881
+ 1 9789
= 9790 9883
spec 56 1 1475
refl 9788
law 9886
subst 9884 55 1 9885 9887
subst 9791 9792 9279 9882 9888
* 9275 1
+ 55 9868
= 9890 9891
spec 9487 9271 9488
spec 9892 1 9893
subst 9786 9788 9279 9889 9894
= 9136 64
subst 9896 5671 9272 9527 9139
subst 9783 9784 9279 9895 9897
refl 9780
law 9899
subst 9782 7922 9279 9898 9900
+ 1 9136
= 9142 9902
= 9133 1
= 9133 1807
= 9132 1
= 9132 70
refl 9126
law 9908
subst 9907 5671 9272 9527 9909
subst 9906 9305 9158 9351 9910
refl 9127
law 9912
subst 9905 9126 9158 9911 9913
subst 9904 9188 9151 9226 9914
+ 9127 7922
refl 9916
law 9917
subst 9903 9127 9151 9915 9918
subst 9143 9780 9543 9901 9919
subst 9143 9543 9154 9779 9920
subst 9143 9154 9120 9542 9921
subst 9135 7922 17 9141 9922
subst 9125 9127 627 9131 9923
mp 9121 9122 9924
intro 9925
mp 9118 1475 9926
intro 9927
gen 9928
mp 9112 1475 9929
intro 9930
dne 9931
mp 9109 1475 9932
intro 9933
gen 9934
mp 267 9104 9935
intro 9936
dne 9937
mp 594 9098 9938
intro 9939
intro 9940
intro 9941
gen 9942
gen 9943
gen 9944
gen 9945
gen 9946
mp 604 9091 9947
intro 9948
* 127 112
+ 9950 17
* 781 9951
+ 112 9952
= 9953 1
* 5 112
* 1 9955
* 17 112
* 1 9957
* 112 112
* 17 9959
* 1 9960
+ 17 9957
+ 5 9962
+ 9961 9963
+ 9958 9964
+ 9956 9965
+ 64 9966
* 5 9951
+ 9968 112
* 9969 676
+ 9970 17
= 1 9971
= 9971 1
+ 9961 9962
+ 9958 9974
+ 9956 9975
+ 64 9976
+ 9977 5
* 5 17
* 17 127
* 5 9980
* 112 127
* 5 9982
* 127 127
* 112 9984
* 5 9985
+ 112 9982
+ 9986 9987
+ 9983 9988
+ 9981 9989
+ 9979 9990
+ 9991 17
= 9992 1
+ 9976 5
+ 64 9994
+ 9990 17
+ 9979 9996
+ 9979 1
= 9997 9998
= 9996 1
+ 9975 5
+ 9956 10001
+ 9989 17
+ 9981 10003
+ 9981 1
= 10004 10005
= 10003 1
+ 9974 5
+ 9958 10008
+ 9988 17
+ 9983 10010
+ 9983 1
= 10011 10012
= 10010 1
+ 9962 5
+ 9961 10015
+ 9987 17
+ 9986 10017
+ 9986 1
= 10018 10019
= 10017 1
+ 5 9957
+ 17 10022
+ 112 25
+ 17 113
= 10024 10025
all 9741
spec 34 17 1475
spec 10027 5 10028
spec 10026 9957 10029
+ 9957 5
+ 17 10031
+ 9982 17
+ 112 10033
= 10034 113
+ 9982 1
+ 1 9982
= 10036 10037
spec 15 9957 1475
spec 10038 5 10039
refl 10032
law 10041
subst 10035 10031 10022 10040 10042
+ 9987 1
+ 112 10036
= 10044 10045
+ 1483 1
= 10047 9739
all 10048
spec 23 17 1475
spec 10049 9957 10050
spec 10046 5 10051
subst 10021 10032 10023 10043 10052
subst 10021 10023 9963 10030 10053
refl 10016
law 10055
subst 10020 10015 9963 10054 10056
+ 9988 1
+ 9986 10044
= 10058 10059
* 262 262
* 127 10061
* 17 10062
+ 10063 5
+ 10064 1
+ 10063 8
= 10065 10066
all 10067
spec 23 9961 1475
spec 10068 9962 10069
spec 10060 5 10070
subst 10014 10016 9964 10057 10071
refl 10009
law 10073
subst 10013 10008 9964 10072 10074
+ 9989 1
+ 9983 10058
= 10076 10077
* 17 9144
+ 10079 5
+ 10080 1
+ 10079 8
= 10081 10082
all 10083
spec 23 9958 1475
spec 10084 9974 10085
spec 10078 5 10086
subst 10007 10009 9965 10075 10087
refl 10002
law 10089
subst 10006 10001 9965 10088 10090
+ 9990 1
+ 9981 10076
= 10092 10093
* 112 262
* 17 10095
+ 10096 5
+ 10097 1
+ 10096 8
= 10098 10099
all 10100
spec 23 9956 1475
spec 10101 9975 10102
spec 10094 5 10103
subst 10000 10002 9966 10091 10104
refl 9995
law 10106
subst 9999 9994 9966 10105 10107
+ 9991 1
+ 9979 10092
= 10109 10110
+ 10031 1
+ 9957 8
= 10112 10113
all 10114
spec 23 64 1475
spec 10115 9976 10116
spec 10111 5 10117
subst 9993 9995 9967 10108 10118
= 9971 42
= 9970 1
+ 9958 17
+ 64 10122
+ 51 112
* 10123 10124
+ 9983 112
+ 9979 10126
* 10127 9464
= 10128 1
+ 64 9956
+ 10130 9975
+ 9979 9981
+ 10132 1
+ 9979 10005
= 10133 10134
spec 10115 9956 10116
spec 10135 9975 10136
* 64 10124
* 10122 10124
+ 10138 10139
* 9979 9464
* 10126 9464
+ 10141 10142
= 10143 1
+ 10130 10139
+ 10132 10142
= 10146 10133
= 10142 1
+ 9958 9961
+ 10149 9962
+ 9983 9986
+ 10151 1
+ 9983 10019
= 10152 10153
spec 10084 9961 10085
spec 10154 9962 10155
* 9958 10124
* 17 10124
+ 10157 10158
* 9983 9464
* 112 9464
+ 10160 10161
= 10162 1
+ 10149 10158
+ 10151 10161
= 10165 10152
= 10161 1
+ 9318 9957
* 112 51
+ 10169 9982
= 10170 10037
spec 53 17 1475
refl 10168
law 10173
subst 10171 9318 17 10172 10174
* 112 216
+ 10169 423
= 10176 10177
* 127 8
* 127 5
+ 10180 9826
= 10179 10181
all 10182
spec 74 17 1475
spec 10183 51 10184
spec 10178 112 10185
subst 10167 10168 9962 10175 10186
refl 10164
law 10188
subst 10166 10158 9962 10187 10189
+ 1 10161
= 10162 10191
= 10160 1
* 9958 51
* 9958 112
+ 10194 10195
* 9983 51
* 9983 127
+ 10197 10198
= 10199 1
+ 9958 10195
+ 9983 10198
= 10202 10012
= 10198 1
* 9957 112
* 1 10205
* 9982 127
* 5 10207
= 10208 59
* 9982 1
* 112 9826
= 10210 10211
* 10180 1
* 127 59
= 10213 10214
all 10215
spec 86 17 1475
spec 10216 112 10217
spec 10212 112 10218
refl 10206
law 10220
subst 10209 10205 9960 10219 10221
* 9983 1
* 5 10210
= 10223 10224
spec 85 9957 9823
spec 10225 112 10226
subst 10204 10206 9961 10222 10227
refl 10201
law 10229
subst 10203 10195 9961 10228 10230
+ 1 10198
= 10199 10232
spec 53 9958 1475
refl 10196
law 10235
subst 10233 10194 9958 10234 10236
subst 10200 10201 10149 10231 10237
* 9983 216
+ 10197 10223
= 10239 10240
* 10079 8
* 10079 5
* 10079 1
+ 10243 10244
= 10242 10245
all 10246
spec 74 9958 1475
spec 10247 51 10248
spec 10241 112 10249
subst 10193 10196 10149 10238 10250
refl 10159
law 10252
subst 10192 10157 10149 10251 10253
subst 10163 10164 10150 10190 10254
* 10126 1
+ 10223 423
= 10256 10257
* 10080 1
+ 10244 59
= 10259 10260
all 10261
spec 80 9958 1475
spec 10262 17 10263
spec 10258 10124 10264
subst 10148 10159 10150 10255 10265
subst 10148 10150 9975 10156 10266
refl 10145
law 10268
subst 10147 10139 9975 10267 10269
+ 1 10142
= 10143 10271
= 10141 1
* 64 51
* 64 112
+ 10274 10275
* 9979 51
* 9979 127
+ 10277 10278
= 10279 1
+ 64 10275
+ 9979 10278
= 10282 9998
* 9979 1
* 5 70
= 10284 10285
spec 85 5 9823
spec 10286 112 10287
refl 10281
law 10289
subst 10283 10275 9956 10288 10290
+ 1 10278
= 10279 10292
spec 53 64 1475
refl 10276
law 10295
subst 10293 10274 64 10294 10296
subst 10280 10281 10130 10291 10297
* 9979 216
+ 10277 10284
= 10299 10300
* 9957 8
* 9957 5
* 9957 1
+ 10303 10304
= 10302 10305
all 10306
spec 74 64 1475
spec 10307 51 10308
spec 10301 112 10309
subst 10273 10276 10130 10298 10310
refl 10140
law 10312
subst 10272 10138 10130 10311 10313
subst 10144 10145 10131 10270 10314
* 10127 1
+ 10284 10256
= 10316 10317
* 10031 1
+ 10304 59
= 10319 10320
all 10321
spec 80 64 1475
spec 10322 10122 10323
spec 10318 10124 10324
subst 10129 10140 10131 10315 10325
subst 10129 10131 9977 10137 10326
* 10123 249
* 10127 676
= 10329 10316
= 676 1
+ 112 51
spec 1808 51 1809
= 1 9496
= 9496 1
+ 112 0
s 10336
= 9503 193
add0 112
law 10339
refl 10337
law 10341
subst 10338 10336 112 10340 10342
addS 112 0
law 10344
subst 10335 10337 249 10343 10345
refl 10332
law 10347
subst 10334 10332 249 10346 10348
subst 10331 10332 10124 10333 10349
refl 10328
law 10351
subst 10330 249 10124 10350 10352
* 1 676
= 9970 10354
= 9969 1
+ 64 9958
+ 10357 17
+ 9979 9983
+ 10359 1
+ 9979 10012
= 10360 10361
spec 10115 9958 10116
spec 10362 17 10363
= 9969 1485
= 9968 1
* 1 10022
* 5 25
+ 9979 59
= 10368 10369
spec 73 5 9369
spec 10370 9957 10371
= 9968 59
= 9951 1
= 9951 42
= 9826 9818
spec 66 112 1475
spec 10376 17 10377
refl 573
law 10379
subst 10375 479 9957 10378 10380
subst 10374 10031 10022 10040 10381
refl 576
law 10383
subst 10373 573 10022 10382 10384
subst 10366 10367 10357 10372 10385
refl 577
law 10387
subst 10365 576 10357 10386 10388
subst 10356 10358 10123 10364 10389
refl 578
law 10391
subst 10355 577 10123 10390 10392
subst 10121 10328 10125 10353 10393
subst 10121 10125 9977 10327 10394
refl 579
law 10396
subst 10120 578 9977 10395 10397
subst 9973 9978 9967 10119 10398
subst 9972 579 9967 10399 10397
+ 9961 10022
+ 9958 10401
+ 9956 10402
+ 64 10403
+ 17 10404
+ 17 9982
+ 9986 10406
+ 9983 10407
+ 9981 10408
+ 9979 10409
+ 112 10410
= 10411 1
+ 17 10403
+ 64 10413
+ 112 10409
+ 9979 10415
= 10416 9998
= 10415 1
+ 17 10402
+ 9956 10419
+ 112 10408
+ 9981 10421
= 10422 10005
= 10421 1
+ 17 10401
+ 9958 10425
+ 112 10407
+ 9983 10427
= 10428 10012
= 10427 1
+ 9961 10023
+ 112 10406
+ 9986 10432
= 10433 10019
refl 10431
law 10435
subst 10434 10023 9963 10030 10436
+ 112 10019
+ 9986 113
= 10438 10439
spec 10027 9961 10028
spec 10440 10022 10441
subst 10430 10431 9964 10437 10442
refl 10426
law 10444
subst 10429 10425 9964 10443 10445
+ 112 10012
+ 9983 113
= 10447 10448
spec 10027 9958 10028
spec 10449 10401 10450
subst 10424 10426 9965 10446 10451
refl 10420
law 10453
subst 10423 10419 9965 10452 10454
+ 112 10005
+ 9981 113
= 10456 10457
spec 10027 9956 10028
spec 10458 10402 10459
subst 10418 10420 9966 10455 10460
refl 10414
law 10462
subst 10417 10413 9966 10461 10463
+ 112 9998
+ 9979 113
= 10465 10466
spec 10027 64 10028
spec 10467 10403 10468
subst 10412 10414 9967 10464 10469
= 9953 113
= 9952 1
* 1 112
+ 1 10473
+ 51 10474
* 10475 10022
* 5 127
+ 5 10477
+ 51 10478
* 10479 10406
= 10480 1
+ 9956 10149
+ 64 10482
+ 10022 10483
+ 9981 10151
+ 9979 10485
+ 10406 10486
= 10487 1
+ 9961 9957
+ 9958 10489
+ 9956 10490
+ 64 10491
+ 5 10492
+ 9986 9982
+ 9983 10494
+ 9981 10495
+ 9979 10496
+ 17 10497
= 10498 1
+ 5 10491
+ 64 10500
+ 17 10496
+ 9979 10502
= 10503 9998
= 10502 1
+ 5 10490
+ 9956 10506
+ 17 10495
+ 9981 10508
= 10509 10005
= 10508 1
+ 5 10489
+ 9958 10512
+ 17 10494
+ 9983 10514
= 10515 10012
+ 17 10019
+ 9986 25
= 10517 10518
spec 9574 9961 9575
spec 10519 9957 10520
refl 10513
law 10522
subst 10516 10512 10401 10521 10523
+ 17 10012
+ 9983 25
= 10525 10526
spec 9574 9958 9575
spec 10527 10489 10528
subst 10511 10513 10402 10524 10529
refl 10507
law 10531
subst 10510 10506 10402 10530 10532
+ 17 10005
+ 9981 25
= 10534 10535
spec 9574 9956 9575
spec 10536 10490 10537
subst 10505 10507 10403 10533 10538
refl 10501
law 10540
subst 10504 10500 10403 10539 10541
+ 17 9998
+ 9979 25
= 10543 10544
spec 9574 64 9575
spec 10545 10491 10546
subst 10499 10501 10404 10542 10547
+ 9957 10483
+ 5 10549
+ 9982 10486
+ 17 10551
= 10552 25
= 10551 1
+ 9957 10482
+ 64 10555
+ 9982 10485
+ 9979 10557
= 10558 9998
= 10557 1
+ 9957 10149
+ 9956 10561
+ 9982 10151
+ 9981 10563
= 10564 10005
= 10563 1
+ 9957 9961
+ 9958 10567
+ 9982 9986
+ 9983 10569
= 10570 10012
spec 10038 9961 10039
refl 10568
law 10573
subst 10571 10567 10489 10572 10574
+ 9982 10012
+ 9983 10036
= 10576 10577
+ 9144 8
+ 9144 1
+ 5 10580
= 10579 10581
all 10582
spec 34 9957 1475
spec 10583 9958 10584
spec 10578 9961 10585
subst 10566 10568 10490 10575 10586
refl 10562
law 10588
subst 10565 10561 10490 10587 10589
+ 9982 10005
+ 9981 10036
= 10591 10592
spec 10583 9956 10584
spec 10593 10149 10594
subst 10560 10562 10491 10590 10595
refl 10556
law 10597
subst 10559 10555 10491 10596 10598
+ 9982 9998
+ 9979 10036
= 10600 10601
spec 10583 64 10584
spec 10602 10482 10603
subst 10554 10556 10492 10599 10604
refl 10550
law 10606
subst 10553 10549 10492 10605 10607
+ 10406 1
+ 17 10036
= 10609 10610
spec 9222 9957 9223
spec 10611 10483 10612
subst 10488 10550 10493 10608 10613
subst 10488 10493 10404 10548 10614
* 51 10022
* 10474 10022
+ 10616 10617
* 51 10406
* 10478 10406
+ 10619 10620
= 10621 1
+ 10022 10617
+ 10406 10620
= 10624 10609
= 10620 1
+ 9956 9961
+ 10357 10627
+ 9981 9986
+ 10359 10629
= 10630 1
+ 9958 10627
+ 64 10632
+ 9983 10629
+ 9979 10634
= 10635 9998
+ 9983 10005
+ 9981 10012
= 10637 10638
+ 10079 1
+ 5 10640
= 10082 10641
all 10642
spec 34 9958 1475
spec 10643 9956 10644
spec 10639 9961 10645
refl 10633
law 10647
subst 10636 10632 10482 10646 10648
spec 10362 10627 10363
subst 10631 10633 10483 10649 10650
* 10473 10022
+ 10367 10652
* 5 10406
* 10477 10406
+ 10654 10655
= 10656 1
+ 10357 10652
+ 10359 10655
= 10659 10360
= 10655 1
* 10473 5
* 10473 9957
+ 10662 10663
* 10477 17
* 10477 9982
+ 10665 10666
= 10667 1
+ 9956 10663
+ 9981 10666
= 10670 10005
= 10666 1
* 112 9957
* 1 10673
* 127 9982
* 5 10675
= 10676 59
= 10675 1
* 479 112
* 9950 127
= 10680 9818
refl 10679
law 10682
subst 10681 479 9957 10378 10683
= 1 10680
* 9950 1
* 127 423
= 10686 10687
all 9840
spec 86 112 1475
spec 10689 17 10690
spec 10688 112 10691
subst 10685 10679 10673 10692 10683
subst 10678 10679 10205 10684 10693
subst 10678 10205 9960 10219 10694
refl 10674
law 10696
subst 10677 10673 9960 10695 10697
* 10477 1
* 5 9826
= 10699 10700
spec 85 112 9823
spec 10701 9957 10702
subst 10672 10674 9961 10698 10703
refl 10669
law 10705
subst 10671 10663 9961 10704 10706
+ 1 10666
= 10667 10708
= 10665 1
* 1 148
* 5 146
= 10712 59
spec 10376 5 10377
refl 10711
law 10715
subst 10713 148 9955 10714 10716
spec 10701 5 10702
subst 10710 10711 9956 10717 10718
refl 10664
law 10720
subst 10709 10662 9956 10719 10721
subst 10668 10669 10627 10707 10722
* 10477 25
+ 10665 10699
= 10724 10725
* 17 262
* 10727 8
* 10727 5
* 10727 1
+ 10729 10730
= 10728 10731
all 10732
spec 74 10473 1475
spec 10733 5 10734
spec 10726 9957 10735
subst 10661 10664 10627 10723 10736
refl 10658
law 10738
subst 10660 10652 10627 10737 10739
+ 1 10655
= 10656 10741
refl 10653
law 10743
subst 10742 10367 10357 10372 10744
subst 10657 10658 10628 10740 10745
* 10478 1
+ 59 10699
= 10747 10748
spec 79 10473 9395
spec 10749 10022 10750
subst 10626 10653 10628 10746 10751
subst 10626 10628 10483 10651 10752
refl 10623
law 10754
subst 10625 10617 10483 10753 10755
+ 1 10620
= 10621 10757
= 10619 1
* 51 9957
+ 217 10760
* 51 9982
+ 4418 10762
= 10763 1
+ 5 10760
+ 17 10762
= 10766 25
spec 56 9957 1475
refl 10765
law 10769
subst 10767 10760 9957 10768 10770
+ 1 10762
= 10763 10772
spec 56 5 1475
refl 10761
law 10775
subst 10773 217 5 10774 10776
subst 10764 10765 10022 10771 10777
* 51 25
+ 4418 55
= 10779 10780
* 51 8
+ 217 55
= 10782 10783
all 10784
spec 74 51 1475
spec 10785 5 10786
spec 10781 9957 10787
subst 10759 10761 10022 10778 10788
refl 10618
law 10790
subst 10758 10616 10022 10789 10791
subst 10622 10623 10484 10756 10792
* 10479 1
+ 55 10747
= 10794 10795
spec 9487 10474 9488
spec 10796 10022 10797
subst 10481 10618 10484 10793 10798
subst 10481 10484 10404 10615 10799
* 10475 573
* 10479 9951
= 10802 10794
refl 10801
law 10804
subst 10803 573 10022 10382 10805
* 1 9951
= 9952 10807
= 781 1
+ 10474 51
+ 10478 51
= 10811 1
+ 51 10473
+ 1 10813
+ 5 216
+ 51 8
= 10815 10816
spec 34 1 1475
spec 33 51 10818
spec 10817 10473 10819
+ 10473 51
+ 1 10821
+ 10477 51
+ 5 10823
= 10824 8
+ 10477 1
+ 1 10477
= 10826 10827
spec 15 10473 1475
spec 10828 51 10829
refl 10822
law 10831
subst 10825 10821 10813 10830 10832
+ 10478 1
+ 5 10826
= 10834 10835
spec 22 10473 9265
spec 10836 51 10837
subst 10812 10822 10814 10833 10838
subst 10812 10814 10475 10820 10839
s 10474
= 1 10811
+ 10474 0
s 10843
+ 10478 0
s 10845
= 10846 193
add0 10474
law 10848
refl 10844
law 10850
subst 10847 10843 10474 10849 10851
addS 10474 0
law 10853
subst 10812 10844 10841 10852 10854
refl 10810
law 10856
subst 10842 10810 10841 10855 10857
= 781 193
= 683 1
* 10124 1
* 9464 5
= 10862 1
+ 55 423
+ 217 10180
= 10865 1
+ 1 423
+ 5 10180
= 10868 8
spec 10376 1 10377
refl 10867
law 10871
subst 10869 423 10473 10870 10872
+ 1 10180
= 10865 10874
refl 10864
law 10876
subst 10875 55 1 9885 10877
subst 10866 10867 10474 10873 10878
* 9464 1
+ 55 9826
= 10880 10881
spec 9487 112 9488
spec 10882 1 10883
subst 10863 10864 10474 10879 10884
= 683 64
refl 358
law 10887
subst 10886 249 10124 10350 10888
subst 10860 10861 10474 10885 10889
refl 572
law 10891
subst 10859 358 10474 10890 10892
subst 10809 10841 10810 10858 10893
subst 10809 10810 10475 10840 10894
refl 574
law 10896
subst 10808 572 10475 10895 10897
subst 10472 10801 10476 10806 10898
subst 10472 10476 10404 10800 10899
refl 575
law 10901
subst 10471 574 10404 10900 10902
subst 9954 10405 9967 10470 10903
subst 9954 9967 579 10400 10904
gen 10905
gen 10906
gen 10907
gen 10908
mp 584 9949 10909
intro 10910
imp 553 8677
all 10912
imp 10913 89
all 10914
imp 10915 89
imp 204 10916
all 10917
spec 10917 1 1475
spec 92 1 1475
mp 92 10919 10920
intro 10921
imp 357 8677
all 10923
imp 10924 89
all 10925
imp 10926 89
imp 509 10927
imp 10917 10928
all 10929
= 7 0
imp 10931 89
all 10932
imp 10933 89
imp 10934 562
all 10935
imp 10936 89
all 10937
imp 10938 89
imp 97 10939
ind 10917
* 6 112
s 10942
* 10943 1
* 373 0
s 10945
= 10944 10946
imp 10947 89
all 10948
imp 10949 89
imp 10934 10950
all 10951
spec 10937 0 1475
spec 181 1 1475
imp 97 186
imp 7204 10955
= 780 17
imp 10957 89
all 10958
imp 10959 89
imp 108 7244
imp 10960 10961
all 10962
spec 125 193 1475
spec 10963 0 10964
spec 10956 1 10965
mp 10934 10966 1475
mp 97 10967 1889
mp 180 10954 10968
intro 10969
dne 10970
intro 10971
gen 10972
mp 10952 10953 10973
intro 10974
intro 10975
mp 10940 10941 10976
spec 7881 5 7882
mp 102 10978 7884
mp 509 10979 1475
mp 204 1475 10980
= 7 676
imp 10982 89
all 10983
imp 10984 89
* 7346 17
s 10986
= 8687 10987
imp 10988 89
all 10989
imp 10990 89
imp 10985 10991
all 10992
imp 10993 89
all 10994
imp 10995 89
* 514 5
= 10997 8898
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
all 11002
= 113 112
imp 11004 89
all 11005
imp 11006 89
* 629 5
= 11008 8909
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
imp 8670 11015
imp 8837 11016
imp 7344 11017
imp 7337 11018
imp 6872 7394
imp 414 11020
all 11021
* 800 5
s 8934
= 11023 11024
imp 11025 89
all 11026
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
imp 509 11031
imp 7475 11032
imp 11022 11033
imp 7390 11034
all 11035
= 216 634
imp 11037 89
all 11038
imp 11039 89
= 59 805
imp 11041 89
all 11042
imp 11043 89
imp 494 11044
imp 414 11045
all 11046
* 833 5
* 4967 1
s 11049
= 11048 11050
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
all 11055
imp 11056 89
imp 509 11057
imp 505 11058
imp 11047 11059
imp 11040 11060
all 11061
all 11062
spec 530 112 1475
spec 11063 17 11064
spec 11036 17 11065
spec 11019 5 11066
mp 490 11067 1475
mp 501 11068 1475
spec 92 17 1475
mp 11007 11069 11070
mp 855 11071 1475
= 7 678
imp 11073 89
all 11074
imp 11075 89
* 9027 17
s 11077
= 9059 11078
imp 11079 89
all 11080
imp 11081 89
imp 11076 11082
all 11083
imp 11084 89
all 11085
imp 11086 89
= 7 1143
imp 11088 89
all 11089
imp 11090 89
* 7631 1
* 7662 17
s 11093
= 11092 11094
imp 11095 89
all 11096
imp 11097 89
imp 11091 11098
all 11099
imp 11100 89
all 11101
imp 11102 89
* 127 11078
+ 11104 17
* 9027 11105
s 11106
= 9059 11107
imp 11108 89
all 11109
imp 11110 89
imp 11076 11111
all 11112
* 17 8898
+ 11114 1
spec 11101 11115 1475
* 833 1
= 11117 5
imp 11118 89
all 11119
imp 11120 89
s 9136
* 8736 11122
* 112 11122
+ 11124 5
* 7346 11125
s 11126
= 1 11107
* 9027 1
s 11129
* 127 11130
+ 11131 1
* 9027 11132
s 11133
* 9029 11130
= 11134 11135
* 7662 1
s 11137
* 5 11138
+ 11139 1
* 7662 11140
s 11141
* 7662 5
s 11143
* 11144 11138
= 11142 11145
all 11146
spec 541 7346 1475
spec 11147 112 11148
spec 11136 5 11149
refl 11127
law 11151
subst 11128 11127 11123 11150 11152
imp 2854 89
* 9029 11078
= 9059 11155
imp 11156 89
all 11157
imp 11158 89
* 7662 262
s 11160
= 11117 11161
imp 11162 89
all 11163
imp 11164 89
* 11161 5
= 11117 11166
imp 11167 89
all 11168
imp 11169 89
imp 11165 11170
= 8979 17
imp 11172 89
all 11173
imp 11174 89
= 8979 69
imp 11176 89
all 11177
imp 11178 89
imp 11175 11179
all 11180
* 193 627
s 11182
spec 434 11183 1475
spec 11181 8736 11184
spec 11171 11122 11185
= 7 262
imp 11187 89
all 11188
imp 11189 89
= 11092 11161
imp 11191 89
all 11192
imp 11193 89
imp 9056 11194
spec 11195 1 1475
spec 209 127 8622
spec 437 1 1475
spec 436 127 11198
mp 11076 11199 1475
mp 6719 11197 11200
mp 11154 11201 1475
mp 11190 11196 11202
mp 9063 11186 11203
mp 11159 1475 11204
intro 11205
* 7662 112
s 11207
* 11161 11208
= 11092 11209
imp 11210 89
all 11211
imp 11212 89
subst 2573 1 127 1475 2577
* 1143 805
s 11215
* 11216 1
= 11217 5
imp 11218 89
all 11219
imp 11220 89
* 11122 8736
= 1 11155
* 9029 1
* 1 9029
= 11224 11225
spec 66 8736 1475
spec 11226 11122 11227
refl 11123
law 11229
subst 11223 11123 11222 11228 11230
* 4918 1
= 11232 11078
imp 11233 89
all 11234
imp 11235 89
= 11217 11208
imp 11237 89
all 11238
imp 11239 89
* 11208 5
= 11217 11241
imp 11242 89
all 11243
imp 11244 89
imp 11240 11245
* 873 838
s 11247
* 11248 1
= 11249 17
imp 11250 89
all 11251
imp 11252 89
= 11249 69
imp 11254 89
all 11255
imp 11256 89
imp 11253 11257
all 11258
spec 434 4866 1475
spec 11259 11122 11260
spec 11246 8736 11261
* 4866 17
= 11263 11122
spec 11234 17 1475
mp 11264 11265 1475
intro 11266
mp 11236 11262 11267
subst 11221 11222 11123 11231 11268
subst 11213 127 1 11214 11269
mp 11159 1475 11270
intro 11271
mp 11154 11206 11272
intro 11273
dne 11274
subst 11121 11123 11127 11153 11275
intro 11276
gen 11277
mp 11113 11116 11278
intro 11279
mp 11103 1475 11280
intro 11281
gen 11282
mp 11000 1475 11283
intro 11284
dne 11285
mp 11087 1475 11286
intro 11287
gen 11288
mp 11003 11072 11289
intro 11290
dne 11291
mp 10996 1475 11292
intro 11293
gen 11294
mp 10915 10981 11295
intro 11296
dne 11297
intro 11298
intro 11299
gen 11300
mp 10930 10977 11301
mp 10918 10922 11302
intro 11303
intro 11304
gen 11305
gen 11306
mp 571 10911 11307
intro 11308
s 148
* 17 11310
+ 11311 5
* 112 11312
s 11313
= 11314 1
* 17 17
* 5 11316
* 1 11317
* 1 17
+ 11319 9979
+ 11318 11320
+ 51 11321
s 479
* 11323 11310
= 1 11324
= 11324 1
+ 51 9979
+ 51 11319
* 11327 11328
+ 51 9957
+ 51 9955
* 11330 11331
= 11332 1
+ 11318 9979
+ 11328 11334
* 5 9960
+ 11336 9957
+ 11331 11337
= 11338 1
+ 11319 11334
+ 51 11340
+ 9955 11337
+ 51 11342
= 11343 216
+ 11336 1
+ 9955 11345
+ 9955 1
+ 11336 11347
= 11346 11348
+ 9980 8
+ 9980 1
+ 5 11351
= 11350 11352
all 11353
spec 34 11319 1475
spec 11354 11318 11355
spec 11349 9979 11356
refl 11341
law 11358
subst 11344 11340 11321 11357 11359
+ 11331 1
+ 51 11347
= 11361 11362
+ 9483 1
= 11364 10816
all 11365
spec 23 51 1475
spec 11366 11319 11367
spec 11363 11334 11368
subst 11339 11341 11322 11360 11369
* 51 11328
* 9979 11328
+ 11371 11372
* 51 11331
* 9957 11331
+ 11374 11375
= 11376 1
+ 11328 11372
+ 11331 11375
= 11379 11361
= 11375 1
+ 9979 11318
+ 9957 1
+ 1 9957
= 11383 11384
spec 15 9979 1475
spec 11385 11318 11386
* 9979 11319
+ 10277 11388
* 9957 51
* 9957 9955
+ 11390 11391
= 11392 1
+ 9979 11388
+ 9957 11391
= 11395 11383
= 11391 1
* 1 11316
* 5 11398
* 5 9959
* 17 11400
= 11401 1
* 64 11316
spec 10286 11316 10287
* 59 11316
* 69 9959
* 1 9959
= 11406 11407
= 70 11319
spec 66 5 1475
spec 11409 1 11410
refl 11405
law 11412
subst 11408 59 64 11411 11413
= 1 11406
* 148 1
* 112 59
= 11416 11417
all 11418
spec 86 5 1475
spec 11419 1 11420
spec 84 11316 11421
subst 11415 11405 11399 11422 11413
subst 11402 11405 11403 11414 11423
subst 11402 11403 11318 11404 11424
* 17 11319
* 5 11426
* 112 9955
* 17 11428
= 11429 70
= 11428 1
* 11319 17
* 9955 1
* 5 423
= 11433 11434
spec 85 17 9823
spec 11435 17 11436
* 70 17
* 148 112
= 11439 10473
= 423 10473
spec 66 17 1475
spec 11441 1 11442
refl 11438
law 11444
subst 11440 70 11319 11443 11445
= 1 11439
spec 10216 1 10217
spec 11418 17 11448
subst 11447 11438 11426 11449 11445
subst 11431 11438 11432 11446 11450
subst 11431 11432 11398 11437 11451
refl 11427
law 11453
subst 11430 11426 11398 11452 11454
* 17 423
= 10304 11456
spec 11419 17 11420
spec 11457 11319 11458
subst 11397 11427 11399 11455 11459
subst 11397 11399 11318 11425 11460
refl 11394
law 11462
subst 11396 11388 11318 11461 11463
+ 1 11391
= 11392 11465
spec 53 9979 1475
refl 11389
law 11468
subst 11466 10277 9979 11467 11469
subst 11393 11394 11382 11464 11470
* 9957 216
+ 11390 10304
= 11472 11473
* 9982 8
* 9982 5
+ 11476 10210
= 11475 11477
all 11478
spec 74 9979 1475
spec 11479 51 11480
spec 11474 11319 11481
subst 11381 11389 11382 11471 11482
subst 11381 11382 11334 11387 11483
refl 11378
law 11485
subst 11380 11372 11334 11484 11486
+ 1 11375
= 11376 11488
= 11374 1
* 51 51
* 51 11319
+ 11491 11492
* 51 9955
+ 11491 11494
= 11495 1
+ 51 11492
+ 51 11494
= 11498 216
spec 56 11319 1475
refl 11497
law 11501
subst 11499 11492 11319 11500 11502
+ 1 11494
= 11495 11504
spec 56 51 1475
refl 11493
law 11507
subst 11505 11491 51 11506 11508
subst 11496 11497 11328 11503 11509
* 51 216
+ 11491 55
= 11511 11512
spec 10785 51 10786
spec 11513 11319 11514
subst 11490 11493 11328 11510 11515
refl 11373
law 11517
subst 11489 11371 11328 11516 11518
subst 11377 11378 11335 11487 11519
* 11330 1
+ 55 10304
= 11521 11522
spec 9487 9979 9488
spec 11523 11328 11524
subst 11333 11373 11335 11520 11525
subst 11333 11335 11322 11370 11526
* 11327 532
* 11330 11310
= 11529 11521
= 11310 1
+ 11319 51
+ 1 9955
= 11347 11533
spec 15 11319 1475
spec 11534 51 11535
s 11319
+ 9955 51
= 1 11538
= 11538 1
+ 11319 0
s 11541
+ 9955 0
s 11543
= 11544 193
add0 11319
law 11546
refl 11542
law 11548
subst 11545 11541 11319 11547 11549
addS 11319 0
law 11551
subst 11540 11542 11537 11550 11552
refl 11532
law 11554
subst 11539 11532 11537 11553 11555
= 11310 193
refl 532
law 11558
subst 11557 70 11319 11443 11559
subst 11531 11537 11532 11556 11560
subst 11531 11532 11328 11536 11561
refl 11528
law 11563
subst 11530 532 11328 11562 11564
* 1 11310
= 11324 11566
= 11323 1
+ 9979 51
spec 11385 51 11386
s 9979
+ 9957 51
= 1 11572
= 11572 1
+ 9979 0
s 11575
+ 9957 0
s 11577
= 11578 193
add0 9979
law 11580
refl 11576
law 11582
subst 11579 11575 9979 11581 11583
addS 9979 0
law 11585
subst 11574 11576 11571 11584 11586
refl 11569
law 11588
subst 11573 11569 11571 11587 11589
= 11323 193
spec 11441 5 11442
refl 537
law 11593
subst 11591 69 9979 11592 11594
subst 11568 11571 11569 11590 11595
subst 11568 11569 11327 11570 11596
refl 538
law 11598
subst 11567 537 11327 11597 11599
subst 11326 11528 11329 11565 11600
subst 11326 11329 11322 11527 11601
subst 11325 538 11322 11602 11599
+ 11321 51
+ 9955 9957
+ 11336 11605
+ 11606 51
= 11607 1
+ 51 11320
+ 11318 11609
+ 11336 216
+ 51 11345
= 11611 11612
* 17 9985
+ 11614 8
+ 11614 1
+ 5 11616
= 11615 11617
all 11618
spec 34 11318 1475
spec 11619 51 11620
spec 11613 11320 11621
+ 11320 51
+ 11318 11623
+ 11605 51
+ 11336 11625
= 11626 11345
= 11625 1
+ 11319 11327
+ 9955 216
= 11630 11362
spec 11354 51 11355
spec 11631 9979 11632
+ 11319 11569
+ 9955 11572
= 11635 11347
refl 11634
law 11637
subst 11636 11569 11327 11570 11638
+ 11605 1
+ 9955 11383
= 11640 11641
+ 9980 5
+ 11643 1
= 11644 11350
all 11645
spec 23 11319 1475
spec 11646 9979 11647
spec 11642 51 11648
subst 11628 11634 11629 11639 11649
subst 11628 11629 11609 11633 11650
refl 11624
law 11652
subst 11627 11623 11609 11651 11653
+ 11606 1
+ 11336 11640
= 11655 11656
+ 11614 5
+ 11658 1
= 11659 11615
all 11660
spec 23 11318 1475
spec 11661 11320 11662
spec 11657 51 11663
subst 11608 11624 11610 11654 11664
subst 11608 11610 11322 11622 11665
s 11321
= 1 11607
+ 11321 0
s 11669
+ 11606 0
s 11671
= 11672 193
add0 11321
law 11674
refl 11670
law 11676
subst 11673 11669 11321 11675 11677
addS 11321 0
law 11679
subst 11608 11670 11667 11678 11680
refl 11604
law 11682
subst 11668 11604 11667 11681 11683
= 11314 193
= 11313 1
* 1 9979
+ 11687 5
+ 1 11688
* 17 11689
* 5 9957
+ 11691 17
+ 5 11692
* 112 11693
= 11694 1
* 17 11688
+ 70 11696
* 112 11692
+ 148 11698
= 11699 1
+ 11319 11696
+ 9955 11698
= 11702 11347
= 11698 1
* 17 11687
+ 11705 69
* 112 11691
+ 11707 479
= 11708 1
+ 11318 69
+ 11336 479
= 11711 11345
refl 11710
law 11713
subst 11712 69 9979 11592 11714
+ 1 479
= 11708 11716
= 11707 1
* 17 9979
* 1 11719
* 5 10673
= 11721 59
= 10673 1
* 9979 17
spec 11457 17 11458
* 69 17
= 10679 10473
refl 11726
law 11728
subst 11727 69 9979 11592 11729
= 1 10679
* 479 1
* 112 70
= 11732 11733
spec 10216 5 10217
spec 11734 17 11735
subst 11731 11726 11719 11736 11729
subst 11723 11726 11724 11730 11737
subst 11723 11724 11317 11725 11738
refl 11720
law 11740
subst 11722 11719 11317 11739 11741
* 11319 9979
spec 11435 9979 11436
* 70 9979
* 148 9957
= 11746 9958
refl 11745
law 11748
subst 11747 70 11319 11443 11749
= 1 11746
spec 11418 9979 11448
subst 11751 11745 11705 11752 11749
subst 11718 11745 11743 11750 11753
subst 11718 11743 11720 11744 11754
subst 11718 11720 11318 11742 11755
refl 11706
law 11757
subst 11717 11705 11318 11756 11758
subst 11709 11710 11334 11715 11759
+ 11691 1
* 112 11761
+ 11707 423
= 11762 11763
spec 10183 11687 10184
spec 11764 5 11765
subst 11704 11706 11334 11760 11766
refl 11701
law 11768
subst 11703 11696 11334 11767 11769
+ 1 11698
= 11699 11771
refl 11697
law 11773
subst 11772 70 11319 11443 11774
subst 11700 11701 11340 11770 11775
spec 10183 1 10184
spec 9331 11688 11777
subst 11695 11697 11340 11776 11778
subst 11695 11340 11321 11357 11779
= 11313 423
= 11312 1
+ 11688 1
+ 11692 5
= 11784 1
+ 11687 13
+ 11691 8
+ 5 11761
= 11787 11788
* 17 9982
+ 11790 8
+ 11790 1
+ 5 11792
= 11791 11793
all 11794
spec 34 11687 1475
spec 11795 1 11796
spec 11789 5 11797
+ 11687 8
+ 11691 18
= 11800 11761
refl 11799
law 11802
subst 11801 8 13 9532 11803
+ 11692 1
+ 11691 25
= 11805 11806
+ 11790 5
+ 11808 1
= 11809 11791
all 11810
spec 23 11687 1475
spec 11811 5 11812
spec 11807 1 11813
subst 11785 11799 11786 11804 11814
subst 11785 11786 11689 11798 11815
= 11312 13
= 11311 1
* 5 11328
* 17 11331
= 11820 1
+ 5 11687
spec 8648 11687 8649
* 5 11319
+ 9315 11824
* 17 9955
+ 9318 11826
= 11827 1
+ 5 11824
+ 17 11826
= 11830 25
= 11826 1
* 64 17
spec 10286 17 10287
* 59 17
* 69 112
= 11836 10473
refl 11835
law 11838
subst 11837 59 64 11411 11839
= 1 11836
spec 84 17 11421
subst 11841 11835 11824 11842 11839
subst 11832 11835 11833 11840 11843
subst 11832 11833 11687 11834 11844
refl 11829
law 11846
subst 11831 11824 11687 11845 11847
+ 1 11826
= 11827 11849
refl 11825
law 11851
subst 11850 9315 5 9341 11852
subst 11828 11829 11822 11848 11853
spec 9348 11319 9349
subst 11821 11825 11822 11854 11855
subst 11821 11822 11688 11823 11856
= 11311 70
refl 533
law 11859
subst 11858 532 11328 11562 11860
subst 11818 11819 11688 11857 11861
refl 534
law 11863
subst 11817 533 11688 11862 11864
subst 11782 11783 11689 11816 11865
refl 535
law 11867
subst 11781 534 11689 11866 11868
subst 11686 11690 11321 11780 11869
refl 536
law 11871
subst 11685 535 11321 11870 11872
subst 11315 11667 11604 11684 11873
subst 11315 11604 11322 11666 11874
subst 11315 11322 538 11603 11875
gen 11876
gen 11877
gen 11878
mp 542 11309 11879
intro 11880
* 3506 5
* 4866 1
s 11883
= 11882 11884
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
= 58 262
imp 11892 89
all 11893
spec 7343 193 1475
spec 329 1 1475
mp 329 11895 11896
= 113 127
imp 11898 89
all 11899
imp 11900 89
imp 750 186
imp 7166 11902
spec 10963 17 10964
spec 11903 112 11904
+ 193 5
= 11906 17
spec 551 5 1475
+ 6 17
= 11909 1
+ 51 13
+ 168 5
= 1 11912
= 11912 1
+ 51 17
+ 11915 5
= 11916 1
+ 51 18
= 11918 216
refl 10816
law 11920
subst 11919 8 13 9532 11921
+ 11915 1
+ 51 25
= 11923 11924
spec 11366 5 11367
spec 11925 1 11926
subst 11917 10816 11911 11922 11927
= 11912 13
= 168 1
+ 5 51
spec 8648 51 8649
+ 17 51
= 1 11933
= 11933 1
+ 5 0
s 11936
+ 17 0
s 11938
= 11939 193
add0 5
law 11941
refl 11937
law 11943
subst 11940 11936 5 11942 11944
addS 5 0
law 11946
subst 11935 11937 6 11945 11947
refl 11931
law 11949
subst 11934 11931 6 11948 11950
subst 11930 11931 9483 11932 11951
refl 7
law 11953
subst 11929 6 9483 11952 11954
subst 11914 11364 11911 11928 11955
subst 11913 7 11911 11956 11954
+ 216 5
spec 11366 1 11367
spec 11365 5 11959
= 11909 42
= 6 1
+ 1 51
spec 15 1 1475
spec 14 51 11964
= 1 11931
= 11931 1
+ 1 0
s 11968
= 11937 193
add0 1
law 11971
refl 11969
law 11973
subst 11970 11968 1 11972 11974
addS 1 0
law 11976
subst 11967 11969 193 11975 11977
refl 11963
law 11979
subst 11966 11963 193 11978 11980
subst 11962 11963 216 11965 11981
refl 11906
law 11983
subst 11961 193 216 11982 11984
subst 11910 11958 11911 11960 11985
subst 11910 11911 7 11957 11986
subst 11910 7 17 1475 11987
mp 11907 11908 11988
intro 11989
mp 553 11905 11990
mp 11901 11991 1475
mp 8670 11897 11992
* 3589 5
s 11232
= 11994 11995
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
* 3506 1
* 3505 3505
* 3505 12004
s 12005
= 12003 12006
imp 12007 89
all 12008
= 216 3505
imp 12010 89
all 12011
imp 12012 89
spec 477 510 1475
= 216 683
imp 12015 89
all 12016
imp 12017 89
imp 414 12018
imp 8845 12019
spec 421 168 1475
spec 12020 262 12021
mp 8841 12022 8876
mp 7390 12023 1475
mp 12013 12014 12024
* 3644 5
s 11217
= 12026 12027
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
all 12032
imp 12033 89
* 676 17
* 676 3588
* 12035 12036
+ 12037 5
* 3589 12038
= 12039 11995
imp 12040 89
all 12041
imp 12042 89
* 249 3505
* 1738 12044
+ 12045 1
spec 12032 12046 1475
* 3506 12046
* 4866 12045
s 12049
= 12048 12050
spec 12041 12045 1475
= 12039 1
* 3506 12045
+ 12054 12003
* 3589 12037
+ 12056 11994
= 12057 1
+ 12054 12006
* 3588 3588
* 3588 12060
s 12061
+ 12056 12062
= 12063 1
* 628 12045
s 12065
+ 12054 12066
* 5466 12037
s 12068
+ 12056 12069
= 12070 1
+ 3506 628
* 12072 12045
s 12073
+ 3589 5466
* 12075 12037
s 12076
* 1 12037
s 12078
= 12077 12079
= 1 4918
= 4918 1
+ 249 168
* 12083 627
s 12084
+ 676 249
* 12086 634
s 12087
= 12088 1
+ 3505 628
s 12090
= 1 12075
+ 3589 1
+ 3588 1
s 12094
= 12093 12095
spec 11 3505 1475
spec 12096 628 12097
refl 12072
law 12099
subst 12092 12072 12091 12098 12100
= 12088 193
* 12086 1
+ 686 358
= 12103 12104
+ 678 5
* 12106 1
+ 8093 59
= 12107 12108
all 12109
spec 80 249 1475
spec 12110 168 12111
spec 12105 627 12112
refl 12085
law 12114
subst 12102 12084 12090 12113 12115
subst 12089 12091 12072 12101 12116
* 1 634
s 12118
= 4918 12119
+ 249 17
s 12121
= 1 12086
addS 249 17
law 12124
refl 12083
law 12126
subst 12123 12083 12122 12125 12127
+ 676 112
= 1 12129
refl 12121
law 12131
subst 12130 12121 127 1475 12132
subst 1798 127 12121 12133 1800
subst 9495 12122 12083 12128 12134
refl 4866
law 12136
subst 12120 676 12083 12135 12137
subst 12082 12085 12072 12117 12138
subst 12081 4866 12072 12139 12137
refl 12074
law 12141
subst 12080 12072 4866 12140 12142
+ 12054 12065
s 12144
+ 12056 12068
s 12146
= 12147 193
= 1 12076
* 12075 1
* 3589 1
* 5466 1
+ 12151 12152
= 12150 12153
+ 3644 5
* 12155 1
* 3644 1
+ 12157 59
= 12156 12158
all 12159
spec 80 3506 1475
spec 12160 628 12161
spec 12154 12045 12162
refl 12073
law 12164
subst 12149 12073 12144 12163 12165
refl 12145
law 12167
subst 12148 12144 12073 12166 12168
addS 12054 12065
law 12170
subst 12071 12145 12074 12169 12171
subst 12071 12074 12050 12143 12172
+ 12056 193
= 12063 12174
= 1 12068
= 12068 1
* 168 1738
* 627 12044
* 12178 12179
* 634 12036
* 1 12181
= 12182 12061
* 249 12035
= 1 12184
= 12184 1
* 168 5
* 249 12187
* 249 17
* 676 12189
= 12190 686
refl 12188
law 12192
subst 12191 12187 627 1475 12193
+ 11691 9955
+ 9979 12195
+ 5 12196
= 1 12190
= 12190 1
+ 5 9979
* 10124 12200
* 9464 9962
= 12202 1
+ 12200 12195
+ 9962 1
+ 17 11383
= 12205 12206
spec 9222 9979 9223
spec 12207 12195 12208
* 51 12200
* 112 12200
+ 12210 12211
* 51 9962
* 127 9962
+ 12213 12214
= 12215 1
+ 12200 12211
+ 9962 12214
= 12218 12205
= 12214 1
+ 9955 11691
+ 1 9980
= 11351 12222
spec 15 9955 1475
spec 12223 11691 12224
* 112 9979
+ 148 12226
* 127 9957
+ 146 12228
= 12229 1
+ 9955 12226
+ 9980 12228
= 12232 11351
= 12228 1
* 5 479
* 17 9950
= 12236 70
refl 12235
law 12238
subst 12237 479 9957 10378 12239
* 9955 17
* 9980 1
* 17 9826
= 12242 12243
spec 11419 112 11420
spec 12244 17 12245
* 148 17
* 146 112
= 12248 10473
refl 12247
law 12250
subst 12249 148 9955 10714 12251
= 1 12248
* 146 1
* 127 70
= 12254 12255
spec 10689 5 10690
spec 12256 17 12257
subst 12253 12247 12226 12258 12251
subst 12234 12247 12241 12252 12259
subst 12234 12241 12235 12246 12260
subst 12234 12235 11691 12240 12261
refl 12231
law 12263
subst 12233 12226 11691 12262 12264
+ 1 12228
= 12229 12266
refl 12227
law 12268
subst 12267 148 9955 10714 12269
subst 12230 12231 12221 12265 12270
* 127 25
+ 146 9826
= 12272 12273
* 262 8
+ 9828 9480
= 12275 12276
all 12277
spec 74 112 1475
spec 12278 5 12279
spec 12274 9979 12280
subst 12220 12227 12221 12271 12281
subst 12220 12221 12195 12225 12282
refl 12217
law 12284
subst 12219 12211 12195 12283 12285
+ 1 12214
= 12215 12287
= 12213 1
* 51 9979
+ 217 12290
+ 4418 10760
= 12292 1
+ 5 12290
+ 17 10760
= 12295 25
spec 56 9979 1475
refl 12294
law 12298
subst 12296 12290 9979 12297 12299
+ 1 10760
= 12292 12301
refl 12291
law 12303
subst 12302 217 5 10774 12304
subst 12293 12294 12200 12300 12305
spec 10781 9979 10787
subst 12289 12291 12200 12306 12307
refl 12212
law 12309
subst 12288 12210 12200 12308 12310
subst 12216 12217 12204 12286 12311
spec 10882 12200 10883
subst 12203 12212 12204 12312 12313
subst 12203 12204 12197 12209 12314
* 10124 12187
* 9464 12189
= 12317 10880
= 12189 1
* 11915 5
* 10124 17
= 12321 1
+ 217 69
+ 4418 479
= 12324 1
+ 5 69
+ 17 479
= 12327 25
refl 12326
law 12329
subst 12328 69 9979 11592 12330
= 12324 11716
refl 12323
law 12333
subst 12332 217 5 10774 12334
subst 12325 12326 12200 12331 12335
= 10861 10864
spec 9487 17 9488
spec 12337 5 12338
subst 12322 12323 12200 12336 12339
= 12189 11319
= 249 1
spec 6988 51 6989
= 1 10332
= 10332 1
= 10337 193
add0 17
law 12347
refl 11939
law 12349
subst 12346 11938 17 12348 12350
addS 17 0
law 12352
subst 12345 11939 168 12351 12353
refl 11933
law 12355
subst 12344 11933 168 12354 12356
subst 12342 11933 11915 12343 12357
refl 12187
law 12359
subst 12341 168 11915 12358 12360
subst 12319 12320 12200 12340 12361
refl 12316
law 12363
subst 12318 12187 12200 12362 12364
* 1 12189
= 12190 12366
subst 12367 249 10124 10350 12193
subst 12199 12316 12201 12365 12368
subst 12199 12201 12197 12315 12369
subst 12198 12188 12197 12370 12193
+ 5 9955
* 11915 12372
+ 17 9980
* 10124 12374
= 12375 1
+ 9979 11691
+ 12372 12377
+ 9957 11790
+ 12374 12379
= 12380 1
+ 9955 12377
+ 5 12382
+ 9980 12379
+ 17 12384
= 12385 25
= 12384 1
+ 9979 12221
+ 9980 11790
+ 9957 12389
= 12390 11383
refl 12388
law 12392
subst 12391 12221 12195 12225 12393
+ 9980 11383
+ 9957 11351
= 12395 12396
+ 10095 8
+ 10095 1
+ 5 12399
= 12398 12400
all 12401
spec 34 9955 1475
spec 12402 9979 12403
spec 12397 11691 12404
subst 12387 12388 12196 12394 12405
refl 12383
law 12407
subst 12386 12382 12196 12406 12408
+ 12374 1
+ 17 11351
= 12410 12411
spec 9222 9955 9223
spec 12412 12377 12413
subst 12381 12383 12197 12409 12414
* 51 12372
* 17 12372
+ 12416 12417
* 51 12374
* 112 12374
+ 12419 12420
= 12421 1
+ 12372 12417
+ 12374 12420
= 12424 12410
= 12420 1
+ 69 11826
* 112 9980
+ 479 12428
= 12429 1
+ 9979 11826
+ 9957 12428
= 12432 11383
= 12428 1
* 9979 112
spec 11457 112 11458
* 479 127
= 12437 9818
refl 11836
law 12439
subst 12438 69 9979 11592 12440
= 1 12437
spec 11734 112 11735
subst 12442 11836 11826 12443 12440
subst 12434 11836 12435 12441 12444
subst 12434 12435 11691 12436 12445
refl 12431
law 12447
subst 12433 11826 11691 12446 12448
+ 1 12428
= 12429 12450
refl 12427
law 12452
subst 12451 69 9979 11592 12453
subst 12430 12431 12377 12449 12454
* 112 25
+ 479 423
= 12456 12457
spec 10183 5 10184
spec 12458 9955 12459
subst 12426 12427 12377 12455 12460
refl 12423
law 12462
subst 12425 12417 12377 12461 12463
+ 1 12420
= 12421 12465
= 12419 1
+ 217 11494
* 51 9980
+ 4418 12469
= 12470 1
+ 5 11494
+ 17 12469
= 12473 25
spec 56 9955 1475
refl 12472
law 12476
subst 12474 11494 9955 12475 12477
+ 1 12469
= 12470 12479
refl 12468
law 12481
subst 12480 217 5 10774 12482
subst 12471 12472 12372 12478 12483
spec 10781 9955 10787
subst 12467 12468 12372 12484 12485
refl 12418
law 12487
subst 12466 12416 12372 12486 12488
subst 12422 12423 12378 12464 12489
spec 12337 12372 12338
subst 12376 12418 12378 12490 12491
subst 12376 12378 12197 12415 12492
* 11915 1738
* 10124 12035
= 12495 10861
= 12035 1
* 10124 5
* 9464 17
= 12499 1
+ 217 148
+ 4418 146
= 12502 1
+ 5 148
+ 17 146
= 12505 25
refl 12504
law 12507
subst 12506 148 9955 10714 12508
+ 1 146
= 12502 12510
refl 12501
law 12512
subst 12511 217 5 10774 12513
subst 12503 12504 12372 12509 12514
spec 10882 5 10883
subst 12500 12501 12372 12515 12516
= 12035 11319
refl 1738
law 12519
subst 12518 249 10124 10350 12520
subst 12497 12498 12372 12517 12521
refl 12494
law 12523
subst 12496 1738 12372 12522 12524
* 1 12035
= 12184 12526
refl 12178
law 12528
subst 12527 168 11915 12358 12529
subst 12186 12494 12373 12525 12530
subst 12186 12373 12197 12493 12531
subst 12186 12197 12188 12371 12532
subst 12186 12188 3505 12194 12533
subst 12185 12178 3505 12534 12529
* 3588 1
= 12536 12061
= 1 12181
= 12181 1
* 627 249
* 12540 3505
* 634 676
* 12542 3588
* 1 3588
= 12543 12544
* 634 1
= 12546 12118
spec 66 627 1475
spec 12547 249 12548
refl 12541
law 12550
subst 12545 12540 3505 12549 12551
= 1 12543
* 12542 1
* 634 686
= 12554 12555
* 805 5
* 12557 1
* 805 59
= 12558 12559
all 12560
spec 86 627 1475
spec 12561 249 12562
spec 12556 3505 12563
subst 12553 12541 12179 12564 12551
subst 12539 12541 12004 12552 12565
refl 12179
law 12567
subst 12538 12179 12004 12566 12568
refl 12005
law 12570
subst 12537 12004 12179 12569 12571
subst 12183 3505 12178 12535 12572
* 12035 1
* 5466 12574
* 12184 12546
= 12575 12576
* 5485 59
* 805 1
* 683 12579
= 12578 12580
all 12581
* 3284 59
* 921 70
= 12583 12584
all 12585
all 12586
spec 485 168 1475
spec 12587 627 12588
spec 12582 1738 12589
spec 12577 12044 12590
subst 12177 12180 12005 12573 12591
refl 12065
law 12593
subst 12176 12065 12005 12592 12594
refl 12059
law 12596
subst 12175 12005 12065 12595 12597
subst 12064 12067 12050 12173 12598
+ 12056 1
= 12057 12600
refl 12055
law 12602
subst 12601 12003 12006 1475 12603
subst 12058 12059 12050 12599 12604
+ 12037 1
* 3589 12606
+ 12056 12151
= 12607 12608
* 3644 8
+ 12026 12157
= 12610 12611
all 12612
spec 74 3506 1475
spec 12613 12045 12614
spec 12609 1 12615
subst 12053 12055 12050 12605 12616
mp 12051 12052 12617
intro 12618
mp 12043 12047 12619
intro 12620
mp 12034 1475 12621
intro 12622
gen 12623
mp 12009 12025 12624
intro 12625
dne 12626
mp 12002 1475 12627
intro 12628
gen 12629
mp 11894 11993 12630
intro 12631
dne 12632
mp 11891 1475 12633
intro 12634
gen 12635
mp 508 1475 12636
intro 12637
dne 12638
intro 12639
intro 12640
intro 12641
intro 12642
gen 12643
gen 12644
gen 12645
gen 12646
mp 531 11881 12647
intro 12648
* 9950 69
= 12650 1
* 112 83
* 112 69
* 127 12653
= 12654 1
* 112 10285
* 146 148
= 1 12657
spec 12256 70 12257
refl 481
law 12660
subst 12658 481 12656 12659 12661
= 12654 9826
= 12653 1
* 17 148
= 1 12665
= 12665 1
= 12665 70
refl 10285
law 12669
subst 12668 70 11319 11443 12670
subst 12667 11824 11687 11845 12671
subst 12666 10285 11687 12672 12670
* 17 64
= 12226 1
* 1 69
= 12235 59
refl 12676
law 12678
subst 12677 69 9979 11592 12679
* 11319 5
spec 11435 5 11436
* 70 5
= 12247 11319
refl 12683
law 12685
subst 12684 70 11319 11443 12686
= 1 12247
spec 11418 5 11448
subst 12688 12683 12674 12689 12686
subst 12675 12683 12681 12687 12690
subst 12675 12681 12676 12682 12691
subst 12675 12676 11687 12680 12692
= 12653 423
refl 83
law 12695
subst 12694 59 64 11411 12696
subst 12664 12674 11687 12693 12697
subst 12664 11687 10285 12673 12698
refl 12652
law 12700
subst 12663 83 10285 12699 12701
subst 12655 12656 481 12662 12702
spec 10688 59 10691
subst 12651 12652 481 12703 12704
gen 12705
gen 12706
gen 12707
gen 12708
mp 486 12649 12709
intro 12710
spec 468 1 1475
mp 414 12712 1475
* 168 1
* 17 11316
s 12715
= 12714 12716
imp 12717 89
all 12718
imp 12719 89
s 59
* 6 12721
= 12722 472
spec 12718 12721 1475
s 64
* 193 12725
* 1 1
* 1 12727
s 12728
= 12726 12729
subst 1828 5 193 1475 1887
* 6 5
s 12732
* 1797 12733
= 12734 1
+ 12727 12728
+ 12727 12736
+ 12727 12737
+ 1 12738
+ 1 12739
+ 1 12740
+ 51 12741
+ 51 12742
* 193 193
* 193 12744
s 12745
* 6 6
* 6 12747
s 12748
= 1 12749
= 12749 1
+ 12742 51
+ 470 471
+ 470 12753
+ 470 12754
+ 5 12755
+ 5 12756
+ 5 12757
+ 51 12758
+ 12759 51
= 12760 1
+ 12741 51
+ 51 12762
+ 12758 51
+ 51 12764
= 12765 216
= 12764 1
+ 51 12740
+ 1 12768
spec 10817 12740 10819
+ 12740 51
+ 1 12771
+ 12757 51
+ 5 12773
= 12774 8
= 12773 1
+ 51 12739
+ 1 12777
spec 10817 12739 10819
+ 12739 51
+ 1 12780
+ 12756 51
+ 5 12782
= 12783 8
= 12782 1
+ 51 12738
+ 1 12786
spec 10817 12738 10819
+ 12738 51
+ 1 12789
+ 12755 51
+ 5 12791
= 12792 8
= 12791 1
+ 51 12737
+ 12727 12795
+ 470 216
+ 470 1
+ 51 12798
= 12797 12799
+ 11316 8
+ 11316 1
+ 5 12802
= 12801 12803
all 12804
spec 34 12727 1475
spec 12805 51 12806
spec 12800 12737 12807
+ 12737 51
+ 12727 12809
+ 12754 51
+ 470 12811
= 12812 12798
= 12811 1
+ 51 12736
+ 12727 12815
spec 12800 12736 12807
+ 12736 51
+ 12727 12818
+ 12753 51
+ 470 12820
= 12821 12798
= 12820 1
+ 51 12728
+ 12727 12824
spec 12800 12728 12807
+ 12728 51
+ 12727 12827
+ 471 51
+ 470 12829
= 12830 12798
+ 471 1
+ 1 471
= 12832 12833
spec 15 12728 1475
spec 12834 51 12835
refl 12828
law 12837
subst 12831 12827 12824 12836 12838
+ 12753 1
+ 470 12832
= 12840 12841
+ 11316 5
+ 12843 1
= 12844 12801
all 12845
spec 23 12727 1475
spec 12846 12728 12847
spec 12842 51 12848
subst 12823 12828 12825 12839 12849
subst 12823 12825 12815 12826 12850
refl 12819
law 12852
subst 12822 12818 12815 12851 12853
+ 12754 1
+ 470 12840
= 12855 12856
spec 12846 12736 12847
spec 12857 51 12858
subst 12814 12819 12816 12854 12859
subst 12814 12816 12795 12817 12860
refl 12810
law 12862
subst 12813 12809 12795 12861 12863
+ 12755 1
+ 470 12855
= 12865 12866
spec 12846 12737 12847
spec 12867 51 12868
subst 12794 12810 12796 12864 12869
subst 12794 12796 12786 12808 12870
refl 12790
law 12872
subst 12793 12789 12786 12871 12873
+ 12756 1
+ 5 12865
= 12875 12876
spec 22 12738 9265
spec 12877 51 12878
subst 12785 12790 12787 12874 12879
subst 12785 12787 12777 12788 12880
refl 12781
law 12882
subst 12784 12780 12777 12881 12883
+ 12757 1
+ 5 12875
= 12885 12886
spec 22 12739 9265
spec 12887 51 12888
subst 12776 12781 12778 12884 12889
subst 12776 12778 12768 12779 12890
refl 12772
law 12892
subst 12775 12771 12768 12891 12893
+ 12758 1
+ 5 12885
= 12895 12896
spec 22 12740 9265
spec 12897 51 12898
subst 12767 12772 12769 12894 12899
subst 12767 12769 12742 12770 12900
refl 12763
law 12902
subst 12766 12762 12742 12901 12903
+ 12759 1
+ 51 12895
= 12905 12906
spec 11366 12741 11367
spec 12907 51 12908
subst 12761 12763 12743 12904 12909
s 12742
= 1 12760
+ 12742 0
s 12913
+ 12759 0
s 12915
= 12916 193
add0 12742
law 12918
refl 12914
law 12920
subst 12917 12913 12742 12919 12921
addS 12742 0
law 12923
subst 12761 12914 12911 12922 12924
refl 12752
law 12926
subst 12912 12752 12911 12925 12927
= 12749 193
= 12748 1
+ 1 12727
+ 1 12931
+ 51 12932
* 216 12933
+ 5 470
+ 5 12935
+ 51 12936
* 9483 12937
= 12938 1
+ 1 12737
+ 12933 12940
+ 5 12754
+ 12937 12942
= 12943 1
+ 12932 12940
+ 51 12945
+ 12936 12942
+ 51 12947
= 12948 216
= 12947 1
+ 12931 12940
+ 1 12951
+ 12935 12942
+ 5 12953
= 12954 8
= 12953 1
+ 12727 12940
+ 1 12957
+ 470 12942
+ 5 12959
= 12960 8
+ 470 8
+ 5 12798
= 12962 12963
spec 12805 1 12806
spec 12964 12737 12965
refl 12958
law 12967
subst 12961 12957 12739 12966 12968
+ 12935 1
= 12970 12963
spec 22 12727 9265
spec 12971 12940 12972
subst 12956 12958 12740 12969 12973
refl 12952
law 12975
subst 12955 12951 12740 12974 12976
+ 12936 1
+ 5 12970
= 12978 12979
spec 22 12931 9265
spec 12980 12940 12981
subst 12950 12952 12741 12977 12982
refl 12946
law 12984
subst 12949 12945 12741 12983 12985
+ 12937 1
+ 51 12978
= 12987 12988
spec 11366 12932 11367
spec 12989 12940 12990
subst 12944 12946 12742 12986 12991
* 51 12933
* 1 12933
+ 12993 12994
* 51 12937
* 5 12937
+ 12996 12997
= 12998 1
+ 12933 12994
+ 12937 12997
= 13001 12987
= 12997 1
* 1 12932
+ 52 13004
* 5 12936
+ 9315 13006
= 13007 1
+ 1 13004
+ 5 13006
= 13010 8
= 13006 1
* 1 12931
+ 12727 13013
* 5 12935
+ 470 13015
= 13016 12798
* 5 8
+ 470 59
= 13018 13019
spec 73 1 9369
spec 13020 12727 13021
refl 13014
law 13023
subst 13017 13013 12736 13022 13024
spec 13020 12931 13021
subst 13012 13014 12737 13025 13026
refl 13009
law 13028
subst 13011 13004 12737 13027 13029
+ 1 13006
= 13007 13031
refl 13005
law 13033
subst 13032 52 1 9377 13034
subst 13008 13009 12940 13030 13035
spec 9384 12932 9385
subst 13003 13005 12940 13036 13037
refl 13000
law 13039
subst 13002 12994 12940 13038 13040
+ 1 12997
= 12998 13042
= 12996 1
* 51 12932
+ 11491 13045
* 51 12936
+ 11491 13047
= 13048 1
+ 51 13045
+ 51 13047
= 13051 216
= 13047 1
* 51 12931
+ 55 13054
* 51 12935
+ 217 13056
= 13057 1
+ 1 13054
+ 5 13056
= 13060 8
= 13056 1
* 51 12727
+ 55 13063
* 51 470
+ 217 13065
= 13066 1
+ 1 13063
+ 5 13065
= 13069 8
spec 56 12727 1475
refl 13068
law 13072
subst 13070 13063 12727 13071 13073
+ 1 13065
= 13066 13075
refl 13064
law 13077
subst 13076 55 1 9885 13078
subst 13067 13068 12931 13074 13079
spec 10785 1 10786
spec 10784 12727 13081
subst 13062 13064 12931 13080 13082
refl 13059
law 13084
subst 13061 13054 12931 13083 13085
+ 1 13056
= 13057 13087
refl 13055
law 13089
subst 13088 55 1 9885 13090
subst 13058 13059 12932 13086 13091
spec 10784 12931 13081
subst 13053 13055 12932 13092 13093
refl 13050
law 13095
subst 13052 13045 12932 13094 13096
+ 1 13047
= 13048 13098
refl 13046
law 13100
subst 13099 11491 51 11506 13101
subst 13049 13050 12933 13097 13102
spec 11513 12932 11514
subst 13044 13046 12933 13103 13104
refl 12995
law 13106
subst 13043 12993 12933 13105 13107
subst 12999 13000 12941 13041 13108
spec 9487 1 9488
spec 9486 12933 13110
subst 12939 12995 12941 13109 13111
subst 12939 12941 12742 12992 13112
* 216 12744
* 9483 12747
= 13115 9484
= 12747 1
* 216 216
* 9483 9483
= 13119 1
+ 216 12931
spec 11365 12931 11959
* 1 216
+ 11511 13123
* 51 9483
* 5 9483
+ 13125 13126
= 13127 1
+ 216 13123
+ 9483 13126
= 13130 11364
= 13126 1
+ 52 12727
+ 9315 470
+ 1 470
= 13134 13135
refl 13133
law 13137
subst 13136 52 1 9377 13138
spec 9384 1 9385
subst 13132 13133 12931 13139 13140
refl 13129
law 13142
subst 13131 13123 12931 13141 13143
+ 1 13126
= 13127 13145
= 13125 1
+ 11491 217
= 13148 1
+ 51 55
+ 51 217
= 13151 216
refl 13150
law 13153
subst 13152 55 1 9885 13154
+ 1 217
= 13148 13156
refl 11512
law 13158
subst 13157 11491 51 11506 13159
subst 13149 13150 216 13155 13160
spec 11513 1 11514
subst 13147 11512 216 13161 13162
refl 13124
law 13164
subst 13146 11511 216 13163 13165
subst 13128 13129 13121 13144 13166
spec 9486 216 13110
subst 13120 13124 13121 13167 13168
subst 13120 13121 12933 13122 13169
* 216 193
* 9483 6
= 13172 9484
refl 13171
law 13174
subst 13173 193 216 11982 13175
* 1 6
= 12747 13177
refl 12744
law 13179
subst 13178 193 216 11982 13180
subst 13117 13171 13118 13176 13181
subst 13117 13118 12933 13170 13182
refl 13114
law 13184
subst 13116 12744 12933 13183 13185
* 1 12747
= 12748 13187
refl 12745
law 13189
subst 13188 193 216 11982 13190
subst 12930 13114 12934 13186 13191
subst 12930 12934 12742 13113 13192
refl 12746
law 13194
subst 12929 12745 12742 13193 13195
subst 12751 12911 12752 12928 13196
subst 12751 12752 12743 12910 13197
subst 12750 12746 12743 13198 13195
+ 51 216
+ 51 12931
* 13200 13201
+ 51 9483
+ 51 12935
* 13203 13204
= 13205 1
+ 1 12940
+ 51 13207
+ 13201 13208
+ 5 12942
+ 51 13210
+ 13204 13211
= 13212 1
+ 12931 13208
+ 51 13214
+ 12935 13211
+ 51 13216
= 13217 216
= 13216 1
+ 12727 13208
+ 1 13220
+ 470 13211
+ 5 13222
= 13223 8
= 13222 1
+ 12727 13207
+ 51 13226
+ 470 13210
+ 51 13228
= 13229 216
= 13228 1
spec 12964 12940 12965
subst 13231 12958 12740 12969 13232
refl 13227
law 13234
subst 13230 13226 12740 13233 13235
spec 12800 13207 12807
subst 13225 13227 12768 13236 13237
refl 13221
law 13239
subst 13224 13220 12768 13238 13240
spec 12971 13208 12972
subst 13219 13221 12769 13241 13242
subst 13219 12769 12742 12770 13243
refl 13215
law 13245
subst 13218 13214 12742 13244 13246
+ 13204 1
+ 51 12970
= 13248 13249
spec 11366 12931 11367
spec 13250 13208 13251
subst 13213 13215 12743 13247 13252
* 51 13201
* 216 13201
+ 13254 13255
* 51 13204
* 9483 13204
+ 13257 13258
= 13259 1
+ 13201 13255
+ 13204 13258
= 13262 13248
= 13258 1
+ 1 12736
+ 13201 13265
+ 5 12753
+ 13204 13267
= 13268 1
+ 12931 13265
+ 51 13270
+ 12935 13267
+ 51 13272
= 13273 216
= 13272 1
+ 12727 13265
+ 1 13276
+ 470 13267
+ 5 13278
= 13279 8
spec 12964 12736 12965
refl 13277
law 13282
subst 13280 13276 12940 13281 13283
spec 12971 13265 12972
subst 13275 13277 13207 13284 13285
refl 13271
law 13287
subst 13274 13270 13207 13286 13288
spec 13250 13265 13251
subst 13269 13271 13208 13289 13290
* 1 13201
+ 13254 13292
* 5 13204
+ 13257 13294
= 13295 1
+ 13201 13292
+ 13204 13294
= 13298 13248
= 13294 1
+ 52 13013
+ 9315 13015
= 13302 1
+ 1 13013
+ 5 13015
= 13305 8
refl 13304
law 13307
subst 13306 13013 12736 13022 13308
+ 1 13015
= 13302 13310
refl 13301
law 13312
subst 13311 52 1 9377 13313
subst 13303 13304 13265 13309 13314
spec 9384 12931 9385
subst 13300 13301 13265 13315 13316
refl 13297
law 13318
subst 13299 13292 13265 13317 13319
+ 1 13294
= 13295 13321
= 13257 1
+ 11491 13054
+ 11491 13056
= 13325 1
+ 51 13054
+ 51 13056
= 13328 216
refl 13327
law 13330
subst 13329 13054 12931 13083 13331
= 13325 13087
refl 13324
law 13334
subst 13333 11491 51 11506 13335
subst 13326 13327 13201 13332 13336
spec 11513 12931 11514
subst 13323 13324 13201 13337 13338
refl 13293
law 13340
subst 13322 13254 13201 13339 13341
subst 13296 13297 13266 13320 13342
spec 9486 13201 13110
subst 13264 13293 13266 13343 13344
subst 13264 13266 13208 13291 13345
refl 13261
law 13347
subst 13263 13255 13208 13346 13348
+ 1 13258
= 13259 13350
refl 13256
law 13352
subst 13351 13254 13201 13339 13353
subst 13260 13261 13209 13349 13354
* 13203 1
+ 55 9484
= 13356 13357
spec 9487 216 9488
spec 13358 13201 13359
subst 13206 13256 13209 13355 13360
subst 13206 13209 12743 13253 13361
* 193 1
s 13363
* 13200 13364
* 13203 12733
= 13366 13356
= 12733 1
+ 12931 51
+ 12935 51
= 13370 1
+ 51 12727
+ 1 13372
spec 10817 12727 10819
+ 12727 51
+ 1 13375
+ 470 51
+ 5 13377
= 13378 8
= 12798 13135
spec 15 12727 1475
spec 13380 51 13381
refl 13376
law 13383
subst 13379 13375 13372 13382 13384
spec 12971 51 12972
subst 13371 13376 13373 13385 13386
subst 13371 13373 13201 13374 13387
s 12931
= 1 13370
+ 12931 0
s 13391
+ 12935 0
s 13393
= 13394 193
add0 12931
law 13396
refl 13392
law 13398
subst 13395 13391 12931 13397 13399
addS 12931 0
law 13401
subst 13371 13392 13389 13400 13402
refl 13369
law 13404
subst 13390 13369 13389 13403 13405
= 12733 193
= 12732 1
* 216 1
* 9483 5
= 13410 1
+ 55 12727
+ 217 470
= 13413 13135
refl 13412
law 13415
subst 13414 55 1 9885 13416
spec 9486 1 13110
subst 13411 13412 12931 13417 13418
= 12732 64
refl 13363
law 13421
subst 13420 193 216 11982 13422
subst 13408 13409 12931 13419 13423
refl 13364
law 13425
subst 13407 13363 12931 13424 13426
subst 13368 13389 13369 13406 13427
subst 13368 13369 13201 13388 13428
refl 13365
law 13430
subst 13367 13364 13201 13429 13431
* 1 12733
= 12734 13433
s 193
= 1797 1
+ 216 51
+ 9483 51
= 13438 1
+ 51 11963
+ 51 11931
= 13441 216
refl 13440
law 13443
subst 13442 11963 216 11965 13444
spec 11365 51 11959
subst 13439 13440 13200 13445 13446
s 216
= 1 13438
+ 216 0
s 13450
+ 9483 0
s 13452
= 13453 193
add0 216
law 13455
refl 13451
law 13457
subst 13454 13450 216 13456 13458
addS 216 0
law 13460
subst 13439 13451 13448 13459 13461
refl 13437
law 13463
subst 13449 13437 13448 13462 13464
= 1797 193
refl 13435
law 13467
subst 13466 193 216 11982 13468
subst 13436 13448 13437 13465 13469
subst 13436 13437 13200 13447 13470
* 13435 13364
refl 13472
law 13473
subst 13434 13435 13200 13471 13474
subst 12735 13365 13202 13432 13475
subst 12735 13202 12743 13362 13476
subst 12735 12743 12746 13199 13477
subst 12730 193 5 12731 13478
mp 12723 12724 13479
intro 13480
mp 12720 1475 13481
intro 13482
gen 13483
mp 196 12713 13484
intro 13485
dne 13486
intro 13487
gen 13488
mp 478 12711 13489
intro 13490
spec 198 1 1475
= 0 1
imp 13493 89
imp 414 13494
spec 189 0 1475
spec 13495 1 13496
mp 414 13497 1475
subst 2573 1 0 1475 2577
mp 13493 13498 13499
intro 13500
mp 192 13492 13501
intro 13502
gen 13503
mp 469 13491 13504
intro 13505
= 8 249
imp 13507 89
all 13508
imp 13509 89
imp 13510 453
imp 414 13511
all 13512
imp 13513 457
imp 13514 89
imp 13515 89
imp 414 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
imp 465 13521
all 13522
= 8 0
imp 13524 89
all 13525
imp 13526 89
imp 13527 453
imp 414 13528
all 13529
imp 13530 200
imp 13531 89
imp 13532 89
imp 414 13533
imp 13534 89
imp 13535 89
all 13536
imp 13537 89
ind 465
= 59 168
imp 13540 89
all 13541
imp 13542 89
imp 13527 13543
imp 414 13544
all 13545
imp 102 89
imp 13546 13547
imp 13548 89
imp 13549 89
imp 329 13550
imp 13551 89
spec 13536 193 1475
mp 329 1475 11896
= 216 0
imp 13555 89
all 13556
imp 13557 89
spec 181 0 1475
imp 108 414
imp 410 13560
all 13561
spec 125 51 1475
spec 13562 1 13563
spec 13561 0 13564
mp 414 13565 1475
mp 13527 13566 1475
mp 13558 13559 13567
intro 13568
dne 13569
intro 13570
intro 13571
gen 13572
mp 13546 1475 13573
mp 102 13574 7884
intro 13575
mp 13549 13554 13576
intro 13577
mp 13552 13553 13578
intro 13579
mp 13538 13539 13580
= 8 676
imp 13582 89
all 13583
imp 13584 89
imp 13585 453
imp 414 13586
all 13587
imp 750 89
imp 13588 13589
imp 13590 89
imp 13591 89
imp 414 13592
imp 13593 89
imp 13594 89
all 13595
imp 13596 89
* 5 168
= 216 13598
imp 13599 89
all 13600
imp 13601 89
* 17 249
= 59 13603
imp 13604 89
all 13605
imp 13606 89
imp 13510 13607
imp 414 13608
all 13609
= 113 13598
imp 13611 89
all 13612
imp 13613 89
imp 13614 89
imp 13610 13615
imp 13616 89
imp 13617 89
imp 13602 13618
imp 13619 89
spec 13595 13177 1475
= 216 168
imp 13622 89
all 13623
imp 13624 89
spec 421 1 1475
spec 420 6 13626
mp 414 13627 1475
spec 329 5 1475
mp 13625 13628 13629
mp 13602 1475 13630
= 1 168
imp 13632 89
= 70 112
imp 13634 89
all 13635
imp 13636 89
= 70 148
imp 13638 89
all 13639
imp 13640 89
imp 13637 13641
spec 434 1 1475
spec 433 5 13643
spec 13642 168 13644
imp 494 546
imp 414 13646
spec 13647 1 1475
mp 414 13648 1475
spec 436 17 11198
spec 209 168 8622
mp 13510 13651 1475
mp 13633 13652 1475
mp 357 13650 13653
mp 449 13649 13654
mp 453 13645 13655
mp 13607 1475 13656
intro 13657
= 64 13598
spec 13605 5 1475
= 11319 13603
subst 2573 1 168 1475 2577
* 1 249
= 358 13663
spec 66 168 1475
spec 13664 5 13665
subst 13661 168 1 13662 13666
mp 13659 13660 13667
intro 13668
mp 13607 1475 13669
intro 13670
mp 13633 13658 13671
intro 13672
dne 13673
intro 13674
intro 13675
gen 13676
mp 13610 1475 13677
= 8 13598
imp 13679 89
all 13680
imp 13681 89
spec 6981 1 6982
spec 8787 13177 13683
mp 121 13684 1475
spec 444 1 1475
spec 443 6 13686
mp 13625 13687 13629
mp 13682 13685 13688
mp 13614 13678 13689
intro 13690
mp 13617 13631 13691
intro 13692
mp 13620 13621 13693
intro 13694
intro 13695
mp 121 1475 1475
intro 13697
intro 13698
mp 458 1475 13699
intro 13700
dne 13701
mp 121 13696 13702
intro 13703
mp 456 1475 1475
intro 13705
intro 13706
mp 458 1475 13707
intro 13708
dne 13709
mp 456 13704 13710
intro 13711
mp 459 1475 1475
intro 13713
intro 13714
mp 461 1475 13715
intro 13716
dne 13717
mp 459 13712 13718
intro 13719
mp 461 1475 7144
intro 13721
dne 13722
mp 414 13720 13723
intro 13724
mp 462 13725 1475
mp 13597 1475 13726
intro 13727
gen 13728
mp 464 1475 13729
intro 13730
dne 13731
intro 13732
gen 13733
mp 13523 13581 13734
gen 13735
mp 467 13506 13736
intro 13737
+ 9318 1
= 13739 69
imp 13740 89
all 13741
imp 13742 89
= 25 9318
imp 13744 89
all 13745
imp 13746 89
= 113 10169
imp 13748 89
all 13749
imp 13750 89
+ 10169 1
= 13752 5
imp 13753 89
all 13754
imp 13755 89
imp 13756 121
imp 13751 13757
spec 8788 9315 8789
spec 13758 59 13759
= 5 9315
spec 8629 9315 8630
= 1 9318
refl 9315
law 13764
subst 13763 9315 5 9341 13765
mp 13761 13762 13766
mp 13747 13760 13767
= 13752 148
imp 13769 89
all 13770
imp 13771 89
imp 414 13772
imp 11007 13773
= 147 10180
imp 13775 89
all 13776
imp 13777 89
imp 108 13778
imp 8837 13779
all 13780
= 6711 112
imp 13782 89
all 13783
imp 13784 89
* 262 17
+ 13786 1
= 13787 148
imp 13788 89
all 13789
imp 13790 89
imp 108 13791
imp 13785 13792
all 13793
all 13794
spec 157 5 1475
spec 13795 5 13796
spec 13781 51 13797
spec 13774 1 13798
mp 7179 13799 7181
mp 414 13800 1475
mp 13743 13768 13801
intro 13802
gen 13803
gen 13804
mp 445 13738 13805
intro 13806
+ 11933 1
= 13808 11931
imp 13809 89
all 13810
imp 13811 89
= 10047 18
imp 13813 89
all 13814
imp 13815 89
imp 13816 8785
all 13817
spec 166 5 1475
spec 13818 1 13819
spec 164 51 13820
= 169 11931
imp 13822 89
all 13823
imp 13824 89
= 13808 168
imp 13826 89
all 13827
imp 13828 89
+ 10332 1
= 13830 249
imp 13831 89
all 13832
imp 13833 89
= 13830 5
imp 13835 89
all 13836
imp 13837 89
imp 7244 13838
imp 13834 13839
+ 9496 1
= 13841 17
imp 13842 89
all 13843
imp 13844 89
= 13841 5
imp 13846 89
all 13847
imp 13848 89
imp 108 13849
imp 13845 13850
all 13851
spec 125 11931 1475
spec 13852 6 13853
spec 13840 11963 13854
= 11931 6
imp 11935 13838
spec 110 11931 1475
spec 13857 6 13858
refl 6
law 13860
subst 13632 6 9483 11952 13861
subst 11935 9483 6 13862 11932
mp 13856 13859 13863
mp 13829 13855 13864
= 7 11931
imp 13866 89
all 13867
imp 13868 89
= 780 168
imp 13870 89
all 13871
imp 13872 89
imp 186 7244
imp 13873 13874
spec 7253 193 7254
spec 13875 11963 13876
mp 173 13877 1475
= 193 11963
imp 11962 186
spec 110 193 1475
spec 13880 11963 13881
subst 11966 11963 216 11965 11980
subst 11962 216 11963 13883 11982
mp 13879 13882 13884
mp 13869 13878 13885
mp 13825 13865 13886
mp 13812 13821 13887
intro 13888
gen 13889
gen 13890
mp 438 13807 13891
intro 13892
= 9826 479
imp 13894 89
all 13895
imp 13896 89
* 112 64
= 13898 69
spec 13895 64 1475
* 127 9979
= 13901 1
* 423 5
* 10180 17
= 13904 11319
refl 13903
law 13906
subst 13905 423 17 1475 13907
= 1 13904
spec 10689 1 10690
spec 10215 5 13910
subst 13909 13903 13898 13911 13907
subst 13902 13903 69 13908 13912
mp 13899 13900 13913
intro 13914
mp 13897 1475 13915
intro 13916
gen 13917
mp 426 1475 13918
intro 13919
dne 13920
intro 13921
gen 13922
gen 13923
gen 13924
mp 435 13893 13925
intro 13926
+ 11491 1
= 13928 69
imp 13929 89
all 13930
imp 13931 89
= 216 11491
imp 13933 89
all 13934
imp 13935 89
= 13928 5
imp 13937 89
all 13938
imp 13939 89
imp 13940 414
imp 13936 13941
spec 13562 11491 13563
spec 13942 59 13943
= 51 11491
= 51 1
imp 13946 414
spec 110 51 1475
spec 13947 11491 13948
= 1 11491
refl 11491
law 13951
subst 13950 11491 51 11506 13952
mp 13945 13949 13953
mp 13936 13944 13954
= 13928 148
imp 13956 89
all 13957
imp 13958 89
imp 414 13959
imp 608 13960
= 8856 10180
imp 13962 89
all 13963
imp 13964 89
imp 108 13965
imp 490 13966
all 13967
spec 8871 5 8872
spec 13968 51 13969
spec 13961 1 13970
mp 410 13971 1475
mp 414 13972 1475
mp 13932 13955 13973
intro 13974
intro 13975
gen 13976
gen 13977
mp 422 13927 13978
intro 13979
imp 386 89
all 13981
= 7902 17
imp 13983 89
all 13984
imp 13985 89
imp 13986 89
imp 731 13987
imp 13988 89
imp 13989 89
all 13990
imp 13991 89
* 193 5
spec 370 13993 1475
spec 13992 17 13994
imp 739 89
all 13996
imp 13997 89
spec 13996 1 1475
imp 7909 739
* 511 1
+ 14001 5
= 14002 627
imp 14003 89
all 14004
imp 14005 89
imp 14006 89
imp 6840 14007
imp 14008 89
imp 14009 7219
all 14010
= 379 634
imp 14012 89
all 14013
imp 14014 89
imp 14015 89
imp 377 14016
imp 14017 89
= 634 388
imp 14019 89
all 14020
imp 14021 89
imp 14022 89
imp 377 14023
imp 14024 89
imp 14018 14025
all 14026
all 14027
spec 399 112 1475
spec 14028 17 14029
spec 14011 5 14030
spec 14000 1 14031
mp 386 14032 1475
mp 395 13999 14033
intro 14034
mp 13998 1475 14035
intro 14036
gen 14037
mp 13982 13995 14038
intro 14039
dne 14040
gen 14041
gen 14042
gen 14043
mp 406 13980 14044
intro 14045
mp 385 1475 8036
intro 14047
dne 14048
mp 377 1475 14049
mp 383 1475 1475
intro 14051
intro 14052
mp 385 1475 14053
intro 14054
dne 14055
spec 266 1 1475
= 1 8049
subst 14058 379 127 1475 8057
subst 4002 379 388 8058 14059
mp 389 14057 14060
intro 14061
mp 268 1475 14062
intro 14063
gen 14064
mp 382 14056 14065
intro 14066
dne 14067
mp 392 14050 14068
intro 14069
intro 14070
gen 14071
gen 14072
gen 14073
gen 14074
mp 400 14046 14075
intro 14076
= 359 168
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
imp 357 14082
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
imp 369 14087
all 14088
= 7 168
imp 14090 89
all 14091
imp 14092 89
+ 12714 5
= 14094 0
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
imp 14093 14099
imp 14100 89
imp 14101 89
all 14102
imp 14103 89
ind 369
+ 58 0
= 14106 0
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
imp 329 14111
imp 14112 89
spec 14102 0 1475
* 193 0
+ 14115 0
= 14116 0
spec 14108 0 1475
* 6 0
+ 14119 0
= 14120 1
mul0 193
law 14122
add0 14115
law 14124
subst 14121 14115 0 14123 14125
mp 14117 14118 14126
intro 14127
mp 14110 13554 14128
intro 14129
mp 14113 14114 14130
intro 14131
mp 14104 14105 14132
+ 686 5
= 14134 249
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
imp 10985 14139
imp 14140 89
imp 14141 89
all 14142
imp 14143 89
mp 363 1475 1475
intro 14145
intro 14146
mp 365 1475 14147
intro 14148
dne 14149
+ 8093 5
= 14151 676
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
imp 11076 14156
imp 14157 89
imp 14158 89
all 14159
imp 14160 89
= 6 249
imp 14162 89
+ 3781 1
= 14164 676
imp 14165 89
all 14166
imp 14167 89
+ 686 168
= 14169 249
imp 14170 89
all 14171
imp 14172 89
imp 14173 89
imp 14168 14174
imp 14175 89
spec 14159 6 1475
imp 11930 89
= 251 5
imp 14179 89
all 14180
imp 14181 89
imp 14178 14182
imp 7244 14183
spec 210 6 1475
spec 14184 249 14185
mp 7187 14186 1475
mp 14163 14187 1475
mp 14168 1475 14188
+ 358 6
= 14190 168
spec 14171 1 1475
+ 683 168
= 14193 1
s 359
s 8079
= 14196 193
refl 14195
law 14198
subst 14197 359 17 1475 14199
addS 358 5
law 14201
subst 14194 14195 168 14200 14202
mp 14191 14192 14203
intro 14204
mp 14173 14189 14205
intro 14206
mp 14176 14177 14207
intro 14208
mp 14161 1475 14209
intro 14210
+ 686 0
= 14212 249
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
imp 8845 14217
imp 14218 89
spec 14159 0 1475
spec 329 112 1475
mp 8845 1475 14221
* 249 193
+ 14223 0
= 14224 168
spec 14214 193 1475
+ 8515 0
= 14227 1
+ 358 249
= 8360 1
+ 64 1
+ 64 168
= 14231 14232
= 1 676
subst 13632 6 249 1475 13861
refl 249
law 14236
subst 14234 249 6 14235 14237
+ 58 6
refl 14239
law 14240
subst 14233 6 249 14238 14241
subst 14230 14190 168 14203 14242
mulS 249 1
law 14244
add0 14223
law 14246
subst 14228 14223 14229 14245 14247
subst 14228 14229 168 14243 14248
mp 14225 14226 14249
intro 14250
mp 14216 14222 14251
intro 14252
mp 14219 14220 14253
intro 14254
mp 14161 1475 14255
intro 14256
mp 14163 14211 14257
intro 14258
dne 14259
mp 14161 1475 14260
intro 14261
gen 14262
mp 362 14150 14263
intro 14264
dne 14265
intro 14266
mp 365 1475 8251
intro 14268
dne 14269
mp 357 14267 14270
mp 14144 1475 14271
intro 14272
gen 14273
mp 368 1475 14274
intro 14275
dne 14276
intro 14277
gen 14278
mp 14089 14133 14279
gen 14280
mp 371 14077 14281
intro 14282
s 232
s 14284
= 14285 224
imp 14286 89
all 14287
imp 14288 89
imp 14289 89
imp 222 14290
imp 14291 89
= 14285 241
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
imp 239 14297
imp 14298 89
= 14285 264
imp 14300 89
all 14301
imp 14302 89
imp 14303 89
imp 261 14304
imp 14305 89
= 14285 279
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
imp 277 14311
imp 14312 89
= 14285 297
imp 14314 89
all 14315
imp 14316 89
imp 14317 89
imp 295 14318
imp 14319 89
imp 14313 14320
imp 14306 14321
imp 334 14322
all 14323
all 14324
all 14325
imp 14299 89
imp 14326 14327
imp 14328 89
imp 14329 89
imp 14299 14330
imp 14331 89
imp 14332 89
imp 14292 14333
imp 14334 89
imp 14335 89
all 14336
imp 14337 89
spec 351 14285 1475
s 11491
= 216 14340
imp 14341 89
all 14342
imp 14343 89
* 1 14340
+ 14345 0
= 14285 14346
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
imp 14344 14351
imp 14352 89
* 232 51
s 14354
= 233 14355
imp 14356 89
all 14357
imp 14358 89
* 1 14355
+ 14360 51
= 14285 14361
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
imp 14359 14366
imp 14367 89
* 249 51
s 14369
= 169 14370
imp 14371 89
all 14372
imp 14373 89
* 1 14370
+ 14375 17
= 14285 14376
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
imp 14374 14381
imp 14382 89
* 250 51
s 14384
= 7 14385
imp 14386 89
all 14387
imp 14388 89
* 1 14385
+ 14390 5
= 14285 14391
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
imp 14389 14396
imp 14397 89
* 289 51
s 14399
= 288 14400
imp 14401 89
all 14402
imp 14403 89
* 1 14400
+ 14405 18
= 14285 14406
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
imp 14404 14411
imp 14412 89
imp 14398 14413
imp 14383 14414
imp 334 14415
all 14416
all 14417
all 14418
imp 14368 89
imp 14419 14420
imp 14421 89
imp 14422 89
imp 14368 14423
imp 14424 89
imp 14425 89
imp 14353 14426
imp 14427 89
spec 14336 51 1475
+ 51 51
= 14430 14340
spec 14342 51 1475
= 1 14340
= 14340 1
= 1 14430
= 14430 1
+ 51 0
s 14437
= 14438 193
add0 51
law 14440
refl 14438
law 14442
subst 14439 14437 51 14441 14443
addS 51 0
law 14445
subst 14436 14438 232 14444 14446
refl 14430
law 14448
subst 14435 14430 232 14447 14449
= 14340 193
refl 14340
law 14452
subst 14451 11491 51 11506 14453
subst 14434 232 14430 14450 14454
subst 14433 14340 14430 14455 14453
mp 14431 14432 14456
intro 14457
mp 14344 1475 14458
* 232 14340
+ 14460 0
= 14285 14461
spec 14348 232 1475
= 14285 1
+ 51 14430
+ 51 14465
= 1 14461
= 14461 1
+ 14466 0
add0 14466
law 14470
= 14461 11968
= 14460 1
* 14430 14430
= 14474 1
+ 14430 14430
+ 14430 1
= 14477 13200
spec 11366 51 11367
spec 14478 14430 14479
* 51 14430
+ 14481 14481
= 14482 1
+ 14430 14481
= 14484 14477
= 14481 1
+ 11491 11491
= 14487 1
+ 51 11491
= 14489 216
refl 14489
law 14491
subst 14490 11491 51 11506 14492
+ 1 11491
= 14487 14494
refl 14487
law 14496
subst 14495 11491 51 11506 14497
subst 14488 14489 14430 14493 14498
spec 11513 51 11514
subst 14486 14487 14430 14499 14500
refl 14484
law 14502
subst 14485 14481 14430 14501 14503
+ 1 14481
= 14482 14505
refl 14482
law 14507
subst 14506 14481 14430 14501 14508
subst 14483 14484 14476 14504 14509
* 14430 1
+ 55 55
= 14511 14512
spec 9487 51 9488
spec 14513 14430 14514
subst 14475 14482 14476 14510 14515
subst 14475 14476 14466 14480 14516
* 14430 14340
= 14518 14511
refl 14518
law 14520
subst 14519 14340 14430 14455 14521
= 14460 14345
refl 14460
law 14524
subst 14523 232 14430 14450 14525
subst 14473 14518 14474 14522 14526
subst 14473 14474 14466 14517 14527
refl 14461
law 14529
subst 14472 14460 14466 14528 14530
subst 14468 14469 14466 14471 14531
subst 14467 14461 14466 14532 14530
+ 14465 51
= 14534 1
+ 14430 51
+ 51 14536
= 14537 216
spec 14478 51 14479
refl 14537
law 14540
subst 14538 14536 14465 14539 14541
+ 14465 1
+ 51 14477
= 14543 14544
spec 11366 14430 11367
spec 14545 51 14546
subst 14535 14537 14466 14542 14547
s 14465
= 1 14534
+ 14465 0
s 14551
= 14552 193
add0 14465
law 14554
refl 14552
law 14556
subst 14553 14551 14465 14555 14557
addS 14465 0
law 14559
subst 14535 14552 14549 14558 14560
refl 14534
law 14562
subst 14550 14534 14549 14561 14563
= 14285 193
= 14284 1
s 14430
= 1 14536
= 14536 1
+ 14430 0
s 14570
= 14571 193
add0 14430
law 14573
refl 14571
law 14575
subst 14572 14570 14430 14574 14576
addS 14430 0
law 14578
subst 14569 14571 14567 14577 14579
refl 14536
law 14581
subst 14568 14536 14567 14580 14582
= 14284 193
refl 14284
law 14585
subst 14584 232 14430 14450 14586
subst 14566 14567 14536 14583 14587
subst 14566 14536 14465 14539 14588
refl 14285
law 14590
subst 14565 14284 14465 14589 14591
subst 14464 14549 14534 14564 14592
subst 14464 14534 14466 14548 14593
subst 14464 14466 14461 14533 14594
mp 14462 14463 14595
intro 14596
mp 14350 14459 14597
intro 14598
mp 14353 1475 14599
+ 232 51
= 14601 14355
spec 14357 51 1475
= 14601 1
= 1 14355
= 14355 1
= 14355 193
= 14354 1
* 14430 51
= 14609 1
spec 14513 51 14514
subst 14610 14487 14430 14499 14611
= 14354 52
refl 14354
law 14614
subst 14613 232 14430 14450 14615
subst 14608 14609 14430 14612 14616
refl 14355
law 14618
subst 14607 14354 14430 14617 14619
subst 14606 14567 14536 14583 14620
subst 14606 14536 14465 14539 14621
subst 14605 14355 14465 14622 14619
= 14601 11963
refl 14601
law 14625
subst 14624 232 14430 14450 14626
subst 14604 14536 14465 14539 14627
subst 14604 14465 14355 14623 14628
mp 14602 14603 14629
intro 14630
mp 14359 1475 14631
* 51 14355
+ 14633 51
= 14285 14634
spec 14363 51 1475
= 1 14634
= 14634 1
= 14634 11963
= 14633 1
* 51 14465
= 14641 1
+ 11491 14481
= 14643 1
+ 51 14481
= 14645 216
refl 14645
law 14647
subst 14646 14481 14430 14501 14648
= 14643 14505
refl 14643
law 14651
subst 14650 11491 51 11506 14652
subst 14644 14645 14465 14649 14653
spec 11513 14430 11514
subst 14642 14643 14465 14654 14655
= 14633 55
refl 14633
law 14658
subst 14657 14355 14465 14622 14659
subst 14640 14641 14465 14656 14660
refl 14634
law 14662
subst 14639 14633 14465 14661 14663
subst 14638 14534 14466 14548 14664
subst 14637 14634 14466 14665 14663
subst 14464 14466 14634 14666 14594
mp 14635 14636 14667
intro 14668
mp 14365 14632 14669
intro 14670
mp 14368 1475 14671
= 251 249
imp 14673 89
all 14674
imp 14675 89
spec 181 168 1475
= 3583 51
imp 14678 89
all 14679
imp 14680 89
imp 414 3767
imp 14681 14682
spec 3780 51 3782
spec 14683 168 14684
mp 334 14685 1475
mp 8841 14686 8876
mp 14676 14677 14687
intro 14688
dne 14689
intro 14690
intro 14691
intro 14692
gen 14693
gen 14694
gen 14695
mp 14419 1475 14696
mp 14368 14697 14671
intro 14698
mp 14422 14672 14699
intro 14700
mp 14425 14600 14701
intro 14702
mp 14428 14429 14703
intro 14704
mp 14338 14339 14705
intro 14706
mp 353 14283 14707
intro 14708
imp 97 329
spec 175 0 1475
spec 14710 1 14711
mp 97 14712 1889
gen 14713
mp 330 14709 14714
intro 14715
imp 255 14322
all 14717
all 14718
all 14719
imp 14292 89
imp 14720 14721
imp 14722 89
imp 14723 89
imp 14299 14724
imp 14725 89
imp 14726 89
imp 14292 14727
imp 14728 89
imp 14729 89
all 14730
imp 14731 89
spec 323 14285 1475
imp 255 14415
all 14734
all 14735
all 14736
imp 14353 89
imp 14737 14738
imp 14739 89
imp 14740 89
imp 14368 14741
imp 14742 89
imp 14743 89
imp 14353 14744
imp 14745 89
spec 14730 51 1475
= 2 249
imp 14748 89
all 14749
imp 14750 89
= 3583 0
imp 14752 89
all 14753
imp 14754 89
imp 97 3767
imp 14755 14756
spec 3780 0 3782
spec 14757 168 14758
mp 255 14759 1475
spec 97 168 1475
mp 14751 14760 14761
mp 14676 14677 14762
intro 14763
dne 14764
intro 14765
intro 14766
intro 14767
gen 14768
gen 14769
gen 14770
mp 14737 1475 14771
mp 14353 14772 14599
intro 14773
mp 14740 14672 14774
intro 14775
mp 14743 14600 14776
intro 14777
mp 14746 14747 14778
intro 14779
mp 14732 14733 14780
intro 14781
mp 325 14716 14782
intro 14783
spec 7253 1 7254
spec 10962 5 14785
spec 7614 1 7615
mp 108 14787 1475
mp 187 14788 1475
mp 186 14786 14789
mp 204 14790 1475
mp 7235 7236 14791
intro 14792
dne 14793
intro 14794
intro 14795
gen 14796
gen 14797
mp 215 14784 14798
intro 14799
mp 192 13492 1475
= 677 112
imp 14802 89
all 14803
imp 14804 89
spec 14803 1 1475
+ 676 5
= 14807 1
= 1 133
refl 135
law 14810
subst 14809 135 17 1475 14811
subst 1486 17 135 14812 1805
= 14807 128
+ 51 1485
+ 112 193
+ 127 6
= 1 14817
= 14817 1
+ 112 216
+ 127 9483
= 14821 1
+ 51 113
+ 51 1483
= 14824 216
refl 14823
law 14826
subst 14825 113 1485 1810 14827
+ 127 216
+ 51 128
= 14829 14830
spec 9731 51 9732
spec 14831 1 14832
subst 14822 14823 14815 14828 14833
= 14817 128
refl 14816
law 14836
subst 14835 193 216 11982 14837
subst 14819 14820 14815 14834 14838
subst 14818 14816 14815 14839 14837
+ 10124 1
+ 9464 5
= 14842 1
+ 9464 1
= 14844 14830
spec 11366 112 11367
spec 14845 1 14846
subst 14843 14823 14815 14828 14847
= 14807 13
refl 780
law 14850
subst 14849 249 10124 10350 14851
subst 14808 14841 14815 14848 14852
subst 14808 14815 14816 14840 14853
subst 14814 193 5 12731 14854
subst 14808 135 17 14813 14855
mp 10957 14806 14856
intro 14857
mp 14805 1475 14858
intro 14859
gen 14860
mp 196 14801 14861
intro 14862
dne 14863
mp 10960 1475 14864
intro 14865
= 112 113
= 1 10336
refl 11938
law 14869
subst 14868 11938 17 12348 14870
subst 14867 0 1 13499 14871
subst 3149 25 5 1475 14872
mp 37 1475 14873
intro 14874
dne 14875
mp 10960 1475 14876
intro 14877
mp 192 14866 14878
intro 14879
dne 14880
mp 10960 1475 14881
intro 14882
gen 14883
mp 107 1475 14884
intro 14885
dne 14886
intro 14887
intro 14888
gen 14889
gen 14890
mp 211 14800 14891
intro 14892
imp 186 89
= 8 168
imp 14895 89
all 14896
imp 14897 89
imp 14894 14898
all 14899
imp 206 14900
all 14901
imp 97 89
imp 14903 13527
all 14904
ind 206
mp 97 1475 1889
intro 14907
dne 14908
intro 14909
gen 14910
mp 14905 14906 14911
= 25 249
imp 14913 89
all 14914
imp 14915 89
spec 175 1 1475
spec 174 17 14917
imp 13589 494
spec 14919 1 1475
imp 750 5944
spec 175 17 1475
spec 14921 1 14922
mp 121 14923 1475
subst 5864 193 5 12731 14924
mp 10960 1475 14925
intro 14926
mp 457 14920 14927
mp 449 14918 14928
subst 13585 193 5 12731 14929
mp 14916 1475 14930
intro 14931
gen 14932
mp 196 14801 14933
intro 14934
dne 14935
mp 14898 1475 14936
intro 14937
spec 97 6 1475
subst 13510 0 1 13499 14939
mp 14898 1475 14940
intro 14941
mp 192 14938 14942
intro 14943
dne 14944
intro 14945
gen 14946
intro 14947
gen 14948
mp 14902 14912 14949
mp 207 14893 14950
intro 14951
= 193 0
imp 14953 89
= 6 193
imp 14955 89
all 14956
imp 14957 89
imp 14954 14958
imp 198 14959
all 14960
= 0 0
imp 14962 89
= 0 193
imp 14964 89
all 14965
imp 14966 89
imp 14963 14967
ind 198
refl 0
law 14970
mp 14962 1475 14971
intro 14972
dne 14973
intro 14974
mp 14968 14969 14975
= 193 193
spec 14956 1 1475
refl 193
law 14979
mp 14977 14978 14980
intro 14981
intro 14982
intro 14983
gen 14984
mp 14961 14976 14985
mp 199 14952 14986
intro 14987
mp 186 14786 1475
spec 110 1 1475
spec 109 5 14990
subst 1828 5 1 1475 1887
mp 2573 14991 14992
mp 204 14989 14993
mp 7235 7236 14994
intro 14995
intro 14996
gen 14997
gen 14998
mp 190 14988 14999
intro 15000
nz 1
law 15002
+ 5 193
= 15004 11936
+ 1 6
= 15006 11968
= 6 0
imp 15007 15008
+ 1 168
= 15010 13
= 168 5
imp 15011 15012
all 15013
spec 46 193 1475
spec 15014 0 15015
spec 15009 5 15016
+ 17 6
= 15018 1
= 1 11938
refl 11936
law 15021
subst 15020 11936 5 11942 15022
subst 11914 5 11936 15023 1475
+ 17 9483
= 15025 1
+ 17 216
= 15027 11924
spec 9574 51 9575
spec 15028 1 15029
subst 15026 10816 11911 11922 15030
= 15018 25
refl 15004
law 15033
subst 15032 193 216 11982 15034
subst 15019 10815 11911 15031 15035
subst 15019 11911 7 11957 15036
subst 15019 7 11936 15024 15037
mp 15005 15017 15038
mp 14953 15003 15039
mp 89 1475 15040
intro 15041
gen 15042
mp 179 1475 15043
intro 15044
dne 15045
intro 15046
gen 15047
mp 182 15001 15048
intro 15049
spec 13871 1 1475
+ 249 5
= 15052 193
= 1 135
refl 25
law 15055
subst 15054 25 5 1475 15056
subst 1828 5 25 15057 1887
= 15052 1
+ 51 42
s 25
= 1 3618
= 3618 1
+ 42 51
+ 5 112
+ 15065 51
= 15066 1
+ 1 11915
spec 10817 17 10819
+ 1 11933
+ 5 10332
= 15071 8
refl 15070
law 15073
subst 15072 11933 11915 12343 15074
+ 15065 1
= 15076 9572
spec 22 17 9265
spec 15077 51 15078
subst 15067 15070 15068 15075 15079
subst 15067 15068 15060 15069 15080
s 42
= 1 15066
+ 42 0
s 15084
+ 15065 0
s 15086
= 15087 193
add0 42
law 15089
refl 15085
law 15091
subst 15088 15084 42 15090 15092
addS 42 0
law 15094
subst 15067 15085 15082 15093 15095
refl 15064
law 15097
subst 15083 15064 15082 15096 15098
= 3618 193
spec 6988 1 6989
refl 15061
law 15102
subst 15100 25 42 15101 15103
subst 15063 15082 15064 15099 15104
subst 15063 15064 15060 15081 15105
subst 15062 15061 15060 15106 15103
+ 10124 5
= 15108 1
+ 51 135
= 15110 216
refl 11924
law 15112
subst 15111 25 42 15101 15113
= 14841 14823
spec 11366 17 11367
spec 15115 1 15116
subst 15109 11924 15060 15114 15117
= 15052 13
refl 169
law 15120
subst 15119 168 11915 12358 15121
subst 15059 11923 15060 15118 15122
subst 15059 15060 15061 15107 15123
subst 15053 25 5 15058 15124
mp 170 15051 15125
intro 15126
mp 13873 1475 15127
intro 15128
gen 15129
mp 107 1475 15130
intro 15131
dne 15132
intro 15133
gen 15134
gen 15135
mp 176 15050 15136
intro 15137
+ 113 5
= 15139 18
= 10047 113
= 1483 112
imp 15141 15142
= 6660 8
= 6659 5
imp 15144 15145
all 15146
spec 40 113 1475
spec 15147 17 15148
spec 15143 5 15149
+ 1483 17
= 15151 1
+ 1 15065
+ 133 5
= 1 15154
= 15154 1
+ 17 127
+ 15157 5
= 15158 1
+ 5 1485
spec 32 112 9590
+ 17 1483
= 15162 25
refl 9572
law 15164
subst 15163 113 1485 1810 15165
+ 15157 1
+ 17 128
= 15167 15168
spec 9222 112 9223
spec 15169 1 15170
subst 15159 9572 15160 15166 15171
subst 15159 15160 15153 15161 15172
= 15154 13
spec 1808 5 1809
refl 159
law 15176
subst 15174 135 15065 15175 15177
subst 15156 15076 15153 15173 15178
subst 15155 159 15153 15179 15177
+ 1485 5
+ 1597 17
= 15182 1
+ 1 135
+ 5 133
= 15185 8
refl 15184
law 15187
subst 15186 135 15065 15175 15188
+ 1597 1
= 15190 9740
spec 22 112 9265
spec 15191 5 15192
subst 15183 15184 15153 15189 15193
= 15151 42
refl 15139
law 15196
subst 15195 113 1485 1810 15197
subst 15152 15181 15153 15194 15198
subst 15152 15153 159 15180 15199
subst 15152 159 18 1475 15200
mp 15140 15150 15201
mp 114 1482 15202
intro 15203
mp 132 1475 15204
intro 15205
gen 15206
mp 162 1475 15207
intro 15208
dne 15209
intro 15210
gen 15211
gen 15212
gen 15213
mp 167 15138 15214
intro 15215
* 262 112
+ 15217 1
= 15218 146
imp 15219 89
all 15220
imp 15221 89
* 627 127
+ 15223 1
= 15224 15217
imp 15225 89
all 15226
imp 15227 89
+ 9955 9826
+ 15217 15229
= 15230 146
spec 15226 15229 1475
+ 9980 64
+ 15223 15233
= 15234 10473
= 1 9105
refl 590
law 15237
subst 15236 590 127 1475 15238
subst 2849 127 590 15239 2851
* 9105 5
+ 9980 15241
+ 15223 15242
* 9105 1
= 15243 15244
= 1 1483
refl 113
law 15247
subst 15246 113 17 1475 15248
subst 1486 17 113 15249 1805
= 15243 1
+ 9955 10095
+ 9146 15252
+ 64 15253
* 590 113
* 9105 1483
= 1 15256
= 15256 1
+ 5 262
* 15259 1485
+ 17 627
* 15261 1597
= 15262 1
+ 64 9955
+ 9146 10095
+ 15264 15265
+ 9979 9980
* 127 627
+ 9165 15268
+ 15267 15269
= 15270 1
+ 9955 15265
+ 64 15272
+ 9980 15269
+ 9979 15274
= 15275 9998
+ 9980 9192
+ 9165 11351
= 15277 15278
spec 12402 9146 12403
spec 15279 10095 15280
refl 15273
law 15282
subst 15276 15272 15253 15281 15283
+ 15267 1
+ 9979 11351
= 15285 15286
spec 10115 9955 10116
spec 15287 15265 15288
subst 15271 15273 15254 15284 15289
* 5 1485
* 262 1485
+ 15291 15292
* 17 1597
* 627 1597
+ 15294 15295
= 15296 1
+ 15264 15292
+ 15267 15295
= 15299 15285
= 15295 1
+ 9480 15217
+ 9799 15223
= 15303 1
+ 9146 15217
+ 9165 15223
= 15306 9192
spec 9806 112 9807
refl 15305
law 15309
subst 15307 15217 10095 15308 15310
+ 1 15223
= 15303 15312
refl 15302
law 15314
subst 15313 9480 9146 9808 15315
subst 15304 15305 15265 15311 15316
* 627 8
+ 9799 9805
= 15318 15319
* 634 8
* 634 5
+ 15322 12546
= 15321 15323
all 15324
spec 74 262 1475
spec 15325 1 15326
spec 15320 112 15327
subst 15301 15302 15265 15317 15328
refl 15298
law 15330
subst 15300 15292 15265 15329 15331
+ 1 15295
= 15296 15333
= 15294 1
+ 59 9955
+ 69 9980
= 15337 12222
refl 15336
law 15339
subst 15338 59 64 11411 15340
spec 9332 1 9333
spec 72 112 15342
subst 15335 15336 15264 15341 15343
refl 15293
law 15345
subst 15334 15291 15264 15344 15346
subst 15297 15298 15266 15332 15347
* 15261 1
+ 70 9805
= 15349 15350
* 135 1
+ 423 59
= 15352 15353
all 15354
spec 80 5 1475
spec 15355 262 15356
spec 15351 1485 15357
subst 15263 15293 15266 15348 15358
subst 15263 15266 15254 15290 15359
* 15259 113
* 15261 1483
= 15362 15349
refl 15361
law 15364
subst 15363 113 1485 1810 15365
* 1 1483
= 15256 15367
spec 9426 5 9427
refl 15255
law 15370
subst 15368 590 15259 15369 15371
subst 15258 15361 15260 15366 15372
subst 15258 15260 15254 15360 15373
subst 15257 15255 15254 15374 15371
+ 9146 9955
+ 64 15376
+ 10095 15377
+ 9165 9980
+ 9979 15379
+ 15268 15380
= 15381 1
+ 10095 15376
+ 64 15383
+ 15268 15379
+ 9979 15385
= 15386 9998
= 15385 1
+ 10095 9955
+ 9146 15389
+ 15268 9980
+ 9165 15391
= 15392 9192
+ 15268 1
+ 1 15268
= 15394 15395
spec 15 10095 1475
spec 15396 9955 15397
refl 15390
law 15399
subst 15393 15389 15252 15398 15400
+ 15268 9192
+ 9165 15394
= 15402 15403
* 262 634
+ 15405 8
+ 15405 1
+ 5 15407
= 15406 15408
all 15409
spec 34 10095 1475
spec 15410 9146 15411
spec 15404 9955 15412
subst 15388 15390 15253 15401 15413
refl 15384
law 15415
subst 15387 15383 15253 15414 15416
+ 15268 9998
+ 9979 15394
= 15418 15419
spec 15410 64 15411
spec 15420 15376 15421
subst 15382 15384 15254 15417 15422
* 590 1
+ 9955 15424
+ 10095 15425
+ 15268 15242
= 15427 15394
= 15242 1
+ 64 9146
+ 9955 15430
+ 9979 9165
+ 9980 15432
= 15433 1
+ 9955 9146
+ 64 15435
+ 9980 9165
+ 9979 15437
= 15438 9998
spec 12223 9146 12224
refl 15436
law 15441
subst 15439 15435 15376 15440 15442
+ 9980 9998
= 15444 15286
spec 12402 64 12403
spec 15445 9146 15446
subst 15434 15436 15377 15443 15447
= 15242 11351
= 15241 1
* 15259 1
* 15261 5
= 15452 1
+ 59 9480
+ 69 9799
= 15455 1
+ 64 9480
+ 9979 9799
= 15458 9998
refl 15457
law 15460
subst 15459 9480 9146 9808 15461
= 15455 9812
refl 15454
law 15464
subst 15463 59 64 11411 15465
subst 15456 15457 15430 15462 15466
spec 15351 1 15357
subst 15453 15454 15430 15467 15468
= 15241 64
refl 15424
law 15471
subst 15470 590 15259 15369 15472
subst 15450 15451 15430 15469 15473
refl 15425
law 15475
subst 15449 15424 15430 15474 15476
subst 15429 15431 15377 15448 15477
refl 15426
law 15479
subst 15428 15425 15377 15478 15480
+ 1 15242
= 15243 15482
+ 15217 15425
refl 15484
law 15485
subst 15483 15217 10095 15308 15486
subst 15251 15426 15378 15481 15487
subst 15251 15378 15254 15423 15488
subst 15251 15254 15255 15375 15489
subst 15245 113 17 15250 15490
subst 15235 590 127 15240 15491
mp 15231 15232 15492
intro 15493
mp 15228 1475 15494
intro 15495
gen 15496
mp 116 1475 15497
intro 15498
dne 15499
mp 15222 1475 15500
intro 15501
gen 15502
mp 131 1475 15503
intro 15504
dne 15505
intro 15506
intro 15507
gen 15508
gen 15509
gen 15510
gen 15511
mp 158 15216 15512
intro 15513
+ 262 112
+ 15515 1
= 15516 133
imp 15517 89
all 15518
imp 15519 89
+ 627 127
+ 15521 1
= 15522 15515
imp 15523 89
all 15524
imp 15525 89
+ 15515 8
= 15527 133
spec 15524 8 1475
+ 15521 18
= 15530 1485
+ 9105 1
= 15530 15532
= 15530 1
+ 5 2367
+ 1 15535
+ 590 113
+ 9105 1483
= 1 15538
= 15538 1
+ 15259 1485
+ 15261 1597
= 15542 1
+ 1 2367
+ 5 15544
spec 32 2367 9590
+ 262 1485
+ 5 15547
+ 627 1597
+ 17 15549
= 15550 25
= 15549 1
+ 1 15515
+ 5 15521
= 15554 8
spec 9426 112 9427
refl 15553
law 15557
subst 15555 15515 2367 15556 15558
+ 627 8
+ 5 6723
= 15560 15561
+ 634 8
+ 5 6738
= 15563 15564
all 15565
spec 34 262 1475
spec 15566 1 15567
spec 15562 112 15568
subst 15552 15553 15544 15559 15569
refl 15548
law 15571
subst 15551 15547 15544 15570 15572
+ 15261 1
+ 17 6723
= 15574 15575
spec 9222 262 9223
spec 15576 1485 15577
subst 15543 15548 15545 15573 15578
subst 15543 15545 15536 15546 15579
+ 15259 113
+ 15261 1483
= 15582 15574
refl 15581
law 15584
subst 15583 113 1485 1810 15585
+ 1 1483
= 15538 15587
refl 15537
law 15589
subst 15588 590 15259 15369 15590
subst 15540 15581 15541 15586 15591
subst 15540 15541 15536 15580 15592
subst 15539 15537 15536 15593 15590
+ 2367 13
+ 127 627
+ 15596 5978
= 15597 1
+ 1 15259
+ 112 15599
+ 5 15261
+ 127 15601
= 15602 1
+ 112 15259
+ 1 15604
+ 127 15261
+ 5 15606
= 15607 8
+ 127 25
= 15609 15168
spec 9731 5 9732
spec 15610 262 15611
refl 15605
law 15613
subst 15608 15604 15535 15612 15614
spec 9741 15259 9742
subst 15603 15605 15536 15615 15616
+ 262 13
+ 112 15618
+ 627 5978
+ 127 15620
= 15621 128
= 15620 1
+ 1 590
+ 5 9105
= 15625 8
refl 15624
law 15627
subst 15626 590 15259 15369 15628
spec 15562 5 15568
subst 15623 15624 15599 15629 15630
refl 15619
law 15632
subst 15622 15618 15599 15631 15633
+ 15596 1
+ 127 6723
= 15635 15636
+ 590 1
= 15638 9728
all 15639
spec 23 112 1475
spec 15640 262 15641
spec 15637 13 15642
subst 15598 15619 15600 15634 15643
subst 15598 15600 15536 15617 15644
+ 2367 8
+ 15596 18
= 15647 15635
refl 15646
law 15649
subst 15648 8 13 9532 15650
+ 1 18
= 15530 15652
refl 15527
law 15654
subst 15653 15515 2367 15556 15655
subst 15534 15646 15595 15651 15656
subst 15534 15595 15536 15645 15657
subst 15534 15536 15537 15594 15658
subst 15533 113 17 15250 15659
subst 15531 590 127 15240 15660
mp 15528 15529 15661
intro 15662
mp 15526 1475 15663
intro 15664
gen 15665
mp 116 1475 15666
intro 15667
dne 15668
mp 15520 1475 15669
intro 15670
gen 15671
mp 131 1475 15672
intro 15673
dne 15674
intro 15675
intro 15676
gen 15677
gen 15678
gen 15679
gen 15680
mp 145 15514 15681
intro 15682
= 9739 17
spec 13783 8 1475
+ 262 18
= 15686 1
= 15686 13
= 1 6659
subst 15689 1483 112 1475 6799
subst 2854 112 1483 15690 3092
+ 1 1597
+ 6659 5
= 1 15693
= 15693 1
+ 6985 5
= 15696 1
+ 5 1807
spec 32 127 9590
+ 17 590
= 15700 25
spec 9497 1 9498
refl 9740
law 15703
subst 15701 128 1807 15702 15704
+ 6985 1
+ 17 6711
= 15706 15707
spec 9222 127 9223
spec 15708 1 15709
subst 15697 9740 15698 15705 15710
subst 15697 15698 15692 15699 15711
= 15693 13
spec 9497 5 9498
refl 10047
law 15715
subst 15713 1483 1597 15714 15716
subst 15695 15190 15692 15712 15717
subst 15694 10047 15692 15718 15716
+ 127 13
+ 262 5978
= 15721 1
+ 5 6659
= 15723 8
refl 15587
law 15725
subst 15724 1483 1597 15714 15726
all 15562
spec 34 127 1475
spec 15728 1 15729
spec 9730 5 15730
subst 15722 15587 15692 15727 15731
= 15686 6711
refl 9739
law 15734
subst 15733 8 13 9532 15735
subst 15687 15720 15692 15732 15736
subst 15687 15692 10047 15719 15737
subst 15688 1483 112 15691 15738
subst 15687 113 17 15250 15739
mp 15684 15685 15740
intro 15741
mp 13785 1475 15742
intro 15743
gen 15744
mp 116 1475 15745
intro 15746
dne 15747
mp 8785 1475 15748
intro 15749
gen 15750
mp 116 1475 15751
intro 15752
dne 15753
intro 15754
intro 15755
gen 15756
gen 15757
gen 15758
mp 126 15683 15759
intro 15760
= 11936 1
spec 106 0 1475
= 11938 1
subst 15764 5 1 1475 11942
mp 15762 15763 15765
intro 15766
intro 15767
gen 15768
gen 15769
mp 111 15761 15770
intro 15771
= 11963 193
spec 100 51 1475
= 1 6
subst 15775 193 216 11982 14980
subst 11967 216 193 15776 11965
mp 15773 15774 15777
intro 15778
gen 15779
mp 103 15772 15780
intro 15781
spec 95 1 1475
spec 3 1 1475
mp 3 15783 15784
intro 15785
gen 15786
mp 98 15782 15787
intro 15788
= 11968 1
spec 90 0 1475
mp 15790 15791 11972
intro 15792
gen 15793
mp 93 15789 15794
intro 15795
* 69 193
* 5 193
* 17 15798
= 15797 15799
imp 84 15800
all 15801
* 59 0
* 1 0
* 5 15804
= 15803 15805
ind 84
* 69 0
= 15808 1
* 5 0
* 17 0
= 15811 70
= 1 15810
mul0 1
law 15814
refl 15804
law 15816
subst 15813 15804 0 15815 15817
refl 15810
law 15819
subst 15812 0 15804 15818 15820
= 1 15811
mul0 5
law 15823
subst 15822 15810 0 15824 15820
subst 13493 15810 15805 15821 15825
mul0 59
law 15827
subst 15809 0 15805 15826 15828
mp 15806 15807 15829
* 479 6
= 15831 1
+ 82 69
* 479 5
+ 15834 479
= 15835 1
+ 83 69
+ 12653 479
= 15838 1
+ 59 5
* 17 15840
+ 69 17
* 112 15842
= 15843 423
* 17 6
= 1 15845
mulS 5 1
law 15847
refl 15798
law 15849
subst 15846 15798 15840 15848 15850
refl 15841
law 15852
subst 15844 15840 15798 15851 15853
= 1 15843
+ 69 1
* 112 15856
+ 12653 423
= 15857 15858
spec 10183 59 10184
spec 15859 5 15860
subst 15855 15841 15837 15861 15853
subst 15839 15841 15799 15854 15862
= 15835 11716
refl 15833
law 15865
subst 15864 82 83 1475 15866
subst 15836 15837 15799 15863 15867
mulS 69 1
law 15869
subst 15832 15833 15799 15868 15870
intro 15871
gen 15872
mp 15802 15830 15873
gen 15874
gen 15875
mp 87 15796 15876
intro 15877
* 2847 5
= 15879 1
* 1 18
* 5 2847
= 15882 1
+ 11319 64
+ 9955 9979
= 15885 1
+ 70 64
+ 148 9979
+ 148 1
= 15888 15889
spec 66 1 1475
spec 65 5 15891
refl 15887
law 15893
subst 15890 64 59 15892 15894
+ 1 9979
= 15885 15896
spec 65 17 15891
refl 15884
law 15899
subst 15897 11319 70 15898 15900
subst 15886 15887 77 15895 15901
* 5 113
+ 9955 59
= 15903 15904
spec 73 17 9369
spec 15905 5 15906
subst 15883 15884 77 15902 15907
* 2847 1
* 1 2847
= 15909 15910
spec 66 18 1475
spec 15911 1 15912
subst 15880 15881 77 15908 15913
gen 15914
gen 15915
gen 15916
mp 81 15878 15917
intro 15918
* 17 15004
* 17 193
+ 69 15921
= 15920 15922
imp 72 15923
all 15924
* 5 11968
+ 59 15810
= 15926 15927
ind 72
* 17 11936
= 15930 1
= 69 1
+ 59 0
+ 69 0
= 15934 15856
refl 15933
law 15936
subst 15935 0 15810 15825 15937
= 1 15934
add0 59
law 15940
subst 15939 15933 59 15941 15937
subst 15932 15933 15927 15938 15942
= 15930 70
refl 15926
law 15945
subst 15944 11968 1 11972 15946
subst 15931 59 15927 15943 15947
mp 15928 15929 15948
* 112 15018
= 15950 1
* 17 9
* 112 287
= 15953 1
+ 68 17
* 112 18
+ 15956 112
= 15957 1
+ 71 17
+ 479 148
+ 15960 112
= 15961 1
+ 70 17
+ 69 15963
+ 148 112
+ 479 15965
+ 479 1
= 15966 15967
* 112 6
= 1 15969
mulS 17 1
law 15971
refl 15921
law 15973
subst 15970 15921 15963 15972 15974
refl 15964
law 15976
subst 15968 15963 15921 15975 15977
+ 15960 1
+ 479 15889
= 15979 15980
+ 9950 5
+ 15982 1
+ 9950 8
= 15983 15984
all 15985
spec 23 69 1475
spec 15986 70 15987
spec 15981 17 15988
subst 15962 15964 15922 15978 15989
= 15957 1485
refl 15955
law 15992
subst 15991 68 71 1475 15993
subst 15958 15959 15922 15990 15994
mulS 17 8
law 15996
subst 15954 15955 15922 15995 15997
= 15950 423
addS 5 1
law 16000
refl 15920
law 16002
subst 15999 15004 9 16001 16003
subst 15951 15952 15922 15998 16004
intro 16005
gen 16006
mp 15925 15949 16007
gen 16008
gen 16009
mp 75 15919 16010
intro 16011
= 15798 13993
imp 65 16013
all 16014
= 15804 48
ind 65
= 15810 1
* 0 5
= 1 16019
spec 49 1 1475
refl 48
law 16022
subst 16020 48 0 16021 16023
subst 16018 0 48 16024 15815
mp 16016 16017 16025
= 15845 1
= 15842 1
+ 64 5
* 6 17
= 1 16030
spec 62 1 1475
spec 61 5 16032
refl 13993
law 16034
subst 16031 13993 16029 16033 16035
= 15842 42
refl 15840
law 16038
subst 16037 59 64 1475 16039
subst 16028 16029 13993 16036 16040
subst 16027 15840 13993 16041 15848
intro 16042
gen 16043
mp 16015 16026 16044
gen 16045
mp 67 16012 16046
intro 16047
* 6 193
+ 15798 193
= 16049 16050
imp 61 16051
all 16052
+ 15804 0
= 14115 16054
ind 61
= 14119 1
+ 15810 0
= 1 16058
add0 15804
law 16060
refl 16054
law 16062
subst 16059 16054 15804 16061 16063
subst 13493 15804 16054 16064 15818
subst 16057 0 16054 16065 14123
mp 16055 16056 16066
* 168 6
= 16068 1
+ 12187 168
= 16070 1
+ 60 6
+ 69 5
+ 16073 168
= 16074 1
+ 60 5
s 16076
+ 16073 17
s 16078
= 16079 1
+ 15840 1
s 16081
+ 15842 5
s 16083
= 16084 1
+ 15840 193
+ 15842 6
= 16087 15006
refl 16086
law 16089
subst 16088 15840 15798 15851 16090
= 1 16087
addS 15840 1
law 16093
subst 16092 16086 16082 16094 16090
subst 16085 16086 16050 16091 16095
= 16079 193
+ 16073 1
+ 15856 5
= 16098 16099
+ 573 1
+ 15967 5
= 16101 16102
all 16103
spec 29 59 1475
spec 16104 1 16105
spec 16100 5 16106
refl 16077
law 16108
subst 16097 16076 16081 16107 16109
subst 16080 16082 16050 16096 16110
addS 60 5
law 16112
subst 16075 16077 16050 16111 16113
= 16070 15010
subst 16115 58 60 1475 14241
subst 16071 16072 16050 16114 16116
mulS 6 1
law 16118
subst 16069 14239 16050 16117 16119
intro 16120
gen 16121
mp 16053 16067 16122
gen 16123
mp 63 16048 16124
intro 16125
* 51 193
= 16127 193
imp 56 16128
all 16129
* 51 0
= 16131 0
ind 56
mul0 51
law 16134
mp 16132 16133 16135
* 51 6
= 16137 1
+ 55 51
+ 217 51
= 16140 1
+ 55 0
s 16142
+ 217 0
s 16144
= 16145 1
s 55
= 218 193
refl 16147
law 16149
subst 16148 55 1 1475 16150
= 16145 193
add0 55
law 16153
refl 16143
law 16155
subst 16152 16142 55 16154 16156
subst 16146 16147 193 16151 16157
addS 55 0
law 16159
subst 16141 16143 193 16158 16160
mulS 51 1
law 16162
subst 16138 16139 193 16161 16163
intro 16164
gen 16165
mp 16130 16136 16166
mp 57 16126 16167
intro 16168
= 9315 1
+ 15804 1
+ 15810 5
= 16172 1
= 16172 13
refl 16171
law 16175
subst 16174 15804 0 15815 16176
subst 16173 2 1 15784 16177
mulS 1 0
law 16179
subst 16170 16171 1 16178 16180
gen 16181
mp 54 16169 16182
intro 16183
* 0 193
= 16185 0
imp 49 16186
all 16187
* 0 0
= 16189 0
ind 49
mul0 0
law 16192
mp 16190 16191 16193
* 0 6
= 16195 1
+ 48 0
+ 16019 0
= 16198 1
add0 48
law 16200
subst 16199 48 0 1475 16201
mulS 0 1
law 16203
subst 16196 16197 0 16202 16204
intro 16205
gen 16206
mp 16188 16194 16207
mp 50 16184 16208
intro 16209
= 113 25
imp 16211 2633
= 128 8
= 127 5
imp 16213 16214
all 16215
spec 40 17 1475
spec 16216 5 16217
spec 16212 1 16218
= 135 1
= 15065 1
spec 14 5 11964
subst 16221 13 8 16222 1475
subst 16220 42 8 16223 15101
mp 36 16219 16224
intro 16225
gen 16226
gen 16227
gen 16228
mp 47 16210 16229
intro 16230
+ 17 193
= 16232 15004
imp 16233 37
imp 38 16234
all 16235
= 11936 11968
imp 16237 104
ind 38
subst 15764 11968 1 11972 1475
subst 2572 11936 1 16240 15023
intro 16241
mp 16238 16239 16242
= 15061 9
inj 25 8
law 16245
+ 112 6
= 16247 1
subst 16248 15004 9 16001 1475
= 1 16247
addS 17 1
law 16251
refl 16232
law 16253
subst 16250 16232 15061 16252 16254
subst 15063 16232 9 16249 16255
mp 16244 16246 16256
mp 36 1475 16257
intro 16258
intro 16259
gen 16260
mp 16236 16243 16261
gen 16262
gen 16263
mp 41 16231 16264
intro 16265
+ 112 18
= 16267 1
+ 2847 5
= 16269 1
+ 5978 1
+ 17 112
+ 16272 1
= 16273 10025
spec 9222 17 9223
spec 16274 1 16275
= 16269 13
spec 6988 5 6989
refl 19
law 16279
subst 16277 18 5978 16278 16280
subst 16270 16271 31 16276 16281
= 1 16269
+ 2847 1
= 16284 10024
spec 10049 5 10050
spec 16285 1 16286
subst 16283 19 20 16287 16280
subst 16268 19 31 16282 16288
gen 16289
gen 16290
gen 16291
mp 35 16266 16292
intro 16293
+ 17 13
+ 135 17
= 1 16296
spec 10049 1 10050
spec 9221 5 16298
refl 26
law 16300
subst 16297 26 16295 16299 16301
= 16267 113
refl 20
law 16304
subst 16303 8 13 9532 16305
subst 16268 16295 26 16302 16306
subst 16270 20 26 16307 16287
gen 16308
gen 16309
gen 16310
mp 30 16294 16311
intro 16312
+ 18 193
+ 17 15004
= 16314 16315
imp 21 16316
all 16317
+ 8 0
+ 5 11968
= 16319 16320
ind 21
+ 18 0
= 16323 1
= 18 25
= 1 11936
refl 11968
law 16327
subst 16326 11968 1 11972 16328
subst 16325 1 11968 16329 3164
add0 8
law 16331
subst 16324 8 16320 16330 16332
mp 16321 16322 16333
+ 2847 6
= 16335 1
s 19
s 16269
= 16338 1
s 20
s 16267
= 16341 1
+ 17 9
+ 112 287
= 16344 113
= 1 15018
subst 16346 15004 9 16001 15034
refl 16343
law 16348
subst 16345 9 15004 16347 16349
= 1 16344
addS 17 8
law 16352
subst 16351 16343 16340 16353 16349
subst 16342 16343 16315 16350 16354
= 16338 193
refl 16337
law 16357
subst 16356 19 20 1475 16358
subst 16339 16340 16315 16355 16359
addS 18 1
law 16361
subst 16336 16337 16315 16360 16362
intro 16363
gen 16364
mp 16318 16334 16365
gen 16366
gen 16367
mp 24 16313 16368
intro 16369
= 15004 11906
imp 14 16371
all 16372
= 11968 2
ind 14
+ 0 5
= 1 16376
refl 2
law 16378
subst 16377 2 1 15784 16379
subst 15762 1 2 16380 11972
mp 16374 16375 16381
= 287 1
s 13
= 1 11909
spec 11 1 1475
spec 10 5 16386
subst 16385 11906 16384 16387 11984
= 287 193
refl 9
law 16390
subst 16389 8 13 1475 16391
subst 16383 16384 11906 16388 16392
subst 15019 9 11906 16393 16001
intro 16394
gen 16395
mp 16373 16382 16396
gen 16397
mp 16 16370 16398
intro 16399
+ 6 193
s 15004
= 16401 16402
imp 10 16403
all 16404
+ 193 0
= 16406 11969
ind 10
+ 6 0
= 16409 1
subst 14955 1 11968 16329 14980
add0 193
law 16412
subst 16410 193 11969 16411 16413
mp 16407 16408 16414
+ 168 6
= 16416 1
s 7
s 11912
= 16419 1
s 9
s 287
= 16422 193
refl 16421
law 16424
subst 16423 9 15004 16347 16425
= 16419 193
refl 16418
law 16428
subst 16427 7 9 1475 16429
subst 16420 16421 16402 16426 16430
addS 6 1
law 16432
subst 16417 16418 16402 16431 16433
intro 16434
gen 16435
mp 16405 16415 16436
gen 16437
mp 12 16400 16438
intro 16439
+ 0 193
= 16441 193
imp 3 16442
all 16443
+ 0 0
= 16445 0
ind 3
add0 0
law 16448
mp 16446 16447 16449
+ 0 6
= 16451 1
s 2
s 16376
= 16454 193
refl 16453
law 16456
subst 16455 2 1 1475 16457
addS 0 1
law 16459
subst 16452 16453 193 16458 16460
intro 16461
gen 16462
mp 16444 16450 16463
mp 4 16440 16464"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1
    (link Peanis.Theory.pa target part1.rest 2 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 5 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n0))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2))))))))) → (∃ n3 : Nat, ((n1 + n3) = n2))))))) :=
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
