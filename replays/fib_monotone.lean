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
  peanis_table% "v n4
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
v n1
* 10 12
s 13
= 11 14
imp 15 5
all 16
imp 17 5
v n2
* 1 14
+ 20 9
= 19 21
imp 22 5
all 23
imp 24 5
imp 25 5
imp 18 26
imp 27 5
s 10
+ 29 1
* 29 12
s 31
= 30 32
imp 33 5
all 34
imp 35 5
* 1 32
+ 37 10
= 19 38
imp 39 5
all 40
imp 41 5
imp 42 5
imp 36 43
imp 44 5
s 3
s 46
+ 47 1
v n9
= 48 49
imp 50 5
all 51
imp 52 5
s 19
+ 54 1
* 46 0
s 56
= 55 57
imp 58 5
all 59
imp 60 5
v n5
* 1 57
+ 63 19
= 62 64
imp 65 5
all 66
imp 67 5
imp 68 5
imp 61 69
imp 70 5
s 12
+ 72 1
* 47 0
s 74
= 73 75
imp 76 5
all 77
imp 78 5
* 1 75
+ 80 12
= 62 81
imp 82 5
all 83
imp 84 5
imp 85 5
imp 79 86
imp 87 5
+ 19 12
s 89
+ 90 1
s 47
* 92 0
s 93
= 91 94
imp 95 5
all 96
imp 97 5
* 1 94
+ 99 89
= 62 100
imp 101 5
all 102
imp 103 5
imp 104 5
imp 98 105
imp 106 5
imp 88 107
imp 71 108
imp 53 109
all 110
all 111
all 112
s 0
+ 114 1
v n6
s 116
* 117 12
s 118
= 115 119
imp 120 5
all 121
imp 122 5
* 1 119
+ 124 0
= 19 125
imp 126 5
all 127
imp 128 5
imp 129 5
imp 123 130
imp 131 5
imp 132 5
imp 113 133
imp 134 5
imp 135 5
imp 45 136
imp 137 5
imp 138 5
imp 28 139
imp 140 5
imp 141 5
all 142
imp 143 5
imp 144 5
all 145
imp 146 5
v n8
= 48 148
imp 149 5
all 150
imp 151 5
imp 152 109
all 153
all 154
all 155
+ 46 1
s 62
* 158 12
s 159
= 157 160
imp 161 5
all 162
imp 163 5
* 1 160
+ 165 3
= 19 166
imp 167 5
all 168
imp 169 5
imp 170 5
imp 164 171
imp 172 5
imp 173 5
imp 156 174
imp 175 5
imp 176 5
imp 45 177
imp 178 5
imp 179 5
imp 28 180
imp 181 5
imp 182 5
all 183
imp 184 5
imp 185 5
all 186
imp 187 5
+ 19 1
= 189 12
imp 190 5
all 191
imp 192 5
imp 188 193
imp 147 194
imp 8 195
all 196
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
imp 356 89
imp 418 801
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
imp 373 89
imp 456 816
imp 817 89
imp 818 89
imp 373 819
imp 820 89
imp 821 89
imp 356 822
imp 823 89
imp 824 89
all 825
imp 826 89
imp 827 89
all 828
imp 829 89
= 341 17
imp 831 89
all 832
imp 833 89
= 341 5
imp 835 89
all 836
imp 837 89
= 341 69
imp 839 89
all 840
imp 841 89
imp 838 842
imp 834 843
all 844
all 845
* 112 1
= 847 17
imp 848 89
all 849
imp 850 89
= 847 69
imp 852 89
all 853
imp 854 89
imp 851 855
all 856
all 857
all 858
imp 173 108
all 860
all 861
= 25 69
imp 863 89
all 864
imp 865 89
imp 838 866
all 867
all 868
= 8 112
imp 870 89
all 871
imp 872 89
= 59 17
imp 874 89
all 875
imp 876 89
imp 873 877
imp 838 878
all 879
imp 121 89
imp 880 881
imp 882 89
imp 883 89
imp 838 884
imp 885 89
imp 886 89
all 887
imp 888 89
all 889
all 890
imp 838 197
all 892
* 5 5
* 5 894
s 895
= 58 896
imp 897 89
all 898
imp 899 89
imp 838 900
all 901
* 112 17
* 903 59
* 148 70
= 904 905
all 906
all 907
all 908
all 909
= 341 127
imp 911 89
all 912
imp 913 89
= 8 127
imp 915 89
all 916
imp 917 89
= 59 225
imp 919 89
all 920
imp 921 89
imp 918 922
imp 838 923
all 924
= 25 112
imp 926 89
all 927
imp 928 89
* 168 225
s 930
* 931 5
* 246 225
s 933
* 934 1
s 935
= 932 936
imp 937 89
all 938
imp 939 89
imp 940 89
all 941
imp 942 89
imp 219 943
imp 929 944
imp 925 945
imp 914 946
all 947
all 948
all 949
all 950
s 70
* 5 952
+ 953 1
* 17 954
s 955
s 69
* 957 952
= 956 958
all 959
all 960
all 961
= 59 112
imp 963 89
all 964
imp 965 89
imp 204 966
imp 838 967
all 968
= 7 112
imp 970 89
all 971
imp 972 89
* 6 127
s 974
* 975 1
* 308 17
s 977
= 976 978
imp 979 89
all 980
imp 981 89
imp 973 982
all 983
imp 984 89
all 985
imp 986 89
imp 969 987
imp 834 988
all 989
all 990
s 251
+ 903 5
* 992 993
+ 17 994
* 1 993
+ 996 17
* 997 246
+ 998 5
= 995 999
all 1000
all 1001
all 1002
all 1003
* 308 1
= 1005 5
imp 1006 89
all 1007
imp 1008 89
+ 225 5
= 1010 314
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 312 1015
imp 1016 89
imp 1009 1017
imp 321 1018
all 1019
all 1020
all 1021
all 1022
all 1023
= 341 112
imp 1025 89
all 1026
imp 1027 89
= 59 127
imp 1029 89
all 1030
imp 1031 89
imp 873 1032
imp 838 1033
all 1034
= 5 314
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
imp 312 1040
imp 1041 89
= 169 225
imp 1043 89
all 1044
imp 1045 89
* 168 567
s 1047
= 7 1048
imp 1049 89
all 1050
imp 1051 89
* 1 1048
+ 1053 5
= 515 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1052 1059
imp 1060 89
= 112 1054
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1052 1066
imp 1067 89
imp 1061 1068
imp 1046 1069
all 1070
all 1071
imp 1072 89
imp 1042 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 873 1078
imp 1035 1079
imp 1028 1080
all 1081
all 1082
all 1083
all 1084
imp 292 918
all 1086
all 1087
all 1088
all 1089
= 128 5
imp 1091 89
all 1092
imp 1093 89
* 168 127
s 1095
= 7 1096
imp 1097 89
all 1098
imp 1099 89
* 1 1096
+ 1101 5
= 112 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1100 1107
imp 1108 89
imp 1061 1109
imp 1046 1110
all 1111
all 1112
imp 1113 89
all 1114
imp 1115 89
imp 1094 1116
imp 880 1117
imp 838 1118
all 1119
all 1120
all 1121
all 1122
s 231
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
= 169 567
imp 1138 89
all 1139
imp 1140 89
* 168 515
s 1142
= 7 1143
imp 1144 89
all 1145
imp 1146 89
* 1 1143
+ 1148 5
= 655 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1147 1154
imp 1155 89
imp 1156 292
imp 1141 1157
all 1158
all 1159
imp 1160 89
imp 1137 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
all 1169
all 1170
all 1171
all 1172
* 168 655
s 1174
= 7 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 5
= 558 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 1061
imp 1046 1189
all 1190
all 1191
= 169 112
imp 1193 89
all 1194
imp 1195 89
= 225 1102
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1100 1201
imp 1202 89
imp 1203 1061
imp 1196 1204
imp 1192 1205
all 1206
all 1207
all 1208
all 1209
all 1210
all 1211
all 1212
= 375 516
imp 1214 89
all 1215
imp 1216 89
imp 1217 414
all 1218
all 1219
all 1220
* 526 5
s 1222
= 419 1223
imp 1224 89
all 1225
imp 1226 89
* 1 1223
+ 1228 112
= 17 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1227 1234
imp 1235 89
imp 1236 89
imp 1221 1237
imp 1238 89
imp 1239 89
imp 373 1240
imp 1241 89
imp 1242 89
imp 356 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
s 725
= 375 1252
imp 1253 89
all 1254
imp 1255 89
imp 1256 414
all 1257
all 1258
all 1259
+ 112 127
s 1261
+ 1262 1
s 734
* 1264 5
s 1265
= 1263 1266
imp 1267 89
all 1268
imp 1269 89
* 1 1266
+ 1271 1261
= 17 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1270 1277
imp 1278 89
imp 1279 89
imp 1260 1280
imp 1281 89
imp 1282 89
imp 373 1283
imp 1284 89
imp 1285 89
imp 356 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 720 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1251 1300
all 1301
all 1302
imp 1251 89
all 1304
imp 1305 89
all 1306
= 375 515
imp 1308 89
all 1309
imp 1310 89
imp 1311 414
all 1312
all 1313
all 1314
imp 1137 89
imp 1315 1316
imp 1317 89
imp 1318 89
imp 373 1319
imp 1320 89
imp 1321 89
imp 356 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
all 1333
+ 127 112
s 1335
+ 1336 1
= 1337 1266
imp 1338 89
all 1339
imp 1340 89
+ 1271 1335
= 17 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1341 1347
imp 1348 89
imp 1349 89
imp 1260 1350
imp 1351 89
imp 1352 89
imp 373 1353
imp 1354 89
imp 1355 89
imp 356 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 791 1364
imp 693 1365
all 1366
all 1367
all 1368
+ 226 1
= 1370 570
imp 1371 89
all 1372
imp 1373 89
+ 575 225
= 17 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1374 1380
imp 1381 89
imp 1382 89
imp 566 1383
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
= 224 610
imp 1398 89
all 1399
imp 1400 89
+ 615 127
= 17 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 1409 89
imp 607 1410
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
s 599
= 375 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 414
all 1430
all 1431
all 1432
s 608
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
imp 791 108
imp 693 1473
all 1474
all 1475
all 1476
+ 558 515
= 375 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 414
all 1483
all 1484
all 1485
+ 567 127
s 1487
* 1488 5
s 1489
= 419 1490
imp 1491 89
all 1492
imp 1493 89
* 1 1490
+ 1495 112
= 17 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1494 1501
imp 1502 89
imp 1503 89
imp 1486 1504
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
imp 1518 121
all 1519
all 1520
imp 1330 1521
all 1522
all 1523
hyp
v n10
+ 1526 567
= 375 1527
imp 1528 89
all 1529
imp 1530 89
imp 1531 414
all 1532
all 1533
all 1534
+ 515 112
s 1536
* 1537 5
s 1538
= 224 1539
imp 1540 89
all 1541
imp 1542 89
* 1 1539
+ 1544 127
= 17 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1543 1550
imp 1551 89
imp 1552 89
imp 1535 1553
imp 1554 89
imp 1555 89
imp 373 1556
imp 1557 89
imp 1558 89
imp 356 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
v n11
+ 1568 515
= 375 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 414
all 1574
all 1575
all 1576
+ 655 127
s 1578
* 1579 5
s 1580
= 419 1581
imp 1582 89
all 1583
imp 1584 89
* 1 1581
+ 1586 112
= 17 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1585 1592
imp 1593 89
imp 1594 89
imp 1577 1595
imp 1596 89
imp 1597 89
imp 373 1598
imp 1599 89
imp 1600 89
imp 356 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 1094
v n12
+ 1611 515
= 375 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 414
all 1617
all 1618
all 1619
+ 558 127
s 1621
* 1622 5
s 1623
= 419 1624
imp 1625 89
all 1626
imp 1627 89
* 1 1624
+ 1629 112
= 17 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 1628 1635
imp 1636 89
imp 1637 89
imp 1620 1638
imp 1639 89
imp 1640 89
imp 373 1641
imp 1642 89
imp 1643 89
imp 356 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
+ 225 1
= 1653 5
imp 1654 89
all 1655
imp 1656 89
imp 1652 1657
all 1658
= 375 1526
imp 1660 89
all 1661
imp 1662 89
imp 1663 414
all 1664
all 1665
all 1666
* 516 5
s 1668
= 1370 1669
imp 1670 89
all 1671
imp 1672 89
* 1 1669
+ 1674 225
= 17 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
imp 1673 1680
imp 1681 89
imp 1682 89
imp 1667 1683
imp 1684 89
imp 1685 89
imp 373 1686
imp 1687 89
imp 1688 89
imp 356 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
= 375 1568
imp 1698 89
all 1699
imp 1700 89
imp 1701 414
all 1702
all 1703
all 1704
* 725 5
s 1706
= 419 1707
imp 1708 89
all 1709
imp 1710 89
* 1 1707
+ 1712 112
= 17 1713
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 1711 1718
imp 1719 89
imp 1720 89
imp 1705 1721
imp 1722 89
imp 1723 89
imp 373 1724
imp 1725 89
imp 1726 89
imp 356 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
v n13
+ 1736 515
= 375 1737
imp 1738 89
all 1739
imp 1740 89
imp 1741 414
all 1742
all 1743
all 1744
+ 1526 127
s 1746
* 1747 5
s 1748
= 419 1749
imp 1750 89
all 1751
imp 1752 89
* 1 1749
+ 1754 112
= 17 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 1753 1760
imp 1761 89
imp 1762 89
imp 1745 1763
imp 1764 89
imp 1765 89
imp 373 1766
imp 1767 89
imp 1768 89
imp 356 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1777 121
all 1778
all 1779
imp 1735 1780
spec 1523 127 1525
spec 1781 17 1782
mp 1697 1783 1525
spec 1659 1 1784
spec 1610 5 1785
= 375 567
imp 1787 89
all 1788
imp 1789 89
imp 1790 414
all 1791
all 1792
all 1793
* 246 5
s 1795
= 1370 1796
imp 1797 89
all 1798
imp 1799 89
* 1 1796
+ 1801 225
= 17 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1800 1807
imp 1808 89
imp 1809 89
imp 1794 1810
imp 1811 89
imp 1812 89
imp 373 1813
imp 1814 89
imp 1815 89
imp 356 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
= 1 1010
refl 128
law 1826
subst 1825 128 112 1525 1827
subst 1824 112 128 1828 1525
mp 1567 1786 1829
mp 117 1525 1830
intro 1831
gen 1832
mp 131 1525 1833
intro 1834
dne 1835
intro 1836
intro 1837
intro 1838
gen 1839
gen 1840
gen 1841
gen 1842
intro 1843
+ 558 516
= 375 1845
imp 1846 89
all 1847
imp 1848 89
imp 1849 414
all 1850
all 1851
all 1852
+ 567 223
s 1854
* 1855 5
s 1856
= 419 1857
imp 1858 89
all 1859
imp 1860 89
* 1 1857
+ 1862 112
= 17 1863
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 1861 1868
imp 1869 89
imp 1870 89
imp 1853 1871
imp 1872 89
imp 1873 89
imp 373 1874
imp 1875 89
imp 1876 89
imp 356 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 121
all 1886
imp 1520 1887
all 1888
+ 655 0
= 375 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 414
all 1895
all 1896
all 1897
+ 225 0
s 1899
* 1900 5
s 1901
= 419 1902
imp 1903 89
all 1904
imp 1905 89
* 1 1902
+ 1907 112
= 17 1908
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
imp 1906 1913
imp 1914 89
imp 1915 89
imp 1898 1916
imp 1917 89
imp 1918 89
imp 373 1919
imp 1920 89
imp 1921 89
imp 356 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 108
all 1931
ind 1520
= 17 1
imp 1934 121
spec 110 5 1525
spec 1935 1 1936
= 419 570
imp 1938 89
all 1939
imp 1940 89
+ 575 112
= 17 1942
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
imp 1941 1947
imp 1948 89
imp 1949 89
imp 566 1950
imp 1951 89
imp 1952 89
imp 373 1953
imp 1954 89
imp 1955 89
imp 356 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 1934
imp 1397 1965
= 224 1669
imp 1967 89
all 1968
imp 1969 89
+ 1674 127
= 17 1971
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
imp 1970 1976
imp 1977 89
imp 1978 89
imp 1667 1979
imp 1980 89
imp 1981 89
imp 373 1982
imp 1983 89
imp 1984 89
imp 356 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
= 419 1669
imp 1994 89
all 1995
imp 1996 89
+ 1674 112
= 17 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1997 2003
imp 2004 89
imp 2005 89
imp 1667 2006
imp 2007 89
imp 2008 89
imp 373 2009
imp 2010 89
imp 2011 89
imp 356 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 104
imp 1993 2021
all 2022
spec 724 17 1525
spec 2023 5 2024
spec 1966 1 2025
mp 693 2026 1525
= 224 1796
imp 2028 89
all 2029
imp 2030 89
+ 1801 127
= 17 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 2031 2037
imp 2038 89
imp 2039 89
imp 1794 2040
imp 2041 89
imp 2042 89
imp 373 2043
imp 2044 89
imp 2045 89
imp 356 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
+ 17 0
add0 17
law 2056
subst 2054 2055 17 2057 1525
mp 720 2027 2058
mp 104 1937 2059
intro 2060
gen 2061
mp 1932 1933 2062
+ 1526 655
= 375 2064
imp 2065 89
all 2066
imp 2067 89
imp 2068 414
all 2069
all 2070
all 2071
+ 515 225
s 2073
* 2074 5
s 2075
= 419 2076
imp 2077 89
all 2078
imp 2079 89
* 1 2076
+ 2081 112
= 17 2082
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
imp 2080 2087
imp 2088 89
imp 2089 89
imp 2072 2090
imp 2091 89
imp 2092 89
imp 373 2093
imp 2094 89
imp 2095 89
imp 356 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
spec 1333 135 1525
= 128 17
imp 2108 89
all 2109
imp 2110 89
= 1653 17
imp 2112 89
all 2113
imp 2114 89
imp 108 1657
imp 2115 2116
+ 567 1
= 2118 17
imp 2119 89
all 2120
imp 2121 89
= 2118 5
imp 2123 89
all 2124
imp 2125 89
imp 108 2126
imp 2122 2127
all 2128
spec 125 112 1525
spec 2129 1 2130
spec 2117 5 2131
+ 1568 558
= 375 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 414
all 2138
all 2139
all 2140
+ 655 567
s 2142
* 2143 5
s 2144
= 419 2145
imp 2146 89
all 2147
imp 2148 89
* 1 2145
+ 2150 112
= 17 2151
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 2149 2156
imp 2157 89
imp 2158 89
imp 2141 2159
imp 2160 89
imp 2161 89
imp 373 2162
imp 2163 89
imp 2164 89
imp 356 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 1657
spec 2174 1 1525
mp 2104 2175 1525
mp 1094 2132 2176
s 2064
= 375 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 414
all 2183
all 2184
all 2185
s 2074
* 2187 5
s 2188
= 224 2189
imp 2190 89
all 2191
imp 2192 89
* 1 2189
+ 2194 127
= 17 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2193 2200
imp 2201 89
imp 2202 89
imp 2186 2203
imp 2204 89
imp 2205 89
imp 373 2206
imp 2207 89
imp 2208 89
imp 356 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
= 224 2145
imp 2218 89
all 2219
imp 2220 89
+ 2150 127
= 17 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 2221 2227
imp 2228 89
imp 2229 89
imp 2141 2230
imp 2231 89
imp 2232 89
imp 373 2233
imp 2234 89
imp 2235 89
imp 356 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
s 2133
= 375 2245
imp 2246 89
all 2247
imp 2248 89
imp 2249 414
all 2250
all 2251
all 2252
s 2143
* 2254 5
s 2255
= 419 2256
imp 2257 89
all 2258
imp 2259 89
* 1 2256
+ 2261 112
= 17 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2260 2267
imp 2268 89
imp 2269 89
imp 2253 2270
imp 2271 89
imp 2272 89
imp 373 2273
imp 2274 89
imp 2275 89
imp 356 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 108
imp 2244 2285
+ 1611 1526
= 375 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 414
all 2292
all 2293
all 2294
s 1478
* 2296 5
s 2297
= 224 2298
imp 2299 89
all 2300
imp 2301 89
* 1 2298
+ 2303 127
= 17 2304
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 2302 2309
imp 2310 89
imp 2311 89
imp 2295 2312
imp 2313 89
imp 2314 89
imp 373 2315
imp 2316 89
imp 2317 89
imp 356 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
s 2287
= 375 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 414
all 2332
all 2333
all 2334
s 2296
* 2336 5
s 2337
= 419 2338
imp 2339 89
all 2340
imp 2341 89
* 1 2338
+ 2343 112
= 17 2344
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
imp 2342 2349
imp 2350 89
imp 2351 89
imp 2335 2352
imp 2353 89
imp 2354 89
imp 373 2355
imp 2356 89
imp 2357 89
imp 356 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 108
imp 2326 2367
all 2368
spec 1476 133 1525
spec 2369 1 2370
spec 2286 5 2371
mp 2104 2372 1525
+ 127 168
s 133
+ 225 246
= 2376 1
+ 17 127
+ 51 2378
+ 225 112
s 2380
= 1 2381
= 2381 1
+ 2378 51
+ 112 225
+ 2385 51
= 2386 1
+ 51 127
+ 17 2388
+ 112 341
+ 51 113
= 2390 2391
+ 127 8
+ 5 128
= 2393 2394
all 2395
spec 34 17 1525
spec 2396 51 2397
spec 2392 127 2398
+ 127 51
+ 17 2400
+ 225 51
+ 112 2402
= 2403 113
+ 1 225
= 1653 2405
spec 15 127 1525
spec 2406 51 2407
refl 2401
law 2409
subst 2404 2400 2388 2408 2410
+ 2385 1
+ 112 1653
= 2412 2413
+ 127 5
+ 2415 1
= 2416 2393
all 2417
spec 23 17 1525
spec 2418 127 2419
spec 2414 51 2420
subst 2387 2401 2389 2411 2421
subst 2387 2389 2379 2399 2422
s 2378
= 1 2386
+ 2378 0
s 2426
+ 2385 0
s 2428
= 2429 193
add0 2378
law 2431
refl 2427
law 2433
subst 2430 2426 2378 2432 2434
addS 2378 0
law 2436
subst 2387 2427 2424 2435 2437
refl 2384
law 2439
subst 2425 2384 2424 2438 2440
= 2381 193
spec 2406 17 2407
refl 2375
law 2444
subst 2442 133 2378 2443 2445
subst 2383 2424 2384 2441 2446
subst 2383 2384 2379 2423 2447
subst 2382 2375 2379 2448 2445
+ 51 17
+ 127 2450
+ 51 112
+ 225 2452
= 2453 1
+ 51 133
+ 51 2380
= 2456 341
refl 2455
law 2458
subst 2457 133 2378 2443 2459
+ 225 341
+ 51 1653
= 2461 2462
+ 567 8
+ 5 2118
= 2464 2465
all 2466
spec 34 127 1525
spec 2467 51 2468
spec 2463 17 2469
subst 2454 2455 2379 2460 2470
= 2376 1653
= 246 1
+ 17 51
+ 1 112
= 113 2475
spec 15 17 1525
spec 2476 51 2477
+ 112 51
= 1 2479
= 2479 1
s 2055
+ 112 0
s 2483
= 2484 193
refl 2482
law 2486
subst 2485 2055 17 2057 2487
addS 17 0
law 2489
subst 2481 2482 168 2488 2490
refl 2474
law 2492
subst 2480 2474 168 2491 2493
subst 2473 2474 2450 2478 2494
refl 2374
law 2496
subst 2472 168 2450 2495 2497
subst 2377 2451 2379 2471 2498
subst 2377 2379 2375 2449 2499
subst 1824 2374 2375 2500 1525
mp 2217 2373 2501
mp 204 2177 2502
mp 2111 1525 2503
intro 2504
gen 2505
mp 2106 2107 2506
intro 2507
dne 2508
intro 2509
gen 2510
intro 2511
gen 2512
mp 1889 2063 2513
intro 2514
gen 2515
gen 2516
mp 1524 1844 2517
intro 2518
= 17 0
imp 2520 89
= 112 193
imp 2522 89
all 2523
spec 198 17 1525
mp 2521 2525 1525
spec 1333 1 1525
spec 130 1 1525
= 2415 1
= 1 112
= 1370 529
imp 2531 89
all 2532
imp 2533 89
+ 534 225
= 17 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2534 2540
imp 2541 89
imp 2542 89
imp 525 2543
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
+ 568 1
= 2558 1223
imp 2559 89
all 2560
imp 2561 89
+ 1228 567
= 17 2563
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
imp 2562 2568
imp 2569 89
imp 2570 89
imp 1221 2571
imp 2572 89
imp 2573 89
imp 373 2574
imp 2575 89
imp 2576 89
imp 356 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
+ 516 1
= 2586 736
imp 2587 89
all 2588
imp 2589 89
+ 741 515
= 17 2591
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 2590 2596
imp 2597 89
imp 2598 89
imp 733 2599
imp 2600 89
imp 2601 89
imp 373 2602
imp 2603 89
imp 2604 89
imp 356 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
= 419 1266
imp 2614 89
all 2615
imp 2616 89
+ 1271 112
= 17 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2617 2623
imp 2624 89
imp 2625 89
imp 1260 2626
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
+ 5 127
= 1 2641
imp 2640 2642
imp 2613 2643
imp 693 2644
s 1526
= 375 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 414
all 2651
all 2652
all 2653
* 517 5
s 2655
= 224 2656
imp 2657 89
all 2658
imp 2659 89
* 1 2656
+ 2661 127
= 17 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2660 2667
imp 2668 89
imp 2669 89
imp 2654 2670
imp 2671 89
imp 2672 89
imp 373 2673
imp 2674 89
imp 2675 89
imp 356 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
s 2646
= 375 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 414
all 2690
all 2691
all 2692
s 517
* 2694 5
s 2695
= 419 2696
imp 2697 89
all 2698
imp 2699 89
* 1 2696
+ 2701 112
= 17 2702
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2700 2707
imp 2708 89
imp 2709 89
imp 2693 2710
imp 2711 89
imp 2712 89
imp 373 2713
imp 2714 89
imp 2715 89
imp 356 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 1465
imp 2684 2725
imp 1697 2726
all 2727
all 2728
spec 1471 5 1525
spec 2729 1 2730
spec 1469 112 2731
spec 2645 17 2732
mp 1330 2733 1525
= 2586 1796
imp 2735 89
all 2736
imp 2737 89
+ 1801 515
= 17 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 2738 2744
imp 2745 89
imp 2746 89
imp 1794 2747
imp 2748 89
imp 2749 89
imp 373 2750
imp 2751 89
imp 2752 89
imp 356 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
subst 2761 127 6 1525 1525
mp 2585 2734 2762
= 2558 1796
imp 2764 89
all 2765
imp 2766 89
+ 1801 567
= 17 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2767 2773
imp 2774 89
imp 2775 89
imp 1794 2776
imp 2777 89
imp 2778 89
imp 373 2779
imp 2780 89
imp 2781 89
imp 356 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
s 6
= 226 193
refl 223
law 2793
subst 2792 127 6 1525 2794
subst 2790 223 2791 2795 1525
mp 2557 2763 2796
refl 17
law 2798
subst 2530 17 2475 2797 2799
+ 1 127
= 128 2801
spec 15 112 1525
spec 2802 1 2803
subst 2529 2475 17 2800 2804
mp 114 2528 2805
intro 2806
mp 132 1525 2807
intro 2808
gen 2809
mp 1332 2527 2810
intro 2811
dne 2812
mp 117 1525 2813
intro 2814
gen 2815
mp 2524 2526 2816
intro 2817
dne 2818
mp 108 1525 2819
intro 2820
= 1 17
= 224 343
imp 2823 89
all 2824
imp 2825 89
+ 348 127
= 17 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2826 2832
imp 2833 89
imp 2834 89
imp 418 2835
imp 2836 89
imp 2837 89
imp 373 2838
imp 2839 89
imp 2840 89
imp 356 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
spec 447 5 1525
subst 1824 17 0 1525 1525
mp 2849 2850 2851
refl 5
law 2853
subst 2822 5 0 2852 2854
spec 97 1 1525
subst 204 0 5 2855 2856
mp 108 1525 2857
intro 2858
mp 2521 2821 2859
intro 2860
dne 2861
intro 2862
intro 2863
gen 2864
gen 2865
gen 2866
mp 1477 2519 2867
intro 2868
+ 225 127
s 2870
+ 2871 1
= 2872 1436
imp 2873 89
all 2874
imp 2875 89
+ 1441 2870
= 17 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2876 2882
imp 2883 89
imp 2884 89
imp 1433 2885
imp 2886 89
imp 2887 89
imp 373 2888
imp 2889 89
imp 2890 89
imp 356 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
= 224 2696
imp 2900 89
all 2901
imp 2902 89
+ 2701 127
= 17 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2903 2909
imp 2910 89
imp 2911 89
imp 2693 2912
imp 2913 89
imp 2914 89
imp 373 2915
imp 2916 89
imp 2917 89
imp 356 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2724 104
imp 2926 2927
s 1568
s 2929
= 375 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 414
all 2935
all 2936
all 2937
s 1252
* 2939 5
s 2940
= 224 2941
imp 2942 89
all 2943
imp 2944 89
* 1 2941
+ 2946 127
= 17 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
imp 2945 2952
imp 2953 89
imp 2954 89
imp 2938 2955
imp 2956 89
imp 2957 89
imp 373 2958
imp 2959 89
imp 2960 89
imp 356 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
= 419 2941
imp 2970 89
all 2971
imp 2972 89
+ 2946 112
= 17 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 2973 2979
imp 2980 89
imp 2981 89
imp 2938 2982
imp 2983 89
imp 2984 89
imp 373 2985
imp 2986 89
imp 2987 89
imp 356 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 104
imp 2969 2997
all 2998
spec 724 374 1525
spec 2999 1 3000
spec 2928 18 3001
mp 1464 3002 1525
= 2558 1669
imp 3004 89
all 3005
imp 3006 89
+ 1674 567
= 17 3008
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 3007 3013
imp 3014 89
imp 3015 89
imp 1667 3016
imp 3017 89
imp 3018 89
imp 373 3019
imp 3020 89
imp 3021 89
imp 356 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
= 419 2656
imp 3031 89
all 3032
imp 3033 89
+ 2661 112
= 17 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3034 3040
imp 3041 89
imp 3042 89
imp 2654 3043
imp 3044 89
imp 3045 89
imp 373 3046
imp 3047 89
imp 3048 89
imp 356 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
+ 567 112
s 3058
+ 3059 1
= 3060 2696
imp 3061 89
all 3062
imp 3063 89
+ 2701 3058
= 17 3065
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
imp 3064 3070
imp 3071 89
imp 3072 89
imp 2693 3073
imp 3074 89
imp 3075 89
imp 373 3076
imp 3077 89
imp 3078 89
imp 356 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3057 3087
imp 3030 3088
= 224 1707
imp 3090 89
all 3091
imp 3092 89
+ 1712 127
= 17 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 3093 3099
imp 3100 89
imp 3101 89
imp 1705 3102
imp 3103 89
imp 3104 89
imp 373 3105
imp 3106 89
imp 3107 89
imp 356 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
= 375 2929
imp 3117 89
all 3118
imp 3119 89
imp 3120 414
all 3121
all 3122
all 3123
* 1252 5
s 3125
= 419 3126
imp 3127 89
all 3128
imp 3129 89
* 1 3126
+ 3131 112
= 17 3132
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
imp 3130 3137
imp 3138 89
imp 3139 89
imp 3124 3140
imp 3141 89
imp 3142 89
imp 373 3143
imp 3144 89
imp 3145 89
imp 356 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
= 1337 2941
imp 3155 89
all 3156
imp 3157 89
+ 2946 1335
= 17 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3158 3164
imp 3165 89
imp 3166 89
imp 2938 3167
imp 3168 89
imp 3169 89
imp 373 3170
imp 3171 89
imp 3172 89
imp 356 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3154 3181
imp 3116 3182
all 3183
spec 1368 112 1525
spec 3184 17 3185
spec 3089 5 3186
mp 1397 3187 1525
mp 1424 3188 1525
mp 2899 3003 3189
intro 3190
intro 3191
intro 3192
gen 3193
gen 3194
gen 3195
gen 3196
mp 1472 2869 3197
intro 3198
= 1263 1436
imp 3200 89
all 3201
imp 3202 89
+ 1441 1261
= 17 3204
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 3203 3209
imp 3210 89
imp 3211 89
imp 1433 3212
imp 3213 89
imp 3214 89
imp 373 3215
imp 3216 89
imp 3217 89
imp 356 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
imp 1964 3227
imp 3228 89
imp 3229 89
all 3230
= 1263 2696
imp 3232 89
all 3233
imp 3234 89
+ 2701 1261
= 17 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3235 3241
imp 3242 89
imp 3243 89
imp 2693 3244
imp 3245 89
imp 3246 89
imp 373 3247
imp 3248 89
imp 3249 89
imp 356 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
imp 2020 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 638 3264
spec 1302 17 1525
spec 3265 1 3266
mp 791 3267 1525
s 2385
+ 3269 1
= 3270 2696
imp 3271 89
all 3272
imp 3273 89
+ 2701 2385
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3274 3280
imp 3281 89
imp 3282 89
imp 2693 3283
imp 3284 89
imp 3285 89
imp 373 3286
imp 3287 89
imp 3288 89
imp 356 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 1735 104
imp 3116 3298
all 3299
spec 724 112 1525
spec 3300 1 3301
spec 2022 17 3302
mp 1964 1525 1525
intro 3304
intro 3305
mp 3228 1525 3306
intro 3307
dne 3308
mp 1964 3303 3309
mp 1397 3310 1525
mp 3226 1525 1525
intro 3312
intro 3313
mp 3228 1525 3314
intro 3315
dne 3316
subst 3297 1 17 3311 3317
mp 2899 1525 3318
intro 3319
gen 3320
mp 3231 3268 3321
intro 3322
dne 3323
intro 3324
intro 3325
gen 3326
gen 3327
gen 3328
mp 1369 3199 3329
intro 3330
imp 1333 1306
all 3332
imp 446 89
all 3334
imp 3335 89
ind 1333
spec 3334 0 1525
mp 815 3338 1525
intro 3339
mp 3336 3337 3340
spec 1306 1 1525
intro 3342
gen 3343
mp 3333 3341 3344
mp 1334 3331 3345
intro 3346
imp 557 89
all 3348
imp 3349 89
imp 1306 3350
all 3351
imp 483 89
all 3353
imp 3354 89
ind 1306
spec 3353 51 1525
mp 830 3357 1525
intro 3358
mp 3355 3356 3359
imp 2640 89
all 3361
imp 3362 89
imp 3231 89
imp 791 3364
spec 1302 5 1525
spec 3365 1 3366
mp 1251 3367 1525
imp 1464 89
all 3369
imp 3370 89
spec 3369 13 1525
mp 1294 1525 1525
intro 3373
intro 3374
mp 1296 1525 3375
intro 3376
dne 3377
mp 1294 3372 3378
intro 3379
mp 3371 1525 3380
intro 3381
gen 3382
mp 1299 3368 3383
intro 3384
dne 3385
mp 3363 1525 3386
intro 3387
gen 3388
mp 1305 1525 3389
intro 3390
dne 3391
intro 3392
gen 3393
mp 3352 3360 3394
mp 1307 3347 3395
intro 3396
= 3270 1436
imp 3398 89
all 3399
imp 3400 89
+ 1441 2385
= 17 3402
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
imp 3401 3407
imp 3408 89
imp 3409 89
imp 1433 3410
imp 3411 89
imp 3412 89
imp 373 3413
imp 3414 89
imp 3415 89
imp 356 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 1964 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
+ 112 567
s 3431
+ 3432 1
= 3433 2696
imp 3434 89
all 3435
imp 3436 89
+ 2701 3431
= 17 3438
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 3437 3443
imp 3444 89
imp 3445 89
imp 2693 3446
imp 3447 89
imp 3448 89
imp 373 3449
imp 3450 89
imp 3451 89
imp 356 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 2020 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
* 226 17
s 3467
= 7 3468
imp 3469 89
all 3470
imp 3471 89
* 1 3468
+ 3473 5
= 112 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3472 3479
imp 3480 89
imp 3481 89
all 3482
= 225 285
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 283 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
all 3493
spec 513 5 1525
spec 3494 1 3495
spec 511 112 3496
+ 112 515
s 3498
+ 3499 1
= 3500 2941
imp 3501 89
all 3502
imp 3503 89
+ 2946 3498
= 17 3505
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
imp 3504 3510
imp 3511 89
imp 3512 89
imp 2938 3513
imp 3514 89
imp 3515 89
imp 373 3516
imp 3517 89
imp 3518 89
imp 356 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 1735 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
spec 3531 1 1525
= 127 349
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 347 3539
imp 3540 89
= 127 366
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 364 3546
imp 3547 89
= 515 314
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 312 3553
imp 3554 89
= 515 387
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 385 3560
imp 3561 89
= 515 405
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
imp 403 3567
imp 3568 89
imp 3562 3569
imp 3555 3570
imp 562 3571
all 3572
all 3573
all 3574
= 169 570
imp 3576 89
all 3577
imp 3578 89
+ 575 17
= 127 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3579 3585
imp 3586 89
imp 3587 89
imp 3575 3588
imp 3589 89
imp 3590 89
imp 3548 3591
imp 3592 89
imp 3593 89
imp 3541 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
spec 2018 17 1525
* 51 17
s 3601
= 341 3602
imp 3603 89
all 3604
imp 3605 89
* 1 3602
+ 3607 0
= 112 3608
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
imp 3606 3613
imp 3614 89
* 357 17
s 3616
= 358 3617
imp 3618 89
all 3619
imp 3620 89
* 1 3617
+ 3622 51
= 112 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3621 3628
imp 3629 89
= 169 934
imp 3631 89
all 3632
imp 3633 89
* 1 934
+ 3635 17
= 567 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3634 3641
imp 3642 89
* 374 225
s 3644
= 7 3645
imp 3646 89
all 3647
imp 3648 89
* 1 3645
+ 3650 5
= 567 3651
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 3649 3656
imp 3657 89
* 397 225
s 3659
= 396 3660
imp 3661 89
all 3662
imp 3663 89
* 1 3660
+ 3665 18
= 567 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3664 3671
imp 3672 89
imp 3658 3673
imp 3643 3674
imp 659 3675
all 3676
all 3677
all 3678
imp 3679 3482
imp 3680 89
imp 3681 89
imp 3630 3682
imp 3683 89
imp 3684 89
imp 3615 3685
imp 3686 89
spec 3597 5 1525
mp 3615 1525 1525
mp 3630 1525 1525
+ 526 1
= 3691 599
imp 3692 89
all 3693
imp 3694 89
* 223 567
s 3696
= 419 3697
imp 3698 89
all 3699
imp 3700 89
* 1 3697
+ 3702 112
= 515 3703
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 3701 3708
imp 3709 89
* 526 567
s 3711
= 7 3712
imp 3713 89
all 3714
imp 3715 89
* 1 3712
+ 3717 5
= 515 3718
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 3716 3723
imp 3724 89
s 135
+ 3726 1
* 527 567
s 3728
= 3727 3729
imp 3730 89
all 3731
imp 3732 89
* 1 3729
+ 3734 135
= 515 3735
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
imp 3733 3740
imp 3741 89
imp 3725 3742
imp 3710 3743
imp 3695 3744
+ 734 1
= 3746 2646
imp 3747 89
all 3748
imp 3749 89
* 226 515
s 3751
= 169 3752
imp 3753 89
all 3754
imp 3755 89
* 1 3752
+ 3757 17
= 655 3758
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
imp 3756 3763
imp 3764 89
* 734 515
s 3766
= 7 3767
imp 3768 89
all 3769
imp 3770 89
* 1 3767
+ 3772 5
= 655 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3771 3778
imp 3779 89
* 1264 515
s 3781
= 396 3782
imp 3783 89
all 3784
imp 3785 89
* 1 3782
+ 3787 18
= 655 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3786 3793
imp 3794 89
imp 3780 3795
imp 3765 3796
imp 3750 3797
all 3798
* 246 655
s 3800
= 169 3801
imp 3802 89
all 3803
imp 3804 89
* 1 3801
+ 3806 17
= 558 3807
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
imp 3805 3812
imp 3813 89
* 374 655
s 3815
= 7 3816
imp 3817 89
all 3818
imp 3819 89
* 1 3816
+ 3821 5
= 558 3822
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 3820 3827
imp 3828 89
* 397 655
s 3830
= 396 3831
imp 3832 89
all 3833
imp 3834 89
* 1 3831
+ 3836 18
= 558 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 3835 3842
imp 3843 89
imp 3829 3844
imp 3814 3845
imp 3120 3846
all 3847
all 3848
spec 3849 17 1525
spec 3799 5 3850
spec 3745 1 3851
+ 655 1
= 3853 725
imp 3854 89
all 3855
imp 3856 89
= 3691 558
imp 3858 89
all 3859
imp 3860 89
+ 558 1
= 3862 5
imp 3863 89
all 3864
imp 3865 89
= 3691 5
imp 3867 89
all 3868
imp 3869 89
imp 3866 3870
imp 3861 3871
= 3746 17
imp 3873 89
all 3874
imp 3875 89
= 3746 5
imp 3877 89
all 3878
imp 3879 89
imp 108 3880
imp 3876 3881
all 3882
s 168
spec 125 3884 1525
spec 3883 515 3885
spec 3872 516 3886
mp 659 3887 1525
spec 102 515 1525
mp 3857 3888 3889
mp 729 3852 3890
mp 3643 3891 1525
mp 3658 3892 1525
intro 3893
intro 3894
intro 3895
gen 3896
gen 3897
gen 3898
mp 3679 1525 3899
mp 3481 3900 1525
intro 3901
mp 3681 3690 3902
intro 3903
mp 3684 3689 3904
intro 3905
mp 3687 3688 3906
intro 3907
mp 3599 3600 3908
intro 3909
mp 2020 1525 3910
= 169 1425
imp 3912 89
all 3913
imp 3914 89
imp 1061 292
imp 3915 3916
all 3917
all 3918
imp 3919 89
imp 3445 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
= 169 2685
imp 3928 89
all 3929
imp 3930 89
imp 3931 1157
all 3932
all 3933
imp 3934 89
imp 2981 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 1188 292
imp 1141 3944
all 3945
all 3946
imp 3947 89
imp 1137 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
all 3956
= 1526 1149
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 1147 3962
imp 3963 89
imp 3964 292
imp 1141 3965
all 3966
all 3967
imp 3968 89
imp 1137 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
all 3977
all 3978
spec 1172 17 1525
spec 3979 5 3980
spec 3957 526 3981
spec 3943 2475 3982
+ 127 515
s 3984
+ 3985 1
= 3986 2941
imp 3987 89
all 3988
imp 3989 89
+ 2946 3984
= 17 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 3990 3996
imp 3997 89
imp 3998 89
imp 2938 3999
imp 4000 89
imp 4001 89
imp 373 4002
imp 4003 89
imp 4004 89
imp 356 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
s 1611
s 4014
= 375 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 414
all 4020
all 4021
all 4022
+ 225 655
s 4024
+ 4025 1
s 1425
* 4027 5
s 4028
= 4026 4029
imp 4030 89
all 4031
imp 4032 89
* 1 4029
+ 4034 4024
= 17 4035
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 4033 4040
imp 4041 89
imp 4042 89
imp 4023 4043
imp 4044 89
imp 4045 89
imp 373 4046
imp 4047 89
imp 4048 89
imp 356 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
= 112 349
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 347 4062
imp 4063 89
= 112 366
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 364 4069
imp 4070 89
= 567 314
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 312 4076
imp 4077 89
= 567 387
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
imp 385 4083
imp 4084 89
= 567 405
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
imp 403 4090
imp 4091 89
imp 4085 4092
imp 4078 4093
imp 2934 4094
all 4095
all 4096
all 4097
= 112 3991
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 3990 4103
imp 4104 89
imp 4105 89
imp 4098 4106
imp 4107 89
imp 4108 89
imp 4071 4109
imp 4110 89
imp 4111 89
imp 4064 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
spec 4055 5 1525
spec 4115 1 1525
* 51 127
s 4120
= 341 4121
imp 4122 89
all 4123
imp 4124 89
* 1 4121
+ 4126 0
= 225 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 4125 4132
imp 4133 89
= 341 517
imp 4135 89
all 4136
imp 4137 89
= 341 1252
imp 4139 89
all 4140
imp 4141 89
* 51 225
s 4143
= 7 4144
imp 4145 89
all 4146
imp 4147 89
* 1 4144
+ 4149 5
= 567 4150
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 4148 4155
imp 4156 89
= 7 3602
imp 4158 89
all 4159
imp 4160 89
+ 3607 5
= 112 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 4161 4167
imp 4168 89
imp 4157 4169
imp 4142 4170
spec 3918 0 1525
spec 4171 0 4172
spec 490 568 1525
mp 4138 4173 4174
mp 4134 4175 1525
mp 356 1525 4176
* 357 127
s 4178
= 358 4179
imp 4180 89
all 4181
imp 4182 89
* 1 4179
+ 4184 51
= 225 4185
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
imp 4183 4190
imp 4191 89
= 358 517
imp 4193 89
all 4194
imp 4195 89
= 358 1252
imp 4197 89
all 4198
imp 4199 89
* 357 225
s 4201
= 7 4202
imp 4203 89
all 4204
imp 4205 89
* 1 4202
+ 4207 5
= 567 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 4206 4213
imp 4214 89
= 7 3617
imp 4216 89
all 4217
imp 4218 89
+ 3622 5
= 112 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 4219 4225
imp 4226 89
imp 4215 4227
imp 4200 4228
spec 3918 51 1525
spec 4229 51 4230
= 341 516
imp 4232 89
all 4233
imp 4234 89
= 358 6
imp 4236 89
all 4237
imp 4238 89
imp 838 4239
spec 175 51 1525
spec 4240 568 4241
spec 490 567 1525
mp 4235 4242 4243
mp 4196 4231 4244
mp 4192 4245 1525
mp 373 1525 4246
= 17 558
imp 4248 89
* 397 515
s 4250
= 396 4251
imp 4252 89
all 4253
imp 4254 89
* 1 4251
+ 4256 18
= 655 4257
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
imp 4255 4262
imp 4263 89
+ 397 1
= 4265 2685
imp 4266 89
all 4267
imp 4268 89
+ 527 1
= 4270 2930
imp 4271 89
all 4272
imp 4273 89
* 527 655
s 4275
= 7 4276
imp 4277 89
all 4278
imp 4279 89
* 1 4276
+ 4281 5
= 558 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4280 4287
imp 4288 89
* 527 225
s 4290
= 7 4291
imp 4292 89
all 4293
imp 4294 89
* 1 4291
+ 4296 5
= 567 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 4295 4302
imp 4303 89
imp 4289 4304
imp 4274 4305
= 169 4015
imp 4307 89
all 4308
imp 4309 89
* 168 558
s 4311
= 7 4312
imp 4313 89
all 4314
imp 4315 89
* 1 4312
+ 4317 5
= 1526 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4316 4323
imp 4324 89
imp 4325 1061
imp 4310 4326
all 4327
spec 4328 3884 1525
spec 4306 8 4329
= 4270 6
imp 4331 89
all 4332
imp 4333 89
imp 3870 4334
spec 175 3884 1525
spec 4335 599 4336
mp 2650 4337 1525
mp 4269 4330 4338
* 374 515
s 4340
= 7 4341
imp 4342 89
all 4343
imp 4344 89
* 1 4341
+ 4346 5
= 655 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4345 4352
imp 4353 89
* 246 515
s 4355
= 169 4356
imp 4357 89
all 4358
imp 4359 89
* 1 4356
+ 4361 17
= 655 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
imp 4360 4367
imp 4368 89
= 3691 2929
imp 4370 89
all 4371
imp 4372 89
* 223 655
s 4374
= 419 4375
imp 4376 89
all 4377
imp 4378 89
* 1 4375
+ 4380 112
= 558 4381
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 4379 4386
imp 4387 89
* 526 655
s 4389
= 7 4390
imp 4391 89
all 4392
imp 4393 89
* 1 4390
+ 4395 5
= 558 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 4394 4401
imp 4402 89
= 3727 4276
imp 4404 89
all 4405
imp 4406 89
+ 4281 135
= 558 4408
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
imp 4407 4413
imp 4414 89
imp 4403 4415
imp 4388 4416
imp 4373 4417
= 3746 4014
imp 4419 89
all 4420
imp 4421 89
* 226 558
s 4423
= 169 4424
imp 4425 89
all 4426
imp 4427 89
* 1 4424
+ 4429 17
= 1526 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 4428 4435
imp 4436 89
* 734 558
s 4438
= 7 4439
imp 4440 89
all 4441
imp 4442 89
* 1 4439
+ 4444 5
= 1526 4445
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 4443 4450
imp 4451 89
* 1264 558
s 4453
= 396 4454
imp 4455 89
all 4456
imp 4457 89
* 1 4454
+ 4459 18
= 1526 4460
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
imp 4458 4465
imp 4466 89
imp 4452 4467
imp 4437 4468
imp 4422 4469
all 4470
s 1736
= 375 4472
imp 4473 89
all 4474
imp 4475 89
* 246 1526
s 4477
= 169 4478
imp 4479 89
all 4480
imp 4481 89
* 1 4478
+ 4483 17
= 1568 4484
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
imp 4482 4489
imp 4490 89
* 374 1526
s 4492
= 7 4493
imp 4494 89
all 4495
imp 4496 89
* 1 4493
+ 4498 5
= 1568 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
imp 4497 4504
imp 4505 89
* 397 1526
s 4507
= 396 4508
imp 4509 89
all 4510
imp 4511 89
* 1 4508
+ 4513 18
= 1568 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 4512 4519
imp 4520 89
imp 4506 4521
imp 4491 4522
imp 4476 4523
all 4524
all 4525
spec 4526 17 1525
spec 4471 5 4527
spec 4418 1 4528
mp 2650 4529 1525
= 419 2685
imp 4531 89
all 4532
imp 4533 89
all 4328
s 4472
= 169 4536
imp 4537 89
all 4538
imp 4539 89
* 168 1526
s 4541
= 7 4542
imp 4543 89
all 4544
imp 4545 89
* 1 4542
+ 4547 5
= 1568 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4546 4553
imp 4554 89
imp 4555 1156
imp 4540 4556
all 4557
all 4558
= 224 2930
imp 4560 89
all 4561
imp 4562 89
* 223 225
s 4564
= 7 4565
imp 4566 89
all 4567
imp 4568 89
* 1 4565
+ 4570 5
= 567 4571
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 4569 4576
imp 4577 89
= 7 4375
imp 4579 89
all 4580
imp 4581 89
+ 4380 5
= 558 4583
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
imp 4582 4588
imp 4589 89
imp 4578 4590
imp 4563 4591
imp 4559 4592
v n14
s 4594
s 4595
= 169 4596
imp 4597 89
all 4598
imp 4599 89
* 168 1568
s 4601
= 7 4602
imp 4603 89
all 4604
imp 4605 89
* 1 4602
+ 4607 5
= 1611 4608
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
imp 4606 4613
imp 4614 89
imp 4615 1188
imp 4600 4616
all 4617
all 4618
imp 1061 4325
imp 4310 4620
imp 4619 4621
all 4622
* 168 1611
s 4624
= 7 4625
imp 4626 89
all 4627
imp 4628 89
* 1 4625
+ 4630 5
= 1736 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 4629 4636
imp 4637 89
imp 4638 4325
imp 1046 4639
all 4640
all 4641
imp 1156 4555
imp 1196 4643
imp 4642 4644
all 4645
all 4646
* 168 1736
s 4648
= 7 4649
imp 4650 89
all 4651
imp 4652 89
* 1 4649
+ 4654 5
= 4594 4655
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 4653 4660
imp 4661 89
= 1568 1054
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
imp 1052 4667
imp 4668 89
imp 4662 4669
imp 1046 4670
all 4671
all 4672
= 558 1102
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
imp 1100 4678
imp 4679 89
imp 4680 4615
imp 1196 4681
imp 4673 4682
all 4683
all 4684
all 4685
* 168 4594
s 4687
= 7 4688
imp 4689 89
all 4690
imp 4691 89
v n15
* 1 4688
+ 4694 5
= 4693 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 4692 4700
imp 4701 89
imp 4702 1061
imp 1046 4703
all 4704
all 4705
imp 1203 4638
imp 1196 4707
imp 4706 4708
all 4709
all 4710
all 4711
all 4712
v n16
= 4714 1181
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 1179 4719
imp 4720 89
imp 4721 1061
imp 1046 4722
all 4723
all 4724
= 4594 1054
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 1052 4730
imp 4731 89
imp 1203 4732
imp 1196 4733
imp 4725 4734
all 4735
all 4736
all 4737
all 4738
all 4739
spec 1212 515 1525
spec 4740 567 4741
spec 4713 127 4742
spec 4686 112 4743
spec 4647 1425 4744
spec 4623 17 4745
spec 4593 5 4746
mp 4535 4747 1525
= 419 374
imp 4749 89
all 4750
imp 4751 89
= 224 526
imp 4753 89
all 4754
imp 4755 89
= 224 5
imp 4757 89
all 4758
imp 4759 89
imp 3870 4760
imp 4756 4761
= 1370 17
imp 4763 89
all 4764
imp 4765 89
= 1370 5
imp 4767 89
all 4768
imp 4769 89
imp 108 4770
imp 4766 4771
all 4772
spec 125 168 1525
spec 4773 3884 4774
spec 4762 1425 4775
spec 102 168 1525
mp 4752 4776 4777
mp 2689 4778 1525
mp 4534 4748 4779
mp 321 4780 1525
mp 4369 4530 4781
= 3691 2930
imp 4783 89
all 4784
imp 4785 89
* 526 225
s 4787
= 7 4788
imp 4789 89
all 4790
imp 4791 89
* 1 4788
+ 4793 5
= 567 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 4792 4799
imp 4800 89
imp 4801 4403
imp 4786 4802
imp 4559 4803
spec 4623 168 4745
spec 4804 1 4805
mp 4535 4806 1525
mp 2689 4807 1525
mp 394 4808 1525
mp 4354 4782 4809
mp 4264 4339 4810
intro 4811
= 419 1526
imp 4813 89
all 4814
imp 4815 89
= 3691 6
imp 4817 89
all 4818
imp 4819 89
imp 4760 4820
spec 175 168 1525
spec 4821 558 4822
= 113 1526
imp 4824 89
all 4825
imp 4826 89
= 112 1
imp 4828 89
imp 4829 4760
imp 1094 4830
spec 210 17 1525
spec 4831 558 4832
= 419 2646
imp 4834 89
all 4835
imp 4836 89
= 224 6
imp 4838 89
all 4839
imp 4840 89
imp 4841 1094
spec 861 17 1525
spec 4842 558 4843
imp 4820 4760
spec 861 168 1525
spec 4845 599 4846
mp 2689 4847 1525
mp 4837 4844 4848
mp 4827 4833 4849
mp 4249 4850 1525
mp 4816 4823 4851
mp 2650 4812 4852
mp 412 1525 4853
intro 4854
+ 112 17
s 4856
+ 4857 1
s 2791
* 4859 225
s 4860
= 4858 4861
imp 4862 89
all 4863
imp 4864 89
* 1 4861
+ 4866 4856
= 567 4867
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 4865 4872
imp 4873 89
subst 2530 17 558 1525 2799
+ 5 17
s 4876
+ 4877 1
s 2930
* 4879 225
s 4880
= 4878 4881
imp 4882 89
all 4883
imp 4884 89
* 1 4881
+ 4886 4876
= 567 4887
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 4885 4892
imp 4893 89
* 2646 127
s 4895
= 169 4896
imp 4897 89
all 4898
imp 4899 89
* 1 4896
+ 4901 17
= 225 4902
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 4900 4907
imp 4908 89
= 2558 4896
imp 4910 89
all 4911
imp 4912 89
+ 4901 567
= 225 4914
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 4913 4919
imp 4920 89
* 2929 225
s 4922
= 2586 4923
imp 4924 89
all 4925
imp 4926 89
* 1 4923
+ 4928 515
= 567 4929
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 4927 4934
imp 4935 89
= 7 4923
imp 4937 89
all 4938
imp 4939 89
+ 4928 5
= 567 4941
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
imp 4940 4946
imp 4947 89
= 567 1
imp 4948 4949
imp 4936 4950
* 4014 567
s 4952
= 169 4953
imp 4954 89
all 4955
imp 4956 89
* 1 4953
+ 4958 17
= 515 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 4957 4964
imp 4965 89
= 7 4953
imp 4967 89
all 4968
imp 4969 89
+ 4958 5
= 515 4971
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
imp 4970 4976
imp 4977 89
imp 4978 104
imp 4966 4979
all 4980
= 7 4356
imp 4982 89
all 4983
imp 4984 89
+ 4361 5
= 655 4986
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
imp 4985 4991
imp 4992 89
imp 4993 104
imp 4369 4994
all 4995
all 4996
= 558 314
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
imp 312 5002
imp 5003 89
= 558 326
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 325 5009
imp 5010 89
imp 5011 104
imp 5004 5012
all 5013
all 5014
all 5015
spec 339 127 1525
spec 5016 112 5017
spec 4997 558 5018
spec 4981 225 5019
spec 4951 5 5020
* 2646 515
s 5022
= 2558 5023
imp 5024 89
all 5025
imp 5026 89
* 1 5023
+ 5028 567
= 655 5029
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
imp 5027 5034
imp 5035 89
+ 2646 1
= 5037 2685
imp 5038 89
all 5039
imp 5040 89
+ 2929 1
= 5042 2930
imp 5043 89
all 5044
imp 5045 89
* 2929 655
s 5047
= 7 5048
imp 5049 89
all 5050
imp 5051 89
* 1 5048
+ 5053 5
= 558 5054
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 5052 5059
imp 5060 89
imp 5061 4948
imp 5046 5062
spec 4328 558 1525
spec 5063 225 5064
= 5037 2646
imp 5066 89
all 5067
imp 5068 89
= 5042 2929
imp 5070 89
all 5071
imp 5072 89
= 5042 5
imp 5074 89
all 5075
imp 5076 89
imp 5077 5077
imp 5073 5078
+ 4014 1
= 5080 17
imp 5081 89
all 5082
imp 5083 89
= 5080 5
imp 5085 89
all 5086
imp 5087 89
imp 108 5088
imp 5084 5089
all 5090
spec 125 599 1525
spec 5091 599 5092
spec 5079 1425 5093
spec 92 599 1525
mp 5069 5094 5095
spec 102 599 1525
mp 5041 5096 5097
mp 5041 5065 5098
mp 5036 5099 1525
mp 4921 5021 5100
* 6 225
s 5102
= 419 5103
imp 5104 89
all 5105
imp 5106 89
* 1 5103
+ 5108 112
= 567 5109
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
imp 5107 5114
imp 5115 89
subst 5116 17 558 1525 1525
mp 4909 5101 5117
+ 515 5
s 5119
+ 5120 1
= 5121 4881
imp 5122 89
all 5123
imp 5124 89
+ 4886 5119
= 567 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 5125 5131
imp 5132 89
* 2685 127
s 5134
= 7 5135
imp 5136 89
all 5137
imp 5138 89
* 1 5135
+ 5140 5
= 225 5141
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
imp 5139 5146
imp 5147 89
+ 599 1
= 5149 5135
imp 5150 89
all 5151
imp 5152 89
+ 5140 558
= 225 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5153 5159
imp 5160 89
* 2930 225
s 5162
= 5037 5163
imp 5164 89
all 5165
imp 5166 89
* 1 5163
+ 5168 1526
= 567 5169
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 5167 5174
imp 5175 89
= 7 5163
imp 5177 89
all 5178
imp 5179 89
+ 5168 5
= 567 5181
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 5180 5186
imp 5187 89
= 558 1
imp 5188 5189
imp 5176 5190
* 4015 567
s 5192
= 169 5193
imp 5194 89
all 5195
imp 5196 89
* 1 5193
+ 5198 17
= 515 5199
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 5197 5204
imp 5205 89
= 7 5193
imp 5207 89
all 5208
imp 5209 89
+ 5198 5
= 515 5211
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
imp 5210 5216
imp 5217 89
imp 5218 104
imp 5206 5219
all 5220
spec 4997 599 5018
spec 5221 655 5222
spec 5191 1 5223
* 2685 515
s 5225
= 5149 5226
imp 5227 89
all 5228
imp 5229 89
* 1 5226
+ 5231 558
= 655 5232
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
imp 5230 5237
imp 5238 89
+ 2685 1
= 5240 2685
imp 5241 89
all 5242
imp 5243 89
+ 2930 1
= 5245 2930
imp 5246 89
all 5247
imp 5248 89
* 2930 655
s 5250
= 7 5251
imp 5252 89
all 5253
imp 5254 89
* 1 5251
+ 5256 5
= 558 5257
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
imp 5255 5262
imp 5263 89
imp 5264 5188
imp 5249 5265
spec 4328 599 1525
spec 5266 655 5267
spec 92 1425 1525
mp 5244 5268 5269
mp 5239 5270 1525
mp 5161 5224 5271
* 2791 225
s 5273
= 169 5274
imp 5275 89
all 5276
imp 5277 89
* 1 5274
+ 5279 17
= 567 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5278 5285
imp 5286 89
subst 5287 17 558 1525 1525
mp 5148 5272 5288
subst 5133 655 1 5289 1525
subst 4894 225 5 5118 5290
subst 4874 558 17 4875 5291
mp 412 1525 5292
intro 5293
mp 4249 4855 5294
intro 5295
dne 5296
intro 5297
intro 5298
intro 5299
gen 5300
gen 5301
gen 5302
mp 2693 1525 5303
mp 3445 5304 1525
intro 5305
mp 3448 4247 5306
intro 5307
mp 3451 4177 5308
intro 5309
mp 3454 4119 5310
intro 5311
mp 4117 4118 5312
intro 5313
intro 5314
mp 3919 1525 1525
intro 5316
intro 5317
mp 3921 1525 5318
intro 5319
dne 5320
mp 3919 5315 5321
intro 5322
mp 3445 1525 1525
intro 5324
intro 5325
mp 3921 1525 5326
intro 5327
dne 5328
mp 3445 5323 5329
intro 5330
mp 3922 5331 1525
mp 4057 1525 5332
intro 5333
gen 5334
mp 3924 1525 5335
intro 5336
dne 5337
mp 4013 1525 5338
intro 5339
gen 5340
mp 3927 3983 5341
intro 5342
dne 5343
mp 3460 3911 5344
intro 5345
mp 3463 3534 5346
intro 5347
mp 3533 1525 5348
intro 5349
gen 5350
mp 3483 3497 5351
intro 5352
dne 5353
intro 5354
mp 1236 1525 1525
intro 5356
intro 5357
mp 1238 1525 5358
intro 5359
dne 5360
mp 1236 5355 5361
intro 5362
mp 1221 1525 1525
intro 5364
intro 5365
mp 1238 1525 5366
intro 5367
dne 5368
mp 1221 5363 5369
intro 5370
mp 1239 1525 1525
intro 5372
intro 5373
mp 1241 1525 5374
intro 5375
dne 5376
mp 1239 5371 5377
intro 5378
mp 373 1525 1525
intro 5380
intro 5381
mp 1241 1525 5382
intro 5383
dne 5384
mp 373 5379 5385
intro 5386
mp 1242 1525 1525
intro 5388
intro 5389
mp 1244 1525 5390
intro 5391
dne 5392
mp 1242 5387 5393
intro 5394
mp 356 1525 1525
intro 5396
intro 5397
mp 1244 1525 5398
intro 5399
dne 5400
mp 356 5395 5401
intro 5402
mp 1245 5403 1525
mp 3466 1525 5404
intro 5405
gen 5406
mp 1247 1525 5407
intro 5408
dne 5409
mp 3430 1525 5410
intro 5411
gen 5412
mp 1250 1525 5413
intro 5414
dne 5415
intro 5416
gen 5417
gen 5418
mp 1303 3397 5419
intro 5420
imp 4993 89
all 5422
imp 1188 89
all 5424
imp 5425 89
= 1526 285
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 283 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
all 5436
spec 513 567 1525
spec 5437 225 5438
spec 5426 5 5439
= 7 934
imp 5441 89
all 5442
imp 5443 89
+ 3635 5
= 567 5445
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 5444 5450
imp 5451 89
= 169 3697
imp 5453 89
all 5454
imp 5455 89
+ 3702 17
= 515 5457
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 5456 5462
imp 5463 89
= 7 3697
imp 5465 89
all 5466
imp 5467 89
+ 3702 5
= 515 5469
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 5468 5474
imp 5475 89
imp 5476 104
imp 5464 5477
= 7 3752
imp 5479 89
all 5480
imp 5481 89
+ 3757 5
= 655 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5482 5488
imp 5489 89
imp 5490 104
imp 3765 5491
all 5492
= 7 3801
imp 5494 89
all 5495
imp 5496 89
+ 3806 5
= 558 5498
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 5497 5503
imp 5504 89
imp 5505 104
imp 3814 5506
all 5507
all 5508
= 1526 314
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 312 5514
imp 5515 89
= 1526 326
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 325 5521
imp 5522 89
imp 5523 104
imp 5516 5524
all 5525
all 5526
all 5527
spec 339 225 1525
spec 5528 127 5529
spec 5509 17 5530
spec 5493 1 5531
spec 5478 5 5532
= 419 127
imp 5534 89
all 5535
imp 5536 89
= 224 225
imp 5538 89
all 5539
imp 5540 89
imp 4590 5476
imp 5541 5542
imp 4325 1156
imp 1141 5544
all 5545
spec 5546 17 1525
spec 5543 1 5547
mp 5537 5548 1525
mp 4993 5549 1525
mp 5452 5533 5550
mp 3643 5551 1525
subst 4590 1 5 5552 1525
mp 4369 1525 5553
intro 5554
gen 5555
mp 5423 5440 5556
intro 5557
dne 5558
intro 5559
intro 5560
intro 5561
gen 5562
gen 5563
gen 5564
gen 5565
gen 5566
gen 5567
gen 5568
mp 1213 5421 5569
intro 5570
imp 918 877
imp 838 5572
all 5573
+ 225 17
+ 5575 1
= 5576 5
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
imp 5574 5581
imp 5582 89
imp 5583 89
imp 838 5584
imp 5585 89
imp 5586 89
all 5587
+ 3058 1
= 5589 5
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 880 5594
imp 5595 89
imp 5596 89
imp 838 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
spec 890 113 1525
spec 5602 5 5603
= 169 515
imp 5605 89
all 5606
imp 5607 89
imp 5608 3944
all 5609
all 5610
imp 5611 89
imp 678 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 1156 1109
imp 1141 5621
all 5622
all 5623
imp 5624 89
all 5625
= 8 225
imp 5627 89
all 5628
imp 5629 89
imp 5630 877
imp 838 5631
all 5632
imp 1188 1109
imp 5608 5634
all 5635
all 5636
imp 5637 89
all 5638
imp 5639 89
imp 2126 5640
imp 5633 5641
imp 838 5642
+ 515 1
= 5644 5
imp 5645 89
all 5646
imp 5647 89
imp 4325 1109
imp 1046 5649
all 5650
all 5651
imp 5652 89
all 5653
imp 5654 89
imp 5648 5655
imp 880 5656
imp 838 5657
all 5658
= 3853 5
imp 5660 89
all 5661
imp 5662 89
imp 4669 1109
imp 1046 5664
all 5665
all 5666
imp 5667 89
all 5668
imp 5669 89
imp 5663 5670
imp 880 5671
imp 838 5672
all 5673
all 5674
spec 1122 127 1525
spec 5675 112 5676
spec 5659 17 5677
spec 5643 1 5678
mp 838 5679 1525
mp 5574 5680 1525
= 1653 5575
imp 5682 89
all 5683
imp 5684 89
= 2118 3058
imp 5686 89
all 5687
imp 5688 89
imp 5593 2126
imp 5689 5690
= 5644 17
imp 5692 89
all 5693
imp 5694 89
imp 108 5648
imp 5695 5696
all 5697
spec 125 127 1525
spec 5698 2415 5699
spec 5691 1 5700
= 2415 2415
spec 5683 5 1525
refl 2415
law 5704
mp 5702 5703 5705
intro 5706
mp 5685 5701 5707
mp 5580 5708 1525
mp 1657 5681 5709
= 169 655
imp 5711 89
all 5712
imp 5713 89
imp 4325 292
imp 5714 5715
all 5716
all 5717
imp 5718 89
imp 1382 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
* 226 112
s 5728
= 224 5729
imp 5730 89
all 5731
imp 5732 89
* 1 5729
+ 5734 127
= 5 5735
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
imp 5733 5740
imp 5741 89
= 7 931
imp 5743 89
all 5744
imp 5745 89
* 1 931
+ 5747 5
= 127 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 5746 5753
imp 5754 89
= 112 5748
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5746 5760
imp 5761 89
imp 5755 5762
imp 5608 5763
all 5764
all 5765
imp 5766 89
imp 5742 5767
imp 5768 89
imp 5769 89
all 5770
imp 5630 966
imp 838 5772
all 5773
= 8 567
imp 5775 89
all 5776
imp 5777 89
imp 5778 1032
imp 838 5779
all 5780
* 568 127
s 5782
= 169 5783
imp 5784 89
all 5785
imp 5786 89
* 1 5783
+ 5788 17
= 5 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5787 5794
imp 5795 89
= 225 1054
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
imp 1052 5801
imp 5802 89
imp 5803 1068
imp 5714 5804
all 5805
all 5806
imp 5807 89
imp 5796 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 873 5813
imp 5781 5814
imp 1028 5815
imp 873 922
imp 838 5817
all 5818
= 5 3636
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 3634 5824
imp 5825 89
= 567 1149
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
imp 1147 5831
imp 5832 89
= 112 1149
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 1147 5838
imp 5839 89
imp 5833 5840
imp 1046 5841
all 5842
all 5843
imp 5844 89
imp 5826 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 918 5850
imp 5819 5851
imp 914 5852
all 5853
spec 1084 1 1525
spec 1083 5 5855
spec 5854 112 5856
spec 5816 17 5857
mp 834 5858 1525
mp 5774 5859 1525
= 5589 17
imp 5861 89
all 5862
imp 5863 89
= 113 3058
imp 5865 89
all 5866
imp 5867 89
+ 515 127
= 128 5869
imp 5870 89
all 5871
imp 5872 89
+ 5869 1
= 5874 5
imp 5875 89
all 5876
imp 5877 89
imp 5878 1094
imp 5873 5879
all 2117
spec 125 17 1525
spec 5881 5575 5882
spec 5880 5 5883
+ 17 225
= 5885 5575
spec 5866 225 1525
spec 2476 225 2477
mp 5886 5887 5888
intro 5889
mp 5868 5884 5890
mp 5864 5891 1525
mp 117 5860 5892
= 169 558
imp 5894 89
all 5895
imp 5896 89
imp 4555 292
imp 5897 5898
all 5899
all 5900
imp 5901 89
imp 3015 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
spec 5908 1 1525
imp 1188 5762
imp 5608 5912
all 5913
all 5914
imp 5915 89
imp 5742 5916
imp 5917 89
spec 5722 17 1525
mp 5742 1525 1525
= 419 655
imp 5921 89
all 5922
imp 5923 89
* 246 567
s 5925
= 7 5926
imp 5927 89
all 5928
imp 5929 89
* 1 5926
+ 5931 5
= 225 5932
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
imp 5930 5937
imp 5938 89
= 127 5932
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 5930 5944
imp 5945 89
imp 5939 5946
imp 5924 5947
= 225 1149
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
imp 1147 5953
imp 5954 89
imp 5833 5955
imp 5897 5956
all 5957
spec 5958 5 1525
spec 5948 1 5959
mp 5608 5960 1525
* 246 558
s 5962
= 7 5963
imp 5964 89
all 5965
imp 5966 89
* 1 5963
+ 5968 5
= 1526 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 5967 5974
imp 5975 89
imp 5976 5939
imp 5924 5977
imp 4555 5833
imp 5897 5979
all 5980
spec 5981 5 1525
spec 5978 1 5982
mp 5608 5983 1525
mp 1188 5984 1525
mp 5755 5961 5985
intro 5986
intro 5987
gen 5988
gen 5989
mp 5915 5920 5990
intro 5991
mp 5918 5919 5992
intro 5993
mp 5724 5911 5994
intro 5995
intro 5996
mp 5766 1525 1525
intro 5998
intro 5999
mp 5768 1525 6000
intro 6001
dne 6002
mp 5766 5997 6003
intro 6004
intro 5920
intro 6006
mp 5768 1525 6007
intro 6008
dne 6009
mp 5742 6005 6010
intro 6011
mp 5769 6012 1525
mp 5910 1525 6013
intro 6014
gen 6015
mp 5771 5893 6016
intro 6017
dne 6018
mp 5727 1525 6019
intro 6020
gen 6021
mp 5626 5710 6022
intro 6023
dne 6024
intro 6025
mp 5580 1525 1525
intro 6027
intro 6028
mp 5582 1525 6029
intro 6030
dne 6031
mp 5580 6026 6032
intro 6033
mp 5574 1525 1525
intro 6035
intro 6036
mp 5582 1525 6037
intro 6038
dne 6039
mp 5574 6034 6040
intro 6041
mp 5583 1525 1525
intro 6043
intro 6044
mp 5585 1525 6045
intro 6046
dne 6047
mp 5583 6042 6048
intro 6049
mp 838 1525 1525
intro 6051
intro 6052
mp 5585 1525 6053
intro 6054
dne 6055
mp 838 6050 6056
intro 6057
mp 5586 6058 1525
mp 5620 1525 6059
intro 6060
gen 6061
mp 5588 5604 6062
intro 6063
dne 6064
gen 6065
gen 6066
gen 6067
gen 6068
mp 1173 5571 6069
intro 6070
= 169 127
imp 6072 89
all 6073
imp 6074 89
imp 1156 5762
imp 6075 6076
all 6077
all 6078
imp 6079 89
all 6080
imp 6081 89
imp 873 6082
all 6083
= 25 17
imp 6085 89
all 6086
imp 6087 89
spec 6083 5 1525
spec 92 5 1525
mp 6088 6089 6090
intro 6091
= 169 223
imp 6093 89
all 6094
imp 6095 89
imp 6096 6076
all 6097
all 6098
imp 6099 89
all 6100
imp 6101 89
imp 973 6102
imp 6083 6103
all 6104
= 2 17
imp 6106 89
all 6107
imp 6108 89
= 169 0
imp 6110 89
all 6111
imp 6112 89
imp 6113 1110
all 6114
all 6115
imp 6116 89
all 6117
imp 6118 89
imp 6109 6119
ind 6083
= 567 5748
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 5746 6126
imp 6127 89
= 0 285
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 283 6133
imp 6134 89
imp 6128 6135
imp 6113 6136
all 6137
all 6138
spec 6117 0 1525
= 169 17
imp 6141 89
all 6142
imp 6143 89
spec 181 5 1525
= 419 0
imp 6146 89
all 6147
imp 6148 89
= 419 5
imp 6150 89
all 6151
imp 6152 89
imp 97 6153
imp 6149 6154
= 224 17
imp 6156 89
all 6157
imp 6158 89
imp 108 4760
imp 6159 6160
all 6161
spec 125 6 1525
spec 6162 0 6163
spec 6155 5 6164
mp 6113 6165 1525
spec 97 5 1525
mp 6109 6166 6167
mp 6144 6145 6168
intro 6169
dne 6170
intro 6171
intro 6172
gen 6173
gen 6174
mp 6139 6140 6175
intro 6176
intro 6177
mp 6120 6121 6178
mp 873 1525 1525
= 169 226
imp 6181 89
all 6182
imp 6183 89
imp 1188 1068
imp 6184 6185
all 6186
all 6187
imp 6188 89
all 6189
imp 6190 89
= 515 5932
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
imp 5930 6196
imp 6197 89
imp 6198 89
all 6199
imp 1156 89
all 6201
imp 6202 89
= 558 285
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
imp 283 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
all 6213
spec 513 225 1525
spec 6214 127 6215
spec 6203 5 6216
= 169 568
imp 6218 89
all 6219
imp 6220 89
imp 4325 5840
imp 6221 6222
all 6223
all 6224
imp 6225 89
all 6226
imp 6227 89
= 169 4565
imp 6229 89
all 6230
imp 6231 89
+ 4570 17
= 5 6233
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 6232 6238
imp 6239 89
imp 5955 5840
imp 1141 6241
all 6242
all 6243
imp 6244 89
imp 6240 6245
imp 6246 89
imp 6247 89
all 6248
= 341 225
imp 6250 89
all 6251
imp 6252 89
= 59 567
imp 6254 89
all 6255
imp 6256 89
imp 5630 6257
imp 838 6258
all 6259
* 226 567
s 6261
= 169 6262
imp 6263 89
all 6264
imp 6265 89
* 1 6262
+ 6267 17
= 5 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 6266 6273
imp 6274 89
= 567 1181
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
imp 1179 6280
imp 6281 89
= 112 1181
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
imp 1179 6287
imp 6288 89
imp 6282 6289
imp 5608 6290
all 6291
all 6292
imp 6293 89
imp 6275 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 5630 6299
imp 6260 6300
imp 6253 6301
= 341 567
imp 6303 89
all 6304
imp 6305 89
= 59 515
imp 6307 89
all 6308
imp 6309 89
imp 873 6310
imp 838 6311
all 6312
= 5 4362
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 4360 6318
imp 6319 89
= 515 4318
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
imp 4316 6325
imp 6326 89
= 112 4318
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
imp 4316 6332
imp 6333 89
imp 6327 6334
imp 1046 6335
all 6336
all 6337
imp 6338 89
imp 6320 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 5778 6344
imp 6313 6345
imp 6306 6346
all 6347
= 655 1054
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
imp 1052 6353
imp 6354 89
imp 6355 1068
imp 1046 6356
all 6357
all 6358
imp 6359 89
imp 1042 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
imp 873 6365
imp 1035 6366
imp 1028 6367
all 6368
all 6369
spec 1084 5 1525
spec 6370 112 6371
spec 6348 17 6372
spec 6302 1 6373
mp 914 6374 1525
= 8 515
imp 6376 89
all 6377
imp 6378 89
imp 6379 6257
imp 838 6380
spec 6381 1 1525
mp 838 6382 1525
= 128 567
imp 6384 89
all 6385
imp 6386 89
= 25 225
imp 6388 89
all 6389
imp 6390 89
imp 1657 108
imp 6391 6392
spec 125 1 1525
spec 124 112 6394
spec 6393 225 6395
mp 918 6396 1525
mp 6387 6397 1525
mp 5778 6383 6398
intro 6399
intro 6400
gen 6401
mp 925 6375 6402
= 5644 127
imp 6404 89
all 6405
imp 6406 89
= 25 655
imp 6408 89
all 6409
imp 6410 89
imp 5663 108
imp 6411 6412
spec 124 567 6394
spec 6413 112 6414
* 223 515
s 6416
= 7 6417
imp 6418 89
all 6419
imp 6420 89
* 1 6417
+ 6422 5
= 655 6423
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
imp 6421 6428
imp 6429 89
= 8 655
imp 6431 89
all 6432
imp 6433 89
imp 6430 6434
= 8 558
imp 6436 89
all 6437
imp 6438 89
imp 1188 6439
all 6440
= 8 1526
imp 6442 89
all 6443
imp 6444 89
imp 5433 6445
all 6446
all 6447
spec 1089 567 1525
spec 6448 225 6449
spec 6441 17 6450
spec 6435 1 6451
mp 6198 6452 1525
mp 6379 6415 6453
mp 6407 6454 1525
mp 918 6403 6455
= 169 516
imp 6457 89
all 6458
imp 6459 89
imp 4555 6289
imp 6460 6461
all 6462
all 6463
imp 6464 89
all 6465
imp 6466 89
spec 6465 1 1525
= 5 225
imp 6469 89
= 419 515
imp 6471 89
all 6472
imp 6473 89
= 567 5498
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 5497 6479
imp 6480 89
= 127 5498
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 5497 6486
imp 6487 89
imp 6481 6488
imp 6474 6489
= 225 4318
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
imp 4316 6495
imp 6496 89
imp 6327 6497
imp 5714 6498
all 6499
spec 6500 5 1525
spec 6490 1 6501
mp 1141 6502 1525
= 7 4478
imp 6504 89
all 6505
imp 6506 89
+ 4483 5
= 1568 6508
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 6507 6513
imp 6514 89
imp 6515 6481
imp 6474 6516
imp 4615 6327
imp 5714 6518
all 6519
spec 6520 5 1525
spec 6517 1 6521
mp 1141 6522 1525
mp 4325 6523 1525
mp 5955 6503 6524
intro 6525
= 25 567
imp 6527 89
all 6528
imp 6529 89
imp 1934 89
imp 6531 6153
imp 121 6532
spec 210 5 1525
spec 6533 225 6534
= 419 6
imp 6536 89
all 6537
imp 6538 89
imp 6539 121
spec 861 5 1525
spec 6540 225 6541
mp 6221 6542 1525
mp 6530 6535 6543
mp 6470 6544 1525
mp 1141 6526 6545
mp 5840 1525 6546
intro 6547
* 6 655
s 6549
= 169 6550
imp 6551 89
all 6552
imp 6553 89
* 1 6550
+ 6555 17
= 127 6556
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
imp 6554 6561
imp 6562 89
subst 2822 5 225 1525 2854
* 568 558
s 6565
= 7 6566
imp 6567 89
all 6568
imp 6569 89
* 1 6566
+ 6571 5
= 1526 6572
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 6570 6577
imp 6578 89
* 516 655
s 6580
= 7 6581
imp 6582 89
all 6583
imp 6584 89
* 1 6581
+ 6586 5
= 127 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 6585 6592
imp 6593 89
= 224 6566
imp 6595 89
all 6596
imp 6597 89
+ 6571 127
= 1526 6599
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
imp 6598 6604
imp 6605 89
* 516 1526
s 6607
= 1370 6608
imp 6609 89
all 6610
imp 6611 89
* 1 6608
+ 6613 225
= 1568 6614
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 6612 6619
imp 6620 89
= 7 6608
imp 6622 89
all 6623
imp 6624 89
+ 6613 5
= 1568 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 6625 6631
imp 6632 89
= 127 1
imp 6633 6634
imp 6621 6635
* 725 1568
s 6637
= 169 6638
imp 6639 89
all 6640
imp 6641 89
* 1 6638
+ 6643 17
= 1611 6644
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 6642 6649
imp 6650 89
= 7 6638
imp 6652 89
all 6653
imp 6654 89
+ 6643 5
= 1611 6656
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 6655 6661
imp 6662 89
imp 6663 104
imp 6651 6664
all 6665
* 246 1611
s 6667
= 169 6668
imp 6669 89
all 6670
imp 6671 89
* 1 6668
+ 6673 17
= 1736 6674
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
imp 6672 6679
imp 6680 89
= 7 6668
imp 6682 89
all 6683
imp 6684 89
+ 6673 5
= 1736 6686
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
imp 6685 6691
imp 6692 89
imp 6693 104
imp 6681 6694
all 6695
all 6696
= 4594 314
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
imp 312 6702
imp 6703 89
= 4594 326
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
imp 325 6709
imp 6710 89
imp 6711 104
imp 6704 6712
all 6713
all 6714
all 6715
spec 339 558 1525
spec 6716 655 6717
spec 6697 225 6718
spec 6666 112 6719
spec 6636 1 6720
mp 6606 6721 1525
mp 6579 6722 1525
subst 6594 112 1 6723 1525
intro 6724
* 6 1526
s 6726
= 169 6727
imp 6728 89
all 6729
imp 6730 89
* 1 6727
+ 6732 17
= 1568 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 6731 6738
imp 6739 89
= 1 567
refl 225
law 6742
subst 6741 225 5 6564 6743
subst 6740 5 225 6744 1525
mp 6579 6725 6745
subst 6563 225 5 6564 6746
mp 5840 1525 6747
intro 6748
mp 6470 6548 6749
intro 6750
dne 6751
intro 6752
intro 6753
gen 6754
gen 6755
mp 6225 6468 6756
intro 6757
intro 6758
mp 6244 1525 1525
intro 6760
intro 6761
mp 6246 1525 6762
intro 6763
dne 6764
mp 6244 6759 6765
intro 6766
mp 6240 1525 1525
intro 6768
intro 6769
mp 6246 1525 6770
intro 6771
dne 6772
mp 6240 6767 6773
intro 6774
mp 6247 6775 1525
mp 6467 1525 6776
intro 6777
gen 6778
mp 6249 6456 6779
intro 6780
dne 6781
mp 6228 1525 6782
intro 6783
gen 6784
mp 6200 6217 6785
intro 6786
dne 6787
mp 6191 1525 6788
intro 6789
gen 6790
mp 6081 6180 6791
intro 6792
dne 6793
intro 6794
= 25 168
imp 6796 89
all 6797
imp 6798 89
imp 186 108
imp 6799 6800
spec 124 193 6394
spec 6801 17 6802
spec 102 1 1525
mp 102 6803 6804
mp 973 6805 1525
mp 873 6795 6806
intro 6807
intro 6808
gen 6809
mp 6105 6179 6810
mp 6084 6092 6811
intro 6812
intro 6813
intro 6814
gen 6815
gen 6816
gen 6817
gen 6818
mp 1123 6071 6819
intro 6820
mp 289 1525 1525
intro 6822
intro 6823
mp 291 1525 6824
intro 6825
dne 6826
+ 5 284
= 6828 127
spec 6389 284 1525
* 5 308
+ 17 6831
= 6832 1
= 1 225
refl 127
law 6835
subst 6834 127 285 1525 6836
= 25 42
spec 15 5 1525
spec 6838 284 6839
subst 6833 285 127 6837 6840
mp 6829 6830 6841
intro 6842
mp 6391 1525 6843
intro 6844
gen 6845
mp 288 6827 6846
intro 6847
dne 6848
intro 6849
gen 6850
gen 6851
gen 6852
gen 6853
mp 1090 6821 6854
intro 6855
= 7 127
imp 6857 89
all 6858
imp 6859 89
* 5103 1
* 4565 17
s 6862
= 6861 6863
imp 6864 89
all 6865
imp 6866 89
imp 6860 6867
all 6868
imp 6869 89
all 6870
imp 204 922
imp 838 6872
all 6873
* 6 567
s 6875
* 6876 1
* 5926 17
s 6878
= 6877 6879
imp 6880 89
all 6881
imp 6882 89
imp 973 6883
all 6884
imp 6885 89
all 6886
imp 6887 89
imp 6874 6888
imp 914 6889
spec 990 17 1525
spec 6890 5 6891
mp 1028 6892 1525
mp 1035 6893 1525
= 419 4565
imp 6895 89
all 6896
imp 6897 89
+ 4570 112
= 5 6899
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
imp 6898 6904
imp 6905 89
imp 1156 5840
imp 1141 6907
all 6908
all 6909
imp 6910 89
imp 6906 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
* 308 5
s 6917
* 307 225
+ 6919 17
* 6918 6920
+ 225 6921
= 6922 314
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
imp 312 6927
imp 6928 89
* 6262 112
s 6930
* 6261 515
+ 6932 127
* 6931 6933
+ 515 6934
= 6935 1054
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 1052 6940
imp 6941 89
imp 1061 6942
imp 1046 6943
all 6944
all 6945
imp 6946 89
imp 6929 6947
imp 6948 89
s 293
* 278 127
+ 6951 5
* 6950 6952
+ 127 6953
spec 6914 6954 1525
= 25 307
imp 6956 89
all 6957
imp 6958 89
imp 121 6539
spec 175 5 1525
spec 6960 278 6961
= 128 307
imp 6963 89
all 6964
imp 6965 89
= 25 127
imp 6967 89
all 6968
imp 6969 89
= 113 225
imp 6971 89
all 6972
imp 6973 89
imp 1657 121
imp 6974 6975
imp 108 1094
imp 2111 6977
all 6978
spec 125 5 1525
spec 6979 112 6980
spec 6976 278 6981
mp 6970 6982 1525
+ 4120 1
= 6984 307
imp 6985 89
all 6986
imp 6987 89
= 128 4120
imp 6989 89
all 6990
imp 6991 89
= 1653 4143
imp 6993 89
all 6994
imp 6995 89
+ 4143 1
= 6997 5
imp 6998 89
all 6999
imp 7000 89
imp 7001 1657
imp 6996 7002
* 51 112
spec 2129 7004 2130
spec 7003 278 7005
= 112 7004
imp 6634 1657
spec 110 112 1525
spec 7008 7004 7009
= 1 4120
spec 56 112 1525
refl 7004
law 7013
subst 7011 7004 112 7012 7014
mp 7007 7010 7015
mp 6992 7006 7016
= 128 127
imp 7018 89
all 7019
imp 7020 89
= 341 246
imp 7022 89
all 7023
imp 7024 89
= 341 223
imp 7026 89
all 7027
imp 7028 89
= 6997 231
imp 7030 89
all 7031
imp 7032 89
imp 1657 7033
imp 7029 7034
= 341 226
imp 7036 89
all 7037
imp 7038 89
+ 3601 1
= 7040 664
imp 7041 89
all 7042
imp 7043 89
imp 108 7044
imp 7039 7045
all 7046
= 7040 148
imp 7048 89
all 7049
imp 7050 89
imp 108 7051
imp 1028 7052
all 7053
all 7054
spec 157 51 1525
spec 7055 168 7056
spec 7047 112 7057
spec 7035 112 7058
spec 490 17 1525
mp 7025 7059 7060
spec 92 112 1525
mp 7021 7061 7062
mp 6988 7017 7063
mp 6966 6983 7064
mp 6959 6962 7065
mp 312 1525 7066
* 1 6952
+ 7068 127
* 7069 279
+ 7070 5
= 6954 7071
spec 6924 7069 1525
s 1005
* 7074 6920
+ 225 7075
* 1 6920
+ 7077 225
* 7078 308
+ 7079 17
= 7076 7080
* 4565 1
s 7082
* 4564 567
+ 7084 5
* 7083 7085
+ 567 7086
* 1 7085
+ 7088 567
* 7089 4565
+ 7090 5
= 7087 7091
all 7092
* 6262 1
s 7094
* 6261 17
+ 7096 5
* 7095 7097
+ 17 7098
* 1 7097
+ 7100 17
* 7101 6262
+ 7102 5
= 7099 7103
all 7104
all 7105
spec 1003 278 1525
spec 7106 127 7107
spec 7093 5 7108
spec 7081 1 7109
mp 7072 7073 7110
intro 7111
mp 6926 7067 7112
intro 7113
mp 6929 1525 7114
* 1048 1
= 7116 6934
imp 7117 89
all 7118
imp 7119 89
* 4356 1
= 7121 5
imp 7122 89
all 7123
imp 7124 89
+ 655 5
= 7126 4362
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 4360 7131
imp 7132 89
imp 7125 7133
imp 4369 7134
+ 7084 112
* 6863 7136
= 169 4375
imp 7138 89
all 7139
imp 7140 89
+ 4380 17
= 558 7142
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
imp 7141 7147
imp 7148 89
* 4375 1
= 7150 5
imp 7151 89
all 7152
imp 7153 89
+ 558 5
= 7155 7142
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 7141 7160
imp 7161 89
imp 7154 7162
imp 7149 7163
all 7164
= 169 5963
imp 7166 89
all 7167
imp 7168 89
+ 5968 17
= 1526 7170
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
imp 7169 7175
imp 7176 89
* 5963 1
= 7178 5
imp 7179 89
all 7180
imp 7181 89
+ 1526 5
= 7183 7170
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
imp 7169 7188
imp 7189 89
imp 7182 7190
imp 7177 7191
all 7192
all 7193
= 1568 314
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
imp 312 7199
imp 7200 89
+ 1568 5
= 7202 314
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
imp 312 7207
imp 7208 89
imp 1009 7209
imp 7201 7210
all 7211
all 7212
all 7213
spec 1023 567 1525
spec 7214 225 7215
spec 7194 5 7216
spec 7165 1 7217
spec 7135 7137 7218
mp 1061 7219 1525
= 7116 6931
imp 7221 89
all 7222
imp 7223 89
* 568 515
s 7225
* 7226 127
s 7227
= 7121 7228
imp 7229 89
all 7230
imp 7231 89
* 7228 5
= 7121 7233
imp 7234 89
all 7235
imp 7236 89
imp 7232 7237
= 7150 17
imp 7239 89
all 7240
imp 7241 89
= 7150 69
imp 7243 89
all 7244
imp 7245 89
imp 7242 7246
all 7247
spec 858 5103 1525
spec 7248 6863 7249
spec 7238 7136 7250
= 7 567
imp 7252 89
all 7253
imp 7254 89
* 6 515
s 7256
* 7257 1
= 7258 7228
imp 7259 89
all 7260
imp 7261 89
imp 7255 7262
spec 7263 5 1525
mp 1046 7264 1525
mp 7224 7251 7265
mp 7120 7220 7266
intro 7267
intro 7268
gen 7269
gen 7270
mp 6946 7115 7271
intro 7272
mp 6949 6955 7273
intro 7274
mp 6916 1525 7275
intro 7276
gen 7277
mp 6871 6894 7278
intro 7279
dne 7280
intro 7281
intro 7282
intro 7283
gen 7284
gen 7285
gen 7286
gen 7287
mp 1085 6856 7288
intro 7289
mp 312 1525 1525
intro 7291
intro 7292
mp 320 1525 7293
intro 7294
dne 7295
mp 312 1525 7296
mp 318 1525 1525
intro 7298
intro 7299
mp 320 1525 7300
intro 7301
dne 7302
+ 567 17
= 7304 6899
imp 7305 89
all 7306
imp 7307 89
= 7082 17
imp 7309 89
all 7310
+ 6267 127
= 1536 7312
imp 7313 89
all 7314
imp 7315 89
* 8 4565
+ 7317 112
= 7304 7318
spec 7314 8 1525
* 18 6262
+ 7321 127
= 2475 7322
* 5 4565
+ 7324 112
= 1 515
refl 567
law 7327
subst 7326 567 7325 1525 7328
* 17 6262
+ 7330 127
+ 7331 1
= 7332 7322
* 6262 5
= 1 7334
refl 7082
law 7336
subst 7335 7082 17 1525 7337
subst 2530 17 7082 7338 2799
+ 7331 7334
= 7340 1
* 127 225
* 1 7342
* 1 225
* 5 7342
* 5 225
+ 7346 112
+ 7345 7347
+ 5 7348
+ 7344 7349
+ 7343 7350
+ 1 7351
= 1 7322
= 7322 1
+ 7345 7346
+ 5 7355
+ 7344 7356
+ 7343 7357
+ 1 7358
+ 7359 112
* 225 567
* 5 7361
* 5 567
* 17 7361
* 17 567
+ 7364 7365
+ 17 7366
+ 7363 7367
+ 7362 7368
+ 5 7369
+ 7370 127
= 7371 1
+ 7358 112
+ 1 7373
+ 7369 127
+ 5 7375
= 7376 8
= 7375 1
+ 7357 112
+ 7343 7379
+ 7368 127
+ 7362 7381
+ 7362 1
= 7382 7383
= 7381 1
+ 7356 112
+ 7344 7386
+ 7367 127
+ 7363 7388
+ 7363 1
= 7389 7390
= 7388 1
+ 7355 112
+ 5 7393
+ 7366 127
+ 17 7395
= 7396 25
+ 7366 1
+ 7365 1
+ 7364 7399
= 7398 7400
* 567 515
* 112 7402
+ 7403 5
+ 7404 1
+ 7403 8
= 7405 7406
all 7407
spec 23 7345 1525
spec 7408 7346 7409
spec 7401 112 7410
refl 7394
law 7412
subst 7397 7393 7348 7411 7413
+ 7367 1
+ 17 7398
= 7415 7416
+ 112 8
= 159 7418
all 7419
spec 23 5 1525
spec 7420 7355 7421
spec 7417 112 7422
subst 7392 7394 7349 7414 7423
refl 7387
law 7425
subst 7391 7386 7349 7424 7426
+ 7368 1
+ 7363 7415
= 7428 7429
* 17 515
+ 7431 5
+ 7432 1
+ 7431 8
= 7433 7434
all 7435
spec 23 7344 1525
spec 7436 7356 7437
spec 7430 112 7438
subst 7385 7387 7350 7427 7439
refl 7380
law 7441
subst 7384 7379 7350 7440 7442
+ 7369 1
+ 7362 7428
= 7444 7445
* 17 7402
+ 7447 5
+ 7448 1
+ 7447 8
= 7449 7450
all 7451
spec 23 7343 1525
spec 7452 7357 7453
spec 7446 112 7454
subst 7378 7380 7351 7443 7455
refl 7374
law 7457
subst 7377 7373 7351 7456 7458
+ 7370 1
+ 5 7444
= 7460 7461
spec 23 1 1525
spec 22 7358 7463
spec 7462 112 7464
subst 7372 7374 7352 7459 7465
= 7322 2801
= 7321 1
+ 7342 225
+ 51 7469
* 13 7470
+ 7361 567
+ 51 7472
* 4876 7473
= 7474 1
+ 7343 7344
+ 1 7476
+ 7477 7356
+ 7362 7363
+ 5 7479
+ 7480 7367
= 7481 1
+ 7476 7356
+ 1 7483
+ 7479 7367
+ 5 7485
= 7486 8
+ 7479 1
+ 7362 7390
= 7488 7489
spec 7452 7344 7453
spec 7490 7356 7491
refl 7484
law 7493
subst 7487 7483 7358 7492 7494
+ 7480 1
+ 5 7488
= 7496 7497
spec 22 7476 7463
spec 7498 7356 7499
subst 7482 7484 7359 7495 7500
* 1 7470
* 5 7470
+ 7502 7503
* 5 7473
* 17 7473
+ 7505 7506
= 7507 1
+ 7477 7503
+ 7480 7506
= 7510 7496
= 7506 1
* 5 51
* 5 7469
+ 7513 7514
* 17 51
* 17 7472
+ 7516 7517
= 7518 1
+ 5 7514
+ 17 7517
= 7521 25
+ 7361 1
* 17 7523
+ 7364 70
= 7524 7525
* 112 8
+ 148 847
= 7527 7528
all 7529
spec 74 5 1525
spec 7530 7342 7531
spec 7526 225 7532
refl 7520
law 7534
subst 7522 7514 7355 7533 7535
+ 1 7517
= 7518 7537
spec 53 5 1525
refl 7515
law 7540
subst 7538 7513 5 7539 7541
subst 7519 7520 7356 7536 7542
* 17 341
+ 7516 70
= 7544 7545
spec 7530 51 7531
spec 7546 7469 7547
subst 7512 7515 7356 7543 7548
refl 7509
law 7550
subst 7511 7503 7356 7549 7551
+ 1 7506
= 7507 7553
= 7505 1
* 1 7469
+ 52 7556
* 5 7472
+ 7513 7558
= 7559 1
+ 1 7556
+ 5 7558
= 7562 8
* 5 7523
+ 7362 59
= 7564 7565
spec 74 1 1525
spec 73 7342 7567
spec 7566 225 7568
refl 7561
law 7570
subst 7563 7556 7476 7569 7571
+ 1 7558
= 7559 7573
spec 53 1 1525
refl 7557
law 7576
subst 7574 52 1 7575 7577
subst 7560 7561 7477 7572 7578
* 5 341
+ 7513 59
= 7580 7581
spec 73 51 7567
spec 7582 7469 7583
subst 7555 7557 7477 7579 7584
refl 7504
law 7586
subst 7554 7502 7477 7585 7587
subst 7508 7509 7478 7552 7588
* 4876 1
+ 59 70
= 7590 7591
spec 80 1 1525
spec 79 5 7593
spec 7592 7470 7594
subst 7475 7504 7478 7589 7595
subst 7475 7478 7359 7501 7596
* 13 4565
* 4876 6262
= 7599 7590
= 6262 1
+ 7469 51
+ 7472 51
= 7603 1
+ 51 225
+ 7342 7605
+ 7361 341
+ 51 7523
= 7607 7608
+ 7402 8
+ 7402 1
+ 5 7611
= 7610 7612
all 7613
spec 34 7342 1525
spec 7614 51 7615
spec 7609 225 7616
+ 7342 2402
+ 567 51
+ 7361 7619
= 7620 7523
+ 1 567
= 2118 7622
spec 15 225 1525
spec 7623 51 7624
refl 7618
law 7626
subst 7621 2402 7605 7625 7627
+ 7472 1
+ 7361 2118
= 7629 7630
+ 7402 5
+ 7632 1
= 7633 7610
all 7634
spec 23 7342 1525
spec 7635 225 7636
spec 7631 51 7637
subst 7604 7618 7606 7628 7638
subst 7604 7606 7470 7617 7639
s 7469
= 1 7603
+ 7469 0
s 7643
+ 7472 0
s 7645
= 7646 193
add0 7469
law 7648
refl 7644
law 7650
subst 7647 7643 7469 7649 7651
addS 7469 0
law 7653
subst 7604 7644 7641 7652 7654
refl 7602
law 7656
subst 7642 7602 7641 7655 7657
= 6262 193
= 6261 1
* 2388 225
* 7605 567
= 7662 1
+ 225 7342
spec 7623 7342 7624
+ 4143 7342
* 51 567
+ 7667 7361
+ 1 7361
= 7668 7669
spec 56 225 1525
refl 7666
law 7672
subst 7670 4143 225 7671 7673
* 7605 1
* 225 1
+ 55 7676
= 7675 7677
+ 51 5
* 7679 1
+ 55 59
= 7680 7681
all 7682
spec 80 51 1525
spec 7683 127 7684
spec 7678 225 7685
subst 7663 7666 7664 7674 7686
subst 7663 7664 7469 7665 7687
* 1 567
= 6261 7689
= 226 1
= 1 2402
= 2402 1
+ 127 0
s 7694
= 1900 193
add0 127
law 7697
refl 7695
law 7699
subst 7696 7694 127 7698 7700
addS 127 0
law 7702
subst 7693 7695 223 7701 7703
refl 2400
law 7705
subst 7692 2400 223 7704 7706
subst 7691 2400 2388 2408 7707
refl 4564
law 7709
subst 7690 223 2388 7708 7710
subst 7660 7661 7469 7688 7711
refl 4565
law 7713
subst 7659 4564 7469 7712 7714
subst 7601 7641 7602 7658 7715
subst 7601 7602 7470 7640 7716
refl 7598
law 7718
subst 7600 4565 7470 7717 7719
= 7321 6267
spec 6838 1 6839
refl 7317
law 7723
subst 7721 8 13 7722 7724
subst 7468 7598 7471 7720 7725
subst 7468 7471 7359 7597 7726
refl 7318
law 7728
subst 7467 7317 7359 7727 7729
subst 7354 7360 7352 7466 7730
subst 7353 7318 7352 7731 7729
+ 7349 7477
+ 7365 127
+ 7364 7734
+ 17 7735
+ 7736 7480
= 7737 1
+ 7344 7348
+ 7343 7739
+ 1 7740
+ 5 7741
+ 7363 7735
+ 7362 7743
+ 5 7744
+ 17 7745
= 7746 1
+ 5 7740
+ 1 7748
+ 17 7744
+ 5 7750
= 7751 8
= 7750 1
+ 5 7739
+ 7343 7754
+ 17 7743
+ 7362 7756
= 7757 7383
+ 17 7390
+ 7363 25
= 7759 7760
+ 5 113
= 7418 7762
all 7763
spec 34 5 1525
spec 7764 7344 7765
spec 7761 7348 7766
refl 7755
law 7768
subst 7758 7754 7350 7767 7769
+ 17 7383
+ 7362 25
= 7771 7772
spec 7764 7343 7765
spec 7773 7739 7774
subst 7753 7755 7351 7770 7775
refl 7749
law 7777
subst 7752 7748 7351 7776 7778
spec 7764 1 7765
spec 32 7740 7780
subst 7747 7749 7352 7779 7781
+ 7348 7477
+ 5 7783
+ 7735 7480
+ 17 7785
= 7786 25
= 7785 1
+ 7344 7347
+ 7343 7789
+ 1 7790
+ 7345 7791
+ 7363 7734
+ 7362 7793
+ 5 7794
+ 7364 7795
= 7796 1
+ 7345 7790
+ 1 7798
+ 7364 7794
+ 5 7800
= 7801 8
= 7800 1
+ 7345 7789
+ 7343 7804
+ 7364 7793
+ 7362 7806
= 7807 7383
+ 7364 7390
+ 7364 1
+ 7363 7810
= 7809 7811
+ 7403 1
+ 5 7813
= 7406 7814
all 7815
spec 34 7345 1525
spec 7816 7344 7817
spec 7812 7347 7818
refl 7805
law 7820
subst 7808 7804 7739 7819 7821
+ 7364 7383
+ 7362 7810
= 7823 7824
spec 7816 7343 7817
spec 7825 7789 7826
subst 7803 7805 7740 7822 7827
refl 7799
law 7829
subst 7802 7798 7740 7828 7830
+ 7364 8
+ 5 7810
= 7832 7833
spec 7816 1 7817
spec 7834 7790 7835
subst 7797 7799 7741 7831 7836
+ 7347 7477
+ 7345 7838
+ 7734 7480
+ 7364 7840
= 7841 7810
= 7840 1
+ 7344 112
+ 7343 7844
+ 1 7845
+ 7346 7846
+ 7363 127
+ 7362 7848
+ 5 7849
+ 7365 7850
= 7851 1
+ 7346 7845
+ 1 7853
+ 7365 7849
+ 5 7855
= 7856 8
= 7855 1
+ 7346 7844
+ 7343 7859
+ 7365 7848
+ 7362 7861
= 7862 7383
+ 7365 7390
+ 7363 7399
= 7864 7865
* 112 515
+ 7867 8
+ 7867 1
+ 5 7869
= 7868 7870
all 7871
spec 34 7346 1525
spec 7872 7344 7873
spec 7866 112 7874
refl 7860
law 7876
subst 7863 7859 7789 7875 7877
+ 7365 7383
+ 7362 7399
= 7879 7880
spec 7872 7343 7873
spec 7881 7844 7882
subst 7858 7860 7790 7878 7883
refl 7854
law 7885
subst 7857 7853 7790 7884 7886
+ 7365 8
+ 5 7399
= 7888 7889
spec 7872 1 7873
spec 7890 7845 7891
subst 7852 7854 7791 7887 7892
+ 112 7477
+ 7346 7894
+ 127 7480
+ 7365 7896
= 7897 7399
= 7896 1
+ 112 7476
+ 1 7900
+ 127 7479
+ 5 7902
= 7903 8
= 7902 1
+ 112 7344
+ 7343 7906
+ 127 7363
+ 7362 7908
= 7909 7383
spec 2802 7344 2803
refl 7907
law 7912
subst 7910 7906 7844 7911 7913
+ 127 7383
+ 7362 128
= 7915 7916
+ 225 8
+ 5 1653
= 7918 7919
all 7920
spec 34 112 1525
spec 7921 7343 7922
spec 7917 7344 7923
subst 7905 7907 7845 7914 7924
refl 7901
law 7926
subst 7904 7900 7845 7925 7927
spec 7921 1 7922
spec 2395 7476 7929
subst 7899 7901 7846 7928 7930
refl 7895
law 7932
subst 7898 7894 7846 7931 7933
+ 7734 1
+ 7365 128
= 7935 7936
+ 7867 5
+ 7938 1
= 7939 7868
all 7940
spec 23 7346 1525
spec 7941 112 7942
spec 7937 7477 7943
subst 7843 7895 7847 7934 7944
subst 7843 7847 7791 7893 7945
refl 7839
law 7947
subst 7842 7838 7791 7946 7948
+ 7735 1
+ 7364 7935
= 7950 7951
spec 7408 7347 7409
spec 7952 7477 7953
subst 7788 7839 7792 7949 7954
subst 7788 7792 7741 7837 7955
refl 7784
law 7957
subst 7787 7783 7741 7956 7958
+ 7736 1
+ 17 7950
= 7960 7961
spec 7420 7348 7421
spec 7962 7477 7963
subst 7738 7784 7742 7959 7964
subst 7738 7742 7352 7782 7965
+ 7349 7082
+ 7736 7334
= 7968 7960
= 7334 1
* 7470 1
* 7473 5
= 7972 1
* 7469 1
+ 55 7974
* 7472 5
+ 342 7976
= 7977 1
+ 1 7974
+ 5 7976
= 7980 8
= 7976 1
* 7342 1
+ 7983 7676
* 7361 5
* 567 5
+ 7985 7986
= 7987 1
+ 7343 7676
+ 7362 7986
= 7990 7383
* 567 1
= 7992 7689
spec 66 225 1525
spec 7993 1 7994
refl 7989
law 7996
subst 7991 7676 7344 7995 7997
+ 1 7986
= 7987 7999
= 7985 1
* 127 7344
* 225 7363
= 8003 1
* 1 127
* 8005 225
* 7346 1
* 5 7676
= 8007 8008
spec 86 1 1525
spec 85 127 8010
spec 8009 225 8011
* 127 1
* 8013 225
* 225 5
* 8015 567
= 8016 7689
= 7676 7344
spec 66 127 1525
spec 8018 1 8019
refl 8014
law 8021
subst 8017 8013 8005 8020 8022
= 1 8016
* 8015 1
* 225 59
= 8025 8026
* 7986 1
* 567 59
= 8028 8029
all 8030
spec 86 127 1525
spec 8031 1 8032
spec 8027 225 8033
subst 8024 8014 8002 8034 8022
subst 8004 8014 8006 8023 8035
subst 8004 8006 7343 8012 8036
* 127 7676
* 225 7986
= 8039 7676
refl 8038
law 8041
subst 8040 7676 7344 7995 8042
* 7361 1
* 225 7992
= 8044 8045
spec 8031 225 8032
spec 8046 1 8047
subst 8001 8038 8002 8043 8048
subst 8001 8002 7343 8037 8049
refl 7984
law 8051
subst 8000 7983 7343 8050 8052
subst 7988 7989 7476 7998 8053
* 7472 1
+ 8044 7992
= 8055 8056
* 7632 1
* 7402 1
+ 8059 59
= 8058 8060
all 8061
spec 80 7342 1525
spec 8062 225 8063
spec 8057 1 8064
subst 7982 7984 7476 8054 8065
refl 7979
law 8067
subst 7981 7974 7476 8066 8068
+ 1 7976
= 7977 8070
spec 56 1 1525
refl 7975
law 8073
subst 8071 55 1 8072 8074
subst 7978 7979 7477 8069 8075
* 7473 1
+ 55 8055
= 8077 8078
spec 7683 7469 7684
spec 8079 1 8080
subst 7973 7975 7477 8076 8081
= 7334 64
subst 8083 4565 7470 7717 7337
subst 7970 7971 7477 8082 8084
refl 7967
law 8086
subst 7969 7082 7477 8085 8087
+ 1 7334
= 7340 8089
= 7331 1
= 7331 2801
= 7330 1
= 7330 70
refl 7324
law 8095
subst 8094 4565 7470 7717 8096
subst 8093 7503 7356 7549 8097
refl 7325
law 8099
subst 8092 7324 7356 8098 8100
subst 8091 7386 7349 7424 8101
+ 7325 7082
refl 8103
law 8104
subst 8090 7325 7349 8102 8105
subst 7341 7967 7733 8088 8106
subst 7341 7733 7352 7966 8107
subst 7341 7352 7318 7732 8108
subst 7333 7082 17 7339 8109
subst 7323 7325 567 7329 8110
mp 7319 7320 8111
intro 8112
mp 7316 1525 8113
intro 8114
gen 8115
mp 7311 1525 8116
intro 8117
dne 8118
mp 7308 1525 8119
intro 8120
gen 8121
mp 317 7303 8122
intro 8123
dne 8124
mp 1014 7297 8125
intro 8126
intro 8127
intro 8128
gen 8129
gen 8130
gen 8131
gen 8132
gen 8133
mp 1024 7290 8134
intro 8135
* 127 112
+ 8137 17
* 1124 8138
+ 112 8139
= 8140 1
* 5 112
* 1 8142
* 17 112
* 1 8144
* 112 112
* 17 8146
* 1 8147
+ 17 8144
+ 5 8149
+ 8148 8150
+ 8145 8151
+ 8143 8152
+ 64 8153
* 5 8138
+ 8155 112
* 8156 223
+ 8157 17
= 1 8158
= 8158 1
+ 8148 8149
+ 8145 8161
+ 8143 8162
+ 64 8163
+ 8164 5
* 5 17
* 17 127
* 5 8167
* 112 127
* 5 8169
* 127 127
* 112 8171
* 5 8172
+ 112 8169
+ 8173 8174
+ 8170 8175
+ 8168 8176
+ 8166 8177
+ 8178 17
= 8179 1
+ 8163 5
+ 64 8181
+ 8177 17
+ 8166 8183
+ 8166 1
= 8184 8185
= 8183 1
+ 8162 5
+ 8143 8188
+ 8176 17
+ 8168 8190
+ 8168 1
= 8191 8192
= 8190 1
+ 8161 5
+ 8145 8195
+ 8175 17
+ 8170 8197
+ 8170 1
= 8198 8199
= 8197 1
+ 8149 5
+ 8148 8202
+ 8174 17
+ 8173 8204
+ 8173 1
= 8205 8206
= 8204 1
+ 5 8144
+ 17 8209
+ 112 25
+ 17 113
= 8211 8212
spec 2396 5 2397
spec 8213 8144 8214
+ 8144 5
+ 17 8216
+ 8169 17
+ 112 8218
= 8219 113
+ 8169 1
+ 1 8169
= 8221 8222
spec 15 8144 1525
spec 8223 5 8224
refl 8217
law 8226
subst 8220 8216 8209 8225 8227
+ 8174 1
+ 112 8221
= 8229 8230
spec 2418 8144 2419
spec 8231 5 8232
subst 8208 8217 8210 8228 8233
subst 8208 8210 8150 8215 8234
refl 8203
law 8236
subst 8207 8202 8150 8235 8237
+ 8175 1
+ 8173 8229
= 8239 8240
* 225 225
* 127 8242
* 17 8243
+ 8244 5
+ 8245 1
+ 8244 8
= 8246 8247
all 8248
spec 23 8148 1525
spec 8249 8149 8250
spec 8241 5 8251
subst 8201 8203 8151 8238 8252
refl 8196
law 8254
subst 8200 8195 8151 8253 8255
+ 8176 1
+ 8170 8239
= 8257 8258
* 17 7342
+ 8260 5
+ 8261 1
+ 8260 8
= 8262 8263
all 8264
spec 23 8145 1525
spec 8265 8161 8266
spec 8259 5 8267
subst 8194 8196 8152 8256 8268
refl 8189
law 8270
subst 8193 8188 8152 8269 8271
+ 8177 1
+ 8168 8257
= 8273 8274
* 112 225
* 17 8276
+ 8277 5
+ 8278 1
+ 8277 8
= 8279 8280
all 8281
spec 23 8143 1525
spec 8282 8162 8283
spec 8275 5 8284
subst 8187 8189 8153 8272 8285
refl 8182
law 8287
subst 8186 8181 8153 8286 8288
+ 8178 1
+ 8166 8273
= 8290 8291
+ 8216 1
+ 8144 8
= 8293 8294
all 8295
spec 23 64 1525
spec 8296 8163 8297
spec 8292 5 8298
subst 8180 8182 8154 8289 8299
= 8158 42
= 8157 1
+ 8145 17
+ 64 8303
* 8304 2452
+ 8170 112
+ 8166 8306
* 8307 2388
= 8308 1
+ 64 8143
+ 8310 8162
+ 8166 8168
+ 8312 1
+ 8166 8192
= 8313 8314
spec 8296 8143 8297
spec 8315 8162 8316
* 64 2452
* 8303 2452
+ 8318 8319
* 8166 2388
* 8306 2388
+ 8321 8322
= 8323 1
+ 8310 8319
+ 8312 8322
= 8326 8313
= 8322 1
+ 8145 8148
+ 8329 8149
+ 8170 8173
+ 8331 1
+ 8170 8206
= 8332 8333
spec 8265 8148 8266
spec 8334 8149 8335
* 8145 2452
* 17 2452
+ 8337 8338
* 8170 2388
* 112 2388
+ 8340 8341
= 8342 1
+ 8329 8338
+ 8331 8341
= 8345 8332
= 8341 1
+ 7516 8144
* 112 51
+ 8349 8169
= 8350 8222
spec 53 17 1525
refl 8348
law 8353
subst 8351 7516 17 8352 8354
* 112 341
+ 8349 847
= 8356 8357
* 127 8
* 127 5
+ 8360 8013
= 8359 8361
all 8362
spec 74 17 1525
spec 8363 51 8364
spec 8358 112 8365
subst 8347 8348 8149 8355 8366
refl 8344
law 8368
subst 8346 8338 8149 8367 8369
+ 1 8341
= 8342 8371
= 8340 1
* 8145 51
* 8145 112
+ 8374 8375
* 8170 51
* 8170 127
+ 8377 8378
= 8379 1
+ 8145 8375
+ 8170 8378
= 8382 8199
= 8378 1
* 8144 112
* 1 8385
* 8169 127
* 5 8387
= 8388 59
* 8169 1
* 112 8013
= 8390 8391
* 8360 1
* 127 59
= 8393 8394
all 8395
spec 86 17 1525
spec 8396 112 8397
spec 8392 112 8398
refl 8386
law 8400
subst 8389 8385 8147 8399 8401
* 8170 1
* 5 8390
= 8403 8404
spec 85 8144 8010
spec 8405 112 8406
subst 8384 8386 8148 8402 8407
refl 8381
law 8409
subst 8383 8375 8148 8408 8410
+ 1 8378
= 8379 8412
spec 53 8145 1525
refl 8376
law 8415
subst 8413 8374 8145 8414 8416
subst 8380 8381 8329 8411 8417
* 8170 341
+ 8377 8403
= 8419 8420
* 8260 8
* 8260 5
* 8260 1
+ 8423 8424
= 8422 8425
all 8426
spec 74 8145 1525
spec 8427 51 8428
spec 8421 112 8429
subst 8373 8376 8329 8418 8430
refl 8339
law 8432
subst 8372 8337 8329 8431 8433
subst 8343 8344 8330 8370 8434
* 8306 1
+ 8403 847
= 8436 8437
* 8261 1
+ 8424 59
= 8439 8440
all 8441
spec 80 8145 1525
spec 8442 17 8443
spec 8438 2452 8444
subst 8328 8339 8330 8435 8445
subst 8328 8330 8162 8336 8446
refl 8325
law 8448
subst 8327 8319 8162 8447 8449
+ 1 8322
= 8323 8451
= 8321 1
* 64 51
* 64 112
+ 8454 8455
* 8166 51
* 8166 127
+ 8457 8458
= 8459 1
+ 64 8455
+ 8166 8458
= 8462 8185
* 8166 1
* 5 70
= 8464 8465
spec 85 5 8010
spec 8466 112 8467
refl 8461
law 8469
subst 8463 8455 8143 8468 8470
+ 1 8458
= 8459 8472
spec 53 64 1525
refl 8456
law 8475
subst 8473 8454 64 8474 8476
subst 8460 8461 8310 8471 8477
* 8166 341
+ 8457 8464
= 8479 8480
* 8144 8
* 8144 5
* 8144 1
+ 8483 8484
= 8482 8485
all 8486
spec 74 64 1525
spec 8487 51 8488
spec 8481 112 8489
subst 8453 8456 8310 8478 8490
refl 8320
law 8492
subst 8452 8318 8310 8491 8493
subst 8324 8325 8311 8450 8494
* 8307 1
+ 8464 8436
= 8496 8497
* 8216 1
+ 8484 59
= 8499 8500
all 8501
spec 80 64 1525
spec 8502 8303 8503
spec 8498 2452 8504
subst 8309 8320 8311 8495 8505
subst 8309 8311 8164 8317 8506
* 8304 246
* 8307 223
= 8509 8496
= 223 1
spec 2802 51 2803
= 1 2400
= 2400 1
= 7695 193
add0 112
law 8516
refl 2484
law 8518
subst 8515 2483 112 8517 8519
addS 112 0
law 8521
subst 8514 2484 246 8520 8522
refl 2479
law 8524
subst 8513 2479 246 8523 8525
subst 8511 2479 2452 8512 8526
refl 8508
law 8528
subst 8510 246 2452 8527 8529
* 1 223
= 8157 8531
= 8156 1
+ 64 8145
+ 8534 17
+ 8166 8170
+ 8536 1
+ 8166 8199
= 8537 8538
spec 8296 8145 8297
spec 8539 17 8540
= 8156 2475
= 8155 1
* 1 8209
* 5 25
+ 8166 59
= 8545 8546
spec 73 5 7567
spec 8547 8144 8548
= 8155 59
= 8138 1
= 8138 42
= 8013 8005
spec 66 112 1525
spec 8553 17 8554
refl 993
law 8556
subst 8552 903 8144 8555 8557
subst 8551 8216 8209 8225 8558
refl 996
law 8560
subst 8550 993 8209 8559 8561
subst 8543 8544 8534 8549 8562
refl 997
law 8564
subst 8542 996 8534 8563 8565
subst 8533 8535 8304 8541 8566
refl 998
law 8568
subst 8532 997 8304 8567 8569
subst 8302 8508 8305 8530 8570
subst 8302 8305 8164 8507 8571
refl 999
law 8573
subst 8301 998 8164 8572 8574
subst 8160 8165 8154 8300 8575
subst 8159 999 8154 8576 8574
+ 8148 8209
+ 8145 8578
+ 8143 8579
+ 64 8580
+ 17 8581
+ 17 8169
+ 8173 8583
+ 8170 8584
+ 8168 8585
+ 8166 8586
+ 112 8587
= 8588 1
+ 17 8580
+ 64 8590
+ 112 8586
+ 8166 8592
= 8593 8185
= 8592 1
+ 17 8579
+ 8143 8596
+ 112 8585
+ 8168 8598
= 8599 8192
= 8598 1
+ 17 8578
+ 8145 8602
+ 112 8584
+ 8170 8604
= 8605 8199
= 8604 1
+ 8148 8210
+ 112 8583
+ 8173 8609
= 8610 8206
refl 8608
law 8612
subst 8611 8210 8150 8215 8613
+ 112 8206
+ 8173 113
= 8615 8616
spec 2396 8148 2397
spec 8617 8209 8618
subst 8607 8608 8151 8614 8619
refl 8603
law 8621
subst 8606 8602 8151 8620 8622
+ 112 8199
+ 8170 113
= 8624 8625
spec 2396 8145 2397
spec 8626 8578 8627
subst 8601 8603 8152 8623 8628
refl 8597
law 8630
subst 8600 8596 8152 8629 8631
+ 112 8192
+ 8168 113
= 8633 8634
spec 2396 8143 2397
spec 8635 8579 8636
subst 8595 8597 8153 8632 8637
refl 8591
law 8639
subst 8594 8590 8153 8638 8640
+ 112 8185
+ 8166 113
= 8642 8643
spec 2396 64 2397
spec 8644 8580 8645
subst 8589 8591 8154 8641 8646
= 8140 113
= 8139 1
* 1 112
+ 1 8650
+ 51 8651
* 8652 8209
* 5 127
+ 5 8654
+ 51 8655
* 8656 8583
= 8657 1
+ 8143 8329
+ 64 8659
+ 8209 8660
+ 8168 8331
+ 8166 8662
+ 8583 8663
= 8664 1
+ 8148 8144
+ 8145 8666
+ 8143 8667
+ 64 8668
+ 5 8669
+ 8173 8169
+ 8170 8671
+ 8168 8672
+ 8166 8673
+ 17 8674
= 8675 1
+ 5 8668
+ 64 8677
+ 17 8673
+ 8166 8679
= 8680 8185
= 8679 1
+ 5 8667
+ 8143 8683
+ 17 8672
+ 8168 8685
= 8686 8192
= 8685 1
+ 5 8666
+ 8145 8689
+ 17 8671
+ 8170 8691
= 8692 8199
+ 17 8206
+ 8173 25
= 8694 8695
spec 7764 8148 7765
spec 8696 8144 8697
refl 8690
law 8699
subst 8693 8689 8578 8698 8700
+ 17 8199
+ 8170 25
= 8702 8703
spec 7764 8145 7765
spec 8704 8666 8705
subst 8688 8690 8579 8701 8706
refl 8684
law 8708
subst 8687 8683 8579 8707 8709
+ 17 8192
+ 8168 25
= 8711 8712
spec 7764 8143 7765
spec 8713 8667 8714
subst 8682 8684 8580 8710 8715
refl 8678
law 8717
subst 8681 8677 8580 8716 8718
+ 17 8185
+ 8166 25
= 8720 8721
spec 7764 64 7765
spec 8722 8668 8723
subst 8676 8678 8581 8719 8724
+ 8144 8660
+ 5 8726
+ 8169 8663
+ 17 8728
= 8729 25
= 8728 1
+ 8144 8659
+ 64 8732
+ 8169 8662
+ 8166 8734
= 8735 8185
= 8734 1
+ 8144 8329
+ 8143 8738
+ 8169 8331
+ 8168 8740
= 8741 8192
= 8740 1
+ 8144 8148
+ 8145 8744
+ 8169 8173
+ 8170 8746
= 8747 8199
spec 8223 8148 8224
refl 8745
law 8750
subst 8748 8744 8666 8749 8751
+ 8169 8199
+ 8170 8221
= 8753 8754
+ 7342 8
+ 7342 1
+ 5 8757
= 8756 8758
all 8759
spec 34 8144 1525
spec 8760 8145 8761
spec 8755 8148 8762
subst 8743 8745 8667 8752 8763
refl 8739
law 8765
subst 8742 8738 8667 8764 8766
+ 8169 8192
+ 8168 8221
= 8768 8769
spec 8760 8143 8761
spec 8770 8329 8771
subst 8737 8739 8668 8767 8772
refl 8733
law 8774
subst 8736 8732 8668 8773 8775
+ 8169 8185
+ 8166 8221
= 8777 8778
spec 8760 64 8761
spec 8779 8659 8780
subst 8731 8733 8669 8776 8781
refl 8727
law 8783
subst 8730 8726 8669 8782 8784
+ 8583 1
+ 17 8221
= 8786 8787
spec 7420 8144 7421
spec 8788 8660 8789
subst 8665 8727 8670 8785 8790
subst 8665 8670 8581 8725 8791
* 51 8209
* 8651 8209
+ 8793 8794
* 51 8583
* 8655 8583
+ 8796 8797
= 8798 1
+ 8209 8794
+ 8583 8797
= 8801 8786
= 8797 1
+ 8143 8148
+ 8534 8804
+ 8168 8173
+ 8536 8806
= 8807 1
+ 8145 8804
+ 64 8809
+ 8170 8806
+ 8166 8811
= 8812 8185
+ 8170 8192
+ 8168 8199
= 8814 8815
+ 8260 1
+ 5 8817
= 8263 8818
all 8819
spec 34 8145 1525
spec 8820 8143 8821
spec 8816 8148 8822
refl 8810
law 8824
subst 8813 8809 8659 8823 8825
spec 8539 8804 8540
subst 8808 8810 8660 8826 8827
* 8650 8209
+ 8544 8829
* 5 8583
* 8654 8583
+ 8831 8832
= 8833 1
+ 8534 8829
+ 8536 8832
= 8836 8537
= 8832 1
* 8650 5
* 8650 8144
+ 8839 8840
* 8654 17
* 8654 8169
+ 8842 8843
= 8844 1
+ 8143 8840
+ 8168 8843
= 8847 8192
= 8843 1
* 112 8144
* 1 8850
* 127 8169
* 5 8852
= 8853 59
= 8852 1
* 903 112
* 8137 127
= 8857 8005
refl 8856
law 8859
subst 8858 903 8144 8555 8860
= 1 8857
* 8137 1
* 127 847
= 8863 8864
all 8027
spec 86 112 1525
spec 8866 17 8867
spec 8865 112 8868
subst 8862 8856 8850 8869 8860
subst 8855 8856 8385 8861 8870
subst 8855 8385 8147 8399 8871
refl 8851
law 8873
subst 8854 8850 8147 8872 8874
* 8654 1
* 5 8013
= 8876 8877
spec 85 112 8010
spec 8878 8144 8879
subst 8849 8851 8148 8875 8880
refl 8846
law 8882
subst 8848 8840 8148 8881 8883
+ 1 8843
= 8844 8885
= 8842 1
* 1 148
* 5 146
= 8889 59
spec 8553 5 8554
refl 8888
law 8892
subst 8890 148 8142 8891 8893
spec 8878 5 8879
subst 8887 8888 8143 8894 8895
refl 8841
law 8897
subst 8886 8839 8143 8896 8898
subst 8845 8846 8804 8884 8899
* 8654 25
+ 8842 8876
= 8901 8902
* 17 225
* 8904 8
* 8904 5
* 8904 1
+ 8906 8907
= 8905 8908
all 8909
spec 74 8650 1525
spec 8910 5 8911
spec 8903 8144 8912
subst 8838 8841 8804 8900 8913
refl 8835
law 8915
subst 8837 8829 8804 8914 8916
+ 1 8832
= 8833 8918
refl 8830
law 8920
subst 8919 8544 8534 8549 8921
subst 8834 8835 8805 8917 8922
* 8655 1
+ 59 8876
= 8924 8925
spec 79 8650 7593
spec 8926 8209 8927
subst 8803 8830 8805 8923 8928
subst 8803 8805 8660 8828 8929
refl 8800
law 8931
subst 8802 8794 8660 8930 8932
+ 1 8797
= 8798 8934
= 8796 1
* 51 8144
+ 342 8937
* 51 8169
+ 3601 8939
= 8940 1
+ 5 8937
+ 17 8939
= 8943 25
spec 56 8144 1525
refl 8942
law 8946
subst 8944 8937 8144 8945 8947
+ 1 8939
= 8940 8949
spec 56 5 1525
refl 8938
law 8952
subst 8950 342 5 8951 8953
subst 8941 8942 8209 8948 8954
* 51 25
+ 3601 55
= 8956 8957
* 51 8
+ 342 55
= 8959 8960
all 8961
spec 74 51 1525
spec 8962 5 8963
spec 8958 8144 8964
subst 8936 8938 8209 8955 8965
refl 8795
law 8967
subst 8935 8793 8209 8966 8968
subst 8799 8800 8661 8933 8969
* 8656 1
+ 55 8924
= 8971 8972
spec 7683 8651 7684
spec 8973 8209 8974
subst 8658 8795 8661 8970 8975
subst 8658 8661 8581 8792 8976
* 8652 993
* 8656 8138
= 8979 8971
refl 8978
law 8981
subst 8980 993 8209 8559 8982
* 1 8138
= 8139 8984
= 1124 1
+ 8651 51
+ 8655 51
= 8988 1
+ 51 8650
+ 1 8990
+ 5 341
+ 51 8
= 8992 8993
spec 34 1 1525
spec 33 51 8995
spec 8994 8650 8996
+ 8650 51
+ 1 8998
+ 8654 51
+ 5 9000
= 9001 8
+ 8654 1
+ 1 8654
= 9003 9004
spec 15 8650 1525
spec 9005 51 9006
refl 8999
law 9008
subst 9002 8998 8990 9007 9009
+ 8655 1
+ 5 9003
= 9011 9012
spec 22 8650 7463
spec 9013 51 9014
subst 8989 8999 8991 9010 9015
subst 8989 8991 8652 8997 9016
s 8651
= 1 8988
+ 8651 0
s 9020
+ 8655 0
s 9022
= 9023 193
add0 8651
law 9025
refl 9021
law 9027
subst 9024 9020 8651 9026 9028
addS 8651 0
law 9030
subst 8989 9021 9018 9029 9031
refl 8987
law 9033
subst 9019 8987 9018 9032 9034
= 1124 193
= 231 1
* 2452 1
* 2388 5
= 9039 1
+ 55 847
+ 342 8360
= 9042 1
+ 1 847
+ 5 8360
= 9045 8
spec 8553 1 8554
refl 9044
law 9048
subst 9046 847 8650 9047 9049
+ 1 8360
= 9042 9051
refl 9041
law 9053
subst 9052 55 1 8072 9054
subst 9043 9044 8651 9050 9055
* 2388 1
+ 55 8013
= 9057 9058
spec 7683 112 7684
spec 9059 1 9060
subst 9040 9041 8651 9056 9061
= 231 64
refl 251
law 9064
subst 9063 246 2452 8527 9065
subst 9037 9038 8651 9062 9066
refl 992
law 9068
subst 9036 251 8651 9067 9069
subst 8986 9018 8987 9035 9070
subst 8986 8987 8652 9017 9071
refl 994
law 9073
subst 8985 992 8652 9072 9074
subst 8649 8978 8653 8983 9075
subst 8649 8653 8581 8977 9076
refl 995
law 9078
subst 8648 994 8581 9077 9079
subst 8141 8582 8154 8647 9080
subst 8141 8154 999 8577 9081
gen 9082
gen 9083
gen 9084
gen 9085
mp 1004 8136 9086
intro 9087
imp 973 6867
all 9089
imp 9090 89
all 9091
imp 9092 89
imp 204 9093
all 9094
spec 9094 1 1525
spec 92 1 1525
mp 92 9096 9097
intro 9098
imp 263 6867
all 9100
imp 9101 89
all 9102
imp 9103 89
imp 219 9104
imp 9094 9105
all 9106
= 7 0
imp 9108 89
all 9109
imp 9110 89
imp 9111 982
all 9112
imp 9113 89
all 9114
imp 9115 89
imp 97 9116
ind 9094
* 6 112
s 9119
* 9120 1
* 279 0
s 9122
= 9121 9123
imp 9124 89
all 9125
imp 9126 89
imp 9111 9127
all 9128
spec 9114 0 1525
spec 181 1 1525
imp 97 186
imp 6113 9132
= 419 17
imp 9134 89
all 9135
imp 9136 89
imp 108 6153
imp 9137 9138
all 9139
spec 125 193 1525
spec 9140 0 9141
spec 9133 1 9142
mp 9111 9143 1525
mp 97 9144 2856
mp 180 9131 9145
intro 9146
dne 9147
intro 9148
gen 9149
mp 9129 9130 9150
intro 9151
intro 9152
mp 9117 9118 9153
spec 6801 5 6802
mp 102 9155 6804
mp 219 9156 1525
mp 204 1525 9157
= 7 223
imp 9159 89
all 9160
imp 9161 89
* 6262 17
s 9163
= 6877 9164
imp 9165 89
all 9166
imp 9167 89
imp 9162 9168
all 9169
imp 9170 89
all 9171
imp 9172 89
* 934 5
= 9174 7083
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
all 9179
= 113 112
imp 9181 89
all 9182
imp 9183 89
* 1048 5
= 9185 7095
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
all 9190
imp 9191 89
imp 6860 9192
imp 7021 9193
imp 6260 9194
imp 6253 9195
imp 5778 6310
imp 838 9197
all 9198
* 1143 5
s 7121
= 9200 9201
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
imp 219 9208
imp 6391 9209
imp 9199 9210
imp 6306 9211
all 9212
= 341 515
imp 9214 89
all 9215
imp 9216 89
= 59 655
imp 9218 89
all 9219
imp 9220 89
imp 918 9221
imp 838 9222
all 9223
* 1175 5
* 3801 1
s 9226
= 9225 9227
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 219 9234
imp 929 9235
imp 9224 9236
imp 9217 9237
all 9238
all 9239
spec 950 112 1525
spec 9240 17 9241
spec 9213 17 9242
spec 9196 5 9243
mp 914 9244 1525
mp 925 9245 1525
spec 92 17 1525
mp 9184 9246 9247
mp 1196 9248 1525
= 7 226
imp 9250 89
all 9251
imp 9252 89
* 7226 17
s 9254
= 7258 9255
imp 9256 89
all 9257
imp 9258 89
imp 9253 9259
all 9260
imp 9261 89
all 9262
imp 9263 89
= 7 568
imp 9265 89
all 9266
imp 9267 89
* 6550 1
* 6581 17
s 9270
= 9269 9271
imp 9272 89
all 9273
imp 9274 89
imp 9268 9275
all 9276
imp 9277 89
all 9278
imp 9279 89
* 127 9255
+ 9281 17
* 7226 9282
s 9283
= 7258 9284
imp 9285 89
all 9286
imp 9287 89
imp 9253 9288
all 9289
* 17 7083
+ 9291 1
spec 9278 9292 1525
* 1175 1
= 9294 5
imp 9295 89
all 9296
imp 9297 89
s 7334
* 6931 9299
* 112 9299
+ 9301 5
* 6262 9302
s 9303
= 1 9284
* 7226 1
s 9306
* 127 9307
+ 9308 1
* 7226 9309
s 9310
* 7228 9307
= 9311 9312
* 6581 1
s 9314
* 5 9315
+ 9316 1
* 6581 9317
s 9318
* 6581 5
s 9320
* 9321 9315
= 9319 9322
all 9323
spec 961 6262 1525
spec 9324 112 9325
spec 9313 5 9326
refl 9304
law 9328
subst 9305 9304 9300 9327 9329
= 1 127
imp 9331 89
* 7228 9255
= 7258 9333
imp 9334 89
all 9335
imp 9336 89
* 6581 225
s 9338
= 9294 9339
imp 9340 89
all 9341
imp 9342 89
* 9339 5
= 9294 9344
imp 9345 89
all 9346
imp 9347 89
imp 9343 9348
= 7178 17
imp 9350 89
all 9351
imp 9352 89
= 7178 69
imp 9354 89
all 9355
imp 9356 89
imp 9353 9357
all 9358
* 193 567
s 9360
spec 858 9361 1525
spec 9359 6931 9362
spec 9349 9299 9363
= 7 225
imp 9365 89
all 9366
imp 9367 89
= 9269 9339
imp 9369 89
all 9370
imp 9371 89
imp 7255 9372
spec 9373 1 1525
spec 210 1 1525
spec 209 127 9375
spec 861 1 1525
spec 860 127 9377
mp 9253 9378 1525
mp 5630 9376 9379
mp 9332 9380 1525
mp 9368 9374 9381
mp 7262 9364 9382
mp 9337 1525 9383
intro 9384
* 6581 112
s 9386
* 9339 9387
= 9269 9388
imp 9389 89
all 9390
imp 9391 89
= 1 5
refl 1
law 9394
subst 9393 1 127 1525 9395
* 568 655
s 9397
* 9398 1
= 9399 5
imp 9400 89
all 9401
imp 9402 89
* 9299 6931
= 1 9333
* 7228 1
* 1 7228
= 9406 9407
spec 66 6931 1525
spec 9408 9299 9409
refl 9300
law 9411
subst 9405 9300 9404 9410 9412
* 3752 1
= 9414 9255
imp 9415 89
all 9416
imp 9417 89
= 9399 9387
imp 9419 89
all 9420
imp 9421 89
* 9387 5
= 9399 9423
imp 9424 89
all 9425
imp 9426 89
imp 9422 9427
* 516 558
s 9429
* 9430 1
= 9431 17
imp 9432 89
all 9433
imp 9434 89
= 9431 69
imp 9436 89
all 9437
imp 9438 89
imp 9435 9439
all 9440
spec 858 3697 1525
spec 9441 9299 9442
spec 9428 6931 9443
* 3697 17
= 9445 9299
spec 9416 17 1525
mp 9446 9447 1525
intro 9448
mp 9418 9444 9449
subst 9403 9404 9300 9413 9450
subst 9392 127 1 9396 9451
mp 9337 1525 9452
intro 9453
mp 9332 9385 9454
intro 9455
dne 9456
subst 9298 9300 9304 9330 9457
intro 9458
gen 9459
mp 9290 9293 9460
intro 9461
mp 9280 1525 9462
intro 9463
gen 9464
mp 9177 1525 9465
intro 9466
dne 9467
mp 9264 1525 9468
intro 9469
gen 9470
mp 9180 9249 9471
intro 9472
dne 9473
mp 9173 1525 9474
intro 9475
gen 9476
mp 9092 9158 9477
intro 9478
dne 9479
intro 9480
intro 9481
gen 9482
mp 9107 9154 9483
mp 9095 9099 9484
intro 9485
intro 9486
gen 9487
gen 9488
mp 991 9088 9489
intro 9490
s 148
* 17 9492
+ 9493 5
* 112 9494
s 9495
= 9496 1
* 17 17
* 5 9498
* 1 9499
* 1 17
+ 9501 8166
+ 9500 9502
+ 51 9503
s 903
* 9505 9492
= 1 9506
= 9506 1
+ 51 8166
+ 51 9501
* 9509 9510
+ 51 8144
+ 51 8142
* 9512 9513
= 9514 1
+ 9500 8166
+ 9510 9516
* 5 8147
+ 9518 8144
+ 9513 9519
= 9520 1
+ 9501 9516
+ 51 9522
+ 8142 9519
+ 51 9524
= 9525 341
+ 9518 1
+ 8142 9527
+ 8142 1
+ 9518 9529
= 9528 9530
+ 8167 8
+ 8167 1
+ 5 9533
= 9532 9534
all 9535
spec 34 9501 1525
spec 9536 9500 9537
spec 9531 8166 9538
refl 9523
law 9540
subst 9526 9522 9503 9539 9541
+ 9513 1
+ 51 9529
= 9543 9544
+ 7679 1
= 9546 8993
all 9547
spec 23 51 1525
spec 9548 9501 9549
spec 9545 9516 9550
subst 9521 9523 9504 9542 9551
* 51 9510
* 8166 9510
+ 9553 9554
* 51 9513
* 8144 9513
+ 9556 9557
= 9558 1
+ 9510 9554
+ 9513 9557
= 9561 9543
= 9557 1
+ 8166 9500
+ 8144 1
+ 1 8144
= 9565 9566
spec 15 8166 1525
spec 9567 9500 9568
* 8166 9501
+ 8457 9570
* 8144 51
* 8144 8142
+ 9572 9573
= 9574 1
+ 8166 9570
+ 8144 9573
= 9577 9565
= 9573 1
* 1 9498
* 5 9580
* 5 8146
* 17 9582
= 9583 1
* 64 9498
spec 8466 9498 8467
* 59 9498
* 69 8146
* 1 8146
= 9588 9589
= 70 9501
spec 66 5 1525
spec 9591 1 9592
refl 9587
law 9594
subst 9590 59 64 9593 9595
= 1 9588
* 148 1
* 112 59
= 9598 9599
all 9600
spec 86 5 1525
spec 9601 1 9602
spec 84 9498 9603
subst 9597 9587 9581 9604 9595
subst 9584 9587 9585 9596 9605
subst 9584 9585 9500 9586 9606
* 17 9501
* 5 9608
* 112 8142
* 17 9610
= 9611 70
= 9610 1
* 9501 17
* 8142 1
* 5 847
= 9615 9616
spec 85 17 8010
spec 9617 17 9618
* 70 17
* 148 112
= 9621 8650
= 847 8650
spec 66 17 1525
spec 9623 1 9624
refl 9620
law 9626
subst 9622 70 9501 9625 9627
= 1 9621
spec 8396 1 8397
spec 9600 17 9630
subst 9629 9620 9608 9631 9627
subst 9613 9620 9614 9628 9632
subst 9613 9614 9580 9619 9633
refl 9609
law 9635
subst 9612 9608 9580 9634 9636
* 17 847
= 8484 9638
spec 9601 17 9602
spec 9639 9501 9640
subst 9579 9609 9581 9637 9641
subst 9579 9581 9500 9607 9642
refl 9576
law 9644
subst 9578 9570 9500 9643 9645
+ 1 9573
= 9574 9647
spec 53 8166 1525
refl 9571
law 9650
subst 9648 8457 8166 9649 9651
subst 9575 9576 9564 9646 9652
* 8144 341
+ 9572 8484
= 9654 9655
* 8169 8
* 8169 5
+ 9658 8390
= 9657 9659
all 9660
spec 74 8166 1525
spec 9661 51 9662
spec 9656 9501 9663
subst 9563 9571 9564 9653 9664
subst 9563 9564 9516 9569 9665
refl 9560
law 9667
subst 9562 9554 9516 9666 9668
+ 1 9557
= 9558 9670
= 9556 1
* 51 51
* 51 9501
+ 9673 9674
* 51 8142
+ 9673 9676
= 9677 1
+ 51 9674
+ 51 9676
= 9680 341
spec 56 9501 1525
refl 9679
law 9683
subst 9681 9674 9501 9682 9684
+ 1 9676
= 9677 9686
spec 56 51 1525
refl 9675
law 9689
subst 9687 9673 51 9688 9690
subst 9678 9679 9510 9685 9691
* 51 341
+ 9673 55
= 9693 9694
spec 8962 51 8963
spec 9695 9501 9696
subst 9672 9675 9510 9692 9697
refl 9555
law 9699
subst 9671 9553 9510 9698 9700
subst 9559 9560 9517 9669 9701
* 9512 1
+ 55 8484
= 9703 9704
spec 7683 8166 7684
spec 9705 9510 9706
subst 9515 9555 9517 9702 9707
subst 9515 9517 9504 9552 9708
* 9509 952
* 9512 9492
= 9711 9703
= 9492 1
+ 9501 51
+ 1 8142
= 9529 9715
spec 15 9501 1525
spec 9716 51 9717
s 9501
+ 8142 51
= 1 9720
= 9720 1
+ 9501 0
s 9723
+ 8142 0
s 9725
= 9726 193
add0 9501
law 9728
refl 9724
law 9730
subst 9727 9723 9501 9729 9731
addS 9501 0
law 9733
subst 9722 9724 9719 9732 9734
refl 9714
law 9736
subst 9721 9714 9719 9735 9737
= 9492 193
refl 952
law 9740
subst 9739 70 9501 9625 9741
subst 9713 9719 9714 9738 9742
subst 9713 9714 9510 9718 9743
refl 9710
law 9745
subst 9712 952 9510 9744 9746
* 1 9492
= 9506 9748
= 9505 1
+ 8166 51
spec 9567 51 9568
s 8166
+ 8144 51
= 1 9754
= 9754 1
+ 8166 0
s 9757
+ 8144 0
s 9759
= 9760 193
add0 8166
law 9762
refl 9758
law 9764
subst 9761 9757 8166 9763 9765
addS 8166 0
law 9767
subst 9756 9758 9753 9766 9768
refl 9751
law 9770
subst 9755 9751 9753 9769 9771
= 9505 193
spec 9623 5 9624
refl 957
law 9775
subst 9773 69 8166 9774 9776
subst 9750 9753 9751 9772 9777
subst 9750 9751 9509 9752 9778
refl 958
law 9780
subst 9749 957 9509 9779 9781
subst 9508 9710 9511 9747 9782
subst 9508 9511 9504 9709 9783
subst 9507 958 9504 9784 9781
+ 9503 51
+ 8142 8144
+ 9518 9787
+ 9788 51
= 9789 1
+ 51 9502
+ 9500 9791
+ 9518 341
+ 51 9527
= 9793 9794
* 17 8172
+ 9796 8
+ 9796 1
+ 5 9798
= 9797 9799
all 9800
spec 34 9500 1525
spec 9801 51 9802
spec 9795 9502 9803
+ 9502 51
+ 9500 9805
+ 9787 51
+ 9518 9807
= 9808 9527
= 9807 1
+ 9501 9509
+ 8142 341
= 9812 9544
spec 9536 51 9537
spec 9813 8166 9814
+ 9501 9751
+ 8142 9754
= 9817 9529
refl 9816
law 9819
subst 9818 9751 9509 9752 9820
+ 9787 1
+ 8142 9565
= 9822 9823
+ 8167 5
+ 9825 1
= 9826 9532
all 9827
spec 23 9501 1525
spec 9828 8166 9829
spec 9824 51 9830
subst 9810 9816 9811 9821 9831
subst 9810 9811 9791 9815 9832
refl 9806
law 9834
subst 9809 9805 9791 9833 9835
+ 9788 1
+ 9518 9822
= 9837 9838
+ 9796 5
+ 9840 1
= 9841 9797
all 9842
spec 23 9500 1525
spec 9843 9502 9844
spec 9839 51 9845
subst 9790 9806 9792 9836 9846
subst 9790 9792 9504 9804 9847
s 9503
= 1 9789
+ 9503 0
s 9851
+ 9788 0
s 9853
= 9854 193
add0 9503
law 9856
refl 9852
law 9858
subst 9855 9851 9503 9857 9859
addS 9503 0
law 9861
subst 9790 9852 9849 9860 9862
refl 9786
law 9864
subst 9850 9786 9849 9863 9865
= 9496 193
= 9495 1
* 1 8166
+ 9869 5
+ 1 9870
* 17 9871
* 5 8144
+ 9873 17
+ 5 9874
* 112 9875
= 9876 1
* 17 9870
+ 70 9878
* 112 9874
+ 148 9880
= 9881 1
+ 9501 9878
+ 8142 9880
= 9884 9529
= 9880 1
* 17 9869
+ 9887 69
* 112 9873
+ 9889 903
= 9890 1
+ 9500 69
+ 9518 903
= 9893 9527
refl 9892
law 9895
subst 9894 69 8166 9774 9896
+ 1 903
= 9890 9898
= 9889 1
* 17 8166
* 1 9901
* 5 8850
= 9903 59
= 8850 1
* 8166 17
spec 9639 17 9640
* 69 17
= 8856 8650
refl 9908
law 9910
subst 9909 69 8166 9774 9911
= 1 8856
* 903 1
* 112 70
= 9914 9915
spec 8396 5 8397
spec 9916 17 9917
subst 9913 9908 9901 9918 9911
subst 9905 9908 9906 9912 9919
subst 9905 9906 9499 9907 9920
refl 9902
law 9922
subst 9904 9901 9499 9921 9923
* 9501 8166
spec 9617 8166 9618
* 70 8166
* 148 8144
= 9928 8145
refl 9927
law 9930
subst 9929 70 9501 9625 9931
= 1 9928
spec 9600 8166 9630
subst 9933 9927 9887 9934 9931
subst 9900 9927 9925 9932 9935
subst 9900 9925 9902 9926 9936
subst 9900 9902 9500 9924 9937
refl 9888
law 9939
subst 9899 9887 9500 9938 9940
subst 9891 9892 9516 9897 9941
+ 9873 1
* 112 9943
+ 9889 847
= 9944 9945
spec 8363 9869 8364
spec 9946 5 9947
subst 9886 9888 9516 9942 9948
refl 9883
law 9950
subst 9885 9878 9516 9949 9951
+ 1 9880
= 9881 9953
refl 9879
law 9955
subst 9954 70 9501 9625 9956
subst 9882 9883 9522 9952 9957
spec 8363 1 8364
spec 7529 9870 9959
subst 9877 9879 9522 9958 9960
subst 9877 9522 9503 9539 9961
= 9495 847
= 9494 1
+ 9870 1
+ 9874 5
= 9966 1
+ 9869 13
+ 9873 8
+ 5 9943
= 9969 9970
* 17 8169
+ 9972 8
+ 9972 1
+ 5 9974
= 9973 9975
all 9976
spec 34 9869 1525
spec 9977 1 9978
spec 9971 5 9979
+ 9869 8
+ 9873 18
= 9982 9943
refl 9981
law 9984
subst 9983 8 13 7722 9985
+ 9874 1
+ 9873 25
= 9987 9988
+ 9972 5
+ 9990 1
= 9991 9973
all 9992
spec 23 9869 1525
spec 9993 5 9994
spec 9989 1 9995
subst 9967 9981 9968 9986 9996
subst 9967 9968 9871 9980 9997
= 9494 13
= 9493 1
* 5 9510
* 17 9513
= 10002 1
+ 5 9869
spec 6838 9869 6839
* 5 9501
+ 7513 10006
* 17 8142
+ 7516 10008
= 10009 1
+ 5 10006
+ 17 10008
= 10012 25
= 10008 1
* 64 17
spec 8466 17 8467
* 59 17
* 69 112
= 10018 8650
refl 10017
law 10020
subst 10019 59 64 9593 10021
= 1 10018
spec 84 17 9603
subst 10023 10017 10006 10024 10021
subst 10014 10017 10015 10022 10025
subst 10014 10015 9869 10016 10026
refl 10011
law 10028
subst 10013 10006 9869 10027 10029
+ 1 10008
= 10009 10031
refl 10007
law 10033
subst 10032 7513 5 7539 10034
subst 10010 10011 10004 10030 10035
spec 7546 9501 7547
subst 10003 10007 10004 10036 10037
subst 10003 10004 9870 10005 10038
= 9493 70
refl 953
law 10041
subst 10040 952 9510 9744 10042
subst 10000 10001 9870 10039 10043
refl 954
law 10045
subst 9999 953 9870 10044 10046
subst 9964 9965 9871 9998 10047
refl 955
law 10049
subst 9963 954 9871 10048 10050
subst 9868 9872 9503 9962 10051
refl 956
law 10053
subst 9867 955 9503 10052 10054
subst 9497 9849 9786 9866 10055
subst 9497 9786 9504 9848 10056
subst 9497 9504 958 9785 10057
gen 10058
gen 10059
gen 10060
mp 962 9491 10061
intro 10062
* 5926 5
* 3697 1
s 10065
= 10064 10066
imp 10067 89
all 10068
imp 10069 89
imp 10070 89
all 10071
imp 10072 89
= 58 225
imp 10074 89
all 10075
spec 6259 193 1525
spec 490 1 1525
mp 490 10077 10078
= 113 127
imp 10080 89
all 10081
imp 10082 89
imp 1094 186
imp 6075 10084
spec 9140 17 9141
spec 10085 112 10086
+ 193 5
= 10088 17
spec 971 5 1525
+ 6 17
= 10091 1
+ 51 13
+ 168 5
= 1 10094
= 10094 1
+ 2450 5
= 10097 1
+ 51 18
= 10099 341
refl 8993
law 10101
subst 10100 8 13 7722 10102
+ 2450 1
+ 51 25
= 10104 10105
spec 9548 5 9549
spec 10106 1 10107
subst 10098 8993 10093 10103 10108
= 10094 13
= 168 1
+ 5 51
spec 6838 51 6839
= 1 2474
= 2474 1
+ 5 0
s 10116
= 2482 193
add0 5
law 10119
refl 10117
law 10121
subst 10118 10116 5 10120 10122
addS 5 0
law 10124
subst 10115 10117 6 10123 10125
refl 10112
law 10127
subst 10114 10112 6 10126 10128
subst 10111 10112 7679 10113 10129
refl 7
law 10131
subst 10110 6 7679 10130 10132
subst 10096 9546 10093 10109 10133
subst 10095 7 10093 10134 10132
+ 341 5
spec 9548 1 9549
spec 9547 5 10137
= 10091 42
= 6 1
+ 1 51
spec 15 1 1525
spec 14 51 10142
= 1 10112
= 10112 1
+ 1 0
s 10146
= 10117 193
add0 1
law 10149
refl 10147
law 10151
subst 10148 10146 1 10150 10152
addS 1 0
law 10154
subst 10145 10147 193 10153 10155
refl 10141
law 10157
subst 10144 10141 193 10156 10158
subst 10140 10141 341 10143 10159
refl 10088
law 10161
subst 10139 193 341 10160 10162
subst 10092 10136 10093 10138 10163
subst 10092 10093 7 10135 10164
subst 10092 7 17 1525 10165
mp 10089 10090 10166
intro 10167
mp 973 10087 10168
mp 10083 10169 1525
mp 6860 10079 10170
* 6417 5
s 9414
= 10172 10173
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
* 5926 1
* 5925 5925
* 5925 10182
s 10183
= 10181 10184
imp 10185 89
all 10186
= 341 5925
imp 10188 89
all 10189
imp 10190 89
spec 901 930 1525
= 341 231
imp 10193 89
all 10194
imp 10195 89
imp 838 10196
imp 7029 10197
spec 845 168 1525
spec 10198 225 10199
mp 7025 10200 7060
mp 6306 10201 1525
mp 10191 10192 10202
* 226 655
s 10204
* 10205 5
s 9399
= 10206 10207
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
* 223 17
* 223 6416
* 10215 10216
+ 10217 5
* 6417 10218
= 10219 10173
imp 10220 89
all 10221
imp 10222 89
* 246 5925
* 1795 10224
+ 10225 1
spec 10212 10226 1525
* 5926 10226
* 3697 10225
s 10229
= 10228 10230
spec 10221 10225 1525
= 10219 1
* 5926 10225
+ 10234 10181
* 6417 10217
+ 10236 10172
= 10237 1
+ 10234 10184
* 6416 6416
* 6416 10240
s 10241
+ 10236 10242
= 10243 1
* 1047 10225
s 10245
+ 10234 10246
* 4355 10217
s 10248
+ 10236 10249
= 10250 1
+ 5926 1047
* 10252 10225
s 10253
+ 6417 4355
* 10255 10217
s 10256
* 1 10217
s 10258
= 10257 10259
= 1 3752
= 3752 1
+ 246 168
* 10263 567
s 10264
+ 223 246
* 10266 515
s 10267
= 10268 1
+ 5925 1047
s 10270
= 1 10255
+ 6417 1
+ 6416 1
s 10274
= 10273 10275
spec 11 5925 1525
spec 10276 1047 10277
refl 10252
law 10279
subst 10272 10252 10271 10278 10280
= 10268 193
* 10266 1
+ 234 251
= 10283 10284
+ 226 5
* 10286 1
* 226 1
+ 10288 59
= 10287 10289
all 10290
spec 80 246 1525
spec 10291 168 10292
spec 10285 567 10293
refl 10265
law 10295
subst 10282 10264 10270 10294 10296
subst 10269 10271 10252 10281 10297
* 1 515
s 10299
= 3752 10300
+ 246 17
s 10302
= 1 10266
addS 246 17
law 10305
refl 10263
law 10307
subst 10304 10263 10303 10306 10308
+ 223 112
= 1 10310
refl 10302
law 10312
subst 10311 10302 127 1525 10313
subst 2792 127 10302 10314 2794
subst 7691 10303 10263 10309 10315
refl 3697
law 10317
subst 10301 223 10263 10316 10318
subst 10262 10265 10252 10298 10319
subst 10261 3697 10252 10320 10318
refl 10254
law 10322
subst 10260 10252 3697 10321 10323
+ 10234 10245
s 10325
+ 10236 10248
s 10327
= 10328 193
= 1 10256
* 10255 1
* 6417 1
* 4355 1
+ 10332 10333
= 10331 10334
+ 10205 5
* 10336 1
* 10205 1
+ 10338 59
= 10337 10339
all 10340
spec 80 5926 1525
spec 10341 1047 10342
spec 10335 10225 10343
refl 10253
law 10345
subst 10330 10253 10325 10344 10346
refl 10326
law 10348
subst 10329 10325 10253 10347 10349
addS 10234 10245
law 10351
subst 10251 10326 10254 10350 10352
subst 10251 10254 10230 10324 10353
+ 10236 193
= 10243 10355
= 1 10248
= 10248 1
* 168 1795
* 567 10224
* 10359 10360
* 515 10216
* 1 10362
= 10363 10241
* 246 10215
= 1 10365
= 10365 1
* 168 5
* 246 10368
* 246 17
* 223 10370
= 10371 234
refl 10369
law 10373
subst 10372 10368 567 1525 10374
+ 9873 8142
+ 8166 10376
+ 5 10377
= 1 10371
= 10371 1
+ 5 8166
* 2452 10381
* 2388 8149
= 10383 1
+ 10381 10376
+ 8149 1
+ 17 9565
= 10386 10387
spec 7420 8166 7421
spec 10388 10376 10389
* 51 10381
* 112 10381
+ 10391 10392
* 51 8149
* 127 8149
+ 10394 10395
= 10396 1
+ 10381 10392
+ 8149 10395
= 10399 10386
= 10395 1
+ 8142 9873
+ 1 8167
= 9533 10403
spec 15 8142 1525
spec 10404 9873 10405
* 112 8166
+ 148 10407
* 127 8144
+ 146 10409
= 10410 1
+ 8142 10407
+ 8167 10409
= 10413 9533
= 10409 1
* 5 903
* 17 8137
= 10417 70
refl 10416
law 10419
subst 10418 903 8144 8555 10420
* 8142 17
* 8167 1
* 17 8013
= 10423 10424
spec 9601 112 9602
spec 10425 17 10426
* 148 17
* 146 112
= 10429 8650
refl 10428
law 10431
subst 10430 148 8142 8891 10432
= 1 10429
* 146 1
* 127 70
= 10435 10436
spec 8866 5 8867
spec 10437 17 10438
subst 10434 10428 10407 10439 10432
subst 10415 10428 10422 10433 10440
subst 10415 10422 10416 10427 10441
subst 10415 10416 9873 10421 10442
refl 10412
law 10444
subst 10414 10407 9873 10443 10445
+ 1 10409
= 10410 10447
refl 10408
law 10449
subst 10448 148 8142 8891 10450
subst 10411 10412 10402 10446 10451
* 127 25
+ 146 8013
= 10453 10454
* 225 8
+ 8015 7676
= 10456 10457
all 10458
spec 74 112 1525
spec 10459 5 10460
spec 10455 8166 10461
subst 10401 10408 10402 10452 10462
subst 10401 10402 10376 10406 10463
refl 10398
law 10465
subst 10400 10392 10376 10464 10466
+ 1 10395
= 10396 10468
= 10394 1
* 51 8166
+ 342 10471
+ 3601 8937
= 10473 1
+ 5 10471
+ 17 8937
= 10476 25
spec 56 8166 1525
refl 10475
law 10479
subst 10477 10471 8166 10478 10480
+ 1 8937
= 10473 10482
refl 10472
law 10484
subst 10483 342 5 8951 10485
subst 10474 10475 10381 10481 10486
spec 8958 8166 8964
subst 10470 10472 10381 10487 10488
refl 10393
law 10490
subst 10469 10391 10381 10489 10491
subst 10397 10398 10385 10467 10492
spec 9059 10381 9060
subst 10384 10393 10385 10493 10494
subst 10384 10385 10378 10390 10495
* 2452 10368
* 2388 10370
= 10498 9057
= 10370 1
* 2450 5
* 2452 17
= 10502 1
+ 342 69
+ 3601 903
= 10505 1
+ 5 69
+ 17 903
= 10508 25
refl 10507
law 10510
subst 10509 69 8166 9774 10511
= 10505 9898
refl 10504
law 10514
subst 10513 342 5 8951 10515
subst 10506 10507 10381 10512 10516
= 9038 9041
spec 7683 17 7684
spec 10518 5 10519
subst 10503 10504 10381 10517 10520
= 10370 9501
refl 10368
law 10523
subst 10522 168 2450 2495 10524
subst 10500 10501 10381 10521 10525
refl 10497
law 10527
subst 10499 10368 10381 10526 10528
* 1 10370
= 10371 10530
subst 10531 246 2452 8527 10374
subst 10380 10497 10382 10529 10532
subst 10380 10382 10378 10496 10533
subst 10379 10369 10378 10534 10374
+ 5 8142
* 2450 10536
+ 17 8167
* 2452 10538
= 10539 1
+ 8166 9873
+ 10536 10541
+ 8144 9972
+ 10538 10543
= 10544 1
+ 8142 10541
+ 5 10546
+ 8167 10543
+ 17 10548
= 10549 25
= 10548 1
+ 8166 10402
+ 8167 9972
+ 8144 10553
= 10554 9565
refl 10552
law 10556
subst 10555 10402 10376 10406 10557
+ 8167 9565
+ 8144 9533
= 10559 10560
+ 8276 8
+ 8276 1
+ 5 10563
= 10562 10564
all 10565
spec 34 8142 1525
spec 10566 8166 10567
spec 10561 9873 10568
subst 10551 10552 10377 10558 10569
refl 10547
law 10571
subst 10550 10546 10377 10570 10572
+ 10538 1
+ 17 9533
= 10574 10575
spec 7420 8142 7421
spec 10576 10541 10577
subst 10545 10547 10378 10573 10578
* 51 10536
* 17 10536
+ 10580 10581
* 51 10538
* 112 10538
+ 10583 10584
= 10585 1
+ 10536 10581
+ 10538 10584
= 10588 10574
= 10584 1
+ 69 10008
* 112 8167
+ 903 10592
= 10593 1
+ 8166 10008
+ 8144 10592
= 10596 9565
= 10592 1
* 8166 112
spec 9639 112 9640
* 903 127
= 10601 8005
refl 10018
law 10603
subst 10602 69 8166 9774 10604
= 1 10601
spec 9916 112 9917
subst 10606 10018 10008 10607 10604
subst 10598 10018 10599 10605 10608
subst 10598 10599 9873 10600 10609
refl 10595
law 10611
subst 10597 10008 9873 10610 10612
+ 1 10592
= 10593 10614
refl 10591
law 10616
subst 10615 69 8166 9774 10617
subst 10594 10595 10541 10613 10618
* 112 25
+ 903 847
= 10620 10621
spec 8363 5 8364
spec 10622 8142 10623
subst 10590 10591 10541 10619 10624
refl 10587
law 10626
subst 10589 10581 10541 10625 10627
+ 1 10584
= 10585 10629
= 10583 1
+ 342 9676
* 51 8167
+ 3601 10633
= 10634 1
+ 5 9676
+ 17 10633
= 10637 25
spec 56 8142 1525
refl 10636
law 10640
subst 10638 9676 8142 10639 10641
+ 1 10633
= 10634 10643
refl 10632
law 10645
subst 10644 342 5 8951 10646
subst 10635 10636 10536 10642 10647
spec 8958 8142 8964
subst 10631 10632 10536 10648 10649
refl 10582
law 10651
subst 10630 10580 10536 10650 10652
subst 10586 10587 10542 10628 10653
spec 10518 10536 10519
subst 10540 10582 10542 10654 10655
subst 10540 10542 10378 10579 10656
* 2450 1795
* 2452 10215
= 10659 9038
= 10215 1
* 2452 5
* 2388 17
= 10663 1
+ 342 148
+ 3601 146
= 10666 1
+ 5 148
+ 17 146
= 10669 25
refl 10668
law 10671
subst 10670 148 8142 8891 10672
+ 1 146
= 10666 10674
refl 10665
law 10676
subst 10675 342 5 8951 10677
subst 10667 10668 10536 10673 10678
spec 9059 5 9060
subst 10664 10665 10536 10679 10680
= 10215 9501
refl 1795
law 10683
subst 10682 246 2452 8527 10684
subst 10661 10662 10536 10681 10685
refl 10658
law 10687
subst 10660 1795 10536 10686 10688
* 1 10215
= 10365 10690
refl 10359
law 10692
subst 10691 168 2450 2495 10693
subst 10367 10658 10537 10689 10694
subst 10367 10537 10378 10657 10695
subst 10367 10378 10369 10535 10696
subst 10367 10369 5925 10375 10697
subst 10366 10359 5925 10698 10693
* 6416 1
= 10700 10241
= 1 10362
= 10362 1
* 567 246
* 10704 5925
* 515 223
* 10706 6416
* 1 6416
= 10707 10708
* 515 1
= 10710 10299
spec 66 567 1525
spec 10711 246 10712
refl 10705
law 10714
subst 10709 10704 5925 10713 10715
= 1 10707
* 10706 1
* 515 234
= 10718 10719
* 655 5
* 10721 1
* 655 59
= 10722 10723
all 10724
spec 86 567 1525
spec 10725 246 10726
spec 10720 5925 10727
subst 10717 10705 10360 10728 10715
subst 10703 10705 10182 10716 10729
refl 10360
law 10731
subst 10702 10360 10182 10730 10732
refl 10183
law 10734
subst 10701 10182 10360 10733 10735
subst 10364 5925 10359 10699 10736
* 10215 1
* 4355 10738
* 10365 10710
= 10739 10740
* 4374 59
* 655 1
* 231 10743
= 10742 10744
all 10745
* 3467 59
* 664 70
= 10747 10748
all 10749
all 10750
spec 909 168 1525
spec 10751 567 10752
spec 10746 1795 10753
spec 10741 10224 10754
subst 10358 10361 10183 10737 10755
refl 10245
law 10757
subst 10357 10245 10183 10756 10758
refl 10239
law 10760
subst 10356 10183 10245 10759 10761
subst 10244 10247 10230 10354 10762
+ 10236 1
= 10237 10764
refl 10235
law 10766
subst 10765 10181 10184 1525 10767
subst 10238 10239 10230 10763 10768
+ 10217 1
* 6417 10770
+ 10236 10332
= 10771 10772
* 10205 8
+ 10206 10338
= 10774 10775
all 10776
spec 74 5926 1525
spec 10777 10225 10778
spec 10773 1 10779
subst 10233 10235 10230 10769 10780
mp 10231 10232 10781
intro 10782
mp 10223 10227 10783
intro 10784
mp 10214 1525 10785
intro 10786
gen 10787
mp 10187 10203 10788
intro 10789
dne 10790
mp 10180 1525 10791
intro 10792
gen 10793
mp 10076 10171 10794
intro 10795
dne 10796
mp 10073 1525 10797
intro 10798
gen 10799
mp 218 1525 10800
intro 10801
dne 10802
intro 10803
intro 10804
intro 10805
intro 10806
gen 10807
gen 10808
gen 10809
gen 10810
mp 951 10063 10811
intro 10812
* 8137 69
= 10814 1
* 112 83
* 112 69
* 127 10817
= 10818 1
* 112 8465
* 146 148
= 1 10821
spec 10437 70 10438
refl 905
law 10824
subst 10822 905 10820 10823 10825
= 10818 8013
= 10817 1
* 17 148
= 1 10829
= 10829 1
= 10829 70
refl 8465
law 10833
subst 10832 70 9501 9625 10834
subst 10831 10006 9869 10027 10835
subst 10830 8465 9869 10836 10834
* 17 64
= 10407 1
* 1 69
= 10416 59
refl 10840
law 10842
subst 10841 69 8166 9774 10843
* 9501 5
spec 9617 5 9618
* 70 5
= 10428 9501
refl 10847
law 10849
subst 10848 70 9501 9625 10850
= 1 10428
spec 9600 5 9630
subst 10852 10847 10838 10853 10850
subst 10839 10847 10845 10851 10854
subst 10839 10845 10840 10846 10855
subst 10839 10840 9869 10844 10856
= 10817 847
refl 83
law 10859
subst 10858 59 64 9593 10860
subst 10828 10838 9869 10857 10861
subst 10828 9869 8465 10837 10862
refl 10816
law 10864
subst 10827 83 8465 10863 10865
subst 10819 10820 905 10826 10866
spec 8865 59 8868
subst 10815 10816 905 10867 10868
gen 10869
gen 10870
gen 10871
gen 10872
mp 910 10813 10873
intro 10874
spec 892 1 1525
mp 838 10876 1525
* 168 1
* 17 9498
s 10879
= 10878 10880
imp 10881 89
all 10882
imp 10883 89
s 59
* 6 10885
= 10886 896
spec 10882 10885 1525
s 64
* 193 10889
* 1 1
* 1 10891
s 10892
= 10890 10893
subst 2822 5 193 1525 2854
* 6 5
s 10896
* 2791 10897
= 10898 1
+ 10891 10892
+ 10891 10900
+ 10891 10901
+ 1 10902
+ 1 10903
+ 1 10904
+ 51 10905
+ 51 10906
* 193 193
* 193 10908
s 10909
* 6 6
* 6 10911
s 10912
= 1 10913
= 10913 1
+ 10906 51
+ 894 895
+ 894 10917
+ 894 10918
+ 5 10919
+ 5 10920
+ 5 10921
+ 51 10922
+ 10923 51
= 10924 1
+ 10905 51
+ 51 10926
+ 10922 51
+ 51 10928
= 10929 341
= 10928 1
+ 51 10904
+ 1 10932
spec 8994 10904 8996
+ 10904 51
+ 1 10935
+ 10921 51
+ 5 10937
= 10938 8
= 10937 1
+ 51 10903
+ 1 10941
spec 8994 10903 8996
+ 10903 51
+ 1 10944
+ 10920 51
+ 5 10946
= 10947 8
= 10946 1
+ 51 10902
+ 1 10950
spec 8994 10902 8996
+ 10902 51
+ 1 10953
+ 10919 51
+ 5 10955
= 10956 8
= 10955 1
+ 51 10901
+ 10891 10959
+ 894 341
+ 894 1
+ 51 10962
= 10961 10963
+ 9498 8
+ 9498 1
+ 5 10966
= 10965 10967
all 10968
spec 34 10891 1525
spec 10969 51 10970
spec 10964 10901 10971
+ 10901 51
+ 10891 10973
+ 10918 51
+ 894 10975
= 10976 10962
= 10975 1
+ 51 10900
+ 10891 10979
spec 10964 10900 10971
+ 10900 51
+ 10891 10982
+ 10917 51
+ 894 10984
= 10985 10962
= 10984 1
+ 51 10892
+ 10891 10988
spec 10964 10892 10971
+ 10892 51
+ 10891 10991
+ 895 51
+ 894 10993
= 10994 10962
+ 895 1
+ 1 895
= 10996 10997
spec 15 10892 1525
spec 10998 51 10999
refl 10992
law 11001
subst 10995 10991 10988 11000 11002
+ 10917 1
+ 894 10996
= 11004 11005
+ 9498 5
+ 11007 1
= 11008 10965
all 11009
spec 23 10891 1525
spec 11010 10892 11011
spec 11006 51 11012
subst 10987 10992 10989 11003 11013
subst 10987 10989 10979 10990 11014
refl 10983
law 11016
subst 10986 10982 10979 11015 11017
+ 10918 1
+ 894 11004
= 11019 11020
spec 11010 10900 11011
spec 11021 51 11022
subst 10978 10983 10980 11018 11023
subst 10978 10980 10959 10981 11024
refl 10974
law 11026
subst 10977 10973 10959 11025 11027
+ 10919 1
+ 894 11019
= 11029 11030
spec 11010 10901 11011
spec 11031 51 11032
subst 10958 10974 10960 11028 11033
subst 10958 10960 10950 10972 11034
refl 10954
law 11036
subst 10957 10953 10950 11035 11037
+ 10920 1
+ 5 11029
= 11039 11040
spec 22 10902 7463
spec 11041 51 11042
subst 10949 10954 10951 11038 11043
subst 10949 10951 10941 10952 11044
refl 10945
law 11046
subst 10948 10944 10941 11045 11047
+ 10921 1
+ 5 11039
= 11049 11050
spec 22 10903 7463
spec 11051 51 11052
subst 10940 10945 10942 11048 11053
subst 10940 10942 10932 10943 11054
refl 10936
law 11056
subst 10939 10935 10932 11055 11057
+ 10922 1
+ 5 11049
= 11059 11060
spec 22 10904 7463
spec 11061 51 11062
subst 10931 10936 10933 11058 11063
subst 10931 10933 10906 10934 11064
refl 10927
law 11066
subst 10930 10926 10906 11065 11067
+ 10923 1
+ 51 11059
= 11069 11070
spec 9548 10905 9549
spec 11071 51 11072
subst 10925 10927 10907 11068 11073
s 10906
= 1 10924
+ 10906 0
s 11077
+ 10923 0
s 11079
= 11080 193
add0 10906
law 11082
refl 11078
law 11084
subst 11081 11077 10906 11083 11085
addS 10906 0
law 11087
subst 10925 11078 11075 11086 11088
refl 10916
law 11090
subst 11076 10916 11075 11089 11091
= 10913 193
= 10912 1
+ 1 10891
+ 1 11095
+ 51 11096
* 341 11097
+ 5 894
+ 5 11099
+ 51 11100
* 7679 11101
= 11102 1
+ 1 10901
+ 11097 11104
+ 5 10918
+ 11101 11106
= 11107 1
+ 11096 11104
+ 51 11109
+ 11100 11106
+ 51 11111
= 11112 341
= 11111 1
+ 11095 11104
+ 1 11115
+ 11099 11106
+ 5 11117
= 11118 8
= 11117 1
+ 10891 11104
+ 1 11121
+ 894 11106
+ 5 11123
= 11124 8
+ 894 8
+ 5 10962
= 11126 11127
spec 10969 1 10970
spec 11128 10901 11129
refl 11122
law 11131
subst 11125 11121 10903 11130 11132
+ 11099 1
= 11134 11127
spec 22 10891 7463
spec 11135 11104 11136
subst 11120 11122 10904 11133 11137
refl 11116
law 11139
subst 11119 11115 10904 11138 11140
+ 11100 1
+ 5 11134
= 11142 11143
spec 22 11095 7463
spec 11144 11104 11145
subst 11114 11116 10905 11141 11146
refl 11110
law 11148
subst 11113 11109 10905 11147 11149
+ 11101 1
+ 51 11142
= 11151 11152
spec 9548 11096 9549
spec 11153 11104 11154
subst 11108 11110 10906 11150 11155
* 51 11097
* 1 11097
+ 11157 11158
* 51 11101
* 5 11101
+ 11160 11161
= 11162 1
+ 11097 11158
+ 11101 11161
= 11165 11151
= 11161 1
* 1 11096
+ 52 11168
* 5 11100
+ 7513 11170
= 11171 1
+ 1 11168
+ 5 11170
= 11174 8
= 11170 1
* 1 11095
+ 10891 11177
* 5 11099
+ 894 11179
= 11180 10962
* 5 8
+ 894 59
= 11182 11183
spec 73 1 7567
spec 11184 10891 11185
refl 11178
law 11187
subst 11181 11177 10900 11186 11188
spec 11184 11095 11185
subst 11176 11178 10901 11189 11190
refl 11173
law 11192
subst 11175 11168 10901 11191 11193
+ 1 11170
= 11171 11195
refl 11169
law 11197
subst 11196 52 1 7575 11198
subst 11172 11173 11104 11194 11199
spec 7582 11096 7583
subst 11167 11169 11104 11200 11201
refl 11164
law 11203
subst 11166 11158 11104 11202 11204
+ 1 11161
= 11162 11206
= 11160 1
* 51 11096
+ 9673 11209
* 51 11100
+ 9673 11211
= 11212 1
+ 51 11209
+ 51 11211
= 11215 341
= 11211 1
* 51 11095
+ 55 11218
* 51 11099
+ 342 11220
= 11221 1
+ 1 11218
+ 5 11220
= 11224 8
= 11220 1
* 51 10891
+ 55 11227
* 51 894
+ 342 11229
= 11230 1
+ 1 11227
+ 5 11229
= 11233 8
spec 56 10891 1525
refl 11232
law 11236
subst 11234 11227 10891 11235 11237
+ 1 11229
= 11230 11239
refl 11228
law 11241
subst 11240 55 1 8072 11242
subst 11231 11232 11095 11238 11243
spec 8962 1 8963
spec 8961 10891 11245
subst 11226 11228 11095 11244 11246
refl 11223
law 11248
subst 11225 11218 11095 11247 11249
+ 1 11220
= 11221 11251
refl 11219
law 11253
subst 11252 55 1 8072 11254
subst 11222 11223 11096 11250 11255
spec 8961 11095 11245
subst 11217 11219 11096 11256 11257
refl 11214
law 11259
subst 11216 11209 11096 11258 11260
+ 1 11211
= 11212 11262
refl 11210
law 11264
subst 11263 9673 51 9688 11265
subst 11213 11214 11097 11261 11266
spec 9695 11096 9696
subst 11208 11210 11097 11267 11268
refl 11159
law 11270
subst 11207 11157 11097 11269 11271
subst 11163 11164 11105 11205 11272
spec 7683 1 7684
spec 7682 11097 11274
subst 11103 11159 11105 11273 11275
subst 11103 11105 10906 11156 11276
* 341 10908
* 7679 10911
= 11279 7680
= 10911 1
* 341 341
* 7679 7679
= 11283 1
+ 341 11095
spec 9547 11095 10137
* 1 341
+ 9693 11287
* 51 7679
* 5 7679
+ 11289 11290
= 11291 1
+ 341 11287
+ 7679 11290
= 11294 9546
= 11290 1
+ 52 10891
+ 7513 894
+ 1 894
= 11298 11299
refl 11297
law 11301
subst 11300 52 1 7575 11302
spec 7582 1 7583
subst 11296 11297 11095 11303 11304
refl 11293
law 11306
subst 11295 11287 11095 11305 11307
+ 1 11290
= 11291 11309
= 11289 1
+ 9673 342
= 11312 1
+ 51 55
+ 51 342
= 11315 341
refl 11314
law 11317
subst 11316 55 1 8072 11318
+ 1 342
= 11312 11320
refl 9694
law 11322
subst 11321 9673 51 9688 11323
subst 11313 11314 341 11319 11324
spec 9695 1 9696
subst 11311 9694 341 11325 11326
refl 11288
law 11328
subst 11310 9693 341 11327 11329
subst 11292 11293 11285 11308 11330
spec 7682 341 11274
subst 11284 11288 11285 11331 11332
subst 11284 11285 11097 11286 11333
* 341 193
* 7679 6
= 11336 7680
refl 11335
law 11338
subst 11337 193 341 10160 11339
* 1 6
= 10911 11341
refl 10908
law 11343
subst 11342 193 341 10160 11344
subst 11281 11335 11282 11340 11345
subst 11281 11282 11097 11334 11346
refl 11278
law 11348
subst 11280 10908 11097 11347 11349
* 1 10911
= 10912 11351
refl 10909
law 11353
subst 11352 193 341 10160 11354
subst 11094 11278 11098 11350 11355
subst 11094 11098 10906 11277 11356
refl 10910
law 11358
subst 11093 10909 10906 11357 11359
subst 10915 11075 10916 11092 11360
subst 10915 10916 10907 11074 11361
subst 10914 10910 10907 11362 11359
+ 51 341
+ 51 11095
* 11364 11365
+ 51 7679
+ 51 11099
* 11367 11368
= 11369 1
+ 1 11104
+ 51 11371
+ 11365 11372
+ 5 11106
+ 51 11374
+ 11368 11375
= 11376 1
+ 11095 11372
+ 51 11378
+ 11099 11375
+ 51 11380
= 11381 341
= 11380 1
+ 10891 11372
+ 1 11384
+ 894 11375
+ 5 11386
= 11387 8
= 11386 1
+ 10891 11371
+ 51 11390
+ 894 11374
+ 51 11392
= 11393 341
= 11392 1
spec 11128 11104 11129
subst 11395 11122 10904 11133 11396
refl 11391
law 11398
subst 11394 11390 10904 11397 11399
spec 10964 11371 10971
subst 11389 11391 10932 11400 11401
refl 11385
law 11403
subst 11388 11384 10932 11402 11404
spec 11135 11372 11136
subst 11383 11385 10933 11405 11406
subst 11383 10933 10906 10934 11407
refl 11379
law 11409
subst 11382 11378 10906 11408 11410
+ 11368 1
+ 51 11134
= 11412 11413
spec 9548 11095 9549
spec 11414 11372 11415
subst 11377 11379 10907 11411 11416
* 51 11365
* 341 11365
+ 11418 11419
* 51 11368
* 7679 11368
+ 11421 11422
= 11423 1
+ 11365 11419
+ 11368 11422
= 11426 11412
= 11422 1
+ 1 10900
+ 11365 11429
+ 5 10917
+ 11368 11431
= 11432 1
+ 11095 11429
+ 51 11434
+ 11099 11431
+ 51 11436
= 11437 341
= 11436 1
+ 10891 11429
+ 1 11440
+ 894 11431
+ 5 11442
= 11443 8
spec 11128 10900 11129
refl 11441
law 11446
subst 11444 11440 11104 11445 11447
spec 11135 11429 11136
subst 11439 11441 11371 11448 11449
refl 11435
law 11451
subst 11438 11434 11371 11450 11452
spec 11414 11429 11415
subst 11433 11435 11372 11453 11454
* 1 11365
+ 11418 11456
* 5 11368
+ 11421 11458
= 11459 1
+ 11365 11456
+ 11368 11458
= 11462 11412
= 11458 1
+ 52 11177
+ 7513 11179
= 11466 1
+ 1 11177
+ 5 11179
= 11469 8
refl 11468
law 11471
subst 11470 11177 10900 11186 11472
+ 1 11179
= 11466 11474
refl 11465
law 11476
subst 11475 52 1 7575 11477
subst 11467 11468 11429 11473 11478
spec 7582 11095 7583
subst 11464 11465 11429 11479 11480
refl 11461
law 11482
subst 11463 11456 11429 11481 11483
+ 1 11458
= 11459 11485
= 11421 1
+ 9673 11218
+ 9673 11220
= 11489 1
+ 51 11218
+ 51 11220
= 11492 341
refl 11491
law 11494
subst 11493 11218 11095 11247 11495
= 11489 11251
refl 11488
law 11498
subst 11497 9673 51 9688 11499
subst 11490 11491 11365 11496 11500
spec 9695 11095 9696
subst 11487 11488 11365 11501 11502
refl 11457
law 11504
subst 11486 11418 11365 11503 11505
subst 11460 11461 11430 11484 11506
spec 7682 11365 11274
subst 11428 11457 11430 11507 11508
subst 11428 11430 11372 11455 11509
refl 11425
law 11511
subst 11427 11419 11372 11510 11512
+ 1 11422
= 11423 11514
refl 11420
law 11516
subst 11515 11418 11365 11503 11517
subst 11424 11425 11373 11513 11518
* 11367 1
+ 55 7680
= 11520 11521
spec 7683 341 7684
spec 11522 11365 11523
subst 11370 11420 11373 11519 11524
subst 11370 11373 10907 11417 11525
* 193 1
s 11527
* 11364 11528
* 11367 10897
= 11530 11520
= 10897 1
+ 11095 51
+ 11099 51
= 11534 1
+ 51 10891
+ 1 11536
spec 8994 10891 8996
+ 10891 51
+ 1 11539
+ 894 51
+ 5 11541
= 11542 8
= 10962 11299
spec 15 10891 1525
spec 11544 51 11545
refl 11540
law 11547
subst 11543 11539 11536 11546 11548
spec 11135 51 11136
subst 11535 11540 11537 11549 11550
subst 11535 11537 11365 11538 11551
s 11095
= 1 11534
+ 11095 0
s 11555
+ 11099 0
s 11557
= 11558 193
add0 11095
law 11560
refl 11556
law 11562
subst 11559 11555 11095 11561 11563
addS 11095 0
law 11565
subst 11535 11556 11553 11564 11566
refl 11533
law 11568
subst 11554 11533 11553 11567 11569
= 10897 193
= 10896 1
* 341 1
* 7679 5
= 11574 1
+ 55 10891
+ 342 894
= 11577 11299
refl 11576
law 11579
subst 11578 55 1 8072 11580
spec 7682 1 11274
subst 11575 11576 11095 11581 11582
= 10896 64
refl 11527
law 11585
subst 11584 193 341 10160 11586
subst 11572 11573 11095 11583 11587
refl 11528
law 11589
subst 11571 11527 11095 11588 11590
subst 11532 11553 11533 11570 11591
subst 11532 11533 11365 11552 11592
refl 11529
law 11594
subst 11531 11528 11365 11593 11595
* 1 10897
= 10898 11597
s 193
= 2791 1
+ 341 51
+ 7679 51
= 11602 1
+ 51 10141
+ 51 10112
= 11605 341
refl 11604
law 11607
subst 11606 10141 341 10143 11608
spec 9547 51 10137
subst 11603 11604 11364 11609 11610
s 341
= 1 11602
+ 341 0
s 11614
+ 7679 0
s 11616
= 11617 193
add0 341
law 11619
refl 11615
law 11621
subst 11618 11614 341 11620 11622
addS 341 0
law 11624
subst 11603 11615 11612 11623 11625
refl 11601
law 11627
subst 11613 11601 11612 11626 11628
= 2791 193
refl 11599
law 11631
subst 11630 193 341 10160 11632
subst 11600 11612 11601 11629 11633
subst 11600 11601 11364 11611 11634
* 11599 11528
refl 11636
law 11637
subst 11598 11599 11364 11635 11638
subst 10899 11529 11366 11596 11639
subst 10899 11366 10907 11526 11640
subst 10899 10907 10910 11363 11641
subst 10894 193 5 10895 11642
mp 10887 10888 11643
intro 11644
mp 10884 1525 11645
intro 11646
gen 11647
mp 196 10877 11648
intro 11649
dne 11650
intro 11651
gen 11652
mp 902 10875 11653
intro 11654
spec 198 1 1525
= 0 1
imp 11657 89
imp 838 11658
spec 189 0 1525
spec 11659 1 11660
mp 838 11661 1525
subst 9393 1 0 1525 9395
mp 11657 11662 11663
intro 11664
mp 192 11656 11665
intro 11666
gen 11667
mp 893 11655 11668
intro 11669
= 8 246
imp 11671 89
all 11672
imp 11673 89
imp 11674 877
imp 838 11675
all 11676
imp 11677 881
imp 11678 89
imp 11679 89
imp 838 11680
imp 11681 89
imp 11682 89
all 11683
imp 11684 89
imp 889 11685
all 11686
= 8 0
imp 11688 89
all 11689
imp 11690 89
imp 11691 877
imp 838 11692
all 11693
imp 11694 200
imp 11695 89
imp 11696 89
imp 838 11697
imp 11698 89
imp 11699 89
all 11700
imp 11701 89
ind 889
= 59 168
imp 11704 89
all 11705
imp 11706 89
imp 11691 11707
imp 838 11708
all 11709
imp 102 89
imp 11710 11711
imp 11712 89
imp 11713 89
imp 490 11714
imp 11715 89
spec 11700 193 1525
mp 490 1525 10078
= 341 0
imp 11719 89
all 11720
imp 11721 89
spec 181 0 1525
imp 108 838
imp 834 11724
all 11725
spec 125 51 1525
spec 11726 1 11727
spec 11725 0 11728
mp 838 11729 1525
mp 11691 11730 1525
mp 11722 11723 11731
intro 11732
dne 11733
intro 11734
intro 11735
gen 11736
mp 11710 1525 11737
mp 102 11738 6804
intro 11739
mp 11713 11718 11740
intro 11741
mp 11716 11717 11742
intro 11743
mp 11702 11703 11744
= 8 223
imp 11746 89
all 11747
imp 11748 89
imp 11749 877
imp 838 11750
all 11751
imp 1094 89
imp 11752 11753
imp 11754 89
imp 11755 89
imp 838 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
* 5 168
= 341 11762
imp 11763 89
all 11764
imp 11765 89
* 17 246
= 59 11767
imp 11768 89
all 11769
imp 11770 89
imp 11674 11771
imp 838 11772
all 11773
= 113 11762
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
imp 11774 11779
imp 11780 89
imp 11781 89
imp 11766 11782
imp 11783 89
spec 11759 11341 1525
= 341 168
imp 11786 89
all 11787
imp 11788 89
spec 845 1 1525
spec 844 6 11790
mp 838 11791 1525
spec 490 5 1525
mp 11789 11792 11793
mp 11766 1525 11794
= 1 168
imp 11796 89
= 70 112
imp 11798 89
all 11799
imp 11800 89
= 70 148
imp 11802 89
all 11803
imp 11804 89
imp 11801 11805
spec 858 1 1525
spec 857 5 11807
spec 11806 168 11808
imp 918 966
imp 838 11810
spec 11811 1 1525
mp 838 11812 1525
spec 860 17 9377
spec 209 168 9375
mp 11674 11815 1525
mp 11797 11816 1525
mp 263 11814 11817
mp 873 11813 11818
mp 877 11809 11819
mp 11771 1525 11820
intro 11821
= 64 11762
spec 11769 5 1525
= 9501 11767
subst 9393 1 168 1525 9395
* 1 246
= 251 11827
spec 66 168 1525
spec 11828 5 11829
subst 11825 168 1 11826 11830
mp 11823 11824 11831
intro 11832
mp 11771 1525 11833
intro 11834
mp 11797 11822 11835
intro 11836
dne 11837
intro 11838
intro 11839
gen 11840
mp 11774 1525 11841
= 8 11762
imp 11843 89
all 11844
imp 11845 89
spec 5881 1 5882
spec 6978 11341 11847
mp 121 11848 1525
spec 868 1 1525
spec 867 6 11850
mp 11789 11851 11793
mp 11846 11849 11852
mp 11778 11842 11853
intro 11854
mp 11781 11795 11855
intro 11856
mp 11784 11785 11857
intro 11858
intro 11859
mp 121 1525 1525
intro 11861
intro 11862
mp 882 1525 11863
intro 11864
dne 11865
mp 121 11860 11866
intro 11867
mp 880 1525 1525
intro 11869
intro 11870
mp 882 1525 11871
intro 11872
dne 11873
mp 880 11868 11874
intro 11875
mp 883 1525 1525
intro 11877
intro 11878
mp 885 1525 11879
intro 11880
dne 11881
mp 883 11876 11882
intro 11883
mp 885 1525 6053
intro 11885
dne 11886
mp 838 11884 11887
intro 11888
mp 886 11889 1525
mp 11761 1525 11890
intro 11891
gen 11892
mp 888 1525 11893
intro 11894
dne 11895
intro 11896
gen 11897
mp 11687 11745 11898
gen 11899
mp 891 11670 11900
intro 11901
+ 7516 1
= 11903 69
imp 11904 89
all 11905
imp 11906 89
= 25 7516
imp 11908 89
all 11909
imp 11910 89
= 113 8349
imp 11912 89
all 11913
imp 11914 89
+ 8349 1
= 11916 5
imp 11917 89
all 11918
imp 11919 89
imp 11920 121
imp 11915 11921
spec 6979 7513 6980
spec 11922 59 11923
= 5 7513
spec 1935 7513 1936
= 1 7516
refl 7513
law 11928
subst 11927 7513 5 7539 11929
mp 11925 11926 11930
mp 11911 11924 11931
= 11916 148
imp 11933 89
all 11934
imp 11935 89
imp 838 11936
imp 9184 11937
= 147 8360
imp 11939 89
all 11940
imp 11941 89
imp 108 11942
imp 7021 11943
all 11944
= 1653 112
imp 11946 89
all 11947
imp 11948 89
* 225 17
+ 11950 1
= 11951 148
imp 11952 89
all 11953
imp 11954 89
imp 108 11955
imp 11949 11956
all 11957
all 11958
spec 157 5 1525
spec 11959 5 11960
spec 11945 51 11961
spec 11938 1 11962
mp 6088 11963 6090
mp 838 11964 1525
mp 11907 11932 11965
intro 11966
gen 11967
gen 11968
mp 869 11902 11969
intro 11970
+ 2474 1
= 11972 10112
imp 11973 89
all 11974
imp 11975 89
= 2416 18
imp 11977 89
all 11978
imp 11979 89
imp 11980 2111
all 11981
spec 166 5 1525
spec 11982 1 11983
spec 164 51 11984
= 169 10112
imp 11986 89
all 11987
imp 11988 89
= 11972 168
imp 11990 89
all 11991
imp 11992 89
+ 2479 1
= 11994 246
imp 11995 89
all 11996
imp 11997 89
= 11994 5
imp 11999 89
all 12000
imp 12001 89
imp 6153 12002
imp 11998 12003
+ 2400 1
= 12005 17
imp 12006 89
all 12007
imp 12008 89
= 12005 5
imp 12010 89
all 12011
imp 12012 89
imp 108 12013
imp 12009 12014
all 12015
spec 125 10112 1525
spec 12016 6 12017
spec 12004 10141 12018
= 10112 6
imp 10115 12002
spec 110 10112 1525
spec 12021 6 12022
refl 6
law 12024
subst 11796 6 7679 10130 12025
subst 10115 7679 6 12026 10113
mp 12020 12023 12027
mp 11993 12019 12028
= 7 10112
imp 12030 89
all 12031
imp 12032 89
= 419 168
imp 12034 89
all 12035
imp 12036 89
imp 186 6153
imp 12037 12038
spec 6162 193 6163
spec 12039 10141 12040
mp 173 12041 1525
= 193 10141
imp 10140 186
spec 110 193 1525
spec 12044 10141 12045
subst 10144 10141 341 10143 10158
subst 10140 341 10141 12047 10160
mp 12043 12046 12048
mp 12033 12042 12049
mp 11989 12029 12050
mp 11976 11985 12051
intro 12052
gen 12053
gen 12054
mp 862 11971 12055
intro 12056
= 8013 903
imp 12058 89
all 12059
imp 12060 89
* 112 64
= 12062 69
spec 12059 64 1525
* 127 8166
= 12065 1
* 847 5
* 8360 17
= 12068 9501
refl 12067
law 12070
subst 12069 847 17 1525 12071
= 1 12068
spec 8866 1 8867
spec 8395 5 12074
subst 12073 12067 12062 12075 12071
subst 12066 12067 69 12072 12076
mp 12063 12064 12077
intro 12078
mp 12061 1525 12079
intro 12080
gen 12081
mp 850 1525 12082
intro 12083
dne 12084
intro 12085
gen 12086
gen 12087
gen 12088
mp 859 12057 12089
intro 12090
+ 9673 1
= 12092 69
imp 12093 89
all 12094
imp 12095 89
= 341 9673
imp 12097 89
all 12098
imp 12099 89
= 12092 5
imp 12101 89
all 12102
imp 12103 89
imp 12104 838
imp 12100 12105
spec 11726 9673 11727
spec 12106 59 12107
= 51 9673
= 51 1
imp 12110 838
spec 110 51 1525
spec 12111 9673 12112
= 1 9673
refl 9673
law 12115
subst 12114 9673 51 9688 12116
mp 12109 12113 12117
mp 12100 12108 12118
= 12092 148
imp 12120 89
all 12121
imp 12122 89
imp 838 12123
imp 1028 12124
= 7040 8360
imp 12126 89
all 12127
imp 12128 89
imp 108 12129
imp 914 12130
all 12131
spec 7055 5 7056
spec 12132 51 12133
spec 12125 1 12134
mp 834 12135 1525
mp 838 12136 1525
mp 12096 12119 12137
intro 12138
intro 12139
gen 12140
gen 12141
mp 846 12091 12142
intro 12143
s 357
s 12145
= 12146 349
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
imp 347 12151
imp 12152 89
= 12146 366
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
imp 364 12158
imp 12159 89
= 12146 314
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
imp 312 12165
imp 12166 89
= 12146 387
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
imp 385 12172
imp 12173 89
= 12146 405
imp 12175 89
all 12176
imp 12177 89
imp 12178 89
imp 403 12179
imp 12180 89
imp 12174 12181
imp 12167 12182
imp 452 12183
all 12184
all 12185
all 12186
imp 12160 89
imp 12187 12188
imp 12189 89
imp 12190 89
imp 12160 12191
imp 12192 89
imp 12193 89
imp 12153 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
spec 828 12146 1525
s 9673
= 341 12201
imp 12202 89
all 12203
imp 12204 89
* 1 12201
+ 12206 0
= 12146 12207
imp 12208 89
all 12209
imp 12210 89
imp 12211 89
imp 12205 12212
imp 12213 89
* 357 51
s 12215
= 358 12216
imp 12217 89
all 12218
imp 12219 89
* 1 12216
+ 12221 51
= 12146 12222
imp 12223 89
all 12224
imp 12225 89
imp 12226 89
imp 12220 12227
imp 12228 89
* 246 51
s 12230
= 169 12231
imp 12232 89
all 12233
imp 12234 89
* 1 12231
+ 12236 17
= 12146 12237
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
imp 12235 12242
imp 12243 89
* 374 51
s 12245
= 7 12246
imp 12247 89
all 12248
imp 12249 89
* 1 12246
+ 12251 5
= 12146 12252
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
imp 12250 12257
imp 12258 89
* 397 51
s 12260
= 396 12261
imp 12262 89
all 12263
imp 12264 89
* 1 12261
+ 12266 18
= 12146 12267
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
imp 12265 12272
imp 12273 89
imp 12259 12274
imp 12244 12275
imp 452 12276
all 12277
all 12278
all 12279
imp 12229 89
imp 12280 12281
imp 12282 89
imp 12283 89
imp 12229 12284
imp 12285 89
imp 12286 89
imp 12214 12287
imp 12288 89
spec 12197 51 1525
+ 51 51
= 12291 12201
spec 12203 51 1525
= 1 12201
= 12201 1
= 1 12291
= 12291 1
+ 51 0
s 12298
= 12299 193
add0 51
law 12301
refl 12299
law 12303
subst 12300 12298 51 12302 12304
addS 51 0
law 12306
subst 12297 12299 357 12305 12307
refl 12291
law 12309
subst 12296 12291 357 12308 12310
= 12201 193
refl 12201
law 12313
subst 12312 9673 51 9688 12314
subst 12295 357 12291 12311 12315
subst 12294 12201 12291 12316 12314
mp 12292 12293 12317
intro 12318
mp 12205 1525 12319
* 357 12201
+ 12321 0
= 12146 12322
spec 12209 357 1525
= 12146 1
+ 51 12291
+ 51 12326
= 1 12322
= 12322 1
+ 12327 0
add0 12327
law 12331
= 12322 10146
= 12321 1
* 12291 12291
= 12335 1
+ 12291 12291
+ 12291 1
= 12338 11364
spec 9548 51 9549
spec 12339 12291 12340
* 51 12291
+ 12342 12342
= 12343 1
+ 12291 12342
= 12345 12338
= 12342 1
+ 9673 9673
= 12348 1
+ 51 9673
= 12350 341
refl 12350
law 12352
subst 12351 9673 51 9688 12353
+ 1 9673
= 12348 12355
refl 12348
law 12357
subst 12356 9673 51 9688 12358
subst 12349 12350 12291 12354 12359
spec 9695 51 9696
subst 12347 12348 12291 12360 12361
refl 12345
law 12363
subst 12346 12342 12291 12362 12364
+ 1 12342
= 12343 12366
refl 12343
law 12368
subst 12367 12342 12291 12362 12369
subst 12344 12345 12337 12365 12370
* 12291 1
+ 55 55
= 12372 12373
spec 7683 51 7684
spec 12374 12291 12375
subst 12336 12343 12337 12371 12376
subst 12336 12337 12327 12341 12377
* 12291 12201
= 12379 12372
refl 12379
law 12381
subst 12380 12201 12291 12316 12382
= 12321 12206
refl 12321
law 12385
subst 12384 357 12291 12311 12386
subst 12334 12379 12335 12383 12387
subst 12334 12335 12327 12378 12388
refl 12322
law 12390
subst 12333 12321 12327 12389 12391
subst 12329 12330 12327 12332 12392
subst 12328 12322 12327 12393 12391
+ 12326 51
= 12395 1
+ 12291 51
+ 51 12397
= 12398 341
spec 12339 51 12340
refl 12398
law 12401
subst 12399 12397 12326 12400 12402
+ 12326 1
+ 51 12338
= 12404 12405
spec 9548 12291 9549
spec 12406 51 12407
subst 12396 12398 12327 12403 12408
s 12326
= 1 12395
+ 12326 0
s 12412
= 12413 193
add0 12326
law 12415
refl 12413
law 12417
subst 12414 12412 12326 12416 12418
addS 12326 0
law 12420
subst 12396 12413 12410 12419 12421
refl 12395
law 12423
subst 12411 12395 12410 12422 12424
= 12146 193
= 12145 1
s 12291
= 1 12397
= 12397 1
+ 12291 0
s 12431
= 12432 193
add0 12291
law 12434
refl 12432
law 12436
subst 12433 12431 12291 12435 12437
addS 12291 0
law 12439
subst 12430 12432 12428 12438 12440
refl 12397
law 12442
subst 12429 12397 12428 12441 12443
= 12145 193
refl 12145
law 12446
subst 12445 357 12291 12311 12447
subst 12427 12428 12397 12444 12448
subst 12427 12397 12326 12400 12449
refl 12146
law 12451
subst 12426 12145 12326 12450 12452
subst 12325 12410 12395 12425 12453
subst 12325 12395 12327 12409 12454
subst 12325 12327 12322 12394 12455
mp 12323 12324 12456
intro 12457
mp 12211 12320 12458
intro 12459
mp 12214 1525 12460
+ 357 51
= 12462 12216
spec 12218 51 1525
= 12462 1
= 1 12216
= 12216 1
= 12216 193
= 12215 1
* 12291 51
= 12470 1
spec 12374 51 12375
subst 12471 12348 12291 12360 12472
= 12215 52
refl 12215
law 12475
subst 12474 357 12291 12311 12476
subst 12469 12470 12291 12473 12477
refl 12216
law 12479
subst 12468 12215 12291 12478 12480
subst 12467 12428 12397 12444 12481
subst 12467 12397 12326 12400 12482
subst 12466 12216 12326 12483 12480
= 12462 10141
refl 12462
law 12486
subst 12485 357 12291 12311 12487
subst 12465 12397 12326 12400 12488
subst 12465 12326 12216 12484 12489
mp 12463 12464 12490
intro 12491
mp 12220 1525 12492
* 51 12216
+ 12494 51
= 12146 12495
spec 12224 51 1525
= 1 12495
= 12495 1
= 12495 10141
= 12494 1
* 51 12326
= 12502 1
+ 9673 12342
= 12504 1
+ 51 12342
= 12506 341
refl 12506
law 12508
subst 12507 12342 12291 12362 12509
= 12504 12366
refl 12504
law 12512
subst 12511 9673 51 9688 12513
subst 12505 12506 12326 12510 12514
spec 9695 12291 9696
subst 12503 12504 12326 12515 12516
= 12494 55
refl 12494
law 12519
subst 12518 12216 12326 12483 12520
subst 12501 12502 12326 12517 12521
refl 12495
law 12523
subst 12500 12494 12326 12522 12524
subst 12499 12395 12327 12409 12525
subst 12498 12495 12327 12526 12524
subst 12325 12327 12495 12527 12455
mp 12496 12497 12528
intro 12529
mp 12226 12493 12530
intro 12531
mp 12229 1525 12532
= 375 246
imp 12534 89
all 12535
imp 12536 89
spec 181 168 1525
= 3691 51
imp 12539 89
all 12540
imp 12541 89
imp 838 3870
imp 12542 12543
spec 3883 51 3885
spec 12544 168 12545
mp 452 12546 1525
mp 7025 12547 7060
mp 12537 12538 12548
intro 12549
dne 12550
intro 12551
intro 12552
intro 12553
gen 12554
gen 12555
gen 12556
mp 12280 1525 12557
mp 12229 12558 12532
intro 12559
mp 12283 12533 12560
intro 12561
mp 12286 12461 12562
intro 12563
mp 12289 12290 12564
intro 12565
mp 12199 12200 12566
intro 12567
mp 830 12144 12568
intro 12569
imp 379 12183
all 12571
all 12572
all 12573
imp 12153 89
imp 12574 12575
imp 12576 89
imp 12577 89
imp 12160 12578
imp 12579 89
imp 12580 89
imp 12153 12581
imp 12582 89
imp 12583 89
all 12584
imp 12585 89
spec 813 12146 1525
imp 379 12276
all 12588
all 12589
all 12590
imp 12214 89
imp 12591 12592
imp 12593 89
imp 12594 89
imp 12229 12595
imp 12596 89
imp 12597 89
imp 12214 12598
imp 12599 89
spec 12584 51 1525
= 2 246
imp 12602 89
all 12603
imp 12604 89
= 3691 0
imp 12606 89
all 12607
imp 12608 89
imp 97 3870
imp 12609 12610
spec 3883 0 3885
spec 12611 168 12612
mp 379 12613 1525
spec 97 168 1525
mp 12605 12614 12615
mp 12537 12538 12616
intro 12617
dne 12618
intro 12619
intro 12620
intro 12621
gen 12622
gen 12623
gen 12624
mp 12591 1525 12625
mp 12214 12626 12460
intro 12627
mp 12594 12533 12628
intro 12629
mp 12597 12461 12630
intro 12631
mp 12600 12601 12632
intro 12633
mp 12586 12587 12634
intro 12635
mp 815 12570 12636
intro 12637
spec 798 1 1525
mp 724 1525 1525
intro 12640
intro 12641
mp 797 12639 12642
intro 12643
dne 12644
gen 12645
mp 800 12638 12646
intro 12647
= 224 1266
imp 12649 89
all 12650
imp 12651 89
+ 1271 127
= 17 12653
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
imp 12652 12658
imp 12659 89
imp 12660 89
imp 1260 12661
imp 12662 89
imp 12663 89
imp 373 12664
imp 12665 89
imp 12666 89
imp 356 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
imp 2640 104
imp 12675 12676
all 12677
all 12678
imp 12679 89
imp 795 12680
imp 12681 89
imp 798 12682
all 12683
imp 446 104
imp 2849 12685
all 12686
all 12687
= 224 360
imp 12689 89
all 12690
imp 12691 89
+ 365 127
= 17 12693
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
imp 12692 12698
imp 12699 89
imp 12700 89
imp 456 12701
imp 12702 89
imp 12703 89
imp 373 12704
imp 12705 89
imp 12706 89
imp 356 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
imp 12712 89
all 12713
imp 12714 89
imp 483 104
imp 12715 12716
all 12717
all 12718
imp 12719 89
imp 12688 12720
imp 12721 89
ind 798
spec 447 1 1525
mp 446 12724 1525
subst 9393 1 0 12725 9395
mp 2849 2850 1525
subst 1934 0 1 12726 12727
intro 12728
intro 12729
gen 12730
gen 12731
mp 12688 1525 12732
spec 485 1 1525
mp 483 12734 1525
subst 9393 1 51 12735 9395
spec 485 5 1525
mp 12715 12737 1525
subst 1934 51 1 12736 12738
intro 12739
intro 12740
gen 12741
gen 12742
mp 12719 12733 12743
intro 12744
mp 12722 12723 12745
mp 795 1525 1525
intro 12747
intro 12748
mp 797 1525 12749
intro 12750
dne 12751
mp 795 1525 12752
= 112 8
imp 12754 89
imp 3057 12755
imp 12756 89
imp 12757 89
imp 1993 12758
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
all 12764
imp 3154 640
imp 12766 89
imp 12767 89
imp 3116 12768
imp 12769 89
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
imp 1464 12776
spec 653 17 1525
spec 12777 5 12778
mp 12675 12779 1525
= 112 17
= 375 1611
imp 12782 89
all 12783
imp 12784 89
imp 12785 414
all 12786
all 12787
all 12788
* 599 5
s 12790
= 224 12791
imp 12792 89
all 12793
imp 12794 89
* 1 12791
+ 12796 127
= 17 12797
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
imp 12795 12802
imp 12803 89
imp 12804 89
imp 12789 12805
imp 12806 89
imp 12807 89
imp 373 12808
imp 12809 89
imp 12810 89
imp 356 12811
imp 12812 89
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
all 12817
imp 12818 89
= 375 4014
imp 12820 89
all 12821
imp 12822 89
imp 12823 414
all 12824
all 12825
all 12826
* 1425 5
s 12828
= 419 12829
imp 12830 89
all 12831
imp 12832 89
* 1 12829
+ 12834 112
= 17 12835
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
imp 12833 12840
imp 12841 89
imp 12842 89
imp 12827 12843
imp 12844 89
imp 12845 89
imp 373 12846
imp 12847 89
imp 12848 89
imp 356 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
= 127 8
imp 12858 89
imp 12857 12859
imp 12860 89
imp 12861 89
imp 12819 12862
imp 12863 89
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
all 12868
= 1370 2696
imp 12870 89
all 12871
imp 12872 89
+ 2701 225
= 17 12874
imp 12875 89
all 12876
imp 12877 89
imp 12878 89
imp 12873 12879
imp 12880 89
imp 12881 89
imp 2693 12882
imp 12883 89
imp 12884 89
imp 373 12885
imp 12886 89
imp 12887 89
imp 356 12888
imp 12889 89
imp 12890 89
all 12891
imp 12892 89
imp 12893 89
all 12894
imp 12895 89
= 375 1736
imp 12897 89
all 12898
imp 12899 89
imp 12900 414
all 12901
all 12902
all 12903
* 2646 5
s 12905
= 224 12906
imp 12907 89
all 12908
imp 12909 89
* 1 12906
+ 12911 127
= 17 12912
imp 12913 89
all 12914
imp 12915 89
imp 12916 89
imp 12910 12917
imp 12918 89
imp 12919 89
imp 12904 12920
imp 12921 89
imp 12922 89
imp 373 12923
imp 12924 89
imp 12925 89
imp 356 12926
imp 12927 89
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 4476 414
all 12935
all 12936
all 12937
* 2685 5
s 12939
= 419 12940
imp 12941 89
all 12942
imp 12943 89
* 1 12940
+ 12945 112
= 17 12946
imp 12947 89
all 12948
imp 12949 89
imp 12950 89
imp 12944 12951
imp 12952 89
imp 12953 89
imp 12938 12954
imp 12955 89
imp 12956 89
imp 373 12957
imp 12958 89
imp 12959 89
imp 356 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
imp 12968 640
imp 12969 89
imp 12970 89
imp 12934 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
imp 2996 12979
spec 653 127 1525
spec 12980 17 12981
mp 12896 12982 1525
= 127 112
= 225 127
= 1335 1
subst 6834 127 8 1525 6836
= 2475 18
= 2558 12791
imp 12989 89
all 12990
imp 12991 89
+ 12796 567
= 17 12993
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
imp 12992 12998
imp 12999 89
imp 13000 89
imp 12789 13001
imp 13002 89
imp 13003 89
imp 373 13004
imp 13005 89
imp 13006 89
imp 356 13007
imp 13008 89
imp 13009 89
all 13010
imp 13011 89
imp 13012 89
all 13013
imp 13014 89
= 2586 12906
imp 13016 89
all 13017
imp 13018 89
+ 12911 515
= 17 13020
imp 13021 89
all 13022
imp 13023 89
imp 13024 89
imp 13019 13025
imp 13026 89
imp 13027 89
imp 12904 13028
imp 13029 89
imp 13030 89
imp 373 13031
imp 13032 89
imp 13033 89
imp 356 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
all 13040
imp 13041 89
= 419 12906
imp 13043 89
all 13044
imp 13045 89
+ 12911 112
= 17 13047
imp 13048 89
all 13049
imp 13050 89
imp 13051 89
imp 13046 13052
imp 13053 89
imp 13054 89
imp 12904 13055
imp 13056 89
imp 13057 89
imp 373 13058
imp 13059 89
imp 13060 89
imp 356 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
all 13067
imp 13068 89
imp 13069 6634
imp 13042 13070
= 375 4594
imp 13072 89
all 13073
imp 13074 89
imp 13075 414
all 13076
all 13077
all 13078
* 2929 5
s 13080
= 224 13081
imp 13082 89
all 13083
imp 13084 89
* 1 13081
+ 13086 127
= 17 13087
imp 13088 89
all 13089
imp 13090 89
imp 13091 89
imp 13085 13092
imp 13093 89
imp 13094 89
imp 13079 13095
imp 13096 89
imp 13097 89
imp 373 13098
imp 13099 89
imp 13100 89
imp 356 13101
imp 13102 89
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
= 419 13081
imp 13110 89
all 13111
imp 13112 89
+ 13086 112
= 17 13114
imp 13115 89
all 13116
imp 13117 89
imp 13118 89
imp 13113 13119
imp 13120 89
imp 13121 89
imp 13079 13122
imp 13123 89
imp 13124 89
imp 373 13125
imp 13126 89
imp 13127 89
imp 356 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
imp 13133 89
all 13134
imp 13135 89
imp 13136 104
imp 13109 13137
all 13138
all 13139
= 375 4595
imp 13141 89
all 13142
imp 13143 89
imp 13144 414
all 13145
all 13146
all 13147
* 2930 5
s 13149
= 224 13150
imp 13151 89
all 13152
imp 13153 89
* 1 13150
+ 13155 127
= 17 13156
imp 13157 89
all 13158
imp 13159 89
imp 13160 89
imp 13154 13161
imp 13162 89
imp 13163 89
imp 13148 13164
imp 13165 89
imp 13166 89
imp 373 13167
imp 13168 89
imp 13169 89
imp 356 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
all 13176
imp 13177 89
= 419 13150
imp 13179 89
all 13180
imp 13181 89
+ 13155 112
= 17 13183
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
imp 13182 13188
imp 13189 89
imp 13190 89
imp 13148 13191
imp 13192 89
imp 13193 89
imp 373 13194
imp 13195 89
imp 13196 89
imp 356 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
all 13203
imp 13204 89
imp 13205 104
imp 13178 13206
all 13207
all 13208
imp 13209 89
imp 13140 13210
mp 13140 1525 1525
intro 13212
intro 13213
mp 13211 1525 13214
intro 13215
dne 13216
spec 13139 112 13217
spec 13071 5 13218
mp 13015 13219 1525
mp 12819 13220 1525
refl 112
law 13222
subst 9331 112 5 13221 13223
= 25 18
= 1370 12829
imp 13226 89
all 13227
imp 13228 89
+ 12834 225
= 17 13230
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
imp 13229 13235
imp 13236 89
imp 13237 89
imp 12827 13238
imp 13239 89
imp 13240 89
imp 373 13241
imp 13242 89
imp 13243 89
imp 356 13244
imp 13245 89
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
= 2558 12940
imp 13253 89
all 13254
imp 13255 89
+ 12945 567
= 17 13257
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
imp 13256 13262
imp 13263 89
imp 13264 89
imp 12938 13265
imp 13266 89
imp 13267 89
imp 373 13268
imp 13269 89
imp 13270 89
imp 356 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
all 13277
imp 13278 89
imp 12968 4828
imp 13279 13280
mp 13209 1525 1525
intro 13282
intro 13283
mp 13211 1525 13284
intro 13285
dne 13286
spec 13208 17 13287
spec 13281 1 13288
mp 13252 13289 1525
mp 12857 13290 1525
subst 2530 17 1 13291 2799
refl 8
law 13293
subst 13225 1 17 13292 13294
subst 12988 5 112 13224 13295
subst 12986 8 127 12987 13296
subst 4949 4856 127 13297 1525
intro 13298
mp 12858 1525 1525
intro 13300
intro 13301
mp 12860 1525 13302
intro 13303
dne 13304
mp 12858 13299 13305
intro 13306
mp 12857 1525 1525
intro 13308
intro 13309
mp 12860 1525 13310
intro 13311
dne 13312
mp 12857 13307 13313
intro 13314
mp 12861 1525 1525
intro 13316
intro 13317
mp 12863 1525 13318
intro 13319
dne 13320
mp 12861 13315 13321
intro 13322
mp 12819 1525 1525
intro 13324
intro 13325
mp 12863 1525 13326
intro 13327
dne 13328
mp 12819 13323 13329
intro 13330
mp 12864 13331 1525
mp 12985 1525 13332
intro 13333
gen 13334
mp 12866 1525 13335
intro 13336
dne 13337
mp 12984 1525 13338
intro 13339
gen 13340
mp 12869 12983 13341
intro 13342
dne 13343
intro 13344
mp 12754 1525 1525
intro 13346
intro 13347
mp 12756 1525 13348
intro 13349
dne 13350
mp 12754 13345 13351
intro 13352
mp 3057 1525 1525
intro 13354
intro 13355
mp 12756 1525 13356
intro 13357
dne 13358
mp 3057 13353 13359
intro 13360
mp 12757 1525 1525
intro 13362
intro 13363
mp 12759 1525 13364
intro 13365
dne 13366
mp 12757 13361 13367
intro 13368
mp 1993 1525 1525
intro 13370
intro 13371
mp 12759 1525 13372
intro 13373
dne 13374
mp 1993 13369 13375
intro 13376
mp 12760 13377 1525
mp 12781 1525 13378
intro 13379
gen 13380
mp 12762 1525 13381
intro 13382
dne 13383
mp 37 1525 13384
intro 13385
gen 13386
mp 12765 12780 13387
intro 13388
dne 13389
intro 13390
intro 13391
gen 13392
gen 13393
mp 12679 12753 13394
intro 13395
intro 13396
gen 13397
mp 12684 12746 13398
mp 799 12648 13399
intro 13400
imp 12765 89
imp 3154 12859
imp 13403 89
imp 13404 89
imp 3116 13405
imp 13406 89
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
= 225 8
imp 13414 89
imp 12857 13415
imp 13416 89
imp 13417 89
imp 12819 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
all 13424
imp 13425 89
* 608 112
s 13427
= 7 13428
imp 13429 89
all 13430
imp 13431 89
* 1 13428
+ 13433 5
= 127 13434
imp 13435 89
all 13436
imp 13437 89
imp 13438 89
imp 13432 13439
imp 13440 89
imp 13441 89
all 13442
imp 1203 89
all 13444
imp 13445 89
= 567 285
imp 13447 89
all 13448
imp 13449 89
imp 13450 89
imp 283 13451
imp 13452 89
imp 13453 89
all 13454
imp 13455 89
all 13456
spec 513 17 1525
spec 13457 5 13458
spec 13446 223 13459
= 567 8
imp 13461 89
imp 12968 13462
imp 13463 89
imp 13464 89
imp 12934 13465
imp 13466 89
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
= 1370 12791
imp 13474 89
all 13475
imp 13476 89
+ 12796 225
= 17 13478
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
imp 13477 13483
imp 13484 89
imp 13485 89
imp 12789 13486
imp 13487 89
imp 13488 89
imp 373 13489
imp 13490 89
imp 13491 89
imp 356 13492
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
all 13498
imp 13499 89
= 225 25
imp 13501 89
imp 12857 13502
imp 13503 89
imp 13504 89
imp 13500 13505
imp 13506 89
imp 13507 89
all 13508
imp 13509 89
spec 13471 5 1525
spec 13508 1 1525
= 225 349
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
imp 347 13517
imp 13518 89
= 225 366
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 364 13524
imp 13525 89
= 655 314
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
imp 312 13531
imp 13532 89
= 655 387
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
imp 385 13538
imp 13539 89
= 655 405
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
imp 403 13545
imp 13546 89
imp 13540 13547
imp 13533 13548
imp 1663 13549
all 13550
all 13551
all 13552
= 225 1998
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
imp 1997 13558
imp 13559 89
imp 13560 89
imp 13553 13561
imp 13562 89
imp 13563 89
imp 13526 13564
imp 13565 89
imp 13566 89
imp 13519 13567
imp 13568 89
imp 13569 89
all 13570
imp 13571 89
spec 3114 112 1525
s 7004
= 341 13574
imp 13575 89
all 13576
imp 13577 89
* 1 13574
+ 13579 0
= 127 13580
imp 13581 89
all 13582
imp 13583 89
imp 13584 89
imp 13578 13585
imp 13586 89
* 357 112
s 13588
= 358 13589
imp 13590 89
all 13591
imp 13592 89
* 1 13589
+ 13594 51
= 127 13595
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
imp 13593 13600
imp 13601 89
= 169 5926
imp 13603 89
all 13604
imp 13605 89
+ 5931 17
= 515 13607
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
imp 13606 13612
imp 13613 89
* 374 567
s 13615
= 7 13616
imp 13617 89
all 13618
imp 13619 89
* 1 13616
+ 13621 5
= 515 13622
imp 13623 89
all 13624
imp 13625 89
imp 13626 89
imp 13620 13627
imp 13628 89
* 397 567
s 13630
= 396 13631
imp 13632 89
all 13633
imp 13634 89
* 1 13631
+ 13636 18
= 515 13637
imp 13638 89
all 13639
imp 13640 89
imp 13641 89
imp 13635 13642
imp 13643 89
imp 13629 13644
imp 13614 13645
imp 562 13646
all 13647
all 13648
all 13649
* 568 112
s 13651
= 169 13652
imp 13653 89
all 13654
imp 13655 89
* 1 13652
+ 13657 17
= 127 13658
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
imp 13656 13663
imp 13664 89
imp 13665 89
imp 13650 13666
imp 13667 89
imp 13668 89
imp 13602 13669
imp 13670 89
imp 13671 89
imp 13587 13672
imp 13673 89
spec 13570 17 1525
mp 13587 1525 1525
mp 13602 1525 1525
= 3691 2685
imp 13678 89
all 13679
imp 13680 89
= 419 6417
imp 13682 89
all 13683
imp 13684 89
+ 6422 112
= 655 13686
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
imp 13685 13691
imp 13692 89
* 526 515
s 13694
= 7 13695
imp 13696 89
all 13697
imp 13698 89
* 1 13695
+ 13700 5
= 655 13701
imp 13702 89
all 13703
imp 13704 89
imp 13705 89
imp 13699 13706
imp 13707 89
* 527 515
s 13709
= 3727 13710
imp 13711 89
all 13712
imp 13713 89
* 1 13710
+ 13715 135
= 655 13716
imp 13717 89
all 13718
imp 13719 89
imp 13720 89
imp 13714 13721
imp 13722 89
imp 13708 13723
imp 13693 13724
imp 13681 13725
= 3746 2930
imp 13727 89
all 13728
imp 13729 89
= 169 10205
imp 13731 89
all 13732
imp 13733 89
* 1 10205
+ 13735 17
= 558 13736
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
imp 13734 13741
imp 13742 89
* 734 655
s 13744
= 7 13745
imp 13746 89
all 13747
imp 13748 89
* 1 13745
+ 13750 5
= 558 13751
imp 13752 89
all 13753
imp 13754 89
imp 13755 89
imp 13749 13756
imp 13757 89
* 1264 655
s 13759
= 396 13760
imp 13761 89
all 13762
imp 13763 89
* 1 13760
+ 13765 18
= 558 13766
imp 13767 89
all 13768
imp 13769 89
imp 13770 89
imp 13764 13771
imp 13772 89
imp 13758 13773
imp 13743 13774
imp 13730 13775
all 13776
* 374 558
s 13778
= 7 13779
imp 13780 89
all 13781
imp 13782 89
* 1 13779
+ 13784 5
= 1526 13785
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
imp 13783 13790
imp 13791 89
* 397 558
s 13793
= 396 13794
imp 13795 89
all 13796
imp 13797 89
* 1 13794
+ 13799 18
= 1526 13800
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
imp 13798 13805
imp 13806 89
imp 13792 13807
imp 7177 13808
imp 4019 13809
all 13810
all 13811
spec 13812 17 1525
spec 13777 5 13813
spec 13726 1 13814
= 3862 1425
imp 13816 89
all 13817
imp 13818 89
= 3691 1526
imp 13820 89
all 13821
imp 13822 89
+ 1526 1
= 13824 5
imp 13825 89
all 13826
imp 13827 89
imp 13828 3870
imp 13823 13829
spec 3883 655 3885
spec 13830 1252 13831
mp 562 13832 1525
= 5149 1425
imp 13834 89
all 13835
imp 13836 89
= 3862 599
imp 13838 89
all 13839
imp 13840 89
= 13824 2646
imp 13842 89
all 13843
imp 13844 89
= 5037 5
imp 13846 89
all 13847
imp 13848 89
imp 13849 13828
imp 13845 13850
+ 1568 1
= 13852 17
imp 13853 89
all 13854
imp 13855 89
= 13852 5
imp 13857 89
all 13858
imp 13859 89
imp 108 13860
imp 13856 13861
all 13862
spec 125 655 1525
spec 13863 725 13864
spec 13851 1252 13865
spec 102 655 1525
mp 13841 13866 13867
= 5149 599
imp 13869 89
all 13870
imp 13871 89
imp 13849 13849
imp 5069 13873
= 5042 17
imp 13875 89
all 13876
imp 13877 89
imp 108 5077
imp 13878 13879
all 13880
spec 125 725 1525
spec 13881 725 13882
spec 13874 1252 13883
spec 92 725 1525
mp 13872 13884 13885
spec 102 725 1525
mp 13837 13886 13887
mp 13837 13868 13888
mp 13819 13833 13889
mp 1429 13815 13890
mp 13614 13891 1525
mp 13629 13892 1525
intro 13893
intro 13894
intro 13895
gen 13896
gen 13897
gen 13898
mp 13650 1525 13899
mp 13665 13900 1525
intro 13901
mp 13668 13677 13902
intro 13903
mp 13671 13676 13904
intro 13905
mp 13674 13675 13906
intro 13907
mp 13572 13573 13908
intro 13909
mp 3116 1525 13910
imp 2650 13549
all 13912
all 13913
all 13914
= 169 2656
imp 13916 89
all 13917
imp 13918 89
+ 2661 17
= 225 13920
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
imp 13919 13925
imp 13926 89
imp 13927 89
imp 13915 13928
imp 13929 89
imp 13930 89
imp 13526 13931
imp 13932 89
imp 13933 89
imp 13519 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
spec 3152 112 1525
imp 603 13646
all 13941
all 13942
all 13943
imp 13944 13442
imp 13945 89
imp 13946 89
imp 13602 13947
imp 13948 89
imp 13949 89
imp 13587 13950
imp 13951 89
spec 13937 17 1525
= 3691 2646
imp 13954 89
all 13955
imp 13956 89
imp 13849 3870
imp 13957 13958
spec 3883 725 3885
spec 13959 1252 13960
mp 603 13961 1525
mp 13837 13962 13887
mp 1429 13815 13963
mp 13614 13964 1525
mp 13629 13965 1525
intro 13966
intro 13967
intro 13968
gen 13969
gen 13970
gen 13971
mp 13944 1525 13972
mp 13441 13973 1525
intro 13974
mp 13946 13677 13975
intro 13976
mp 13949 13676 13977
intro 13978
mp 13952 13953 13979
intro 13980
mp 13939 13940 13981
intro 13982
mp 3154 1525 13983
* 1434 112
s 13985
= 396 13986
imp 13987 89
all 13988
imp 13989 89
* 1 13986
+ 13991 18
= 127 13992
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
imp 13990 13997
imp 13998 89
= 1370 13986
imp 14000 89
all 14001
imp 14002 89
+ 13991 225
= 127 14004
imp 14005 89
all 14006
imp 14007 89
imp 14008 89
imp 14003 14009
imp 14010 89
* 2694 127
s 14012
= 2558 14013
imp 14014 89
all 14015
imp 14016 89
* 1 14013
+ 14018 567
= 225 14019
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
imp 14017 14024
imp 14025 89
= 7 14013
imp 14027 89
all 14028
imp 14029 89
+ 14018 5
= 225 14031
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
imp 14030 14036
imp 14037 89
= 225 1
imp 14038 14039
imp 14026 14040
* 2939 225
s 14042
= 169 14043
imp 14044 89
all 14045
imp 14046 89
* 1 14043
+ 14048 17
= 567 14049
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
imp 14047 14054
imp 14055 89
= 7 14043
imp 14057 89
all 14058
imp 14059 89
+ 14048 5
= 567 14061
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
imp 14060 14066
imp 14067 89
imp 14068 104
imp 14056 14069
all 14070
imp 6198 104
imp 13614 14072
all 14073
all 14074
= 655 326
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
imp 325 14080
imp 14081 89
imp 14082 104
imp 13533 14083
all 14084
all 14085
all 14086
spec 339 112 1525
spec 14087 17 14088
spec 14075 734 14089
spec 14071 127 14090
spec 14041 8 14091
mp 14011 14092 1525
+ 608 1
= 14094 608
imp 14095 89
all 14096
imp 14097 89
+ 517 1
= 14099 517
imp 14100 89
all 14101
imp 14102 89
* 516 127
s 14104
= 419 14105
imp 14106 89
all 14107
imp 14108 89
* 1 14105
+ 14110 112
= 225 14111
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
imp 14109 14116
imp 14117 89
* 517 127
s 14119
= 7 14120
imp 14121 89
all 14122
imp 14123 89
* 1 14120
+ 14125 5
= 225 14126
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
imp 14124 14131
imp 14132 89
= 3727 14013
imp 14134 89
all 14135
imp 14136 89
+ 14018 135
= 225 14138
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
imp 14137 14143
imp 14144 89
imp 14133 14145
imp 14118 14146
imp 14103 14147
+ 1252 1
= 14149 1252
imp 14150 89
all 14151
imp 14152 89
* 725 225
s 14154
= 169 14155
imp 14156 89
all 14157
imp 14158 89
* 1 14155
+ 14160 17
= 567 14161
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
imp 14159 14166
imp 14167 89
* 1252 225
s 14169
= 7 14170
imp 14171 89
all 14172
imp 14173 89
* 1 14170
+ 14175 5
= 567 14176
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
imp 14174 14181
imp 14182 89
= 396 14043
imp 14184 89
all 14185
imp 14186 89
+ 14048 18
= 567 14188
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
imp 14187 14193
imp 14194 89
imp 14183 14195
imp 14168 14196
imp 14153 14197
all 14198
imp 1429 13646
all 14200
all 14201
spec 14202 225 1525
spec 14199 5 14203
spec 14148 1 14204
spec 92 734 1525
mp 14098 14205 14206
mp 13665 14207 1525
mp 13441 14208 1525
mp 13999 14093 14209
mp 12858 13984 14210
intro 14211
mp 13404 13911 14212
intro 14213
mp 13407 13512 14214
intro 14215
mp 13510 13511 14216
intro 14217
mp 13473 1525 14218
intro 14219
gen 14220
mp 13443 13460 14221
intro 14222
dne 14223
mp 13426 1525 14224
intro 14225
gen 14226
mp 3483 3497 14227
intro 14228
dne 14229
intro 14230
mp 542 1525 1525
intro 14232
intro 14233
mp 544 1525 14234
intro 14235
dne 14236
mp 542 14231 14237
intro 14238
mp 525 1525 1525
intro 14240
intro 14241
mp 544 1525 14242
intro 14243
dne 14244
mp 525 14239 14245
intro 14246
mp 545 1525 1525
intro 14248
intro 14249
mp 547 1525 14250
intro 14251
dne 14252
mp 545 14247 14253
intro 14254
mp 547 1525 5382
intro 14256
dne 14257
mp 373 14255 14258
intro 14259
mp 548 1525 1525
intro 14261
intro 14262
mp 550 1525 14263
intro 14264
dne 14265
mp 548 14260 14266
intro 14267
mp 550 1525 5398
intro 14269
dne 14270
mp 356 14268 14271
intro 14272
mp 551 14273 1525
mp 13413 1525 14274
intro 14275
gen 14276
mp 553 1525 14277
intro 14278
dne 14279
mp 13402 1525 14280
intro 14281
gen 14282
mp 556 1525 14283
intro 14284
dne 14285
intro 14286
gen 14287
gen 14288
mp 654 13401 14289
intro 14290
imp 301 89
all 14292
+ 1005 5
= 14294 17
imp 14295 89
all 14296
imp 14297 89
imp 14298 89
imp 325 14299
imp 14300 89
imp 14301 89
all 14302
imp 14303 89
* 193 5
spec 502 14305 1525
spec 14304 17 14306
imp 333 89
all 14308
imp 14309 89
spec 14308 1 1525
= 14294 225
imp 14312 89
all 14313
imp 14314 89
imp 14315 89
imp 325 14316
imp 14317 89
imp 14318 333
* 931 1
+ 14320 5
= 14321 567
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
imp 5746 14326
imp 14327 89
imp 14328 6128
all 14329
= 294 515
imp 14331 89
all 14332
imp 14333 89
imp 14334 89
imp 283 14335
imp 14336 89
= 515 285
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
imp 283 14342
imp 14343 89
imp 14337 14344
all 14345
all 14346
spec 507 112 1525
spec 14347 17 14348
spec 14330 5 14349
spec 14319 1 14350
mp 301 14351 1525
mp 292 14311 14352
intro 14353
mp 14310 1525 14354
intro 14355
gen 14356
mp 14293 14307 14357
intro 14358
dne 14359
gen 14360
gen 14361
gen 14362
mp 514 14291 14363
intro 14364
mp 283 1525 1525
intro 14366
intro 14367
mp 300 1525 14368
intro 14369
dne 14370
mp 283 1525 14371
mp 298 1525 1525
intro 14373
intro 14374
mp 300 1525 14375
intro 14376
dne 14377
spec 316 1 1525
+ 6917 17
= 14380 42
= 1005 313
spec 66 279 1525
spec 14382 1 14383
refl 294
law 14385
subst 14381 293 284 14384 14386
= 1 14380
subst 14388 294 127 1525 14386
subst 14039 294 285 14387 14389
mp 286 14379 14390
intro 14391
mp 318 1525 14392
intro 14393
gen 14394
mp 297 14378 14395
intro 14396
dne 14397
mp 289 14372 14398
intro 14399
intro 14400
gen 14401
gen 14402
gen 14403
gen 14404
mp 508 14365 14405
intro 14406
= 264 168
imp 14408 89
all 14409
imp 14410 89
imp 14411 89
imp 263 14412
imp 14413 89
imp 14414 89
all 14415
imp 14416 89
imp 501 14417
all 14418
= 7 168
imp 14420 89
all 14421
imp 14422 89
+ 10878 5
= 14424 0
imp 14425 89
all 14426
imp 14427 89
imp 14428 89
imp 14423 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
ind 501
+ 58 0
= 14436 0
imp 14437 89
all 14438
imp 14439 89
imp 14440 89
imp 490 14441
imp 14442 89
spec 14432 0 1525
* 193 0
+ 14445 0
= 14446 0
spec 14438 0 1525
* 6 0
+ 14449 0
= 14450 1
mul0 193
law 14452
add0 14445
law 14454
subst 14451 14445 0 14453 14455
mp 14447 14448 14456
intro 14457
mp 14440 11718 14458
intro 14459
mp 14443 14444 14460
intro 14461
mp 14434 14435 14462
+ 234 5
= 14464 246
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
imp 9162 14469
imp 14470 89
imp 14471 89
all 14472
imp 14473 89
mp 495 1525 1525
intro 14475
intro 14476
mp 497 1525 14477
intro 14478
dne 14479
+ 10288 5
= 14481 223
imp 14482 89
all 14483
imp 14484 89
imp 14485 89
imp 9253 14486
imp 14487 89
imp 14488 89
all 14489
imp 14490 89
= 6 246
imp 14492 89
+ 3884 1
= 14494 223
imp 14495 89
all 14496
imp 14497 89
+ 234 168
= 14499 246
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
imp 14498 14504
imp 14505 89
spec 14489 6 1525
imp 10111 89
= 375 5
imp 14509 89
all 14510
imp 14511 89
imp 14508 14512
imp 6153 14513
spec 210 6 1525
spec 14514 246 14515
mp 6096 14516 1525
mp 14493 14517 1525
mp 14498 1525 14518
+ 251 6
= 14520 168
spec 14501 1 1525
+ 231 168
= 14523 1
s 264
+ 231 17
s 14526
= 14527 193
refl 14525
law 14529
subst 14528 264 17 1525 14530
addS 251 5
law 14532
subst 14524 14525 168 14531 14533
mp 14521 14522 14534
intro 14535
mp 14503 14519 14536
intro 14537
mp 14506 14507 14538
intro 14539
mp 14491 1525 14540
intro 14541
+ 234 0
= 14543 246
imp 14544 89
all 14545
imp 14546 89
imp 14547 89
imp 7029 14548
imp 14549 89
spec 14489 0 1525
spec 490 112 1525
mp 7029 1525 14552
* 246 193
+ 14554 0
= 14555 168
spec 14545 193 1525
* 223 6
+ 14558 0
= 14559 1
+ 251 246
+ 231 223
= 14562 1
+ 64 1
+ 64 168
= 14564 14565
= 1 223
subst 11796 6 246 1525 12025
refl 246
law 14569
subst 14567 246 6 14568 14570
+ 58 6
refl 14572
law 14573
subst 14566 6 246 14571 14574
subst 14563 14520 168 14534 14575
mulS 246 1
law 14577
add0 14554
law 14579
subst 14560 14554 14561 14578 14580
subst 14560 14561 168 14576 14581
mp 14556 14557 14582
intro 14583
mp 14547 14553 14584
intro 14585
mp 14550 14551 14586
intro 14587
mp 14491 1525 14588
intro 14589
mp 14493 14542 14590
intro 14591
dne 14592
mp 14491 1525 14593
intro 14594
gen 14595
mp 494 14480 14596
intro 14597
dne 14598
intro 14599
mp 263 1525 1525
intro 14601
intro 14602
mp 497 1525 14603
intro 14604
dne 14605
mp 263 14600 14606
mp 14474 1525 14607
intro 14608
gen 14609
mp 500 1525 14610
intro 14611
dne 14612
intro 14613
gen 14614
mp 14419 14463 14615
gen 14616
mp 503 14407 14617
intro 14618
imp 97 490
spec 175 0 1525
spec 14620 1 14621
mp 97 14622 2856
gen 14623
mp 491 14619 14624
intro 14625
= 5 51
= 17 51
= 224 3617
imp 14629 89
all 14630
imp 14631 89
+ 3622 127
= 112 14633
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
imp 14632 14638
imp 14639 89
imp 4227 4828
imp 14640 14641
= 169 13589
imp 14643 89
all 14644
imp 14645 89
+ 13594 17
= 127 14647
imp 14648 89
all 14649
imp 14650 89
imp 14651 89
imp 14646 14652
imp 14653 89
= 7 13589
imp 14655 89
all 14656
imp 14657 89
+ 13594 5
= 127 14659
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
imp 14658 14664
imp 14665 89
imp 14666 104
imp 14654 14667
all 14668
= 567 326
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
imp 325 14674
imp 14675 89
imp 14676 104
imp 4078 14677
all 14678
all 14679
all 14680
spec 339 5 1525
spec 14681 1 14682
spec 337 51 14683
spec 14669 17 14684
spec 14642 51 14685
mp 468 14686 1525
mp 373 14687 1525
intro 14688
mp 468 1525 1525
intro 14690
intro 14691
mp 470 1525 14692
intro 14693
dne 14694
mp 468 14689 14695
intro 14696
mp 456 1525 1525
intro 14698
intro 14699
mp 470 1525 14700
intro 14701
dne 14702
mp 456 14697 14703
intro 14704
mp 471 1525 1525
intro 14706
intro 14707
mp 473 1525 14708
intro 14709
dne 14710
mp 471 14705 14711
intro 14712
mp 473 1525 5382
intro 14714
dne 14715
mp 373 14713 14716
intro 14717
mp 474 1525 1525
intro 14719
intro 14720
mp 476 1525 14721
intro 14722
dne 14723
mp 474 14718 14724
intro 14725
mp 476 1525 5398
intro 14727
dne 14728
mp 356 14726 14729
intro 14730
mp 477 14731 1525
mp 14628 1525 14732
intro 14733
gen 14734
mp 479 1525 14735
intro 14736
dne 14737
mp 14627 1525 14738
intro 14739
gen 14740
mp 482 1525 14741
intro 14742
dne 14743
intro 14744
gen 14745
mp 486 14626 14746
intro 14747
= 5 0
= 224 3602
imp 14750 89
all 14751
imp 14752 89
+ 3607 127
= 112 14754
imp 14755 89
all 14756
imp 14757 89
imp 14758 89
imp 14753 14759
imp 14760 89
imp 4169 4828
imp 14761 14762
= 169 13574
imp 14764 89
all 14765
imp 14766 89
+ 13579 17
= 127 14768
imp 14769 89
all 14770
imp 14771 89
imp 14772 89
imp 14767 14773
imp 14774 89
= 7 13574
imp 14776 89
all 14777
imp 14778 89
+ 13579 5
= 127 14780
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
imp 14779 14785
imp 14786 89
imp 14787 104
imp 14775 14788
all 14789
spec 337 0 14683
spec 14790 17 14791
spec 14763 0 14792
mp 431 14793 1525
mp 356 14794 1525
intro 14795
mp 431 1525 1525
intro 14797
intro 14798
mp 433 1525 14799
intro 14800
dne 14801
mp 431 14796 14802
intro 14803
mp 418 1525 1525
intro 14805
intro 14806
mp 433 1525 14807
intro 14808
dne 14809
mp 418 14804 14810
intro 14811
mp 434 1525 1525
intro 14813
intro 14814
mp 436 1525 14815
intro 14816
dne 14817
mp 434 14812 14818
intro 14819
mp 436 1525 5382
intro 14821
dne 14822
mp 373 14820 14823
intro 14824
mp 437 1525 1525
intro 14826
intro 14827
mp 439 1525 14828
intro 14829
dne 14830
mp 437 14825 14831
intro 14832
mp 439 1525 5398
intro 14834
dne 14835
mp 356 14833 14836
intro 14837
mp 440 14838 1525
mp 2520 1525 14839
intro 14840
gen 14841
mp 442 1525 14842
intro 14843
dne 14844
mp 14749 1525 14845
intro 14846
gen 14847
mp 445 1525 14848
intro 14849
dne 14850
intro 14851
gen 14852
mp 448 14748 14853
intro 14854
+ 1005 17
= 14856 225
imp 14857 89
all 14858
imp 14859 89
imp 14860 89
imp 312 14861
imp 14862 89
+ 7082 112
= 14864 567
imp 14865 89
all 14866
imp 14867 89
imp 14868 89
imp 6898 14869
imp 14870 89
+ 7082 5
= 14872 567
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
imp 4569 14877
imp 14878 89
imp 14879 1934
imp 14871 14880
+ 7094 17
= 14882 515
imp 14883 89
all 14884
imp 14885 89
imp 14886 89
imp 6266 14887
imp 14888 89
= 7 6262
imp 14890 89
all 14891
imp 14892 89
+ 7094 5
= 14894 515
imp 14895 89
all 14896
imp 14897 89
imp 14898 89
imp 14893 14899
imp 14900 89
imp 14901 104
imp 14889 14902
all 14903
= 252 655
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
imp 250 14909
imp 14910 89
= 264 655
imp 14912 89
all 14913
imp 14914 89
imp 14915 89
imp 263 14916
imp 14917 89
imp 14918 104
imp 14911 14919
all 14920
all 14921
spec 276 127 1525
spec 14922 278 14923
spec 14904 5 14924
spec 14881 1 14925
imp 4578 14879
+ 7116 5
= 14928 515
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
imp 1052 14933
imp 14934 89
imp 1061 14935
all 14936
= 655 285
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
imp 283 14942
imp 14943 89
= 294 655
imp 14945 89
all 14946
imp 14947 89
imp 14948 89
imp 283 14949
imp 14950 89
imp 14944 14951
all 14952
all 14953
spec 305 127 1525
spec 14954 112 14955
spec 14937 17 14956
spec 14927 5 14957
mp 321 14958 1525
mp 14863 14926 14959
spec 14927 1 14957
mp 333 14961 1525
mp 14318 14960 14962
intro 14963
intro 14964
gen 14965
gen 14966
gen 14967
gen 14968
gen 14969
mp 340 14855 14970
intro 14971
mp 291 1525 14368
intro 14973
dne 14974
mp 283 1525 14975
spec 14858 1 1525
= 14380 1
subst 14978 285 127 6837 14387
mp 295 14977 14979
intro 14980
mp 14860 1525 14981
intro 14982
gen 14983
mp 288 6827 14984
intro 14985
dne 14986
mp 298 14976 14987
intro 14988
intro 14989
gen 14990
gen 14991
gen 14992
gen 14993
mp 306 14972 14994
intro 14995
imp 236 89
all 14997
= 232 14526
= 2801 2475
imp 15000 12984
= 2405 13
= 225 5
imp 15002 15003
all 15004
spec 46 112 1525
spec 15005 17 15006
spec 15001 231 15007
+ 3467 127
= 15009 1
+ 10288 112
+ 3467 112
= 15011 15012
imp 873 1934
imp 121 15014
spec 214 5 1525
spec 15015 1 15016
= 419 226
imp 15018 89
all 15019
imp 15020 89
= 224 568
imp 15022 89
all 15023
imp 15024 89
+ 664 112
= 15026 567
+ 10288 127
= 15028 567
imp 15029 204
imp 15027 15030
imp 15025 15031
= 1370 516
imp 15033 89
all 15034
imp 15035 89
+ 569 127
= 15037 515
* 568 1
+ 15039 225
= 15040 515
imp 15041 204
imp 15038 15042
imp 15036 15043
all 15044
= 2558 725
imp 15046 89
all 15047
imp 15048 89
+ 1668 225
= 15050 655
* 516 1
+ 15052 17
= 15053 655
imp 15054 204
imp 15051 15055
imp 15049 15056
all 15057
all 15058
= 224 599
imp 15060 89
all 15061
imp 15062 89
+ 1706 112
= 15064 558
* 725 1
+ 15066 17
= 15067 558
imp 15068 204
imp 15065 15069
imp 15063 15070
all 15071
all 15072
all 15073
= 232 1526
= 235 1526
imp 15076 204
imp 15075 15077
imp 230 15078
all 15079
all 15080
all 15081
all 15082
spec 244 225 1525
spec 15083 127 15084
spec 15074 17 15085
spec 15059 112 15086
spec 15045 1 15087
spec 15032 5 15088
mp 15021 15089 1525
mp 236 15090 1525
mp 233 15091 1525
mp 108 15017 15092
= 1370 568
imp 15094 89
all 15095
imp 15096 89
= 15009 567
= 15011 567
imp 15099 873
imp 15098 15100
imp 15097 15101
= 2558 516
imp 15103 89
all 15104
imp 15105 89
+ 569 225
= 15107 515
+ 15039 127
= 15109 515
imp 15110 204
imp 15108 15111
imp 15106 15112
all 15113
= 2586 725
imp 15115 89
all 15116
imp 15117 89
+ 1668 567
= 15119 655
imp 15120 15055
imp 15118 15121
all 15122
all 15123
spec 15074 112 15085
spec 15124 17 15125
spec 15114 5 15126
spec 15102 1 15127
mp 230 15128 1525
mp 233 15129 1525
mp 236 15130 1525
mp 204 15093 15131
subst 2822 5 1 15132 2854
subst 9393 1 5 15133 9395
refl 14526
law 15135
subst 15013 5 1 15134 15136
= 1 15026
refl 235
law 15139
subst 15138 235 225 1525 15140
subst 4949 235 14526 15137 15141
subst 15010 225 14526 15142 1525
mp 14999 15008 15143
mp 12781 1525 15144
intro 15145
gen 15146
mp 14998 1525 15147
intro 15148
dne 15149
mp 37 1525 15150
intro 15151
gen 15152
mp 255 1525 15153
intro 15154
dne 15155
intro 15156
mp 268 1525 1525
intro 15158
intro 15159
mp 270 1525 15160
intro 15161
dne 15162
mp 268 15157 15163
intro 15164
mp 270 1525 14603
intro 15166
dne 15167
mp 263 15165 15168
intro 15169
mp 271 15170 1525
intro 15171
mp 256 1525 1525
intro 15173
intro 15174
mp 258 1525 15175
intro 15176
dne 15177
mp 256 15172 15178
intro 15179
mp 250 1525 1525
intro 15181
intro 15182
mp 258 1525 15183
intro 15184
dne 15185
mp 250 15180 15186
intro 15187
mp 259 15188 1525
intro 15189
intro 15190
gen 15191
gen 15192
gen 15193
gen 15194
mp 277 14996 15195
intro 15196
s 15009
+ 15198 1
= 15199 15009
imp 15200 89
all 15201
imp 15202 89
spec 181 232 1525
+ 15026 1
= 15205 15009
imp 15206 89
all 15207
imp 15208 89
= 15199 15026
imp 15210 89
all 15211
imp 15212 89
+ 13651 225
s 15214
+ 15215 1
* 568 17
+ 15217 127
= 15216 15218
imp 15219 89
all 15220
imp 15221 89
+ 15218 1
= 15223 5
imp 15224 89
all 15225
imp 15226 89
= 15216 5
imp 15228 89
all 15229
imp 15230 89
imp 15227 15231
imp 15222 15232
+ 14104 567
s 15234
+ 15235 1
= 15236 17
imp 15237 89
all 15238
imp 15239 89
= 15236 5
imp 15241 89
all 15242
imp 15243 89
imp 108 15244
imp 15240 15245
all 15246
s 232
spec 125 15248 1525
spec 15247 235 15249
spec 15233 232 15250
+ 3467 226
+ 15252 1
= 15253 15026
imp 15254 89
all 15255
imp 15256 89
= 15199 15252
imp 15258 89
all 15259
imp 15260 89
+ 13651 568
= 15216 15262
imp 15263 89
all 15264
imp 15265 89
+ 15262 1
= 15267 5
imp 15268 89
all 15269
imp 15270 89
imp 15271 15231
imp 15266 15272
spec 15247 14562 15249
spec 15273 235 15274
+ 3467 223
+ 15276 1
= 15277 15252
imp 15278 89
all 15279
imp 15280 89
= 15199 15276
imp 15282 89
all 15283
imp 15284 89
+ 13651 226
= 15216 15286
imp 15287 89
all 15288
imp 15289 89
+ 15286 1
= 15291 5
imp 15292 89
all 15293
imp 15294 89
imp 15295 15231
imp 15290 15296
+ 231 246
spec 15247 15298 15249
spec 15297 14562 15299
= 15248 15298
= 15198 1
imp 15302 15231
spec 110 15248 1525
spec 15303 15298 15304
= 1 15276
addS 231 112
law 15307
refl 15298
law 15309
subst 15306 15298 15248 15308 15310
mp 15301 15305 15311
mp 15285 15300 15312
+ 3467 1
= 15314 3467
imp 15315 89
all 15316
imp 15317 89
+ 13651 1
= 15319 13651
imp 15320 89
all 15321
imp 15322 89
+ 13651 5
= 15291 15324
imp 15325 89
all 15326
imp 15327 89
imp 4770 15328
imp 15323 15329
+ 14104 1
= 15331 14104
imp 15332 89
all 15333
imp 15334 89
+ 14104 17
+ 15336 1
+ 14104 5
= 15337 15338
imp 15339 89
all 15340
imp 15341 89
imp 108 15342
imp 15335 15343
all 15344
+ 14154 1
= 15346 112
imp 15347 89
all 15348
imp 15349 89
+ 14154 17
+ 15351 1
= 15352 135
imp 15353 89
all 15354
imp 15355 89
imp 108 15356
imp 15350 15357
all 15358
all 15359
spec 144 231 1525
spec 15360 231 15361
spec 15345 246 15362
spec 15330 223 15363
spec 92 231 1525
mp 15318 15364 15365
mp 230 15366 1525
mp 15281 15313 15367
mp 15261 15275 15368
+ 664 1
= 15370 15026
imp 15371 89
all 15372
imp 15373 89
= 15253 664
imp 15375 89
all 15376
imp 15377 89
= 15267 15217
imp 15379 89
all 15380
imp 15381 89
+ 15217 1
= 15383 5
imp 15384 89
all 15385
imp 15386 89
imp 15387 15271
imp 15382 15388
+ 14104 516
+ 15390 1
= 15391 17
imp 15392 89
all 15393
imp 15394 89
= 15391 5
imp 15396 89
all 15397
imp 15398 89
imp 108 15399
imp 15395 15400
all 15401
spec 125 14562 1525
spec 15402 234 15403
spec 15389 235 15404
* 226 168
+ 15406 1
= 15407 664
imp 15408 89
all 15409
imp 15410 89
= 15253 15406
imp 15412 89
all 15413
imp 15414 89
* 568 246
= 15267 15416
imp 15417 89
all 15418
imp 15419 89
+ 15416 1
= 15421 5
imp 15422 89
all 15423
imp 15424 89
imp 15425 15271
imp 15420 15426
spec 15402 14558 15403
spec 15427 234 15428
= 14562 14558
= 15252 1
imp 15431 15271
spec 110 14562 1525
spec 15432 14558 15433
= 1 15406
mulS 223 5
law 15436
refl 14558
law 15438
subst 15435 14558 14562 15437 15439
mp 15430 15434 15440
mp 15415 15429 15441
= 1370 226
imp 15443 89
all 15444
imp 15445 89
= 2558 568
imp 15447 89
all 15448
imp 15449 89
= 15421 569
imp 15451 89
all 15452
imp 15453 89
imp 6153 15454
imp 15450 15455
= 2586 516
imp 15457 89
all 15458
imp 15459 89
* 516 17
+ 15461 1
= 15462 1668
imp 15463 89
all 15464
imp 15465 89
imp 108 15466
imp 15460 15467
all 15468
+ 725 1
= 15470 112
imp 15471 89
all 15472
imp 15473 89
* 725 17
+ 15475 1
= 15476 148
imp 15477 89
all 15478
imp 15479 89
imp 108 15480
imp 15474 15481
all 15482
all 15483
spec 157 223 1525
spec 15484 223 15485
spec 15469 6 15486
spec 15456 1 15487
spec 92 223 1525
mp 15446 15488 15489
mp 186 15490 1525
mp 15411 15442 15491
mp 15378 15405 15492
= 235 235
spec 15372 17 1525
mp 15494 15495 15140
intro 15496
mp 15374 15493 15497
mp 15257 15369 15498
mp 15213 15251 15499
= 235 232
= 15026 1
imp 15502 15227
spec 110 235 1525
spec 15503 232 15504
= 1 15009
refl 232
law 15507
subst 15506 232 225 1525 15508
subst 15502 225 232 15509 1525
mp 15501 15505 15510
mp 15209 15500 15511
mp 15203 15204 15512
intro 15513
imp 204 89
spec 221 1 1525
spec 220 5 15516
mp 15515 15517 1525
mp 186 15514 15518
intro 15519
dne 15520
intro 15521
intro 15522
intro 15523
gen 15524
gen 15525
gen 15526
gen 15527
gen 15528
gen 15529
mp 245 15197 15530
intro 15531
imp 9393 89
spec 209 5 9375
imp 881 873
spec 206 5 1525
spec 15535 1 15536
mp 200 15537 1525
mp 204 15534 15538
subst 9393 1 5 1525 9395
mp 104 1937 15540
mp 108 1525 15541
intro 15542
mp 15533 15539 15543
intro 15544
gen 15545
gen 15546
mp 222 15532 15547
intro 15548
spec 6162 1 6163
spec 9139 5 15550
spec 6533 1 6534
mp 108 15552 1525
mp 187 15553 1525
mp 186 15551 15554
mp 204 15555 1525
mp 6144 6145 15556
intro 15557
dne 15558
intro 15559
intro 15560
gen 15561
gen 15562
mp 215 15549 15563
intro 15564
mp 192 11656 1525
= 224 112
imp 15567 89
all 15568
imp 15569 89
spec 15568 1 1525
+ 223 5
= 15572 1
= 1 133
refl 135
law 15575
subst 15574 135 17 1525 15576
subst 2530 17 135 15577 2799
= 15572 128
+ 51 2475
+ 112 193
+ 127 6
= 1 15582
= 15582 1
+ 127 7679
= 15585 1
+ 51 2415
= 15587 341
refl 2391
law 15589
subst 15588 113 2475 2804 15590
+ 127 341
+ 51 128
= 15592 15593
spec 7921 51 7922
spec 15594 1 15595
subst 15586 2391 15580 15591 15596
= 15582 128
refl 15581
law 15599
subst 15598 193 341 10160 15600
subst 15584 2390 15580 15597 15601
subst 15583 15581 15580 15602 15600
+ 2452 1
+ 2388 5
= 15605 1
+ 2388 1
= 15607 15593
spec 9548 112 9549
spec 15608 1 15609
subst 15606 2391 15580 15591 15610
= 15572 13
refl 419
law 15613
subst 15612 246 2452 8527 15614
subst 15573 15604 15580 15611 15615
subst 15573 15580 15581 15603 15616
subst 15579 193 5 10895 15617
subst 15573 135 17 15578 15618
mp 9134 15571 15619
intro 15620
mp 15570 1525 15621
intro 15622
gen 15623
mp 196 15566 15624
intro 15625
dne 15626
mp 9137 1525 15627
intro 15628
= 112 113
= 1 2483
refl 2055
law 15632
subst 15631 2055 17 2057 15633
subst 15630 0 1 11663 15634
subst 4828 25 5 1525 15635
mp 37 1525 15636
intro 15637
dne 15638
mp 9137 1525 15639
intro 15640
mp 192 15629 15641
intro 15642
dne 15643
mp 9137 1525 15644
intro 15645
gen 15646
mp 107 1525 15647
intro 15648
dne 15649
intro 15650
intro 15651
gen 15652
gen 15653
mp 211 15565 15654
intro 15655
imp 186 89
= 8 168
imp 15658 89
all 15659
imp 15660 89
imp 15657 15661
all 15662
imp 206 15663
all 15664
imp 97 89
imp 15666 11691
all 15667
ind 206
mp 97 1525 2856
intro 15670
dne 15671
intro 15672
gen 15673
mp 15668 15669 15674
= 25 246
imp 15676 89
all 15677
imp 15678 89
spec 175 1 1525
spec 174 17 15680
imp 11753 918
spec 15682 1 1525
imp 1094 4841
spec 175 17 1525
spec 15684 1 15685
mp 121 15686 1525
subst 4760 193 5 10895 15687
mp 9137 1525 15688
intro 15689
mp 881 15683 15690
mp 873 15681 15691
subst 11749 193 5 10895 15692
mp 15679 1525 15693
intro 15694
gen 15695
mp 196 15566 15696
intro 15697
dne 15698
mp 15661 1525 15699
intro 15700
spec 97 6 1525
subst 11674 0 1 11663 15702
mp 15661 1525 15703
intro 15704
mp 192 15701 15705
intro 15706
dne 15707
intro 15708
gen 15709
intro 15710
gen 15711
mp 15665 15675 15712
mp 207 15656 15713
intro 15714
= 193 0
imp 15716 89
= 6 193
imp 15718 89
all 15719
imp 15720 89
imp 15717 15721
imp 198 15722
all 15723
= 0 0
imp 15725 89
= 0 193
imp 15727 89
all 15728
imp 15729 89
imp 15726 15730
ind 198
refl 0
law 15733
mp 15725 1525 15734
intro 15735
dne 15736
intro 15737
mp 15731 15732 15738
= 193 193
spec 15719 1 1525
refl 193
law 15742
mp 15740 15741 15743
intro 15744
intro 15745
intro 15746
gen 15747
mp 15724 15739 15748
mp 199 15715 15749
intro 15750
mp 186 15551 1525
spec 110 1 1525
spec 109 5 15753
subst 2822 5 1 1525 2854
mp 9393 15754 15755
mp 204 15752 15756
mp 6144 6145 15757
intro 15758
intro 15759
gen 15760
gen 15761
mp 190 15751 15762
intro 15763
nz 1
law 15765
+ 5 193
= 15767 10116
+ 1 6
= 15769 10146
= 6 0
imp 15770 15771
+ 1 168
= 15773 13
= 168 5
imp 15774 15775
all 15776
spec 46 193 1525
spec 15777 0 15778
spec 15772 5 15779
+ 17 6
= 15781 1
= 1 2055
refl 10116
law 15784
subst 15783 10116 5 10120 15785
subst 10096 5 10116 15786 1525
+ 17 7679
= 15788 1
+ 17 341
= 15790 10105
spec 7764 51 7765
spec 15791 1 15792
subst 15789 8993 10093 10103 15793
= 15781 25
refl 15767
law 15796
subst 15795 193 341 10160 15797
subst 15782 8992 10093 15794 15798
subst 15782 10093 7 10135 15799
subst 15782 7 10116 15787 15800
mp 15768 15780 15801
mp 15716 15766 15802
mp 89 1525 15803
intro 15804
gen 15805
mp 179 1525 15806
intro 15807
dne 15808
intro 15809
gen 15810
mp 182 15764 15811
intro 15812
spec 12035 1 1525
+ 246 5
= 15815 193
= 1 135
refl 25
law 15818
subst 15817 25 5 1525 15819
subst 2822 5 25 15820 2854
= 15815 1
+ 51 42
s 25
= 1 3726
= 3726 1
+ 42 51
+ 5 112
+ 15828 51
= 15829 1
+ 1 2450
spec 8994 17 8996
+ 1 2474
+ 5 2479
= 15834 8
refl 15833
law 15836
subst 15835 2474 2450 2478 15837
+ 15828 1
= 15839 7762
spec 22 17 7463
spec 15840 51 15841
subst 15830 15833 15831 15838 15842
subst 15830 15831 15823 15832 15843
s 42
= 1 15829
+ 42 0
s 15847
+ 15828 0
s 15849
= 15850 193
add0 42
law 15852
refl 15848
law 15854
subst 15851 15847 42 15853 15855
addS 42 0
law 15857
subst 15830 15848 15845 15856 15858
refl 15827
law 15860
subst 15846 15827 15845 15859 15861
= 3726 193
spec 2476 1 2477
refl 15824
law 15865
subst 15863 25 42 15864 15866
subst 15826 15845 15827 15862 15867
subst 15826 15827 15823 15844 15868
subst 15825 15824 15823 15869 15866
+ 2452 5
= 15871 1
+ 51 135
= 15873 341
refl 10105
law 15875
subst 15874 25 42 15864 15876
= 15604 2391
spec 9548 17 9549
spec 15878 1 15879
subst 15872 10105 15823 15877 15880
= 15815 13
refl 169
law 15883
subst 15882 168 2450 2495 15884
subst 15822 10104 15823 15881 15885
subst 15822 15823 15824 15870 15886
subst 15816 25 5 15821 15887
mp 170 15814 15888
intro 15889
mp 12037 1525 15890
intro 15891
gen 15892
mp 107 1525 15893
intro 15894
dne 15895
intro 15896
gen 15897
gen 15898
mp 176 15813 15899
intro 15900
+ 113 5
= 15902 18
= 2416 113
= 2415 112
imp 15904 15905
= 5576 8
= 5575 5
imp 15907 15908
all 15909
spec 40 113 1525
spec 15910 17 15911
spec 15906 5 15912
+ 2415 17
= 15914 1
+ 1 15828
+ 133 5
= 1 15917
= 15917 1
+ 2378 5
= 15920 1
+ 5 2475
spec 32 112 7780
+ 17 2415
= 15924 25
refl 7762
law 15926
subst 15925 113 2475 2804 15927
+ 2378 1
+ 17 128
= 15929 15930
spec 7420 112 7421
spec 15931 1 15932
subst 15921 7762 15922 15928 15933
subst 15921 15922 15916 15923 15934
= 15917 13
spec 2802 5 2803
refl 159
law 15938
subst 15936 135 15828 15937 15939
subst 15919 15839 15916 15935 15940
subst 15918 159 15916 15941 15939
+ 2475 5
+ 2641 17
= 15944 1
+ 1 135
+ 5 133
= 15947 8
refl 15946
law 15949
subst 15948 135 15828 15937 15950
+ 2641 1
= 15952 2394
spec 22 112 7463
spec 15953 5 15954
subst 15945 15946 15916 15951 15955
= 15914 42
refl 15902
law 15958
subst 15957 113 2475 2804 15959
subst 15915 15943 15916 15956 15960
subst 15915 15916 159 15942 15961
subst 15915 159 18 1525 15962
mp 15903 15913 15963
mp 114 2528 15964
intro 15965
mp 132 1525 15966
intro 15967
gen 15968
mp 162 1525 15969
intro 15970
dne 15971
intro 15972
gen 15973
gen 15974
gen 15975
mp 167 15901 15976
intro 15977
* 225 112
+ 15979 1
= 15980 146
imp 15981 89
all 15982
imp 15983 89
* 567 127
+ 15985 1
= 15986 15979
imp 15987 89
all 15988
imp 15989 89
+ 8142 8013
+ 15979 15991
= 15992 146
spec 15988 15991 1525
+ 8167 64
+ 15985 15995
= 15996 8650
= 1 7304
refl 1010
law 15999
subst 15998 1010 127 1525 16000
subst 6834 127 1010 16001 6836
* 7304 5
+ 8167 16003
+ 15985 16004
* 7304 1
= 16005 16006
= 1 2415
refl 113
law 16009
subst 16008 113 17 1525 16010
subst 2530 17 113 16011 2799
= 16005 1
+ 8142 8276
+ 7344 16014
+ 64 16015
* 1010 113
* 7304 2415
= 1 16018
= 16018 1
+ 5 225
* 16021 2475
+ 17 567
* 16023 2641
= 16024 1
+ 64 8142
+ 7344 8276
+ 16026 16027
+ 8166 8167
* 127 567
+ 7363 16030
+ 16029 16031
= 16032 1
+ 8142 16027
+ 64 16034
+ 8167 16031
+ 8166 16036
= 16037 8185
+ 8167 7390
+ 7363 9533
= 16039 16040
spec 10566 7344 10567
spec 16041 8276 16042
refl 16035
law 16044
subst 16038 16034 16015 16043 16045
+ 16029 1
+ 8166 9533
= 16047 16048
spec 8296 8142 8297
spec 16049 16027 16050
subst 16033 16035 16016 16046 16051
* 5 2475
* 225 2475
+ 16053 16054
* 17 2641
* 567 2641
+ 16056 16057
= 16058 1
+ 16026 16054
+ 16029 16057
= 16061 16047
= 16057 1
+ 7676 15979
+ 7986 15985
= 16065 1
+ 7344 15979
+ 7363 15985
= 16068 7390
spec 7993 112 7994
refl 16067
law 16071
subst 16069 15979 8276 16070 16072
+ 1 15985
= 16065 16074
refl 16064
law 16076
subst 16075 7676 7344 7995 16077
subst 16066 16067 16027 16073 16078
* 567 8
+ 7986 7992
= 16080 16081
* 515 8
* 515 5
+ 16084 10710
= 16083 16085
all 16086
spec 74 225 1525
spec 16087 1 16088
spec 16082 112 16089
subst 16063 16064 16027 16079 16090
refl 16060
law 16092
subst 16062 16054 16027 16091 16093
+ 1 16057
= 16058 16095
= 16056 1
+ 59 8142
+ 69 8167
= 16099 10403
refl 16098
law 16101
subst 16100 59 64 9593 16102
spec 7530 1 7531
spec 72 112 16104
subst 16097 16098 16026 16103 16105
refl 16055
law 16107
subst 16096 16053 16026 16106 16108
subst 16059 16060 16028 16094 16109
* 16023 1
+ 70 7992
= 16111 16112
* 135 1
+ 847 59
= 16114 16115
all 16116
spec 80 5 1525
spec 16117 225 16118
spec 16113 2475 16119
subst 16025 16055 16028 16110 16120
subst 16025 16028 16016 16052 16121
* 16021 113
* 16023 2415
= 16124 16111
refl 16123
law 16126
subst 16125 113 2475 2804 16127
* 1 2415
= 16018 16129
spec 7623 5 7624
refl 16017
law 16132
subst 16130 1010 16021 16131 16133
subst 16020 16123 16022 16128 16134
subst 16020 16022 16016 16122 16135
subst 16019 16017 16016 16136 16133
+ 7344 8142
+ 64 16138
+ 8276 16139
+ 7363 8167
+ 8166 16141
+ 16030 16142
= 16143 1
+ 8276 16138
+ 64 16145
+ 16030 16141
+ 8166 16147
= 16148 8185
= 16147 1
+ 8276 8142
+ 7344 16151
+ 16030 8167
+ 7363 16153
= 16154 7390
+ 16030 1
+ 1 16030
= 16156 16157
spec 15 8276 1525
spec 16158 8142 16159
refl 16152
law 16161
subst 16155 16151 16014 16160 16162
+ 16030 7390
+ 7363 16156
= 16164 16165
* 225 515
+ 16167 8
+ 16167 1
+ 5 16169
= 16168 16170
all 16171
spec 34 8276 1525
spec 16172 7344 16173
spec 16166 8142 16174
subst 16150 16152 16015 16163 16175
refl 16146
law 16177
subst 16149 16145 16015 16176 16178
+ 16030 8185
+ 8166 16156
= 16180 16181
spec 16172 64 16173
spec 16182 16138 16183
subst 16144 16146 16016 16179 16184
* 1010 1
+ 8142 16186
+ 8276 16187
+ 16030 16004
= 16189 16156
= 16004 1
+ 64 7344
+ 8142 16192
+ 8166 7363
+ 8167 16194
= 16195 1
+ 8142 7344
+ 64 16197
+ 8167 7363
+ 8166 16199
= 16200 8185
spec 10404 7344 10405
refl 16198
law 16203
subst 16201 16197 16138 16202 16204
+ 8167 8185
= 16206 16048
spec 10566 64 10567
spec 16207 7344 16208
subst 16196 16198 16139 16205 16209
= 16004 9533
= 16003 1
* 16021 1
* 16023 5
= 16214 1
+ 59 7676
+ 69 7986
= 16217 1
+ 64 7676
+ 8166 7986
= 16220 8185
refl 16219
law 16222
subst 16221 7676 7344 7995 16223
= 16217 7999
refl 16216
law 16226
subst 16225 59 64 9593 16227
subst 16218 16219 16192 16224 16228
spec 16113 1 16119
subst 16215 16216 16192 16229 16230
= 16003 64
refl 16186
law 16233
subst 16232 1010 16021 16131 16234
subst 16212 16213 16192 16231 16235
refl 16187
law 16237
subst 16211 16186 16192 16236 16238
subst 16191 16193 16139 16210 16239
refl 16188
law 16241
subst 16190 16187 16139 16240 16242
+ 1 16004
= 16005 16244
+ 15979 16187
refl 16246
law 16247
subst 16245 15979 8276 16070 16248
subst 16013 16188 16140 16243 16249
subst 16013 16140 16016 16185 16250
subst 16013 16016 16017 16137 16251
subst 16007 113 17 16012 16252
subst 15997 1010 127 16002 16253
mp 15993 15994 16254
intro 16255
mp 15990 1525 16256
intro 16257
gen 16258
mp 116 1525 16259
intro 16260
dne 16261
mp 15984 1525 16262
intro 16263
gen 16264
mp 131 1525 16265
intro 16266
dne 16267
intro 16268
intro 16269
gen 16270
gen 16271
gen 16272
gen 16273
mp 158 15978 16274
intro 16275
+ 2380 1
= 16277 133
imp 16278 89
all 16279
imp 16280 89
+ 1487 1
= 16282 2380
imp 16283 89
all 16284
imp 16285 89
+ 2380 8
= 16287 133
spec 16284 8 1525
+ 1487 18
= 16290 2475
+ 7304 1
= 16290 16292
= 16290 1
+ 5 2385
+ 1 16295
+ 1010 113
+ 7304 2415
= 1 16298
= 16298 1
+ 16021 2475
+ 16023 2641
= 16302 1
+ 1 2385
+ 5 16304
spec 32 2385 7780
+ 225 2475
+ 5 16307
+ 567 2641
+ 17 16309
= 16310 25
= 16309 1
+ 1 2380
+ 5 1487
= 16314 8
spec 7623 112 7624
refl 16313
law 16317
subst 16315 2380 2385 16316 16318
+ 515 8
+ 5 5644
= 16320 16321
all 16322
spec 34 225 1525
spec 16323 1 16324
spec 2466 112 16325
subst 16312 16313 16304 16319 16326
refl 16308
law 16328
subst 16311 16307 16304 16327 16329
+ 16023 1
+ 17 2118
= 16331 16332
spec 7420 225 7421
spec 16333 2475 16334
subst 16303 16308 16305 16330 16335
subst 16303 16305 16296 16306 16336
+ 16021 113
+ 16023 2415
= 16339 16331
refl 16338
law 16341
subst 16340 113 2475 2804 16342
+ 1 2415
= 16298 16344
refl 16297
law 16346
subst 16345 1010 16021 16131 16347
subst 16300 16338 16301 16343 16348
subst 16300 16301 16296 16337 16349
subst 16299 16297 16296 16350 16347
+ 2385 13
+ 127 567
+ 16353 4876
= 16354 1
+ 1 16021
+ 112 16356
+ 5 16023
+ 127 16358
= 16359 1
+ 112 16021
+ 1 16361
+ 127 16023
+ 5 16363
= 16364 8
+ 127 25
= 16366 15930
spec 7921 5 7922
spec 16367 225 16368
refl 16362
law 16370
subst 16365 16361 16295 16369 16371
spec 2395 16021 7929
subst 16360 16362 16296 16372 16373
+ 225 13
+ 112 16375
+ 567 4876
+ 127 16377
= 16378 128
= 16377 1
+ 1 1010
+ 5 7304
= 16382 8
refl 16381
law 16384
subst 16383 1010 16021 16131 16385
spec 2466 5 16325
subst 16380 16381 16356 16386 16387
refl 16376
law 16389
subst 16379 16375 16356 16388 16390
+ 16353 1
+ 127 2118
= 16392 16393
+ 1010 1
= 16395 7918
all 16396
spec 23 112 1525
spec 16397 225 16398
spec 16394 13 16399
subst 16355 16376 16357 16391 16400
subst 16355 16357 16296 16374 16401
+ 2385 8
+ 16353 18
= 16404 16392
refl 16403
law 16406
subst 16405 8 13 7722 16407
+ 1 18
= 16290 16409
refl 16287
law 16411
subst 16410 2380 2385 16316 16412
subst 16294 16403 16352 16408 16413
subst 16294 16352 16296 16402 16414
subst 16294 16296 16297 16351 16415
subst 16293 113 17 16012 16416
subst 16291 1010 127 16002 16417
mp 16288 16289 16418
intro 16419
mp 16286 1525 16420
intro 16421
gen 16422
mp 116 1525 16423
intro 16424
dne 16425
mp 16281 1525 16426
intro 16427
gen 16428
mp 131 1525 16429
intro 16430
dne 16431
intro 16432
intro 16433
gen 16434
gen 16435
gen 16436
gen 16437
mp 145 16276 16438
intro 16439
= 2393 17
spec 11947 8 1525
+ 225 18
= 16443 1
= 16443 13
= 1 5575
subst 16446 2415 112 1525 5705
subst 9331 112 2415 16447 13223
+ 1 2641
+ 5575 5
= 1 16450
= 16450 1
+ 5885 5
= 16453 1
+ 5 2801
spec 32 127 7780
+ 17 1010
= 16457 25
spec 2406 1 2407
refl 2394
law 16460
subst 16458 128 2801 16459 16461
+ 5885 1
+ 17 1653
= 16463 16464
spec 7420 127 7421
spec 16465 1 16466
subst 16454 2394 16455 16462 16467
subst 16454 16455 16449 16456 16468
= 16450 13
spec 2406 5 2407
refl 2416
law 16472
subst 16470 2415 2641 16471 16473
subst 16452 15952 16449 16469 16474
subst 16451 2416 16449 16475 16473
+ 127 13
+ 225 4876
= 16478 1
+ 5 5575
= 16480 8
refl 16344
law 16482
subst 16481 2415 2641 16471 16483
spec 2467 1 2468
spec 7920 5 16485
subst 16479 16344 16449 16484 16486
= 16443 1653
refl 2393
law 16489
subst 16488 8 13 7722 16490
subst 16444 16477 16449 16487 16491
subst 16444 16449 2416 16476 16492
subst 16445 2415 112 16448 16493
subst 16444 113 17 16012 16494
mp 16441 16442 16495
intro 16496
mp 11949 1525 16497
intro 16498
gen 16499
mp 116 1525 16500
intro 16501
dne 16502
mp 2111 1525 16503
intro 16504
gen 16505
mp 116 1525 16506
intro 16507
dne 16508
intro 16509
intro 16510
gen 16511
gen 16512
gen 16513
mp 126 16440 16514
intro 16515
= 10116 1
spec 106 0 1525
= 2055 1
subst 16519 5 1 1525 10120
mp 16517 16518 16520
intro 16521
intro 16522
gen 16523
gen 16524
mp 111 16516 16525
intro 16526
= 10141 193
spec 100 51 1525
= 1 6
subst 16530 193 341 10160 15743
subst 10145 341 193 16531 10143
mp 16528 16529 16532
intro 16533
gen 16534
mp 103 16527 16535
intro 16536
spec 95 1 1525
spec 3 1 1525
mp 3 16538 16539
intro 16540
gen 16541
mp 98 16537 16542
intro 16543
= 10146 1
spec 90 0 1525
mp 16545 16546 10150
intro 16547
gen 16548
mp 93 16544 16549
intro 16550
* 69 193
* 5 193
* 17 16553
= 16552 16554
imp 84 16555
all 16556
* 59 0
* 1 0
* 5 16559
= 16558 16560
ind 84
* 69 0
= 16563 1
* 5 0
* 17 0
= 16566 70
= 1 16565
mul0 1
law 16569
refl 16559
law 16571
subst 16568 16559 0 16570 16572
refl 16565
law 16574
subst 16567 0 16559 16573 16575
= 1 16566
mul0 5
law 16578
subst 16577 16565 0 16579 16575
subst 11657 16565 16560 16576 16580
mul0 59
law 16582
subst 16564 0 16560 16581 16583
mp 16561 16562 16584
* 903 6
= 16586 1
+ 82 69
* 903 5
+ 16589 903
= 16590 1
+ 83 69
+ 10817 903
= 16593 1
+ 59 5
* 17 16595
+ 69 17
* 112 16597
= 16598 847
* 17 6
= 1 16600
mulS 5 1
law 16602
refl 16553
law 16604
subst 16601 16553 16595 16603 16605
refl 16596
law 16607
subst 16599 16595 16553 16606 16608
= 1 16598
+ 69 1
* 112 16611
+ 10817 847
= 16612 16613
spec 8363 59 8364
spec 16614 5 16615
subst 16610 16596 16592 16616 16608
subst 16594 16596 16554 16609 16617
= 16590 9898
refl 16588
law 16620
subst 16619 82 83 1525 16621
subst 16591 16592 16554 16618 16622
mulS 69 1
law 16624
subst 16587 16588 16554 16623 16625
intro 16626
gen 16627
mp 16557 16585 16628
gen 16629
gen 16630
mp 87 16551 16631
intro 16632
* 4856 5
= 16634 1
* 1 18
* 5 4856
= 16637 1
+ 9501 64
+ 8142 8166
= 16640 1
+ 70 64
+ 148 8166
+ 148 1
= 16643 16644
spec 66 1 1525
spec 65 5 16646
refl 16642
law 16648
subst 16645 64 59 16647 16649
+ 1 8166
= 16640 16651
spec 65 17 16646
refl 16639
law 16654
subst 16652 9501 70 16653 16655
subst 16641 16642 77 16650 16656
* 5 113
+ 8142 59
= 16658 16659
spec 73 17 7567
spec 16660 5 16661
subst 16638 16639 77 16657 16662
* 4856 1
* 1 4856
= 16664 16665
spec 66 18 1525
spec 16666 1 16667
subst 16635 16636 77 16663 16668
gen 16669
gen 16670
gen 16671
mp 81 16633 16672
intro 16673
* 17 15767
* 17 193
+ 69 16676
= 16675 16677
imp 72 16678
all 16679
* 5 10146
+ 59 16565
= 16681 16682
ind 72
* 17 10116
= 16685 1
= 69 1
+ 59 0
+ 69 0
= 16689 16611
refl 16688
law 16691
subst 16690 0 16565 16580 16692
= 1 16689
add0 59
law 16695
subst 16694 16688 59 16696 16692
subst 16687 16688 16682 16693 16697
= 16685 70
refl 16681
law 16700
subst 16699 10146 1 10150 16701
subst 16686 59 16682 16698 16702
mp 16683 16684 16703
* 112 15781
= 16705 1
* 17 9
* 112 395
= 16708 1
+ 68 17
* 112 18
+ 16711 112
= 16712 1
+ 71 17
+ 903 148
+ 16715 112
= 16716 1
+ 70 17
+ 69 16718
+ 148 112
+ 903 16720
+ 903 1
= 16721 16722
* 112 6
= 1 16724
mulS 17 1
law 16726
refl 16676
law 16728
subst 16725 16676 16718 16727 16729
refl 16719
law 16731
subst 16723 16718 16676 16730 16732
+ 16715 1
+ 903 16644
= 16734 16735
+ 8137 5
+ 16737 1
+ 8137 8
= 16738 16739
all 16740
spec 23 69 1525
spec 16741 70 16742
spec 16736 17 16743
subst 16717 16719 16677 16733 16744
= 16712 2475
refl 16710
law 16747
subst 16746 68 71 1525 16748
subst 16713 16714 16677 16745 16749
mulS 17 8
law 16751
subst 16709 16710 16677 16750 16752
= 16705 847
addS 5 1
law 16755
refl 16675
law 16757
subst 16754 15767 9 16756 16758
subst 16706 16707 16677 16753 16759
intro 16760
gen 16761
mp 16680 16704 16762
gen 16763
gen 16764
mp 75 16674 16765
intro 16766
= 16553 14305
imp 65 16768
all 16769
= 16559 48
ind 65
= 16565 1
* 0 5
= 1 16774
spec 49 1 1525
refl 48
law 16777
subst 16775 48 0 16776 16778
subst 16773 0 48 16779 16570
mp 16771 16772 16780
= 16600 1
= 16597 1
+ 64 5
* 6 17
= 1 16785
spec 62 1 1525
spec 61 5 16787
refl 14305
law 16789
subst 16786 14305 16784 16788 16790
= 16597 42
refl 16595
law 16793
subst 16792 59 64 1525 16794
subst 16783 16784 14305 16791 16795
subst 16782 16595 14305 16796 16603
intro 16797
gen 16798
mp 16770 16781 16799
gen 16800
mp 67 16767 16801
intro 16802
* 6 193
+ 16553 193
= 16804 16805
imp 61 16806
all 16807
+ 16559 0
= 14445 16809
ind 61
= 14449 1
+ 16565 0
= 1 16813
add0 16559
law 16815
refl 16809
law 16817
subst 16814 16809 16559 16816 16818
subst 11657 16559 16809 16819 16573
subst 16812 0 16809 16820 14453
mp 16810 16811 16821
* 168 6
= 16823 1
+ 10368 168
= 16825 1
+ 60 6
+ 69 5
+ 16828 168
= 16829 1
+ 60 5
s 16831
+ 16828 17
s 16833
= 16834 1
+ 16595 1
s 16836
+ 16597 5
s 16838
= 16839 1
+ 16595 193
+ 16597 6
= 16842 15769
refl 16841
law 16844
subst 16843 16595 16553 16606 16845
= 1 16842
addS 16595 1
law 16848
subst 16847 16841 16837 16849 16845
subst 16840 16841 16805 16846 16850
= 16834 193
+ 16828 1
+ 16611 5
= 16853 16854
+ 993 1
+ 16722 5
= 16856 16857
all 16858
spec 29 59 1525
spec 16859 1 16860
spec 16855 5 16861
refl 16832
law 16863
subst 16852 16831 16836 16862 16864
subst 16835 16837 16805 16851 16865
addS 60 5
law 16867
subst 16830 16832 16805 16866 16868
= 16825 15773
subst 16870 58 60 1525 14574
subst 16826 16827 16805 16869 16871
mulS 6 1
law 16873
subst 16824 14572 16805 16872 16874
intro 16875
gen 16876
mp 16808 16822 16877
gen 16878
mp 63 16803 16879
intro 16880
* 51 193
= 16882 193
imp 56 16883
all 16884
* 51 0
= 16886 0
ind 56
mul0 51
law 16889
mp 16887 16888 16890
* 51 6
= 16892 1
+ 55 51
+ 342 51
= 16895 1
+ 55 0
s 16897
+ 342 0
s 16899
= 16900 1
s 55
= 343 193
refl 16902
law 16904
subst 16903 55 1 1525 16905
= 16900 193
add0 55
law 16908
refl 16898
law 16910
subst 16907 16897 55 16909 16911
subst 16901 16902 193 16906 16912
addS 55 0
law 16914
subst 16896 16898 193 16913 16915
mulS 51 1
law 16917
subst 16893 16894 193 16916 16918
intro 16919
gen 16920
mp 16885 16891 16921
mp 57 16881 16922
intro 16923
= 7513 1
+ 16559 1
+ 16565 5
= 16927 1
= 16927 13
refl 16926
law 16930
subst 16929 16559 0 16570 16931
subst 16928 2 1 16539 16932
mulS 1 0
law 16934
subst 16925 16926 1 16933 16935
gen 16936
mp 54 16924 16937
intro 16938
* 0 193
= 16940 0
imp 49 16941
all 16942
* 0 0
= 16944 0
ind 49
mul0 0
law 16947
mp 16945 16946 16948
* 0 6
= 16950 1
+ 48 0
+ 16774 0
= 16953 1
add0 48
law 16955
subst 16954 48 0 1525 16956
mulS 0 1
law 16958
subst 16951 16952 0 16957 16959
intro 16960
gen 16961
mp 16943 16949 16962
mp 50 16939 16963
intro 16964
= 113 25
imp 16966 12781
= 128 8
= 127 5
imp 16968 16969
all 16970
spec 40 17 1525
spec 16971 5 16972
spec 16967 1 16973
= 135 1
= 15828 1
spec 14 5 10142
subst 16976 13 8 16977 1525
subst 16975 42 8 16978 15864
mp 36 16974 16979
intro 16980
gen 16981
gen 16982
gen 16983
mp 47 16965 16984
intro 16985
+ 17 193
= 16987 15767
imp 16988 37
imp 38 16989
all 16990
= 10116 10146
imp 16992 104
ind 38
subst 16519 10146 1 10150 1525
subst 1934 10116 1 16995 15786
intro 16996
mp 16993 16994 16997
= 15824 9
inj 25 8
law 17000
+ 112 6
= 17002 1
subst 17003 15767 9 16756 1525
= 1 17002
addS 17 1
law 17006
refl 16987
law 17008
subst 17005 16987 15824 17007 17009
subst 15826 16987 9 17004 17010
mp 16999 17001 17011
mp 36 1525 17012
intro 17013
intro 17014
gen 17015
mp 16991 16998 17016
gen 17017
gen 17018
mp 41 16986 17019
intro 17020
+ 112 18
= 17022 1
+ 4856 5
= 17024 1
+ 4876 1
+ 17 112
+ 17027 1
= 17028 8212
spec 7420 17 7421
spec 17029 1 17030
= 17024 13
spec 2476 5 2477
refl 19
law 17034
subst 17032 18 4876 17033 17035
subst 17025 17026 31 17031 17036
= 1 17024
+ 4856 1
= 17039 8211
spec 2418 5 2419
spec 17040 1 17041
subst 17038 19 20 17042 17035
subst 17023 19 31 17037 17043
gen 17044
gen 17045
gen 17046
mp 35 17021 17047
intro 17048
+ 17 13
+ 135 17
= 1 17051
spec 2418 1 2419
spec 7419 5 17053
refl 26
law 17055
subst 17052 26 17050 17054 17056
= 17022 113
refl 20
law 17059
subst 17058 8 13 7722 17060
subst 17023 17050 26 17057 17061
subst 17025 20 26 17062 17042
gen 17063
gen 17064
gen 17065
mp 30 17049 17066
intro 17067
+ 18 193
+ 17 15767
= 17069 17070
imp 21 17071
all 17072
+ 8 0
+ 5 10146
= 17074 17075
ind 21
+ 18 0
= 17078 1
= 18 25
= 1 10116
refl 10146
law 17082
subst 17081 10146 1 10150 17083
subst 17080 1 10146 17084 13294
add0 8
law 17086
subst 17079 8 17075 17085 17087
mp 17076 17077 17088
+ 4856 6
= 17090 1
s 19
s 17024
= 17093 1
s 20
s 17022
= 17096 1
+ 17 9
+ 112 395
= 17099 113
= 1 15781
subst 17101 15767 9 16756 15797
refl 17098
law 17103
subst 17100 9 15767 17102 17104
= 1 17099
addS 17 8
law 17107
subst 17106 17098 17095 17108 17104
subst 17097 17098 17070 17105 17109
= 17093 193
refl 17092
law 17112
subst 17111 19 20 1525 17113
subst 17094 17095 17070 17110 17114
addS 18 1
law 17116
subst 17091 17092 17070 17115 17117
intro 17118
gen 17119
mp 17073 17089 17120
gen 17121
gen 17122
mp 24 17068 17123
intro 17124
= 15767 10088
imp 14 17126
all 17127
= 10146 2
ind 14
+ 0 5
= 1 17131
refl 2
law 17133
subst 17132 2 1 16539 17134
subst 16517 1 2 17135 10150
mp 17129 17130 17136
= 395 1
s 13
= 1 10091
spec 11 1 1525
spec 10 5 17141
subst 17140 10088 17139 17142 10162
= 395 193
refl 9
law 17145
subst 17144 8 13 1525 17146
subst 17138 17139 10088 17143 17147
subst 15782 9 10088 17148 16756
intro 17149
gen 17150
mp 17128 17137 17151
gen 17152
mp 16 17125 17153
intro 17154
+ 6 193
s 15767
= 17156 17157
imp 10 17158
all 17159
+ 193 0
= 17161 10147
ind 10
+ 6 0
= 17164 1
subst 15718 1 10146 17084 15743
add0 193
law 17167
subst 17165 193 10147 17166 17168
mp 17162 17163 17169
+ 168 6
= 17171 1
s 7
s 10094
= 17174 1
s 9
s 395
= 17177 193
refl 17176
law 17179
subst 17178 9 15767 17102 17180
= 17174 193
refl 17173
law 17183
subst 17182 7 9 1525 17184
subst 17175 17176 17157 17181 17185
addS 6 1
law 17187
subst 17172 17173 17157 17186 17188
intro 17189
gen 17190
mp 17160 17170 17191
gen 17192
mp 12 17155 17193
intro 17194
+ 0 193
= 17196 193
imp 3 17197
all 17198
+ 0 0
= 17200 0
ind 3
add0 0
law 17203
mp 17201 17202 17204
+ 0 6
= 17206 1
s 2
s 17131
= 17209 193
refl 17208
law 17211
subst 17210 2 1 1525 17212
addS 0 1
law 17214
subst 17207 17208 193 17213 17215
intro 17216
gen 17217
mp 17199 17205 17218
mp 4 17195 17219"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 3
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 3 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 4 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 7 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n0 + n4) = n1)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3))))))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) :=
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
