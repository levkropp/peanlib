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
s 1
v n0
+ 2 3
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 1 3
v n1
* 1 12
s 13
= 11 14
imp 15 7
all 16
imp 17 7
v n2
* 3 14
+ 20 0
= 19 21
imp 22 7
all 23
imp 24 7
imp 25 7
imp 18 26
imp 27 7
* 2 12
s 29
= 4 30
imp 31 7
all 32
imp 33 7
* 3 30
+ 35 1
= 19 36
imp 37 7
all 38
imp 39 7
imp 40 7
imp 34 41
imp 42 7
s 5
s 44
+ 45 3
v n8
= 46 47
imp 48 7
all 49
imp 50 7
s 19
+ 52 3
v n4
* 44 54
s 55
= 53 56
imp 57 7
all 58
imp 59 7
v n5
* 3 56
+ 62 19
= 61 63
imp 64 7
all 65
imp 66 7
imp 67 7
imp 60 68
imp 69 7
s 12
+ 71 3
* 45 54
s 73
= 72 74
imp 75 7
all 76
imp 77 7
* 3 74
+ 79 12
= 61 80
imp 81 7
all 82
imp 83 7
imp 84 7
imp 78 85
imp 86 7
+ 19 12
s 88
+ 89 3
s 45
* 91 54
s 92
= 90 93
imp 94 7
all 95
imp 96 7
* 3 93
+ 98 88
= 61 99
imp 100 7
all 101
imp 102 7
imp 103 7
imp 97 104
imp 105 7
imp 87 106
imp 70 107
imp 51 108
all 109
all 110
all 111
s 54
+ 113 3
s 61
* 115 12
s 116
= 114 117
imp 118 7
all 119
imp 120 7
* 3 117
+ 122 54
= 19 123
imp 124 7
all 125
imp 126 7
imp 127 7
imp 121 128
imp 129 7
imp 130 7
imp 112 131
imp 132 7
imp 133 7
imp 43 134
imp 135 7
imp 136 7
imp 28 137
imp 138 7
imp 139 7
all 140
imp 141 7
imp 142 7
all 143
imp 144 7
s 47
= 46 146
imp 147 7
all 148
imp 149 7
imp 150 108
all 151
all 152
all 153
+ 44 3
s 115
* 156 12
s 157
= 155 158
imp 159 7
all 160
imp 161 7
* 3 158
+ 163 5
= 19 164
imp 165 7
all 166
imp 167 7
imp 168 7
imp 162 169
imp 170 7
imp 171 7
imp 154 172
imp 173 7
imp 174 7
imp 43 175
imp 176 7
imp 177 7
imp 28 178
imp 179 7
imp 180 7
all 181
imp 182 7
imp 183 7
all 184
imp 185 7
= 53 12
imp 187 7
all 188
imp 189 7
imp 186 190
imp 145 191
imp 10 192
all 193
all 194
all 195"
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
= 216 5
imp 217 89
all 218
imp 219 89
imp 220 197
all 221
* 51 5
s 223
= 216 224
imp 225 89
all 226
imp 227 89
* 1 224
+ 229 0
= 17 230
imp 231 89
all 232
imp 233 89
imp 234 89
imp 228 235
imp 236 89
s 51
+ 238 1
* 238 5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 1 241
+ 246 51
= 17 247
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
s 112
s 255
+ 256 1
= 257 0
imp 258 89
all 259
imp 260 89
* 255 127
s 262
= 169 263
imp 264 89
all 265
imp 266 89
v n5
* 1 263
+ 269 17
= 268 270
imp 271 89
all 272
imp 273 89
imp 274 89
imp 267 275
imp 276 89
* 256 127
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 268 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
s 18
+ 293 1
s 256
* 295 127
s 296
= 294 297
imp 298 89
all 299
imp 300 89
* 1 297
+ 302 18
= 268 303
imp 304 89
all 305
imp 306 89
imp 307 89
imp 301 308
imp 309 89
imp 292 310
imp 277 311
imp 261 312
all 313
all 314
all 315
imp 237 89
imp 316 317
imp 318 89
imp 319 89
imp 254 320
imp 321 89
imp 322 89
imp 237 323
imp 324 89
imp 325 89
all 326
imp 327 89
imp 328 89
all 329
imp 330 89
= 216 6
imp 332 89
all 333
imp 334 89
all 335
= 257 51
imp 337 89
all 338
imp 339 89
imp 340 312
all 341
all 342
all 343
imp 254 89
imp 344 345
imp 346 89
imp 347 89
imp 254 348
imp 349 89
imp 350 89
imp 237 351
imp 352 89
imp 353 89
all 354
imp 355 89
imp 356 89
all 357
imp 358 89
= 7 255
imp 360 89
all 361
imp 362 89
* 255 1
+ 364 5
= 365 17
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
imp 372 89
all 373
imp 374 89
all 375
all 376
* 168 112
s 378
= 7 379
imp 380 89
all 381
imp 382 89
* 379 1
+ 384 5
= 385 127
imp 386 89
all 387
imp 388 89
imp 389 89
imp 383 390
imp 391 89
* 1 379
+ 393 5
= 127 394
imp 395 89
all 396
imp 397 89
imp 398 89
imp 383 399
imp 400 89
imp 392 401
all 402
all 403
all 404
all 405
imp 401 89
all 407
imp 408 89
all 409
all 410
all 411
= 216 17
imp 413 89
all 414
imp 415 89
= 216 69
imp 417 89
all 418
imp 419 89
imp 220 420
imp 416 421
all 422
all 423
* 112 1
= 425 17
imp 426 89
all 427
imp 428 89
= 425 69
imp 430 89
all 431
imp 432 89
imp 429 433
all 434
all 435
all 436
imp 173 108
all 438
all 439
= 25 69
imp 441 89
all 442
imp 443 89
imp 220 444
all 445
all 446
= 8 112
imp 448 89
all 449
imp 450 89
= 59 17
imp 452 89
all 453
imp 454 89
imp 451 455
imp 220 456
all 457
imp 121 89
imp 458 459
imp 460 89
imp 461 89
imp 220 462
imp 463 89
imp 464 89
all 465
imp 466 89
all 467
all 468
* 5 5
* 5 470
s 471
= 58 472
imp 473 89
all 474
imp 475 89
imp 220 476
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
= 59 268
imp 495 89
all 496
imp 497 89
imp 494 498
imp 220 499
all 500
= 25 112
imp 502 89
all 503
imp 504 89
= 7 17
imp 506 89
all 507
imp 508 89
* 168 268
s 510
* 511 5
* 255 268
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
imp 220 547
all 548
= 7 112
imp 550 89
all 551
imp 552 89
* 6 127
s 554
* 555 1
* 263 17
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
imp 416 568
all 569
all 570
s 364
+ 479 5
* 572 573
+ 17 574
* 1 573
+ 576 17
* 577 255
+ 578 5
= 575 579
all 580
all 581
all 582
all 583
* 263 1
= 585 5
imp 586 89
all 587
imp 588 89
+ 268 5
= 590 270
imp 591 89
all 592
imp 593 89
imp 594 89
imp 267 595
imp 596 89
imp 589 597
imp 277 598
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
imp 451 612
imp 220 613
all 614
= 5 270
imp 616 89
all 617
imp 618 89
imp 619 89
imp 267 620
imp 621 89
= 169 268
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
imp 451 660
imp 615 661
imp 608 662
all 663
all 664
all 665
all 666
imp 401 494
all 668
all 669
all 670
all 671
imp 200 509
all 673
all 674
s 127
+ 676 1
s 268
= 677 678
imp 679 89
all 680
imp 681 89
* 676 5
+ 683 112
= 684 268
* 676 1
+ 686 17
= 687 268
imp 688 204
imp 685 689
imp 682 690
all 691
all 692
all 693
all 694
all 695
all 696
= 169 255
imp 698 89
all 699
imp 700 89
+ 364 17
= 702 127
imp 703 89
all 704
imp 705 89
imp 706 89
imp 701 707
imp 708 89
= 365 127
imp 710 89
all 711
imp 712 89
imp 713 89
imp 363 714
imp 715 89
imp 716 104
imp 709 717
all 718
all 719
all 720
all 721
imp 401 392
all 723
all 724
all 725
all 726
= 7 263
imp 728 89
all 729
imp 730 89
+ 269 5
= 268 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 731 737
imp 738 89
imp 739 104
imp 277 740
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
imp 458 773
imp 220 774
all 775
all 776
all 777
all 778
+ 255 1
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
imp 814 401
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
= 268 758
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
= 257 873
imp 874 89
all 875
imp 876 89
imp 877 312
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
imp 254 901
imp 902 89
imp 903 89
imp 237 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
= 257 805
imp 913 89
all 914
imp 915 89
imp 916 312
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
imp 254 939
imp 940 89
imp 941 89
imp 237 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
s 805
s 951
= 257 952
imp 953 89
all 954
imp 955 89
imp 956 312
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
imp 254 984
imp 985 89
imp 986 89
imp 237 987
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
= 257 634
imp 1009 89
all 1010
imp 1011 89
imp 1012 312
all 1013
all 1014
all 1015
imp 794 89
imp 1016 1017
imp 1018 89
imp 1019 89
imp 254 1020
imp 1021 89
imp 1022 89
imp 237 1023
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
= 677 112
imp 1036 89
all 1037
imp 1038 89
s 133
+ 1040 1
= 1041 135
imp 1042 89
all 1043
imp 1044 89
imp 108 1045
imp 1039 1046
all 1047
all 1048
all 1049
all 1050
= 780 241
imp 1052 89
all 1053
imp 1054 89
+ 246 112
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1055 1061
imp 1062 89
imp 1063 89
imp 344 1064
imp 1065 89
imp 1066 89
imp 254 1067
imp 1068 89
imp 1069 89
imp 237 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
= 1 51
imp 1078 1079
all 1080
= 780 224
imp 1082 89
all 1083
imp 1084 89
+ 229 112
= 17 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1085 1091
imp 1092 89
imp 1093 89
imp 316 1094
imp 1095 89
imp 1096 89
imp 254 1097
imp 1098 89
imp 1099 89
imp 237 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 191
all 1109
s 873
= 257 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 312
all 1116
all 1117
all 1118
s 882
* 1120 5
s 1121
= 780 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 112
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1119 1136
imp 1137 89
imp 1138 89
imp 254 1139
imp 1140 89
imp 1141 89
imp 237 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
= 257 838
imp 1151 89
all 1152
imp 1153 89
imp 1154 312
all 1155
all 1156
all 1157
s 627
* 1159 5
s 1160
= 677 1161
imp 1162 89
all 1163
imp 1164 89
* 1 1161
+ 1166 127
= 17 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1165 1172
imp 1173 89
imp 1174 89
imp 1158 1175
imp 1176 89
imp 1177 89
imp 254 1178
imp 1179 89
imp 1180 89
imp 237 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
s 838
= 257 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 312
all 1195
all 1196
all 1197
s 1159
* 1199 5
s 1200
= 780 1201
imp 1202 89
all 1203
imp 1204 89
* 1 1201
+ 1206 112
= 17 1207
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
imp 1205 1212
imp 1213 89
imp 1214 89
imp 1198 1215
imp 1216 89
imp 1217 89
imp 254 1218
imp 1219 89
imp 1220 89
imp 237 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
= 17 8
imp 1230 89
imp 1229 1231
imp 1232 89
imp 1233 89
imp 1189 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1150 1242
all 1243
all 1244
= 677 922
imp 1246 89
all 1247
imp 1248 89
+ 927 127
= 17 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1249 1255
imp 1256 89
imp 1257 89
imp 920 1258
imp 1259 89
imp 1260 89
imp 254 1261
imp 1262 89
imp 1263 89
imp 237 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 950 104
imp 1272 1273
all 1274
all 1275
= 257 951
imp 1277 89
all 1278
imp 1279 89
imp 1280 312
all 1281
all 1282
all 1283
* 964 5
s 1285
= 677 1286
imp 1287 89
all 1288
imp 1289 89
* 1 1286
+ 1291 127
= 17 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1290 1297
imp 1298 89
imp 1299 89
imp 1284 1300
imp 1301 89
imp 1302 89
imp 254 1303
imp 1304 89
imp 1305 89
imp 237 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
= 780 1286
imp 1315 89
all 1316
imp 1317 89
+ 1291 112
= 17 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 1318 1324
imp 1325 89
imp 1326 89
imp 1284 1327
imp 1328 89
imp 1329 89
imp 254 1330
imp 1331 89
imp 1332 89
imp 237 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 104
imp 1314 1342
all 1343
all 1344
imp 1345 89
imp 1276 1346
imp 1347 89
all 1348
all 1276
+ 127 112
s 1351
+ 1352 1
= 1353 967
imp 1354 89
all 1355
imp 1356 89
+ 972 1351
= 17 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 1357 1363
imp 1364 89
imp 1365 89
imp 960 1366
imp 1367 89
imp 1368 89
imp 254 1369
imp 1370 89
imp 1371 89
imp 237 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1341 1380
imp 1272 1381
all 1382
all 1383
all 1384
+ 678 1
= 1386 1161
imp 1387 89
all 1388
imp 1389 89
+ 1166 268
= 17 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1390 1396
imp 1397 89
imp 1398 89
imp 1158 1399
imp 1400 89
imp 1401 89
imp 254 1402
imp 1403 89
imp 1404 89
imp 237 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
= 677 1201
imp 1414 89
all 1415
imp 1416 89
+ 1206 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1198 1426
imp 1427 89
imp 1428 89
imp 254 1429
imp 1430 89
imp 1431 89
imp 237 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
s 1190
= 257 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 312
all 1446
all 1447
all 1448
s 1199
* 1450 5
s 1451
= 780 1452
imp 1453 89
all 1454
imp 1455 89
* 1 1452
+ 1457 112
= 17 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1456 1463
imp 1464 89
imp 1465 89
imp 1449 1466
imp 1467 89
imp 1468 89
imp 254 1469
imp 1470 89
imp 1471 89
imp 237 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
= 1 18
imp 1480 1481
imp 1440 1482
imp 1413 1483
all 1484
all 1485
all 1486
all 1487
imp 1341 108
imp 1272 1489
all 1490
all 1491
all 1492
imp 912 220
all 1494
all 1495
imp 1031 220
imp 416 1497
all 1498
all 1499
= 112 193
imp 1501 89
all 1502
hyp
spec 221 17 1504
= 239 112
imp 1506 89
all 1507
imp 1508 89
= 216 238
imp 1510 89
all 1511
imp 1512 89
= 239 5
imp 1514 89
all 1515
imp 1516 89
imp 1517 220
imp 1513 1518
imp 108 220
imp 416 1520
all 1521
spec 125 51 1504
spec 1522 238 1523
spec 1519 17 1524
spec 102 51 1504
mp 1513 1525 1526
mp 1509 1527 1504
mp 608 1505 1528
= 780 17
imp 1530 89
all 1531
imp 1532 89
spec 1034 1 1504
+ 0 127
s 1535
+ 1536 1
= 1537 112
imp 1538 89
all 1539
imp 1540 89
= 677 1536
imp 1542 89
all 1543
imp 1544 89
+ 0 268
s 1546
= 1386 1547
imp 1548 89
all 1549
imp 1550 89
+ 1547 1
= 1552 5
imp 1553 89
all 1554
imp 1555 89
= 1386 5
imp 1557 89
all 1558
imp 1559 89
imp 1556 1560
imp 1551 1561
+ 1159 1
= 1563 17
imp 1564 89
all 1565
imp 1566 89
= 1563 5
imp 1568 89
all 1569
imp 1570 89
imp 108 1571
imp 1567 1572
all 1573
+ 0 112
s 1575
spec 125 255 1504
spec 1574 1576 1577
spec 1562 17 1578
= 255 1576
= 676 1
imp 1581 1560
spec 110 255 1504
spec 1582 1576 1583
+ 51 112
= 1 1536
= 1536 1
+ 112 51
+ 1 127
= 128 1589
spec 15 112 1504
spec 1590 51 1591
+ 127 51
= 1 1593
= 1593 1
+ 112 0
s 1596
+ 127 0
s 1598
= 1599 193
add0 112
law 1601
refl 1597
law 1603
subst 1600 1596 112 1602 1604
addS 112 0
law 1606
subst 1595 1597 255 1605 1607
refl 1588
law 1609
subst 1594 1588 255 1608 1610
= 1536 193
spec 3 112 1504
refl 1576
law 1614
subst 1612 1575 112 1613 1615
subst 1587 255 1588 1611 1616
subst 1587 1588 1585 1592 1617
subst 1586 1576 1585 1618 1615
subst 1581 1588 1585 1592 1611
subst 1581 1585 1576 1619 1620
mp 1580 1584 1621
mp 1545 1579 1622
+ 5 127
+ 1624 1
= 1625 112
imp 1626 89
all 1627
imp 1628 89
= 1537 1624
imp 1630 89
all 1631
imp 1632 89
+ 17 268
= 1552 1634
imp 1635 89
all 1636
imp 1637 89
+ 1634 1
= 1639 5
imp 1640 89
all 1641
imp 1642 89
imp 1643 1556
imp 1638 1644
+ 0 627
s 1646
+ 1647 1
= 1648 17
imp 1649 89
all 1650
imp 1651 89
= 1648 5
imp 1653 89
all 1654
imp 1655 89
imp 108 1656
imp 1652 1657
all 1658
+ 1 112
spec 125 1576 1504
spec 1659 1660 1661
spec 1645 17 1662
= 128 127
imp 1664 89
all 1665
imp 1666 89
+ 268 1
= 1668 5
imp 1669 89
all 1670
imp 1671 89
= 1552 18
imp 1673 89
all 1674
imp 1675 89
imp 1672 1676
imp 416 1677
+ 0 17
s 1679
+ 1680 1
= 1681 135
imp 1682 89
all 1683
imp 1684 89
imp 108 1685
imp 608 1686
all 1687
all 1688
spec 1050 0 1504
spec 1689 1 1690
spec 1688 112 1691
spec 1678 112 1692
imp 950 220
imp 608 1694
spec 1499 5 1504
spec 1695 1 1696
= 239 168
imp 1698 89
all 1699
imp 1700 89
= 239 6
imp 1702 89
all 1703
imp 1704 89
imp 1705 220
spec 439 51 1504
spec 1706 5 1707
subst 1517 127 6 1504 1504
mp 1701 1708 1709
mp 416 1697 1710
mp 1031 1711 1504
mp 220 1693 1712
spec 92 112 1504
mp 1667 1713 1714
mp 1633 1663 1715
= 1660 17
= 1624 1
imp 1718 1643
spec 110 1660 1504
spec 1719 17 1720
= 1 112
= 1386 1122
imp 1723 89
all 1724
imp 1725 89
+ 1127 268
= 17 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 1726 1732
imp 1733 89
imp 1734 89
imp 1119 1735
imp 1736 89
imp 1737 89
imp 254 1738
imp 1739 89
imp 1740 89
imp 237 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
= 1563 884
imp 1750 89
all 1751
imp 1752 89
+ 889 627
= 17 1754
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1753 1759
imp 1760 89
imp 1761 89
imp 881 1762
imp 1763 89
imp 1764 89
imp 254 1765
imp 1766 89
imp 1767 89
imp 237 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
+ 873 1
= 1777 1286
imp 1778 89
all 1779
imp 1780 89
+ 1291 634
= 17 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 1781 1787
imp 1788 89
imp 1789 89
imp 1284 1790
imp 1791 89
imp 1792 89
imp 254 1793
imp 1794 89
imp 1795 89
imp 237 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
= 780 967
imp 1805 89
all 1806
imp 1807 89
+ 972 112
= 17 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1808 1814
imp 1815 89
imp 1816 89
imp 960 1817
imp 1818 89
imp 1819 89
imp 254 1820
imp 1821 89
imp 1822 89
imp 237 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
= 1 1624
imp 1831 1832
imp 1804 1833
imp 1272 1834
v n10
= 257 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 312
all 1841
all 1842
all 1843
* 873 5
s 1845
= 1386 1846
imp 1847 89
all 1848
imp 1849 89
* 1 1846
+ 1851 268
= 17 1852
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
imp 1850 1857
imp 1858 89
imp 1859 89
imp 1844 1860
imp 1861 89
imp 1862 89
imp 254 1863
imp 1864 89
imp 1865 89
imp 237 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
s 1836
= 257 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 312
all 1880
all 1881
all 1882
* 1111 5
s 1884
= 677 1885
imp 1886 89
all 1887
imp 1888 89
* 1 1885
+ 1890 127
= 17 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
imp 1889 1896
imp 1897 89
imp 1898 89
imp 1883 1899
imp 1900 89
imp 1901 89
imp 254 1902
imp 1903 89
imp 1904 89
imp 237 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
s 1875
= 257 1914
imp 1915 89
all 1916
imp 1917 89
imp 1918 312
all 1919
all 1920
all 1921
s 1111
* 1923 5
s 1924
= 780 1925
imp 1926 89
all 1927
imp 1928 89
* 1 1925
+ 1930 112
= 17 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1929 1936
imp 1937 89
imp 1938 89
imp 1922 1939
imp 1940 89
imp 1941 89
imp 254 1942
imp 1943 89
imp 1944 89
imp 237 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 1481
imp 1913 1954
imp 1874 1955
all 1956
all 1957
spec 1487 5 1504
spec 1958 1 1959
spec 1485 112 1960
spec 1835 17 1961
mp 1031 1962 1504
= 257 627
imp 1964 89
all 1965
imp 1966 89
imp 1967 312
all 1968
all 1969
all 1970
* 255 5
s 1972
= 1777 1973
imp 1974 89
all 1975
imp 1976 89
* 1 1973
+ 1978 634
= 17 1979
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 1977 1984
imp 1985 89
imp 1986 89
imp 1971 1987
imp 1988 89
imp 1989 89
imp 254 1990
imp 1991 89
imp 1992 89
imp 237 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
subst 2001 127 6 1504 1504
mp 1776 1963 2002
= 1563 1973
imp 2004 89
all 2005
imp 2006 89
+ 1978 627
= 17 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2007 2013
imp 2014 89
imp 2015 89
imp 1971 2016
imp 2017 89
imp 2018 89
imp 254 2019
imp 2020 89
imp 2021 89
imp 237 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
s 6
= 678 193
refl 676
law 2033
subst 2032 127 6 1504 2034
subst 2030 676 2031 2035 1504
mp 1749 2003 2036
refl 17
law 2038
subst 1722 17 1660 2037 2039
mp 1717 1721 2040
mp 1629 1716 2041
mp 1541 1623 2042
mp 1039 1504 2043
intro 2044
gen 2045
mp 1033 1534 2046
intro 2047
dne 2048
mp 1533 1504 2049
intro 2050
gen 2051
mp 1503 1529 2052
intro 2053
dne 2054
intro 2055
intro 2056
intro 2057
gen 2058
gen 2059
gen 2060
intro 2061
= 17 193
imp 2063 89
all 2064
spec 221 5 1504
mp 416 2066 1504
= 257 1159
imp 2068 89
all 2069
imp 2070 89
imp 2071 312
all 2072
all 2073
all 2074
* 256 5
s 2076
= 677 2077
imp 2078 89
all 2079
imp 2080 89
* 1 2077
+ 2082 127
= 17 2083
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 2081 2088
imp 2089 89
imp 2090 89
imp 2075 2091
imp 2092 89
imp 2093 89
imp 254 2094
imp 2095 89
imp 2096 89
imp 237 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
spec 1495 1 1504
spec 1494 5 2106
= 1386 1973
imp 2108 89
all 2109
imp 2110 89
+ 1978 268
= 17 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2111 2117
imp 2118 89
imp 2119 89
imp 1971 2120
imp 2121 89
imp 2122 89
imp 254 2123
imp 2124 89
imp 2125 89
imp 237 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
subst 2134 17 193 1504 1504
mp 2105 2107 2135
mp 416 1504 2136
intro 2137
gen 2138
mp 2065 2067 2139
intro 2140
dne 2141
intro 2142
intro 2143
gen 2144
gen 2145
mp 1500 2062 2146
intro 2147
imp 1150 220
all 2149
imp 1495 2150
all 2151
imp 1078 220
all 2153
ind 1495
= 1 5
spec 1080 1 1504
mp 1078 2157 1504
refl 1
law 2159
subst 2156 1 51 2158 2160
spec 92 51 1504
subst 220 51 1 2161 2162
intro 2163
gen 2164
mp 2154 2155 2165
imp 1341 89
all 2167
spec 1034 6 1504
spec 1522 1 1523
spec 1521 5 2170
imp 1229 220
spec 2172 1 1504
mp 1341 2173 1504
mp 220 2171 2174
= 677 967
imp 2176 89
all 2177
imp 2178 89
+ 972 127
= 17 2180
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 2179 2185
imp 2186 89
imp 2187 89
imp 960 2188
imp 2189 89
imp 2190 89
imp 254 2191
imp 2192 89
imp 2193 89
imp 237 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 1480 108
imp 1440 2203
imp 1953 108
imp 1913 2205
all 2206
spec 1492 168 1504
spec 2207 1 2208
spec 2204 5 2209
mp 1341 2210 1504
mp 2202 2211 1504
mp 204 2175 2212
mp 416 1504 2213
intro 2214
gen 2215
mp 2168 2169 2216
intro 2217
dne 2218
intro 2219
gen 2220
intro 2221
gen 2222
mp 2152 2166 2223
mp 1496 2148 2224
intro 2225
= 17 0
imp 2227 89
spec 198 17 1504
mp 2228 2229 1504
spec 130 1 1504
+ 127 5
= 2232 1
spec 1590 1 1591
subst 2233 1660 17 2040 2234
mp 114 2231 2235
intro 2236
mp 132 1504 2237
intro 2238
gen 2239
mp 1033 1534 2240
intro 2241
dne 2242
mp 117 1504 2243
intro 2244
gen 2245
mp 1503 2230 2246
intro 2247
dne 2248
mp 108 1504 2249
intro 2250
= 1 17
= 677 224
imp 2253 89
all 2254
imp 2255 89
+ 229 127
= 17 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2256 2262
imp 2263 89
imp 2264 89
imp 316 2265
imp 2266 89
imp 2267 89
imp 254 2268
imp 2269 89
imp 2270 89
imp 237 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
spec 1109 5 1504
subst 2134 17 0 1504 1504
mp 2279 2280 2281
refl 5
law 2283
subst 2252 5 0 2282 2284
spec 97 1 1504
subst 204 0 5 2285 2286
mp 108 1504 2287
intro 2288
mp 2228 2251 2289
intro 2290
dne 2291
intro 2292
intro 2293
gen 2294
gen 2295
gen 2296
mp 1493 2226 2297
intro 2298
+ 268 127
s 2300
+ 2301 1
= 2302 1452
imp 2303 89
all 2304
imp 2305 89
+ 1457 2300
= 17 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2306 2312
imp 2313 89
imp 2314 89
imp 1449 2315
imp 2316 89
imp 2317 89
imp 254 2318
imp 2319 89
imp 2320 89
imp 237 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
= 677 1925
imp 2330 89
all 2331
imp 2332 89
+ 1930 127
= 17 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2333 2339
imp 2340 89
imp 2341 89
imp 1922 2342
imp 2343 89
imp 2344 89
imp 254 2345
imp 2346 89
imp 2347 89
imp 237 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 1953 104
imp 2356 2357
v n11
s 2359
s 2360
= 257 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 312
all 2366
all 2367
all 2368
s 952
* 2370 5
s 2371
= 677 2372
imp 2373 89
all 2374
imp 2375 89
* 1 2372
+ 2377 127
= 17 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2376 2383
imp 2384 89
imp 2385 89
imp 2369 2386
imp 2387 89
imp 2388 89
imp 254 2389
imp 2390 89
imp 2391 89
imp 237 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
= 780 2372
imp 2401 89
all 2402
imp 2403 89
+ 2377 112
= 17 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
imp 2404 2410
imp 2411 89
imp 2412 89
imp 2369 2413
imp 2414 89
imp 2415 89
imp 254 2416
imp 2417 89
imp 2418 89
imp 237 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 104
imp 2400 2428
all 2429
spec 1276 256 1504
spec 2430 1 2431
spec 2358 18 2432
mp 1480 2433 1504
= 1563 1846
imp 2435 89
all 2436
imp 2437 89
+ 1851 627
= 17 2439
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 2438 2444
imp 2445 89
imp 2446 89
imp 1844 2447
imp 2448 89
imp 2449 89
imp 254 2450
imp 2451 89
imp 2452 89
imp 237 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
= 780 1885
imp 2462 89
all 2463
imp 2464 89
+ 1890 112
= 17 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2465 2471
imp 2472 89
imp 2473 89
imp 1883 2474
imp 2475 89
imp 2476 89
imp 254 2477
imp 2478 89
imp 2479 89
imp 237 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
+ 627 112
s 2489
+ 2490 1
= 2491 1925
imp 2492 89
all 2493
imp 2494 89
+ 1930 2489
= 17 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2495 2501
imp 2502 89
imp 2503 89
imp 1922 2504
imp 2505 89
imp 2506 89
imp 254 2507
imp 2508 89
imp 2509 89
imp 237 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2488 2518
imp 2461 2519
= 257 2359
imp 2521 89
all 2522
imp 2523 89
imp 2524 312
all 2525
all 2526
all 2527
* 951 5
s 2529
= 677 2530
imp 2531 89
all 2532
imp 2533 89
* 1 2530
+ 2535 127
= 17 2536
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 2534 2541
imp 2542 89
imp 2543 89
imp 2528 2544
imp 2545 89
imp 2546 89
imp 254 2547
imp 2548 89
imp 2549 89
imp 237 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
= 257 2360
imp 2559 89
all 2560
imp 2561 89
imp 2562 312
all 2563
all 2564
all 2565
* 952 5
s 2567
= 780 2568
imp 2569 89
all 2570
imp 2571 89
* 1 2568
+ 2573 112
= 17 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2572 2579
imp 2580 89
imp 2581 89
imp 2566 2582
imp 2583 89
imp 2584 89
imp 254 2585
imp 2586 89
imp 2587 89
imp 237 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
= 1353 2372
imp 2597 89
all 2598
imp 2599 89
+ 2377 1351
= 17 2601
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 2600 2606
imp 2607 89
imp 2608 89
imp 2369 2609
imp 2610 89
imp 2611 89
imp 254 2612
imp 2613 89
imp 2614 89
imp 237 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2596 2623
imp 2558 2624
all 2625
spec 1384 112 1504
spec 2626 17 2627
spec 2520 5 2628
mp 1413 2629 1504
mp 1440 2630 1504
mp 2329 2434 2631
intro 2632
intro 2633
intro 2634
gen 2635
gen 2636
gen 2637
gen 2638
mp 1488 2299 2639
intro 2640
= 780 1161
imp 2642 89
all 2643
imp 2644 89
+ 1166 112
= 17 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2645 2651
imp 2652 89
imp 2653 89
imp 1158 2654
imp 2655 89
imp 2656 89
imp 254 2657
imp 2658 89
imp 2659 89
imp 237 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
= 963 1452
imp 2669 89
all 2670
imp 2671 89
+ 1457 961
= 17 2673
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
imp 2672 2678
imp 2679 89
imp 2680 89
imp 1449 2681
imp 2682 89
imp 2683 89
imp 254 2684
imp 2685 89
imp 2686 89
imp 237 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2668 2696
imp 2697 89
imp 2698 89
all 2699
= 780 1846
imp 2701 89
all 2702
imp 2703 89
+ 1851 112
= 17 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2704 2710
imp 2711 89
imp 2712 89
imp 1844 2713
imp 2714 89
imp 2715 89
imp 254 2716
imp 2717 89
imp 2718 89
imp 237 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
= 963 1925
imp 2728 89
all 2729
imp 2730 89
+ 1930 961
= 17 2732
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
imp 2731 2737
imp 2738 89
imp 2739 89
imp 1922 2740
imp 2741 89
imp 2742 89
imp 254 2743
imp 2744 89
imp 2745 89
imp 237 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2727 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 1229 2760
spec 1003 17 1504
spec 2761 1 2762
mp 1341 2763 1504
+ 112 268
s 2765
+ 2766 1
= 2767 1925
imp 2768 89
all 2769
imp 2770 89
+ 1930 2765
= 17 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 2771 2777
imp 2778 89
imp 2779 89
imp 1922 2780
imp 2781 89
imp 2782 89
imp 254 2783
imp 2784 89
imp 2785 89
imp 237 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
= 677 1846
imp 2795 89
all 2796
imp 2797 89
+ 1851 127
= 17 2799
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
imp 2798 2804
imp 2805 89
imp 2806 89
imp 1844 2807
imp 2808 89
imp 2809 89
imp 254 2810
imp 2811 89
imp 2812 89
imp 237 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2727 104
imp 2821 2822
= 780 2530
imp 2824 89
all 2825
imp 2826 89
+ 2535 112
= 17 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2827 2833
imp 2834 89
imp 2835 89
imp 2528 2836
imp 2837 89
imp 2838 89
imp 254 2839
imp 2840 89
imp 2841 89
imp 237 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 104
imp 2558 2851
all 2852
spec 1276 112 1504
spec 2853 1 2854
spec 2823 17 2855
mp 2668 1504 1504
intro 2857
intro 2858
mp 2697 1504 2859
intro 2860
dne 2861
mp 2668 2856 2862
mp 1413 2863 1504
mp 2695 1504 1504
intro 2865
intro 2866
mp 2697 1504 2867
intro 2868
dne 2869
subst 2794 1 17 2864 2870
mp 2329 1504 2871
intro 2872
gen 2873
mp 2700 2764 2874
intro 2875
dne 2876
intro 2877
intro 2878
gen 2879
gen 2880
gen 2881
mp 1385 2641 2882
intro 2883
spec 1348 1 1504
mp 1276 1504 1504
intro 2886
intro 2887
mp 1347 2885 2888
intro 2889
dne 2890
gen 2891
mp 1350 2884 2892
intro 2893
imp 1831 104
imp 2202 2895
all 2896
all 2897
imp 2898 89
imp 1345 2899
imp 2900 89
imp 1348 2901
all 2902
imp 1108 104
imp 2279 2904
all 2905
all 2906
= 677 241
imp 2908 89
all 2909
imp 2910 89
+ 246 127
= 17 2912
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 2911 2917
imp 2918 89
imp 2919 89
imp 344 2920
imp 2921 89
imp 2922 89
imp 254 2923
imp 2924 89
imp 2925 89
imp 237 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 1078 104
imp 2934 2935
all 2936
all 2937
imp 2938 89
imp 2907 2939
imp 2940 89
ind 1348
= 17 1
spec 1109 1 1504
mp 1108 2944 1504
subst 2156 1 0 2945 2160
mp 2279 2280 1504
subst 2943 0 1 2946 2947
intro 2948
intro 2949
gen 2950
gen 2951
mp 2907 1504 2952
spec 1080 5 1504
mp 2934 2954 1504
subst 2943 51 1 2161 2955
intro 2956
intro 2957
gen 2958
gen 2959
mp 2938 2953 2960
intro 2961
mp 2941 2942 2962
mp 1345 1504 1504
intro 2964
intro 2965
mp 1347 1504 2966
intro 2967
dne 2968
mp 1345 1504 2969
= 112 8
imp 2971 89
imp 2488 2972
imp 2973 89
imp 2974 89
imp 2821 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2596 1231
imp 2983 89
imp 2984 89
imp 2558 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 1480 2993
spec 1244 17 1504
spec 2994 5 2995
mp 2202 2996 1504
= 112 17
v n12
= 257 2999
imp 3000 89
all 3001
imp 3002 89
imp 3003 312
all 3004
all 3005
all 3006
* 1190 5
s 3008
= 677 3009
imp 3010 89
all 3011
imp 3012 89
* 1 3009
+ 3014 127
= 17 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3013 3020
imp 3021 89
imp 3022 89
imp 3007 3023
imp 3024 89
imp 3025 89
imp 254 3026
imp 3027 89
imp 3028 89
imp 237 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
s 2999
= 257 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 312
all 3043
all 3044
all 3045
* 1441 5
s 3047
= 780 3048
imp 3049 89
all 3050
imp 3051 89
* 1 3048
+ 3053 112
= 17 3054
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
imp 3052 3059
imp 3060 89
imp 3061 89
imp 3046 3062
imp 3063 89
imp 3064 89
imp 254 3065
imp 3066 89
imp 3067 89
imp 237 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
= 127 8
imp 3077 89
imp 3076 3078
imp 3079 89
imp 3080 89
imp 3037 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
= 1386 1925
imp 3089 89
all 3090
imp 3091 89
+ 1930 268
= 17 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3092 3098
imp 3099 89
imp 3100 89
imp 1922 3101
imp 3102 89
imp 3103 89
imp 254 3104
imp 3105 89
imp 3106 89
imp 237 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
v n13
= 257 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 312
all 3121
all 3122
all 3123
* 1875 5
s 3125
= 677 3126
imp 3127 89
all 3128
imp 3129 89
* 1 3126
+ 3131 127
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
imp 254 3143
imp 3144 89
imp 3145 89
imp 237 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
s 3116
= 257 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 312
all 3160
all 3161
all 3162
* 1914 5
s 3164
= 780 3165
imp 3166 89
all 3167
imp 3168 89
* 1 3165
+ 3170 112
= 17 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3169 3176
imp 3177 89
imp 3178 89
imp 3163 3179
imp 3180 89
imp 3181 89
imp 254 3182
imp 3183 89
imp 3184 89
imp 237 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 1231
imp 3194 89
imp 3195 89
imp 3154 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 2427 3204
spec 1244 127 1504
spec 3205 17 3206
mp 3115 3207 1504
= 127 112
= 268 127
= 627 1
+ 112 17
= 1351 1
= 1 268
refl 127
law 3215
subst 3214 127 8 1504 3216
= 1660 18
= 1 127
= 1563 3009
imp 3220 89
all 3221
imp 3222 89
+ 3014 627
= 17 3224
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 3223 3229
imp 3230 89
imp 3231 89
imp 3007 3232
imp 3233 89
imp 3234 89
imp 254 3235
imp 3236 89
imp 3237 89
imp 237 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
= 1777 3126
imp 3247 89
all 3248
imp 3249 89
+ 3131 634
= 17 3251
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3250 3256
imp 3257 89
imp 3258 89
imp 3124 3259
imp 3260 89
imp 3261 89
imp 254 3262
imp 3263 89
imp 3264 89
imp 237 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
= 780 3126
imp 3274 89
all 3275
imp 3276 89
+ 3131 112
= 17 3278
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 3277 3283
imp 3284 89
imp 3285 89
imp 3124 3286
imp 3287 89
imp 3288 89
imp 254 3289
imp 3290 89
imp 3291 89
imp 237 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
= 127 1
imp 3300 3301
imp 3273 3302
v n14
= 257 3304
imp 3305 89
all 3306
imp 3307 89
imp 3308 312
all 3309
all 3310
all 3311
* 2360 5
s 3313
= 677 3314
imp 3315 89
all 3316
imp 3317 89
* 1 3314
+ 3319 127
= 17 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 3318 3325
imp 3326 89
imp 3327 89
imp 3312 3328
imp 3329 89
imp 3330 89
imp 254 3331
imp 3332 89
imp 3333 89
imp 237 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
= 780 3314
imp 3343 89
all 3344
imp 3345 89
+ 3319 112
= 17 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3346 3352
imp 3353 89
imp 3354 89
imp 3312 3355
imp 3356 89
imp 3357 89
imp 254 3358
imp 3359 89
imp 3360 89
imp 237 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 104
imp 3342 3370
all 3371
all 3372
s 3304
= 257 3374
imp 3375 89
all 3376
imp 3377 89
imp 3378 312
all 3379
all 3380
all 3381
* 2361 5
s 3383
= 677 3384
imp 3385 89
all 3386
imp 3387 89
* 1 3384
+ 3389 127
= 17 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
imp 3388 3395
imp 3396 89
imp 3397 89
imp 3382 3398
imp 3399 89
imp 3400 89
imp 254 3401
imp 3402 89
imp 3403 89
imp 237 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
= 780 3384
imp 3413 89
all 3414
imp 3415 89
+ 3389 112
= 17 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 3416 3422
imp 3423 89
imp 3424 89
imp 3382 3425
imp 3426 89
imp 3427 89
imp 254 3428
imp 3429 89
imp 3430 89
imp 237 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 104
imp 3412 3440
all 3441
all 3442
imp 3443 89
imp 3373 3444
mp 3373 1504 1504
intro 3446
intro 3447
mp 3445 1504 3448
intro 3449
dne 3450
spec 3372 112 3451
spec 3303 5 3452
mp 3246 3453 1504
mp 3037 3454 1504
refl 112
law 3456
subst 3219 112 5 3455 3457
= 25 18
= 1386 3048
imp 3460 89
all 3461
imp 3462 89
+ 3053 268
= 17 3464
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 3463 3469
imp 3470 89
imp 3471 89
imp 3046 3472
imp 3473 89
imp 3474 89
imp 254 3475
imp 3476 89
imp 3477 89
imp 237 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
= 1563 3165
imp 3487 89
all 3488
imp 3489 89
+ 3170 627
= 17 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 3490 3496
imp 3497 89
imp 3498 89
imp 3163 3499
imp 3500 89
imp 3501 89
imp 254 3502
imp 3503 89
imp 3504 89
imp 237 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
= 112 1
imp 3193 3514
imp 3513 3515
mp 3443 1504 1504
intro 3517
intro 3518
mp 3445 1504 3519
intro 3520
dne 3521
spec 3442 17 3522
spec 3516 1 3523
mp 3486 3524 1504
mp 3076 3525 1504
subst 1722 17 1 3526 2039
refl 8
law 3528
subst 3459 1 17 3527 3529
subst 3218 5 112 3458 3530
subst 3213 8 127 3217 3531
subst 3211 3212 127 3532 1504
intro 3533
mp 3077 1504 1504
intro 3535
intro 3536
mp 3079 1504 3537
intro 3538
dne 3539
mp 3077 3534 3540
intro 3541
mp 3076 1504 1504
intro 3543
intro 3544
mp 3079 1504 3545
intro 3546
dne 3547
mp 3076 3542 3548
intro 3549
mp 3080 1504 1504
intro 3551
intro 3552
mp 3082 1504 3553
intro 3554
dne 3555
mp 3080 3550 3556
intro 3557
mp 3037 1504 1504
intro 3559
intro 3560
mp 3082 1504 3561
intro 3562
dne 3563
mp 3037 3558 3564
intro 3565
mp 3083 3566 1504
mp 3210 1504 3567
intro 3568
gen 3569
mp 3085 1504 3570
intro 3571
dne 3572
mp 3209 1504 3573
intro 3574
gen 3575
mp 3088 3208 3576
intro 3577
dne 3578
intro 3579
mp 2971 1504 1504
intro 3581
intro 3582
mp 2973 1504 3583
intro 3584
dne 3585
mp 2971 3580 3586
intro 3587
mp 2488 1504 1504
intro 3589
intro 3590
mp 2973 1504 3591
intro 3592
dne 3593
mp 2488 3588 3594
intro 3595
mp 2974 1504 1504
intro 3597
intro 3598
mp 2976 1504 3599
intro 3600
dne 3601
mp 2974 3596 3602
intro 3603
mp 2821 1504 1504
intro 3605
intro 3606
mp 2976 1504 3607
intro 3608
dne 3609
mp 2821 3604 3610
intro 3611
mp 2977 3612 1504
mp 2998 1504 3613
intro 3614
gen 3615
mp 2979 1504 3616
intro 3617
dne 3618
mp 37 1504 3619
intro 3620
gen 3621
mp 2982 2997 3622
intro 3623
dne 3624
intro 3625
intro 3626
gen 3627
gen 3628
mp 2898 2970 3629
intro 3630
intro 3631
gen 3632
mp 2903 2963 3633
mp 1349 2894 3634
intro 3635
imp 2982 89
imp 2596 3078
imp 3638 89
imp 3639 89
imp 2558 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
* 678 17
s 3649
= 7 3650
imp 3651 89
all 3652
imp 3653 89
* 1 3650
+ 3655 5
= 112 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3654 3661
imp 3662 89
imp 3663 89
all 3664
= 268 394
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 383 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
all 3675
spec 411 5 1504
spec 3676 1 3677
spec 409 112 3678
= 268 8
imp 3680 89
imp 3076 3681
imp 3682 89
imp 3683 89
imp 3037 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
* 1199 112
s 3693
= 7 3694
imp 3695 89
all 3696
imp 3697 89
* 1 3694
+ 3699 5
= 127 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3698 3705
imp 3706 89
imp 3707 89
all 3708
imp 862 89
all 3710
imp 3711 89
= 627 394
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 383 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
all 3722
spec 411 17 1504
spec 3723 5 3724
spec 3712 676 3725
= 627 8
imp 3727 89
imp 3193 3728
imp 3729 89
imp 3730 89
imp 3154 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
= 1386 3009
imp 3740 89
all 3741
imp 3742 89
+ 3014 268
= 17 3744
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
imp 3743 3749
imp 3750 89
imp 3751 89
imp 3007 3752
imp 3753 89
imp 3754 89
imp 254 3755
imp 3756 89
imp 3757 89
imp 237 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
= 268 25
imp 3767 89
imp 3076 3768
imp 3769 89
imp 3770 89
imp 3766 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
spec 3737 5 1504
spec 3774 1 1504
= 268 230
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 228 3783
imp 3784 89
= 268 247
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 245 3790
imp 3791 89
= 805 270
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 267 3797
imp 3798 89
= 805 285
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 283 3804
imp 3805 89
= 805 303
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
imp 301 3811
imp 3812 89
imp 3806 3813
imp 3799 3814
imp 1840 3815
all 3816
all 3817
all 3818
= 268 2705
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 2704 3824
imp 3825 89
imp 3826 89
imp 3819 3827
imp 3828 89
imp 3829 89
imp 3792 3830
imp 3831 89
imp 3832 89
imp 3785 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
spec 2556 112 1504
* 51 112
s 3840
= 216 3841
imp 3842 89
all 3843
imp 3844 89
* 1 3841
+ 3846 0
= 127 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3845 3852
imp 3853 89
* 238 112
s 3855
= 239 3856
imp 3857 89
all 3858
imp 3859 89
* 1 3856
+ 3861 51
= 127 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3860 3867
imp 3868 89
* 255 627
s 3870
= 169 3871
imp 3872 89
all 3873
imp 3874 89
* 1 3871
+ 3876 17
= 634 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 3875 3882
imp 3883 89
* 256 627
s 3885
= 7 3886
imp 3887 89
all 3888
imp 3889 89
* 1 3886
+ 3891 5
= 634 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 3890 3897
imp 3898 89
* 295 627
s 3900
= 294 3901
imp 3902 89
all 3903
imp 3904 89
* 1 3901
+ 3906 18
= 634 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 3905 3912
imp 3913 89
imp 3899 3914
imp 3884 3915
imp 1154 3916
all 3917
all 3918
all 3919
* 1159 112
s 3921
= 169 3922
imp 3923 89
all 3924
imp 3925 89
* 1 3922
+ 3927 17
= 127 3928
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
imp 3926 3933
imp 3934 89
imp 3935 89
imp 3920 3936
imp 3937 89
imp 3938 89
imp 3869 3939
imp 3940 89
imp 3941 89
imp 3854 3942
imp 3943 89
spec 3836 17 1504
mp 3854 1504 1504
mp 3869 1504 1504
+ 882 1
= 3948 1914
imp 3949 89
all 3950
imp 3951 89
* 676 634
s 3953
= 780 3954
imp 3955 89
all 3956
imp 3957 89
* 1 3954
+ 3959 112
= 805 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 3958 3965
imp 3966 89
* 882 634
s 3968
= 7 3969
imp 3970 89
all 3971
imp 3972 89
* 1 3969
+ 3974 5
= 805 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
imp 3973 3980
imp 3981 89
s 135
+ 3983 1
* 1120 634
s 3985
= 3984 3986
imp 3987 89
all 3988
imp 3989 89
* 1 3986
+ 3991 135
= 805 3992
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 3990 3997
imp 3998 89
imp 3982 3999
imp 3967 4000
imp 3952 4001
+ 964 1
= 4003 2361
imp 4004 89
all 4005
imp 4006 89
* 678 805
s 4008
= 169 4009
imp 4010 89
all 4011
imp 4012 89
* 1 4009
+ 4014 17
= 838 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
imp 4013 4020
imp 4021 89
* 964 805
s 4023
= 7 4024
imp 4025 89
all 4026
imp 4027 89
* 1 4024
+ 4029 5
= 838 4030
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
imp 4028 4035
imp 4036 89
* 965 805
s 4038
= 294 4039
imp 4040 89
all 4041
imp 4042 89
* 1 4039
+ 4044 18
= 838 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4043 4050
imp 4051 89
imp 4037 4052
imp 4022 4053
imp 4007 4054
all 4055
s 3038
= 257 4057
imp 4058 89
all 4059
imp 4060 89
* 255 838
s 4062
= 169 4063
imp 4064 89
all 4065
imp 4066 89
* 1 4063
+ 4068 17
= 1836 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4067 4074
imp 4075 89
* 256 838
s 4077
= 7 4078
imp 4079 89
all 4080
imp 4081 89
* 1 4078
+ 4083 5
= 1836 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 4082 4089
imp 4090 89
* 295 838
s 4092
= 294 4093
imp 4094 89
all 4095
imp 4096 89
* 1 4093
+ 4098 18
= 1836 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
imp 4097 4104
imp 4105 89
imp 4091 4106
imp 4076 4107
imp 4061 4108
all 4109
all 4110
spec 4111 17 1504
spec 4056 5 4112
spec 4002 1 4113
+ 838 1
= 4115 1441
imp 4116 89
all 4117
imp 4118 89
= 3948 1836
imp 4120 89
all 4121
imp 4122 89
+ 1836 1
= 4124 5
imp 4125 89
all 4126
imp 4127 89
= 3948 5
imp 4129 89
all 4130
imp 4131 89
imp 4128 4132
imp 4123 4133
= 4003 17
imp 4135 89
all 4136
imp 4137 89
= 4003 5
imp 4139 89
all 4140
imp 4141 89
imp 108 4142
imp 4138 4143
all 4144
s 168
spec 125 4146 1504
spec 4145 805 4147
spec 4134 952 4148
mp 1154 4149 1504
+ 1190 1
= 4151 1441
imp 4152 89
all 4153
imp 4154 89
= 4115 1190
imp 4156 89
all 4157
imp 4158 89
= 4124 1875
imp 4160 89
all 4161
imp 4162 89
+ 1875 1
= 4164 5
imp 4165 89
all 4166
imp 4167 89
imp 4168 4128
imp 4163 4169
+ 2359 1
= 4171 17
imp 4172 89
all 4173
imp 4174 89
= 4171 5
imp 4176 89
all 4177
imp 4178 89
imp 108 4179
imp 4175 4180
all 4181
spec 125 805 1504
spec 4182 951 4183
spec 4170 952 4184
spec 102 805 1504
mp 4159 4185 4186
= 4151 1190
imp 4188 89
all 4189
imp 4190 89
= 4164 1875
imp 4192 89
all 4193
imp 4194 89
imp 4168 4168
imp 4195 4196
+ 2360 1
= 4198 17
imp 4199 89
all 4200
imp 4201 89
= 4198 5
imp 4203 89
all 4204
imp 4205 89
imp 108 4206
imp 4202 4207
all 4208
spec 125 951 1504
spec 4209 951 4210
spec 4197 952 4211
spec 92 951 1504
mp 4191 4212 4213
spec 102 951 1504
mp 4155 4214 4215
mp 4155 4187 4216
mp 4119 4150 4217
mp 1445 4114 4218
mp 3884 4219 1504
mp 3899 4220 1504
intro 4221
intro 4222
intro 4223
gen 4224
gen 4225
gen 4226
mp 3920 1504 4227
mp 3935 4228 1504
intro 4229
mp 3938 3947 4230
intro 4231
mp 3941 3946 4232
intro 4233
mp 3944 3945 4234
intro 4235
mp 3838 3839 4236
intro 4237
mp 2558 1504 4238
imp 1879 3815
all 4240
all 4241
all 4242
= 169 1885
imp 4244 89
all 4245
imp 4246 89
+ 1890 17
= 268 4248
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 4247 4253
imp 4254 89
imp 4255 89
imp 4243 4256
imp 4257 89
imp 4258 89
imp 3792 4259
imp 4260 89
imp 4261 89
imp 3785 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
spec 2594 112 1504
imp 1194 3916
all 4269
all 4270
all 4271
imp 4272 3708
imp 4273 89
imp 4274 89
imp 3869 4275
imp 4276 89
imp 4277 89
imp 3854 4278
imp 4279 89
spec 4265 17 1504
= 3948 1875
imp 4282 89
all 4283
imp 4284 89
imp 4168 4132
imp 4285 4286
spec 4145 951 4147
spec 4287 952 4288
mp 1194 4289 1504
mp 4155 4290 4215
mp 1445 4114 4291
mp 3884 4292 1504
mp 3899 4293 1504
intro 4294
intro 4295
intro 4296
gen 4297
gen 4298
gen 4299
mp 4272 1504 4300
mp 3707 4301 1504
intro 4302
mp 4274 3947 4303
intro 4304
mp 4277 3946 4305
intro 4306
mp 4280 4281 4307
intro 4308
mp 4267 4268 4309
intro 4310
mp 2596 1504 4311
* 1450 112
s 4313
= 294 4314
imp 4315 89
all 4316
imp 4317 89
* 1 4314
+ 4319 18
= 127 4320
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 4318 4325
imp 4326 89
= 1386 4314
imp 4328 89
all 4329
imp 4330 89
+ 4319 268
= 127 4332
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 4331 4337
imp 4338 89
* 1923 127
s 4340
= 1563 4341
imp 4342 89
all 4343
imp 4344 89
* 1 4341
+ 4346 627
= 268 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4345 4352
imp 4353 89
= 7 4341
imp 4355 89
all 4356
imp 4357 89
+ 4346 5
= 268 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 4358 4364
imp 4365 89
= 268 1
imp 4366 4367
imp 4354 4368
* 2370 268
s 4370
= 169 4371
imp 4372 89
all 4373
imp 4374 89
* 1 4371
+ 4376 17
= 627 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
imp 4375 4382
imp 4383 89
= 7 4371
imp 4385 89
all 4386
imp 4387 89
+ 4376 5
= 627 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 4388 4394
imp 4395 89
imp 4396 104
imp 4384 4397
all 4398
= 7 3871
imp 4400 89
all 4401
imp 4402 89
+ 3876 5
= 634 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4403 4409
imp 4410 89
imp 4411 104
imp 3884 4412
all 4413
all 4414
= 805 732
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 731 4420
imp 4421 89
imp 4422 104
imp 3799 4423
all 4424
all 4425
all 4426
spec 745 112 1504
spec 4427 17 4428
spec 4415 964 4429
spec 4399 127 4430
spec 4369 8 4431
mp 4339 4432 1504
+ 1199 1
= 4434 1199
imp 4435 89
all 4436
imp 4437 89
+ 1111 1
= 4439 1111
imp 4440 89
all 4441
imp 4442 89
* 873 127
s 4444
= 780 4445
imp 4446 89
all 4447
imp 4448 89
* 1 4445
+ 4450 112
= 268 4451
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 4449 4456
imp 4457 89
* 1111 127
s 4459
= 7 4460
imp 4461 89
all 4462
imp 4463 89
* 1 4460
+ 4465 5
= 268 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 4464 4471
imp 4472 89
= 3984 4341
imp 4474 89
all 4475
imp 4476 89
+ 4346 135
= 268 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 4477 4483
imp 4484 89
imp 4473 4485
imp 4458 4486
imp 4443 4487
+ 952 1
= 4489 952
imp 4490 89
all 4491
imp 4492 89
* 951 268
s 4494
= 169 4495
imp 4496 89
all 4497
imp 4498 89
* 1 4495
+ 4500 17
= 627 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 4499 4506
imp 4507 89
* 952 268
s 4509
= 7 4510
imp 4511 89
all 4512
imp 4513 89
* 1 4510
+ 4515 5
= 627 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 4514 4521
imp 4522 89
= 294 4371
imp 4524 89
all 4525
imp 4526 89
+ 4376 18
= 627 4528
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
imp 4527 4533
imp 4534 89
imp 4523 4535
imp 4508 4536
imp 4493 4537
all 4538
imp 1445 3916
all 4540
all 4541
spec 4542 268 1504
spec 4539 5 4543
spec 4488 1 4544
spec 92 964 1504
mp 4438 4545 4546
mp 3935 4547 1504
mp 3707 4548 1504
mp 4327 4433 4549
mp 3077 4312 4550
intro 4551
mp 3639 4239 4552
intro 4553
mp 3642 3778 4554
intro 4555
mp 3776 3777 4556
intro 4557
mp 3739 1504 4558
intro 4559
gen 4560
mp 3709 3726 4561
intro 4562
dne 4563
mp 3692 1504 4564
intro 4565
gen 4566
mp 3665 3679 4567
intro 4568
dne 4569
intro 4570
mp 1135 1504 1504
intro 4572
intro 4573
mp 1137 1504 4574
intro 4575
dne 4576
mp 1135 4571 4577
intro 4578
mp 1119 1504 1504
intro 4580
intro 4581
mp 1137 1504 4582
intro 4583
dne 4584
mp 1119 4579 4585
intro 4586
mp 1138 1504 1504
intro 4588
intro 4589
mp 1140 1504 4590
intro 4591
dne 4592
mp 1138 4587 4593
intro 4594
mp 254 1504 1504
intro 4596
intro 4597
mp 1140 1504 4598
intro 4599
dne 4600
mp 254 4595 4601
intro 4602
mp 1141 1504 1504
intro 4604
intro 4605
mp 1143 1504 4606
intro 4607
dne 4608
mp 1141 4603 4609
intro 4610
mp 237 1504 1504
intro 4612
intro 4613
mp 1143 1504 4614
intro 4615
dne 4616
mp 237 4611 4617
intro 4618
mp 1144 4619 1504
mp 3648 1504 4620
intro 4621
gen 4622
mp 1146 1504 4623
intro 4624
dne 4625
mp 3637 1504 4626
intro 4627
gen 4628
mp 1149 1504 4629
intro 4630
dne 4631
intro 4632
gen 4633
gen 4634
mp 1245 3636 4635
intro 4636
= 5 0
* 51 17
s 4639
= 677 4640
imp 4641 89
all 4642
imp 4643 89
* 1 4640
+ 4645 127
= 112 4646
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 4644 4651
imp 4652 89
= 7 4640
imp 4654 89
all 4655
imp 4656 89
+ 4645 5
= 112 4658
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 4657 4663
imp 4664 89
imp 4665 3514
imp 4653 4666
= 169 3841
imp 4668 89
all 4669
imp 4670 89
+ 3846 17
= 127 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 4671 4677
imp 4678 89
= 7 3841
imp 4680 89
all 4681
imp 4682 89
+ 3846 5
= 127 4684
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
imp 4683 4689
imp 4690 89
imp 4691 104
imp 4679 4692
all 4693
= 627 270
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 267 4699
imp 4700 89
= 627 732
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 731 4706
imp 4707 89
imp 4708 104
imp 4701 4709
all 4710
all 4711
all 4712
spec 745 5 1504
spec 4713 1 4714
spec 743 0 4715
spec 4694 17 4716
spec 4667 0 4717
mp 1093 4718 1504
mp 237 4719 1504
intro 4720
mp 1093 1504 1504
intro 4722
intro 4723
mp 1095 1504 4724
intro 4725
dne 4726
mp 1093 4721 4727
intro 4728
mp 316 1504 1504
intro 4730
intro 4731
mp 1095 1504 4732
intro 4733
dne 4734
mp 316 4729 4735
intro 4736
mp 1096 1504 1504
intro 4738
intro 4739
mp 1098 1504 4740
intro 4741
dne 4742
mp 1096 4737 4743
intro 4744
mp 1098 1504 4598
intro 4746
dne 4747
mp 254 4745 4748
intro 4749
mp 1099 1504 1504
intro 4751
intro 4752
mp 1101 1504 4753
intro 4754
dne 4755
mp 1099 4750 4756
intro 4757
mp 1101 1504 4614
intro 4759
dne 4760
mp 237 4758 4761
intro 4762
mp 1102 4763 1504
mp 2227 1504 4764
intro 4765
gen 4766
mp 1104 1504 4767
intro 4768
dne 4769
mp 4638 1504 4770
intro 4771
gen 4772
mp 1107 1504 4773
intro 4774
dne 4775
intro 4776
gen 4777
mp 1110 4637 4778
intro 4779
= 5 51
= 17 51
* 238 17
s 4783
= 677 4784
imp 4785 89
all 4786
imp 4787 89
* 1 4784
+ 4789 127
= 112 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
imp 4788 4795
imp 4796 89
= 7 4784
imp 4798 89
all 4799
imp 4800 89
+ 4789 5
= 112 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 4801 4807
imp 4808 89
imp 4809 3514
imp 4797 4810
= 169 3856
imp 4812 89
all 4813
imp 4814 89
+ 3861 17
= 127 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 4815 4821
imp 4822 89
= 7 3856
imp 4824 89
all 4825
imp 4826 89
+ 3861 5
= 127 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4827 4833
imp 4834 89
imp 4835 104
imp 4823 4836
all 4837
spec 743 51 4715
spec 4838 17 4839
spec 4811 51 4840
mp 1063 4841 1504
mp 254 4842 1504
intro 4843
mp 1063 1504 1504
intro 4845
intro 4846
mp 1065 1504 4847
intro 4848
dne 4849
mp 1063 4844 4850
intro 4851
mp 344 1504 1504
intro 4853
intro 4854
mp 1065 1504 4855
intro 4856
dne 4857
mp 344 4852 4858
intro 4859
mp 1066 1504 1504
intro 4861
intro 4862
mp 1068 1504 4863
intro 4864
dne 4865
mp 1066 4860 4866
intro 4867
mp 1068 1504 4598
intro 4869
dne 4870
mp 254 4868 4871
intro 4872
mp 1069 1504 1504
intro 4874
intro 4875
mp 1071 1504 4876
intro 4877
dne 4878
mp 1069 4873 4879
intro 4880
mp 1071 1504 4614
intro 4882
dne 4883
mp 237 4881 4884
intro 4885
mp 1072 4886 1504
mp 4782 1504 4887
intro 4888
gen 4889
mp 1074 1504 4890
intro 4891
dne 4892
mp 4781 1504 4893
intro 4894
gen 4895
mp 1077 1504 4896
intro 4897
dne 4898
intro 4899
gen 4900
mp 1081 4780 4901
intro 4902
+ 676 17
+ 4904 1
= 4905 135
imp 4906 89
all 4907
imp 4908 89
= 1041 4904
imp 4910 89
all 4911
imp 4912 89
+ 268 112
s 4914
+ 4915 1
+ 678 112
= 4916 4917
imp 4918 89
all 4919
imp 4920 89
+ 4917 1
= 4922 5
imp 4923 89
all 4924
imp 4925 89
= 4916 5
imp 4927 89
all 4928
imp 4929 89
imp 4926 4930
imp 4921 4931
+ 627 127
s 4933
+ 4934 1
= 4935 17
imp 4936 89
all 4937
imp 4938 89
= 4935 5
imp 4940 89
all 4941
imp 4942 89
imp 108 4943
imp 4939 4944
all 4945
+ 255 5
spec 125 3983 1504
spec 4946 4947 4948
spec 4932 25 4949
= 3983 4947
= 1040 1
imp 4952 4930
spec 110 3983 1504
spec 4953 4947 4954
= 1 4904
s 128
= 677 4957
spec 11 112 1504
spec 4958 5 4959
refl 4947
law 4961
subst 4956 4947 3983 4960 4962
mp 4951 4955 4963
mp 4913 4950 4964
= 1386 127
imp 4966 89
all 4967
imp 4968 89
= 4922 2232
imp 4970 89
all 4971
imp 4972 89
imp 121 4973
imp 4969 4974
= 1563 268
imp 4976 89
all 4977
imp 4978 89
+ 1159 17
+ 4980 1
= 4981 590
imp 4982 89
all 4983
imp 4984 89
imp 108 4985
imp 4979 4986
all 4987
= 1777 112
imp 4989 89
all 4990
imp 4991 89
+ 873 17
+ 4993 1
= 4994 135
imp 4995 89
all 4996
imp 4997 89
imp 108 4998
imp 4992 4999
all 5000
all 5001
spec 144 255 1504
spec 5002 17 5003
spec 4988 5 5004
spec 4975 1 5005
mp 1039 5006 1504
mp 108 5007 1504
mp 4909 4965 5008
intro 5009
intro 5010
gen 5011
gen 5012
gen 5013
gen 5014
mp 1051 4903 5015
intro 5016
imp 1034 1007
all 5018
imp 1108 89
all 5020
imp 5021 89
ind 1034
spec 5020 0 1504
mp 331 5024 1504
intro 5025
mp 5022 5023 5026
spec 1007 1 1504
intro 5028
gen 5029
mp 5019 5027 5030
mp 1035 5017 5031
intro 5032
imp 1150 89
all 5034
imp 5035 89
imp 1007 5036
all 5037
imp 1078 89
all 5039
imp 5040 89
ind 1007
spec 5039 51 1504
mp 359 5043 1504
intro 5044
mp 5041 5042 5045
imp 1831 89
all 5047
imp 5048 89
imp 2700 89
imp 1341 5050
spec 1003 5 1504
spec 5051 1 5052
mp 912 5053 1504
imp 1480 89
all 5055
imp 5056 89
spec 5055 13 1504
mp 995 1504 1504
intro 5059
intro 5060
mp 997 1504 5061
intro 5062
dne 5063
mp 995 5058 5064
intro 5065
mp 5057 1504 5066
intro 5067
gen 5068
mp 1000 5054 5069
intro 5070
dne 5071
mp 5049 1504 5072
intro 5073
gen 5074
mp 1006 1504 5075
intro 5076
dne 5077
intro 5078
gen 5079
mp 5038 5046 5080
mp 1008 5033 5081
intro 5082
= 2767 1452
imp 5084 89
all 5085
imp 5086 89
+ 1457 2765
= 17 5088
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
imp 5087 5093
imp 5094 89
imp 5095 89
imp 1449 5096
imp 5097 89
imp 5098 89
imp 254 5099
imp 5100 89
imp 5101 89
imp 237 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
imp 2668 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
+ 112 627
s 5117
+ 5118 1
= 5119 1925
imp 5120 89
all 5121
imp 5122 89
+ 1930 5117
= 17 5124
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
imp 5123 5129
imp 5130 89
imp 5131 89
imp 1922 5132
imp 5133 89
imp 5134 89
imp 254 5135
imp 5136 89
imp 5137 89
imp 237 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
imp 2727 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
+ 112 634
s 5153
+ 5154 1
= 5155 2372
imp 5156 89
all 5157
imp 5158 89
+ 2377 5153
= 17 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
imp 5159 5165
imp 5166 89
imp 5167 89
imp 2369 5168
imp 5169 89
imp 5170 89
imp 254 5171
imp 5172 89
imp 5173 89
imp 237 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
imp 2850 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
spec 5186 1 1504
= 127 230
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 228 5194
imp 5195 89
= 127 247
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 245 5201
imp 5202 89
= 634 270
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 267 5208
imp 5209 89
= 634 285
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 283 5215
imp 5216 89
= 634 303
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 301 5222
imp 5223 89
imp 5217 5224
imp 5210 5225
imp 1154 5226
all 5227
all 5228
all 5229
= 169 1161
imp 5231 89
all 5232
imp 5233 89
+ 1166 17
= 127 5235
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
imp 5234 5240
imp 5241 89
imp 5242 89
imp 5230 5243
imp 5244 89
imp 5245 89
imp 5203 5246
imp 5247 89
imp 5248 89
imp 5196 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
spec 2725 17 1504
= 216 4640
imp 5256 89
all 5257
imp 5258 89
+ 4645 0
= 112 5260
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
imp 5259 5265
imp 5266 89
= 239 4784
imp 5268 89
all 5269
imp 5270 89
+ 4789 51
= 112 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 5271 5277
imp 5278 89
= 169 514
imp 5280 89
all 5281
imp 5282 89
* 1 514
+ 5284 17
= 627 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
imp 5283 5290
imp 5291 89
* 256 268
s 5293
= 7 5294
imp 5295 89
all 5296
imp 5297 89
* 1 5294
+ 5299 5
= 627 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 5298 5305
imp 5306 89
* 295 268
s 5308
= 294 5309
imp 5310 89
all 5311
imp 5312 89
* 1 5309
+ 5314 18
= 627 5315
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 5313 5320
imp 5321 89
imp 5307 5322
imp 5292 5323
imp 916 5324
all 5325
all 5326
all 5327
imp 5328 3664
imp 5329 89
imp 5330 89
imp 5279 5331
imp 5332 89
imp 5333 89
imp 5267 5334
imp 5335 89
spec 5252 5 1504
mp 5267 1504 1504
mp 5279 1504 1504
= 3948 1190
imp 5340 89
all 5341
imp 5342 89
* 676 627
s 5344
= 780 5345
imp 5346 89
all 5347
imp 5348 89
* 1 5345
+ 5350 112
= 634 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5349 5356
imp 5357 89
* 882 627
s 5359
= 7 5360
imp 5361 89
all 5362
imp 5363 89
* 1 5360
+ 5365 5
= 634 5366
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
imp 5364 5371
imp 5372 89
* 1120 627
s 5374
= 3984 5375
imp 5376 89
all 5377
imp 5378 89
* 1 5375
+ 5380 135
= 634 5381
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
imp 5379 5386
imp 5387 89
imp 5373 5388
imp 5358 5389
imp 5343 5390
= 4003 1875
imp 5392 89
all 5393
imp 5394 89
* 678 634
s 5396
= 169 5397
imp 5398 89
all 5399
imp 5400 89
* 1 5397
+ 5402 17
= 805 5403
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
imp 5401 5408
imp 5409 89
* 964 634
s 5411
= 7 5412
imp 5413 89
all 5414
imp 5415 89
* 1 5412
+ 5417 5
= 805 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5416 5423
imp 5424 89
* 965 634
s 5426
= 294 5427
imp 5428 89
all 5429
imp 5430 89
* 1 5427
+ 5432 18
= 805 5433
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
imp 5431 5438
imp 5439 89
imp 5425 5440
imp 5410 5441
imp 5395 5442
all 5443
* 255 805
s 5445
= 169 5446
imp 5447 89
all 5448
imp 5449 89
* 1 5446
+ 5451 17
= 838 5452
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
imp 5450 5457
imp 5458 89
* 256 805
s 5460
= 7 5461
imp 5462 89
all 5463
imp 5464 89
* 1 5461
+ 5466 5
= 838 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 5465 5472
imp 5473 89
* 295 805
s 5475
= 294 5476
imp 5477 89
all 5478
imp 5479 89
* 1 5476
+ 5481 18
= 838 5482
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 5480 5487
imp 5488 89
imp 5474 5489
imp 5459 5490
imp 2562 5491
all 5492
all 5493
spec 5494 17 1504
spec 5444 5 5495
spec 5391 1 5496
+ 805 1
= 5498 951
imp 5499 89
all 5500
imp 5501 89
= 3948 838
imp 5503 89
all 5504
imp 5505 89
= 4115 5
imp 5507 89
all 5508
imp 5509 89
imp 5510 4132
imp 5506 5511
spec 4145 634 4147
spec 5512 873 5513
mp 916 5514 1504
spec 102 634 1504
mp 5502 5515 5516
mp 1280 5497 5517
mp 5292 5518 1504
mp 5307 5519 1504
intro 5520
intro 5521
intro 5522
gen 5523
gen 5524
gen 5525
mp 5328 1504 5526
mp 3663 5527 1504
intro 5528
mp 5330 5339 5529
intro 5530
mp 5333 5338 5531
intro 5532
mp 5336 5337 5533
intro 5534
mp 5254 5255 5535
intro 5536
mp 2727 1504 5537
= 169 1441
imp 5539 89
all 5540
imp 5541 89
imp 643 401
imp 5542 5543
all 5544
all 5545
imp 5546 89
imp 5131 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
= 169 1914
imp 5555 89
all 5556
imp 5557 89
imp 5558 815
all 5559
all 5560
imp 5561 89
imp 2412 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 847 401
imp 798 5571
all 5572
all 5573
imp 5574 89
imp 794 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
all 5583
= 1836 807
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 804 5589
imp 5590 89
imp 5591 401
imp 798 5592
all 5593
all 5594
imp 5595 89
imp 794 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
all 5604
all 5605
spec 830 17 1504
spec 5606 5 5607
spec 5584 882 5608
spec 5570 1660 5609
+ 127 634
s 5611
+ 5612 1
= 5613 2372
imp 5614 89
all 5615
imp 5616 89
+ 2377 5611
= 17 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 5617 5623
imp 5624 89
imp 5625 89
imp 2369 5626
imp 5627 89
imp 5628 89
imp 254 5629
imp 5630 89
imp 5631 89
imp 237 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 4061 312
all 5641
all 5642
all 5643
+ 268 805
s 5645
+ 5646 1
s 1441
* 5648 5
s 5649
= 5647 5650
imp 5651 89
all 5652
imp 5653 89
* 1 5650
+ 5655 5645
= 17 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5654 5661
imp 5662 89
imp 5663 89
imp 5644 5664
imp 5665 89
imp 5666 89
imp 254 5667
imp 5668 89
imp 5669 89
imp 237 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
= 112 230
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 228 5683
imp 5684 89
= 112 247
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 245 5690
imp 5691 89
= 627 285
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 283 5697
imp 5698 89
= 627 303
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
imp 301 5704
imp 5705 89
imp 5699 5706
imp 4701 5707
imp 2365 5708
all 5709
all 5710
all 5711
= 112 5618
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 5617 5717
imp 5718 89
imp 5719 89
imp 5712 5720
imp 5721 89
imp 5722 89
imp 5692 5723
imp 5724 89
imp 5725 89
imp 5685 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
spec 5676 5 1504
spec 5729 1 1504
* 51 127
s 5734
= 216 5735
imp 5736 89
all 5737
imp 5738 89
* 1 5735
+ 5740 0
= 268 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5739 5746
imp 5747 89
= 216 1111
imp 5749 89
all 5750
imp 5751 89
= 216 952
imp 5753 89
all 5754
imp 5755 89
* 51 268
s 5757
= 7 5758
imp 5759 89
all 5760
imp 5761 89
* 1 5758
+ 5763 5
= 627 5764
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
imp 5762 5769
imp 5770 89
imp 5771 4665
imp 5756 5772
spec 5545 0 1504
spec 5773 0 5774
spec 335 1159 1504
mp 5752 5775 5776
mp 5748 5777 1504
mp 237 1504 5778
* 238 127
s 5780
= 239 5781
imp 5782 89
all 5783
imp 5784 89
* 1 5781
+ 5786 51
= 268 5787
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
imp 5785 5792
imp 5793 89
= 239 1111
imp 5795 89
all 5796
imp 5797 89
= 239 952
imp 5799 89
all 5800
imp 5801 89
* 238 268
s 5803
= 7 5804
imp 5805 89
all 5806
imp 5807 89
* 1 5804
+ 5809 5
= 627 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5808 5815
imp 5816 89
imp 5817 4809
imp 5802 5818
spec 5545 51 1504
spec 5819 51 5820
= 216 873
imp 5822 89
all 5823
imp 5824 89
imp 220 1705
spec 175 51 1504
spec 5826 1159 5827
spec 335 627 1504
mp 5825 5828 5829
mp 5798 5821 5830
mp 5794 5831 1504
mp 254 1504 5832
= 17 838
imp 5834 89
* 295 634
s 5836
= 294 5837
imp 5838 89
all 5839
imp 5840 89
* 1 5837
+ 5842 18
= 805 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 5841 5848
imp 5849 89
+ 295 1
= 5851 1914
imp 5852 89
all 5853
imp 5854 89
+ 1120 1
= 5856 2361
imp 5857 89
all 5858
imp 5859 89
* 1120 805
s 5861
= 7 5862
imp 5863 89
all 5864
imp 5865 89
* 1 5862
+ 5867 5
= 838 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5866 5873
imp 5874 89
* 1120 268
s 5876
= 7 5877
imp 5878 89
all 5879
imp 5880 89
* 1 5877
+ 5882 5
= 627 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5881 5888
imp 5889 89
imp 5875 5890
imp 5860 5891
= 169 4057
imp 5893 89
all 5894
imp 5895 89
* 168 838
s 5897
= 7 5898
imp 5899 89
all 5900
imp 5901 89
* 1 5898
+ 5903 5
= 1836 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5902 5909
imp 5910 89
imp 5911 643
imp 5896 5912
all 5913
spec 5914 4146 1504
spec 5892 8 5915
= 5856 6
imp 5917 89
all 5918
imp 5919 89
imp 4132 5920
spec 175 4146 1504
spec 5921 1190 5922
mp 1879 5923 1504
mp 5855 5916 5924
* 256 634
s 5926
= 7 5927
imp 5928 89
all 5929
imp 5930 89
* 1 5927
+ 5932 5
= 805 5933
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
imp 5931 5938
imp 5939 89
* 255 634
s 5941
= 169 5942
imp 5943 89
all 5944
imp 5945 89
* 1 5942
+ 5947 17
= 805 5948
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
imp 5946 5953
imp 5954 89
= 3948 2360
imp 5956 89
all 5957
imp 5958 89
* 676 805
s 5960
= 780 5961
imp 5962 89
all 5963
imp 5964 89
* 1 5961
+ 5966 112
= 838 5967
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
imp 5965 5972
imp 5973 89
* 882 805
s 5975
= 7 5976
imp 5977 89
all 5978
imp 5979 89
* 1 5976
+ 5981 5
= 838 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5980 5987
imp 5988 89
= 3984 5862
imp 5990 89
all 5991
imp 5992 89
+ 5867 135
= 838 5994
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
imp 5993 5999
imp 6000 89
imp 5989 6001
imp 5974 6002
imp 5959 6003
= 4003 3038
imp 6005 89
all 6006
imp 6007 89
* 678 838
s 6009
= 169 6010
imp 6011 89
all 6012
imp 6013 89
* 1 6010
+ 6015 17
= 1836 6016
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 6014 6021
imp 6022 89
* 964 838
s 6024
= 7 6025
imp 6026 89
all 6027
imp 6028 89
* 1 6025
+ 6030 5
= 1836 6031
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
imp 6029 6036
imp 6037 89
* 965 838
s 6039
= 294 6040
imp 6041 89
all 6042
imp 6043 89
* 1 6040
+ 6045 18
= 1836 6046
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
imp 6044 6051
imp 6052 89
imp 6038 6053
imp 6023 6054
imp 6008 6055
all 6056
* 255 1836
s 6058
= 169 6059
imp 6060 89
all 6061
imp 6062 89
* 1 6059
+ 6064 17
= 2359 6065
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
imp 6063 6070
imp 6071 89
* 256 1836
s 6073
= 7 6074
imp 6075 89
all 6076
imp 6077 89
* 1 6074
+ 6079 5
= 2359 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 6078 6085
imp 6086 89
* 295 1836
s 6088
= 294 6089
imp 6090 89
all 6091
imp 6092 89
* 1 6089
+ 6094 18
= 2359 6095
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 6093 6100
imp 6101 89
imp 6087 6102
imp 6072 6103
imp 3159 6104
all 6105
all 6106
spec 6107 17 1504
spec 6057 5 6108
spec 6004 1 6109
mp 1879 6110 1504
= 780 1914
imp 6112 89
all 6113
imp 6114 89
all 5914
s 3155
= 169 6117
imp 6118 89
all 6119
imp 6120 89
* 168 1836
s 6122
= 7 6123
imp 6124 89
all 6125
imp 6126 89
* 1 6123
+ 6128 5
= 2359 6129
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
imp 6127 6134
imp 6135 89
imp 6136 814
imp 6121 6137
all 6138
all 6139
= 677 2361
imp 6141 89
all 6142
imp 6143 89
* 676 268
s 6145
= 7 6146
imp 6147 89
all 6148
imp 6149 89
* 1 6146
+ 6151 5
= 627 6152
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
imp 6150 6157
imp 6158 89
= 7 5961
imp 6160 89
all 6161
imp 6162 89
+ 5966 5
= 838 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 6163 6169
imp 6170 89
imp 6159 6171
imp 6144 6172
imp 6140 6173
s 3374
= 169 6175
imp 6176 89
all 6177
imp 6178 89
* 168 2359
s 6180
= 7 6181
imp 6182 89
all 6183
imp 6184 89
* 1 6181
+ 6186 5
= 2999 6187
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 6185 6192
imp 6193 89
imp 6194 847
imp 6179 6195
all 6196
all 6197
imp 643 5911
imp 5896 6199
imp 6198 6200
all 6201
* 168 2999
s 6203
= 7 6204
imp 6205 89
all 6206
imp 6207 89
* 1 6204
+ 6209 5
= 3116 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
imp 6208 6215
imp 6216 89
imp 6217 5911
imp 626 6218
all 6219
all 6220
imp 814 6136
imp 855 6222
imp 6221 6223
all 6224
all 6225
* 168 3116
s 6227
= 7 6228
imp 6229 89
all 6230
imp 6231 89
* 1 6228
+ 6233 5
= 3304 6234
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
imp 6232 6239
imp 6240 89
= 2359 636
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
imp 633 6246
imp 6247 89
imp 6241 6248
imp 626 6249
all 6250
all 6251
= 838 758
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
imp 756 6257
imp 6258 89
imp 6259 6194
imp 855 6260
imp 6252 6261
all 6262
all 6263
all 6264
* 168 3304
s 6266
= 7 6267
imp 6268 89
all 6269
imp 6270 89
v n15
* 1 6267
+ 6273 5
= 6272 6274
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
imp 6271 6279
imp 6280 89
imp 6281 643
imp 626 6282
all 6283
all 6284
imp 862 6217
imp 855 6286
imp 6285 6287
all 6288
all 6289
all 6290
all 6291
v n16
= 6293 840
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
imp 837 6298
imp 6299 89
imp 6300 643
imp 626 6301
all 6302
all 6303
= 3304 636
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
imp 633 6309
imp 6310 89
imp 862 6311
imp 855 6312
imp 6304 6313
all 6314
all 6315
all 6316
all 6317
all 6318
spec 871 634 1504
spec 6319 627 6320
spec 6292 127 6321
spec 6265 112 6322
spec 6226 1441 6323
spec 6202 17 6324
spec 6174 5 6325
mp 6116 6326 1504
= 780 256
imp 6328 89
all 6329
imp 6330 89
= 677 882
imp 6332 89
all 6333
imp 6334 89
= 677 5
imp 6336 89
all 6337
imp 6338 89
imp 4132 6339
imp 6335 6340
= 1386 17
imp 6342 89
all 6343
imp 6344 89
imp 108 1560
imp 6345 6346
all 6347
spec 125 168 1504
spec 6348 4146 6349
spec 6341 1441 6350
spec 102 168 1504
mp 6331 6351 6352
mp 1918 6353 1504
mp 6115 6327 6354
mp 277 6355 1504
mp 5955 6111 6356
= 3948 2361
imp 6358 89
all 6359
imp 6360 89
* 882 268
s 6362
= 7 6363
imp 6364 89
all 6365
imp 6366 89
* 1 6363
+ 6368 5
= 627 6369
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
imp 6367 6374
imp 6375 89
imp 6376 5989
imp 6361 6377
imp 6140 6378
spec 6202 168 6324
spec 6379 1 6380
mp 6116 6381 1504
mp 1918 6382 1504
mp 292 6383 1504
mp 5940 6357 6384
mp 5850 5925 6385
intro 6386
= 780 1836
imp 6388 89
all 6389
imp 6390 89
= 3948 6
imp 6392 89
all 6393
imp 6394 89
imp 6339 6395
spec 175 168 1504
spec 6396 838 6397
= 113 1836
imp 6399 89
all 6400
imp 6401 89
imp 3514 89
imp 6403 6339
imp 750 6404
spec 210 17 1504
spec 6405 838 6406
= 780 1875
imp 6408 89
all 6409
imp 6410 89
= 677 6
imp 6412 89
all 6413
imp 6414 89
imp 6415 750
spec 439 17 1504
spec 6416 838 6417
imp 6395 6339
spec 439 168 1504
spec 6419 1190 6420
mp 1918 6421 1504
mp 6411 6418 6422
mp 6402 6407 6423
mp 5835 6424 1504
mp 6391 6398 6425
mp 1879 6387 6426
mp 310 1504 6427
intro 6428
s 3212
+ 6430 1
s 2031
* 6432 268
s 6433
= 6431 6434
imp 6435 89
all 6436
imp 6437 89
* 1 6434
+ 6439 3212
= 627 6440
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 6438 6445
imp 6446 89
subst 1722 17 838 1504 2039
+ 5 17
s 6449
+ 6450 1
s 2361
* 6452 268
s 6453
= 6451 6454
imp 6455 89
all 6456
imp 6457 89
* 1 6454
+ 6459 6449
= 627 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 6458 6465
imp 6466 89
* 1875 127
s 6468
= 169 6469
imp 6470 89
all 6471
imp 6472 89
* 1 6469
+ 6474 17
= 268 6475
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
imp 6473 6480
imp 6481 89
= 1563 6469
imp 6483 89
all 6484
imp 6485 89
+ 6474 627
= 268 6487
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 6486 6492
imp 6493 89
* 2360 268
s 6495
= 1777 6496
imp 6497 89
all 6498
imp 6499 89
* 1 6496
+ 6501 634
= 627 6502
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
imp 6500 6507
imp 6508 89
= 7 6496
imp 6510 89
all 6511
imp 6512 89
+ 6501 5
= 627 6514
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 6513 6519
imp 6520 89
imp 6521 3211
imp 6509 6522
* 3038 627
s 6524
= 169 6525
imp 6526 89
all 6527
imp 6528 89
* 1 6525
+ 6530 17
= 634 6531
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 6529 6536
imp 6537 89
= 7 6525
imp 6539 89
all 6540
imp 6541 89
+ 6530 5
= 634 6543
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 6542 6548
imp 6549 89
imp 6550 104
imp 6538 6551
all 6552
= 7 5942
imp 6554 89
all 6555
imp 6556 89
+ 5947 5
= 805 6558
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 6557 6563
imp 6564 89
imp 6565 104
imp 5955 6566
all 6567
all 6568
= 838 270
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
imp 267 6574
imp 6575 89
= 838 732
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
imp 731 6581
imp 6582 89
imp 6583 104
imp 6576 6584
all 6585
all 6586
all 6587
spec 745 127 1504
spec 6588 112 6589
spec 6569 838 6590
spec 6553 268 6591
spec 6523 5 6592
* 1875 634
s 6594
= 1563 6595
imp 6596 89
all 6597
imp 6598 89
* 1 6595
+ 6600 627
= 805 6601
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 6599 6606
imp 6607 89
= 4164 1914
imp 6609 89
all 6610
imp 6611 89
= 4198 2361
imp 6613 89
all 6614
imp 6615 89
* 2360 805
s 6617
= 7 6618
imp 6619 89
all 6620
imp 6621 89
* 1 6618
+ 6623 5
= 838 6624
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
imp 6622 6629
imp 6630 89
imp 6631 6521
imp 6616 6632
spec 5914 838 1504
spec 6633 268 6634
= 4198 2360
imp 6636 89
all 6637
imp 6638 89
imp 4206 4206
imp 6639 6640
+ 3038 1
= 6642 17
imp 6643 89
all 6644
imp 6645 89
= 6642 5
imp 6647 89
all 6648
imp 6649 89
imp 108 6650
imp 6646 6651
all 6652
spec 125 1190 1504
spec 6653 1190 6654
spec 6641 1441 6655
spec 92 1190 1504
mp 4195 6656 6657
spec 102 1190 1504
mp 6612 6658 6659
mp 6612 6635 6660
mp 6608 6661 1504
mp 6494 6593 6662
* 6 268
s 6664
= 780 6665
imp 6666 89
all 6667
imp 6668 89
* 1 6665
+ 6670 112
= 627 6671
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 6669 6676
imp 6677 89
subst 6678 17 838 1504 1504
mp 6482 6663 6679
+ 634 5
s 6681
+ 6682 1
= 6683 6454
imp 6684 89
all 6685
imp 6686 89
+ 6459 6681
= 627 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6687 6693
imp 6694 89
* 1914 127
s 6696
= 7 6697
imp 6698 89
all 6699
imp 6700 89
* 1 6697
+ 6702 5
= 268 6703
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 6701 6708
imp 6709 89
= 4151 6697
imp 6711 89
all 6712
imp 6713 89
+ 6702 838
= 268 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 6714 6720
imp 6721 89
* 2361 268
s 6723
= 4164 6724
imp 6725 89
all 6726
imp 6727 89
* 1 6724
+ 6729 1836
= 627 6730
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
imp 6728 6735
imp 6736 89
= 7 6724
imp 6738 89
all 6739
imp 6740 89
+ 6729 5
= 627 6742
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
imp 6741 6747
imp 6748 89
= 838 1
imp 6749 6750
imp 6737 6751
* 4057 627
s 6753
= 169 6754
imp 6755 89
all 6756
imp 6757 89
* 1 6754
+ 6759 17
= 634 6760
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 6758 6765
imp 6766 89
= 7 6754
imp 6768 89
all 6769
imp 6770 89
+ 6759 5
= 634 6772
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
imp 6771 6777
imp 6778 89
imp 6779 104
imp 6767 6780
all 6781
spec 6569 1190 6590
spec 6782 805 6783
spec 6752 1 6784
* 1914 634
s 6786
= 4151 6787
imp 6788 89
all 6789
imp 6790 89
* 1 6787
+ 6792 838
= 805 6793
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 6791 6798
imp 6799 89
+ 1914 1
= 6801 1914
imp 6802 89
all 6803
imp 6804 89
+ 2361 1
= 6806 2361
imp 6807 89
all 6808
imp 6809 89
* 2361 805
s 6811
= 7 6812
imp 6813 89
all 6814
imp 6815 89
* 1 6812
+ 6817 5
= 838 6818
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
imp 6816 6823
imp 6824 89
imp 6825 6749
imp 6810 6826
spec 5914 1190 1504
spec 6827 805 6828
spec 92 1441 1504
mp 6805 6829 6830
mp 6800 6831 1504
mp 6722 6785 6832
* 2031 268
s 6834
= 169 6835
imp 6836 89
all 6837
imp 6838 89
* 1 6835
+ 6840 17
= 627 6841
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
imp 6839 6846
imp 6847 89
subst 6848 17 838 1504 1504
mp 6710 6833 6849
subst 6695 805 1 6850 1504
subst 6467 268 5 6680 6851
subst 6447 838 17 6448 6852
mp 310 1504 6853
intro 6854
mp 5835 6429 6855
intro 6856
dne 6857
intro 6858
intro 6859
intro 6860
gen 6861
gen 6862
gen 6863
mp 1922 1504 6864
mp 5131 6865 1504
intro 6866
mp 5134 5833 6867
intro 6868
mp 5137 5779 6869
intro 6870
mp 5140 5733 6871
intro 6872
mp 5731 5732 6873
intro 6874
intro 6875
mp 5546 1504 1504
intro 6877
intro 6878
mp 5548 1504 6879
intro 6880
dne 6881
mp 5546 6876 6882
intro 6883
mp 5131 1504 1504
intro 6885
intro 6886
mp 5548 1504 6887
intro 6888
dne 6889
mp 5131 6884 6890
intro 6891
mp 5549 6892 1504
mp 5678 1504 6893
intro 6894
gen 6895
mp 5551 1504 6896
intro 6897
dne 6898
mp 5640 1504 6899
intro 6900
gen 6901
mp 5554 5610 6902
intro 6903
dne 6904
mp 5146 5538 6905
intro 6906
mp 5149 5189 6907
intro 6908
mp 5188 1504 6909
intro 6910
gen 6911
mp 3665 3679 6912
intro 6913
dne 6914
intro 6915
mp 897 1504 1504
intro 6917
intro 6918
mp 899 1504 6919
intro 6920
dne 6921
mp 897 6916 6922
intro 6923
mp 881 1504 1504
intro 6925
intro 6926
mp 899 1504 6927
intro 6928
dne 6929
mp 881 6924 6930
intro 6931
mp 900 1504 1504
intro 6933
intro 6934
mp 902 1504 6935
intro 6936
dne 6937
mp 900 6932 6938
intro 6939
mp 902 1504 4598
intro 6941
dne 6942
mp 254 6940 6943
intro 6944
mp 903 1504 1504
intro 6946
intro 6947
mp 905 1504 6948
intro 6949
dne 6950
mp 903 6945 6951
intro 6952
mp 905 1504 4614
intro 6954
dne 6955
mp 237 6953 6956
intro 6957
mp 906 6958 1504
mp 5152 1504 6959
intro 6960
gen 6961
mp 908 1504 6962
intro 6963
dne 6964
mp 5116 1504 6965
intro 6966
gen 6967
mp 911 1504 6968
intro 6969
dne 6970
intro 6971
gen 6972
gen 6973
mp 1004 5083 6974
intro 6975
imp 6565 89
all 6977
imp 847 89
all 6979
imp 6980 89
= 1836 394
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 383 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
all 6991
spec 411 627 1504
spec 6992 268 6993
spec 6981 5 6994
= 7 514
imp 6996 89
all 6997
imp 6998 89
+ 5284 5
= 627 7000
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
imp 6999 7005
imp 7006 89
= 169 5345
imp 7008 89
all 7009
imp 7010 89
+ 5350 17
= 634 7012
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
imp 7011 7017
imp 7018 89
= 7 5345
imp 7020 89
all 7021
imp 7022 89
+ 5350 5
= 634 7024
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
imp 7023 7029
imp 7030 89
imp 7031 104
imp 7019 7032
= 7 5397
imp 7034 89
all 7035
imp 7036 89
+ 5402 5
= 805 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 7037 7043
imp 7044 89
imp 7045 104
imp 5410 7046
all 7047
= 7 5446
imp 7049 89
all 7050
imp 7051 89
+ 5451 5
= 838 7053
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
imp 7052 7058
imp 7059 89
imp 7060 104
imp 5459 7061
all 7062
all 7063
= 1836 270
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 267 7069
imp 7070 89
= 1836 732
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 731 7076
imp 7077 89
imp 7078 104
imp 7071 7079
all 7080
all 7081
all 7082
spec 745 268 1504
spec 7083 127 7084
spec 7064 17 7085
spec 7048 1 7086
spec 7033 5 7087
= 780 127
imp 7089 89
all 7090
imp 7091 89
= 677 268
imp 7093 89
all 7094
imp 7095 89
imp 6171 7031
imp 7096 7097
imp 5911 814
imp 798 7099
all 7100
spec 7101 17 1504
spec 7098 1 7102
mp 7092 7103 1504
mp 6565 7104 1504
mp 7007 7088 7105
mp 5292 7106 1504
subst 6171 1 5 7107 1504
mp 5955 1504 7108
intro 7109
gen 7110
mp 6978 6995 7111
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
gen 7122
gen 7123
mp 872 6976 7124
intro 7125
imp 494 455
imp 220 7127
all 7128
+ 268 17
+ 7130 1
= 7131 5
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
imp 7129 7136
imp 7137 89
imp 7138 89
imp 220 7139
imp 7140 89
imp 7141 89
all 7142
+ 2489 1
= 7144 5
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
imp 458 7149
imp 7150 89
imp 7151 89
imp 220 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
spec 468 113 1504
spec 7157 5 7158
= 169 634
imp 7160 89
all 7161
imp 7162 89
imp 7163 5571
all 7164
all 7165
imp 7166 89
imp 1257 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 814 765
imp 798 7176
all 7177
all 7178
imp 7179 89
all 7180
= 8 268
imp 7182 89
all 7183
imp 7184 89
imp 7185 455
imp 220 7186
all 7187
+ 627 1
= 7189 5
imp 7190 89
all 7191
imp 7192 89
imp 847 765
imp 7163 7194
all 7195
all 7196
imp 7197 89
all 7198
imp 7199 89
imp 7193 7200
imp 7188 7201
imp 220 7202
+ 634 1
= 7204 5
imp 7205 89
all 7206
imp 7207 89
imp 5911 765
imp 626 7209
all 7210
all 7211
imp 7212 89
all 7213
imp 7214 89
imp 7208 7215
imp 458 7216
imp 220 7217
all 7218
= 5498 5
imp 7220 89
all 7221
imp 7222 89
imp 6248 765
imp 626 7224
all 7225
all 7226
imp 7227 89
all 7228
imp 7229 89
imp 7223 7230
imp 458 7231
imp 220 7232
all 7233
all 7234
spec 778 127 1504
spec 7235 112 7236
spec 7219 17 7237
spec 7203 1 7238
mp 220 7239 1504
mp 7129 7240 1504
= 1668 7130
imp 7242 89
all 7243
imp 7244 89
= 7189 2489
imp 7246 89
all 7247
imp 7248 89
imp 7148 7193
imp 7249 7250
= 7204 17
imp 7252 89
all 7253
imp 7254 89
imp 108 7208
imp 7255 7256
all 7257
spec 125 127 1504
spec 7258 2232 7259
spec 7251 1 7260
= 2232 2232
spec 7243 5 1504
refl 2232
law 7264
mp 7262 7263 7265
intro 7266
mp 7245 7261 7267
mp 7135 7268 1504
mp 1672 7241 7269
= 169 805
imp 7271 89
all 7272
imp 7273 89
imp 5911 401
imp 7274 7275
all 7276
all 7277
imp 7278 89
imp 1398 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
* 678 112
s 7288
= 677 7289
imp 7290 89
all 7291
imp 7292 89
* 1 7289
+ 7294 127
= 5 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
imp 7293 7300
imp 7301 89
= 7 511
imp 7303 89
all 7304
imp 7305 89
* 1 511
+ 7307 5
= 127 7308
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 7306 7313
imp 7314 89
= 112 7308
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 7306 7320
imp 7321 89
imp 7315 7322
imp 7163 7323
all 7324
all 7325
imp 7326 89
imp 7302 7327
imp 7328 89
imp 7329 89
all 7330
imp 7185 546
imp 220 7332
all 7333
= 8 627
imp 7335 89
all 7336
imp 7337 89
imp 7338 612
imp 220 7339
all 7340
* 1159 127
s 7342
= 169 7343
imp 7344 89
all 7345
imp 7346 89
* 1 7343
+ 7348 17
= 5 7349
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 7347 7354
imp 7355 89
= 268 636
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
imp 633 7361
imp 7362 89
imp 7363 650
imp 7274 7364
all 7365
all 7366
imp 7367 89
imp 7356 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 451 7373
imp 7341 7374
imp 608 7375
imp 451 498
imp 220 7377
all 7378
= 5 5285
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 5283 7384
imp 7385 89
= 627 807
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 804 7391
imp 7392 89
= 112 807
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
imp 804 7398
imp 7399 89
imp 7393 7400
imp 626 7401
all 7402
all 7403
imp 7404 89
imp 7386 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 494 7410
imp 7379 7411
imp 490 7412
all 7413
spec 666 1 1504
spec 665 5 7415
spec 7414 112 7416
spec 7376 17 7417
mp 416 7418 1504
mp 7334 7419 1504
= 7144 17
imp 7421 89
all 7422
imp 7423 89
= 113 2489
imp 7425 89
all 7426
imp 7427 89
+ 634 127
= 128 7429
imp 7430 89
all 7431
imp 7432 89
+ 7429 1
= 7434 5
imp 7435 89
all 7436
imp 7437 89
imp 7438 750
imp 7433 7439
= 1668 17
imp 7441 89
all 7442
imp 7443 89
imp 108 1672
imp 7444 7445
all 7446
spec 125 17 1504
spec 7447 7130 7448
spec 7440 5 7449
= 1634 7130
spec 7426 268 1504
= 113 1660
spec 15 17 1504
spec 7453 268 7454
mp 7451 7452 7455
intro 7456
mp 7428 7450 7457
mp 7424 7458 1504
mp 117 7420 7459
= 169 838
imp 7461 89
all 7462
imp 7463 89
imp 6136 401
imp 7464 7465
all 7466
all 7467
imp 7468 89
imp 2446 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
spec 7475 1 1504
imp 847 7322
imp 7163 7479
all 7480
all 7481
imp 7482 89
imp 7302 7483
imp 7484 89
spec 7282 17 1504
mp 7302 1504 1504
= 780 805
imp 7488 89
all 7489
imp 7490 89
= 268 4404
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
imp 4403 7496
imp 7497 89
= 127 4404
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 4403 7503
imp 7504 89
imp 7498 7505
imp 7491 7506
= 268 807
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 804 7512
imp 7513 89
imp 7393 7514
imp 7464 7515
all 7516
spec 7517 5 1504
spec 7507 1 7518
mp 7163 7519 1504
= 7 4063
imp 7521 89
all 7522
imp 7523 89
+ 4068 5
= 1836 7525
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
imp 7524 7530
imp 7531 89
imp 7532 7498
imp 7491 7533
imp 6136 7393
imp 7464 7535
all 7536
spec 7537 5 1504
spec 7534 1 7538
mp 7163 7539 1504
mp 847 7540 1504
mp 7315 7520 7541
intro 7542
intro 7543
gen 7544
gen 7545
mp 7482 7487 7546
intro 7547
mp 7485 7486 7548
intro 7549
mp 7284 7478 7550
intro 7551
intro 7552
mp 7326 1504 1504
intro 7554
intro 7555
mp 7328 1504 7556
intro 7557
dne 7558
mp 7326 7553 7559
intro 7560
intro 7487
intro 7562
mp 7328 1504 7563
intro 7564
dne 7565
mp 7302 7561 7566
intro 7567
mp 7329 7568 1504
mp 7477 1504 7569
intro 7570
gen 7571
mp 7331 7460 7572
intro 7573
dne 7574
mp 7287 1504 7575
intro 7576
gen 7577
mp 7181 7270 7578
intro 7579
dne 7580
intro 7581
mp 7135 1504 1504
intro 7583
intro 7584
mp 7137 1504 7585
intro 7586
dne 7587
mp 7135 7582 7588
intro 7589
mp 7129 1504 1504
intro 7591
intro 7592
mp 7137 1504 7593
intro 7594
dne 7595
mp 7129 7590 7596
intro 7597
mp 7138 1504 1504
intro 7599
intro 7600
mp 7140 1504 7601
intro 7602
dne 7603
mp 7138 7598 7604
intro 7605
mp 220 1504 1504
intro 7607
intro 7608
mp 7140 1504 7609
intro 7610
dne 7611
mp 220 7606 7612
intro 7613
mp 7141 7614 1504
mp 7175 1504 7615
intro 7616
gen 7617
mp 7143 7159 7618
intro 7619
dne 7620
gen 7621
gen 7622
gen 7623
gen 7624
mp 831 7126 7625
intro 7626
= 169 127
imp 7628 89
all 7629
imp 7630 89
imp 814 7322
imp 7631 7632
all 7633
all 7634
imp 7635 89
all 7636
imp 7637 89
imp 451 7638
all 7639
= 25 17
imp 7641 89
all 7642
imp 7643 89
spec 7639 5 1504
spec 92 5 1504
mp 7644 7645 7646
intro 7647
= 169 676
imp 7649 89
all 7650
imp 7651 89
imp 7652 7632
all 7653
all 7654
imp 7655 89
all 7656
imp 7657 89
imp 553 7658
imp 7639 7659
all 7660
= 2 17
imp 7662 89
all 7663
imp 7664 89
= 169 0
imp 7666 89
all 7667
imp 7668 89
imp 7669 766
all 7670
all 7671
imp 7672 89
all 7673
imp 7674 89
imp 7665 7675
ind 7639
= 627 7308
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
imp 7306 7682
imp 7683 89
= 0 394
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
imp 383 7689
imp 7690 89
imp 7684 7691
imp 7669 7692
all 7693
all 7694
spec 7673 0 1504
= 169 17
imp 7697 89
all 7698
imp 7699 89
spec 181 5 1504
= 780 0
imp 7702 89
all 7703
imp 7704 89
= 780 5
imp 7706 89
all 7707
imp 7708 89
imp 97 7709
imp 7705 7710
= 677 17
imp 7712 89
all 7713
imp 7714 89
imp 108 6339
imp 7715 7716
all 7717
spec 125 6 1504
spec 7718 0 7719
spec 7711 5 7720
mp 7669 7721 1504
spec 97 5 1504
mp 7665 7722 7723
mp 7700 7701 7724
intro 7725
dne 7726
intro 7727
intro 7728
gen 7729
gen 7730
mp 7695 7696 7731
intro 7732
intro 7733
mp 7676 7677 7734
mp 451 1504 1504
= 169 678
imp 7737 89
all 7738
imp 7739 89
imp 847 650
imp 7740 7741
all 7742
all 7743
imp 7744 89
all 7745
imp 7746 89
imp 4411 89
all 7748
imp 814 89
all 7750
imp 7751 89
= 838 394
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
imp 383 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
all 7762
spec 411 268 1504
spec 7763 127 7764
spec 7752 5 7765
= 169 1159
imp 7767 89
all 7768
imp 7769 89
imp 5911 7400
imp 7770 7771
all 7772
all 7773
imp 7774 89
all 7775
imp 7776 89
= 169 6146
imp 7778 89
all 7779
imp 7780 89
+ 6151 17
= 5 7782
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
imp 7781 7787
imp 7788 89
imp 7514 7400
imp 798 7790
all 7791
all 7792
imp 7793 89
imp 7789 7794
imp 7795 89
imp 7796 89
all 7797
= 216 268
imp 7799 89
all 7800
imp 7801 89
= 59 627
imp 7803 89
all 7804
imp 7805 89
imp 7185 7806
imp 220 7807
all 7808
* 678 627
s 7810
= 169 7811
imp 7812 89
all 7813
imp 7814 89
* 1 7811
+ 7816 17
= 5 7817
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 7815 7822
imp 7823 89
= 627 840
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
imp 837 7829
imp 7830 89
= 112 840
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 837 7836
imp 7837 89
imp 7831 7838
imp 7163 7839
all 7840
all 7841
imp 7842 89
imp 7824 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7185 7848
imp 7809 7849
imp 7802 7850
= 216 627
imp 7852 89
all 7853
imp 7854 89
= 59 634
imp 7856 89
all 7857
imp 7858 89
imp 451 7859
imp 220 7860
all 7861
= 5 5948
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
imp 5946 7867
imp 7868 89
= 634 5904
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 5902 7874
imp 7875 89
= 112 5904
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
imp 5902 7881
imp 7882 89
imp 7876 7883
imp 626 7884
all 7885
all 7886
imp 7887 89
imp 7869 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7338 7893
imp 7862 7894
imp 7855 7895
all 7896
= 805 636
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 633 7902
imp 7903 89
imp 7904 650
imp 626 7905
all 7906
all 7907
imp 7908 89
imp 622 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
imp 451 7914
imp 615 7915
imp 608 7916
all 7917
all 7918
spec 666 5 1504
spec 7919 112 7920
spec 7897 17 7921
spec 7851 1 7922
mp 490 7923 1504
= 8 634
imp 7925 89
all 7926
imp 7927 89
imp 7928 7806
imp 220 7929
spec 7930 1 1504
mp 220 7931 1504
= 128 627
imp 7933 89
all 7934
imp 7935 89
= 25 268
imp 7937 89
all 7938
imp 7939 89
imp 1672 108
imp 7940 7941
spec 125 1 1504
spec 124 112 7943
spec 7942 268 7944
mp 494 7945 1504
mp 7936 7946 1504
mp 7338 7932 7947
intro 7948
intro 7949
gen 7950
mp 501 7924 7951
= 7204 127
imp 7953 89
all 7954
imp 7955 89
= 25 805
imp 7957 89
all 7958
imp 7959 89
imp 7223 108
imp 7960 7961
spec 124 627 7943
spec 7962 112 7963
= 7 3954
imp 7965 89
all 7966
imp 7967 89
+ 3959 5
= 805 7969
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 7968 7974
imp 7975 89
= 8 805
imp 7977 89
all 7978
imp 7979 89
imp 7976 7980
= 8 838
imp 7982 89
all 7983
imp 7984 89
imp 847 7985
all 7986
= 8 1836
imp 7988 89
all 7989
imp 7990 89
imp 6988 7991
all 7992
all 7993
spec 671 627 1504
spec 7994 268 7995
spec 7987 17 7996
spec 7981 1 7997
mp 4411 7998 1504
mp 7928 7964 7999
mp 7956 8000 1504
mp 494 7952 8001
= 169 873
imp 8003 89
all 8004
imp 8005 89
imp 6136 7838
imp 8006 8007
all 8008
all 8009
imp 8010 89
all 8011
imp 8012 89
spec 8011 1 1504
= 5 268
imp 8015 89
= 780 634
imp 8017 89
all 8018
imp 8019 89
= 627 7053
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 7052 8025
imp 8026 89
= 127 7053
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
imp 7052 8032
imp 8033 89
imp 8027 8034
imp 8020 8035
= 268 5904
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
imp 5902 8041
imp 8042 89
imp 7876 8043
imp 7274 8044
all 8045
spec 8046 5 1504
spec 8036 1 8047
mp 798 8048 1504
= 7 6059
imp 8050 89
all 8051
imp 8052 89
+ 6064 5
= 2359 8054
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
imp 8053 8059
imp 8060 89
imp 8061 8027
imp 8020 8062
imp 6194 7876
imp 7274 8064
all 8065
spec 8066 5 1504
spec 8063 1 8067
mp 798 8068 1504
mp 5911 8069 1504
mp 7514 8049 8070
intro 8071
= 25 627
imp 8073 89
all 8074
imp 8075 89
imp 2943 89
imp 8077 7709
imp 121 8078
spec 210 5 1504
spec 8079 268 8080
= 780 6
imp 8082 89
all 8083
imp 8084 89
imp 8085 121
spec 439 5 1504
spec 8086 268 8087
mp 7770 8088 1504
mp 8076 8081 8089
mp 8016 8090 1504
mp 798 8072 8091
mp 7400 1504 8092
intro 8093
* 6 805
s 8095
= 169 8096
imp 8097 89
all 8098
imp 8099 89
* 1 8096
+ 8101 17
= 127 8102
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
imp 8100 8107
imp 8108 89
subst 2252 5 268 1504 2284
* 1159 838
s 8111
= 7 8112
imp 8113 89
all 8114
imp 8115 89
* 1 8112
+ 8117 5
= 1836 8118
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
imp 8116 8123
imp 8124 89
* 873 805
s 8126
= 7 8127
imp 8128 89
all 8129
imp 8130 89
* 1 8127
+ 8132 5
= 127 8133
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
imp 8131 8138
imp 8139 89
= 677 8112
imp 8141 89
all 8142
imp 8143 89
+ 8117 127
= 1836 8145
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
imp 8144 8150
imp 8151 89
* 873 1836
s 8153
= 1386 8154
imp 8155 89
all 8156
imp 8157 89
* 1 8154
+ 8159 268
= 2359 8160
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
imp 8158 8165
imp 8166 89
= 7 8154
imp 8168 89
all 8169
imp 8170 89
+ 8159 5
= 2359 8172
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
imp 8171 8177
imp 8178 89
imp 8179 3301
imp 8167 8180
* 951 2359
s 8182
= 169 8183
imp 8184 89
all 8185
imp 8186 89
* 1 8183
+ 8188 17
= 2999 8189
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
imp 8187 8194
imp 8195 89
= 7 8183
imp 8197 89
all 8198
imp 8199 89
+ 8188 5
= 2999 8201
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
imp 8200 8206
imp 8207 89
imp 8208 104
imp 8196 8209
all 8210
* 255 2999
s 8212
= 169 8213
imp 8214 89
all 8215
imp 8216 89
* 1 8213
+ 8218 17
= 3116 8219
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
imp 8217 8224
imp 8225 89
= 7 8213
imp 8227 89
all 8228
imp 8229 89
+ 8218 5
= 3116 8231
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
imp 8230 8236
imp 8237 89
imp 8238 104
imp 8226 8239
all 8240
all 8241
= 3304 270
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 267 8247
imp 8248 89
= 3304 732
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
imp 731 8254
imp 8255 89
imp 8256 104
imp 8249 8257
all 8258
all 8259
all 8260
spec 745 838 1504
spec 8261 805 8262
spec 8242 268 8263
spec 8211 112 8264
spec 8181 1 8265
mp 8152 8266 1504
mp 8125 8267 1504
subst 8140 112 1 8268 1504
intro 8269
* 6 1836
s 8271
= 169 8272
imp 8273 89
all 8274
imp 8275 89
* 1 8272
+ 8277 17
= 2359 8278
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
imp 8276 8283
imp 8284 89
= 1 627
refl 268
law 8287
subst 8286 268 5 8110 8288
subst 8285 5 268 8289 1504
mp 8125 8270 8290
subst 8109 268 5 8110 8291
mp 7400 1504 8292
intro 8293
mp 8016 8094 8294
intro 8295
dne 8296
intro 8297
intro 8298
gen 8299
gen 8300
mp 7774 8014 8301
intro 8302
intro 8303
mp 7793 1504 1504
intro 8305
intro 8306
mp 7795 1504 8307
intro 8308
dne 8309
mp 7793 8304 8310
intro 8311
mp 7789 1504 1504
intro 8313
intro 8314
mp 7795 1504 8315
intro 8316
dne 8317
mp 7789 8312 8318
intro 8319
mp 7796 8320 1504
mp 8013 1504 8321
intro 8322
gen 8323
mp 7798 8002 8324
intro 8325
dne 8326
mp 7777 1504 8327
intro 8328
gen 8329
mp 7749 7766 8330
intro 8331
dne 8332
mp 7747 1504 8333
intro 8334
gen 8335
mp 7637 7736 8336
intro 8337
dne 8338
intro 8339
= 25 168
imp 8341 89
all 8342
imp 8343 89
imp 186 108
imp 8344 8345
spec 124 193 7943
spec 8346 17 8347
spec 102 1 1504
mp 102 8348 8349
mp 553 8350 1504
mp 451 8340 8351
intro 8352
intro 8353
gen 8354
mp 7661 7735 8355
mp 7640 7648 8356
intro 8357
intro 8358
intro 8359
gen 8360
gen 8361
gen 8362
gen 8363
mp 779 7627 8364
intro 8365
+ 585 5
= 8367 268
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
imp 731 8372
imp 8373 89
+ 585 17
= 8375 268
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
imp 267 8380
imp 8381 89
= 780 6146
imp 8383 89
all 8384
imp 8385 89
* 6146 1
+ 8387 112
= 8388 627
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
imp 8386 8393
imp 8394 89
+ 8387 5
= 8396 627
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
imp 6150 8401
imp 8402 89
imp 8403 2943
imp 8395 8404
* 7811 1
+ 8406 17
= 8407 634
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 7815 8412
imp 8413 89
= 7 7811
imp 8415 89
all 8416
imp 8417 89
+ 8406 5
= 8419 634
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
imp 8418 8424
imp 8425 89
imp 8426 104
imp 8414 8427
all 8428
= 702 805
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
imp 701 8434
imp 8435 89
= 365 805
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
imp 363 8441
imp 8442 89
imp 8443 104
imp 8436 8444
all 8445
all 8446
spec 721 127 1504
spec 8447 378 8448
spec 8429 5 8449
spec 8405 1 8450
imp 6159 8403
* 629 1
+ 8453 5
= 8454 634
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
imp 633 8459
imp 8460 89
imp 643 8461
all 8462
= 805 394
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
imp 383 8468
imp 8469 89
= 385 805
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
imp 383 8475
imp 8476 89
imp 8470 8477
all 8478
all 8479
spec 726 127 1504
spec 8480 112 8481
spec 8463 17 8482
spec 8452 5 8483
mp 277 8484 1504
mp 8382 8451 8485
spec 8452 1 8483
mp 739 8487 1504
mp 8374 8486 8488
intro 8489
intro 8490
gen 8491
gen 8492
gen 8493
gen 8494
gen 8495
mp 746 8366 8496
intro 8497
mp 383 1504 1504
intro 8499
intro 8500
mp 400 1504 8501
intro 8502
dne 8503
mp 383 1504 8504
mp 398 1504 1504
intro 8506
intro 8507
mp 400 1504 8508
intro 8509
dne 8510
spec 8377 1 1504
* 263 5
+ 8513 17
= 8514 1
subst 3214 127 394 1504 3216
= 8514 42
= 585 269
spec 66 379 1504
spec 8518 1 8519
refl 385
law 8521
subst 8517 384 393 8520 8522
subst 8515 394 127 8516 8523
mp 386 8512 8524
intro 8525
mp 8379 1504 8526
intro 8527
gen 8528
mp 397 8511 8529
intro 8530
dne 8531
mp 389 8505 8532
intro 8533
intro 8534
gen 8535
gen 8536
gen 8537
gen 8538
mp 727 8498 8539
intro 8540
imp 688 89
all 8542
+ 683 17
= 684 8544
= 1589 1660
imp 8546 3209
+ 1 268
= 8548 13
= 268 5
imp 8549 8550
all 8551
spec 46 112 1504
spec 8552 17 8553
spec 8547 683 8554
+ 3649 127
= 8556 1
* 678 1
+ 8558 112
+ 3649 112
= 8559 8560
imp 451 2943
imp 121 8562
spec 214 5 1504
spec 8563 1 8564
= 780 678
imp 8566 89
all 8567
imp 8568 89
= 677 1159
imp 8570 89
all 8571
imp 8572 89
+ 921 112
= 8574 627
+ 8558 127
= 8576 627
imp 8577 204
imp 8575 8578
imp 8573 8579
= 1386 873
imp 8581 89
all 8582
imp 8583 89
+ 1160 127
= 8585 634
* 1159 1
+ 8587 268
= 8588 634
imp 8589 204
imp 8586 8590
imp 8584 8591
all 8592
= 1563 951
imp 8594 89
all 8595
imp 8596 89
+ 1845 268
= 8598 805
* 873 1
+ 8600 17
= 8601 805
imp 8602 204
imp 8599 8603
imp 8597 8604
all 8605
all 8606
= 677 1190
imp 8608 89
all 8609
imp 8610 89
+ 2529 112
= 8612 838
* 951 1
+ 8614 17
= 8615 838
imp 8616 204
imp 8613 8617
imp 8611 8618
all 8619
all 8620
all 8621
= 684 1836
= 687 1836
imp 8624 204
imp 8623 8625
imp 682 8626
all 8627
all 8628
all 8629
all 8630
spec 696 268 1504
spec 8631 127 8632
spec 8622 17 8633
spec 8607 112 8634
spec 8593 1 8635
spec 8580 5 8636
mp 8569 8637 1504
mp 688 8638 1504
mp 685 8639 1504
mp 108 8565 8640
= 1386 1159
imp 8642 89
all 8643
imp 8644 89
= 8556 627
= 8559 627
imp 8647 451
imp 8646 8648
imp 8645 8649
= 1563 873
imp 8651 89
all 8652
imp 8653 89
+ 1160 268
= 8655 634
+ 8587 127
= 8657 634
imp 8658 204
imp 8656 8659
imp 8654 8660
all 8661
= 1777 951
imp 8663 89
all 8664
imp 8665 89
+ 1845 627
= 8667 805
imp 8668 8603
imp 8666 8669
all 8670
all 8671
spec 8622 112 8633
spec 8672 17 8673
spec 8662 5 8674
spec 8650 1 8675
mp 682 8676 1504
mp 685 8677 1504
mp 688 8678 1504
mp 204 8641 8679
subst 2252 5 1 8680 2284
subst 2156 1 5 8681 2160
refl 8544
law 8683
subst 8561 5 1 8682 8684
= 1 8574
refl 687
law 8687
subst 8686 687 268 1504 8688
subst 3211 687 8544 8685 8689
subst 8557 268 8544 8690 1504
mp 8545 8555 8691
mp 2998 1504 8692
intro 8693
gen 8694
mp 8543 1504 8695
intro 8696
dne 8697
mp 37 1504 8698
intro 8699
gen 8700
mp 705 1504 8701
intro 8702
dne 8703
intro 8704
mp 713 1504 1504
intro 8706
intro 8707
mp 715 1504 8708
intro 8709
dne 8710
mp 713 8705 8711
intro 8712
mp 363 1504 1504
intro 8714
intro 8715
mp 715 1504 8716
intro 8717
dne 8718
mp 363 8713 8719
intro 8720
mp 716 8721 1504
intro 8722
mp 706 1504 1504
intro 8724
intro 8725
mp 708 1504 8726
intro 8727
dne 8728
mp 706 8723 8729
intro 8730
mp 701 1504 1504
intro 8732
intro 8733
mp 708 1504 8734
intro 8735
dne 8736
mp 701 8731 8737
intro 8738
mp 709 8739 1504
intro 8740
intro 8741
gen 8742
gen 8743
gen 8744
gen 8745
mp 722 8541 8746
intro 8747
s 8556
+ 8749 1
= 8750 8556
imp 8751 89
all 8752
imp 8753 89
spec 181 684 1504
+ 8574 1
= 8756 8556
imp 8757 89
all 8758
imp 8759 89
= 8750 8574
imp 8761 89
all 8762
imp 8763 89
+ 3921 268
s 8765
+ 8766 1
* 1159 17
+ 8768 127
= 8767 8769
imp 8770 89
all 8771
imp 8772 89
+ 8769 1
= 8774 5
imp 8775 89
all 8776
imp 8777 89
= 8767 5
imp 8779 89
all 8780
imp 8781 89
imp 8778 8782
imp 8773 8783
+ 4444 627
s 8785
+ 8786 1
= 8787 17
imp 8788 89
all 8789
imp 8790 89
= 8787 5
imp 8792 89
all 8793
imp 8794 89
imp 108 8795
imp 8791 8796
all 8797
s 684
spec 125 8799 1504
spec 8798 687 8800
spec 8784 684 8801
+ 3649 678
+ 8803 1
= 8804 8574
imp 8805 89
all 8806
imp 8807 89
= 8750 8803
imp 8809 89
all 8810
imp 8811 89
+ 3921 1159
= 8767 8813
imp 8814 89
all 8815
imp 8816 89
+ 8813 1
= 8818 5
imp 8819 89
all 8820
imp 8821 89
imp 8822 8782
imp 8817 8823
+ 683 676
spec 8798 8825 8800
spec 8824 687 8826
+ 3649 676
+ 8828 1
= 8829 8803
imp 8830 89
all 8831
imp 8832 89
= 8750 8828
imp 8834 89
all 8835
imp 8836 89
+ 3921 678
= 8767 8838
imp 8839 89
all 8840
imp 8841 89
+ 8838 1
= 8843 5
imp 8844 89
all 8845
imp 8846 89
imp 8847 8782
imp 8842 8848
+ 683 255
spec 8798 8850 8800
spec 8849 8825 8851
= 8799 8850
= 8749 1
imp 8854 8782
spec 110 8799 1504
spec 8855 8850 8856
= 1 8828
addS 683 112
law 8859
refl 8850
law 8861
subst 8858 8850 8799 8860 8862
mp 8853 8857 8863
mp 8837 8852 8864
+ 3649 1
= 8866 3649
imp 8867 89
all 8868
imp 8869 89
+ 3921 1
= 8871 3921
imp 8872 89
all 8873
imp 8874 89
+ 3921 5
= 8843 8876
imp 8877 89
all 8878
imp 8879 89
imp 1560 8880
imp 8875 8881
+ 4444 1
= 8883 4444
imp 8884 89
all 8885
imp 8886 89
+ 4444 17
+ 8888 1
+ 4444 5
= 8889 8890
imp 8891 89
all 8892
imp 8893 89
imp 108 8894
imp 8887 8895
all 8896
+ 4494 1
= 8898 112
imp 8899 89
all 8900
imp 8901 89
+ 4494 17
+ 8903 1
= 8904 135
imp 8905 89
all 8906
imp 8907 89
imp 108 8908
imp 8902 8909
all 8910
all 8911
spec 144 683 1504
spec 8912 683 8913
spec 8897 255 8914
spec 8882 676 8915
spec 92 683 1504
mp 8870 8916 8917
mp 682 8918 1504
mp 8833 8865 8919
mp 8812 8827 8920
+ 921 1
= 8922 8574
imp 8923 89
all 8924
imp 8925 89
= 8804 921
imp 8927 89
all 8928
imp 8929 89
= 8818 8768
imp 8931 89
all 8932
imp 8933 89
+ 8768 1
= 8935 5
imp 8936 89
all 8937
imp 8938 89
imp 8939 8822
imp 8934 8940
+ 4444 873
+ 8942 1
= 8943 17
imp 8944 89
all 8945
imp 8946 89
= 8943 5
imp 8948 89
all 8949
imp 8950 89
imp 108 8951
imp 8947 8952
all 8953
spec 125 8825 1504
spec 8954 686 8955
spec 8941 687 8956
* 678 168
+ 8958 1
= 8959 921
imp 8960 89
all 8961
imp 8962 89
= 8804 8958
imp 8964 89
all 8965
imp 8966 89
* 1159 255
= 8818 8968
imp 8969 89
all 8970
imp 8971 89
+ 8968 1
= 8973 5
imp 8974 89
all 8975
imp 8976 89
imp 8977 8822
imp 8972 8978
* 676 6
spec 8954 8980 8955
spec 8979 686 8981
= 8825 8980
= 8803 1
imp 8984 8822
spec 110 8825 1504
spec 8985 8980 8986
= 1 8958
mulS 676 5
law 8989
refl 8980
law 8991
subst 8988 8980 8825 8990 8992
mp 8983 8987 8993
mp 8967 8982 8994
= 1386 678
imp 8996 89
all 8997
imp 8998 89
= 1563 1159
imp 9000 89
all 9001
imp 9002 89
= 8973 1160
imp 9004 89
all 9005
imp 9006 89
imp 7709 9007
imp 9003 9008
= 1777 873
imp 9010 89
all 9011
imp 9012 89
* 873 17
+ 9014 1
= 9015 1845
imp 9016 89
all 9017
imp 9018 89
imp 108 9019
imp 9013 9020
all 9021
+ 951 1
= 9023 112
imp 9024 89
all 9025
imp 9026 89
* 951 17
+ 9028 1
= 9029 148
imp 9030 89
all 9031
imp 9032 89
imp 108 9033
imp 9027 9034
all 9035
all 9036
spec 157 676 1504
spec 9037 676 9038
spec 9022 6 9039
spec 9009 1 9040
spec 92 676 1504
mp 8999 9041 9042
mp 186 9043 1504
mp 8963 8995 9044
mp 8930 8957 9045
= 687 687
spec 8924 17 1504
mp 9047 9048 8688
intro 9049
mp 8926 9046 9050
mp 8808 8921 9051
mp 8764 8802 9052
= 687 684
= 8574 1
imp 9055 8778
spec 110 687 1504
spec 9056 684 9057
= 1 8556
refl 684
law 9060
subst 9059 684 268 1504 9061
subst 9055 268 684 9062 1504
mp 9054 9058 9063
mp 8760 9053 9064
mp 8754 8755 9065
intro 9066
imp 204 89
spec 674 1 1504
spec 673 5 9069
mp 9068 9070 1504
mp 186 9067 9071
intro 9072
dne 9073
intro 9074
intro 9075
intro 9076
gen 9077
gen 9078
gen 9079
gen 9080
gen 9081
gen 9082
mp 697 8748 9083
intro 9084
imp 2156 89
spec 210 1 1504
spec 209 5 9087
imp 459 451
spec 206 5 1504
spec 9089 1 9090
mp 200 9091 1504
mp 204 9088 9092
imp 2943 121
spec 110 5 1504
spec 9094 1 9095
subst 2156 1 5 1504 2160
mp 104 9096 9097
mp 108 1504 9098
intro 9099
mp 9086 9093 9100
intro 9101
gen 9102
gen 9103
mp 675 9085 9104
intro 9105
+ 5 393
= 9107 127
spec 7938 393 1504
* 5 263
+ 17 9110
= 9111 1
= 25 42
spec 15 5 1504
spec 9113 393 9114
subst 9112 394 127 8516 9115
mp 9108 9109 9116
intro 9117
mp 7940 1504 9118
intro 9119
gen 9120
mp 397 8511 9121
intro 9122
dne 9123
intro 9124
gen 9125
gen 9126
gen 9127
gen 9128
mp 672 9106 9129
intro 9130
= 7 127
imp 9132 89
all 9133
imp 9134 89
* 6665 1
* 6146 17
s 9137
= 9136 9138
imp 9139 89
all 9140
imp 9141 89
imp 9135 9142
all 9143
imp 9144 89
all 9145
imp 204 498
imp 220 9147
all 9148
* 6 627
s 9150
* 9151 1
* 3871 17
s 9153
= 9152 9154
imp 9155 89
all 9156
imp 9157 89
imp 553 9158
all 9159
imp 9160 89
all 9161
imp 9162 89
imp 9149 9163
imp 490 9164
spec 570 17 1504
spec 9165 5 9166
mp 608 9167 1504
mp 615 9168 1504
+ 6151 112
= 5 9170
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
imp 8386 9175
imp 9176 89
imp 814 7400
imp 798 9178
all 9179
all 9180
imp 9181 89
imp 9177 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
s 8513
* 262 268
+ 9189 17
* 9188 9190
+ 268 9191
= 9192 270
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
imp 267 9197
imp 9198 89
* 7811 112
s 9200
* 7810 634
+ 9202 127
* 9201 9203
+ 634 9204
= 9205 636
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
imp 633 9210
imp 9211 89
imp 643 9212
imp 626 9213
all 9214
all 9215
imp 9216 89
imp 9199 9217
imp 9218 89
s 384
* 378 127
+ 9221 5
* 9220 9222
+ 127 9223
spec 9185 9224 1504
= 25 262
imp 9226 89
all 9227
imp 9228 89
imp 121 8085
spec 175 5 1504
spec 9230 378 9231
= 128 262
imp 9233 89
all 9234
imp 9235 89
= 25 127
imp 9237 89
all 9238
imp 9239 89
= 113 268
imp 9241 89
all 9242
imp 9243 89
imp 1672 121
imp 9244 9245
= 128 17
imp 9247 89
all 9248
imp 9249 89
imp 108 750
imp 9250 9251
all 9252
spec 125 5 1504
spec 9253 112 9254
spec 9246 378 9255
mp 9240 9256 1504
+ 5734 1
= 9258 262
imp 9259 89
all 9260
imp 9261 89
= 128 5734
imp 9263 89
all 9264
imp 9265 89
= 1668 5757
imp 9267 89
all 9268
imp 9269 89
+ 5757 1
= 9271 5
imp 9272 89
all 9273
imp 9274 89
imp 9275 1672
imp 9270 9276
= 7189 17
imp 9278 89
all 9279
imp 9280 89
imp 108 7193
imp 9281 9282
all 9283
spec 125 112 1504
spec 9284 3840 9285
spec 9277 378 9286
= 112 3840
imp 3301 1672
spec 110 112 1504
spec 9289 3840 9290
= 1 5734
spec 56 112 1504
refl 3840
law 9294
subst 9292 3840 112 9293 9295
mp 9288 9291 9296
mp 9266 9287 9297
= 216 255
imp 9299 89
all 9300
imp 9301 89
= 216 676
imp 9303 89
all 9304
imp 9305 89
= 9271 683
imp 9307 89
all 9308
imp 9309 89
imp 1672 9310
imp 9306 9311
= 216 678
imp 9313 89
all 9314
imp 9315 89
+ 4639 1
= 9317 921
imp 9318 89
all 9319
imp 9320 89
imp 108 9321
imp 9316 9322
all 9323
= 9317 148
imp 9325 89
all 9326
imp 9327 89
imp 108 9328
imp 608 9329
all 9330
all 9331
spec 157 51 1504
spec 9332 168 9333
spec 9324 112 9334
spec 9312 112 9335
spec 335 17 1504
mp 9302 9336 9337
mp 1667 9338 1714
mp 9262 9298 9339
mp 9236 9257 9340
mp 9229 9232 9341
mp 267 1504 9342
* 1 9222
+ 9344 127
* 9345 379
+ 9346 5
= 9224 9347
spec 9194 9345 1504
s 585
* 9350 9190
+ 268 9351
* 1 9190
+ 9353 268
* 9354 263
+ 9355 17
= 9352 9356
s 8387
* 6145 627
+ 9359 5
* 9358 9360
+ 627 9361
* 1 9360
+ 9363 627
* 9364 6146
+ 9365 5
= 9362 9366
all 9367
s 8406
* 7810 17
+ 9370 5
* 9369 9371
+ 17 9372
* 1 9371
+ 9374 17
* 9375 7811
+ 9376 5
= 9373 9377
all 9378
all 9379
spec 583 378 1504
spec 9380 127 9381
spec 9368 5 9382
spec 9357 1 9383
mp 9348 9349 9384
intro 9385
mp 9196 9343 9386
intro 9387
mp 9199 1504 9388
= 8453 9204
imp 9390 89
all 9391
imp 9392 89
* 5942 1
= 9394 5
imp 9395 89
all 9396
imp 9397 89
+ 805 5
= 9399 5948
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
imp 5946 9404
imp 9405 89
imp 9398 9406
imp 5955 9407
+ 9359 112
* 9138 9409
= 169 5961
imp 9411 89
all 9412
imp 9413 89
+ 5966 17
= 838 9415
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
imp 9414 9420
imp 9421 89
* 5961 1
= 9423 5
imp 9424 89
all 9425
imp 9426 89
+ 838 5
= 9428 9415
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
imp 9414 9433
imp 9434 89
imp 9427 9435
imp 9422 9436
all 9437
* 4063 1
= 9439 5
imp 9440 89
all 9441
imp 9442 89
+ 1836 5
= 9444 4069
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
imp 4067 9449
imp 9450 89
imp 9443 9451
imp 4076 9452
all 9453
all 9454
= 2359 270
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
imp 267 9460
imp 9461 89
+ 2359 5
= 9463 270
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
imp 267 9468
imp 9469 89
imp 589 9470
imp 9462 9471
all 9472
all 9473
all 9474
spec 603 627 1504
spec 9475 268 9476
spec 9455 5 9477
spec 9438 1 9478
spec 9408 9410 9479
mp 643 9480 1504
= 8453 9201
imp 9482 89
all 9483
imp 9484 89
* 1159 634
s 9486
* 9487 127
s 9488
= 9394 9489
imp 9490 89
all 9491
imp 9492 89
* 9489 5
= 9394 9494
imp 9495 89
all 9496
imp 9497 89
imp 9493 9498
= 9423 17
imp 9500 89
all 9501
imp 9502 89
= 9423 69
imp 9504 89
all 9505
imp 9506 89
imp 9503 9507
all 9508
spec 436 6665 1504
spec 9509 9138 9510
spec 9499 9409 9511
= 7 627
imp 9513 89
all 9514
imp 9515 89
* 6 634
s 9517
* 9518 1
= 9519 9489
imp 9520 89
all 9521
imp 9522 89
imp 9516 9523
spec 9524 5 1504
mp 626 9525 1504
mp 9485 9512 9526
mp 9393 9481 9527
intro 9528
intro 9529
gen 9530
gen 9531
mp 9216 9389 9532
intro 9533
mp 9219 9225 9534
intro 9535
mp 9187 1504 9536
intro 9537
gen 9538
mp 9146 9169 9539
intro 9540
dne 9541
intro 9542
intro 9543
intro 9544
gen 9545
gen 9546
gen 9547
gen 9548
mp 667 9131 9549
intro 9550
mp 267 1504 1504
intro 9552
intro 9553
mp 276 1504 9554
intro 9555
dne 9556
mp 267 1504 9557
mp 274 1504 1504
intro 9559
intro 9560
mp 276 1504 9561
intro 9562
dne 9563
+ 627 17
= 9565 9170
imp 9566 89
all 9567
imp 9568 89
= 8387 17
imp 9570 89
all 9571
+ 634 112
+ 7816 127
= 9573 9574
imp 9575 89
all 9576
imp 9577 89
* 8 6146
+ 9579 112
= 9565 9580
spec 9576 8 1504
* 18 7811
+ 9583 127
= 1660 9584
* 5 6146
+ 9586 112
= 1 634
refl 627
law 9589
subst 9588 627 9587 1504 9590
* 17 7811
+ 9592 127
+ 9593 1
= 9594 9584
* 7811 5
= 1 9596
refl 8387
law 9598
subst 9597 8387 17 1504 9599
subst 1722 17 8387 9600 2039
+ 9593 9596
= 9602 1
* 127 268
* 1 9604
* 1 268
* 5 9604
* 5 268
+ 9608 112
+ 9607 9609
+ 5 9610
+ 9606 9611
+ 9605 9612
+ 1 9613
= 1 9584
= 9584 1
+ 9607 9608
+ 5 9617
+ 9606 9618
+ 9605 9619
+ 1 9620
+ 9621 112
* 268 627
* 5 9623
* 5 627
* 17 9623
* 17 627
+ 9626 9627
+ 17 9628
+ 9625 9629
+ 9624 9630
+ 5 9631
+ 9632 127
= 9633 1
+ 9620 112
+ 1 9635
+ 9631 127
+ 5 9637
= 9638 8
= 9637 1
+ 9619 112
+ 9605 9641
+ 9630 127
+ 9624 9643
+ 9624 1
= 9644 9645
= 9643 1
+ 9618 112
+ 9606 9648
+ 9629 127
+ 9625 9650
+ 9625 1
= 9651 9652
= 9650 1
+ 9617 112
+ 5 9655
+ 9628 127
+ 17 9657
= 9658 25
+ 9628 1
+ 9627 1
+ 9626 9661
= 9660 9662
* 627 634
* 112 9664
+ 9665 5
+ 9666 1
+ 9665 8
= 9667 9668
all 9669
spec 23 9607 1504
spec 9670 9608 9671
spec 9663 112 9672
refl 9656
law 9674
subst 9659 9655 9610 9673 9675
+ 9629 1
+ 17 9660
= 9677 9678
+ 112 8
= 159 9680
all 9681
spec 23 5 1504
spec 9682 9617 9683
spec 9679 112 9684
subst 9654 9656 9611 9676 9685
refl 9649
law 9687
subst 9653 9648 9611 9686 9688
+ 9630 1
+ 9625 9677
= 9690 9691
* 17 634
+ 9693 5
+ 9694 1
+ 9693 8
= 9695 9696
all 9697
spec 23 9606 1504
spec 9698 9618 9699
spec 9692 112 9700
subst 9647 9649 9612 9689 9701
refl 9642
law 9703
subst 9646 9641 9612 9702 9704
+ 9631 1
+ 9624 9690
= 9706 9707
* 17 9664
+ 9709 5
+ 9710 1
+ 9709 8
= 9711 9712
all 9713
spec 23 9605 1504
spec 9714 9619 9715
spec 9708 112 9716
subst 9640 9642 9613 9705 9717
refl 9636
law 9719
subst 9639 9635 9613 9718 9720
+ 9632 1
+ 5 9706
= 9722 9723
spec 23 1 1504
spec 22 9620 9725
spec 9724 112 9726
subst 9634 9636 9614 9721 9727
= 9584 1589
= 9583 1
+ 9604 268
+ 51 9731
* 13 9732
+ 9623 627
+ 51 9734
* 6449 9735
= 9736 1
+ 9605 9606
+ 1 9738
+ 9739 9618
+ 9624 9625
+ 5 9741
+ 9742 9629
= 9743 1
+ 9738 9618
+ 1 9745
+ 9741 9629
+ 5 9747
= 9748 8
+ 9741 1
+ 9624 9652
= 9750 9751
spec 9714 9606 9715
spec 9752 9618 9753
refl 9746
law 9755
subst 9749 9745 9620 9754 9756
+ 9742 1
+ 5 9750
= 9758 9759
spec 22 9738 9725
spec 9760 9618 9761
subst 9744 9746 9621 9757 9762
* 1 9732
* 5 9732
+ 9764 9765
* 5 9735
* 17 9735
+ 9767 9768
= 9769 1
+ 9739 9765
+ 9742 9768
= 9772 9758
= 9768 1
* 5 51
* 5 9731
+ 9775 9776
* 17 51
* 17 9734
+ 9778 9779
= 9780 1
+ 5 9776
+ 17 9779
= 9783 25
+ 9623 1
* 17 9785
+ 9626 70
= 9786 9787
* 112 8
+ 148 425
= 9789 9790
all 9791
spec 74 5 1504
spec 9792 9604 9793
spec 9788 268 9794
refl 9782
law 9796
subst 9784 9776 9617 9795 9797
+ 1 9779
= 9780 9799
spec 53 5 1504
refl 9777
law 9802
subst 9800 9775 5 9801 9803
subst 9781 9782 9618 9798 9804
* 17 216
+ 9778 70
= 9806 9807
spec 9792 51 9793
spec 9808 9731 9809
subst 9774 9777 9618 9805 9810
refl 9771
law 9812
subst 9773 9765 9618 9811 9813
+ 1 9768
= 9769 9815
= 9767 1
* 1 9731
+ 52 9818
* 5 9734
+ 9775 9820
= 9821 1
+ 1 9818
+ 5 9820
= 9824 8
* 5 9785
+ 9624 59
= 9826 9827
spec 74 1 1504
spec 73 9604 9829
spec 9828 268 9830
refl 9823
law 9832
subst 9825 9818 9738 9831 9833
+ 1 9820
= 9821 9835
spec 53 1 1504
refl 9819
law 9838
subst 9836 52 1 9837 9839
subst 9822 9823 9739 9834 9840
* 5 216
+ 9775 59
= 9842 9843
spec 73 51 9829
spec 9844 9731 9845
subst 9817 9819 9739 9841 9846
refl 9766
law 9848
subst 9816 9764 9739 9847 9849
subst 9770 9771 9740 9814 9850
* 6449 1
+ 59 70
= 9852 9853
spec 80 1 1504
spec 79 5 9855
spec 9854 9732 9856
subst 9737 9766 9740 9851 9857
subst 9737 9740 9621 9763 9858
* 13 6146
* 6449 7811
= 9861 9852
= 7811 1
+ 9731 51
+ 9734 51
= 9865 1
+ 51 268
+ 9604 9867
+ 9623 216
+ 51 9785
= 9869 9870
+ 9664 8
+ 9664 1
+ 5 9873
= 9872 9874
all 9875
spec 34 9604 1504
spec 9876 51 9877
spec 9871 268 9878
+ 268 51
+ 9604 9880
+ 627 51
+ 9623 9882
= 9883 9785
+ 1 627
= 7189 9885
spec 15 268 1504
spec 9886 51 9887
refl 9881
law 9889
subst 9884 9880 9867 9888 9890
+ 9734 1
+ 9623 7189
= 9892 9893
+ 9664 5
+ 9895 1
= 9896 9872
all 9897
spec 23 9604 1504
spec 9898 268 9899
spec 9894 51 9900
subst 9866 9881 9868 9891 9901
subst 9866 9868 9732 9879 9902
s 9731
= 1 9865
+ 9731 0
s 9906
+ 9734 0
s 9908
= 9909 193
add0 9731
law 9911
refl 9907
law 9913
subst 9910 9906 9731 9912 9914
addS 9731 0
law 9916
subst 9866 9907 9904 9915 9917
refl 9864
law 9919
subst 9905 9864 9904 9918 9920
= 7811 193
= 7810 1
+ 51 127
* 9924 268
* 9867 627
= 9926 1
+ 268 9604
spec 9886 9604 9887
+ 5757 9604
* 51 627
+ 9931 9623
+ 1 9623
= 9932 9933
spec 56 268 1504
refl 9930
law 9936
subst 9934 5757 268 9935 9937
* 9867 1
* 268 1
+ 55 9940
= 9939 9941
+ 51 5
* 9943 1
+ 55 59
= 9944 9945
all 9946
spec 80 51 1504
spec 9947 127 9948
spec 9942 268 9949
subst 9927 9930 9928 9938 9950
subst 9927 9928 9731 9929 9951
* 1 627
= 7810 9953
= 678 1
= 1668 8548
spec 15 127 1504
spec 9956 51 9957
= 1 9880
= 9880 1
+ 268 0
s 9961
= 9962 193
add0 127
law 9964
refl 1599
law 9966
subst 9963 1598 127 9965 9967
addS 127 0
law 9969
subst 9960 1599 676 9968 9970
refl 1593
law 9972
subst 9959 1593 676 9971 9973
subst 9955 1593 9924 9958 9974
refl 6145
law 9976
subst 9954 676 9924 9975 9977
subst 9923 9925 9731 9952 9978
refl 6146
law 9980
subst 9922 6145 9731 9979 9981
subst 9863 9904 9864 9921 9982
subst 9863 9864 9732 9903 9983
refl 9860
law 9985
subst 9862 6146 9732 9984 9986
= 9583 7816
spec 9113 1 9114
refl 9579
law 9990
subst 9988 8 13 9989 9991
subst 9730 9860 9733 9987 9992
subst 9730 9733 9621 9859 9993
refl 9580
law 9995
subst 9729 9579 9621 9994 9996
subst 9616 9622 9614 9728 9997
subst 9615 9580 9614 9998 9996
+ 9611 9739
+ 9627 127
+ 9626 10001
+ 17 10002
+ 10003 9742
= 10004 1
+ 9606 9610
+ 9605 10006
+ 1 10007
+ 5 10008
+ 9625 10002
+ 9624 10010
+ 5 10011
+ 17 10012
= 10013 1
+ 5 10007
+ 1 10015
+ 17 10011
+ 5 10017
= 10018 8
= 10017 1
+ 5 10006
+ 9605 10021
+ 17 10010
+ 9624 10023
= 10024 9645
+ 17 9652
+ 9625 25
= 10026 10027
+ 5 113
= 9680 10029
all 10030
spec 34 5 1504
spec 10031 9606 10032
spec 10028 9610 10033
refl 10022
law 10035
subst 10025 10021 9612 10034 10036
+ 17 9645
+ 9624 25
= 10038 10039
spec 10031 9605 10032
spec 10040 10006 10041
subst 10020 10022 9613 10037 10042
refl 10016
law 10044
subst 10019 10015 9613 10043 10045
spec 10031 1 10032
spec 32 10007 10047
subst 10014 10016 9614 10046 10048
+ 9610 9739
+ 5 10050
+ 10002 9742
+ 17 10052
= 10053 25
= 10052 1
+ 9606 9609
+ 9605 10056
+ 1 10057
+ 9607 10058
+ 9625 10001
+ 9624 10060
+ 5 10061
+ 9626 10062
= 10063 1
+ 9607 10057
+ 1 10065
+ 9626 10061
+ 5 10067
= 10068 8
= 10067 1
+ 9607 10056
+ 9605 10071
+ 9626 10060
+ 9624 10073
= 10074 9645
+ 9626 9652
+ 9626 1
+ 9625 10077
= 10076 10078
+ 9665 1
+ 5 10080
= 9668 10081
all 10082
spec 34 9607 1504
spec 10083 9606 10084
spec 10079 9609 10085
refl 10072
law 10087
subst 10075 10071 10006 10086 10088
+ 9626 9645
+ 9624 10077
= 10090 10091
spec 10083 9605 10084
spec 10092 10056 10093
subst 10070 10072 10007 10089 10094
refl 10066
law 10096
subst 10069 10065 10007 10095 10097
+ 9626 8
+ 5 10077
= 10099 10100
spec 10083 1 10084
spec 10101 10057 10102
subst 10064 10066 10008 10098 10103
+ 9609 9739
+ 9607 10105
+ 10001 9742
+ 9626 10107
= 10108 10077
= 10107 1
+ 9606 112
+ 9605 10111
+ 1 10112
+ 9608 10113
+ 9625 127
+ 9624 10115
+ 5 10116
+ 9627 10117
= 10118 1
+ 9608 10112
+ 1 10120
+ 9627 10116
+ 5 10122
= 10123 8
= 10122 1
+ 9608 10111
+ 9605 10126
+ 9627 10115
+ 9624 10128
= 10129 9645
+ 9627 9652
+ 9625 9661
= 10131 10132
* 112 634
+ 10134 8
+ 10134 1
+ 5 10136
= 10135 10137
all 10138
spec 34 9608 1504
spec 10139 9606 10140
spec 10133 112 10141
refl 10127
law 10143
subst 10130 10126 10056 10142 10144
+ 9627 9645
+ 9624 9661
= 10146 10147
spec 10139 9605 10140
spec 10148 10111 10149
subst 10125 10127 10057 10145 10150
refl 10121
law 10152
subst 10124 10120 10057 10151 10153
+ 9627 8
+ 5 9661
= 10155 10156
spec 10139 1 10140
spec 10157 10112 10158
subst 10119 10121 10058 10154 10159
+ 112 9739
+ 9608 10161
+ 127 9742
+ 9627 10163
= 10164 9661
= 10163 1
+ 112 9738
+ 1 10167
+ 127 9741
+ 5 10169
= 10170 8
= 10169 1
+ 112 9606
+ 9605 10173
+ 127 9625
+ 9624 10175
= 10176 9645
spec 1590 9606 1591
refl 10174
law 10179
subst 10177 10173 10111 10178 10180
+ 127 9645
+ 9624 128
= 10182 10183
+ 268 8
+ 5 1668
= 10185 10186
all 10187
spec 34 112 1504
spec 10188 9605 10189
spec 10184 9606 10190
subst 10172 10174 10112 10181 10191
refl 10168
law 10193
subst 10171 10167 10112 10192 10194
+ 127 8
+ 5 128
= 10196 10197
spec 10188 1 10189
spec 10198 9738 10199
subst 10166 10168 10113 10195 10200
refl 10162
law 10202
subst 10165 10161 10113 10201 10203
+ 10001 1
+ 9627 128
= 10205 10206
+ 10134 5
+ 10208 1
= 10209 10135
all 10210
spec 23 9608 1504
spec 10211 112 10212
spec 10207 9739 10213
subst 10110 10162 10114 10204 10214
subst 10110 10114 10058 10160 10215
refl 10106
law 10217
subst 10109 10105 10058 10216 10218
+ 10002 1
+ 9626 10205
= 10220 10221
spec 9670 9609 9671
spec 10222 9739 10223
subst 10055 10106 10059 10219 10224
subst 10055 10059 10008 10104 10225
refl 10051
law 10227
subst 10054 10050 10008 10226 10228
+ 10003 1
+ 17 10220
= 10230 10231
spec 9682 9610 9683
spec 10232 9739 10233
subst 10005 10051 10009 10229 10234
subst 10005 10009 9614 10049 10235
+ 9611 8387
+ 10003 9596
= 10238 10230
= 9596 1
* 9732 1
* 9735 5
= 10242 1
* 9731 1
+ 55 10244
* 9734 5
+ 223 10246
= 10247 1
+ 1 10244
+ 5 10246
= 10250 8
= 10246 1
* 9604 1
+ 10253 9940
* 9623 5
* 627 5
+ 10255 10256
= 10257 1
+ 9605 9940
+ 9624 10256
= 10260 9645
* 627 1
= 10262 9953
spec 66 268 1504
spec 10263 1 10264
refl 10259
law 10266
subst 10261 9940 9606 10265 10267
+ 1 10256
= 10257 10269
= 10255 1
* 127 9606
* 268 9625
= 10273 1
* 1 127
* 10275 268
* 9608 1
* 5 9940
= 10277 10278
spec 86 1 1504
spec 85 127 10280
spec 10279 268 10281
* 127 1
* 10283 268
* 268 5
* 10285 627
= 10286 9953
= 9940 9606
spec 66 127 1504
spec 10288 1 10289
refl 10284
law 10291
subst 10287 10283 10275 10290 10292
= 1 10286
* 10285 1
* 268 59
= 10295 10296
* 10256 1
* 627 59
= 10298 10299
all 10300
spec 86 127 1504
spec 10301 1 10302
spec 10297 268 10303
subst 10294 10284 10272 10304 10292
subst 10274 10284 10276 10293 10305
subst 10274 10276 9605 10282 10306
* 127 9940
* 268 10256
= 10309 9940
refl 10308
law 10311
subst 10310 9940 9606 10265 10312
* 9623 1
* 268 10262
= 10314 10315
spec 10301 268 10302
spec 10316 1 10317
subst 10271 10308 10272 10313 10318
subst 10271 10272 9605 10307 10319
refl 10254
law 10321
subst 10270 10253 9605 10320 10322
subst 10258 10259 9738 10268 10323
* 9734 1
+ 10314 10262
= 10325 10326
* 9895 1
* 9664 1
+ 10329 59
= 10328 10330
all 10331
spec 80 9604 1504
spec 10332 268 10333
spec 10327 1 10334
subst 10252 10254 9738 10324 10335
refl 10249
law 10337
subst 10251 10244 9738 10336 10338
+ 1 10246
= 10247 10340
spec 56 1 1504
refl 10245
law 10343
subst 10341 55 1 10342 10344
subst 10248 10249 9739 10339 10345
* 9735 1
+ 55 10325
= 10347 10348
spec 9947 9731 9948
spec 10349 1 10350
subst 10243 10245 9739 10346 10351
= 9596 64
subst 10353 6146 9732 9984 9599
subst 10240 10241 9739 10352 10354
refl 10237
law 10356
subst 10239 8387 9739 10355 10357
+ 1 9596
= 9602 10359
= 9593 1
= 9593 1589
= 9592 1
= 9592 70
refl 9586
law 10365
subst 10364 6146 9732 9984 10366
subst 10363 9765 9618 9811 10367
refl 9587
law 10369
subst 10362 9586 9618 10368 10370
subst 10361 9648 9611 9686 10371
+ 9587 8387
refl 10373
law 10374
subst 10360 9587 9611 10372 10375
subst 9603 10237 10000 10358 10376
subst 9603 10000 9614 10236 10377
subst 9603 9614 9580 9999 10378
subst 9595 8387 17 9601 10379
subst 9585 9587 627 9591 10380
mp 9581 9582 10381
intro 10382
mp 9578 1504 10383
intro 10384
gen 10385
mp 9572 1504 10386
intro 10387
dne 10388
mp 9569 1504 10389
intro 10390
gen 10391
mp 273 9564 10392
intro 10393
dne 10394
mp 594 9558 10395
intro 10396
intro 10397
intro 10398
gen 10399
gen 10400
gen 10401
gen 10402
gen 10403
mp 604 9551 10404
intro 10405
* 127 112
+ 10407 17
* 781 10408
+ 112 10409
= 10410 1
* 5 112
* 1 10412
* 17 112
* 1 10414
* 112 112
* 17 10416
* 1 10417
+ 17 10414
+ 5 10419
+ 10418 10420
+ 10415 10421
+ 10413 10422
+ 64 10423
* 5 10408
+ 10425 112
* 10426 676
+ 10427 17
= 1 10428
= 10428 1
+ 10418 10419
+ 10415 10431
+ 10413 10432
+ 64 10433
+ 10434 5
* 5 17
* 17 127
* 5 10437
* 112 127
* 5 10439
* 127 127
* 112 10441
* 5 10442
+ 112 10439
+ 10443 10444
+ 10440 10445
+ 10438 10446
+ 10436 10447
+ 10448 17
= 10449 1
+ 10433 5
+ 64 10451
+ 10447 17
+ 10436 10453
+ 10436 1
= 10454 10455
= 10453 1
+ 10432 5
+ 10413 10458
+ 10446 17
+ 10438 10460
+ 10438 1
= 10461 10462
= 10460 1
+ 10431 5
+ 10415 10465
+ 10445 17
+ 10440 10467
+ 10440 1
= 10468 10469
= 10467 1
+ 10419 5
+ 10418 10472
+ 10444 17
+ 10443 10474
+ 10443 1
= 10475 10476
= 10474 1
+ 5 10414
+ 17 10479
+ 112 25
+ 17 113
= 10481 10482
all 10198
spec 34 17 1504
spec 10484 5 10485
spec 10483 10414 10486
+ 10414 5
+ 17 10488
+ 10439 17
+ 112 10490
= 10491 113
+ 10439 1
+ 1 10439
= 10493 10494
spec 15 10414 1504
spec 10495 5 10496
refl 10489
law 10498
subst 10492 10488 10479 10497 10499
+ 10444 1
+ 112 10493
= 10501 10502
+ 2232 1
= 10504 10196
all 10505
spec 23 17 1504
spec 10506 10414 10507
spec 10503 5 10508
subst 10478 10489 10480 10500 10509
subst 10478 10480 10420 10487 10510
refl 10473
law 10512
subst 10477 10472 10420 10511 10513
+ 10445 1
+ 10443 10501
= 10515 10516
* 268 268
* 127 10518
* 17 10519
+ 10520 5
+ 10521 1
+ 10520 8
= 10522 10523
all 10524
spec 23 10418 1504
spec 10525 10419 10526
spec 10517 5 10527
subst 10471 10473 10421 10514 10528
refl 10466
law 10530
subst 10470 10465 10421 10529 10531
+ 10446 1
+ 10440 10515
= 10533 10534
* 17 9604
+ 10536 5
+ 10537 1
+ 10536 8
= 10538 10539
all 10540
spec 23 10415 1504
spec 10541 10431 10542
spec 10535 5 10543
subst 10464 10466 10422 10532 10544
refl 10459
law 10546
subst 10463 10458 10422 10545 10547
+ 10447 1
+ 10438 10533
= 10549 10550
* 112 268
* 17 10552
+ 10553 5
+ 10554 1
+ 10553 8
= 10555 10556
all 10557
spec 23 10413 1504
spec 10558 10432 10559
spec 10551 5 10560
subst 10457 10459 10423 10548 10561
refl 10452
law 10563
subst 10456 10451 10423 10562 10564
+ 10448 1
+ 10436 10549
= 10566 10567
+ 10488 1
+ 10414 8
= 10569 10570
all 10571
spec 23 64 1504
spec 10572 10433 10573
spec 10568 5 10574
subst 10450 10452 10424 10565 10575
= 10428 42
= 10427 1
+ 10415 17
+ 64 10579
* 10580 1585
+ 10440 112
+ 10436 10582
* 10583 9924
= 10584 1
+ 64 10413
+ 10586 10432
+ 10436 10438
+ 10588 1
+ 10436 10462
= 10589 10590
spec 10572 10413 10573
spec 10591 10432 10592
* 64 1585
* 10579 1585
+ 10594 10595
* 10436 9924
* 10582 9924
+ 10597 10598
= 10599 1
+ 10586 10595
+ 10588 10598
= 10602 10589
= 10598 1
+ 10415 10418
+ 10605 10419
+ 10440 10443
+ 10607 1
+ 10440 10476
= 10608 10609
spec 10541 10418 10542
spec 10610 10419 10611
* 10415 1585
* 17 1585
+ 10613 10614
* 10440 9924
* 112 9924
+ 10616 10617
= 10618 1
+ 10605 10614
+ 10607 10617
= 10621 10608
= 10617 1
+ 9778 10414
* 112 51
+ 10625 10439
= 10626 10494
spec 53 17 1504
refl 10624
law 10629
subst 10627 9778 17 10628 10630
* 112 216
+ 10625 425
= 10632 10633
* 127 8
* 127 5
+ 10636 10283
= 10635 10637
all 10638
spec 74 17 1504
spec 10639 51 10640
spec 10634 112 10641
subst 10623 10624 10419 10631 10642
refl 10620
law 10644
subst 10622 10614 10419 10643 10645
+ 1 10617
= 10618 10647
= 10616 1
* 10415 51
* 10415 112
+ 10650 10651
* 10440 51
* 10440 127
+ 10653 10654
= 10655 1
+ 10415 10651
+ 10440 10654
= 10658 10469
= 10654 1
* 10414 112
* 1 10661
* 10439 127
* 5 10663
= 10664 59
* 10439 1
* 112 10283
= 10666 10667
* 10636 1
* 127 59
= 10669 10670
all 10671
spec 86 17 1504
spec 10672 112 10673
spec 10668 112 10674
refl 10662
law 10676
subst 10665 10661 10417 10675 10677
* 10440 1
* 5 10666
= 10679 10680
spec 85 10414 10280
spec 10681 112 10682
subst 10660 10662 10418 10678 10683
refl 10657
law 10685
subst 10659 10651 10418 10684 10686
+ 1 10654
= 10655 10688
spec 53 10415 1504
refl 10652
law 10691
subst 10689 10650 10415 10690 10692
subst 10656 10657 10605 10687 10693
* 10440 216
+ 10653 10679
= 10695 10696
* 10536 8
* 10536 5
* 10536 1
+ 10699 10700
= 10698 10701
all 10702
spec 74 10415 1504
spec 10703 51 10704
spec 10697 112 10705
subst 10649 10652 10605 10694 10706
refl 10615
law 10708
subst 10648 10613 10605 10707 10709
subst 10619 10620 10606 10646 10710
* 10582 1
+ 10679 425
= 10712 10713
* 10537 1
+ 10700 59
= 10715 10716
all 10717
spec 80 10415 1504
spec 10718 17 10719
spec 10714 1585 10720
subst 10604 10615 10606 10711 10721
subst 10604 10606 10432 10612 10722
refl 10601
law 10724
subst 10603 10595 10432 10723 10725
+ 1 10598
= 10599 10727
= 10597 1
* 64 51
* 64 112
+ 10730 10731
* 10436 51
* 10436 127
+ 10733 10734
= 10735 1
+ 64 10731
+ 10436 10734
= 10738 10455
* 10436 1
* 5 70
= 10740 10741
spec 85 5 10280
spec 10742 112 10743
refl 10737
law 10745
subst 10739 10731 10413 10744 10746
+ 1 10734
= 10735 10748
spec 53 64 1504
refl 10732
law 10751
subst 10749 10730 64 10750 10752
subst 10736 10737 10586 10747 10753
* 10436 216
+ 10733 10740
= 10755 10756
* 10414 8
* 10414 5
* 10414 1
+ 10759 10760
= 10758 10761
all 10762
spec 74 64 1504
spec 10763 51 10764
spec 10757 112 10765
subst 10729 10732 10586 10754 10766
refl 10596
law 10768
subst 10728 10594 10586 10767 10769
subst 10600 10601 10587 10726 10770
* 10583 1
+ 10740 10712
= 10772 10773
* 10488 1
+ 10760 59
= 10775 10776
all 10777
spec 80 64 1504
spec 10778 10579 10779
spec 10774 1585 10780
subst 10585 10596 10587 10771 10781
subst 10585 10587 10434 10593 10782
* 10580 255
* 10583 676
= 10785 10772
refl 10784
law 10787
subst 10786 255 1585 1620 10788
* 1 676
= 10427 10790
= 10426 1
+ 64 10415
+ 10793 17
+ 10436 10440
+ 10795 1
+ 10436 10469
= 10796 10797
spec 10572 10415 10573
spec 10798 17 10799
= 10426 1660
= 10425 1
* 1 10479
* 5 25
+ 10436 59
= 10804 10805
spec 73 5 9829
spec 10806 10414 10807
= 10425 59
= 10408 1
= 10408 42
= 10283 10275
spec 66 112 1504
spec 10812 17 10813
refl 573
law 10815
subst 10811 479 10414 10814 10816
subst 10810 10488 10479 10497 10817
refl 576
law 10819
subst 10809 573 10479 10818 10820
subst 10802 10803 10793 10808 10821
refl 577
law 10823
subst 10801 576 10793 10822 10824
subst 10792 10794 10580 10800 10825
refl 578
law 10827
subst 10791 577 10580 10826 10828
subst 10578 10784 10581 10789 10829
subst 10578 10581 10434 10783 10830
refl 579
law 10832
subst 10577 578 10434 10831 10833
subst 10430 10435 10424 10576 10834
subst 10429 579 10424 10835 10833
+ 10418 10479
+ 10415 10837
+ 10413 10838
+ 64 10839
+ 17 10840
+ 17 10439
+ 10443 10842
+ 10440 10843
+ 10438 10844
+ 10436 10845
+ 112 10846
= 10847 1
+ 17 10839
+ 64 10849
+ 112 10845
+ 10436 10851
= 10852 10455
= 10851 1
+ 17 10838
+ 10413 10855
+ 112 10844
+ 10438 10857
= 10858 10462
= 10857 1
+ 17 10837
+ 10415 10861
+ 112 10843
+ 10440 10863
= 10864 10469
= 10863 1
+ 10418 10480
+ 112 10842
+ 10443 10868
= 10869 10476
refl 10867
law 10871
subst 10870 10480 10420 10487 10872
+ 112 10476
+ 10443 113
= 10874 10875
spec 10484 10418 10485
spec 10876 10479 10877
subst 10866 10867 10421 10873 10878
refl 10862
law 10880
subst 10865 10861 10421 10879 10881
+ 112 10469
+ 10440 113
= 10883 10884
spec 10484 10415 10485
spec 10885 10837 10886
subst 10860 10862 10422 10882 10887
refl 10856
law 10889
subst 10859 10855 10422 10888 10890
+ 112 10462
+ 10438 113
= 10892 10893
spec 10484 10413 10485
spec 10894 10838 10895
subst 10854 10856 10423 10891 10896
refl 10850
law 10898
subst 10853 10849 10423 10897 10899
+ 112 10455
+ 10436 113
= 10901 10902
spec 10484 64 10485
spec 10903 10839 10904
subst 10848 10850 10424 10900 10905
= 10410 113
= 10409 1
* 1 112
+ 1 10909
+ 51 10910
* 10911 10479
* 5 127
+ 5 10913
+ 51 10914
* 10915 10842
= 10916 1
+ 10413 10605
+ 64 10918
+ 10479 10919
+ 10438 10607
+ 10436 10921
+ 10842 10922
= 10923 1
+ 10418 10414
+ 10415 10925
+ 10413 10926
+ 64 10927
+ 5 10928
+ 10443 10439
+ 10440 10930
+ 10438 10931
+ 10436 10932
+ 17 10933
= 10934 1
+ 5 10927
+ 64 10936
+ 17 10932
+ 10436 10938
= 10939 10455
= 10938 1
+ 5 10926
+ 10413 10942
+ 17 10931
+ 10438 10944
= 10945 10462
= 10944 1
+ 5 10925
+ 10415 10948
+ 17 10930
+ 10440 10950
= 10951 10469
+ 17 10476
+ 10443 25
= 10953 10954
spec 10031 10418 10032
spec 10955 10414 10956
refl 10949
law 10958
subst 10952 10948 10837 10957 10959
+ 17 10469
+ 10440 25
= 10961 10962
spec 10031 10415 10032
spec 10963 10925 10964
subst 10947 10949 10838 10960 10965
refl 10943
law 10967
subst 10946 10942 10838 10966 10968
+ 17 10462
+ 10438 25
= 10970 10971
spec 10031 10413 10032
spec 10972 10926 10973
subst 10941 10943 10839 10969 10974
refl 10937
law 10976
subst 10940 10936 10839 10975 10977
+ 17 10455
+ 10436 25
= 10979 10980
spec 10031 64 10032
spec 10981 10927 10982
subst 10935 10937 10840 10978 10983
+ 10414 10919
+ 5 10985
+ 10439 10922
+ 17 10987
= 10988 25
= 10987 1
+ 10414 10918
+ 64 10991
+ 10439 10921
+ 10436 10993
= 10994 10455
= 10993 1
+ 10414 10605
+ 10413 10997
+ 10439 10607
+ 10438 10999
= 11000 10462
= 10999 1
+ 10414 10418
+ 10415 11003
+ 10439 10443
+ 10440 11005
= 11006 10469
spec 10495 10418 10496
refl 11004
law 11009
subst 11007 11003 10925 11008 11010
+ 10439 10469
+ 10440 10493
= 11012 11013
+ 9604 8
+ 9604 1
+ 5 11016
= 11015 11017
all 11018
spec 34 10414 1504
spec 11019 10415 11020
spec 11014 10418 11021
subst 11002 11004 10926 11011 11022
refl 10998
law 11024
subst 11001 10997 10926 11023 11025
+ 10439 10462
+ 10438 10493
= 11027 11028
spec 11019 10413 11020
spec 11029 10605 11030
subst 10996 10998 10927 11026 11031
refl 10992
law 11033
subst 10995 10991 10927 11032 11034
+ 10439 10455
+ 10436 10493
= 11036 11037
spec 11019 64 11020
spec 11038 10918 11039
subst 10990 10992 10928 11035 11040
refl 10986
law 11042
subst 10989 10985 10928 11041 11043
+ 10842 1
+ 17 10493
= 11045 11046
spec 9682 10414 9683
spec 11047 10919 11048
subst 10924 10986 10929 11044 11049
subst 10924 10929 10840 10984 11050
* 51 10479
* 10910 10479
+ 11052 11053
* 51 10842
* 10914 10842
+ 11055 11056
= 11057 1
+ 10479 11053
+ 10842 11056
= 11060 11045
= 11056 1
+ 10413 10418
+ 10793 11063
+ 10438 10443
+ 10795 11065
= 11066 1
+ 10415 11063
+ 64 11068
+ 10440 11065
+ 10436 11070
= 11071 10455
+ 10440 10462
+ 10438 10469
= 11073 11074
+ 10536 1
+ 5 11076
= 10539 11077
all 11078
spec 34 10415 1504
spec 11079 10413 11080
spec 11075 10418 11081
refl 11069
law 11083
subst 11072 11068 10918 11082 11084
spec 10798 11063 10799
subst 11067 11069 10919 11085 11086
* 10909 10479
+ 10803 11088
* 5 10842
* 10913 10842
+ 11090 11091
= 11092 1
+ 10793 11088
+ 10795 11091
= 11095 10796
= 11091 1
* 10909 5
* 10909 10414
+ 11098 11099
* 10913 17
* 10913 10439
+ 11101 11102
= 11103 1
+ 10413 11099
+ 10438 11102
= 11106 10462
= 11102 1
* 112 10414
* 1 11109
* 127 10439
* 5 11111
= 11112 59
= 11111 1
* 479 112
* 10407 127
= 11116 10275
refl 11115
law 11118
subst 11117 479 10414 10814 11119
= 1 11116
* 10407 1
* 127 425
= 11122 11123
all 10297
spec 86 112 1504
spec 11125 17 11126
spec 11124 112 11127
subst 11121 11115 11109 11128 11119
subst 11114 11115 10661 11120 11129
subst 11114 10661 10417 10675 11130
refl 11110
law 11132
subst 11113 11109 10417 11131 11133
* 10913 1
* 5 10283
= 11135 11136
spec 85 112 10280
spec 11137 10414 11138
subst 11108 11110 10418 11134 11139
refl 11105
law 11141
subst 11107 11099 10418 11140 11142
+ 1 11102
= 11103 11144
= 11101 1
* 1 148
* 5 146
= 11148 59
spec 10812 5 10813
refl 11147
law 11151
subst 11149 148 10412 11150 11152
spec 11137 5 11138
subst 11146 11147 10413 11153 11154
refl 11100
law 11156
subst 11145 11098 10413 11155 11157
subst 11104 11105 11063 11143 11158
* 10913 25
+ 11101 11135
= 11160 11161
* 17 268
* 11163 8
* 11163 5
* 11163 1
+ 11165 11166
= 11164 11167
all 11168
spec 74 10909 1504
spec 11169 5 11170
spec 11162 10414 11171
subst 11097 11100 11063 11159 11172
refl 11094
law 11174
subst 11096 11088 11063 11173 11175
+ 1 11091
= 11092 11177
refl 11089
law 11179
subst 11178 10803 10793 10808 11180
subst 11093 11094 11064 11176 11181
* 10914 1
+ 59 11135
= 11183 11184
spec 79 10909 9855
spec 11185 10479 11186
subst 11062 11089 11064 11182 11187
subst 11062 11064 10919 11087 11188
refl 11059
law 11190
subst 11061 11053 10919 11189 11191
+ 1 11056
= 11057 11193
= 11055 1
* 51 10414
+ 223 11196
* 51 10439
+ 4639 11198
= 11199 1
+ 5 11196
+ 17 11198
= 11202 25
spec 56 10414 1504
refl 11201
law 11205
subst 11203 11196 10414 11204 11206
+ 1 11198
= 11199 11208
spec 56 5 1504
refl 11197
law 11211
subst 11209 223 5 11210 11212
subst 11200 11201 10479 11207 11213
* 51 25
+ 4639 55
= 11215 11216
* 51 8
+ 223 55
= 11218 11219
all 11220
spec 74 51 1504
spec 11221 5 11222
spec 11217 10414 11223
subst 11195 11197 10479 11214 11224
refl 11054
law 11226
subst 11194 11052 10479 11225 11227
subst 11058 11059 10920 11192 11228
* 10915 1
+ 55 11183
= 11230 11231
spec 9947 10910 9948
spec 11232 10479 11233
subst 10917 11054 10920 11229 11234
subst 10917 10920 10840 11051 11235
* 10911 573
* 10915 10408
= 11238 11230
refl 11237
law 11240
subst 11239 573 10479 10818 11241
* 1 10408
= 10409 11243
= 781 1
+ 10910 51
+ 10914 51
= 11247 1
+ 51 10909
+ 1 11249
+ 5 216
+ 51 8
= 11251 11252
spec 34 1 1504
spec 33 51 11254
spec 11253 10909 11255
+ 10909 51
+ 1 11257
+ 10913 51
+ 5 11259
= 11260 8
+ 10913 1
+ 1 10913
= 11262 11263
spec 15 10909 1504
spec 11264 51 11265
refl 11258
law 11267
subst 11261 11257 11249 11266 11268
+ 10914 1
+ 5 11262
= 11270 11271
spec 22 10909 9725
spec 11272 51 11273
subst 11248 11258 11250 11269 11274
subst 11248 11250 10911 11256 11275
s 10910
= 1 11247
+ 10910 0
s 11279
+ 10914 0
s 11281
= 11282 193
add0 10910
law 11284
refl 11280
law 11286
subst 11283 11279 10910 11285 11287
addS 10910 0
law 11289
subst 11248 11280 11277 11288 11290
refl 11246
law 11292
subst 11278 11246 11277 11291 11293
= 781 193
= 683 1
* 1585 1
* 9924 5
= 11298 1
+ 55 425
+ 223 10636
= 11301 1
+ 1 425
+ 5 10636
= 11304 8
spec 10812 1 10813
refl 11303
law 11307
subst 11305 425 10909 11306 11308
+ 1 10636
= 11301 11310
refl 11300
law 11312
subst 11311 55 1 10342 11313
subst 11302 11303 10910 11309 11314
* 9924 1
+ 55 10283
= 11316 11317
spec 9947 112 9948
spec 11318 1 11319
subst 11299 11300 10910 11315 11320
= 683 64
refl 364
law 11323
subst 11322 255 1585 1620 11324
subst 11296 11297 10910 11321 11325
refl 572
law 11327
subst 11295 364 10910 11326 11328
subst 11245 11277 11246 11294 11329
subst 11245 11246 10911 11276 11330
refl 574
law 11332
subst 11244 572 10911 11331 11333
subst 10908 11237 10912 11242 11334
subst 10908 10912 10840 11236 11335
refl 575
law 11337
subst 10907 574 10840 11336 11338
subst 10411 10841 10424 10906 11339
subst 10411 10424 579 10836 11340
gen 11341
gen 11342
gen 11343
gen 11344
mp 584 10406 11345
intro 11346
imp 553 9142
all 11348
imp 11349 89
all 11350
imp 11351 89
imp 204 11352
all 11353
spec 11353 1 1504
spec 92 1 1504
mp 92 11355 11356
intro 11357
imp 363 9142
all 11359
imp 11360 89
all 11361
imp 11362 89
imp 509 11363
imp 11353 11364
all 11365
= 7 0
imp 11367 89
all 11368
imp 11369 89
imp 11370 562
all 11371
imp 11372 89
all 11373
imp 11374 89
imp 97 11375
ind 11353
* 6 112
s 11378
* 11379 1
* 379 0
s 11381
= 11380 11382
imp 11383 89
all 11384
imp 11385 89
imp 11370 11386
all 11387
spec 11373 0 1504
spec 181 1 1504
imp 97 186
imp 7669 11391
imp 108 7709
imp 1533 11393
all 11394
spec 125 193 1504
spec 11395 0 11396
spec 11392 1 11397
mp 11370 11398 1504
mp 97 11399 2286
mp 180 11390 11400
intro 11401
dne 11402
intro 11403
gen 11404
mp 11388 11389 11405
intro 11406
intro 11407
mp 11376 11377 11408
spec 8346 5 8347
mp 102 11410 8349
mp 509 11411 1504
mp 204 1504 11412
= 7 676
imp 11414 89
all 11415
imp 11416 89
* 7811 17
s 11418
= 9152 11419
imp 11420 89
all 11421
imp 11422 89
imp 11417 11423
all 11424
imp 11425 89
all 11426
imp 11427 89
* 514 5
= 11429 9358
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
all 11434
= 113 112
imp 11436 89
all 11437
imp 11438 89
* 629 5
= 11440 9369
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 9135 11447
imp 1667 11448
imp 7809 11449
imp 7802 11450
imp 7338 7859
imp 220 11452
all 11453
* 800 5
s 9394
= 11455 11456
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
imp 509 11463
imp 7940 11464
imp 11454 11465
imp 7855 11466
all 11467
= 216 634
imp 11469 89
all 11470
imp 11471 89
= 59 805
imp 11473 89
all 11474
imp 11475 89
imp 494 11476
imp 220 11477
all 11478
* 833 5
* 5446 1
s 11481
= 11480 11482
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
all 11487
imp 11488 89
imp 509 11489
imp 505 11490
imp 11479 11491
imp 11472 11492
all 11493
all 11494
spec 530 112 1504
spec 11495 17 11496
spec 11468 17 11497
spec 11451 5 11498
mp 490 11499 1504
mp 501 11500 1504
spec 92 17 1504
mp 11439 11501 11502
mp 855 11503 1504
= 7 678
imp 11505 89
all 11506
imp 11507 89
* 9487 17
s 11509
= 9519 11510
imp 11511 89
all 11512
imp 11513 89
imp 11508 11514
all 11515
imp 11516 89
all 11517
imp 11518 89
= 7 1159
imp 11520 89
all 11521
imp 11522 89
* 8096 1
* 8127 17
s 11525
= 11524 11526
imp 11527 89
all 11528
imp 11529 89
imp 11523 11530
all 11531
imp 11532 89
all 11533
imp 11534 89
* 127 11510
+ 11536 17
* 9487 11537
s 11538
= 9519 11539
imp 11540 89
all 11541
imp 11542 89
imp 11508 11543
all 11544
* 17 9358
+ 11546 1
spec 11533 11547 1504
* 833 1
= 11549 5
imp 11550 89
all 11551
imp 11552 89
s 9596
* 9201 11554
* 112 11554
+ 11556 5
* 7811 11557
s 11558
= 1 11539
* 9487 1
s 11561
* 127 11562
+ 11563 1
* 9487 11564
s 11565
* 9489 11562
= 11566 11567
* 8127 1
s 11569
* 5 11570
+ 11571 1
* 8127 11572
s 11573
* 8127 5
s 11575
* 11576 11570
= 11574 11577
all 11578
spec 541 7811 1504
spec 11579 112 11580
spec 11568 5 11581
refl 11559
law 11583
subst 11560 11559 11555 11582 11584
imp 3219 89
* 9489 11510
= 9519 11587
imp 11588 89
all 11589
imp 11590 89
* 8127 268
s 11592
= 11549 11593
imp 11594 89
all 11595
imp 11596 89
* 11593 5
= 11549 11598
imp 11599 89
all 11600
imp 11601 89
imp 11597 11602
= 9439 17
imp 11604 89
all 11605
imp 11606 89
= 9439 69
imp 11608 89
all 11609
imp 11610 89
imp 11607 11611
all 11612
* 193 627
s 11614
spec 436 11615 1504
spec 11613 9201 11616
spec 11603 11554 11617
= 7 268
imp 11619 89
all 11620
imp 11621 89
= 11524 11593
imp 11623 89
all 11624
imp 11625 89
imp 9516 11626
spec 11627 1 1504
spec 209 127 9087
spec 439 1 1504
spec 438 127 11630
mp 11508 11631 1504
mp 7185 11629 11632
mp 11586 11633 1504
mp 11622 11628 11634
mp 9523 11618 11635
mp 11591 1504 11636
intro 11637
* 8127 112
s 11639
* 11593 11640
= 11524 11641
imp 11642 89
all 11643
imp 11644 89
subst 2156 1 127 1504 2160
* 1159 805
s 11647
* 11648 1
= 11649 5
imp 11650 89
all 11651
imp 11652 89
* 11554 9201
= 1 11587
* 9489 1
* 1 9489
= 11656 11657
spec 66 9201 1504
spec 11658 11554 11659
refl 11555
law 11661
subst 11655 11555 11654 11660 11662
* 5397 1
= 11664 11510
imp 11665 89
all 11666
imp 11667 89
= 11649 11640
imp 11669 89
all 11670
imp 11671 89
* 11640 5
= 11649 11673
imp 11674 89
all 11675
imp 11676 89
imp 11672 11677
* 873 838
s 11679
* 11680 1
= 11681 17
imp 11682 89
all 11683
imp 11684 89
= 11681 69
imp 11686 89
all 11687
imp 11688 89
imp 11685 11689
all 11690
spec 436 5345 1504
spec 11691 11554 11692
spec 11678 9201 11693
* 5345 17
= 11695 11554
spec 11666 17 1504
mp 11696 11697 1504
intro 11698
mp 11668 11694 11699
subst 11653 11654 11555 11663 11700
subst 11645 127 1 11646 11701
mp 11591 1504 11702
intro 11703
mp 11586 11638 11704
intro 11705
dne 11706
subst 11553 11555 11559 11585 11707
intro 11708
gen 11709
mp 11545 11548 11710
intro 11711
mp 11535 1504 11712
intro 11713
gen 11714
mp 11432 1504 11715
intro 11716
dne 11717
mp 11519 1504 11718
intro 11719
gen 11720
mp 11435 11504 11721
intro 11722
dne 11723
mp 11428 1504 11724
intro 11725
gen 11726
mp 11351 11413 11727
intro 11728
dne 11729
intro 11730
intro 11731
gen 11732
mp 11366 11409 11733
mp 11354 11358 11734
intro 11735
intro 11736
gen 11737
gen 11738
mp 571 11347 11739
intro 11740
s 148
* 17 11742
+ 11743 5
* 112 11744
s 11745
= 11746 1
* 17 17
* 5 11748
* 1 11749
* 1 17
+ 11751 10436
+ 11750 11752
+ 51 11753
s 479
* 11755 11742
= 1 11756
= 11756 1
+ 51 10436
+ 51 11751
* 11759 11760
+ 51 10414
+ 51 10412
* 11762 11763
= 11764 1
+ 11750 10436
+ 11760 11766
* 5 10417
+ 11768 10414
+ 11763 11769
= 11770 1
+ 11751 11766
+ 51 11772
+ 10412 11769
+ 51 11774
= 11775 216
+ 11768 1
+ 10412 11777
+ 10412 1
+ 11768 11779
= 11778 11780
+ 10437 8
+ 10437 1
+ 5 11783
= 11782 11784
all 11785
spec 34 11751 1504
spec 11786 11750 11787
spec 11781 10436 11788
refl 11773
law 11790
subst 11776 11772 11753 11789 11791
+ 11763 1
+ 51 11779
= 11793 11794
+ 9943 1
= 11796 11252
all 11797
spec 23 51 1504
spec 11798 11751 11799
spec 11795 11766 11800
subst 11771 11773 11754 11792 11801
* 51 11760
* 10436 11760
+ 11803 11804
* 51 11763
* 10414 11763
+ 11806 11807
= 11808 1
+ 11760 11804
+ 11763 11807
= 11811 11793
= 11807 1
+ 10436 11750
+ 10414 1
+ 1 10414
= 11815 11816
spec 15 10436 1504
spec 11817 11750 11818
* 10436 11751
+ 10733 11820
* 10414 51
* 10414 10412
+ 11822 11823
= 11824 1
+ 10436 11820
+ 10414 11823
= 11827 11815
= 11823 1
* 1 11748
* 5 11830
* 5 10416
* 17 11832
= 11833 1
* 64 11748
spec 10742 11748 10743
* 59 11748
* 69 10416
* 1 10416
= 11838 11839
= 70 11751
spec 66 5 1504
spec 11841 1 11842
refl 11837
law 11844
subst 11840 59 64 11843 11845
= 1 11838
* 148 1
* 112 59
= 11848 11849
all 11850
spec 86 5 1504
spec 11851 1 11852
spec 84 11748 11853
subst 11847 11837 11831 11854 11845
subst 11834 11837 11835 11846 11855
subst 11834 11835 11750 11836 11856
* 17 11751
* 5 11858
* 112 10412
* 17 11860
= 11861 70
= 11860 1
* 11751 17
* 10412 1
* 5 425
= 11865 11866
spec 85 17 10280
spec 11867 17 11868
* 70 17
* 148 112
= 11871 10909
= 425 10909
spec 66 17 1504
spec 11873 1 11874
refl 11870
law 11876
subst 11872 70 11751 11875 11877
= 1 11871
spec 10672 1 10673
spec 11850 17 11880
subst 11879 11870 11858 11881 11877
subst 11863 11870 11864 11878 11882
subst 11863 11864 11830 11869 11883
refl 11859
law 11885
subst 11862 11858 11830 11884 11886
* 17 425
= 10760 11888
spec 11851 17 11852
spec 11889 11751 11890
subst 11829 11859 11831 11887 11891
subst 11829 11831 11750 11857 11892
refl 11826
law 11894
subst 11828 11820 11750 11893 11895
+ 1 11823
= 11824 11897
spec 53 10436 1504
refl 11821
law 11900
subst 11898 10733 10436 11899 11901
subst 11825 11826 11814 11896 11902
* 10414 216
+ 11822 10760
= 11904 11905
* 10439 8
* 10439 5
+ 11908 10666
= 11907 11909
all 11910
spec 74 10436 1504
spec 11911 51 11912
spec 11906 11751 11913
subst 11813 11821 11814 11903 11914
subst 11813 11814 11766 11819 11915
refl 11810
law 11917
subst 11812 11804 11766 11916 11918
+ 1 11807
= 11808 11920
= 11806 1
* 51 51
* 51 11751
+ 11923 11924
* 51 10412
+ 11923 11926
= 11927 1
+ 51 11924
+ 51 11926
= 11930 216
spec 56 11751 1504
refl 11929
law 11933
subst 11931 11924 11751 11932 11934
+ 1 11926
= 11927 11936
spec 56 51 1504
refl 11925
law 11939
subst 11937 11923 51 11938 11940
subst 11928 11929 11760 11935 11941
* 51 216
+ 11923 55
= 11943 11944
spec 11221 51 11222
spec 11945 11751 11946
subst 11922 11925 11760 11942 11947
refl 11805
law 11949
subst 11921 11803 11760 11948 11950
subst 11809 11810 11767 11919 11951
* 11762 1
+ 55 10760
= 11953 11954
spec 9947 10436 9948
spec 11955 11760 11956
subst 11765 11805 11767 11952 11957
subst 11765 11767 11754 11802 11958
* 11759 532
* 11762 11742
= 11961 11953
= 11742 1
+ 11751 51
+ 1 10412
= 11779 11965
spec 15 11751 1504
spec 11966 51 11967
s 11751
+ 10412 51
= 1 11970
= 11970 1
+ 11751 0
s 11973
+ 10412 0
s 11975
= 11976 193
add0 11751
law 11978
refl 11974
law 11980
subst 11977 11973 11751 11979 11981
addS 11751 0
law 11983
subst 11972 11974 11969 11982 11984
refl 11964
law 11986
subst 11971 11964 11969 11985 11987
= 11742 193
refl 532
law 11990
subst 11989 70 11751 11875 11991
subst 11963 11969 11964 11988 11992
subst 11963 11964 11760 11968 11993
refl 11960
law 11995
subst 11962 532 11760 11994 11996
* 1 11742
= 11756 11998
= 11755 1
+ 10436 51
spec 11817 51 11818
s 10436
+ 10414 51
= 1 12004
= 12004 1
+ 10436 0
s 12007
+ 10414 0
s 12009
= 12010 193
add0 10436
law 12012
refl 12008
law 12014
subst 12011 12007 10436 12013 12015
addS 10436 0
law 12017
subst 12006 12008 12003 12016 12018
refl 12001
law 12020
subst 12005 12001 12003 12019 12021
= 11755 193
spec 11873 5 11874
refl 537
law 12025
subst 12023 69 10436 12024 12026
subst 12000 12003 12001 12022 12027
subst 12000 12001 11759 12002 12028
refl 538
law 12030
subst 11999 537 11759 12029 12031
subst 11758 11960 11761 11997 12032
subst 11758 11761 11754 11959 12033
subst 11757 538 11754 12034 12031
+ 11753 51
+ 10412 10414
+ 11768 12037
+ 12038 51
= 12039 1
+ 51 11752
+ 11750 12041
+ 11768 216
+ 51 11777
= 12043 12044
* 17 10442
+ 12046 8
+ 12046 1
+ 5 12048
= 12047 12049
all 12050
spec 34 11750 1504
spec 12051 51 12052
spec 12045 11752 12053
+ 11752 51
+ 11750 12055
+ 12037 51
+ 11768 12057
= 12058 11777
= 12057 1
+ 11751 11759
+ 10412 216
= 12062 11794
spec 11786 51 11787
spec 12063 10436 12064
+ 11751 12001
+ 10412 12004
= 12067 11779
refl 12066
law 12069
subst 12068 12001 11759 12002 12070
+ 12037 1
+ 10412 11815
= 12072 12073
+ 10437 5
+ 12075 1
= 12076 11782
all 12077
spec 23 11751 1504
spec 12078 10436 12079
spec 12074 51 12080
subst 12060 12066 12061 12071 12081
subst 12060 12061 12041 12065 12082
refl 12056
law 12084
subst 12059 12055 12041 12083 12085
+ 12038 1
+ 11768 12072
= 12087 12088
+ 12046 5
+ 12090 1
= 12091 12047
all 12092
spec 23 11750 1504
spec 12093 11752 12094
spec 12089 51 12095
subst 12040 12056 12042 12086 12096
subst 12040 12042 11754 12054 12097
s 11753
= 1 12039
+ 11753 0
s 12101
+ 12038 0
s 12103
= 12104 193
add0 11753
law 12106
refl 12102
law 12108
subst 12105 12101 11753 12107 12109
addS 11753 0
law 12111
subst 12040 12102 12099 12110 12112
refl 12036
law 12114
subst 12100 12036 12099 12113 12115
= 11746 193
= 11745 1
* 1 10436
+ 12119 5
+ 1 12120
* 17 12121
* 5 10414
+ 12123 17
+ 5 12124
* 112 12125
= 12126 1
* 17 12120
+ 70 12128
* 112 12124
+ 148 12130
= 12131 1
+ 11751 12128
+ 10412 12130
= 12134 11779
= 12130 1
* 17 12119
+ 12137 69
* 112 12123
+ 12139 479
= 12140 1
+ 11750 69
+ 11768 479
= 12143 11777
refl 12142
law 12145
subst 12144 69 10436 12024 12146
+ 1 479
= 12140 12148
= 12139 1
* 17 10436
* 1 12151
* 5 11109
= 12153 59
= 11109 1
* 10436 17
spec 11889 17 11890
* 69 17
= 11115 10909
refl 12158
law 12160
subst 12159 69 10436 12024 12161
= 1 11115
* 479 1
* 112 70
= 12164 12165
spec 10672 5 10673
spec 12166 17 12167
subst 12163 12158 12151 12168 12161
subst 12155 12158 12156 12162 12169
subst 12155 12156 11749 12157 12170
refl 12152
law 12172
subst 12154 12151 11749 12171 12173
* 11751 10436
spec 11867 10436 11868
* 70 10436
* 148 10414
= 12178 10415
refl 12177
law 12180
subst 12179 70 11751 11875 12181
= 1 12178
spec 11850 10436 11880
subst 12183 12177 12137 12184 12181
subst 12150 12177 12175 12182 12185
subst 12150 12175 12152 12176 12186
subst 12150 12152 11750 12174 12187
refl 12138
law 12189
subst 12149 12137 11750 12188 12190
subst 12141 12142 11766 12147 12191
+ 12123 1
* 112 12193
+ 12139 425
= 12194 12195
spec 10639 12119 10640
spec 12196 5 12197
subst 12136 12138 11766 12192 12198
refl 12133
law 12200
subst 12135 12128 11766 12199 12201
+ 1 12130
= 12131 12203
refl 12129
law 12205
subst 12204 70 11751 11875 12206
subst 12132 12133 11772 12202 12207
spec 10639 1 10640
spec 9791 12120 12209
subst 12127 12129 11772 12208 12210
subst 12127 11772 11753 11789 12211
= 11745 425
= 11744 1
+ 12120 1
+ 12124 5
= 12216 1
+ 12119 13
+ 12123 8
+ 5 12193
= 12219 12220
* 17 10439
+ 12222 8
+ 12222 1
+ 5 12224
= 12223 12225
all 12226
spec 34 12119 1504
spec 12227 1 12228
spec 12221 5 12229
+ 12119 8
+ 12123 18
= 12232 12193
refl 12231
law 12234
subst 12233 8 13 9989 12235
+ 12124 1
+ 12123 25
= 12237 12238
+ 12222 5
+ 12240 1
= 12241 12223
all 12242
spec 23 12119 1504
spec 12243 5 12244
spec 12239 1 12245
subst 12217 12231 12218 12236 12246
subst 12217 12218 12121 12230 12247
= 11744 13
= 11743 1
* 5 11760
* 17 11763
= 12252 1
+ 5 12119
spec 9113 12119 9114
* 5 11751
+ 9775 12256
* 17 10412
+ 9778 12258
= 12259 1
+ 5 12256
+ 17 12258
= 12262 25
= 12258 1
* 64 17
spec 10742 17 10743
* 59 17
* 69 112
= 12268 10909
refl 12267
law 12270
subst 12269 59 64 11843 12271
= 1 12268
spec 84 17 11853
subst 12273 12267 12256 12274 12271
subst 12264 12267 12265 12272 12275
subst 12264 12265 12119 12266 12276
refl 12261
law 12278
subst 12263 12256 12119 12277 12279
+ 1 12258
= 12259 12281
refl 12257
law 12283
subst 12282 9775 5 9801 12284
subst 12260 12261 12254 12280 12285
spec 9808 11751 9809
subst 12253 12257 12254 12286 12287
subst 12253 12254 12120 12255 12288
= 11743 70
refl 533
law 12291
subst 12290 532 11760 11994 12292
subst 12250 12251 12120 12289 12293
refl 534
law 12295
subst 12249 533 12120 12294 12296
subst 12214 12215 12121 12248 12297
refl 535
law 12299
subst 12213 534 12121 12298 12300
subst 12118 12122 11753 12212 12301
refl 536
law 12303
subst 12117 535 11753 12302 12304
subst 11747 12099 12036 12116 12305
subst 11747 12036 11754 12098 12306
subst 11747 11754 538 12035 12307
gen 12308
gen 12309
gen 12310
mp 542 11741 12311
intro 12312
* 3871 5
* 5345 1
s 12315
= 12314 12316
imp 12317 89
all 12318
imp 12319 89
imp 12320 89
all 12321
imp 12322 89
= 58 268
imp 12324 89
all 12325
spec 7808 193 1504
spec 335 1 1504
mp 335 12327 12328
= 113 127
imp 12330 89
all 12331
imp 12332 89
imp 750 186
imp 7631 12334
spec 11395 17 11396
spec 12335 112 12336
+ 193 5
= 12338 17
spec 551 5 1504
+ 6 17
= 12341 1
+ 51 13
+ 168 5
= 1 12344
= 12344 1
+ 51 17
+ 12347 5
= 12348 1
+ 51 18
= 12350 216
refl 11252
law 12352
subst 12351 8 13 9989 12353
+ 12347 1
+ 51 25
= 12355 12356
spec 11798 5 11799
spec 12357 1 12358
subst 12349 11252 12343 12354 12359
= 12344 13
= 168 1
+ 5 51
spec 9113 51 9114
+ 17 51
= 1 12365
= 12365 1
+ 5 0
s 12368
+ 17 0
s 12370
= 12371 193
add0 5
law 12373
refl 12369
law 12375
subst 12372 12368 5 12374 12376
addS 5 0
law 12378
subst 12367 12369 6 12377 12379
refl 12363
law 12381
subst 12366 12363 6 12380 12382
subst 12362 12363 9943 12364 12383
refl 7
law 12385
subst 12361 6 9943 12384 12386
subst 12346 11796 12343 12360 12387
subst 12345 7 12343 12388 12386
+ 216 5
spec 11798 1 11799
spec 11797 5 12391
= 12341 42
= 6 1
+ 1 51
spec 15 1 1504
spec 14 51 12396
= 1 12363
= 12363 1
+ 1 0
s 12400
= 12369 193
add0 1
law 12403
refl 12401
law 12405
subst 12402 12400 1 12404 12406
addS 1 0
law 12408
subst 12399 12401 193 12407 12409
refl 12395
law 12411
subst 12398 12395 193 12410 12412
subst 12394 12395 216 12397 12413
refl 12338
law 12415
subst 12393 193 216 12414 12416
subst 12342 12390 12343 12392 12417
subst 12342 12343 7 12389 12418
subst 12342 7 17 1504 12419
mp 12339 12340 12420
intro 12421
mp 553 12337 12422
mp 12333 12423 1504
mp 9135 12329 12424
* 3954 5
s 11664
= 12426 12427
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
* 3871 1
* 3870 3870
* 3870 12436
s 12437
= 12435 12438
imp 12439 89
all 12440
= 216 3870
imp 12442 89
all 12443
imp 12444 89
spec 477 510 1504
= 216 683
imp 12447 89
all 12448
imp 12449 89
imp 220 12450
imp 9306 12451
spec 423 168 1504
spec 12452 268 12453
mp 9302 12454 9337
mp 7855 12455 1504
mp 12445 12446 12456
* 4009 5
s 11649
= 12458 12459
imp 12460 89
all 12461
imp 12462 89
imp 12463 89
all 12464
imp 12465 89
* 676 17
* 676 3953
* 12467 12468
+ 12469 5
* 3954 12470
= 12471 12427
imp 12472 89
all 12473
imp 12474 89
* 255 3870
* 1972 12476
+ 12477 1
spec 12464 12478 1504
* 3871 12478
* 5345 12477
s 12481
= 12480 12482
spec 12473 12477 1504
= 12471 1
* 3871 12477
+ 12486 12435
* 3954 12469
+ 12488 12426
= 12489 1
+ 12486 12438
* 3953 3953
* 3953 12492
s 12493
+ 12488 12494
= 12495 1
* 628 12477
s 12497
+ 12486 12498
* 5941 12469
s 12500
+ 12488 12501
= 12502 1
+ 3871 628
* 12504 12477
s 12505
+ 3954 5941
* 12507 12469
s 12508
* 1 12469
s 12510
= 12509 12511
= 1 5397
= 5397 1
+ 255 168
* 12515 627
s 12516
+ 676 255
* 12518 634
s 12519
= 12520 1
+ 3870 628
s 12522
= 1 12507
+ 3954 1
+ 3953 1
s 12526
= 12525 12527
spec 11 3870 1504
spec 12528 628 12529
refl 12504
law 12531
subst 12524 12504 12523 12530 12532
= 12520 193
* 12518 1
+ 686 364
= 12535 12536
+ 678 5
* 12538 1
+ 8558 59
= 12539 12540
all 12541
spec 80 255 1504
spec 12542 168 12543
spec 12537 627 12544
refl 12517
law 12546
subst 12534 12516 12522 12545 12547
subst 12521 12523 12504 12533 12548
* 1 634
s 12550
= 5397 12551
+ 255 17
s 12553
= 1 12518
addS 255 17
law 12556
refl 12515
law 12558
subst 12555 12515 12554 12557 12559
+ 676 112
= 1 12561
refl 12553
law 12563
subst 12562 12553 127 1504 12564
subst 2032 127 12553 12565 2034
subst 9955 12554 12515 12560 12566
refl 5345
law 12568
subst 12552 676 12515 12567 12569
subst 12514 12517 12504 12549 12570
subst 12513 5345 12504 12571 12569
refl 12506
law 12573
subst 12512 12504 5345 12572 12574
+ 12486 12497
s 12576
+ 12488 12500
s 12578
= 12579 193
= 1 12508
* 12507 1
* 3954 1
* 5941 1
+ 12583 12584
= 12582 12585
+ 4009 5
* 12587 1
* 4009 1
+ 12589 59
= 12588 12590
all 12591
spec 80 3871 1504
spec 12592 628 12593
spec 12586 12477 12594
refl 12505
law 12596
subst 12581 12505 12576 12595 12597
refl 12577
law 12599
subst 12580 12576 12505 12598 12600
addS 12486 12497
law 12602
subst 12503 12577 12506 12601 12603
subst 12503 12506 12482 12575 12604
+ 12488 193
= 12495 12606
= 1 12500
= 12500 1
* 168 1972
* 627 12476
* 12610 12611
* 634 12468
* 1 12613
= 12614 12493
* 255 12467
= 1 12616
= 12616 1
* 168 5
* 255 12619
* 255 17
* 676 12621
= 12622 686
refl 12620
law 12624
subst 12623 12619 627 1504 12625
+ 12123 10412
+ 10436 12627
+ 5 12628
= 1 12622
= 12622 1
+ 5 10436
* 1585 12632
* 9924 10419
= 12634 1
+ 12632 12627
+ 10419 1
+ 17 11815
= 12637 12638
spec 9682 10436 9683
spec 12639 12627 12640
* 51 12632
* 112 12632
+ 12642 12643
* 51 10419
* 127 10419
+ 12645 12646
= 12647 1
+ 12632 12643
+ 10419 12646
= 12650 12637
= 12646 1
+ 10412 12123
+ 1 10437
= 11783 12654
spec 15 10412 1504
spec 12655 12123 12656
* 112 10436
+ 148 12658
* 127 10414
+ 146 12660
= 12661 1
+ 10412 12658
+ 10437 12660
= 12664 11783
= 12660 1
* 5 479
* 17 10407
= 12668 70
refl 12667
law 12670
subst 12669 479 10414 10814 12671
* 10412 17
* 10437 1
* 17 10283
= 12674 12675
spec 11851 112 11852
spec 12676 17 12677
* 148 17
* 146 112
= 12680 10909
refl 12679
law 12682
subst 12681 148 10412 11150 12683
= 1 12680
* 146 1
* 127 70
= 12686 12687
spec 11125 5 11126
spec 12688 17 12689
subst 12685 12679 12658 12690 12683
subst 12666 12679 12673 12684 12691
subst 12666 12673 12667 12678 12692
subst 12666 12667 12123 12672 12693
refl 12663
law 12695
subst 12665 12658 12123 12694 12696
+ 1 12660
= 12661 12698
refl 12659
law 12700
subst 12699 148 10412 11150 12701
subst 12662 12663 12653 12697 12702
* 127 25
+ 146 10283
= 12704 12705
* 268 8
+ 10285 9940
= 12707 12708
all 12709
spec 74 112 1504
spec 12710 5 12711
spec 12706 10436 12712
subst 12652 12659 12653 12703 12713
subst 12652 12653 12627 12657 12714
refl 12649
law 12716
subst 12651 12643 12627 12715 12717
+ 1 12646
= 12647 12719
= 12645 1
* 51 10436
+ 223 12722
+ 4639 11196
= 12724 1
+ 5 12722
+ 17 11196
= 12727 25
spec 56 10436 1504
refl 12726
law 12730
subst 12728 12722 10436 12729 12731
+ 1 11196
= 12724 12733
refl 12723
law 12735
subst 12734 223 5 11210 12736
subst 12725 12726 12632 12732 12737
spec 11217 10436 11223
subst 12721 12723 12632 12738 12739
refl 12644
law 12741
subst 12720 12642 12632 12740 12742
subst 12648 12649 12636 12718 12743
spec 11318 12632 11319
subst 12635 12644 12636 12744 12745
subst 12635 12636 12629 12641 12746
* 1585 12619
* 9924 12621
= 12749 11316
= 12621 1
* 12347 5
* 1585 17
= 12753 1
+ 223 69
+ 4639 479
= 12756 1
+ 5 69
+ 17 479
= 12759 25
refl 12758
law 12761
subst 12760 69 10436 12024 12762
= 12756 12148
refl 12755
law 12765
subst 12764 223 5 11210 12766
subst 12757 12758 12632 12763 12767
= 11297 11300
spec 9947 17 9948
spec 12769 5 12770
subst 12754 12755 12632 12768 12771
= 12621 11751
= 255 1
spec 7453 51 7454
= 1 1588
= 1588 1
= 1597 193
add0 17
law 12779
refl 12371
law 12781
subst 12778 12370 17 12780 12782
addS 17 0
law 12784
subst 12777 12371 168 12783 12785
refl 12365
law 12787
subst 12776 12365 168 12786 12788
subst 12774 12365 12347 12775 12789
refl 12619
law 12791
subst 12773 168 12347 12790 12792
subst 12751 12752 12632 12772 12793
refl 12748
law 12795
subst 12750 12619 12632 12794 12796
* 1 12621
= 12622 12798
subst 12799 255 1585 1620 12625
subst 12631 12748 12633 12797 12800
subst 12631 12633 12629 12747 12801
subst 12630 12620 12629 12802 12625
+ 5 10412
* 12347 12804
+ 17 10437
* 1585 12806
= 12807 1
+ 10436 12123
+ 12804 12809
+ 10414 12222
+ 12806 12811
= 12812 1
+ 10412 12809
+ 5 12814
+ 10437 12811
+ 17 12816
= 12817 25
= 12816 1
+ 10436 12653
+ 10437 12222
+ 10414 12821
= 12822 11815
refl 12820
law 12824
subst 12823 12653 12627 12657 12825
+ 10437 11815
+ 10414 11783
= 12827 12828
+ 10552 8
+ 10552 1
+ 5 12831
= 12830 12832
all 12833
spec 34 10412 1504
spec 12834 10436 12835
spec 12829 12123 12836
subst 12819 12820 12628 12826 12837
refl 12815
law 12839
subst 12818 12814 12628 12838 12840
+ 12806 1
+ 17 11783
= 12842 12843
spec 9682 10412 9683
spec 12844 12809 12845
subst 12813 12815 12629 12841 12846
* 51 12804
* 17 12804
+ 12848 12849
* 51 12806
* 112 12806
+ 12851 12852
= 12853 1
+ 12804 12849
+ 12806 12852
= 12856 12842
= 12852 1
+ 69 12258
* 112 10437
+ 479 12860
= 12861 1
+ 10436 12258
+ 10414 12860
= 12864 11815
= 12860 1
* 10436 112
spec 11889 112 11890
* 479 127
= 12869 10275
refl 12268
law 12871
subst 12870 69 10436 12024 12872
= 1 12869
spec 12166 112 12167
subst 12874 12268 12258 12875 12872
subst 12866 12268 12867 12873 12876
subst 12866 12867 12123 12868 12877
refl 12863
law 12879
subst 12865 12258 12123 12878 12880
+ 1 12860
= 12861 12882
refl 12859
law 12884
subst 12883 69 10436 12024 12885
subst 12862 12863 12809 12881 12886
* 112 25
+ 479 425
= 12888 12889
spec 10639 5 10640
spec 12890 10412 12891
subst 12858 12859 12809 12887 12892
refl 12855
law 12894
subst 12857 12849 12809 12893 12895
+ 1 12852
= 12853 12897
= 12851 1
+ 223 11926
* 51 10437
+ 4639 12901
= 12902 1
+ 5 11926
+ 17 12901
= 12905 25
spec 56 10412 1504
refl 12904
law 12908
subst 12906 11926 10412 12907 12909
+ 1 12901
= 12902 12911
refl 12900
law 12913
subst 12912 223 5 11210 12914
subst 12903 12904 12804 12910 12915
spec 11217 10412 11223
subst 12899 12900 12804 12916 12917
refl 12850
law 12919
subst 12898 12848 12804 12918 12920
subst 12854 12855 12810 12896 12921
spec 12769 12804 12770
subst 12808 12850 12810 12922 12923
subst 12808 12810 12629 12847 12924
* 12347 1972
* 1585 12467
= 12927 11297
= 12467 1
* 1585 5
* 9924 17
= 12931 1
+ 223 148
+ 4639 146
= 12934 1
+ 5 148
+ 17 146
= 12937 25
refl 12936
law 12939
subst 12938 148 10412 11150 12940
+ 1 146
= 12934 12942
refl 12933
law 12944
subst 12943 223 5 11210 12945
subst 12935 12936 12804 12941 12946
spec 11318 5 11319
subst 12932 12933 12804 12947 12948
= 12467 11751
refl 1972
law 12951
subst 12950 255 1585 1620 12952
subst 12929 12930 12804 12949 12953
refl 12926
law 12955
subst 12928 1972 12804 12954 12956
* 1 12467
= 12616 12958
refl 12610
law 12960
subst 12959 168 12347 12790 12961
subst 12618 12926 12805 12957 12962
subst 12618 12805 12629 12925 12963
subst 12618 12629 12620 12803 12964
subst 12618 12620 3870 12626 12965
subst 12617 12610 3870 12966 12961
* 3953 1
= 12968 12493
= 1 12613
= 12613 1
* 627 255
* 12972 3870
* 634 676
* 12974 3953
* 1 3953
= 12975 12976
* 634 1
= 12978 12550
spec 66 627 1504
spec 12979 255 12980
refl 12973
law 12982
subst 12977 12972 3870 12981 12983
= 1 12975
* 12974 1
* 634 686
= 12986 12987
* 805 5
* 12989 1
* 805 59
= 12990 12991
all 12992
spec 86 627 1504
spec 12993 255 12994
spec 12988 3870 12995
subst 12985 12973 12611 12996 12983
subst 12971 12973 12436 12984 12997
refl 12611
law 12999
subst 12970 12611 12436 12998 13000
refl 12437
law 13002
subst 12969 12436 12611 13001 13003
subst 12615 3870 12610 12967 13004
* 12467 1
* 5941 13006
* 12616 12978
= 13007 13008
* 5960 59
* 805 1
* 683 13011
= 13010 13012
all 13013
* 3649 59
* 921 70
= 13015 13016
all 13017
all 13018
spec 485 168 1504
spec 13019 627 13020
spec 13014 1972 13021
spec 13009 12476 13022
subst 12609 12612 12437 13005 13023
refl 12497
law 13025
subst 12608 12497 12437 13024 13026
refl 12491
law 13028
subst 12607 12437 12497 13027 13029
subst 12496 12499 12482 12605 13030
+ 12488 1
= 12489 13032
refl 12487
law 13034
subst 13033 12435 12438 1504 13035
subst 12490 12491 12482 13031 13036
+ 12469 1
* 3954 13038
+ 12488 12583
= 13039 13040
* 4009 8
+ 12458 12589
= 13042 13043
all 13044
spec 74 3871 1504
spec 13045 12477 13046
spec 13041 1 13047
subst 12485 12487 12482 13037 13048
mp 12483 12484 13049
intro 13050
mp 12475 12479 13051
intro 13052
mp 12466 1504 13053
intro 13054
gen 13055
mp 12441 12457 13056
intro 13057
dne 13058
mp 12434 1504 13059
intro 13060
gen 13061
mp 12326 12425 13062
intro 13063
dne 13064
mp 12323 1504 13065
intro 13066
gen 13067
mp 508 1504 13068
intro 13069
dne 13070
intro 13071
intro 13072
intro 13073
intro 13074
gen 13075
gen 13076
gen 13077
gen 13078
mp 531 12313 13079
intro 13080
* 10407 69
= 13082 1
* 112 83
* 112 69
* 127 13085
= 13086 1
* 112 10741
* 146 148
= 1 13089
spec 12688 70 12689
refl 481
law 13092
subst 13090 481 13088 13091 13093
= 13086 10283
= 13085 1
* 17 148
= 1 13097
= 13097 1
= 13097 70
refl 10741
law 13101
subst 13100 70 11751 11875 13102
subst 13099 12256 12119 12277 13103
subst 13098 10741 12119 13104 13102
* 17 64
= 12658 1
* 1 69
= 12667 59
refl 13108
law 13110
subst 13109 69 10436 12024 13111
* 11751 5
spec 11867 5 11868
* 70 5
= 12679 11751
refl 13115
law 13117
subst 13116 70 11751 11875 13118
= 1 12679
spec 11850 5 11880
subst 13120 13115 13106 13121 13118
subst 13107 13115 13113 13119 13122
subst 13107 13113 13108 13114 13123
subst 13107 13108 12119 13112 13124
= 13085 425
refl 83
law 13127
subst 13126 59 64 11843 13128
subst 13096 13106 12119 13125 13129
subst 13096 12119 10741 13105 13130
refl 13084
law 13132
subst 13095 83 10741 13131 13133
subst 13087 13088 481 13094 13134
spec 11124 59 11127
subst 13083 13084 481 13135 13136
gen 13137
gen 13138
gen 13139
gen 13140
mp 486 13081 13141
intro 13142
spec 221 1 1504
mp 220 13144 1504
* 168 1
* 17 11748
s 13147
= 13146 13148
imp 13149 89
all 13150
imp 13151 89
s 59
* 6 13153
= 13154 472
spec 13150 13153 1504
s 64
* 193 13157
* 1 1
* 1 13159
s 13160
= 13158 13161
subst 2252 5 193 1504 2284
* 6 5
s 13164
* 2031 13165
= 13166 1
+ 13159 13160
+ 13159 13168
+ 13159 13169
+ 1 13170
+ 1 13171
+ 1 13172
+ 51 13173
+ 51 13174
* 193 193
* 193 13176
s 13177
* 6 6
* 6 13179
s 13180
= 1 13181
= 13181 1
+ 13174 51
+ 470 471
+ 470 13185
+ 470 13186
+ 5 13187
+ 5 13188
+ 5 13189
+ 51 13190
+ 13191 51
= 13192 1
+ 13173 51
+ 51 13194
+ 13190 51
+ 51 13196
= 13197 216
= 13196 1
+ 51 13172
+ 1 13200
spec 11253 13172 11255
+ 13172 51
+ 1 13203
+ 13189 51
+ 5 13205
= 13206 8
= 13205 1
+ 51 13171
+ 1 13209
spec 11253 13171 11255
+ 13171 51
+ 1 13212
+ 13188 51
+ 5 13214
= 13215 8
= 13214 1
+ 51 13170
+ 1 13218
spec 11253 13170 11255
+ 13170 51
+ 1 13221
+ 13187 51
+ 5 13223
= 13224 8
= 13223 1
+ 51 13169
+ 13159 13227
+ 470 216
+ 470 1
+ 51 13230
= 13229 13231
+ 11748 8
+ 11748 1
+ 5 13234
= 13233 13235
all 13236
spec 34 13159 1504
spec 13237 51 13238
spec 13232 13169 13239
+ 13169 51
+ 13159 13241
+ 13186 51
+ 470 13243
= 13244 13230
= 13243 1
+ 51 13168
+ 13159 13247
spec 13232 13168 13239
+ 13168 51
+ 13159 13250
+ 13185 51
+ 470 13252
= 13253 13230
= 13252 1
+ 51 13160
+ 13159 13256
spec 13232 13160 13239
+ 13160 51
+ 13159 13259
+ 471 51
+ 470 13261
= 13262 13230
+ 471 1
+ 1 471
= 13264 13265
spec 15 13160 1504
spec 13266 51 13267
refl 13260
law 13269
subst 13263 13259 13256 13268 13270
+ 13185 1
+ 470 13264
= 13272 13273
+ 11748 5
+ 13275 1
= 13276 13233
all 13277
spec 23 13159 1504
spec 13278 13160 13279
spec 13274 51 13280
subst 13255 13260 13257 13271 13281
subst 13255 13257 13247 13258 13282
refl 13251
law 13284
subst 13254 13250 13247 13283 13285
+ 13186 1
+ 470 13272
= 13287 13288
spec 13278 13168 13279
spec 13289 51 13290
subst 13246 13251 13248 13286 13291
subst 13246 13248 13227 13249 13292
refl 13242
law 13294
subst 13245 13241 13227 13293 13295
+ 13187 1
+ 470 13287
= 13297 13298
spec 13278 13169 13279
spec 13299 51 13300
subst 13226 13242 13228 13296 13301
subst 13226 13228 13218 13240 13302
refl 13222
law 13304
subst 13225 13221 13218 13303 13305
+ 13188 1
+ 5 13297
= 13307 13308
spec 22 13170 9725
spec 13309 51 13310
subst 13217 13222 13219 13306 13311
subst 13217 13219 13209 13220 13312
refl 13213
law 13314
subst 13216 13212 13209 13313 13315
+ 13189 1
+ 5 13307
= 13317 13318
spec 22 13171 9725
spec 13319 51 13320
subst 13208 13213 13210 13316 13321
subst 13208 13210 13200 13211 13322
refl 13204
law 13324
subst 13207 13203 13200 13323 13325
+ 13190 1
+ 5 13317
= 13327 13328
spec 22 13172 9725
spec 13329 51 13330
subst 13199 13204 13201 13326 13331
subst 13199 13201 13174 13202 13332
refl 13195
law 13334
subst 13198 13194 13174 13333 13335
+ 13191 1
+ 51 13327
= 13337 13338
spec 11798 13173 11799
spec 13339 51 13340
subst 13193 13195 13175 13336 13341
s 13174
= 1 13192
+ 13174 0
s 13345
+ 13191 0
s 13347
= 13348 193
add0 13174
law 13350
refl 13346
law 13352
subst 13349 13345 13174 13351 13353
addS 13174 0
law 13355
subst 13193 13346 13343 13354 13356
refl 13184
law 13358
subst 13344 13184 13343 13357 13359
= 13181 193
= 13180 1
+ 1 13159
+ 1 13363
+ 51 13364
* 216 13365
+ 5 470
+ 5 13367
+ 51 13368
* 9943 13369
= 13370 1
+ 1 13169
+ 13365 13372
+ 5 13186
+ 13369 13374
= 13375 1
+ 13364 13372
+ 51 13377
+ 13368 13374
+ 51 13379
= 13380 216
= 13379 1
+ 13363 13372
+ 1 13383
+ 13367 13374
+ 5 13385
= 13386 8
= 13385 1
+ 13159 13372
+ 1 13389
+ 470 13374
+ 5 13391
= 13392 8
+ 470 8
+ 5 13230
= 13394 13395
spec 13237 1 13238
spec 13396 13169 13397
refl 13390
law 13399
subst 13393 13389 13171 13398 13400
+ 13367 1
= 13402 13395
spec 22 13159 9725
spec 13403 13372 13404
subst 13388 13390 13172 13401 13405
refl 13384
law 13407
subst 13387 13383 13172 13406 13408
+ 13368 1
+ 5 13402
= 13410 13411
spec 22 13363 9725
spec 13412 13372 13413
subst 13382 13384 13173 13409 13414
refl 13378
law 13416
subst 13381 13377 13173 13415 13417
+ 13369 1
+ 51 13410
= 13419 13420
spec 11798 13364 11799
spec 13421 13372 13422
subst 13376 13378 13174 13418 13423
* 51 13365
* 1 13365
+ 13425 13426
* 51 13369
* 5 13369
+ 13428 13429
= 13430 1
+ 13365 13426
+ 13369 13429
= 13433 13419
= 13429 1
* 1 13364
+ 52 13436
* 5 13368
+ 9775 13438
= 13439 1
+ 1 13436
+ 5 13438
= 13442 8
= 13438 1
* 1 13363
+ 13159 13445
* 5 13367
+ 470 13447
= 13448 13230
* 5 8
+ 470 59
= 13450 13451
spec 73 1 9829
spec 13452 13159 13453
refl 13446
law 13455
subst 13449 13445 13168 13454 13456
spec 13452 13363 13453
subst 13444 13446 13169 13457 13458
refl 13441
law 13460
subst 13443 13436 13169 13459 13461
+ 1 13438
= 13439 13463
refl 13437
law 13465
subst 13464 52 1 9837 13466
subst 13440 13441 13372 13462 13467
spec 9844 13364 9845
subst 13435 13437 13372 13468 13469
refl 13432
law 13471
subst 13434 13426 13372 13470 13472
+ 1 13429
= 13430 13474
= 13428 1
* 51 13364
+ 11923 13477
* 51 13368
+ 11923 13479
= 13480 1
+ 51 13477
+ 51 13479
= 13483 216
= 13479 1
* 51 13363
+ 55 13486
* 51 13367
+ 223 13488
= 13489 1
+ 1 13486
+ 5 13488
= 13492 8
= 13488 1
* 51 13159
+ 55 13495
* 51 470
+ 223 13497
= 13498 1
+ 1 13495
+ 5 13497
= 13501 8
spec 56 13159 1504
refl 13500
law 13504
subst 13502 13495 13159 13503 13505
+ 1 13497
= 13498 13507
refl 13496
law 13509
subst 13508 55 1 10342 13510
subst 13499 13500 13363 13506 13511
spec 11221 1 11222
spec 11220 13159 13513
subst 13494 13496 13363 13512 13514
refl 13491
law 13516
subst 13493 13486 13363 13515 13517
+ 1 13488
= 13489 13519
refl 13487
law 13521
subst 13520 55 1 10342 13522
subst 13490 13491 13364 13518 13523
spec 11220 13363 13513
subst 13485 13487 13364 13524 13525
refl 13482
law 13527
subst 13484 13477 13364 13526 13528
+ 1 13479
= 13480 13530
refl 13478
law 13532
subst 13531 11923 51 11938 13533
subst 13481 13482 13365 13529 13534
spec 11945 13364 11946
subst 13476 13478 13365 13535 13536
refl 13427
law 13538
subst 13475 13425 13365 13537 13539
subst 13431 13432 13373 13473 13540
spec 9947 1 9948
spec 9946 13365 13542
subst 13371 13427 13373 13541 13543
subst 13371 13373 13174 13424 13544
* 216 13176
* 9943 13179
= 13547 9944
= 13179 1
* 216 216
* 9943 9943
= 13551 1
+ 216 13363
spec 11797 13363 12391
* 1 216
+ 11943 13555
* 51 9943
* 5 9943
+ 13557 13558
= 13559 1
+ 216 13555
+ 9943 13558
= 13562 11796
= 13558 1
+ 52 13159
+ 9775 470
+ 1 470
= 13566 13567
refl 13565
law 13569
subst 13568 52 1 9837 13570
spec 9844 1 9845
subst 13564 13565 13363 13571 13572
refl 13561
law 13574
subst 13563 13555 13363 13573 13575
+ 1 13558
= 13559 13577
= 13557 1
+ 11923 223
= 13580 1
+ 51 55
+ 51 223
= 13583 216
refl 13582
law 13585
subst 13584 55 1 10342 13586
+ 1 223
= 13580 13588
refl 11944
law 13590
subst 13589 11923 51 11938 13591
subst 13581 13582 216 13587 13592
spec 11945 1 11946
subst 13579 11944 216 13593 13594
refl 13556
law 13596
subst 13578 11943 216 13595 13597
subst 13560 13561 13553 13576 13598
spec 9946 216 13542
subst 13552 13556 13553 13599 13600
subst 13552 13553 13365 13554 13601
* 216 193
* 9943 6
= 13604 9944
refl 13603
law 13606
subst 13605 193 216 12414 13607
* 1 6
= 13179 13609
refl 13176
law 13611
subst 13610 193 216 12414 13612
subst 13549 13603 13550 13608 13613
subst 13549 13550 13365 13602 13614
refl 13546
law 13616
subst 13548 13176 13365 13615 13617
* 1 13179
= 13180 13619
refl 13177
law 13621
subst 13620 193 216 12414 13622
subst 13362 13546 13366 13618 13623
subst 13362 13366 13174 13545 13624
refl 13178
law 13626
subst 13361 13177 13174 13625 13627
subst 13183 13343 13184 13360 13628
subst 13183 13184 13175 13342 13629
subst 13182 13178 13175 13630 13627
+ 51 216
+ 51 13363
* 13632 13633
+ 51 9943
+ 51 13367
* 13635 13636
= 13637 1
+ 1 13372
+ 51 13639
+ 13633 13640
+ 5 13374
+ 51 13642
+ 13636 13643
= 13644 1
+ 13363 13640
+ 51 13646
+ 13367 13643
+ 51 13648
= 13649 216
= 13648 1
+ 13159 13640
+ 1 13652
+ 470 13643
+ 5 13654
= 13655 8
= 13654 1
+ 13159 13639
+ 51 13658
+ 470 13642
+ 51 13660
= 13661 216
= 13660 1
spec 13396 13372 13397
subst 13663 13390 13172 13401 13664
refl 13659
law 13666
subst 13662 13658 13172 13665 13667
spec 13232 13639 13239
subst 13657 13659 13200 13668 13669
refl 13653
law 13671
subst 13656 13652 13200 13670 13672
spec 13403 13640 13404
subst 13651 13653 13201 13673 13674
subst 13651 13201 13174 13202 13675
refl 13647
law 13677
subst 13650 13646 13174 13676 13678
+ 13636 1
+ 51 13402
= 13680 13681
spec 11798 13363 11799
spec 13682 13640 13683
subst 13645 13647 13175 13679 13684
* 51 13633
* 216 13633
+ 13686 13687
* 51 13636
* 9943 13636
+ 13689 13690
= 13691 1
+ 13633 13687
+ 13636 13690
= 13694 13680
= 13690 1
+ 1 13168
+ 13633 13697
+ 5 13185
+ 13636 13699
= 13700 1
+ 13363 13697
+ 51 13702
+ 13367 13699
+ 51 13704
= 13705 216
= 13704 1
+ 13159 13697
+ 1 13708
+ 470 13699
+ 5 13710
= 13711 8
spec 13396 13168 13397
refl 13709
law 13714
subst 13712 13708 13372 13713 13715
spec 13403 13697 13404
subst 13707 13709 13639 13716 13717
refl 13703
law 13719
subst 13706 13702 13639 13718 13720
spec 13682 13697 13683
subst 13701 13703 13640 13721 13722
* 1 13633
+ 13686 13724
* 5 13636
+ 13689 13726
= 13727 1
+ 13633 13724
+ 13636 13726
= 13730 13680
= 13726 1
+ 52 13445
+ 9775 13447
= 13734 1
+ 1 13445
+ 5 13447
= 13737 8
refl 13736
law 13739
subst 13738 13445 13168 13454 13740
+ 1 13447
= 13734 13742
refl 13733
law 13744
subst 13743 52 1 9837 13745
subst 13735 13736 13697 13741 13746
spec 9844 13363 9845
subst 13732 13733 13697 13747 13748
refl 13729
law 13750
subst 13731 13724 13697 13749 13751
+ 1 13726
= 13727 13753
= 13689 1
+ 11923 13486
+ 11923 13488
= 13757 1
+ 51 13486
+ 51 13488
= 13760 216
refl 13759
law 13762
subst 13761 13486 13363 13515 13763
= 13757 13519
refl 13756
law 13766
subst 13765 11923 51 11938 13767
subst 13758 13759 13633 13764 13768
spec 11945 13363 11946
subst 13755 13756 13633 13769 13770
refl 13725
law 13772
subst 13754 13686 13633 13771 13773
subst 13728 13729 13698 13752 13774
spec 9946 13633 13542
subst 13696 13725 13698 13775 13776
subst 13696 13698 13640 13723 13777
refl 13693
law 13779
subst 13695 13687 13640 13778 13780
+ 1 13690
= 13691 13782
refl 13688
law 13784
subst 13783 13686 13633 13771 13785
subst 13692 13693 13641 13781 13786
* 13635 1
+ 55 9944
= 13788 13789
spec 9947 216 9948
spec 13790 13633 13791
subst 13638 13688 13641 13787 13792
subst 13638 13641 13175 13685 13793
* 193 1
s 13795
* 13632 13796
* 13635 13165
= 13798 13788
= 13165 1
+ 13363 51
+ 13367 51
= 13802 1
+ 51 13159
+ 1 13804
spec 11253 13159 11255
+ 13159 51
+ 1 13807
+ 470 51
+ 5 13809
= 13810 8
= 13230 13567
spec 15 13159 1504
spec 13812 51 13813
refl 13808
law 13815
subst 13811 13807 13804 13814 13816
spec 13403 51 13404
subst 13803 13808 13805 13817 13818
subst 13803 13805 13633 13806 13819
s 13363
= 1 13802
+ 13363 0
s 13823
+ 13367 0
s 13825
= 13826 193
add0 13363
law 13828
refl 13824
law 13830
subst 13827 13823 13363 13829 13831
addS 13363 0
law 13833
subst 13803 13824 13821 13832 13834
refl 13801
law 13836
subst 13822 13801 13821 13835 13837
= 13165 193
= 13164 1
* 216 1
* 9943 5
= 13842 1
+ 55 13159
+ 223 470
= 13845 13567
refl 13844
law 13847
subst 13846 55 1 10342 13848
spec 9946 1 13542
subst 13843 13844 13363 13849 13850
= 13164 64
refl 13795
law 13853
subst 13852 193 216 12414 13854
subst 13840 13841 13363 13851 13855
refl 13796
law 13857
subst 13839 13795 13363 13856 13858
subst 13800 13821 13801 13838 13859
subst 13800 13801 13633 13820 13860
refl 13797
law 13862
subst 13799 13796 13633 13861 13863
* 1 13165
= 13166 13865
s 193
= 2031 1
+ 216 51
+ 9943 51
= 13870 1
+ 51 12395
+ 51 12363
= 13873 216
refl 13872
law 13875
subst 13874 12395 216 12397 13876
spec 11797 51 12391
subst 13871 13872 13632 13877 13878
s 216
= 1 13870
+ 216 0
s 13882
+ 9943 0
s 13884
= 13885 193
add0 216
law 13887
refl 13883
law 13889
subst 13886 13882 216 13888 13890
addS 216 0
law 13892
subst 13871 13883 13880 13891 13893
refl 13869
law 13895
subst 13881 13869 13880 13894 13896
= 2031 193
refl 13867
law 13899
subst 13898 193 216 12414 13900
subst 13868 13880 13869 13897 13901
subst 13868 13869 13632 13879 13902
* 13867 13796
refl 13904
law 13905
subst 13866 13867 13632 13903 13906
subst 13167 13797 13634 13864 13907
subst 13167 13634 13175 13794 13908
subst 13167 13175 13178 13631 13909
subst 13162 193 5 13163 13910
mp 13155 13156 13911
intro 13912
mp 13152 1504 13913
intro 13914
gen 13915
mp 196 13145 13916
intro 13917
dne 13918
intro 13919
gen 13920
mp 478 13143 13921
intro 13922
= 8 255
imp 13924 89
all 13925
imp 13926 89
imp 13927 455
imp 220 13928
all 13929
imp 13930 459
imp 13931 89
imp 13932 89
imp 220 13933
imp 13934 89
imp 13935 89
all 13936
imp 13937 89
imp 467 13938
all 13939
= 8 0
imp 13941 89
all 13942
imp 13943 89
imp 13944 455
imp 220 13945
all 13946
imp 13947 200
imp 13948 89
imp 13949 89
imp 220 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
ind 467
= 59 168
imp 13957 89
all 13958
imp 13959 89
imp 13944 13960
imp 220 13961
all 13962
imp 102 89
imp 13963 13964
imp 13965 89
imp 13966 89
imp 335 13967
imp 13968 89
spec 13953 193 1504
mp 335 1504 12328
= 216 0
imp 13972 89
all 13973
imp 13974 89
spec 181 0 1504
spec 1521 0 2170
mp 220 13977 1504
mp 13944 13978 1504
mp 13975 13976 13979
intro 13980
dne 13981
intro 13982
intro 13983
gen 13984
mp 13963 1504 13985
mp 102 13986 8349
intro 13987
mp 13966 13971 13988
intro 13989
mp 13969 13970 13990
intro 13991
mp 13955 13956 13992
= 8 676
imp 13994 89
all 13995
imp 13996 89
imp 13997 455
imp 220 13998
all 13999
imp 750 89
imp 14000 14001
imp 14002 89
imp 14003 89
imp 220 14004
imp 14005 89
imp 14006 89
all 14007
imp 14008 89
* 5 168
= 216 14010
imp 14011 89
all 14012
imp 14013 89
* 17 255
= 59 14015
imp 14016 89
all 14017
imp 14018 89
imp 13927 14019
imp 220 14020
all 14021
= 113 14010
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
imp 14022 14027
imp 14028 89
imp 14029 89
imp 14014 14030
imp 14031 89
spec 14007 13609 1504
= 216 168
imp 14034 89
all 14035
imp 14036 89
spec 423 1 1504
spec 422 6 14038
mp 220 14039 1504
spec 335 5 1504
mp 14037 14040 14041
mp 14014 1504 14042
= 1 168
imp 14044 89
= 70 112
imp 14046 89
all 14047
imp 14048 89
= 70 148
imp 14050 89
all 14051
imp 14052 89
imp 14049 14053
spec 436 1 1504
spec 435 5 14055
spec 14054 168 14056
imp 494 546
imp 220 14058
spec 14059 1 1504
mp 220 14060 1504
spec 438 17 11630
spec 209 168 9087
mp 13927 14063 1504
mp 14045 14064 1504
mp 363 14062 14065
mp 451 14061 14066
mp 455 14057 14067
mp 14019 1504 14068
intro 14069
= 64 14010
spec 14017 5 1504
= 11751 14015
subst 2156 1 168 1504 2160
* 1 255
= 364 14075
spec 66 168 1504
spec 14076 5 14077
subst 14073 168 1 14074 14078
mp 14071 14072 14079
intro 14080
mp 14019 1504 14081
intro 14082
mp 14045 14070 14083
intro 14084
dne 14085
intro 14086
intro 14087
gen 14088
mp 14022 1504 14089
= 8 14010
imp 14091 89
all 14092
imp 14093 89
spec 7447 1 7448
spec 9252 13609 14095
mp 121 14096 1504
spec 446 1 1504
spec 445 6 14098
mp 14037 14099 14041
mp 14094 14097 14100
mp 14026 14090 14101
intro 14102
mp 14029 14043 14103
intro 14104
mp 14032 14033 14105
intro 14106
intro 14107
mp 121 1504 1504
intro 14109
intro 14110
mp 460 1504 14111
intro 14112
dne 14113
mp 121 14108 14114
intro 14115
mp 458 1504 1504
intro 14117
intro 14118
mp 460 1504 14119
intro 14120
dne 14121
mp 458 14116 14122
intro 14123
mp 461 1504 1504
intro 14125
intro 14126
mp 463 1504 14127
intro 14128
dne 14129
mp 461 14124 14130
intro 14131
mp 463 1504 7609
intro 14133
dne 14134
mp 220 14132 14135
intro 14136
mp 464 14137 1504
mp 14009 1504 14138
intro 14139
gen 14140
mp 466 1504 14141
intro 14142
dne 14143
intro 14144
gen 14145
mp 13940 13993 14146
gen 14147
mp 469 13923 14148
intro 14149
+ 9778 1
= 14151 69
imp 14152 89
all 14153
imp 14154 89
= 25 9778
imp 14156 89
all 14157
imp 14158 89
= 113 10625
imp 14160 89
all 14161
imp 14162 89
+ 10625 1
= 14164 5
imp 14165 89
all 14166
imp 14167 89
imp 14168 121
imp 14163 14169
spec 9253 9775 9254
spec 14170 59 14171
= 5 9775
spec 9094 9775 9095
= 1 9778
refl 9775
law 14176
subst 14175 9775 5 9801 14177
mp 14173 14174 14178
mp 14159 14172 14179
= 14164 148
imp 14181 89
all 14182
imp 14183 89
imp 220 14184
imp 11439 14185
= 147 10636
imp 14187 89
all 14188
imp 14189 89
imp 108 14190
imp 1667 14191
all 14192
= 1668 112
imp 14194 89
all 14195
imp 14196 89
* 268 17
+ 14198 1
= 14199 148
imp 14200 89
all 14201
imp 14202 89
imp 108 14203
imp 14197 14204
all 14205
all 14206
spec 157 5 1504
spec 14207 5 14208
spec 14193 51 14209
spec 14186 1 14210
mp 7644 14211 7646
mp 220 14212 1504
mp 14155 14180 14213
intro 14214
gen 14215
gen 14216
mp 447 14150 14217
intro 14218
+ 12365 1
= 14220 12363
imp 14221 89
all 14222
imp 14223 89
= 10504 18
imp 14225 89
all 14226
imp 14227 89
imp 14228 9250
all 14229
spec 166 5 1504
spec 14230 1 14231
spec 164 51 14232
= 169 12363
imp 14234 89
all 14235
imp 14236 89
= 14220 168
imp 14238 89
all 14239
imp 14240 89
+ 1588 1
= 14242 255
imp 14243 89
all 14244
imp 14245 89
= 14242 5
imp 14247 89
all 14248
imp 14249 89
imp 7709 14250
imp 14246 14251
+ 1593 1
= 14253 17
imp 14254 89
all 14255
imp 14256 89
= 14253 5
imp 14258 89
all 14259
imp 14260 89
imp 108 14261
imp 14257 14262
all 14263
spec 125 12363 1504
spec 14264 6 14265
spec 14252 12395 14266
= 12363 6
imp 12367 14250
spec 110 12363 1504
spec 14269 6 14270
refl 6
law 14272
subst 14044 6 9943 12384 14273
subst 12367 9943 6 14274 12364
mp 14268 14271 14275
mp 14241 14267 14276
= 7 12363
imp 14278 89
all 14279
imp 14280 89
= 780 168
imp 14282 89
all 14283
imp 14284 89
imp 186 7709
imp 14285 14286
spec 7718 193 7719
spec 14287 12395 14288
mp 173 14289 1504
= 193 12395
imp 12394 186
spec 110 193 1504
spec 14292 12395 14293
subst 12398 12395 216 12397 12412
subst 12394 216 12395 14295 12414
mp 14291 14294 14296
mp 14281 14290 14297
mp 14237 14277 14298
mp 14224 14233 14299
intro 14300
gen 14301
gen 14302
mp 440 14219 14303
intro 14304
= 10283 479
imp 14306 89
all 14307
imp 14308 89
* 112 64
= 14310 69
spec 14307 64 1504
* 127 10436
= 14313 1
* 425 5
* 10636 17
= 14316 11751
refl 14315
law 14318
subst 14317 425 17 1504 14319
= 1 14316
spec 11125 1 11126
spec 10671 5 14322
subst 14321 14315 14310 14323 14319
subst 14314 14315 69 14320 14324
mp 14311 14312 14325
intro 14326
mp 14309 1504 14327
intro 14328
gen 14329
mp 428 1504 14330
intro 14331
dne 14332
intro 14333
gen 14334
gen 14335
gen 14336
mp 437 14305 14337
intro 14338
+ 11923 1
= 14340 69
imp 14341 89
all 14342
imp 14343 89
= 216 11923
imp 14345 89
all 14346
imp 14347 89
= 14340 5
imp 14349 89
all 14350
imp 14351 89
imp 14352 220
imp 14348 14353
spec 1522 11923 1523
spec 14354 59 14355
= 51 11923
= 51 1
imp 14358 220
spec 110 51 1504
spec 14359 11923 14360
= 1 11923
refl 11923
law 14363
subst 14362 11923 51 11938 14364
mp 14357 14361 14365
mp 14348 14356 14366
= 14340 148
imp 14368 89
all 14369
imp 14370 89
imp 220 14371
imp 608 14372
= 9317 10636
imp 14374 89
all 14375
imp 14376 89
imp 108 14377
imp 490 14378
all 14379
spec 9332 5 9333
spec 14380 51 14381
spec 14373 1 14382
mp 416 14383 1504
mp 220 14384 1504
mp 14344 14367 14385
intro 14386
intro 14387
gen 14388
gen 14389
mp 424 14339 14390
intro 14391
imp 392 89
all 14393
= 8367 17
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
imp 731 14399
imp 14400 89
imp 14401 89
all 14402
imp 14403 89
* 193 5
spec 376 14405 1504
spec 14404 17 14406
imp 739 89
all 14408
imp 14409 89
spec 14408 1 1504
imp 8374 739
* 511 1
+ 14413 5
= 14414 627
imp 14415 89
all 14416
imp 14417 89
imp 14418 89
imp 7306 14419
imp 14420 89
imp 14421 7684
all 14422
= 385 634
imp 14424 89
all 14425
imp 14426 89
imp 14427 89
imp 383 14428
imp 14429 89
= 634 394
imp 14431 89
all 14432
imp 14433 89
imp 14434 89
imp 383 14435
imp 14436 89
imp 14430 14437
all 14438
all 14439
spec 405 112 1504
spec 14440 17 14441
spec 14423 5 14442
spec 14412 1 14443
mp 392 14444 1504
mp 401 14411 14445
intro 14446
mp 14410 1504 14447
intro 14448
gen 14449
mp 14394 14407 14450
intro 14451
dne 14452
gen 14453
gen 14454
gen 14455
mp 412 14392 14456
intro 14457
mp 391 1504 8501
intro 14459
dne 14460
mp 383 1504 14461
mp 389 1504 1504
intro 14463
intro 14464
mp 391 1504 14465
intro 14466
dne 14467
spec 272 1 1504
= 1 8514
subst 14470 385 127 1504 8522
subst 4367 385 394 8523 14471
mp 395 14469 14472
intro 14473
mp 274 1504 14474
intro 14475
gen 14476
mp 388 14468 14477
intro 14478
dne 14479
mp 398 14462 14480
intro 14481
intro 14482
gen 14483
gen 14484
gen 14485
gen 14486
mp 406 14458 14487
intro 14488
= 365 168
imp 14490 89
all 14491
imp 14492 89
imp 14493 89
imp 363 14494
imp 14495 89
imp 14496 89
all 14497
imp 14498 89
imp 375 14499
all 14500
= 7 168
imp 14502 89
all 14503
imp 14504 89
+ 13146 5
= 14506 0
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
imp 14505 14511
imp 14512 89
imp 14513 89
all 14514
imp 14515 89
ind 375
+ 58 0
= 14518 0
imp 14519 89
all 14520
imp 14521 89
imp 14522 89
imp 335 14523
imp 14524 89
spec 14514 0 1504
* 193 0
+ 14527 0
= 14528 0
spec 14520 0 1504
* 6 0
+ 14531 0
= 14532 1
mul0 193
law 14534
add0 14527
law 14536
subst 14533 14527 0 14535 14537
mp 14529 14530 14538
intro 14539
mp 14522 13971 14540
intro 14541
mp 14525 14526 14542
intro 14543
mp 14516 14517 14544
+ 686 5
= 14546 255
imp 14547 89
all 14548
imp 14549 89
imp 14550 89
imp 11417 14551
imp 14552 89
imp 14553 89
all 14554
imp 14555 89
mp 369 1504 1504
intro 14557
intro 14558
mp 371 1504 14559
intro 14560
dne 14561
+ 8558 5
= 14563 676
imp 14564 89
all 14565
imp 14566 89
imp 14567 89
imp 11508 14568
imp 14569 89
imp 14570 89
all 14571
imp 14572 89
= 6 255
imp 14574 89
+ 4146 1
= 14576 676
imp 14577 89
all 14578
imp 14579 89
+ 686 168
= 14581 255
imp 14582 89
all 14583
imp 14584 89
imp 14585 89
imp 14580 14586
imp 14587 89
spec 14571 6 1504
imp 12362 89
= 257 5
imp 14591 89
all 14592
imp 14593 89
imp 14590 14594
imp 7709 14595
spec 210 6 1504
spec 14596 255 14597
mp 7652 14598 1504
mp 14575 14599 1504
mp 14580 1504 14600
+ 364 6
= 14602 168
spec 14583 1 1504
+ 683 168
= 14605 1
s 365
s 8544
= 14608 193
refl 14607
law 14610
subst 14609 365 17 1504 14611
addS 364 5
law 14613
subst 14606 14607 168 14612 14614
mp 14603 14604 14615
intro 14616
mp 14585 14601 14617
intro 14618
mp 14588 14589 14619
intro 14620
mp 14573 1504 14621
intro 14622
+ 686 0
= 14624 255
imp 14625 89
all 14626
imp 14627 89
imp 14628 89
imp 9306 14629
imp 14630 89
spec 14571 0 1504
spec 335 112 1504
mp 9306 1504 14633
* 255 193
+ 14635 0
= 14636 168
spec 14626 193 1504
+ 8980 0
= 14639 1
+ 364 255
= 8825 1
+ 64 1
+ 64 168
= 14643 14644
= 1 676
subst 14044 6 255 1504 14273
refl 255
law 14648
subst 14646 255 6 14647 14649
+ 58 6
refl 14651
law 14652
subst 14645 6 255 14650 14653
subst 14642 14602 168 14615 14654
mulS 255 1
law 14656
add0 14635
law 14658
subst 14640 14635 14641 14657 14659
subst 14640 14641 168 14655 14660
mp 14637 14638 14661
intro 14662
mp 14628 14634 14663
intro 14664
mp 14631 14632 14665
intro 14666
mp 14573 1504 14667
intro 14668
mp 14575 14623 14669
intro 14670
dne 14671
mp 14573 1504 14672
intro 14673
gen 14674
mp 368 14562 14675
intro 14676
dne 14677
intro 14678
mp 371 1504 8716
intro 14680
dne 14681
mp 363 14679 14682
mp 14556 1504 14683
intro 14684
gen 14685
mp 374 1504 14686
intro 14687
dne 14688
intro 14689
gen 14690
mp 14501 14545 14691
gen 14692
mp 377 14489 14693
intro 14694
s 238
s 14696
= 14697 230
imp 14698 89
all 14699
imp 14700 89
imp 14701 89
imp 228 14702
imp 14703 89
= 14697 247
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
imp 245 14709
imp 14710 89
= 14697 270
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
imp 267 14716
imp 14717 89
= 14697 285
imp 14719 89
all 14720
imp 14721 89
imp 14722 89
imp 283 14723
imp 14724 89
= 14697 303
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
imp 301 14730
imp 14731 89
imp 14725 14732
imp 14718 14733
imp 340 14734
all 14735
all 14736
all 14737
imp 14711 89
imp 14738 14739
imp 14740 89
imp 14741 89
imp 14711 14742
imp 14743 89
imp 14744 89
imp 14704 14745
imp 14746 89
imp 14747 89
all 14748
imp 14749 89
spec 357 14697 1504
s 11923
= 216 14752
imp 14753 89
all 14754
imp 14755 89
* 1 14752
+ 14757 0
= 14697 14758
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
imp 14756 14763
imp 14764 89
* 238 51
s 14766
= 239 14767
imp 14768 89
all 14769
imp 14770 89
* 1 14767
+ 14772 51
= 14697 14773
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
imp 14771 14778
imp 14779 89
* 255 51
s 14781
= 169 14782
imp 14783 89
all 14784
imp 14785 89
* 1 14782
+ 14787 17
= 14697 14788
imp 14789 89
all 14790
imp 14791 89
imp 14792 89
imp 14786 14793
imp 14794 89
* 256 51
s 14796
= 7 14797
imp 14798 89
all 14799
imp 14800 89
* 1 14797
+ 14802 5
= 14697 14803
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
imp 14801 14808
imp 14809 89
* 295 51
s 14811
= 294 14812
imp 14813 89
all 14814
imp 14815 89
* 1 14812
+ 14817 18
= 14697 14818
imp 14819 89
all 14820
imp 14821 89
imp 14822 89
imp 14816 14823
imp 14824 89
imp 14810 14825
imp 14795 14826
imp 340 14827
all 14828
all 14829
all 14830
imp 14780 89
imp 14831 14832
imp 14833 89
imp 14834 89
imp 14780 14835
imp 14836 89
imp 14837 89
imp 14765 14838
imp 14839 89
spec 14748 51 1504
+ 51 51
= 14842 14752
spec 14754 51 1504
= 1 14752
= 14752 1
= 1 14842
= 14842 1
+ 51 0
s 14849
= 14850 193
add0 51
law 14852
refl 14850
law 14854
subst 14851 14849 51 14853 14855
addS 51 0
law 14857
subst 14848 14850 238 14856 14858
refl 14842
law 14860
subst 14847 14842 238 14859 14861
= 14752 193
refl 14752
law 14864
subst 14863 11923 51 11938 14865
subst 14846 238 14842 14862 14866
subst 14845 14752 14842 14867 14865
mp 14843 14844 14868
intro 14869
mp 14756 1504 14870
* 238 14752
+ 14872 0
= 14697 14873
spec 14760 238 1504
= 14697 1
+ 51 14842
+ 51 14877
= 1 14873
= 14873 1
+ 14878 0
add0 14878
law 14882
= 14873 12400
= 14872 1
* 14842 14842
= 14886 1
+ 14842 14842
+ 14842 1
= 14889 13632
spec 11798 51 11799
spec 14890 14842 14891
* 51 14842
+ 14893 14893
= 14894 1
+ 14842 14893
= 14896 14889
= 14893 1
+ 11923 11923
= 14899 1
+ 51 11923
= 14901 216
refl 14901
law 14903
subst 14902 11923 51 11938 14904
+ 1 11923
= 14899 14906
refl 14899
law 14908
subst 14907 11923 51 11938 14909
subst 14900 14901 14842 14905 14910
spec 11945 51 11946
subst 14898 14899 14842 14911 14912
refl 14896
law 14914
subst 14897 14893 14842 14913 14915
+ 1 14893
= 14894 14917
refl 14894
law 14919
subst 14918 14893 14842 14913 14920
subst 14895 14896 14888 14916 14921
* 14842 1
+ 55 55
= 14923 14924
spec 9947 51 9948
spec 14925 14842 14926
subst 14887 14894 14888 14922 14927
subst 14887 14888 14878 14892 14928
* 14842 14752
= 14930 14923
refl 14930
law 14932
subst 14931 14752 14842 14867 14933
= 14872 14757
refl 14872
law 14936
subst 14935 238 14842 14862 14937
subst 14885 14930 14886 14934 14938
subst 14885 14886 14878 14929 14939
refl 14873
law 14941
subst 14884 14872 14878 14940 14942
subst 14880 14881 14878 14883 14943
subst 14879 14873 14878 14944 14942
+ 14877 51
= 14946 1
+ 14842 51
+ 51 14948
= 14949 216
spec 14890 51 14891
refl 14949
law 14952
subst 14950 14948 14877 14951 14953
+ 14877 1
+ 51 14889
= 14955 14956
spec 11798 14842 11799
spec 14957 51 14958
subst 14947 14949 14878 14954 14959
s 14877
= 1 14946
+ 14877 0
s 14963
= 14964 193
add0 14877
law 14966
refl 14964
law 14968
subst 14965 14963 14877 14967 14969
addS 14877 0
law 14971
subst 14947 14964 14961 14970 14972
refl 14946
law 14974
subst 14962 14946 14961 14973 14975
= 14697 193
= 14696 1
s 14842
= 1 14948
= 14948 1
+ 14842 0
s 14982
= 14983 193
add0 14842
law 14985
refl 14983
law 14987
subst 14984 14982 14842 14986 14988
addS 14842 0
law 14990
subst 14981 14983 14979 14989 14991
refl 14948
law 14993
subst 14980 14948 14979 14992 14994
= 14696 193
refl 14696
law 14997
subst 14996 238 14842 14862 14998
subst 14978 14979 14948 14995 14999
subst 14978 14948 14877 14951 15000
refl 14697
law 15002
subst 14977 14696 14877 15001 15003
subst 14876 14961 14946 14976 15004
subst 14876 14946 14878 14960 15005
subst 14876 14878 14873 14945 15006
mp 14874 14875 15007
intro 15008
mp 14762 14871 15009
intro 15010
mp 14765 1504 15011
+ 238 51
= 15013 14767
spec 14769 51 1504
= 15013 1
= 1 14767
= 14767 1
= 14767 193
= 14766 1
* 14842 51
= 15021 1
spec 14925 51 14926
subst 15022 14899 14842 14911 15023
= 14766 52
refl 14766
law 15026
subst 15025 238 14842 14862 15027
subst 15020 15021 14842 15024 15028
refl 14767
law 15030
subst 15019 14766 14842 15029 15031
subst 15018 14979 14948 14995 15032
subst 15018 14948 14877 14951 15033
subst 15017 14767 14877 15034 15031
= 15013 12395
refl 15013
law 15037
subst 15036 238 14842 14862 15038
subst 15016 14948 14877 14951 15039
subst 15016 14877 14767 15035 15040
mp 15014 15015 15041
intro 15042
mp 14771 1504 15043
* 51 14767
+ 15045 51
= 14697 15046
spec 14775 51 1504
= 1 15046
= 15046 1
= 15046 12395
= 15045 1
* 51 14877
= 15053 1
+ 11923 14893
= 15055 1
+ 51 14893
= 15057 216
refl 15057
law 15059
subst 15058 14893 14842 14913 15060
= 15055 14917
refl 15055
law 15063
subst 15062 11923 51 11938 15064
subst 15056 15057 14877 15061 15065
spec 11945 14842 11946
subst 15054 15055 14877 15066 15067
= 15045 55
refl 15045
law 15070
subst 15069 14767 14877 15034 15071
subst 15052 15053 14877 15068 15072
refl 15046
law 15074
subst 15051 15045 14877 15073 15075
subst 15050 14946 14878 14960 15076
subst 15049 15046 14878 15077 15075
subst 14876 14878 15046 15078 15006
mp 15047 15048 15079
intro 15080
mp 14777 15044 15081
intro 15082
mp 14780 1504 15083
= 257 255
imp 15085 89
all 15086
imp 15087 89
spec 181 168 1504
= 3948 51
imp 15090 89
all 15091
imp 15092 89
imp 220 4132
imp 15093 15094
spec 4145 51 4147
spec 15095 168 15096
mp 340 15097 1504
mp 9302 15098 9337
mp 15088 15089 15099
intro 15100
dne 15101
intro 15102
intro 15103
intro 15104
gen 15105
gen 15106
gen 15107
mp 14831 1504 15108
mp 14780 15109 15083
intro 15110
mp 14834 15084 15111
intro 15112
mp 14837 15012 15113
intro 15114
mp 14840 14841 15115
intro 15116
mp 14750 14751 15117
intro 15118
mp 359 14695 15119
intro 15120
imp 97 335
spec 175 0 1504
spec 15122 1 15123
mp 97 15124 2286
gen 15125
mp 336 15121 15126
intro 15127
imp 261 14734
all 15129
all 15130
all 15131
imp 14704 89
imp 15132 15133
imp 15134 89
imp 15135 89
imp 14711 15136
imp 15137 89
imp 15138 89
imp 14704 15139
imp 15140 89
imp 15141 89
all 15142
imp 15143 89
spec 329 14697 1504
imp 261 14827
all 15146
all 15147
all 15148
imp 14765 89
imp 15149 15150
imp 15151 89
imp 15152 89
imp 14780 15153
imp 15154 89
imp 15155 89
imp 14765 15156
imp 15157 89
spec 15142 51 1504
= 2 255
imp 15160 89
all 15161
imp 15162 89
= 3948 0
imp 15164 89
all 15165
imp 15166 89
imp 97 4132
imp 15167 15168
spec 4145 0 4147
spec 15169 168 15170
mp 261 15171 1504
spec 97 168 1504
mp 15163 15172 15173
mp 15088 15089 15174
intro 15175
dne 15176
intro 15177
intro 15178
intro 15179
gen 15180
gen 15181
gen 15182
mp 15149 1504 15183
mp 14765 15184 15011
intro 15185
mp 15152 15084 15186
intro 15187
mp 15155 15012 15188
intro 15189
mp 15158 15159 15190
intro 15191
mp 15144 15145 15192
intro 15193
mp 331 15128 15194
intro 15195
spec 198 1 1504
= 0 1
imp 15198 89
imp 220 15199
spec 189 0 1504
spec 15200 1 15201
mp 220 15202 1504
subst 2156 1 0 1504 2160
mp 15198 15203 15204
intro 15205
mp 192 15197 15206
intro 15207
gen 15208
mp 222 15196 15209
intro 15210
spec 7718 1 7719
spec 11394 5 15212
spec 8079 1 8080
mp 108 15214 1504
mp 187 15215 1504
mp 186 15213 15216
mp 204 15217 1504
mp 7700 7701 15218
intro 15219
dne 15220
intro 15221
intro 15222
gen 15223
gen 15224
mp 215 15211 15225
intro 15226
mp 192 15197 1504
spec 1037 1 1504
+ 676 5
= 15230 1
= 1 133
refl 135
law 15233
subst 15232 135 17 1504 15234
subst 1722 17 135 15235 2039
= 15230 128
+ 51 1660
+ 112 193
+ 127 6
= 1 15240
= 15240 1
+ 112 216
+ 127 9943
= 15244 1
+ 51 113
+ 51 2232
= 15247 216
refl 15246
law 15249
subst 15248 113 1660 2234 15250
+ 127 216
+ 51 128
= 15252 15253
spec 10188 51 10189
spec 15254 1 15255
subst 15245 15246 15238 15251 15256
= 15240 128
refl 15239
law 15259
subst 15258 193 216 12414 15260
subst 15242 15243 15238 15257 15261
subst 15241 15239 15238 15262 15260
+ 1585 1
+ 9924 5
= 15265 1
+ 9924 1
= 15267 15253
spec 11798 112 11799
spec 15268 1 15269
subst 15266 15246 15238 15251 15270
= 15230 13
refl 780
law 15273
subst 15272 255 1585 1620 15274
subst 15231 15264 15238 15271 15275
subst 15231 15238 15239 15263 15276
subst 15237 193 5 13163 15277
subst 15231 135 17 15236 15278
mp 1530 15229 15279
intro 15280
mp 1039 1504 15281
intro 15282
gen 15283
mp 196 15228 15284
intro 15285
dne 15286
mp 1533 1504 15287
intro 15288
= 112 113
= 1 1596
refl 12370
law 15292
subst 15291 12370 17 12780 15293
subst 15290 0 1 15204 15294
subst 3514 25 5 1504 15295
mp 37 1504 15296
intro 15297
dne 15298
mp 1533 1504 15299
intro 15300
mp 192 15289 15301
intro 15302
dne 15303
mp 1533 1504 15304
intro 15305
gen 15306
mp 107 1504 15307
intro 15308
dne 15309
intro 15310
intro 15311
gen 15312
gen 15313
mp 211 15227 15314
intro 15315
imp 186 89
= 8 168
imp 15318 89
all 15319
imp 15320 89
imp 15317 15321
all 15322
imp 206 15323
all 15324
imp 97 89
imp 15326 13944
all 15327
ind 206
mp 97 1504 2286
intro 15330
dne 15331
intro 15332
gen 15333
mp 15328 15329 15334
= 25 255
imp 15336 89
all 15337
imp 15338 89
spec 175 1 1504
spec 174 17 15340
imp 14001 494
spec 15342 1 1504
imp 750 6415
spec 175 17 1504
spec 15344 1 15345
mp 121 15346 1504
subst 6339 193 5 13163 15347
mp 1533 1504 15348
intro 15349
mp 459 15343 15350
mp 451 15341 15351
subst 13997 193 5 13163 15352
mp 15339 1504 15353
intro 15354
gen 15355
mp 196 15228 15356
intro 15357
dne 15358
mp 15321 1504 15359
intro 15360
spec 97 6 1504
subst 13927 0 1 15204 15362
mp 15321 1504 15363
intro 15364
mp 192 15361 15365
intro 15366
dne 15367
intro 15368
gen 15369
intro 15370
gen 15371
mp 15325 15335 15372
mp 207 15316 15373
intro 15374
= 193 0
imp 15376 89
= 6 193
imp 15378 89
all 15379
imp 15380 89
imp 15377 15381
imp 198 15382
all 15383
= 0 0
imp 15385 89
= 0 193
imp 15387 89
all 15388
imp 15389 89
imp 15386 15390
ind 198
refl 0
law 15393
mp 15385 1504 15394
intro 15395
dne 15396
intro 15397
mp 15391 15392 15398
= 193 193
spec 15379 1 1504
refl 193
law 15402
mp 15400 15401 15403
intro 15404
intro 15405
intro 15406
gen 15407
mp 15384 15399 15408
mp 199 15375 15409
intro 15410
mp 186 15213 1504
spec 110 1 1504
spec 109 5 15413
subst 2252 5 1 1504 2284
mp 2156 15414 15415
mp 204 15412 15416
mp 7700 7701 15417
intro 15418
intro 15419
gen 15420
gen 15421
mp 190 15411 15422
intro 15423
nz 1
law 15425
+ 5 193
= 15427 12368
+ 1 6
= 15429 12400
= 6 0
imp 15430 15431
+ 1 168
= 15433 13
= 168 5
imp 15434 15435
all 15436
spec 46 193 1504
spec 15437 0 15438
spec 15432 5 15439
+ 17 6
= 15441 1
= 1 12370
refl 12368
law 15444
subst 15443 12368 5 12374 15445
subst 12346 5 12368 15446 1504
+ 17 9943
= 15448 1
+ 17 216
= 15450 12356
spec 10031 51 10032
spec 15451 1 15452
subst 15449 11252 12343 12354 15453
= 15441 25
refl 15427
law 15456
subst 15455 193 216 12414 15457
subst 15442 11251 12343 15454 15458
subst 15442 12343 7 12389 15459
subst 15442 7 12368 15447 15460
mp 15428 15440 15461
mp 15376 15426 15462
mp 89 1504 15463
intro 15464
gen 15465
mp 179 1504 15466
intro 15467
dne 15468
intro 15469
gen 15470
mp 182 15424 15471
intro 15472
spec 14283 1 1504
= 4947 193
= 1 135
refl 25
law 15477
subst 15476 25 5 1504 15478
subst 2252 5 25 15479 2284
= 4947 1
+ 51 42
s 25
= 1 3983
= 3983 1
+ 42 51
+ 5 112
+ 15487 51
= 15488 1
+ 1 12347
spec 11253 17 11255
+ 1 12365
+ 5 1588
= 15493 8
refl 15492
law 15495
subst 15494 12365 12347 12775 15496
+ 15487 1
= 15498 10029
spec 22 17 9725
spec 15499 51 15500
subst 15489 15492 15490 15497 15501
subst 15489 15490 15482 15491 15502
s 42
= 1 15488
+ 42 0
s 15506
+ 15487 0
s 15508
= 15509 193
add0 42
law 15511
refl 15507
law 15513
subst 15510 15506 42 15512 15514
addS 42 0
law 15516
subst 15489 15507 15504 15515 15517
refl 15486
law 15519
subst 15505 15486 15504 15518 15520
= 3983 193
spec 7453 1 7454
refl 15483
law 15524
subst 15522 25 42 15523 15525
subst 15485 15504 15486 15521 15526
subst 15485 15486 15482 15503 15527
subst 15484 15483 15482 15528 15525
+ 1585 5
= 15530 1
+ 51 135
= 15532 216
refl 12356
law 15534
subst 15533 25 42 15523 15535
= 15264 15246
spec 11798 17 11799
spec 15537 1 15538
subst 15531 12356 15482 15536 15539
= 4947 13
refl 169
law 15542
subst 15541 168 12347 12790 15543
subst 15481 12355 15482 15540 15544
subst 15481 15482 15483 15529 15545
subst 15475 25 5 15480 15546
mp 170 15474 15547
intro 15548
mp 14285 1504 15549
intro 15550
gen 15551
mp 107 1504 15552
intro 15553
dne 15554
intro 15555
gen 15556
gen 15557
mp 176 15473 15558
intro 15559
+ 113 5
= 15561 18
= 10504 113
= 2232 112
imp 15563 15564
= 7131 8
= 7130 5
imp 15566 15567
all 15568
spec 40 113 1504
spec 15569 17 15570
spec 15565 5 15571
+ 2232 17
= 15573 1
+ 1 15487
+ 133 5
= 1 15576
= 15576 1
+ 17 127
+ 15579 5
= 15580 1
+ 5 1660
spec 32 112 10047
+ 17 2232
= 15584 25
refl 10029
law 15586
subst 15585 113 1660 2234 15587
+ 15579 1
+ 17 128
= 15589 15590
spec 9682 112 9683
spec 15591 1 15592
subst 15581 10029 15582 15588 15593
subst 15581 15582 15575 15583 15594
= 15576 13
spec 1590 5 1591
refl 159
law 15598
subst 15596 135 15487 15597 15599
subst 15578 15498 15575 15595 15600
subst 15577 159 15575 15601 15599
+ 1660 5
+ 1624 17
= 15604 1
+ 1 135
+ 5 133
= 15607 8
refl 15606
law 15609
subst 15608 135 15487 15597 15610
= 1625 10197
spec 22 112 9725
spec 15612 5 15613
subst 15605 15606 15575 15611 15614
= 15573 42
refl 15561
law 15617
subst 15616 113 1660 2234 15618
subst 15574 15603 15575 15615 15619
subst 15574 15575 159 15602 15620
subst 15574 159 18 1504 15621
mp 15562 15572 15622
mp 114 2231 15623
intro 15624
mp 132 1504 15625
intro 15626
gen 15627
mp 162 1504 15628
intro 15629
dne 15630
intro 15631
gen 15632
gen 15633
gen 15634
mp 167 15560 15635
intro 15636
* 268 112
+ 15638 1
= 15639 146
imp 15640 89
all 15641
imp 15642 89
* 627 127
+ 15644 1
= 15645 15638
imp 15646 89
all 15647
imp 15648 89
+ 10412 10283
+ 15638 15650
= 15651 146
spec 15647 15650 1504
+ 10437 64
+ 15644 15654
= 15655 10909
= 1 9565
refl 590
law 15658
subst 15657 590 127 1504 15659
subst 3214 127 590 15660 3216
* 9565 5
+ 10437 15662
+ 15644 15663
* 9565 1
= 15664 15665
= 1 2232
refl 113
law 15668
subst 15667 113 17 1504 15669
subst 1722 17 113 15670 2039
= 15664 1
+ 10412 10552
+ 9606 15673
+ 64 15674
* 590 113
* 9565 2232
= 1 15677
= 15677 1
+ 5 268
* 15680 1660
+ 17 627
* 15682 1624
= 15683 1
+ 64 10412
+ 9606 10552
+ 15685 15686
+ 10436 10437
* 127 627
+ 9625 15689
+ 15688 15690
= 15691 1
+ 10412 15686
+ 64 15693
+ 10437 15690
+ 10436 15695
= 15696 10455
+ 10437 9652
+ 9625 11783
= 15698 15699
spec 12834 9606 12835
spec 15700 10552 15701
refl 15694
law 15703
subst 15697 15693 15674 15702 15704
+ 15688 1
+ 10436 11783
= 15706 15707
spec 10572 10412 10573
spec 15708 15686 15709
subst 15692 15694 15675 15705 15710
* 5 1660
* 268 1660
+ 15712 15713
* 17 1624
* 627 1624
+ 15715 15716
= 15717 1
+ 15685 15713
+ 15688 15716
= 15720 15706
= 15716 1
+ 9940 15638
+ 10256 15644
= 15724 1
+ 9606 15638
+ 9625 15644
= 15727 9652
spec 10263 112 10264
refl 15726
law 15730
subst 15728 15638 10552 15729 15731
+ 1 15644
= 15724 15733
refl 15723
law 15735
subst 15734 9940 9606 10265 15736
subst 15725 15726 15686 15732 15737
* 627 8
+ 10256 10262
= 15739 15740
* 634 8
* 634 5
+ 15743 12978
= 15742 15744
all 15745
spec 74 268 1504
spec 15746 1 15747
spec 15741 112 15748
subst 15722 15723 15686 15738 15749
refl 15719
law 15751
subst 15721 15713 15686 15750 15752
+ 1 15716
= 15717 15754
= 15715 1
+ 59 10412
+ 69 10437
= 15758 12654
refl 15757
law 15760
subst 15759 59 64 11843 15761
spec 9792 1 9793
spec 72 112 15763
subst 15756 15757 15685 15762 15764
refl 15714
law 15766
subst 15755 15712 15685 15765 15767
subst 15718 15719 15687 15753 15768
* 15682 1
+ 70 10262
= 15770 15771
* 135 1
+ 425 59
= 15773 15774
all 15775
spec 80 5 1504
spec 15776 268 15777
spec 15772 1660 15778
subst 15684 15714 15687 15769 15779
subst 15684 15687 15675 15711 15780
* 15680 113
* 15682 2232
= 15783 15770
refl 15782
law 15785
subst 15784 113 1660 2234 15786
* 1 2232
= 15677 15788
spec 9886 5 9887
refl 15676
law 15791
subst 15789 590 15680 15790 15792
subst 15679 15782 15681 15787 15793
subst 15679 15681 15675 15781 15794
subst 15678 15676 15675 15795 15792
+ 9606 10412
+ 64 15797
+ 10552 15798
+ 9625 10437
+ 10436 15800
+ 15689 15801
= 15802 1
+ 10552 15797
+ 64 15804
+ 15689 15800
+ 10436 15806
= 15807 10455
= 15806 1
+ 10552 10412
+ 9606 15810
+ 15689 10437
+ 9625 15812
= 15813 9652
+ 15689 1
+ 1 15689
= 15815 15816
spec 15 10552 1504
spec 15817 10412 15818
refl 15811
law 15820
subst 15814 15810 15673 15819 15821
+ 15689 9652
+ 9625 15815
= 15823 15824
* 268 634
+ 15826 8
+ 15826 1
+ 5 15828
= 15827 15829
all 15830
spec 34 10552 1504
spec 15831 9606 15832
spec 15825 10412 15833
subst 15809 15811 15674 15822 15834
refl 15805
law 15836
subst 15808 15804 15674 15835 15837
+ 15689 10455
+ 10436 15815
= 15839 15840
spec 15831 64 15832
spec 15841 15797 15842
subst 15803 15805 15675 15838 15843
* 590 1
+ 10412 15845
+ 10552 15846
+ 15689 15663
= 15848 15815
= 15663 1
+ 64 9606
+ 10412 15851
+ 10436 9625
+ 10437 15853
= 15854 1
+ 10412 9606
+ 64 15856
+ 10437 9625
+ 10436 15858
= 15859 10455
spec 12655 9606 12656
refl 15857
law 15862
subst 15860 15856 15797 15861 15863
+ 10437 10455
= 15865 15707
spec 12834 64 12835
spec 15866 9606 15867
subst 15855 15857 15798 15864 15868
= 15663 11783
= 15662 1
* 15680 1
* 15682 5
= 15873 1
+ 59 9940
+ 69 10256
= 15876 1
+ 64 9940
+ 10436 10256
= 15879 10455
refl 15878
law 15881
subst 15880 9940 9606 10265 15882
= 15876 10269
refl 15875
law 15885
subst 15884 59 64 11843 15886
subst 15877 15878 15851 15883 15887
spec 15772 1 15778
subst 15874 15875 15851 15888 15889
= 15662 64
refl 15845
law 15892
subst 15891 590 15680 15790 15893
subst 15871 15872 15851 15890 15894
refl 15846
law 15896
subst 15870 15845 15851 15895 15897
subst 15850 15852 15798 15869 15898
refl 15847
law 15900
subst 15849 15846 15798 15899 15901
+ 1 15663
= 15664 15903
+ 15638 15846
refl 15905
law 15906
subst 15904 15638 10552 15729 15907
subst 15672 15847 15799 15902 15908
subst 15672 15799 15675 15844 15909
subst 15672 15675 15676 15796 15910
subst 15666 113 17 15671 15911
subst 15656 590 127 15661 15912
mp 15652 15653 15913
intro 15914
mp 15649 1504 15915
intro 15916
gen 15917
mp 116 1504 15918
intro 15919
dne 15920
mp 15643 1504 15921
intro 15922
gen 15923
mp 131 1504 15924
intro 15925
dne 15926
intro 15927
intro 15928
gen 15929
gen 15930
gen 15931
gen 15932
mp 158 15637 15933
intro 15934
+ 4914 1
= 15936 133
imp 15937 89
all 15938
imp 15939 89
+ 4933 1
= 15941 4914
imp 15942 89
all 15943
imp 15944 89
+ 4914 8
= 15946 133
spec 15943 8 1504
+ 4933 18
= 15949 1660
+ 9565 1
= 15949 15951
= 15949 1
+ 5 2765
+ 1 15954
+ 590 113
+ 9565 2232
= 1 15957
= 15957 1
+ 15680 1660
+ 15682 1624
= 15961 1
+ 1 2765
+ 5 15963
spec 32 2765 10047
+ 268 1660
+ 5 15966
+ 627 1624
+ 17 15968
= 15969 25
= 15968 1
+ 1 4914
+ 5 4933
= 15973 8
spec 9886 112 9887
refl 15972
law 15976
subst 15974 4914 2765 15975 15977
+ 627 8
+ 5 7189
= 15979 15980
+ 634 8
+ 5 7204
= 15982 15983
all 15984
spec 34 268 1504
spec 15985 1 15986
spec 15981 112 15987
subst 15971 15972 15963 15978 15988
refl 15967
law 15990
subst 15970 15966 15963 15989 15991
+ 15682 1
+ 17 7189
= 15993 15994
spec 9682 268 9683
spec 15995 1660 15996
subst 15962 15967 15964 15992 15997
subst 15962 15964 15955 15965 15998
+ 15680 113
+ 15682 2232
= 16001 15993
refl 16000
law 16003
subst 16002 113 1660 2234 16004
+ 1 2232
= 15957 16006
refl 15956
law 16008
subst 16007 590 15680 15790 16009
subst 15959 16000 15960 16005 16010
subst 15959 15960 15955 15999 16011
subst 15958 15956 15955 16012 16009
+ 2765 13
+ 127 627
+ 16015 6449
= 16016 1
+ 1 15680
+ 112 16018
+ 5 15682
+ 127 16020
= 16021 1
+ 112 15680
+ 1 16023
+ 127 15682
+ 5 16025
= 16026 8
+ 127 25
= 16028 15590
spec 10188 5 10189
spec 16029 268 16030
refl 16024
law 16032
subst 16027 16023 15954 16031 16033
spec 10198 15680 10199
subst 16022 16024 15955 16034 16035
+ 268 13
+ 112 16037
+ 627 6449
+ 127 16039
= 16040 128
= 16039 1
+ 1 590
+ 5 9565
= 16044 8
refl 16043
law 16046
subst 16045 590 15680 15790 16047
spec 15981 5 15987
subst 16042 16043 16018 16048 16049
refl 16038
law 16051
subst 16041 16037 16018 16050 16052
+ 16015 1
+ 127 7189
= 16054 16055
+ 590 1
= 16057 10185
all 16058
spec 23 112 1504
spec 16059 268 16060
spec 16056 13 16061
subst 16017 16038 16019 16053 16062
subst 16017 16019 15955 16036 16063
+ 2765 8
+ 16015 18
= 16066 16054
refl 16065
law 16068
subst 16067 8 13 9989 16069
+ 1 18
= 15949 16071
refl 15946
law 16073
subst 16072 4914 2765 15975 16074
subst 15953 16065 16014 16070 16075
subst 15953 16014 15955 16064 16076
subst 15953 15955 15956 16013 16077
subst 15952 113 17 15671 16078
subst 15950 590 127 15661 16079
mp 15947 15948 16080
intro 16081
mp 15945 1504 16082
intro 16083
gen 16084
mp 116 1504 16085
intro 16086
dne 16087
mp 15940 1504 16088
intro 16089
gen 16090
mp 131 1504 16091
intro 16092
dne 16093
intro 16094
intro 16095
gen 16096
gen 16097
gen 16098
gen 16099
mp 145 15935 16100
intro 16101
= 10196 17
spec 14195 8 1504
+ 268 18
= 16105 1
= 16105 13
= 1 7130
subst 16108 2232 112 1504 7265
subst 3219 112 2232 16109 3457
+ 1 1624
+ 7130 5
= 1 16112
= 16112 1
+ 1634 5
= 16115 1
+ 5 1589
spec 32 127 10047
+ 17 590
= 16119 25
spec 9956 1 9957
refl 10197
law 16122
subst 16120 128 1589 16121 16123
+ 17 1668
= 1639 16125
spec 9682 127 9683
spec 16126 1 16127
subst 16116 10197 16117 16124 16128
subst 16116 16117 16111 16118 16129
= 16112 13
spec 9956 5 9957
refl 10504
law 16133
subst 16131 2232 1624 16132 16134
subst 16114 1625 16111 16130 16135
subst 16113 10504 16111 16136 16134
+ 127 13
+ 268 6449
= 16139 1
+ 5 7130
= 16141 8
refl 16006
law 16143
subst 16142 2232 1624 16132 16144
all 15981
spec 34 127 1504
spec 16146 1 16147
spec 10187 5 16148
subst 16140 16006 16111 16145 16149
= 16105 1668
refl 10196
law 16152
subst 16151 8 13 9989 16153
subst 16106 16138 16111 16150 16154
subst 16106 16111 10504 16137 16155
subst 16107 2232 112 16110 16156
subst 16106 113 17 15671 16157
mp 16103 16104 16158
intro 16159
mp 14197 1504 16160
intro 16161
gen 16162
mp 116 1504 16163
intro 16164
dne 16165
mp 9250 1504 16166
intro 16167
gen 16168
mp 116 1504 16169
intro 16170
dne 16171
intro 16172
intro 16173
gen 16174
gen 16175
gen 16176
mp 126 16102 16177
intro 16178
= 12368 1
spec 106 0 1504
= 12370 1
subst 16182 5 1 1504 12374
mp 16180 16181 16183
intro 16184
intro 16185
gen 16186
gen 16187
mp 111 16179 16188
intro 16189
= 12395 193
spec 100 51 1504
= 1 6
subst 16193 193 216 12414 15403
subst 12399 216 193 16194 12397
mp 16191 16192 16195
intro 16196
gen 16197
mp 103 16190 16198
intro 16199
spec 95 1 1504
spec 3 1 1504
mp 3 16201 16202
intro 16203
gen 16204
mp 98 16200 16205
intro 16206
= 12400 1
spec 90 0 1504
mp 16208 16209 12404
intro 16210
gen 16211
mp 93 16207 16212
intro 16213
* 69 193
* 5 193
* 17 16216
= 16215 16217
imp 84 16218
all 16219
* 59 0
* 1 0
* 5 16222
= 16221 16223
ind 84
* 69 0
= 16226 1
* 5 0
* 17 0
= 16229 70
= 1 16228
mul0 1
law 16232
refl 16222
law 16234
subst 16231 16222 0 16233 16235
refl 16228
law 16237
subst 16230 0 16222 16236 16238
= 1 16229
mul0 5
law 16241
subst 16240 16228 0 16242 16238
subst 15198 16228 16223 16239 16243
mul0 59
law 16245
subst 16227 0 16223 16244 16246
mp 16224 16225 16247
* 479 6
= 16249 1
+ 82 69
* 479 5
+ 16252 479
= 16253 1
+ 83 69
+ 13085 479
= 16256 1
+ 59 5
* 17 16258
+ 69 17
* 112 16260
= 16261 425
* 17 6
= 1 16263
mulS 5 1
law 16265
refl 16216
law 16267
subst 16264 16216 16258 16266 16268
refl 16259
law 16270
subst 16262 16258 16216 16269 16271
= 1 16261
+ 69 1
* 112 16274
+ 13085 425
= 16275 16276
spec 10639 59 10640
spec 16277 5 16278
subst 16273 16259 16255 16279 16271
subst 16257 16259 16217 16272 16280
= 16253 12148
refl 16251
law 16283
subst 16282 82 83 1504 16284
subst 16254 16255 16217 16281 16285
mulS 69 1
law 16287
subst 16250 16251 16217 16286 16288
intro 16289
gen 16290
mp 16220 16248 16291
gen 16292
gen 16293
mp 87 16214 16294
intro 16295
* 3212 5
= 16297 1
* 1 18
* 5 3212
= 16300 1
+ 11751 64
+ 10412 10436
= 16303 1
+ 70 64
+ 148 10436
+ 148 1
= 16306 16307
spec 66 1 1504
spec 65 5 16309
refl 16305
law 16311
subst 16308 64 59 16310 16312
+ 1 10436
= 16303 16314
spec 65 17 16309
refl 16302
law 16317
subst 16315 11751 70 16316 16318
subst 16304 16305 77 16313 16319
* 5 113
+ 10412 59
= 16321 16322
spec 73 17 9829
spec 16323 5 16324
subst 16301 16302 77 16320 16325
* 3212 1
* 1 3212
= 16327 16328
spec 66 18 1504
spec 16329 1 16330
subst 16298 16299 77 16326 16331
gen 16332
gen 16333
gen 16334
mp 81 16296 16335
intro 16336
* 17 15427
* 17 193
+ 69 16339
= 16338 16340
imp 72 16341
all 16342
* 5 12400
+ 59 16228
= 16344 16345
ind 72
* 17 12368
= 16348 1
= 69 1
+ 59 0
+ 69 0
= 16352 16274
refl 16351
law 16354
subst 16353 0 16228 16243 16355
= 1 16352
add0 59
law 16358
subst 16357 16351 59 16359 16355
subst 16350 16351 16345 16356 16360
= 16348 70
refl 16344
law 16363
subst 16362 12400 1 12404 16364
subst 16349 59 16345 16361 16365
mp 16346 16347 16366
* 112 15441
= 16368 1
* 17 9
* 112 293
= 16371 1
+ 68 17
* 112 18
+ 16374 112
= 16375 1
+ 71 17
+ 479 148
+ 16378 112
= 16379 1
+ 70 17
+ 69 16381
+ 148 112
+ 479 16383
+ 479 1
= 16384 16385
* 112 6
= 1 16387
mulS 17 1
law 16389
refl 16339
law 16391
subst 16388 16339 16381 16390 16392
refl 16382
law 16394
subst 16386 16381 16339 16393 16395
+ 16378 1
+ 479 16307
= 16397 16398
+ 10407 5
+ 16400 1
+ 10407 8
= 16401 16402
all 16403
spec 23 69 1504
spec 16404 70 16405
spec 16399 17 16406
subst 16380 16382 16340 16396 16407
= 16375 1660
refl 16373
law 16410
subst 16409 68 71 1504 16411
subst 16376 16377 16340 16408 16412
mulS 17 8
law 16414
subst 16372 16373 16340 16413 16415
= 16368 425
addS 5 1
law 16418
refl 16338
law 16420
subst 16417 15427 9 16419 16421
subst 16369 16370 16340 16416 16422
intro 16423
gen 16424
mp 16343 16367 16425
gen 16426
gen 16427
mp 75 16337 16428
intro 16429
= 16216 14405
imp 65 16431
all 16432
= 16222 48
ind 65
= 16228 1
* 0 5
= 1 16437
spec 49 1 1504
refl 48
law 16440
subst 16438 48 0 16439 16441
subst 16436 0 48 16442 16233
mp 16434 16435 16443
= 16263 1
= 16260 1
+ 64 5
* 6 17
= 1 16448
spec 62 1 1504
spec 61 5 16450
refl 14405
law 16452
subst 16449 14405 16447 16451 16453
= 16260 42
refl 16258
law 16456
subst 16455 59 64 1504 16457
subst 16446 16447 14405 16454 16458
subst 16445 16258 14405 16459 16266
intro 16460
gen 16461
mp 16433 16444 16462
gen 16463
mp 67 16430 16464
intro 16465
* 6 193
+ 16216 193
= 16467 16468
imp 61 16469
all 16470
+ 16222 0
= 14527 16472
ind 61
= 14531 1
+ 16228 0
= 1 16476
add0 16222
law 16478
refl 16472
law 16480
subst 16477 16472 16222 16479 16481
subst 15198 16222 16472 16482 16236
subst 16475 0 16472 16483 14535
mp 16473 16474 16484
* 168 6
= 16486 1
+ 12619 168
= 16488 1
+ 60 6
+ 69 5
+ 16491 168
= 16492 1
+ 60 5
s 16494
+ 16491 17
s 16496
= 16497 1
+ 16258 1
s 16499
+ 16260 5
s 16501
= 16502 1
+ 16258 193
+ 16260 6
= 16505 15429
refl 16504
law 16507
subst 16506 16258 16216 16269 16508
= 1 16505
addS 16258 1
law 16511
subst 16510 16504 16500 16512 16508
subst 16503 16504 16468 16509 16513
= 16497 193
+ 16491 1
+ 16274 5
= 16516 16517
+ 573 1
+ 16385 5
= 16519 16520
all 16521
spec 29 59 1504
spec 16522 1 16523
spec 16518 5 16524
refl 16495
law 16526
subst 16515 16494 16499 16525 16527
subst 16498 16500 16468 16514 16528
addS 60 5
law 16530
subst 16493 16495 16468 16529 16531
= 16488 15433
subst 16533 58 60 1504 14653
subst 16489 16490 16468 16532 16534
mulS 6 1
law 16536
subst 16487 14651 16468 16535 16537
intro 16538
gen 16539
mp 16471 16485 16540
gen 16541
mp 63 16466 16542
intro 16543
* 51 193
= 16545 193
imp 56 16546
all 16547
* 51 0
= 16549 0
ind 56
mul0 51
law 16552
mp 16550 16551 16553
* 51 6
= 16555 1
+ 55 51
+ 223 51
= 16558 1
+ 55 0
s 16560
+ 223 0
s 16562
= 16563 1
s 55
= 224 193
refl 16565
law 16567
subst 16566 55 1 1504 16568
= 16563 193
add0 55
law 16571
refl 16561
law 16573
subst 16570 16560 55 16572 16574
subst 16564 16565 193 16569 16575
addS 55 0
law 16577
subst 16559 16561 193 16576 16578
mulS 51 1
law 16580
subst 16556 16557 193 16579 16581
intro 16582
gen 16583
mp 16548 16554 16584
mp 57 16544 16585
intro 16586
= 9775 1
+ 16222 1
+ 16228 5
= 16590 1
= 16590 13
refl 16589
law 16593
subst 16592 16222 0 16233 16594
subst 16591 2 1 16202 16595
mulS 1 0
law 16597
subst 16588 16589 1 16596 16598
gen 16599
mp 54 16587 16600
intro 16601
* 0 193
= 16603 0
imp 49 16604
all 16605
* 0 0
= 16607 0
ind 49
mul0 0
law 16610
mp 16608 16609 16611
* 0 6
= 16613 1
+ 48 0
+ 16437 0
= 16616 1
add0 48
law 16618
subst 16617 48 0 1504 16619
mulS 0 1
law 16621
subst 16614 16615 0 16620 16622
intro 16623
gen 16624
mp 16606 16612 16625
mp 50 16602 16626
intro 16627
= 113 25
imp 16629 2998
= 128 8
= 127 5
imp 16631 16632
all 16633
spec 40 17 1504
spec 16634 5 16635
spec 16630 1 16636
= 135 1
= 15487 1
spec 14 5 12396
subst 16639 13 8 16640 1504
subst 16638 42 8 16641 15523
mp 36 16637 16642
intro 16643
gen 16644
gen 16645
gen 16646
mp 47 16628 16647
intro 16648
+ 17 193
= 16650 15427
imp 16651 37
imp 38 16652
all 16653
= 12368 12400
imp 16655 104
ind 38
subst 16182 12400 1 12404 1504
subst 2943 12368 1 16658 15446
intro 16659
mp 16656 16657 16660
= 15483 9
inj 25 8
law 16663
+ 112 6
= 16665 1
subst 16666 15427 9 16419 1504
= 1 16665
addS 17 1
law 16669
refl 16650
law 16671
subst 16668 16650 15483 16670 16672
subst 15485 16650 9 16667 16673
mp 16662 16664 16674
mp 36 1504 16675
intro 16676
intro 16677
gen 16678
mp 16654 16661 16679
gen 16680
gen 16681
mp 41 16649 16682
intro 16683
+ 112 18
= 16685 1
+ 3212 5
= 16687 1
+ 6449 1
+ 17 112
+ 16690 1
= 16691 10482
spec 9682 17 9683
spec 16692 1 16693
= 16687 13
spec 7453 5 7454
refl 19
law 16697
subst 16695 18 6449 16696 16698
subst 16688 16689 31 16694 16699
= 1 16687
+ 3212 1
= 16702 10481
spec 10506 5 10507
spec 16703 1 16704
subst 16701 19 20 16705 16698
subst 16686 19 31 16700 16706
gen 16707
gen 16708
gen 16709
mp 35 16684 16710
intro 16711
+ 17 13
+ 135 17
= 1 16714
spec 10506 1 10507
spec 9681 5 16716
refl 26
law 16718
subst 16715 26 16713 16717 16719
= 16685 113
refl 20
law 16722
subst 16721 8 13 9989 16723
subst 16686 16713 26 16720 16724
subst 16688 20 26 16725 16705
gen 16726
gen 16727
gen 16728
mp 30 16712 16729
intro 16730
+ 18 193
+ 17 15427
= 16732 16733
imp 21 16734
all 16735
+ 8 0
+ 5 12400
= 16737 16738
ind 21
+ 18 0
= 16741 1
= 18 25
= 1 12368
refl 12400
law 16745
subst 16744 12400 1 12404 16746
subst 16743 1 12400 16747 3529
add0 8
law 16749
subst 16742 8 16738 16748 16750
mp 16739 16740 16751
+ 3212 6
= 16753 1
s 19
s 16687
= 16756 1
s 20
s 16685
= 16759 1
+ 17 9
+ 112 293
= 16762 113
= 1 15441
subst 16764 15427 9 16419 15457
refl 16761
law 16766
subst 16763 9 15427 16765 16767
= 1 16762
addS 17 8
law 16770
subst 16769 16761 16758 16771 16767
subst 16760 16761 16733 16768 16772
= 16756 193
refl 16755
law 16775
subst 16774 19 20 1504 16776
subst 16757 16758 16733 16773 16777
addS 18 1
law 16779
subst 16754 16755 16733 16778 16780
intro 16781
gen 16782
mp 16736 16752 16783
gen 16784
gen 16785
mp 24 16731 16786
intro 16787
= 15427 12338
imp 14 16789
all 16790
= 12400 2
ind 14
+ 0 5
= 1 16794
refl 2
law 16796
subst 16795 2 1 16202 16797
subst 16180 1 2 16798 12404
mp 16792 16793 16799
= 293 1
s 13
= 1 12341
spec 11 1 1504
spec 10 5 16804
subst 16803 12338 16802 16805 12416
= 293 193
refl 9
law 16808
subst 16807 8 13 1504 16809
subst 16801 16802 12338 16806 16810
subst 15442 9 12338 16811 16419
intro 16812
gen 16813
mp 16791 16800 16814
gen 16815
mp 16 16788 16816
intro 16817
+ 6 193
s 15427
= 16819 16820
imp 10 16821
all 16822
+ 193 0
= 16824 12401
ind 10
+ 6 0
= 16827 1
subst 15378 1 12400 16747 15403
add0 193
law 16830
subst 16828 193 12401 16829 16831
mp 16825 16826 16832
+ 168 6
= 16834 1
s 7
s 12344
= 16837 1
s 9
s 293
= 16840 193
refl 16839
law 16842
subst 16841 9 15427 16765 16843
= 16837 193
refl 16836
law 16846
subst 16845 7 9 1504 16847
subst 16838 16839 16820 16844 16848
addS 6 1
law 16850
subst 16835 16836 16820 16849 16851
intro 16852
gen 16853
mp 16823 16833 16854
gen 16855
mp 12 16818 16856
intro 16857
+ 0 193
= 16859 193
imp 3 16860
all 16861
+ 0 0
= 16863 0
ind 3
add0 0
law 16866
mp 16864 16865 16867
+ 0 6
= 16869 1
s 2
s 16794
= 16872 193
refl 16871
law 16874
subst 16873 2 1 1504 16875
addS 0 1
law 16877
subst 16870 16871 193 16876 16878
intro 16879
gen 16880
mp 16862 16868 16881
mp 4 16858 16882"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 4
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 9 result1
    (link Peanis.Theory.pa target part1.rest 2 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 4 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 8 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n0))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2))))))))) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)))))))) :=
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
