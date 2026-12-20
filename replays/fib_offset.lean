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
+ 40 2
s 50
* 110 4
s 111
= 109 112
imp 113 8
all 114
imp 115 8
* 2 112
+ 117 39
= 12 118
imp 119 8
all 120
imp 121 8
imp 122 8
imp 116 123
imp 124 8
imp 125 8
imp 108 126
imp 127 8
imp 128 8
imp 38 129
imp 130 8
imp 131 8
imp 21 132
imp 133 8
imp 134 8
all 135
imp 136 8
imp 137 8
all 138
imp 139 8
v n9
+ 141 43
= 42 142
imp 143 8
all 144
imp 145 8
imp 146 104
all 147
all 148
all 149
v n6
+ 151 50
s 152
* 153 4
s 154
= 109 155
imp 156 8
all 157
imp 158 8
* 2 155
+ 160 39
= 12 161
imp 162 8
all 163
imp 164 8
imp 165 8
imp 159 166
imp 167 8
imp 168 8
imp 150 169
imp 170 8
imp 171 8
imp 38 172
imp 173 8
imp 174 8
imp 21 175
imp 176 8
imp 177 8
all 178
imp 179 8
imp 180 8
all 181
imp 182 8
+ 39 2
= 184 4
imp 185 8
all 186
imp 187 8
imp 183 188
all 189
all 190
imp 140 191
all 192
all 193"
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
+ 558 516
= 375 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 414
all 1526
all 1527
all 1528
+ 567 223
s 1530
* 1531 5
s 1532
= 419 1533
imp 1534 89
all 1535
imp 1536 89
* 1 1533
+ 1538 112
= 17 1539
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1537 1544
imp 1545 89
imp 1546 89
imp 1529 1547
imp 1548 89
imp 1549 89
imp 373 1550
imp 1551 89
imp 1552 89
imp 356 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 121
all 1562
imp 1520 1563
all 1564
+ 655 0
= 375 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 414
all 1571
all 1572
all 1573
+ 225 0
s 1575
* 1576 5
s 1577
= 419 1578
imp 1579 89
all 1580
imp 1581 89
* 1 1578
+ 1583 112
= 17 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1582 1589
imp 1590 89
imp 1591 89
imp 1574 1592
imp 1593 89
imp 1594 89
imp 373 1595
imp 1596 89
imp 1597 89
imp 356 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 108
all 1607
ind 1520
= 17 1
imp 1610 121
hyp
spec 110 5 1612
spec 1611 1 1613
= 419 570
imp 1615 89
all 1616
imp 1617 89
+ 575 112
= 17 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1618 1624
imp 1625 89
imp 1626 89
imp 566 1627
imp 1628 89
imp 1629 89
imp 373 1630
imp 1631 89
imp 1632 89
imp 356 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 1610
imp 1397 1642
v n10
= 375 1644
imp 1645 89
all 1646
imp 1647 89
imp 1648 414
all 1649
all 1650
all 1651
* 516 5
s 1653
= 224 1654
imp 1655 89
all 1656
imp 1657 89
* 1 1654
+ 1659 127
= 17 1660
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 1658 1665
imp 1666 89
imp 1667 89
imp 1652 1668
imp 1669 89
imp 1670 89
imp 373 1671
imp 1672 89
imp 1673 89
imp 356 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
= 419 1654
imp 1683 89
all 1684
imp 1685 89
+ 1659 112
= 17 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1686 1692
imp 1693 89
imp 1694 89
imp 1652 1695
imp 1696 89
imp 1697 89
imp 373 1698
imp 1699 89
imp 1700 89
imp 356 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 104
imp 1682 1710
all 1711
spec 724 17 1612
spec 1712 5 1713
spec 1643 1 1714
mp 693 1715 1612
= 375 567
imp 1717 89
all 1718
imp 1719 89
imp 1720 414
all 1721
all 1722
all 1723
* 246 5
s 1725
= 224 1726
imp 1727 89
all 1728
imp 1729 89
* 1 1726
+ 1731 127
= 17 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1730 1737
imp 1738 89
imp 1739 89
imp 1724 1740
imp 1741 89
imp 1742 89
imp 373 1743
imp 1744 89
imp 1745 89
imp 356 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
+ 17 0
add0 17
law 1756
subst 1754 1755 17 1757 1612
mp 720 1716 1758
mp 104 1614 1759
intro 1760
gen 1761
mp 1608 1609 1762
+ 1644 655
= 375 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 414
all 1769
all 1770
all 1771
+ 515 225
s 1773
* 1774 5
s 1775
= 419 1776
imp 1777 89
all 1778
imp 1779 89
* 1 1776
+ 1781 112
= 17 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 1780 1787
imp 1788 89
imp 1789 89
imp 1772 1790
imp 1791 89
imp 1792 89
imp 373 1793
imp 1794 89
imp 1795 89
imp 356 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
spec 1333 135 1612
= 128 17
imp 1808 89
all 1809
imp 1810 89
+ 225 1
= 1812 17
imp 1813 89
all 1814
imp 1815 89
= 1812 5
imp 1817 89
all 1818
imp 1819 89
imp 108 1820
imp 1816 1821
+ 567 1
= 1823 17
imp 1824 89
all 1825
imp 1826 89
= 1823 5
imp 1828 89
all 1829
imp 1830 89
imp 108 1831
imp 1827 1832
all 1833
spec 125 112 1612
spec 1834 1 1835
spec 1822 5 1836
v n11
+ 1838 558
= 375 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 414
all 1844
all 1845
all 1846
+ 655 567
s 1848
* 1849 5
s 1850
= 419 1851
imp 1852 89
all 1853
imp 1854 89
* 1 1851
+ 1856 112
= 17 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1855 1862
imp 1863 89
imp 1864 89
imp 1847 1865
imp 1866 89
imp 1867 89
imp 373 1868
imp 1869 89
imp 1870 89
imp 356 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 1820
spec 1880 1 1612
mp 1804 1881 1612
mp 1094 1837 1882
s 1764
= 375 1884
imp 1885 89
all 1886
imp 1887 89
imp 1888 414
all 1889
all 1890
all 1891
s 1774
* 1893 5
s 1894
= 224 1895
imp 1896 89
all 1897
imp 1898 89
* 1 1895
+ 1900 127
= 17 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1899 1906
imp 1907 89
imp 1908 89
imp 1892 1909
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
= 224 1851
imp 1924 89
all 1925
imp 1926 89
+ 1856 127
= 17 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1927 1933
imp 1934 89
imp 1935 89
imp 1847 1936
imp 1937 89
imp 1938 89
imp 373 1939
imp 1940 89
imp 1941 89
imp 356 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
s 1839
= 375 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 414
all 1956
all 1957
all 1958
s 1849
* 1960 5
s 1961
= 419 1962
imp 1963 89
all 1964
imp 1965 89
* 1 1962
+ 1967 112
= 17 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1966 1973
imp 1974 89
imp 1975 89
imp 1959 1976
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
imp 1990 108
imp 1950 1991
v n12
+ 1993 1644
= 375 1994
imp 1995 89
all 1996
imp 1997 89
imp 1998 414
all 1999
all 2000
all 2001
s 1478
* 2003 5
s 2004
= 224 2005
imp 2006 89
all 2007
imp 2008 89
* 1 2005
+ 2010 127
= 17 2011
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 2009 2016
imp 2017 89
imp 2018 89
imp 2002 2019
imp 2020 89
imp 2021 89
imp 373 2022
imp 2023 89
imp 2024 89
imp 356 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
s 1994
= 375 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 414
all 2039
all 2040
all 2041
s 2003
* 2043 5
s 2044
= 419 2045
imp 2046 89
all 2047
imp 2048 89
* 1 2045
+ 2050 112
= 17 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 2049 2056
imp 2057 89
imp 2058 89
imp 2042 2059
imp 2060 89
imp 2061 89
imp 373 2062
imp 2063 89
imp 2064 89
imp 356 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 108
imp 2033 2074
all 2075
spec 1476 133 1612
spec 2076 1 2077
spec 1992 5 2078
mp 1804 2079 1612
= 1370 1726
imp 2081 89
all 2082
imp 2083 89
+ 1731 225
= 17 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2084 2090
imp 2091 89
imp 2092 89
imp 1724 2093
imp 2094 89
imp 2095 89
imp 373 2096
imp 2097 89
imp 2098 89
imp 356 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
+ 127 168
s 133
+ 225 246
= 2110 1
+ 17 127
+ 51 2112
+ 225 112
s 2114
= 1 2115
= 2115 1
+ 2112 51
+ 112 225
+ 2119 51
= 2120 1
+ 51 127
+ 17 2122
+ 112 341
+ 51 113
= 2124 2125
+ 127 8
+ 5 128
= 2127 2128
all 2129
spec 34 17 1612
spec 2130 51 2131
spec 2126 127 2132
+ 127 51
+ 17 2134
+ 225 51
+ 112 2136
= 2137 113
+ 1 225
= 1812 2139
spec 15 127 1612
spec 2140 51 2141
refl 2135
law 2143
subst 2138 2134 2122 2142 2144
+ 2119 1
+ 112 1812
= 2146 2147
+ 127 5
+ 2149 1
= 2150 2127
all 2151
spec 23 17 1612
spec 2152 127 2153
spec 2148 51 2154
subst 2121 2135 2123 2145 2155
subst 2121 2123 2113 2133 2156
s 2112
= 1 2120
+ 2112 0
s 2160
+ 2119 0
s 2162
= 2163 193
add0 2112
law 2165
refl 2161
law 2167
subst 2164 2160 2112 2166 2168
addS 2112 0
law 2170
subst 2121 2161 2158 2169 2171
refl 2118
law 2173
subst 2159 2118 2158 2172 2174
= 2115 193
spec 2140 17 2141
refl 2109
law 2178
subst 2176 133 2112 2177 2179
subst 2117 2158 2118 2175 2180
subst 2117 2118 2113 2157 2181
subst 2116 2109 2113 2182 2179
+ 51 17
+ 127 2184
+ 51 112
+ 225 2186
= 2187 1
+ 51 133
+ 51 2114
= 2190 341
refl 2189
law 2192
subst 2191 133 2112 2177 2193
+ 225 341
+ 51 1812
= 2195 2196
+ 567 8
+ 5 1823
= 2198 2199
all 2200
spec 34 127 1612
spec 2201 51 2202
spec 2197 17 2203
subst 2188 2189 2113 2194 2204
= 2110 1812
= 246 1
+ 17 51
+ 1 112
= 113 2209
spec 15 17 1612
spec 2210 51 2211
+ 112 51
= 1 2213
= 2213 1
s 1755
+ 112 0
s 2217
= 2218 193
refl 2216
law 2220
subst 2219 1755 17 1757 2221
addS 17 0
law 2223
subst 2215 2216 168 2222 2224
refl 2208
law 2226
subst 2214 2208 168 2225 2227
subst 2207 2208 2184 2212 2228
refl 2108
law 2230
subst 2206 168 2184 2229 2231
subst 2111 2185 2113 2205 2232
subst 2111 2113 2109 2183 2233
subst 2107 2108 2109 2234 1612
mp 1923 2080 2235
mp 204 1883 2236
mp 1811 1612 2237
intro 2238
gen 2239
mp 1806 1807 2240
intro 2241
dne 2242
intro 2243
gen 2244
intro 2245
gen 2246
mp 1565 1763 2247
intro 2248
gen 2249
gen 2250
intro 2251
= 17 0
imp 2253 89
= 112 193
imp 2255 89
all 2256
spec 198 17 1612
mp 2254 2258 1612
spec 1333 1 1612
spec 130 1 1612
= 2149 1
= 1 112
= 1370 529
imp 2264 89
all 2265
imp 2266 89
+ 534 225
= 17 2268
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
imp 2267 2273
imp 2274 89
imp 2275 89
imp 525 2276
imp 2277 89
imp 2278 89
imp 373 2279
imp 2280 89
imp 2281 89
imp 356 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
+ 568 1
= 2291 1223
imp 2292 89
all 2293
imp 2294 89
+ 1228 567
= 17 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2295 2301
imp 2302 89
imp 2303 89
imp 1221 2304
imp 2305 89
imp 2306 89
imp 373 2307
imp 2308 89
imp 2309 89
imp 356 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
+ 516 1
= 2319 736
imp 2320 89
all 2321
imp 2322 89
+ 741 515
= 17 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2323 2329
imp 2330 89
imp 2331 89
imp 733 2332
imp 2333 89
imp 2334 89
imp 373 2335
imp 2336 89
imp 2337 89
imp 356 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
= 419 1266
imp 2347 89
all 2348
imp 2349 89
+ 1271 112
= 17 2351
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 2350 2356
imp 2357 89
imp 2358 89
imp 1260 2359
imp 2360 89
imp 2361 89
imp 373 2362
imp 2363 89
imp 2364 89
imp 356 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
+ 5 127
= 1 2374
imp 2373 2375
imp 2346 2376
imp 693 2377
= 1370 1654
imp 2379 89
all 2380
imp 2381 89
+ 1659 225
= 17 2383
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
imp 2382 2388
imp 2389 89
imp 2390 89
imp 1652 2391
imp 2392 89
imp 2393 89
imp 373 2394
imp 2395 89
imp 2396 89
imp 356 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
s 1644
= 375 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 414
all 2411
all 2412
all 2413
* 517 5
s 2415
= 224 2416
imp 2417 89
all 2418
imp 2419 89
* 1 2416
+ 2421 127
= 17 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2420 2427
imp 2428 89
imp 2429 89
imp 2414 2430
imp 2431 89
imp 2432 89
imp 373 2433
imp 2434 89
imp 2435 89
imp 356 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
s 2406
= 375 2445
imp 2446 89
all 2447
imp 2448 89
imp 2449 414
all 2450
all 2451
all 2452
s 517
* 2454 5
s 2455
= 419 2456
imp 2457 89
all 2458
imp 2459 89
* 1 2456
+ 2461 112
= 17 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 2460 2467
imp 2468 89
imp 2469 89
imp 2453 2470
imp 2471 89
imp 2472 89
imp 373 2473
imp 2474 89
imp 2475 89
imp 356 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 1465
imp 2444 2485
imp 2405 2486
all 2487
all 2488
spec 1471 5 1612
spec 2489 1 2490
spec 1469 112 2491
spec 2378 17 2492
mp 1330 2493 1612
= 2319 1726
imp 2495 89
all 2496
imp 2497 89
+ 1731 515
= 17 2499
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
imp 2498 2504
imp 2505 89
imp 2506 89
imp 1724 2507
imp 2508 89
imp 2509 89
imp 373 2510
imp 2511 89
imp 2512 89
imp 356 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
subst 2521 127 6 1612 1612
mp 2318 2494 2522
= 2291 1726
imp 2524 89
all 2525
imp 2526 89
+ 1731 567
= 17 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2527 2533
imp 2534 89
imp 2535 89
imp 1724 2536
imp 2537 89
imp 2538 89
imp 373 2539
imp 2540 89
imp 2541 89
imp 356 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
s 6
= 226 193
refl 223
law 2553
subst 2552 127 6 1612 2554
subst 2550 223 2551 2555 1612
mp 2290 2523 2556
refl 17
law 2558
subst 2263 17 2209 2557 2559
+ 1 127
= 128 2561
spec 15 112 1612
spec 2562 1 2563
subst 2262 2209 17 2560 2564
mp 114 2261 2565
intro 2566
mp 132 1612 2567
intro 2568
gen 2569
mp 1332 2260 2570
intro 2571
dne 2572
mp 117 1612 2573
intro 2574
gen 2575
mp 2257 2259 2576
intro 2577
dne 2578
mp 108 1612 2579
intro 2580
= 1 17
= 224 343
imp 2583 89
all 2584
imp 2585 89
+ 348 127
= 17 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 2586 2592
imp 2593 89
imp 2594 89
imp 418 2595
imp 2596 89
imp 2597 89
imp 373 2598
imp 2599 89
imp 2600 89
imp 356 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
spec 447 5 1612
subst 2107 17 0 1612 1612
mp 2609 2610 2611
refl 5
law 2613
subst 2582 5 0 2612 2614
spec 97 1 1612
subst 204 0 5 2615 2616
mp 108 1612 2617
intro 2618
mp 2254 2581 2619
intro 2620
dne 2621
intro 2622
intro 2623
gen 2624
gen 2625
gen 2626
mp 1477 2252 2627
intro 2628
+ 225 127
s 2630
+ 2631 1
= 2632 1436
imp 2633 89
all 2634
imp 2635 89
+ 1441 2630
= 17 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 2636 2642
imp 2643 89
imp 2644 89
imp 1433 2645
imp 2646 89
imp 2647 89
imp 373 2648
imp 2649 89
imp 2650 89
imp 356 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
= 224 2456
imp 2660 89
all 2661
imp 2662 89
+ 2461 127
= 17 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2663 2669
imp 2670 89
imp 2671 89
imp 2453 2672
imp 2673 89
imp 2674 89
imp 373 2675
imp 2676 89
imp 2677 89
imp 356 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2484 104
imp 2686 2687
s 1838
s 2689
= 375 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 414
all 2695
all 2696
all 2697
s 1252
* 2699 5
s 2700
= 224 2701
imp 2702 89
all 2703
imp 2704 89
* 1 2701
+ 2706 127
= 17 2707
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
imp 2705 2712
imp 2713 89
imp 2714 89
imp 2698 2715
imp 2716 89
imp 2717 89
imp 373 2718
imp 2719 89
imp 2720 89
imp 356 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
= 419 2701
imp 2730 89
all 2731
imp 2732 89
+ 2706 112
= 17 2734
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 2733 2739
imp 2740 89
imp 2741 89
imp 2698 2742
imp 2743 89
imp 2744 89
imp 373 2745
imp 2746 89
imp 2747 89
imp 356 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 104
imp 2729 2757
all 2758
spec 724 374 1612
spec 2759 1 2760
spec 2688 18 2761
mp 1464 2762 1612
= 2291 1654
imp 2764 89
all 2765
imp 2766 89
+ 1659 567
= 17 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2767 2773
imp 2774 89
imp 2775 89
imp 1652 2776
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
= 419 2416
imp 2791 89
all 2792
imp 2793 89
+ 2421 112
= 17 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2794 2800
imp 2801 89
imp 2802 89
imp 2414 2803
imp 2804 89
imp 2805 89
imp 373 2806
imp 2807 89
imp 2808 89
imp 356 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
+ 567 112
s 2818
+ 2819 1
= 2820 2456
imp 2821 89
all 2822
imp 2823 89
+ 2461 2818
= 17 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2824 2830
imp 2831 89
imp 2832 89
imp 2453 2833
imp 2834 89
imp 2835 89
imp 373 2836
imp 2837 89
imp 2838 89
imp 356 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2817 2847
imp 2790 2848
= 375 1838
imp 2850 89
all 2851
imp 2852 89
imp 2853 414
all 2854
all 2855
all 2856
* 725 5
s 2858
= 224 2859
imp 2860 89
all 2861
imp 2862 89
* 1 2859
+ 2864 127
= 17 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2863 2870
imp 2871 89
imp 2872 89
imp 2857 2873
imp 2874 89
imp 2875 89
imp 373 2876
imp 2877 89
imp 2878 89
imp 356 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
= 375 2689
imp 2888 89
all 2889
imp 2890 89
imp 2891 414
all 2892
all 2893
all 2894
* 1252 5
s 2896
= 419 2897
imp 2898 89
all 2899
imp 2900 89
* 1 2897
+ 2902 112
= 17 2903
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
imp 2901 2908
imp 2909 89
imp 2910 89
imp 2895 2911
imp 2912 89
imp 2913 89
imp 373 2914
imp 2915 89
imp 2916 89
imp 356 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
= 1337 2701
imp 2926 89
all 2927
imp 2928 89
+ 2706 1335
= 17 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2929 2935
imp 2936 89
imp 2937 89
imp 2698 2938
imp 2939 89
imp 2940 89
imp 373 2941
imp 2942 89
imp 2943 89
imp 356 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2925 2952
imp 2887 2953
all 2954
spec 1368 112 1612
spec 2955 17 2956
spec 2849 5 2957
mp 1397 2958 1612
mp 1424 2959 1612
mp 2659 2763 2960
intro 2961
intro 2962
intro 2963
gen 2964
gen 2965
gen 2966
gen 2967
mp 1472 2629 2968
intro 2969
= 1263 1436
imp 2971 89
all 2972
imp 2973 89
+ 1441 1261
= 17 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 2974 2980
imp 2981 89
imp 2982 89
imp 1433 2983
imp 2984 89
imp 2985 89
imp 373 2986
imp 2987 89
imp 2988 89
imp 356 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 1641 2998
imp 2999 89
imp 3000 89
all 3001
= 1263 2456
imp 3003 89
all 3004
imp 3005 89
+ 2461 1261
= 17 3007
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
imp 3006 3012
imp 3013 89
imp 3014 89
imp 2453 3015
imp 3016 89
imp 3017 89
imp 373 3018
imp 3019 89
imp 3020 89
imp 356 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 1709 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 638 3035
spec 1302 17 1612
spec 3036 1 3037
mp 791 3038 1612
s 2119
+ 3040 1
= 3041 2456
imp 3042 89
all 3043
imp 3044 89
+ 2461 2119
= 17 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3045 3051
imp 3052 89
imp 3053 89
imp 2453 3054
imp 3055 89
imp 3056 89
imp 373 3057
imp 3058 89
imp 3059 89
imp 356 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
= 419 2859
imp 3069 89
all 3070
imp 3071 89
+ 2864 112
= 17 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
imp 3072 3078
imp 3079 89
imp 3080 89
imp 2857 3081
imp 3082 89
imp 3083 89
imp 373 3084
imp 3085 89
imp 3086 89
imp 356 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 104
imp 2887 3096
all 3097
spec 724 112 1612
spec 3098 1 3099
spec 1711 17 3100
mp 1641 1612 1612
intro 3102
intro 3103
mp 2999 1612 3104
intro 3105
dne 3106
mp 1641 3101 3107
mp 1397 3108 1612
mp 2997 1612 1612
intro 3110
intro 3111
mp 2999 1612 3112
intro 3113
dne 3114
subst 3068 1 17 3109 3115
mp 2659 1612 3116
intro 3117
gen 3118
mp 3002 3039 3119
intro 3120
dne 3121
intro 3122
intro 3123
gen 3124
gen 3125
gen 3126
mp 1369 2970 3127
intro 3128
imp 1333 1306
all 3130
imp 446 89
all 3132
imp 3133 89
ind 1333
spec 3132 0 1612
mp 815 3136 1612
intro 3137
mp 3134 3135 3138
spec 1306 1 1612
intro 3140
gen 3141
mp 3131 3139 3142
mp 1334 3129 3143
intro 3144
imp 557 89
all 3146
imp 3147 89
imp 1306 3148
all 3149
imp 483 89
all 3151
imp 3152 89
ind 1306
spec 3151 51 1612
mp 830 3155 1612
intro 3156
mp 3153 3154 3157
imp 2373 89
all 3159
imp 3160 89
imp 3002 89
imp 791 3162
spec 1302 5 1612
spec 3163 1 3164
mp 1251 3165 1612
imp 1464 89
all 3167
imp 3168 89
spec 3167 13 1612
mp 1294 1612 1612
intro 3171
intro 3172
mp 1296 1612 3173
intro 3174
dne 3175
mp 1294 3170 3176
intro 3177
mp 3169 1612 3178
intro 3179
gen 3180
mp 1299 3166 3181
intro 3182
dne 3183
mp 3161 1612 3184
intro 3185
gen 3186
mp 1305 1612 3187
intro 3188
dne 3189
intro 3190
gen 3191
mp 3150 3158 3192
mp 1307 3145 3193
intro 3194
= 3041 1436
imp 3196 89
all 3197
imp 3198 89
+ 1441 2119
= 17 3200
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 3199 3205
imp 3206 89
imp 3207 89
imp 1433 3208
imp 3209 89
imp 3210 89
imp 373 3211
imp 3212 89
imp 3213 89
imp 356 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
imp 1641 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
+ 112 567
s 3229
+ 3230 1
= 3231 2456
imp 3232 89
all 3233
imp 3234 89
+ 2461 3229
= 17 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3235 3241
imp 3242 89
imp 3243 89
imp 2453 3244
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
imp 1709 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
* 226 17
s 3265
= 7 3266
imp 3267 89
all 3268
imp 3269 89
* 1 3266
+ 3271 5
= 112 3272
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
imp 3270 3277
imp 3278 89
imp 3279 89
all 3280
= 225 285
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 283 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
all 3291
spec 513 5 1612
spec 3292 1 3293
spec 511 112 3294
+ 112 515
s 3296
+ 3297 1
= 3298 2701
imp 3299 89
all 3300
imp 3301 89
+ 2706 3296
= 17 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3302 3308
imp 3309 89
imp 3310 89
imp 2698 3311
imp 3312 89
imp 3313 89
imp 373 3314
imp 3315 89
imp 3316 89
imp 356 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 3095 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
spec 3329 1 1612
= 127 349
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 347 3337
imp 3338 89
= 127 366
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 364 3344
imp 3345 89
= 515 314
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 312 3351
imp 3352 89
= 515 387
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 385 3358
imp 3359 89
= 515 405
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 403 3365
imp 3366 89
imp 3360 3367
imp 3353 3368
imp 562 3369
all 3370
all 3371
all 3372
= 169 570
imp 3374 89
all 3375
imp 3376 89
+ 575 17
= 127 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 3377 3383
imp 3384 89
imp 3385 89
imp 3373 3386
imp 3387 89
imp 3388 89
imp 3346 3389
imp 3390 89
imp 3391 89
imp 3339 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
spec 1707 17 1612
* 51 17
s 3399
= 341 3400
imp 3401 89
all 3402
imp 3403 89
* 1 3400
+ 3405 0
= 112 3406
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 3404 3411
imp 3412 89
* 357 17
s 3414
= 358 3415
imp 3416 89
all 3417
imp 3418 89
* 1 3415
+ 3420 51
= 112 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 3419 3426
imp 3427 89
= 169 934
imp 3429 89
all 3430
imp 3431 89
* 1 934
+ 3433 17
= 567 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 3432 3439
imp 3440 89
* 374 225
s 3442
= 7 3443
imp 3444 89
all 3445
imp 3446 89
* 1 3443
+ 3448 5
= 567 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3447 3454
imp 3455 89
* 397 225
s 3457
= 396 3458
imp 3459 89
all 3460
imp 3461 89
* 1 3458
+ 3463 18
= 567 3464
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 3462 3469
imp 3470 89
imp 3456 3471
imp 3441 3472
imp 659 3473
all 3474
all 3475
all 3476
imp 3477 3280
imp 3478 89
imp 3479 89
imp 3428 3480
imp 3481 89
imp 3482 89
imp 3413 3483
imp 3484 89
spec 3395 5 1612
mp 3413 1612 1612
mp 3428 1612 1612
+ 526 1
= 3489 599
imp 3490 89
all 3491
imp 3492 89
* 223 567
s 3494
= 419 3495
imp 3496 89
all 3497
imp 3498 89
* 1 3495
+ 3500 112
= 515 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3499 3506
imp 3507 89
* 526 567
s 3509
= 7 3510
imp 3511 89
all 3512
imp 3513 89
* 1 3510
+ 3515 5
= 515 3516
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
imp 3514 3521
imp 3522 89
s 135
+ 3524 1
* 527 567
s 3526
= 3525 3527
imp 3528 89
all 3529
imp 3530 89
* 1 3527
+ 3532 135
= 515 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 3531 3538
imp 3539 89
imp 3523 3540
imp 3508 3541
imp 3493 3542
+ 734 1
= 3544 2406
imp 3545 89
all 3546
imp 3547 89
* 226 515
s 3549
= 169 3550
imp 3551 89
all 3552
imp 3553 89
* 1 3550
+ 3555 17
= 655 3556
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
imp 3554 3561
imp 3562 89
* 734 515
s 3564
= 7 3565
imp 3566 89
all 3567
imp 3568 89
* 1 3565
+ 3570 5
= 655 3571
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 3569 3576
imp 3577 89
* 1264 515
s 3579
= 396 3580
imp 3581 89
all 3582
imp 3583 89
* 1 3580
+ 3585 18
= 655 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 3584 3591
imp 3592 89
imp 3578 3593
imp 3563 3594
imp 3548 3595
all 3596
* 246 655
s 3598
= 169 3599
imp 3600 89
all 3601
imp 3602 89
* 1 3599
+ 3604 17
= 558 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3603 3610
imp 3611 89
* 374 655
s 3613
= 7 3614
imp 3615 89
all 3616
imp 3617 89
* 1 3614
+ 3619 5
= 558 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3618 3625
imp 3626 89
* 397 655
s 3628
= 396 3629
imp 3630 89
all 3631
imp 3632 89
* 1 3629
+ 3634 18
= 558 3635
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 3633 3640
imp 3641 89
imp 3627 3642
imp 3612 3643
imp 2891 3644
all 3645
all 3646
spec 3647 17 1612
spec 3597 5 3648
spec 3543 1 3649
+ 655 1
= 3651 725
imp 3652 89
all 3653
imp 3654 89
= 3489 558
imp 3656 89
all 3657
imp 3658 89
+ 558 1
= 3660 5
imp 3661 89
all 3662
imp 3663 89
= 3489 5
imp 3665 89
all 3666
imp 3667 89
imp 3664 3668
imp 3659 3669
= 3544 17
imp 3671 89
all 3672
imp 3673 89
= 3544 5
imp 3675 89
all 3676
imp 3677 89
imp 108 3678
imp 3674 3679
all 3680
s 168
spec 125 3682 1612
spec 3681 515 3683
spec 3670 516 3684
mp 659 3685 1612
spec 102 515 1612
mp 3655 3686 3687
mp 729 3650 3688
mp 3441 3689 1612
mp 3456 3690 1612
intro 3691
intro 3692
intro 3693
gen 3694
gen 3695
gen 3696
mp 3477 1612 3697
mp 3279 3698 1612
intro 3699
mp 3479 3488 3700
intro 3701
mp 3482 3487 3702
intro 3703
mp 3485 3486 3704
intro 3705
mp 3397 3398 3706
intro 3707
mp 1709 1612 3708
= 169 1425
imp 3710 89
all 3711
imp 3712 89
imp 1061 292
imp 3713 3714
all 3715
all 3716
imp 3717 89
imp 3243 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
= 169 2445
imp 3726 89
all 3727
imp 3728 89
imp 3729 1157
all 3730
all 3731
imp 3732 89
imp 2741 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 1188 292
imp 1141 3742
all 3743
all 3744
imp 3745 89
imp 1137 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
all 3754
= 1644 1149
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 1147 3760
imp 3761 89
imp 3762 292
imp 1141 3763
all 3764
all 3765
imp 3766 89
imp 1137 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
all 3775
all 3776
spec 1172 17 1612
spec 3777 5 3778
spec 3755 526 3779
spec 3741 2209 3780
+ 127 515
s 3782
+ 3783 1
= 3784 2701
imp 3785 89
all 3786
imp 3787 89
+ 2706 3782
= 17 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3788 3794
imp 3795 89
imp 3796 89
imp 2698 3797
imp 3798 89
imp 3799 89
imp 373 3800
imp 3801 89
imp 3802 89
imp 356 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
s 1993
s 3812
= 375 3813
imp 3814 89
all 3815
imp 3816 89
imp 3817 414
all 3818
all 3819
all 3820
+ 225 655
s 3822
+ 3823 1
s 1425
* 3825 5
s 3826
= 3824 3827
imp 3828 89
all 3829
imp 3830 89
* 1 3827
+ 3832 3822
= 17 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 3831 3838
imp 3839 89
imp 3840 89
imp 3821 3841
imp 3842 89
imp 3843 89
imp 373 3844
imp 3845 89
imp 3846 89
imp 356 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
= 112 349
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 347 3860
imp 3861 89
= 112 366
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 364 3867
imp 3868 89
= 567 314
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 312 3874
imp 3875 89
= 567 387
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 385 3881
imp 3882 89
= 567 405
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 403 3888
imp 3889 89
imp 3883 3890
imp 3876 3891
imp 2694 3892
all 3893
all 3894
all 3895
= 112 3789
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 3788 3901
imp 3902 89
imp 3903 89
imp 3896 3904
imp 3905 89
imp 3906 89
imp 3869 3907
imp 3908 89
imp 3909 89
imp 3862 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
spec 3853 5 1612
spec 3913 1 1612
* 51 127
s 3918
= 341 3919
imp 3920 89
all 3921
imp 3922 89
* 1 3919
+ 3924 0
= 225 3925
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
imp 3923 3930
imp 3931 89
= 341 517
imp 3933 89
all 3934
imp 3935 89
= 341 1252
imp 3937 89
all 3938
imp 3939 89
* 51 225
s 3941
= 7 3942
imp 3943 89
all 3944
imp 3945 89
* 1 3942
+ 3947 5
= 567 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 3946 3953
imp 3954 89
= 7 3400
imp 3956 89
all 3957
imp 3958 89
+ 3405 5
= 112 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 3959 3965
imp 3966 89
imp 3955 3967
imp 3940 3968
spec 3716 0 1612
spec 3969 0 3970
spec 490 568 1612
mp 3936 3971 3972
mp 3932 3973 1612
mp 356 1612 3974
* 357 127
s 3976
= 358 3977
imp 3978 89
all 3979
imp 3980 89
* 1 3977
+ 3982 51
= 225 3983
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 3981 3988
imp 3989 89
= 358 517
imp 3991 89
all 3992
imp 3993 89
= 358 1252
imp 3995 89
all 3996
imp 3997 89
* 357 225
s 3999
= 7 4000
imp 4001 89
all 4002
imp 4003 89
* 1 4000
+ 4005 5
= 567 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
imp 4004 4011
imp 4012 89
= 7 3415
imp 4014 89
all 4015
imp 4016 89
+ 3420 5
= 112 4018
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
imp 4017 4023
imp 4024 89
imp 4013 4025
imp 3998 4026
spec 3716 51 1612
spec 4027 51 4028
= 341 516
imp 4030 89
all 4031
imp 4032 89
= 358 6
imp 4034 89
all 4035
imp 4036 89
imp 838 4037
spec 175 51 1612
spec 4038 568 4039
spec 490 567 1612
mp 4033 4040 4041
mp 3994 4029 4042
mp 3990 4043 1612
mp 373 1612 4044
= 17 558
imp 4046 89
* 397 515
s 4048
= 396 4049
imp 4050 89
all 4051
imp 4052 89
* 1 4049
+ 4054 18
= 655 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 4053 4060
imp 4061 89
+ 397 1
= 4063 2445
imp 4064 89
all 4065
imp 4066 89
+ 527 1
= 4068 2690
imp 4069 89
all 4070
imp 4071 89
* 527 655
s 4073
= 7 4074
imp 4075 89
all 4076
imp 4077 89
* 1 4074
+ 4079 5
= 558 4080
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
imp 4078 4085
imp 4086 89
* 527 225
s 4088
= 7 4089
imp 4090 89
all 4091
imp 4092 89
* 1 4089
+ 4094 5
= 567 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 4093 4100
imp 4101 89
imp 4087 4102
imp 4072 4103
= 169 3813
imp 4105 89
all 4106
imp 4107 89
* 168 558
s 4109
= 7 4110
imp 4111 89
all 4112
imp 4113 89
* 1 4110
+ 4115 5
= 1644 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
imp 4114 4121
imp 4122 89
imp 4123 1061
imp 4108 4124
all 4125
spec 4126 3682 1612
spec 4104 8 4127
= 4068 6
imp 4129 89
all 4130
imp 4131 89
imp 3668 4132
spec 175 3682 1612
spec 4133 599 4134
mp 2410 4135 1612
mp 4067 4128 4136
* 374 515
s 4138
= 7 4139
imp 4140 89
all 4141
imp 4142 89
* 1 4139
+ 4144 5
= 655 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 4143 4150
imp 4151 89
* 246 515
s 4153
= 169 4154
imp 4155 89
all 4156
imp 4157 89
* 1 4154
+ 4159 17
= 655 4160
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 4158 4165
imp 4166 89
= 3489 2689
imp 4168 89
all 4169
imp 4170 89
* 223 655
s 4172
= 419 4173
imp 4174 89
all 4175
imp 4176 89
* 1 4173
+ 4178 112
= 558 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 4177 4184
imp 4185 89
* 526 655
s 4187
= 7 4188
imp 4189 89
all 4190
imp 4191 89
* 1 4188
+ 4193 5
= 558 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4192 4199
imp 4200 89
= 3525 4074
imp 4202 89
all 4203
imp 4204 89
+ 4079 135
= 558 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 4205 4211
imp 4212 89
imp 4201 4213
imp 4186 4214
imp 4171 4215
= 3544 3812
imp 4217 89
all 4218
imp 4219 89
* 226 558
s 4221
= 169 4222
imp 4223 89
all 4224
imp 4225 89
* 1 4222
+ 4227 17
= 1644 4228
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
imp 4226 4233
imp 4234 89
* 734 558
s 4236
= 7 4237
imp 4238 89
all 4239
imp 4240 89
* 1 4237
+ 4242 5
= 1644 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 4241 4248
imp 4249 89
* 1264 558
s 4251
= 396 4252
imp 4253 89
all 4254
imp 4255 89
* 1 4252
+ 4257 18
= 1644 4258
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
imp 4256 4263
imp 4264 89
imp 4250 4265
imp 4235 4266
imp 4220 4267
all 4268
v n13
s 4270
= 375 4271
imp 4272 89
all 4273
imp 4274 89
* 246 1644
s 4276
= 169 4277
imp 4278 89
all 4279
imp 4280 89
* 1 4277
+ 4282 17
= 1838 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 4281 4288
imp 4289 89
* 374 1644
s 4291
= 7 4292
imp 4293 89
all 4294
imp 4295 89
* 1 4292
+ 4297 5
= 1838 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4296 4303
imp 4304 89
* 397 1644
s 4306
= 396 4307
imp 4308 89
all 4309
imp 4310 89
* 1 4307
+ 4312 18
= 1838 4313
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
imp 4311 4318
imp 4319 89
imp 4305 4320
imp 4290 4321
imp 4275 4322
all 4323
all 4324
spec 4325 17 1612
spec 4269 5 4326
spec 4216 1 4327
mp 2410 4328 1612
= 419 2445
imp 4330 89
all 4331
imp 4332 89
all 4126
s 4271
= 169 4335
imp 4336 89
all 4337
imp 4338 89
* 168 1644
s 4340
= 7 4341
imp 4342 89
all 4343
imp 4344 89
* 1 4341
+ 4346 5
= 1838 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4345 4352
imp 4353 89
imp 4354 1156
imp 4339 4355
all 4356
all 4357
= 224 2690
imp 4359 89
all 4360
imp 4361 89
* 223 225
s 4363
= 7 4364
imp 4365 89
all 4366
imp 4367 89
* 1 4364
+ 4369 5
= 567 4370
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 4368 4375
imp 4376 89
= 7 4173
imp 4378 89
all 4379
imp 4380 89
+ 4178 5
= 558 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 4381 4387
imp 4388 89
imp 4377 4389
imp 4362 4390
imp 4358 4391
v n14
s 4393
s 4394
= 169 4395
imp 4396 89
all 4397
imp 4398 89
* 168 1838
s 4400
= 7 4401
imp 4402 89
all 4403
imp 4404 89
* 1 4401
+ 4406 5
= 1993 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 4405 4412
imp 4413 89
imp 4414 1188
imp 4399 4415
all 4416
all 4417
imp 1061 4123
imp 4108 4419
imp 4418 4420
all 4421
* 168 1993
s 4423
= 7 4424
imp 4425 89
all 4426
imp 4427 89
* 1 4424
+ 4429 5
= 4270 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 4428 4435
imp 4436 89
imp 4437 4123
imp 1046 4438
all 4439
all 4440
imp 1156 4354
imp 1196 4442
imp 4441 4443
all 4444
all 4445
* 168 4270
s 4447
= 7 4448
imp 4449 89
all 4450
imp 4451 89
* 1 4448
+ 4453 5
= 4393 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4452 4459
imp 4460 89
= 1838 1054
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 1052 4466
imp 4467 89
imp 4461 4468
imp 1046 4469
all 4470
all 4471
= 558 1102
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
imp 1100 4477
imp 4478 89
imp 4479 4414
imp 1196 4480
imp 4472 4481
all 4482
all 4483
all 4484
* 168 4393
s 4486
= 7 4487
imp 4488 89
all 4489
imp 4490 89
v n15
* 1 4487
+ 4493 5
= 4492 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4491 4499
imp 4500 89
imp 4501 1061
imp 1046 4502
all 4503
all 4504
imp 1203 4437
imp 1196 4506
imp 4505 4507
all 4508
all 4509
all 4510
all 4511
v n16
= 4513 1181
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 1179 4518
imp 4519 89
imp 4520 1061
imp 1046 4521
all 4522
all 4523
= 4393 1054
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
imp 1052 4529
imp 4530 89
imp 1203 4531
imp 1196 4532
imp 4524 4533
all 4534
all 4535
all 4536
all 4537
all 4538
spec 1212 515 1612
spec 4539 567 4540
spec 4512 127 4541
spec 4485 112 4542
spec 4446 1425 4543
spec 4422 17 4544
spec 4392 5 4545
mp 4334 4546 1612
= 419 374
imp 4548 89
all 4549
imp 4550 89
= 224 526
imp 4552 89
all 4553
imp 4554 89
= 224 5
imp 4556 89
all 4557
imp 4558 89
imp 3668 4559
imp 4555 4560
= 1370 17
imp 4562 89
all 4563
imp 4564 89
= 1370 5
imp 4566 89
all 4567
imp 4568 89
imp 108 4569
imp 4565 4570
all 4571
spec 125 168 1612
spec 4572 3682 4573
spec 4561 1425 4574
spec 102 168 1612
mp 4551 4575 4576
mp 2449 4577 1612
mp 4333 4547 4578
mp 321 4579 1612
mp 4167 4329 4580
= 3489 2690
imp 4582 89
all 4583
imp 4584 89
* 526 225
s 4586
= 7 4587
imp 4588 89
all 4589
imp 4590 89
* 1 4587
+ 4592 5
= 567 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
imp 4591 4598
imp 4599 89
imp 4600 4201
imp 4585 4601
imp 4358 4602
spec 4422 168 4544
spec 4603 1 4604
mp 4334 4605 1612
mp 2449 4606 1612
mp 394 4607 1612
mp 4152 4581 4608
mp 4062 4137 4609
intro 4610
= 419 1644
imp 4612 89
all 4613
imp 4614 89
= 3489 6
imp 4616 89
all 4617
imp 4618 89
imp 4559 4619
spec 175 168 1612
spec 4620 558 4621
= 113 1644
imp 4623 89
all 4624
imp 4625 89
= 112 1
imp 4627 89
imp 4628 4559
imp 1094 4629
spec 210 17 1612
spec 4630 558 4631
= 419 2406
imp 4633 89
all 4634
imp 4635 89
= 224 6
imp 4637 89
all 4638
imp 4639 89
imp 4640 1094
spec 861 17 1612
spec 4641 558 4642
imp 4619 4559
spec 861 168 1612
spec 4644 599 4645
mp 2449 4646 1612
mp 4636 4643 4647
mp 4626 4632 4648
mp 4047 4649 1612
mp 4615 4622 4650
mp 2410 4611 4651
mp 412 1612 4652
intro 4653
+ 112 17
s 4655
+ 4656 1
s 2551
* 4658 225
s 4659
= 4657 4660
imp 4661 89
all 4662
imp 4663 89
* 1 4660
+ 4665 4655
= 567 4666
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
imp 4664 4671
imp 4672 89
subst 2263 17 558 1612 2559
+ 5 17
s 4675
+ 4676 1
s 2690
* 4678 225
s 4679
= 4677 4680
imp 4681 89
all 4682
imp 4683 89
* 1 4680
+ 4685 4675
= 567 4686
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
imp 4684 4691
imp 4692 89
* 2406 127
s 4694
= 169 4695
imp 4696 89
all 4697
imp 4698 89
* 1 4695
+ 4700 17
= 225 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 4699 4706
imp 4707 89
= 2291 4695
imp 4709 89
all 4710
imp 4711 89
+ 4700 567
= 225 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4712 4718
imp 4719 89
* 2689 225
s 4721
= 2319 4722
imp 4723 89
all 4724
imp 4725 89
* 1 4722
+ 4727 515
= 567 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 4726 4733
imp 4734 89
= 7 4722
imp 4736 89
all 4737
imp 4738 89
+ 4727 5
= 567 4740
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 4739 4745
imp 4746 89
= 567 1
imp 4747 4748
imp 4735 4749
* 3812 567
s 4751
= 169 4752
imp 4753 89
all 4754
imp 4755 89
* 1 4752
+ 4757 17
= 515 4758
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
imp 4756 4763
imp 4764 89
= 7 4752
imp 4766 89
all 4767
imp 4768 89
+ 4757 5
= 515 4770
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 4769 4775
imp 4776 89
imp 4777 104
imp 4765 4778
all 4779
= 7 4154
imp 4781 89
all 4782
imp 4783 89
+ 4159 5
= 655 4785
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 4784 4790
imp 4791 89
imp 4792 104
imp 4167 4793
all 4794
all 4795
= 558 314
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
imp 312 4801
imp 4802 89
= 558 326
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
imp 325 4808
imp 4809 89
imp 4810 104
imp 4803 4811
all 4812
all 4813
all 4814
spec 339 127 1612
spec 4815 112 4816
spec 4796 558 4817
spec 4780 225 4818
spec 4750 5 4819
* 2406 515
s 4821
= 2291 4822
imp 4823 89
all 4824
imp 4825 89
* 1 4822
+ 4827 567
= 655 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4826 4833
imp 4834 89
+ 2406 1
= 4836 2445
imp 4837 89
all 4838
imp 4839 89
+ 2689 1
= 4841 2690
imp 4842 89
all 4843
imp 4844 89
* 2689 655
s 4846
= 7 4847
imp 4848 89
all 4849
imp 4850 89
* 1 4847
+ 4852 5
= 558 4853
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
imp 4851 4858
imp 4859 89
imp 4860 4747
imp 4845 4861
spec 4126 558 1612
spec 4862 225 4863
= 4836 2406
imp 4865 89
all 4866
imp 4867 89
= 4841 2689
imp 4869 89
all 4870
imp 4871 89
= 4841 5
imp 4873 89
all 4874
imp 4875 89
imp 4876 4876
imp 4872 4877
+ 3812 1
= 4879 17
imp 4880 89
all 4881
imp 4882 89
= 4879 5
imp 4884 89
all 4885
imp 4886 89
imp 108 4887
imp 4883 4888
all 4889
spec 125 599 1612
spec 4890 599 4891
spec 4878 1425 4892
spec 92 599 1612
mp 4868 4893 4894
spec 102 599 1612
mp 4840 4895 4896
mp 4840 4864 4897
mp 4835 4898 1612
mp 4720 4820 4899
* 6 225
s 4901
= 419 4902
imp 4903 89
all 4904
imp 4905 89
* 1 4902
+ 4907 112
= 567 4908
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
imp 4906 4913
imp 4914 89
subst 4915 17 558 1612 1612
mp 4708 4900 4916
+ 515 5
s 4918
+ 4919 1
= 4920 4680
imp 4921 89
all 4922
imp 4923 89
+ 4685 4918
= 567 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 4924 4930
imp 4931 89
* 2445 127
s 4933
= 7 4934
imp 4935 89
all 4936
imp 4937 89
* 1 4934
+ 4939 5
= 225 4940
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 4938 4945
imp 4946 89
+ 599 1
= 4948 4934
imp 4949 89
all 4950
imp 4951 89
+ 4939 558
= 225 4953
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
imp 4952 4958
imp 4959 89
* 2690 225
s 4961
= 4836 4962
imp 4963 89
all 4964
imp 4965 89
* 1 4962
+ 4967 1644
= 567 4968
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
imp 4966 4973
imp 4974 89
= 7 4962
imp 4976 89
all 4977
imp 4978 89
+ 4967 5
= 567 4980
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 4979 4985
imp 4986 89
= 558 1
imp 4987 4988
imp 4975 4989
* 3813 567
s 4991
= 169 4992
imp 4993 89
all 4994
imp 4995 89
* 1 4992
+ 4997 17
= 515 4998
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 4996 5003
imp 5004 89
= 7 4992
imp 5006 89
all 5007
imp 5008 89
+ 4997 5
= 515 5010
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
imp 5009 5015
imp 5016 89
imp 5017 104
imp 5005 5018
all 5019
spec 4796 599 4817
spec 5020 655 5021
spec 4990 1 5022
* 2445 515
s 5024
= 4948 5025
imp 5026 89
all 5027
imp 5028 89
* 1 5025
+ 5030 558
= 655 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5029 5036
imp 5037 89
+ 2445 1
= 5039 2445
imp 5040 89
all 5041
imp 5042 89
+ 2690 1
= 5044 2690
imp 5045 89
all 5046
imp 5047 89
* 2690 655
s 5049
= 7 5050
imp 5051 89
all 5052
imp 5053 89
* 1 5050
+ 5055 5
= 558 5056
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 5054 5061
imp 5062 89
imp 5063 4987
imp 5048 5064
spec 4126 599 1612
spec 5065 655 5066
spec 92 1425 1612
mp 5043 5067 5068
mp 5038 5069 1612
mp 4960 5023 5070
* 2551 225
s 5072
= 169 5073
imp 5074 89
all 5075
imp 5076 89
* 1 5073
+ 5078 17
= 567 5079
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
imp 5077 5084
imp 5085 89
subst 5086 17 558 1612 1612
mp 4947 5071 5087
subst 4932 655 1 5088 1612
subst 4693 225 5 4917 5089
subst 4673 558 17 4674 5090
mp 412 1612 5091
intro 5092
mp 4047 4654 5093
intro 5094
dne 5095
intro 5096
intro 5097
intro 5098
gen 5099
gen 5100
gen 5101
mp 2453 1612 5102
mp 3243 5103 1612
intro 5104
mp 3246 4045 5105
intro 5106
mp 3249 3975 5107
intro 5108
mp 3252 3917 5109
intro 5110
mp 3915 3916 5111
intro 5112
intro 5113
mp 3717 1612 1612
intro 5115
intro 5116
mp 3719 1612 5117
intro 5118
dne 5119
mp 3717 5114 5120
intro 5121
mp 3243 1612 1612
intro 5123
intro 5124
mp 3719 1612 5125
intro 5126
dne 5127
mp 3243 5122 5128
intro 5129
mp 3720 5130 1612
mp 3855 1612 5131
intro 5132
gen 5133
mp 3722 1612 5134
intro 5135
dne 5136
mp 3811 1612 5137
intro 5138
gen 5139
mp 3725 3781 5140
intro 5141
dne 5142
mp 3258 3709 5143
intro 5144
mp 3261 3332 5145
intro 5146
mp 3331 1612 5147
intro 5148
gen 5149
mp 3281 3295 5150
intro 5151
dne 5152
intro 5153
mp 1236 1612 1612
intro 5155
intro 5156
mp 1238 1612 5157
intro 5158
dne 5159
mp 1236 5154 5160
intro 5161
mp 1221 1612 1612
intro 5163
intro 5164
mp 1238 1612 5165
intro 5166
dne 5167
mp 1221 5162 5168
intro 5169
mp 1239 1612 1612
intro 5171
intro 5172
mp 1241 1612 5173
intro 5174
dne 5175
mp 1239 5170 5176
intro 5177
mp 373 1612 1612
intro 5179
intro 5180
mp 1241 1612 5181
intro 5182
dne 5183
mp 373 5178 5184
intro 5185
mp 1242 1612 1612
intro 5187
intro 5188
mp 1244 1612 5189
intro 5190
dne 5191
mp 1242 5186 5192
intro 5193
mp 356 1612 1612
intro 5195
intro 5196
mp 1244 1612 5197
intro 5198
dne 5199
mp 356 5194 5200
intro 5201
mp 1245 5202 1612
mp 3264 1612 5203
intro 5204
gen 5205
mp 1247 1612 5206
intro 5207
dne 5208
mp 3228 1612 5209
intro 5210
gen 5211
mp 1250 1612 5212
intro 5213
dne 5214
intro 5215
gen 5216
gen 5217
mp 1303 3195 5218
intro 5219
imp 4792 89
all 5221
imp 1188 89
all 5223
imp 5224 89
= 1644 285
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 283 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
all 5235
spec 513 567 1612
spec 5236 225 5237
spec 5225 5 5238
= 7 934
imp 5240 89
all 5241
imp 5242 89
+ 3433 5
= 567 5244
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
imp 5243 5249
imp 5250 89
= 169 3495
imp 5252 89
all 5253
imp 5254 89
+ 3500 17
= 515 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5255 5261
imp 5262 89
= 7 3495
imp 5264 89
all 5265
imp 5266 89
+ 3500 5
= 515 5268
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
imp 5267 5273
imp 5274 89
imp 5275 104
imp 5263 5276
= 7 3550
imp 5278 89
all 5279
imp 5280 89
+ 3555 5
= 655 5282
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 5281 5287
imp 5288 89
imp 5289 104
imp 3563 5290
all 5291
= 7 3599
imp 5293 89
all 5294
imp 5295 89
+ 3604 5
= 558 5297
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 5296 5302
imp 5303 89
imp 5304 104
imp 3612 5305
all 5306
all 5307
= 1644 314
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
imp 312 5313
imp 5314 89
= 1644 326
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 325 5320
imp 5321 89
imp 5322 104
imp 5315 5323
all 5324
all 5325
all 5326
spec 339 225 1612
spec 5327 127 5328
spec 5308 17 5329
spec 5292 1 5330
spec 5277 5 5331
= 419 127
imp 5333 89
all 5334
imp 5335 89
= 224 225
imp 5337 89
all 5338
imp 5339 89
imp 4389 5275
imp 5340 5341
imp 4123 1156
imp 1141 5343
all 5344
spec 5345 17 1612
spec 5342 1 5346
mp 5336 5347 1612
mp 4792 5348 1612
mp 5251 5332 5349
mp 3441 5350 1612
subst 4389 1 5 5351 1612
mp 4167 1612 5352
intro 5353
gen 5354
mp 5222 5239 5355
intro 5356
dne 5357
intro 5358
intro 5359
intro 5360
gen 5361
gen 5362
gen 5363
gen 5364
gen 5365
gen 5366
gen 5367
mp 1213 5220 5368
intro 5369
imp 918 877
imp 838 5371
all 5372
+ 225 17
+ 5374 1
= 5375 5
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
imp 5373 5380
imp 5381 89
imp 5382 89
imp 838 5383
imp 5384 89
imp 5385 89
all 5386
+ 2818 1
= 5388 5
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
imp 880 5393
imp 5394 89
imp 5395 89
imp 838 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
spec 890 113 1612
spec 5401 5 5402
= 169 515
imp 5404 89
all 5405
imp 5406 89
imp 5407 3742
all 5408
all 5409
imp 5410 89
imp 678 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 1156 1109
imp 1141 5420
all 5421
all 5422
imp 5423 89
all 5424
= 8 225
imp 5426 89
all 5427
imp 5428 89
imp 5429 877
imp 838 5430
all 5431
imp 1188 1109
imp 5407 5433
all 5434
all 5435
imp 5436 89
all 5437
imp 5438 89
imp 1831 5439
imp 5432 5440
imp 838 5441
+ 515 1
= 5443 5
imp 5444 89
all 5445
imp 5446 89
imp 4123 1109
imp 1046 5448
all 5449
all 5450
imp 5451 89
all 5452
imp 5453 89
imp 5447 5454
imp 880 5455
imp 838 5456
all 5457
= 3651 5
imp 5459 89
all 5460
imp 5461 89
imp 4468 1109
imp 1046 5463
all 5464
all 5465
imp 5466 89
all 5467
imp 5468 89
imp 5462 5469
imp 880 5470
imp 838 5471
all 5472
all 5473
spec 1122 127 1612
spec 5474 112 5475
spec 5458 17 5476
spec 5442 1 5477
mp 838 5478 1612
mp 5373 5479 1612
= 1812 5374
imp 5481 89
all 5482
imp 5483 89
= 1823 2818
imp 5485 89
all 5486
imp 5487 89
imp 5392 1831
imp 5488 5489
= 5443 17
imp 5491 89
all 5492
imp 5493 89
imp 108 5447
imp 5494 5495
all 5496
spec 125 127 1612
spec 5497 2149 5498
spec 5490 1 5499
= 2149 2149
spec 5482 5 1612
refl 2149
law 5503
mp 5501 5502 5504
intro 5505
mp 5484 5500 5506
mp 5379 5507 1612
mp 1820 5480 5508
= 169 655
imp 5510 89
all 5511
imp 5512 89
imp 4123 292
imp 5513 5514
all 5515
all 5516
imp 5517 89
imp 1382 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
* 226 112
s 5527
= 224 5528
imp 5529 89
all 5530
imp 5531 89
* 1 5528
+ 5533 127
= 5 5534
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 5532 5539
imp 5540 89
= 7 931
imp 5542 89
all 5543
imp 5544 89
* 1 931
+ 5546 5
= 127 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 5545 5552
imp 5553 89
= 112 5547
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 5545 5559
imp 5560 89
imp 5554 5561
imp 5407 5562
all 5563
all 5564
imp 5565 89
imp 5541 5566
imp 5567 89
imp 5568 89
all 5569
imp 5429 966
imp 838 5571
all 5572
= 8 567
imp 5574 89
all 5575
imp 5576 89
imp 5577 1032
imp 838 5578
all 5579
* 568 127
s 5581
= 169 5582
imp 5583 89
all 5584
imp 5585 89
* 1 5582
+ 5587 17
= 5 5588
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 5586 5593
imp 5594 89
= 225 1054
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 1052 5600
imp 5601 89
imp 5602 1068
imp 5513 5603
all 5604
all 5605
imp 5606 89
imp 5595 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 873 5612
imp 5580 5613
imp 1028 5614
imp 873 922
imp 838 5616
all 5617
= 5 3434
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 3432 5623
imp 5624 89
= 567 1149
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 1147 5630
imp 5631 89
= 112 1149
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 1147 5637
imp 5638 89
imp 5632 5639
imp 1046 5640
all 5641
all 5642
imp 5643 89
imp 5625 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 918 5649
imp 5618 5650
imp 914 5651
all 5652
spec 1084 1 1612
spec 1083 5 5654
spec 5653 112 5655
spec 5615 17 5656
mp 834 5657 1612
mp 5573 5658 1612
= 5388 17
imp 5660 89
all 5661
imp 5662 89
= 113 2818
imp 5664 89
all 5665
imp 5666 89
+ 515 127
= 128 5668
imp 5669 89
all 5670
imp 5671 89
+ 5668 1
= 5673 5
imp 5674 89
all 5675
imp 5676 89
imp 5677 1094
imp 5672 5678
all 1822
spec 125 17 1612
spec 5680 5374 5681
spec 5679 5 5682
+ 17 225
= 5684 5374
spec 5665 225 1612
spec 2210 225 2211
mp 5685 5686 5687
intro 5688
mp 5667 5683 5689
mp 5663 5690 1612
mp 117 5659 5691
= 169 558
imp 5693 89
all 5694
imp 5695 89
imp 4354 292
imp 5696 5697
all 5698
all 5699
imp 5700 89
imp 2775 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
spec 5707 1 1612
imp 1188 5561
imp 5407 5711
all 5712
all 5713
imp 5714 89
imp 5541 5715
imp 5716 89
spec 5521 17 1612
mp 5541 1612 1612
= 419 655
imp 5720 89
all 5721
imp 5722 89
* 246 567
s 5724
= 7 5725
imp 5726 89
all 5727
imp 5728 89
* 1 5725
+ 5730 5
= 225 5731
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
imp 5729 5736
imp 5737 89
= 127 5731
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
imp 5729 5743
imp 5744 89
imp 5738 5745
imp 5723 5746
= 225 1149
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 1147 5752
imp 5753 89
imp 5632 5754
imp 5696 5755
all 5756
spec 5757 5 1612
spec 5747 1 5758
mp 5407 5759 1612
* 246 558
s 5761
= 7 5762
imp 5763 89
all 5764
imp 5765 89
* 1 5762
+ 5767 5
= 1644 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 5766 5773
imp 5774 89
imp 5775 5738
imp 5723 5776
imp 4354 5632
imp 5696 5778
all 5779
spec 5780 5 1612
spec 5777 1 5781
mp 5407 5782 1612
mp 1188 5783 1612
mp 5554 5760 5784
intro 5785
intro 5786
gen 5787
gen 5788
mp 5714 5719 5789
intro 5790
mp 5717 5718 5791
intro 5792
mp 5523 5710 5793
intro 5794
intro 5795
mp 5565 1612 1612
intro 5797
intro 5798
mp 5567 1612 5799
intro 5800
dne 5801
mp 5565 5796 5802
intro 5803
intro 5719
intro 5805
mp 5567 1612 5806
intro 5807
dne 5808
mp 5541 5804 5809
intro 5810
mp 5568 5811 1612
mp 5709 1612 5812
intro 5813
gen 5814
mp 5570 5692 5815
intro 5816
dne 5817
mp 5526 1612 5818
intro 5819
gen 5820
mp 5425 5509 5821
intro 5822
dne 5823
intro 5824
mp 5379 1612 1612
intro 5826
intro 5827
mp 5381 1612 5828
intro 5829
dne 5830
mp 5379 5825 5831
intro 5832
mp 5373 1612 1612
intro 5834
intro 5835
mp 5381 1612 5836
intro 5837
dne 5838
mp 5373 5833 5839
intro 5840
mp 5382 1612 1612
intro 5842
intro 5843
mp 5384 1612 5844
intro 5845
dne 5846
mp 5382 5841 5847
intro 5848
mp 838 1612 1612
intro 5850
intro 5851
mp 5384 1612 5852
intro 5853
dne 5854
mp 838 5849 5855
intro 5856
mp 5385 5857 1612
mp 5419 1612 5858
intro 5859
gen 5860
mp 5387 5403 5861
intro 5862
dne 5863
gen 5864
gen 5865
gen 5866
gen 5867
mp 1173 5370 5868
intro 5869
= 169 127
imp 5871 89
all 5872
imp 5873 89
imp 1156 5561
imp 5874 5875
all 5876
all 5877
imp 5878 89
all 5879
imp 5880 89
imp 873 5881
all 5882
= 25 17
imp 5884 89
all 5885
imp 5886 89
spec 5882 5 1612
spec 92 5 1612
mp 5887 5888 5889
intro 5890
= 169 223
imp 5892 89
all 5893
imp 5894 89
imp 5895 5875
all 5896
all 5897
imp 5898 89
all 5899
imp 5900 89
imp 973 5901
imp 5882 5902
all 5903
= 2 17
imp 5905 89
all 5906
imp 5907 89
= 169 0
imp 5909 89
all 5910
imp 5911 89
imp 5912 1110
all 5913
all 5914
imp 5915 89
all 5916
imp 5917 89
imp 5908 5918
ind 5882
= 567 5547
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 5545 5925
imp 5926 89
= 0 285
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 283 5932
imp 5933 89
imp 5927 5934
imp 5912 5935
all 5936
all 5937
spec 5916 0 1612
= 169 17
imp 5940 89
all 5941
imp 5942 89
spec 181 5 1612
= 419 0
imp 5945 89
all 5946
imp 5947 89
= 419 5
imp 5949 89
all 5950
imp 5951 89
imp 97 5952
imp 5948 5953
= 224 17
imp 5955 89
all 5956
imp 5957 89
imp 108 4559
imp 5958 5959
all 5960
spec 125 6 1612
spec 5961 0 5962
spec 5954 5 5963
mp 5912 5964 1612
spec 97 5 1612
mp 5908 5965 5966
mp 5943 5944 5967
intro 5968
dne 5969
intro 5970
intro 5971
gen 5972
gen 5973
mp 5938 5939 5974
intro 5975
intro 5976
mp 5919 5920 5977
mp 873 1612 1612
= 169 226
imp 5980 89
all 5981
imp 5982 89
imp 1188 1068
imp 5983 5984
all 5985
all 5986
imp 5987 89
all 5988
imp 5989 89
= 515 5731
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 5729 5995
imp 5996 89
imp 5997 89
all 5998
imp 1156 89
all 6000
imp 6001 89
= 558 285
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 283 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
all 6012
spec 513 225 1612
spec 6013 127 6014
spec 6002 5 6015
= 169 568
imp 6017 89
all 6018
imp 6019 89
imp 4123 5639
imp 6020 6021
all 6022
all 6023
imp 6024 89
all 6025
imp 6026 89
= 169 4364
imp 6028 89
all 6029
imp 6030 89
+ 4369 17
= 5 6032
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 6031 6037
imp 6038 89
imp 5754 5639
imp 1141 6040
all 6041
all 6042
imp 6043 89
imp 6039 6044
imp 6045 89
imp 6046 89
all 6047
= 341 225
imp 6049 89
all 6050
imp 6051 89
= 59 567
imp 6053 89
all 6054
imp 6055 89
imp 5429 6056
imp 838 6057
all 6058
* 226 567
s 6060
= 169 6061
imp 6062 89
all 6063
imp 6064 89
* 1 6061
+ 6066 17
= 5 6067
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 6065 6072
imp 6073 89
= 567 1181
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
imp 1179 6079
imp 6080 89
= 112 1181
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 1179 6086
imp 6087 89
imp 6081 6088
imp 5407 6089
all 6090
all 6091
imp 6092 89
imp 6074 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 5429 6098
imp 6059 6099
imp 6052 6100
= 341 567
imp 6102 89
all 6103
imp 6104 89
= 59 515
imp 6106 89
all 6107
imp 6108 89
imp 873 6109
imp 838 6110
all 6111
= 5 4160
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
imp 4158 6117
imp 6118 89
= 515 4116
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 4114 6124
imp 6125 89
= 112 4116
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
imp 4114 6131
imp 6132 89
imp 6126 6133
imp 1046 6134
all 6135
all 6136
imp 6137 89
imp 6119 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 5577 6143
imp 6112 6144
imp 6105 6145
all 6146
= 655 1054
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 1052 6152
imp 6153 89
imp 6154 1068
imp 1046 6155
all 6156
all 6157
imp 6158 89
imp 1042 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 873 6164
imp 1035 6165
imp 1028 6166
all 6167
all 6168
spec 1084 5 1612
spec 6169 112 6170
spec 6147 17 6171
spec 6101 1 6172
mp 914 6173 1612
= 8 515
imp 6175 89
all 6176
imp 6177 89
imp 6178 6056
imp 838 6179
spec 6180 1 1612
mp 838 6181 1612
= 128 567
imp 6183 89
all 6184
imp 6185 89
= 25 225
imp 6187 89
all 6188
imp 6189 89
imp 1820 108
imp 6190 6191
spec 125 1 1612
spec 124 112 6193
spec 6192 225 6194
mp 918 6195 1612
mp 6186 6196 1612
mp 5577 6182 6197
intro 6198
intro 6199
gen 6200
mp 925 6174 6201
= 5443 127
imp 6203 89
all 6204
imp 6205 89
= 25 655
imp 6207 89
all 6208
imp 6209 89
imp 5462 108
imp 6210 6211
spec 124 567 6193
spec 6212 112 6213
* 223 515
s 6215
= 7 6216
imp 6217 89
all 6218
imp 6219 89
* 1 6216
+ 6221 5
= 655 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6220 6227
imp 6228 89
= 8 655
imp 6230 89
all 6231
imp 6232 89
imp 6229 6233
= 8 558
imp 6235 89
all 6236
imp 6237 89
imp 1188 6238
all 6239
= 8 1644
imp 6241 89
all 6242
imp 6243 89
imp 5232 6244
all 6245
all 6246
spec 1089 567 1612
spec 6247 225 6248
spec 6240 17 6249
spec 6234 1 6250
mp 5997 6251 1612
mp 6178 6214 6252
mp 6206 6253 1612
mp 918 6202 6254
= 169 516
imp 6256 89
all 6257
imp 6258 89
imp 4354 6088
imp 6259 6260
all 6261
all 6262
imp 6263 89
all 6264
imp 6265 89
spec 6264 1 1612
= 5 225
imp 6268 89
= 419 515
imp 6270 89
all 6271
imp 6272 89
= 567 5297
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
imp 5296 6278
imp 6279 89
= 127 5297
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
imp 5296 6285
imp 6286 89
imp 6280 6287
imp 6273 6288
= 225 4116
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 4114 6294
imp 6295 89
imp 6126 6296
imp 5513 6297
all 6298
spec 6299 5 1612
spec 6289 1 6300
mp 1141 6301 1612
= 7 4277
imp 6303 89
all 6304
imp 6305 89
+ 4282 5
= 1838 6307
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
imp 6306 6312
imp 6313 89
imp 6314 6280
imp 6273 6315
imp 4414 6126
imp 5513 6317
all 6318
spec 6319 5 1612
spec 6316 1 6320
mp 1141 6321 1612
mp 4123 6322 1612
mp 5754 6302 6323
intro 6324
= 25 567
imp 6326 89
all 6327
imp 6328 89
imp 1610 89
imp 6330 5952
imp 121 6331
spec 210 5 1612
spec 6332 225 6333
= 419 6
imp 6335 89
all 6336
imp 6337 89
imp 6338 121
spec 861 5 1612
spec 6339 225 6340
mp 6020 6341 1612
mp 6329 6334 6342
mp 6269 6343 1612
mp 1141 6325 6344
mp 5639 1612 6345
intro 6346
* 6 655
s 6348
= 169 6349
imp 6350 89
all 6351
imp 6352 89
* 1 6349
+ 6354 17
= 127 6355
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
imp 6353 6360
imp 6361 89
subst 2582 5 225 1612 2614
* 568 558
s 6364
= 7 6365
imp 6366 89
all 6367
imp 6368 89
* 1 6365
+ 6370 5
= 1644 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6369 6376
imp 6377 89
* 516 655
s 6379
= 7 6380
imp 6381 89
all 6382
imp 6383 89
* 1 6380
+ 6385 5
= 127 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 6384 6391
imp 6392 89
= 224 6365
imp 6394 89
all 6395
imp 6396 89
+ 6370 127
= 1644 6398
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 6397 6403
imp 6404 89
* 516 1644
s 6406
= 1370 6407
imp 6408 89
all 6409
imp 6410 89
* 1 6407
+ 6412 225
= 1838 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 6411 6418
imp 6419 89
= 7 6407
imp 6421 89
all 6422
imp 6423 89
+ 6412 5
= 1838 6425
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
imp 6424 6430
imp 6431 89
= 127 1
imp 6432 6433
imp 6420 6434
* 725 1838
s 6436
= 169 6437
imp 6438 89
all 6439
imp 6440 89
* 1 6437
+ 6442 17
= 1993 6443
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
imp 6441 6448
imp 6449 89
= 7 6437
imp 6451 89
all 6452
imp 6453 89
+ 6442 5
= 1993 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 6454 6460
imp 6461 89
imp 6462 104
imp 6450 6463
all 6464
* 246 1993
s 6466
= 169 6467
imp 6468 89
all 6469
imp 6470 89
* 1 6467
+ 6472 17
= 4270 6473
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
imp 6471 6478
imp 6479 89
= 7 6467
imp 6481 89
all 6482
imp 6483 89
+ 6472 5
= 4270 6485
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 6484 6490
imp 6491 89
imp 6492 104
imp 6480 6493
all 6494
all 6495
= 4393 314
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
imp 312 6501
imp 6502 89
= 4393 326
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
imp 325 6508
imp 6509 89
imp 6510 104
imp 6503 6511
all 6512
all 6513
all 6514
spec 339 558 1612
spec 6515 655 6516
spec 6496 225 6517
spec 6465 112 6518
spec 6435 1 6519
mp 6405 6520 1612
mp 6378 6521 1612
subst 6393 112 1 6522 1612
intro 6523
* 6 1644
s 6525
= 169 6526
imp 6527 89
all 6528
imp 6529 89
* 1 6526
+ 6531 17
= 1838 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 6530 6537
imp 6538 89
= 1 567
refl 225
law 6541
subst 6540 225 5 6363 6542
subst 6539 5 225 6543 1612
mp 6378 6524 6544
subst 6362 225 5 6363 6545
mp 5639 1612 6546
intro 6547
mp 6269 6347 6548
intro 6549
dne 6550
intro 6551
intro 6552
gen 6553
gen 6554
mp 6024 6267 6555
intro 6556
intro 6557
mp 6043 1612 1612
intro 6559
intro 6560
mp 6045 1612 6561
intro 6562
dne 6563
mp 6043 6558 6564
intro 6565
mp 6039 1612 1612
intro 6567
intro 6568
mp 6045 1612 6569
intro 6570
dne 6571
mp 6039 6566 6572
intro 6573
mp 6046 6574 1612
mp 6266 1612 6575
intro 6576
gen 6577
mp 6048 6255 6578
intro 6579
dne 6580
mp 6027 1612 6581
intro 6582
gen 6583
mp 5999 6016 6584
intro 6585
dne 6586
mp 5990 1612 6587
intro 6588
gen 6589
mp 5880 5979 6590
intro 6591
dne 6592
intro 6593
= 25 168
imp 6595 89
all 6596
imp 6597 89
imp 186 108
imp 6598 6599
spec 124 193 6193
spec 6600 17 6601
spec 102 1 1612
mp 102 6602 6603
mp 973 6604 1612
mp 873 6594 6605
intro 6606
intro 6607
gen 6608
mp 5904 5978 6609
mp 5883 5891 6610
intro 6611
intro 6612
intro 6613
gen 6614
gen 6615
gen 6616
gen 6617
mp 1123 5870 6618
intro 6619
mp 289 1612 1612
intro 6621
intro 6622
mp 291 1612 6623
intro 6624
dne 6625
+ 5 284
= 6627 127
spec 6188 284 1612
* 5 308
+ 17 6630
= 6631 1
= 1 225
refl 127
law 6634
subst 6633 127 285 1612 6635
= 25 42
spec 15 5 1612
spec 6637 284 6638
subst 6632 285 127 6636 6639
mp 6628 6629 6640
intro 6641
mp 6190 1612 6642
intro 6643
gen 6644
mp 288 6626 6645
intro 6646
dne 6647
intro 6648
gen 6649
gen 6650
gen 6651
gen 6652
mp 1090 6620 6653
intro 6654
= 7 127
imp 6656 89
all 6657
imp 6658 89
* 4902 1
* 4364 17
s 6661
= 6660 6662
imp 6663 89
all 6664
imp 6665 89
imp 6659 6666
all 6667
imp 6668 89
all 6669
imp 204 922
imp 838 6671
all 6672
* 6 567
s 6674
* 6675 1
* 5725 17
s 6677
= 6676 6678
imp 6679 89
all 6680
imp 6681 89
imp 973 6682
all 6683
imp 6684 89
all 6685
imp 6686 89
imp 6673 6687
imp 914 6688
spec 990 17 1612
spec 6689 5 6690
mp 1028 6691 1612
mp 1035 6692 1612
= 419 4364
imp 6694 89
all 6695
imp 6696 89
+ 4369 112
= 5 6698
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
imp 6697 6703
imp 6704 89
imp 1156 5639
imp 1141 6706
all 6707
all 6708
imp 6709 89
imp 6705 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
* 308 5
s 6716
* 307 225
+ 6718 17
* 6717 6719
+ 225 6720
= 6721 314
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 312 6726
imp 6727 89
* 6061 112
s 6729
* 6060 515
+ 6731 127
* 6730 6732
+ 515 6733
= 6734 1054
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 1052 6739
imp 6740 89
imp 1061 6741
imp 1046 6742
all 6743
all 6744
imp 6745 89
imp 6728 6746
imp 6747 89
s 293
* 278 127
+ 6750 5
* 6749 6751
+ 127 6752
spec 6713 6753 1612
= 25 307
imp 6755 89
all 6756
imp 6757 89
imp 121 6338
spec 175 5 1612
spec 6759 278 6760
= 128 307
imp 6762 89
all 6763
imp 6764 89
= 25 127
imp 6766 89
all 6767
imp 6768 89
= 113 225
imp 6770 89
all 6771
imp 6772 89
imp 1820 121
imp 6773 6774
imp 108 1094
imp 1811 6776
all 6777
spec 125 5 1612
spec 6778 112 6779
spec 6775 278 6780
mp 6769 6781 1612
+ 3918 1
= 6783 307
imp 6784 89
all 6785
imp 6786 89
= 128 3918
imp 6788 89
all 6789
imp 6790 89
= 1812 3941
imp 6792 89
all 6793
imp 6794 89
+ 3941 1
= 6796 5
imp 6797 89
all 6798
imp 6799 89
imp 6800 1820
imp 6795 6801
* 51 112
spec 1834 6803 1835
spec 6802 278 6804
= 112 6803
imp 6433 1820
spec 110 112 1612
spec 6807 6803 6808
= 1 3918
spec 56 112 1612
refl 6803
law 6812
subst 6810 6803 112 6811 6813
mp 6806 6809 6814
mp 6791 6805 6815
= 128 127
imp 6817 89
all 6818
imp 6819 89
= 341 246
imp 6821 89
all 6822
imp 6823 89
= 341 223
imp 6825 89
all 6826
imp 6827 89
= 6796 231
imp 6829 89
all 6830
imp 6831 89
imp 1820 6832
imp 6828 6833
= 341 226
imp 6835 89
all 6836
imp 6837 89
+ 3399 1
= 6839 664
imp 6840 89
all 6841
imp 6842 89
imp 108 6843
imp 6838 6844
all 6845
= 6839 148
imp 6847 89
all 6848
imp 6849 89
imp 108 6850
imp 1028 6851
all 6852
all 6853
spec 157 51 1612
spec 6854 168 6855
spec 6846 112 6856
spec 6834 112 6857
spec 490 17 1612
mp 6824 6858 6859
spec 92 112 1612
mp 6820 6860 6861
mp 6787 6816 6862
mp 6765 6782 6863
mp 6758 6761 6864
mp 312 1612 6865
* 1 6751
+ 6867 127
* 6868 279
+ 6869 5
= 6753 6870
spec 6723 6868 1612
s 1005
* 6873 6719
+ 225 6874
* 1 6719
+ 6876 225
* 6877 308
+ 6878 17
= 6875 6879
* 4364 1
s 6881
* 4363 567
+ 6883 5
* 6882 6884
+ 567 6885
* 1 6884
+ 6887 567
* 6888 4364
+ 6889 5
= 6886 6890
all 6891
* 6061 1
s 6893
* 6060 17
+ 6895 5
* 6894 6896
+ 17 6897
* 1 6896
+ 6899 17
* 6900 6061
+ 6901 5
= 6898 6902
all 6903
all 6904
spec 1003 278 1612
spec 6905 127 6906
spec 6892 5 6907
spec 6880 1 6908
mp 6871 6872 6909
intro 6910
mp 6725 6866 6911
intro 6912
mp 6728 1612 6913
* 1048 1
= 6915 6733
imp 6916 89
all 6917
imp 6918 89
* 4154 1
= 6920 5
imp 6921 89
all 6922
imp 6923 89
+ 655 5
= 6925 4160
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 4158 6930
imp 6931 89
imp 6924 6932
imp 4167 6933
+ 6883 112
* 6662 6935
= 169 4173
imp 6937 89
all 6938
imp 6939 89
+ 4178 17
= 558 6941
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
imp 6940 6946
imp 6947 89
* 4173 1
= 6949 5
imp 6950 89
all 6951
imp 6952 89
+ 558 5
= 6954 6941
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 6940 6959
imp 6960 89
imp 6953 6961
imp 6948 6962
all 6963
= 169 5762
imp 6965 89
all 6966
imp 6967 89
+ 5767 17
= 1644 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
imp 6968 6974
imp 6975 89
* 5762 1
= 6977 5
imp 6978 89
all 6979
imp 6980 89
+ 1644 5
= 6982 6969
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
imp 6968 6987
imp 6988 89
imp 6981 6989
imp 6976 6990
all 6991
all 6992
= 1838 314
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
imp 312 6998
imp 6999 89
+ 1838 5
= 7001 314
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 312 7006
imp 7007 89
imp 1009 7008
imp 7000 7009
all 7010
all 7011
all 7012
spec 1023 567 1612
spec 7013 225 7014
spec 6993 5 7015
spec 6964 1 7016
spec 6934 6936 7017
mp 1061 7018 1612
= 6915 6730
imp 7020 89
all 7021
imp 7022 89
* 568 515
s 7024
* 7025 127
s 7026
= 6920 7027
imp 7028 89
all 7029
imp 7030 89
* 7027 5
= 6920 7032
imp 7033 89
all 7034
imp 7035 89
imp 7031 7036
= 6949 17
imp 7038 89
all 7039
imp 7040 89
= 6949 69
imp 7042 89
all 7043
imp 7044 89
imp 7041 7045
all 7046
spec 858 4902 1612
spec 7047 6662 7048
spec 7037 6935 7049
= 7 567
imp 7051 89
all 7052
imp 7053 89
* 6 515
s 7055
* 7056 1
= 7057 7027
imp 7058 89
all 7059
imp 7060 89
imp 7054 7061
spec 7062 5 1612
mp 1046 7063 1612
mp 7023 7050 7064
mp 6919 7019 7065
intro 7066
intro 7067
gen 7068
gen 7069
mp 6745 6914 7070
intro 7071
mp 6748 6754 7072
intro 7073
mp 6715 1612 7074
intro 7075
gen 7076
mp 6670 6693 7077
intro 7078
dne 7079
intro 7080
intro 7081
intro 7082
gen 7083
gen 7084
gen 7085
gen 7086
mp 1085 6655 7087
intro 7088
mp 312 1612 1612
intro 7090
intro 7091
mp 320 1612 7092
intro 7093
dne 7094
mp 312 1612 7095
mp 318 1612 1612
intro 7097
intro 7098
mp 320 1612 7099
intro 7100
dne 7101
+ 567 17
= 7103 6698
imp 7104 89
all 7105
imp 7106 89
= 6881 17
imp 7108 89
all 7109
+ 515 112
+ 6066 127
= 7111 7112
imp 7113 89
all 7114
imp 7115 89
* 8 4364
+ 7117 112
= 7103 7118
spec 7114 8 1612
* 18 6061
+ 7121 127
= 2209 7122
* 5 4364
+ 7124 112
= 1 515
refl 567
law 7127
subst 7126 567 7125 1612 7128
* 17 6061
+ 7130 127
+ 7131 1
= 7132 7122
* 6061 5
= 1 7134
refl 6881
law 7136
subst 7135 6881 17 1612 7137
subst 2263 17 6881 7138 2559
+ 7131 7134
= 7140 1
* 127 225
* 1 7142
* 1 225
* 5 7142
* 5 225
+ 7146 112
+ 7145 7147
+ 5 7148
+ 7144 7149
+ 7143 7150
+ 1 7151
= 1 7122
= 7122 1
+ 7145 7146
+ 5 7155
+ 7144 7156
+ 7143 7157
+ 1 7158
+ 7159 112
* 225 567
* 5 7161
* 5 567
* 17 7161
* 17 567
+ 7164 7165
+ 17 7166
+ 7163 7167
+ 7162 7168
+ 5 7169
+ 7170 127
= 7171 1
+ 7158 112
+ 1 7173
+ 7169 127
+ 5 7175
= 7176 8
= 7175 1
+ 7157 112
+ 7143 7179
+ 7168 127
+ 7162 7181
+ 7162 1
= 7182 7183
= 7181 1
+ 7156 112
+ 7144 7186
+ 7167 127
+ 7163 7188
+ 7163 1
= 7189 7190
= 7188 1
+ 7155 112
+ 5 7193
+ 7166 127
+ 17 7195
= 7196 25
+ 7166 1
+ 7165 1
+ 7164 7199
= 7198 7200
* 567 515
* 112 7202
+ 7203 5
+ 7204 1
+ 7203 8
= 7205 7206
all 7207
spec 23 7145 1612
spec 7208 7146 7209
spec 7201 112 7210
refl 7194
law 7212
subst 7197 7193 7148 7211 7213
+ 7167 1
+ 17 7198
= 7215 7216
+ 112 8
= 159 7218
all 7219
spec 23 5 1612
spec 7220 7155 7221
spec 7217 112 7222
subst 7192 7194 7149 7214 7223
refl 7187
law 7225
subst 7191 7186 7149 7224 7226
+ 7168 1
+ 7163 7215
= 7228 7229
* 17 515
+ 7231 5
+ 7232 1
+ 7231 8
= 7233 7234
all 7235
spec 23 7144 1612
spec 7236 7156 7237
spec 7230 112 7238
subst 7185 7187 7150 7227 7239
refl 7180
law 7241
subst 7184 7179 7150 7240 7242
+ 7169 1
+ 7162 7228
= 7244 7245
* 17 7202
+ 7247 5
+ 7248 1
+ 7247 8
= 7249 7250
all 7251
spec 23 7143 1612
spec 7252 7157 7253
spec 7246 112 7254
subst 7178 7180 7151 7243 7255
refl 7174
law 7257
subst 7177 7173 7151 7256 7258
+ 7170 1
+ 5 7244
= 7260 7261
spec 23 1 1612
spec 22 7158 7263
spec 7262 112 7264
subst 7172 7174 7152 7259 7265
= 7122 2561
= 7121 1
+ 7142 225
+ 51 7269
* 13 7270
+ 7161 567
+ 51 7272
* 4675 7273
= 7274 1
+ 7143 7144
+ 1 7276
+ 7277 7156
+ 7162 7163
+ 5 7279
+ 7280 7167
= 7281 1
+ 7276 7156
+ 1 7283
+ 7279 7167
+ 5 7285
= 7286 8
+ 7279 1
+ 7162 7190
= 7288 7289
spec 7252 7144 7253
spec 7290 7156 7291
refl 7284
law 7293
subst 7287 7283 7158 7292 7294
+ 7280 1
+ 5 7288
= 7296 7297
spec 22 7276 7263
spec 7298 7156 7299
subst 7282 7284 7159 7295 7300
* 1 7270
* 5 7270
+ 7302 7303
* 5 7273
* 17 7273
+ 7305 7306
= 7307 1
+ 7277 7303
+ 7280 7306
= 7310 7296
= 7306 1
* 5 51
* 5 7269
+ 7313 7314
* 17 51
* 17 7272
+ 7316 7317
= 7318 1
+ 5 7314
+ 17 7317
= 7321 25
+ 7161 1
* 17 7323
+ 7164 70
= 7324 7325
* 112 8
+ 148 847
= 7327 7328
all 7329
spec 74 5 1612
spec 7330 7142 7331
spec 7326 225 7332
refl 7320
law 7334
subst 7322 7314 7155 7333 7335
+ 1 7317
= 7318 7337
spec 53 5 1612
refl 7315
law 7340
subst 7338 7313 5 7339 7341
subst 7319 7320 7156 7336 7342
* 17 341
+ 7316 70
= 7344 7345
spec 7330 51 7331
spec 7346 7269 7347
subst 7312 7315 7156 7343 7348
refl 7309
law 7350
subst 7311 7303 7156 7349 7351
+ 1 7306
= 7307 7353
= 7305 1
* 1 7269
+ 52 7356
* 5 7272
+ 7313 7358
= 7359 1
+ 1 7356
+ 5 7358
= 7362 8
* 5 7323
+ 7162 59
= 7364 7365
spec 74 1 1612
spec 73 7142 7367
spec 7366 225 7368
refl 7361
law 7370
subst 7363 7356 7276 7369 7371
+ 1 7358
= 7359 7373
spec 53 1 1612
refl 7357
law 7376
subst 7374 52 1 7375 7377
subst 7360 7361 7277 7372 7378
* 5 341
+ 7313 59
= 7380 7381
spec 73 51 7367
spec 7382 7269 7383
subst 7355 7357 7277 7379 7384
refl 7304
law 7386
subst 7354 7302 7277 7385 7387
subst 7308 7309 7278 7352 7388
* 4675 1
+ 59 70
= 7390 7391
spec 80 1 1612
spec 79 5 7393
spec 7392 7270 7394
subst 7275 7304 7278 7389 7395
subst 7275 7278 7159 7301 7396
* 13 4364
* 4675 6061
= 7399 7390
= 6061 1
+ 7269 51
+ 7272 51
= 7403 1
+ 51 225
+ 7142 7405
+ 7161 341
+ 51 7323
= 7407 7408
+ 7202 8
+ 7202 1
+ 5 7411
= 7410 7412
all 7413
spec 34 7142 1612
spec 7414 51 7415
spec 7409 225 7416
+ 7142 2136
+ 567 51
+ 7161 7419
= 7420 7323
+ 1 567
= 1823 7422
spec 15 225 1612
spec 7423 51 7424
refl 7418
law 7426
subst 7421 2136 7405 7425 7427
+ 7272 1
+ 7161 1823
= 7429 7430
+ 7202 5
+ 7432 1
= 7433 7410
all 7434
spec 23 7142 1612
spec 7435 225 7436
spec 7431 51 7437
subst 7404 7418 7406 7428 7438
subst 7404 7406 7270 7417 7439
s 7269
= 1 7403
+ 7269 0
s 7443
+ 7272 0
s 7445
= 7446 193
add0 7269
law 7448
refl 7444
law 7450
subst 7447 7443 7269 7449 7451
addS 7269 0
law 7453
subst 7404 7444 7441 7452 7454
refl 7402
law 7456
subst 7442 7402 7441 7455 7457
= 6061 193
= 6060 1
* 2122 225
* 7405 567
= 7462 1
+ 225 7142
spec 7423 7142 7424
+ 3941 7142
* 51 567
+ 7467 7161
+ 1 7161
= 7468 7469
spec 56 225 1612
refl 7466
law 7472
subst 7470 3941 225 7471 7473
* 7405 1
* 225 1
+ 55 7476
= 7475 7477
+ 51 5
* 7479 1
+ 55 59
= 7480 7481
all 7482
spec 80 51 1612
spec 7483 127 7484
spec 7478 225 7485
subst 7463 7466 7464 7474 7486
subst 7463 7464 7269 7465 7487
* 1 567
= 6060 7489
= 226 1
= 1 2136
= 2136 1
+ 127 0
s 7494
= 1576 193
add0 127
law 7497
refl 7495
law 7499
subst 7496 7494 127 7498 7500
addS 127 0
law 7502
subst 7493 7495 223 7501 7503
refl 2134
law 7505
subst 7492 2134 223 7504 7506
subst 7491 2134 2122 2142 7507
refl 4363
law 7509
subst 7490 223 2122 7508 7510
subst 7460 7461 7269 7488 7511
refl 4364
law 7513
subst 7459 4363 7269 7512 7514
subst 7401 7441 7402 7458 7515
subst 7401 7402 7270 7440 7516
refl 7398
law 7518
subst 7400 4364 7270 7517 7519
= 7121 6066
spec 6637 1 6638
refl 7117
law 7523
subst 7521 8 13 7522 7524
subst 7268 7398 7271 7520 7525
subst 7268 7271 7159 7397 7526
refl 7118
law 7528
subst 7267 7117 7159 7527 7529
subst 7154 7160 7152 7266 7530
subst 7153 7118 7152 7531 7529
+ 7149 7277
+ 7165 127
+ 7164 7534
+ 17 7535
+ 7536 7280
= 7537 1
+ 7144 7148
+ 7143 7539
+ 1 7540
+ 5 7541
+ 7163 7535
+ 7162 7543
+ 5 7544
+ 17 7545
= 7546 1
+ 5 7540
+ 1 7548
+ 17 7544
+ 5 7550
= 7551 8
= 7550 1
+ 5 7539
+ 7143 7554
+ 17 7543
+ 7162 7556
= 7557 7183
+ 17 7190
+ 7163 25
= 7559 7560
+ 5 113
= 7218 7562
all 7563
spec 34 5 1612
spec 7564 7144 7565
spec 7561 7148 7566
refl 7555
law 7568
subst 7558 7554 7150 7567 7569
+ 17 7183
+ 7162 25
= 7571 7572
spec 7564 7143 7565
spec 7573 7539 7574
subst 7553 7555 7151 7570 7575
refl 7549
law 7577
subst 7552 7548 7151 7576 7578
spec 7564 1 7565
spec 32 7540 7580
subst 7547 7549 7152 7579 7581
+ 7148 7277
+ 5 7583
+ 7535 7280
+ 17 7585
= 7586 25
= 7585 1
+ 7144 7147
+ 7143 7589
+ 1 7590
+ 7145 7591
+ 7163 7534
+ 7162 7593
+ 5 7594
+ 7164 7595
= 7596 1
+ 7145 7590
+ 1 7598
+ 7164 7594
+ 5 7600
= 7601 8
= 7600 1
+ 7145 7589
+ 7143 7604
+ 7164 7593
+ 7162 7606
= 7607 7183
+ 7164 7190
+ 7164 1
+ 7163 7610
= 7609 7611
+ 7203 1
+ 5 7613
= 7206 7614
all 7615
spec 34 7145 1612
spec 7616 7144 7617
spec 7612 7147 7618
refl 7605
law 7620
subst 7608 7604 7539 7619 7621
+ 7164 7183
+ 7162 7610
= 7623 7624
spec 7616 7143 7617
spec 7625 7589 7626
subst 7603 7605 7540 7622 7627
refl 7599
law 7629
subst 7602 7598 7540 7628 7630
+ 7164 8
+ 5 7610
= 7632 7633
spec 7616 1 7617
spec 7634 7590 7635
subst 7597 7599 7541 7631 7636
+ 7147 7277
+ 7145 7638
+ 7534 7280
+ 7164 7640
= 7641 7610
= 7640 1
+ 7144 112
+ 7143 7644
+ 1 7645
+ 7146 7646
+ 7163 127
+ 7162 7648
+ 5 7649
+ 7165 7650
= 7651 1
+ 7146 7645
+ 1 7653
+ 7165 7649
+ 5 7655
= 7656 8
= 7655 1
+ 7146 7644
+ 7143 7659
+ 7165 7648
+ 7162 7661
= 7662 7183
+ 7165 7190
+ 7163 7199
= 7664 7665
* 112 515
+ 7667 8
+ 7667 1
+ 5 7669
= 7668 7670
all 7671
spec 34 7146 1612
spec 7672 7144 7673
spec 7666 112 7674
refl 7660
law 7676
subst 7663 7659 7589 7675 7677
+ 7165 7183
+ 7162 7199
= 7679 7680
spec 7672 7143 7673
spec 7681 7644 7682
subst 7658 7660 7590 7678 7683
refl 7654
law 7685
subst 7657 7653 7590 7684 7686
+ 7165 8
+ 5 7199
= 7688 7689
spec 7672 1 7673
spec 7690 7645 7691
subst 7652 7654 7591 7687 7692
+ 112 7277
+ 7146 7694
+ 127 7280
+ 7165 7696
= 7697 7199
= 7696 1
+ 112 7276
+ 1 7700
+ 127 7279
+ 5 7702
= 7703 8
= 7702 1
+ 112 7144
+ 7143 7706
+ 127 7163
+ 7162 7708
= 7709 7183
spec 2562 7144 2563
refl 7707
law 7712
subst 7710 7706 7644 7711 7713
+ 127 7183
+ 7162 128
= 7715 7716
+ 225 8
+ 5 1812
= 7718 7719
all 7720
spec 34 112 1612
spec 7721 7143 7722
spec 7717 7144 7723
subst 7705 7707 7645 7714 7724
refl 7701
law 7726
subst 7704 7700 7645 7725 7727
spec 7721 1 7722
spec 2129 7276 7729
subst 7699 7701 7646 7728 7730
refl 7695
law 7732
subst 7698 7694 7646 7731 7733
+ 7534 1
+ 7165 128
= 7735 7736
+ 7667 5
+ 7738 1
= 7739 7668
all 7740
spec 23 7146 1612
spec 7741 112 7742
spec 7737 7277 7743
subst 7643 7695 7647 7734 7744
subst 7643 7647 7591 7693 7745
refl 7639
law 7747
subst 7642 7638 7591 7746 7748
+ 7535 1
+ 7164 7735
= 7750 7751
spec 7208 7147 7209
spec 7752 7277 7753
subst 7588 7639 7592 7749 7754
subst 7588 7592 7541 7637 7755
refl 7584
law 7757
subst 7587 7583 7541 7756 7758
+ 7536 1
+ 17 7750
= 7760 7761
spec 7220 7148 7221
spec 7762 7277 7763
subst 7538 7584 7542 7759 7764
subst 7538 7542 7152 7582 7765
+ 7149 6881
+ 7536 7134
= 7768 7760
= 7134 1
* 7270 1
* 7273 5
= 7772 1
* 7269 1
+ 55 7774
* 7272 5
+ 342 7776
= 7777 1
+ 1 7774
+ 5 7776
= 7780 8
= 7776 1
* 7142 1
+ 7783 7476
* 7161 5
* 567 5
+ 7785 7786
= 7787 1
+ 7143 7476
+ 7162 7786
= 7790 7183
* 567 1
= 7792 7489
spec 66 225 1612
spec 7793 1 7794
refl 7789
law 7796
subst 7791 7476 7144 7795 7797
+ 1 7786
= 7787 7799
= 7785 1
* 127 7144
* 225 7163
= 7803 1
* 1 127
* 7805 225
* 7146 1
* 5 7476
= 7807 7808
spec 86 1 1612
spec 85 127 7810
spec 7809 225 7811
* 127 1
* 7813 225
* 225 5
* 7815 567
= 7816 7489
= 7476 7144
spec 66 127 1612
spec 7818 1 7819
refl 7814
law 7821
subst 7817 7813 7805 7820 7822
= 1 7816
* 7815 1
* 225 59
= 7825 7826
* 7786 1
* 567 59
= 7828 7829
all 7830
spec 86 127 1612
spec 7831 1 7832
spec 7827 225 7833
subst 7824 7814 7802 7834 7822
subst 7804 7814 7806 7823 7835
subst 7804 7806 7143 7812 7836
* 127 7476
* 225 7786
= 7839 7476
refl 7838
law 7841
subst 7840 7476 7144 7795 7842
* 7161 1
* 225 7792
= 7844 7845
spec 7831 225 7832
spec 7846 1 7847
subst 7801 7838 7802 7843 7848
subst 7801 7802 7143 7837 7849
refl 7784
law 7851
subst 7800 7783 7143 7850 7852
subst 7788 7789 7276 7798 7853
* 7272 1
+ 7844 7792
= 7855 7856
* 7432 1
* 7202 1
+ 7859 59
= 7858 7860
all 7861
spec 80 7142 1612
spec 7862 225 7863
spec 7857 1 7864
subst 7782 7784 7276 7854 7865
refl 7779
law 7867
subst 7781 7774 7276 7866 7868
+ 1 7776
= 7777 7870
spec 56 1 1612
refl 7775
law 7873
subst 7871 55 1 7872 7874
subst 7778 7779 7277 7869 7875
* 7273 1
+ 55 7855
= 7877 7878
spec 7483 7269 7484
spec 7879 1 7880
subst 7773 7775 7277 7876 7881
= 7134 64
subst 7883 4364 7270 7517 7137
subst 7770 7771 7277 7882 7884
refl 7767
law 7886
subst 7769 6881 7277 7885 7887
+ 1 7134
= 7140 7889
= 7131 1
= 7131 2561
= 7130 1
= 7130 70
refl 7124
law 7895
subst 7894 4364 7270 7517 7896
subst 7893 7303 7156 7349 7897
refl 7125
law 7899
subst 7892 7124 7156 7898 7900
subst 7891 7186 7149 7224 7901
+ 7125 6881
refl 7903
law 7904
subst 7890 7125 7149 7902 7905
subst 7141 7767 7533 7888 7906
subst 7141 7533 7152 7766 7907
subst 7141 7152 7118 7532 7908
subst 7133 6881 17 7139 7909
subst 7123 7125 567 7129 7910
mp 7119 7120 7911
intro 7912
mp 7116 1612 7913
intro 7914
gen 7915
mp 7110 1612 7916
intro 7917
dne 7918
mp 7107 1612 7919
intro 7920
gen 7921
mp 317 7102 7922
intro 7923
dne 7924
mp 1014 7096 7925
intro 7926
intro 7927
intro 7928
gen 7929
gen 7930
gen 7931
gen 7932
gen 7933
mp 1024 7089 7934
intro 7935
* 127 112
+ 7937 17
* 1124 7938
+ 112 7939
= 7940 1
* 5 112
* 1 7942
* 17 112
* 1 7944
* 112 112
* 17 7946
* 1 7947
+ 17 7944
+ 5 7949
+ 7948 7950
+ 7945 7951
+ 7943 7952
+ 64 7953
* 5 7938
+ 7955 112
* 7956 223
+ 7957 17
= 1 7958
= 7958 1
+ 7948 7949
+ 7945 7961
+ 7943 7962
+ 64 7963
+ 7964 5
* 5 17
* 17 127
* 5 7967
* 112 127
* 5 7969
* 127 127
* 112 7971
* 5 7972
+ 112 7969
+ 7973 7974
+ 7970 7975
+ 7968 7976
+ 7966 7977
+ 7978 17
= 7979 1
+ 7963 5
+ 64 7981
+ 7977 17
+ 7966 7983
+ 7966 1
= 7984 7985
= 7983 1
+ 7962 5
+ 7943 7988
+ 7976 17
+ 7968 7990
+ 7968 1
= 7991 7992
= 7990 1
+ 7961 5
+ 7945 7995
+ 7975 17
+ 7970 7997
+ 7970 1
= 7998 7999
= 7997 1
+ 7949 5
+ 7948 8002
+ 7974 17
+ 7973 8004
+ 7973 1
= 8005 8006
= 8004 1
+ 5 7944
+ 17 8009
+ 112 25
+ 17 113
= 8011 8012
spec 2130 5 2131
spec 8013 7944 8014
+ 7944 5
+ 17 8016
+ 7969 17
+ 112 8018
= 8019 113
+ 7969 1
+ 1 7969
= 8021 8022
spec 15 7944 1612
spec 8023 5 8024
refl 8017
law 8026
subst 8020 8016 8009 8025 8027
+ 7974 1
+ 112 8021
= 8029 8030
spec 2152 7944 2153
spec 8031 5 8032
subst 8008 8017 8010 8028 8033
subst 8008 8010 7950 8015 8034
refl 8003
law 8036
subst 8007 8002 7950 8035 8037
+ 7975 1
+ 7973 8029
= 8039 8040
* 225 225
* 127 8042
* 17 8043
+ 8044 5
+ 8045 1
+ 8044 8
= 8046 8047
all 8048
spec 23 7948 1612
spec 8049 7949 8050
spec 8041 5 8051
subst 8001 8003 7951 8038 8052
refl 7996
law 8054
subst 8000 7995 7951 8053 8055
+ 7976 1
+ 7970 8039
= 8057 8058
* 17 7142
+ 8060 5
+ 8061 1
+ 8060 8
= 8062 8063
all 8064
spec 23 7945 1612
spec 8065 7961 8066
spec 8059 5 8067
subst 7994 7996 7952 8056 8068
refl 7989
law 8070
subst 7993 7988 7952 8069 8071
+ 7977 1
+ 7968 8057
= 8073 8074
* 112 225
* 17 8076
+ 8077 5
+ 8078 1
+ 8077 8
= 8079 8080
all 8081
spec 23 7943 1612
spec 8082 7962 8083
spec 8075 5 8084
subst 7987 7989 7953 8072 8085
refl 7982
law 8087
subst 7986 7981 7953 8086 8088
+ 7978 1
+ 7966 8073
= 8090 8091
+ 8016 1
+ 7944 8
= 8093 8094
all 8095
spec 23 64 1612
spec 8096 7963 8097
spec 8092 5 8098
subst 7980 7982 7954 8089 8099
= 7958 42
= 7957 1
+ 7945 17
+ 64 8103
* 8104 2186
+ 7970 112
+ 7966 8106
* 8107 2122
= 8108 1
+ 64 7943
+ 8110 7962
+ 7966 7968
+ 8112 1
+ 7966 7992
= 8113 8114
spec 8096 7943 8097
spec 8115 7962 8116
* 64 2186
* 8103 2186
+ 8118 8119
* 7966 2122
* 8106 2122
+ 8121 8122
= 8123 1
+ 8110 8119
+ 8112 8122
= 8126 8113
= 8122 1
+ 7945 7948
+ 8129 7949
+ 7970 7973
+ 8131 1
+ 7970 8006
= 8132 8133
spec 8065 7948 8066
spec 8134 7949 8135
* 7945 2186
* 17 2186
+ 8137 8138
* 7970 2122
* 112 2122
+ 8140 8141
= 8142 1
+ 8129 8138
+ 8131 8141
= 8145 8132
= 8141 1
+ 7316 7944
* 112 51
+ 8149 7969
= 8150 8022
spec 53 17 1612
refl 8148
law 8153
subst 8151 7316 17 8152 8154
* 112 341
+ 8149 847
= 8156 8157
* 127 8
* 127 5
+ 8160 7813
= 8159 8161
all 8162
spec 74 17 1612
spec 8163 51 8164
spec 8158 112 8165
subst 8147 8148 7949 8155 8166
refl 8144
law 8168
subst 8146 8138 7949 8167 8169
+ 1 8141
= 8142 8171
= 8140 1
* 7945 51
* 7945 112
+ 8174 8175
* 7970 51
* 7970 127
+ 8177 8178
= 8179 1
+ 7945 8175
+ 7970 8178
= 8182 7999
= 8178 1
* 7944 112
* 1 8185
* 7969 127
* 5 8187
= 8188 59
* 7969 1
* 112 7813
= 8190 8191
* 8160 1
* 127 59
= 8193 8194
all 8195
spec 86 17 1612
spec 8196 112 8197
spec 8192 112 8198
refl 8186
law 8200
subst 8189 8185 7947 8199 8201
* 7970 1
* 5 8190
= 8203 8204
spec 85 7944 7810
spec 8205 112 8206
subst 8184 8186 7948 8202 8207
refl 8181
law 8209
subst 8183 8175 7948 8208 8210
+ 1 8178
= 8179 8212
spec 53 7945 1612
refl 8176
law 8215
subst 8213 8174 7945 8214 8216
subst 8180 8181 8129 8211 8217
* 7970 341
+ 8177 8203
= 8219 8220
* 8060 8
* 8060 5
* 8060 1
+ 8223 8224
= 8222 8225
all 8226
spec 74 7945 1612
spec 8227 51 8228
spec 8221 112 8229
subst 8173 8176 8129 8218 8230
refl 8139
law 8232
subst 8172 8137 8129 8231 8233
subst 8143 8144 8130 8170 8234
* 8106 1
+ 8203 847
= 8236 8237
* 8061 1
+ 8224 59
= 8239 8240
all 8241
spec 80 7945 1612
spec 8242 17 8243
spec 8238 2186 8244
subst 8128 8139 8130 8235 8245
subst 8128 8130 7962 8136 8246
refl 8125
law 8248
subst 8127 8119 7962 8247 8249
+ 1 8122
= 8123 8251
= 8121 1
* 64 51
* 64 112
+ 8254 8255
* 7966 51
* 7966 127
+ 8257 8258
= 8259 1
+ 64 8255
+ 7966 8258
= 8262 7985
* 7966 1
* 5 70
= 8264 8265
spec 85 5 7810
spec 8266 112 8267
refl 8261
law 8269
subst 8263 8255 7943 8268 8270
+ 1 8258
= 8259 8272
spec 53 64 1612
refl 8256
law 8275
subst 8273 8254 64 8274 8276
subst 8260 8261 8110 8271 8277
* 7966 341
+ 8257 8264
= 8279 8280
* 7944 8
* 7944 5
* 7944 1
+ 8283 8284
= 8282 8285
all 8286
spec 74 64 1612
spec 8287 51 8288
spec 8281 112 8289
subst 8253 8256 8110 8278 8290
refl 8120
law 8292
subst 8252 8118 8110 8291 8293
subst 8124 8125 8111 8250 8294
* 8107 1
+ 8264 8236
= 8296 8297
* 8016 1
+ 8284 59
= 8299 8300
all 8301
spec 80 64 1612
spec 8302 8103 8303
spec 8298 2186 8304
subst 8109 8120 8111 8295 8305
subst 8109 8111 7964 8117 8306
* 8104 246
* 8107 223
= 8309 8296
= 223 1
spec 2562 51 2563
= 1 2134
= 2134 1
= 7495 193
add0 112
law 8316
refl 2218
law 8318
subst 8315 2217 112 8317 8319
addS 112 0
law 8321
subst 8314 2218 246 8320 8322
refl 2213
law 8324
subst 8313 2213 246 8323 8325
subst 8311 2213 2186 8312 8326
refl 8308
law 8328
subst 8310 246 2186 8327 8329
* 1 223
= 7957 8331
= 7956 1
+ 64 7945
+ 8334 17
+ 7966 7970
+ 8336 1
+ 7966 7999
= 8337 8338
spec 8096 7945 8097
spec 8339 17 8340
= 7956 2209
= 7955 1
* 1 8009
* 5 25
+ 7966 59
= 8345 8346
spec 73 5 7367
spec 8347 7944 8348
= 7955 59
= 7938 1
= 7938 42
= 7813 7805
spec 66 112 1612
spec 8353 17 8354
refl 993
law 8356
subst 8352 903 7944 8355 8357
subst 8351 8016 8009 8025 8358
refl 996
law 8360
subst 8350 993 8009 8359 8361
subst 8343 8344 8334 8349 8362
refl 997
law 8364
subst 8342 996 8334 8363 8365
subst 8333 8335 8104 8341 8366
refl 998
law 8368
subst 8332 997 8104 8367 8369
subst 8102 8308 8105 8330 8370
subst 8102 8105 7964 8307 8371
refl 999
law 8373
subst 8101 998 7964 8372 8374
subst 7960 7965 7954 8100 8375
subst 7959 999 7954 8376 8374
+ 7948 8009
+ 7945 8378
+ 7943 8379
+ 64 8380
+ 17 8381
+ 17 7969
+ 7973 8383
+ 7970 8384
+ 7968 8385
+ 7966 8386
+ 112 8387
= 8388 1
+ 17 8380
+ 64 8390
+ 112 8386
+ 7966 8392
= 8393 7985
= 8392 1
+ 17 8379
+ 7943 8396
+ 112 8385
+ 7968 8398
= 8399 7992
= 8398 1
+ 17 8378
+ 7945 8402
+ 112 8384
+ 7970 8404
= 8405 7999
= 8404 1
+ 7948 8010
+ 112 8383
+ 7973 8409
= 8410 8006
refl 8408
law 8412
subst 8411 8010 7950 8015 8413
+ 112 8006
+ 7973 113
= 8415 8416
spec 2130 7948 2131
spec 8417 8009 8418
subst 8407 8408 7951 8414 8419
refl 8403
law 8421
subst 8406 8402 7951 8420 8422
+ 112 7999
+ 7970 113
= 8424 8425
spec 2130 7945 2131
spec 8426 8378 8427
subst 8401 8403 7952 8423 8428
refl 8397
law 8430
subst 8400 8396 7952 8429 8431
+ 112 7992
+ 7968 113
= 8433 8434
spec 2130 7943 2131
spec 8435 8379 8436
subst 8395 8397 7953 8432 8437
refl 8391
law 8439
subst 8394 8390 7953 8438 8440
+ 112 7985
+ 7966 113
= 8442 8443
spec 2130 64 2131
spec 8444 8380 8445
subst 8389 8391 7954 8441 8446
= 7940 113
= 7939 1
* 1 112
+ 1 8450
+ 51 8451
* 8452 8009
* 5 127
+ 5 8454
+ 51 8455
* 8456 8383
= 8457 1
+ 7943 8129
+ 64 8459
+ 8009 8460
+ 7968 8131
+ 7966 8462
+ 8383 8463
= 8464 1
+ 7948 7944
+ 7945 8466
+ 7943 8467
+ 64 8468
+ 5 8469
+ 7973 7969
+ 7970 8471
+ 7968 8472
+ 7966 8473
+ 17 8474
= 8475 1
+ 5 8468
+ 64 8477
+ 17 8473
+ 7966 8479
= 8480 7985
= 8479 1
+ 5 8467
+ 7943 8483
+ 17 8472
+ 7968 8485
= 8486 7992
= 8485 1
+ 5 8466
+ 7945 8489
+ 17 8471
+ 7970 8491
= 8492 7999
+ 17 8006
+ 7973 25
= 8494 8495
spec 7564 7948 7565
spec 8496 7944 8497
refl 8490
law 8499
subst 8493 8489 8378 8498 8500
+ 17 7999
+ 7970 25
= 8502 8503
spec 7564 7945 7565
spec 8504 8466 8505
subst 8488 8490 8379 8501 8506
refl 8484
law 8508
subst 8487 8483 8379 8507 8509
+ 17 7992
+ 7968 25
= 8511 8512
spec 7564 7943 7565
spec 8513 8467 8514
subst 8482 8484 8380 8510 8515
refl 8478
law 8517
subst 8481 8477 8380 8516 8518
+ 17 7985
+ 7966 25
= 8520 8521
spec 7564 64 7565
spec 8522 8468 8523
subst 8476 8478 8381 8519 8524
+ 7944 8460
+ 5 8526
+ 7969 8463
+ 17 8528
= 8529 25
= 8528 1
+ 7944 8459
+ 64 8532
+ 7969 8462
+ 7966 8534
= 8535 7985
= 8534 1
+ 7944 8129
+ 7943 8538
+ 7969 8131
+ 7968 8540
= 8541 7992
= 8540 1
+ 7944 7948
+ 7945 8544
+ 7969 7973
+ 7970 8546
= 8547 7999
spec 8023 7948 8024
refl 8545
law 8550
subst 8548 8544 8466 8549 8551
+ 7969 7999
+ 7970 8021
= 8553 8554
+ 7142 8
+ 7142 1
+ 5 8557
= 8556 8558
all 8559
spec 34 7944 1612
spec 8560 7945 8561
spec 8555 7948 8562
subst 8543 8545 8467 8552 8563
refl 8539
law 8565
subst 8542 8538 8467 8564 8566
+ 7969 7992
+ 7968 8021
= 8568 8569
spec 8560 7943 8561
spec 8570 8129 8571
subst 8537 8539 8468 8567 8572
refl 8533
law 8574
subst 8536 8532 8468 8573 8575
+ 7969 7985
+ 7966 8021
= 8577 8578
spec 8560 64 8561
spec 8579 8459 8580
subst 8531 8533 8469 8576 8581
refl 8527
law 8583
subst 8530 8526 8469 8582 8584
+ 8383 1
+ 17 8021
= 8586 8587
spec 7220 7944 7221
spec 8588 8460 8589
subst 8465 8527 8470 8585 8590
subst 8465 8470 8381 8525 8591
* 51 8009
* 8451 8009
+ 8593 8594
* 51 8383
* 8455 8383
+ 8596 8597
= 8598 1
+ 8009 8594
+ 8383 8597
= 8601 8586
= 8597 1
+ 7943 7948
+ 8334 8604
+ 7968 7973
+ 8336 8606
= 8607 1
+ 7945 8604
+ 64 8609
+ 7970 8606
+ 7966 8611
= 8612 7985
+ 7970 7992
+ 7968 7999
= 8614 8615
+ 8060 1
+ 5 8617
= 8063 8618
all 8619
spec 34 7945 1612
spec 8620 7943 8621
spec 8616 7948 8622
refl 8610
law 8624
subst 8613 8609 8459 8623 8625
spec 8339 8604 8340
subst 8608 8610 8460 8626 8627
* 8450 8009
+ 8344 8629
* 5 8383
* 8454 8383
+ 8631 8632
= 8633 1
+ 8334 8629
+ 8336 8632
= 8636 8337
= 8632 1
* 8450 5
* 8450 7944
+ 8639 8640
* 8454 17
* 8454 7969
+ 8642 8643
= 8644 1
+ 7943 8640
+ 7968 8643
= 8647 7992
= 8643 1
* 112 7944
* 1 8650
* 127 7969
* 5 8652
= 8653 59
= 8652 1
* 903 112
* 7937 127
= 8657 7805
refl 8656
law 8659
subst 8658 903 7944 8355 8660
= 1 8657
* 7937 1
* 127 847
= 8663 8664
all 7827
spec 86 112 1612
spec 8666 17 8667
spec 8665 112 8668
subst 8662 8656 8650 8669 8660
subst 8655 8656 8185 8661 8670
subst 8655 8185 7947 8199 8671
refl 8651
law 8673
subst 8654 8650 7947 8672 8674
* 8454 1
* 5 7813
= 8676 8677
spec 85 112 7810
spec 8678 7944 8679
subst 8649 8651 7948 8675 8680
refl 8646
law 8682
subst 8648 8640 7948 8681 8683
+ 1 8643
= 8644 8685
= 8642 1
* 1 148
* 5 146
= 8689 59
spec 8353 5 8354
refl 8688
law 8692
subst 8690 148 7942 8691 8693
spec 8678 5 8679
subst 8687 8688 7943 8694 8695
refl 8641
law 8697
subst 8686 8639 7943 8696 8698
subst 8645 8646 8604 8684 8699
* 8454 25
+ 8642 8676
= 8701 8702
* 17 225
* 8704 8
* 8704 5
* 8704 1
+ 8706 8707
= 8705 8708
all 8709
spec 74 8450 1612
spec 8710 5 8711
spec 8703 7944 8712
subst 8638 8641 8604 8700 8713
refl 8635
law 8715
subst 8637 8629 8604 8714 8716
+ 1 8632
= 8633 8718
refl 8630
law 8720
subst 8719 8344 8334 8349 8721
subst 8634 8635 8605 8717 8722
* 8455 1
+ 59 8676
= 8724 8725
spec 79 8450 7393
spec 8726 8009 8727
subst 8603 8630 8605 8723 8728
subst 8603 8605 8460 8628 8729
refl 8600
law 8731
subst 8602 8594 8460 8730 8732
+ 1 8597
= 8598 8734
= 8596 1
* 51 7944
+ 342 8737
* 51 7969
+ 3399 8739
= 8740 1
+ 5 8737
+ 17 8739
= 8743 25
spec 56 7944 1612
refl 8742
law 8746
subst 8744 8737 7944 8745 8747
+ 1 8739
= 8740 8749
spec 56 5 1612
refl 8738
law 8752
subst 8750 342 5 8751 8753
subst 8741 8742 8009 8748 8754
* 51 25
+ 3399 55
= 8756 8757
* 51 8
+ 342 55
= 8759 8760
all 8761
spec 74 51 1612
spec 8762 5 8763
spec 8758 7944 8764
subst 8736 8738 8009 8755 8765
refl 8595
law 8767
subst 8735 8593 8009 8766 8768
subst 8599 8600 8461 8733 8769
* 8456 1
+ 55 8724
= 8771 8772
spec 7483 8451 7484
spec 8773 8009 8774
subst 8458 8595 8461 8770 8775
subst 8458 8461 8381 8592 8776
* 8452 993
* 8456 7938
= 8779 8771
refl 8778
law 8781
subst 8780 993 8009 8359 8782
* 1 7938
= 7939 8784
= 1124 1
+ 8451 51
+ 8455 51
= 8788 1
+ 51 8450
+ 1 8790
+ 5 341
+ 51 8
= 8792 8793
spec 34 1 1612
spec 33 51 8795
spec 8794 8450 8796
+ 8450 51
+ 1 8798
+ 8454 51
+ 5 8800
= 8801 8
+ 8454 1
+ 1 8454
= 8803 8804
spec 15 8450 1612
spec 8805 51 8806
refl 8799
law 8808
subst 8802 8798 8790 8807 8809
+ 8455 1
+ 5 8803
= 8811 8812
spec 22 8450 7263
spec 8813 51 8814
subst 8789 8799 8791 8810 8815
subst 8789 8791 8452 8797 8816
s 8451
= 1 8788
+ 8451 0
s 8820
+ 8455 0
s 8822
= 8823 193
add0 8451
law 8825
refl 8821
law 8827
subst 8824 8820 8451 8826 8828
addS 8451 0
law 8830
subst 8789 8821 8818 8829 8831
refl 8787
law 8833
subst 8819 8787 8818 8832 8834
= 1124 193
= 231 1
* 2186 1
* 2122 5
= 8839 1
+ 55 847
+ 342 8160
= 8842 1
+ 1 847
+ 5 8160
= 8845 8
spec 8353 1 8354
refl 8844
law 8848
subst 8846 847 8450 8847 8849
+ 1 8160
= 8842 8851
refl 8841
law 8853
subst 8852 55 1 7872 8854
subst 8843 8844 8451 8850 8855
* 2122 1
+ 55 7813
= 8857 8858
spec 7483 112 7484
spec 8859 1 8860
subst 8840 8841 8451 8856 8861
= 231 64
refl 251
law 8864
subst 8863 246 2186 8327 8865
subst 8837 8838 8451 8862 8866
refl 992
law 8868
subst 8836 251 8451 8867 8869
subst 8786 8818 8787 8835 8870
subst 8786 8787 8452 8817 8871
refl 994
law 8873
subst 8785 992 8452 8872 8874
subst 8449 8778 8453 8783 8875
subst 8449 8453 8381 8777 8876
refl 995
law 8878
subst 8448 994 8381 8877 8879
subst 7941 8382 7954 8447 8880
subst 7941 7954 999 8377 8881
gen 8882
gen 8883
gen 8884
gen 8885
mp 1004 7936 8886
intro 8887
imp 973 6666
all 8889
imp 8890 89
all 8891
imp 8892 89
imp 204 8893
all 8894
spec 8894 1 1612
spec 92 1 1612
mp 92 8896 8897
intro 8898
imp 263 6666
all 8900
imp 8901 89
all 8902
imp 8903 89
imp 219 8904
imp 8894 8905
all 8906
= 7 0
imp 8908 89
all 8909
imp 8910 89
imp 8911 982
all 8912
imp 8913 89
all 8914
imp 8915 89
imp 97 8916
ind 8894
* 6 112
s 8919
* 8920 1
* 279 0
s 8922
= 8921 8923
imp 8924 89
all 8925
imp 8926 89
imp 8911 8927
all 8928
spec 8914 0 1612
spec 181 1 1612
imp 97 186
imp 5912 8932
= 419 17
imp 8934 89
all 8935
imp 8936 89
imp 108 5952
imp 8937 8938
all 8939
spec 125 193 1612
spec 8940 0 8941
spec 8933 1 8942
mp 8911 8943 1612
mp 97 8944 2616
mp 180 8931 8945
intro 8946
dne 8947
intro 8948
gen 8949
mp 8929 8930 8950
intro 8951
intro 8952
mp 8917 8918 8953
spec 6600 5 6601
mp 102 8955 6603
mp 219 8956 1612
mp 204 1612 8957
= 7 223
imp 8959 89
all 8960
imp 8961 89
* 6061 17
s 8963
= 6676 8964
imp 8965 89
all 8966
imp 8967 89
imp 8962 8968
all 8969
imp 8970 89
all 8971
imp 8972 89
* 934 5
= 8974 6882
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
all 8979
= 113 112
imp 8981 89
all 8982
imp 8983 89
* 1048 5
= 8985 6894
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
imp 6659 8992
imp 6820 8993
imp 6059 8994
imp 6052 8995
imp 5577 6109
imp 838 8997
all 8998
* 1143 5
s 6920
= 9000 9001
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
imp 219 9008
imp 6190 9009
imp 8999 9010
imp 6105 9011
all 9012
= 341 515
imp 9014 89
all 9015
imp 9016 89
= 59 655
imp 9018 89
all 9019
imp 9020 89
imp 918 9021
imp 838 9022
all 9023
* 1175 5
* 3599 1
s 9026
= 9025 9027
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 219 9034
imp 929 9035
imp 9024 9036
imp 9017 9037
all 9038
all 9039
spec 950 112 1612
spec 9040 17 9041
spec 9013 17 9042
spec 8996 5 9043
mp 914 9044 1612
mp 925 9045 1612
spec 92 17 1612
mp 8984 9046 9047
mp 1196 9048 1612
= 7 226
imp 9050 89
all 9051
imp 9052 89
* 7025 17
s 9054
= 7057 9055
imp 9056 89
all 9057
imp 9058 89
imp 9053 9059
all 9060
imp 9061 89
all 9062
imp 9063 89
= 7 568
imp 9065 89
all 9066
imp 9067 89
* 6349 1
* 6380 17
s 9070
= 9069 9071
imp 9072 89
all 9073
imp 9074 89
imp 9068 9075
all 9076
imp 9077 89
all 9078
imp 9079 89
* 127 9055
+ 9081 17
* 7025 9082
s 9083
= 7057 9084
imp 9085 89
all 9086
imp 9087 89
imp 9053 9088
all 9089
* 17 6882
+ 9091 1
spec 9078 9092 1612
* 1175 1
= 9094 5
imp 9095 89
all 9096
imp 9097 89
s 7134
* 6730 9099
* 112 9099
+ 9101 5
* 6061 9102
s 9103
= 1 9084
* 7025 1
s 9106
* 127 9107
+ 9108 1
* 7025 9109
s 9110
* 7027 9107
= 9111 9112
* 6380 1
s 9114
* 5 9115
+ 9116 1
* 6380 9117
s 9118
* 6380 5
s 9120
* 9121 9115
= 9119 9122
all 9123
spec 961 6061 1612
spec 9124 112 9125
spec 9113 5 9126
refl 9104
law 9128
subst 9105 9104 9100 9127 9129
= 1 127
imp 9131 89
* 7027 9055
= 7057 9133
imp 9134 89
all 9135
imp 9136 89
* 6380 225
s 9138
= 9094 9139
imp 9140 89
all 9141
imp 9142 89
* 9139 5
= 9094 9144
imp 9145 89
all 9146
imp 9147 89
imp 9143 9148
= 6977 17
imp 9150 89
all 9151
imp 9152 89
= 6977 69
imp 9154 89
all 9155
imp 9156 89
imp 9153 9157
all 9158
* 193 567
s 9160
spec 858 9161 1612
spec 9159 6730 9162
spec 9149 9099 9163
= 7 225
imp 9165 89
all 9166
imp 9167 89
= 9069 9139
imp 9169 89
all 9170
imp 9171 89
imp 7054 9172
spec 9173 1 1612
spec 210 1 1612
spec 209 127 9175
spec 861 1 1612
spec 860 127 9177
mp 9053 9178 1612
mp 5429 9176 9179
mp 9132 9180 1612
mp 9168 9174 9181
mp 7061 9164 9182
mp 9137 1612 9183
intro 9184
* 6380 112
s 9186
* 9139 9187
= 9069 9188
imp 9189 89
all 9190
imp 9191 89
= 1 5
refl 1
law 9194
subst 9193 1 127 1612 9195
* 568 655
s 9197
* 9198 1
= 9199 5
imp 9200 89
all 9201
imp 9202 89
* 9099 6730
= 1 9133
* 7027 1
* 1 7027
= 9206 9207
spec 66 6730 1612
spec 9208 9099 9209
refl 9100
law 9211
subst 9205 9100 9204 9210 9212
* 3550 1
= 9214 9055
imp 9215 89
all 9216
imp 9217 89
= 9199 9187
imp 9219 89
all 9220
imp 9221 89
* 9187 5
= 9199 9223
imp 9224 89
all 9225
imp 9226 89
imp 9222 9227
* 516 558
s 9229
* 9230 1
= 9231 17
imp 9232 89
all 9233
imp 9234 89
= 9231 69
imp 9236 89
all 9237
imp 9238 89
imp 9235 9239
all 9240
spec 858 3495 1612
spec 9241 9099 9242
spec 9228 6730 9243
* 3495 17
= 9245 9099
spec 9216 17 1612
mp 9246 9247 1612
intro 9248
mp 9218 9244 9249
subst 9203 9204 9100 9213 9250
subst 9192 127 1 9196 9251
mp 9137 1612 9252
intro 9253
mp 9132 9185 9254
intro 9255
dne 9256
subst 9098 9100 9104 9130 9257
intro 9258
gen 9259
mp 9090 9093 9260
intro 9261
mp 9080 1612 9262
intro 9263
gen 9264
mp 8977 1612 9265
intro 9266
dne 9267
mp 9064 1612 9268
intro 9269
gen 9270
mp 8980 9049 9271
intro 9272
dne 9273
mp 8973 1612 9274
intro 9275
gen 9276
mp 8892 8958 9277
intro 9278
dne 9279
intro 9280
intro 9281
gen 9282
mp 8907 8954 9283
mp 8895 8899 9284
intro 9285
intro 9286
gen 9287
gen 9288
mp 991 8888 9289
intro 9290
s 148
* 17 9292
+ 9293 5
* 112 9294
s 9295
= 9296 1
* 17 17
* 5 9298
* 1 9299
* 1 17
+ 9301 7966
+ 9300 9302
+ 51 9303
s 903
* 9305 9292
= 1 9306
= 9306 1
+ 51 7966
+ 51 9301
* 9309 9310
+ 51 7944
+ 51 7942
* 9312 9313
= 9314 1
+ 9300 7966
+ 9310 9316
* 5 7947
+ 9318 7944
+ 9313 9319
= 9320 1
+ 9301 9316
+ 51 9322
+ 7942 9319
+ 51 9324
= 9325 341
+ 9318 1
+ 7942 9327
+ 7942 1
+ 9318 9329
= 9328 9330
+ 7967 8
+ 7967 1
+ 5 9333
= 9332 9334
all 9335
spec 34 9301 1612
spec 9336 9300 9337
spec 9331 7966 9338
refl 9323
law 9340
subst 9326 9322 9303 9339 9341
+ 9313 1
+ 51 9329
= 9343 9344
+ 7479 1
= 9346 8793
all 9347
spec 23 51 1612
spec 9348 9301 9349
spec 9345 9316 9350
subst 9321 9323 9304 9342 9351
* 51 9310
* 7966 9310
+ 9353 9354
* 51 9313
* 7944 9313
+ 9356 9357
= 9358 1
+ 9310 9354
+ 9313 9357
= 9361 9343
= 9357 1
+ 7966 9300
+ 7944 1
+ 1 7944
= 9365 9366
spec 15 7966 1612
spec 9367 9300 9368
* 7966 9301
+ 8257 9370
* 7944 51
* 7944 7942
+ 9372 9373
= 9374 1
+ 7966 9370
+ 7944 9373
= 9377 9365
= 9373 1
* 1 9298
* 5 9380
* 5 7946
* 17 9382
= 9383 1
* 64 9298
spec 8266 9298 8267
* 59 9298
* 69 7946
* 1 7946
= 9388 9389
= 70 9301
spec 66 5 1612
spec 9391 1 9392
refl 9387
law 9394
subst 9390 59 64 9393 9395
= 1 9388
* 148 1
* 112 59
= 9398 9399
all 9400
spec 86 5 1612
spec 9401 1 9402
spec 84 9298 9403
subst 9397 9387 9381 9404 9395
subst 9384 9387 9385 9396 9405
subst 9384 9385 9300 9386 9406
* 17 9301
* 5 9408
* 112 7942
* 17 9410
= 9411 70
= 9410 1
* 9301 17
* 7942 1
* 5 847
= 9415 9416
spec 85 17 7810
spec 9417 17 9418
* 70 17
* 148 112
= 9421 8450
= 847 8450
spec 66 17 1612
spec 9423 1 9424
refl 9420
law 9426
subst 9422 70 9301 9425 9427
= 1 9421
spec 8196 1 8197
spec 9400 17 9430
subst 9429 9420 9408 9431 9427
subst 9413 9420 9414 9428 9432
subst 9413 9414 9380 9419 9433
refl 9409
law 9435
subst 9412 9408 9380 9434 9436
* 17 847
= 8284 9438
spec 9401 17 9402
spec 9439 9301 9440
subst 9379 9409 9381 9437 9441
subst 9379 9381 9300 9407 9442
refl 9376
law 9444
subst 9378 9370 9300 9443 9445
+ 1 9373
= 9374 9447
spec 53 7966 1612
refl 9371
law 9450
subst 9448 8257 7966 9449 9451
subst 9375 9376 9364 9446 9452
* 7944 341
+ 9372 8284
= 9454 9455
* 7969 8
* 7969 5
+ 9458 8190
= 9457 9459
all 9460
spec 74 7966 1612
spec 9461 51 9462
spec 9456 9301 9463
subst 9363 9371 9364 9453 9464
subst 9363 9364 9316 9369 9465
refl 9360
law 9467
subst 9362 9354 9316 9466 9468
+ 1 9357
= 9358 9470
= 9356 1
* 51 51
* 51 9301
+ 9473 9474
* 51 7942
+ 9473 9476
= 9477 1
+ 51 9474
+ 51 9476
= 9480 341
spec 56 9301 1612
refl 9479
law 9483
subst 9481 9474 9301 9482 9484
+ 1 9476
= 9477 9486
spec 56 51 1612
refl 9475
law 9489
subst 9487 9473 51 9488 9490
subst 9478 9479 9310 9485 9491
* 51 341
+ 9473 55
= 9493 9494
spec 8762 51 8763
spec 9495 9301 9496
subst 9472 9475 9310 9492 9497
refl 9355
law 9499
subst 9471 9353 9310 9498 9500
subst 9359 9360 9317 9469 9501
* 9312 1
+ 55 8284
= 9503 9504
spec 7483 7966 7484
spec 9505 9310 9506
subst 9315 9355 9317 9502 9507
subst 9315 9317 9304 9352 9508
* 9309 952
* 9312 9292
= 9511 9503
= 9292 1
+ 9301 51
+ 1 7942
= 9329 9515
spec 15 9301 1612
spec 9516 51 9517
s 9301
+ 7942 51
= 1 9520
= 9520 1
+ 9301 0
s 9523
+ 7942 0
s 9525
= 9526 193
add0 9301
law 9528
refl 9524
law 9530
subst 9527 9523 9301 9529 9531
addS 9301 0
law 9533
subst 9522 9524 9519 9532 9534
refl 9514
law 9536
subst 9521 9514 9519 9535 9537
= 9292 193
refl 952
law 9540
subst 9539 70 9301 9425 9541
subst 9513 9519 9514 9538 9542
subst 9513 9514 9310 9518 9543
refl 9510
law 9545
subst 9512 952 9310 9544 9546
* 1 9292
= 9306 9548
= 9305 1
+ 7966 51
spec 9367 51 9368
s 7966
+ 7944 51
= 1 9554
= 9554 1
+ 7966 0
s 9557
+ 7944 0
s 9559
= 9560 193
add0 7966
law 9562
refl 9558
law 9564
subst 9561 9557 7966 9563 9565
addS 7966 0
law 9567
subst 9556 9558 9553 9566 9568
refl 9551
law 9570
subst 9555 9551 9553 9569 9571
= 9305 193
spec 9423 5 9424
refl 957
law 9575
subst 9573 69 7966 9574 9576
subst 9550 9553 9551 9572 9577
subst 9550 9551 9309 9552 9578
refl 958
law 9580
subst 9549 957 9309 9579 9581
subst 9308 9510 9311 9547 9582
subst 9308 9311 9304 9509 9583
subst 9307 958 9304 9584 9581
+ 9303 51
+ 7942 7944
+ 9318 9587
+ 9588 51
= 9589 1
+ 51 9302
+ 9300 9591
+ 9318 341
+ 51 9327
= 9593 9594
* 17 7972
+ 9596 8
+ 9596 1
+ 5 9598
= 9597 9599
all 9600
spec 34 9300 1612
spec 9601 51 9602
spec 9595 9302 9603
+ 9302 51
+ 9300 9605
+ 9587 51
+ 9318 9607
= 9608 9327
= 9607 1
+ 9301 9309
+ 7942 341
= 9612 9344
spec 9336 51 9337
spec 9613 7966 9614
+ 9301 9551
+ 7942 9554
= 9617 9329
refl 9616
law 9619
subst 9618 9551 9309 9552 9620
+ 9587 1
+ 7942 9365
= 9622 9623
+ 7967 5
+ 9625 1
= 9626 9332
all 9627
spec 23 9301 1612
spec 9628 7966 9629
spec 9624 51 9630
subst 9610 9616 9611 9621 9631
subst 9610 9611 9591 9615 9632
refl 9606
law 9634
subst 9609 9605 9591 9633 9635
+ 9588 1
+ 9318 9622
= 9637 9638
+ 9596 5
+ 9640 1
= 9641 9597
all 9642
spec 23 9300 1612
spec 9643 9302 9644
spec 9639 51 9645
subst 9590 9606 9592 9636 9646
subst 9590 9592 9304 9604 9647
s 9303
= 1 9589
+ 9303 0
s 9651
+ 9588 0
s 9653
= 9654 193
add0 9303
law 9656
refl 9652
law 9658
subst 9655 9651 9303 9657 9659
addS 9303 0
law 9661
subst 9590 9652 9649 9660 9662
refl 9586
law 9664
subst 9650 9586 9649 9663 9665
= 9296 193
= 9295 1
* 1 7966
+ 9669 5
+ 1 9670
* 17 9671
* 5 7944
+ 9673 17
+ 5 9674
* 112 9675
= 9676 1
* 17 9670
+ 70 9678
* 112 9674
+ 148 9680
= 9681 1
+ 9301 9678
+ 7942 9680
= 9684 9329
= 9680 1
* 17 9669
+ 9687 69
* 112 9673
+ 9689 903
= 9690 1
+ 9300 69
+ 9318 903
= 9693 9327
refl 9692
law 9695
subst 9694 69 7966 9574 9696
+ 1 903
= 9690 9698
= 9689 1
* 17 7966
* 1 9701
* 5 8650
= 9703 59
= 8650 1
* 7966 17
spec 9439 17 9440
* 69 17
= 8656 8450
refl 9708
law 9710
subst 9709 69 7966 9574 9711
= 1 8656
* 903 1
* 112 70
= 9714 9715
spec 8196 5 8197
spec 9716 17 9717
subst 9713 9708 9701 9718 9711
subst 9705 9708 9706 9712 9719
subst 9705 9706 9299 9707 9720
refl 9702
law 9722
subst 9704 9701 9299 9721 9723
* 9301 7966
spec 9417 7966 9418
* 70 7966
* 148 7944
= 9728 7945
refl 9727
law 9730
subst 9729 70 9301 9425 9731
= 1 9728
spec 9400 7966 9430
subst 9733 9727 9687 9734 9731
subst 9700 9727 9725 9732 9735
subst 9700 9725 9702 9726 9736
subst 9700 9702 9300 9724 9737
refl 9688
law 9739
subst 9699 9687 9300 9738 9740
subst 9691 9692 9316 9697 9741
+ 9673 1
* 112 9743
+ 9689 847
= 9744 9745
spec 8163 9669 8164
spec 9746 5 9747
subst 9686 9688 9316 9742 9748
refl 9683
law 9750
subst 9685 9678 9316 9749 9751
+ 1 9680
= 9681 9753
refl 9679
law 9755
subst 9754 70 9301 9425 9756
subst 9682 9683 9322 9752 9757
spec 8163 1 8164
spec 7329 9670 9759
subst 9677 9679 9322 9758 9760
subst 9677 9322 9303 9339 9761
= 9295 847
= 9294 1
+ 9670 1
+ 9674 5
= 9766 1
+ 9669 13
+ 9673 8
+ 5 9743
= 9769 9770
* 17 7969
+ 9772 8
+ 9772 1
+ 5 9774
= 9773 9775
all 9776
spec 34 9669 1612
spec 9777 1 9778
spec 9771 5 9779
+ 9669 8
+ 9673 18
= 9782 9743
refl 9781
law 9784
subst 9783 8 13 7522 9785
+ 9674 1
+ 9673 25
= 9787 9788
+ 9772 5
+ 9790 1
= 9791 9773
all 9792
spec 23 9669 1612
spec 9793 5 9794
spec 9789 1 9795
subst 9767 9781 9768 9786 9796
subst 9767 9768 9671 9780 9797
= 9294 13
= 9293 1
* 5 9310
* 17 9313
= 9802 1
+ 5 9669
spec 6637 9669 6638
* 5 9301
+ 7313 9806
* 17 7942
+ 7316 9808
= 9809 1
+ 5 9806
+ 17 9808
= 9812 25
= 9808 1
* 64 17
spec 8266 17 8267
* 59 17
* 69 112
= 9818 8450
refl 9817
law 9820
subst 9819 59 64 9393 9821
= 1 9818
spec 84 17 9403
subst 9823 9817 9806 9824 9821
subst 9814 9817 9815 9822 9825
subst 9814 9815 9669 9816 9826
refl 9811
law 9828
subst 9813 9806 9669 9827 9829
+ 1 9808
= 9809 9831
refl 9807
law 9833
subst 9832 7313 5 7339 9834
subst 9810 9811 9804 9830 9835
spec 7346 9301 7347
subst 9803 9807 9804 9836 9837
subst 9803 9804 9670 9805 9838
= 9293 70
refl 953
law 9841
subst 9840 952 9310 9544 9842
subst 9800 9801 9670 9839 9843
refl 954
law 9845
subst 9799 953 9670 9844 9846
subst 9764 9765 9671 9798 9847
refl 955
law 9849
subst 9763 954 9671 9848 9850
subst 9668 9672 9303 9762 9851
refl 956
law 9853
subst 9667 955 9303 9852 9854
subst 9297 9649 9586 9666 9855
subst 9297 9586 9304 9648 9856
subst 9297 9304 958 9585 9857
gen 9858
gen 9859
gen 9860
mp 962 9291 9861
intro 9862
* 5725 5
* 3495 1
s 9865
= 9864 9866
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
all 9871
imp 9872 89
= 58 225
imp 9874 89
all 9875
spec 6058 193 1612
spec 490 1 1612
mp 490 9877 9878
= 113 127
imp 9880 89
all 9881
imp 9882 89
imp 1094 186
imp 5874 9884
spec 8940 17 8941
spec 9885 112 9886
+ 193 5
= 9888 17
spec 971 5 1612
+ 6 17
= 9891 1
+ 51 13
+ 168 5
= 1 9894
= 9894 1
+ 2184 5
= 9897 1
+ 51 18
= 9899 341
refl 8793
law 9901
subst 9900 8 13 7522 9902
+ 2184 1
+ 51 25
= 9904 9905
spec 9348 5 9349
spec 9906 1 9907
subst 9898 8793 9893 9903 9908
= 9894 13
= 168 1
+ 5 51
spec 6637 51 6638
= 1 2208
= 2208 1
+ 5 0
s 9916
= 2216 193
add0 5
law 9919
refl 9917
law 9921
subst 9918 9916 5 9920 9922
addS 5 0
law 9924
subst 9915 9917 6 9923 9925
refl 9912
law 9927
subst 9914 9912 6 9926 9928
subst 9911 9912 7479 9913 9929
refl 7
law 9931
subst 9910 6 7479 9930 9932
subst 9896 9346 9893 9909 9933
subst 9895 7 9893 9934 9932
+ 341 5
spec 9348 1 9349
spec 9347 5 9937
= 9891 42
= 6 1
+ 1 51
spec 15 1 1612
spec 14 51 9942
= 1 9912
= 9912 1
+ 1 0
s 9946
= 9917 193
add0 1
law 9949
refl 9947
law 9951
subst 9948 9946 1 9950 9952
addS 1 0
law 9954
subst 9945 9947 193 9953 9955
refl 9941
law 9957
subst 9944 9941 193 9956 9958
subst 9940 9941 341 9943 9959
refl 9888
law 9961
subst 9939 193 341 9960 9962
subst 9892 9936 9893 9938 9963
subst 9892 9893 7 9935 9964
subst 9892 7 17 1612 9965
mp 9889 9890 9966
intro 9967
mp 973 9887 9968
mp 9883 9969 1612
mp 6659 9879 9970
* 6216 5
s 9214
= 9972 9973
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
* 5725 1
* 5724 5724
* 5724 9982
s 9983
= 9981 9984
imp 9985 89
all 9986
= 341 5724
imp 9988 89
all 9989
imp 9990 89
spec 901 930 1612
= 341 231
imp 9993 89
all 9994
imp 9995 89
imp 838 9996
imp 6828 9997
spec 845 168 1612
spec 9998 225 9999
mp 6824 10000 6859
mp 6105 10001 1612
mp 9991 9992 10002
* 226 655
s 10004
* 10005 5
s 9199
= 10006 10007
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
* 223 17
* 223 6215
* 10015 10016
+ 10017 5
* 6216 10018
= 10019 9973
imp 10020 89
all 10021
imp 10022 89
* 246 5724
* 1725 10024
+ 10025 1
spec 10012 10026 1612
* 5725 10026
* 3495 10025
s 10029
= 10028 10030
spec 10021 10025 1612
= 10019 1
* 5725 10025
+ 10034 9981
* 6216 10017
+ 10036 9972
= 10037 1
+ 10034 9984
* 6215 6215
* 6215 10040
s 10041
+ 10036 10042
= 10043 1
* 1047 10025
s 10045
+ 10034 10046
* 4153 10017
s 10048
+ 10036 10049
= 10050 1
+ 5725 1047
* 10052 10025
s 10053
+ 6216 4153
* 10055 10017
s 10056
* 1 10017
s 10058
= 10057 10059
= 1 3550
= 3550 1
+ 246 168
* 10063 567
s 10064
+ 223 246
* 10066 515
s 10067
= 10068 1
+ 5724 1047
s 10070
= 1 10055
+ 6216 1
+ 6215 1
s 10074
= 10073 10075
spec 11 5724 1612
spec 10076 1047 10077
refl 10052
law 10079
subst 10072 10052 10071 10078 10080
= 10068 193
* 10066 1
+ 234 251
= 10083 10084
+ 226 5
* 10086 1
* 226 1
+ 10088 59
= 10087 10089
all 10090
spec 80 246 1612
spec 10091 168 10092
spec 10085 567 10093
refl 10065
law 10095
subst 10082 10064 10070 10094 10096
subst 10069 10071 10052 10081 10097
* 1 515
s 10099
= 3550 10100
+ 246 17
s 10102
= 1 10066
addS 246 17
law 10105
refl 10063
law 10107
subst 10104 10063 10103 10106 10108
+ 223 112
= 1 10110
refl 10102
law 10112
subst 10111 10102 127 1612 10113
subst 2552 127 10102 10114 2554
subst 7491 10103 10063 10109 10115
refl 3495
law 10117
subst 10101 223 10063 10116 10118
subst 10062 10065 10052 10098 10119
subst 10061 3495 10052 10120 10118
refl 10054
law 10122
subst 10060 10052 3495 10121 10123
+ 10034 10045
s 10125
+ 10036 10048
s 10127
= 10128 193
= 1 10056
* 10055 1
* 6216 1
* 4153 1
+ 10132 10133
= 10131 10134
+ 10005 5
* 10136 1
* 10005 1
+ 10138 59
= 10137 10139
all 10140
spec 80 5725 1612
spec 10141 1047 10142
spec 10135 10025 10143
refl 10053
law 10145
subst 10130 10053 10125 10144 10146
refl 10126
law 10148
subst 10129 10125 10053 10147 10149
addS 10034 10045
law 10151
subst 10051 10126 10054 10150 10152
subst 10051 10054 10030 10124 10153
+ 10036 193
= 10043 10155
= 1 10048
= 10048 1
* 168 1725
* 567 10024
* 10159 10160
* 515 10016
* 1 10162
= 10163 10041
* 246 10015
= 1 10165
= 10165 1
* 168 5
* 246 10168
* 246 17
* 223 10170
= 10171 234
refl 10169
law 10173
subst 10172 10168 567 1612 10174
+ 9673 7942
+ 7966 10176
+ 5 10177
= 1 10171
= 10171 1
+ 5 7966
* 2186 10181
* 2122 7949
= 10183 1
+ 10181 10176
+ 7949 1
+ 17 9365
= 10186 10187
spec 7220 7966 7221
spec 10188 10176 10189
* 51 10181
* 112 10181
+ 10191 10192
* 51 7949
* 127 7949
+ 10194 10195
= 10196 1
+ 10181 10192
+ 7949 10195
= 10199 10186
= 10195 1
+ 7942 9673
+ 1 7967
= 9333 10203
spec 15 7942 1612
spec 10204 9673 10205
* 112 7966
+ 148 10207
* 127 7944
+ 146 10209
= 10210 1
+ 7942 10207
+ 7967 10209
= 10213 9333
= 10209 1
* 5 903
* 17 7937
= 10217 70
refl 10216
law 10219
subst 10218 903 7944 8355 10220
* 7942 17
* 7967 1
* 17 7813
= 10223 10224
spec 9401 112 9402
spec 10225 17 10226
* 148 17
* 146 112
= 10229 8450
refl 10228
law 10231
subst 10230 148 7942 8691 10232
= 1 10229
* 146 1
* 127 70
= 10235 10236
spec 8666 5 8667
spec 10237 17 10238
subst 10234 10228 10207 10239 10232
subst 10215 10228 10222 10233 10240
subst 10215 10222 10216 10227 10241
subst 10215 10216 9673 10221 10242
refl 10212
law 10244
subst 10214 10207 9673 10243 10245
+ 1 10209
= 10210 10247
refl 10208
law 10249
subst 10248 148 7942 8691 10250
subst 10211 10212 10202 10246 10251
* 127 25
+ 146 7813
= 10253 10254
* 225 8
+ 7815 7476
= 10256 10257
all 10258
spec 74 112 1612
spec 10259 5 10260
spec 10255 7966 10261
subst 10201 10208 10202 10252 10262
subst 10201 10202 10176 10206 10263
refl 10198
law 10265
subst 10200 10192 10176 10264 10266
+ 1 10195
= 10196 10268
= 10194 1
* 51 7966
+ 342 10271
+ 3399 8737
= 10273 1
+ 5 10271
+ 17 8737
= 10276 25
spec 56 7966 1612
refl 10275
law 10279
subst 10277 10271 7966 10278 10280
+ 1 8737
= 10273 10282
refl 10272
law 10284
subst 10283 342 5 8751 10285
subst 10274 10275 10181 10281 10286
spec 8758 7966 8764
subst 10270 10272 10181 10287 10288
refl 10193
law 10290
subst 10269 10191 10181 10289 10291
subst 10197 10198 10185 10267 10292
spec 8859 10181 8860
subst 10184 10193 10185 10293 10294
subst 10184 10185 10178 10190 10295
* 2186 10168
* 2122 10170
= 10298 8857
= 10170 1
* 2184 5
* 2186 17
= 10302 1
+ 342 69
+ 3399 903
= 10305 1
+ 5 69
+ 17 903
= 10308 25
refl 10307
law 10310
subst 10309 69 7966 9574 10311
= 10305 9698
refl 10304
law 10314
subst 10313 342 5 8751 10315
subst 10306 10307 10181 10312 10316
= 8838 8841
spec 7483 17 7484
spec 10318 5 10319
subst 10303 10304 10181 10317 10320
= 10170 9301
refl 10168
law 10323
subst 10322 168 2184 2229 10324
subst 10300 10301 10181 10321 10325
refl 10297
law 10327
subst 10299 10168 10181 10326 10328
* 1 10170
= 10171 10330
subst 10331 246 2186 8327 10174
subst 10180 10297 10182 10329 10332
subst 10180 10182 10178 10296 10333
subst 10179 10169 10178 10334 10174
+ 5 7942
* 2184 10336
+ 17 7967
* 2186 10338
= 10339 1
+ 7966 9673
+ 10336 10341
+ 7944 9772
+ 10338 10343
= 10344 1
+ 7942 10341
+ 5 10346
+ 7967 10343
+ 17 10348
= 10349 25
= 10348 1
+ 7966 10202
+ 7967 9772
+ 7944 10353
= 10354 9365
refl 10352
law 10356
subst 10355 10202 10176 10206 10357
+ 7967 9365
+ 7944 9333
= 10359 10360
+ 8076 8
+ 8076 1
+ 5 10363
= 10362 10364
all 10365
spec 34 7942 1612
spec 10366 7966 10367
spec 10361 9673 10368
subst 10351 10352 10177 10358 10369
refl 10347
law 10371
subst 10350 10346 10177 10370 10372
+ 10338 1
+ 17 9333
= 10374 10375
spec 7220 7942 7221
spec 10376 10341 10377
subst 10345 10347 10178 10373 10378
* 51 10336
* 17 10336
+ 10380 10381
* 51 10338
* 112 10338
+ 10383 10384
= 10385 1
+ 10336 10381
+ 10338 10384
= 10388 10374
= 10384 1
+ 69 9808
* 112 7967
+ 903 10392
= 10393 1
+ 7966 9808
+ 7944 10392
= 10396 9365
= 10392 1
* 7966 112
spec 9439 112 9440
* 903 127
= 10401 7805
refl 9818
law 10403
subst 10402 69 7966 9574 10404
= 1 10401
spec 9716 112 9717
subst 10406 9818 9808 10407 10404
subst 10398 9818 10399 10405 10408
subst 10398 10399 9673 10400 10409
refl 10395
law 10411
subst 10397 9808 9673 10410 10412
+ 1 10392
= 10393 10414
refl 10391
law 10416
subst 10415 69 7966 9574 10417
subst 10394 10395 10341 10413 10418
* 112 25
+ 903 847
= 10420 10421
spec 8163 5 8164
spec 10422 7942 10423
subst 10390 10391 10341 10419 10424
refl 10387
law 10426
subst 10389 10381 10341 10425 10427
+ 1 10384
= 10385 10429
= 10383 1
+ 342 9476
* 51 7967
+ 3399 10433
= 10434 1
+ 5 9476
+ 17 10433
= 10437 25
spec 56 7942 1612
refl 10436
law 10440
subst 10438 9476 7942 10439 10441
+ 1 10433
= 10434 10443
refl 10432
law 10445
subst 10444 342 5 8751 10446
subst 10435 10436 10336 10442 10447
spec 8758 7942 8764
subst 10431 10432 10336 10448 10449
refl 10382
law 10451
subst 10430 10380 10336 10450 10452
subst 10386 10387 10342 10428 10453
spec 10318 10336 10319
subst 10340 10382 10342 10454 10455
subst 10340 10342 10178 10379 10456
* 2184 1725
* 2186 10015
= 10459 8838
= 10015 1
* 2186 5
* 2122 17
= 10463 1
+ 342 148
+ 3399 146
= 10466 1
+ 5 148
+ 17 146
= 10469 25
refl 10468
law 10471
subst 10470 148 7942 8691 10472
+ 1 146
= 10466 10474
refl 10465
law 10476
subst 10475 342 5 8751 10477
subst 10467 10468 10336 10473 10478
spec 8859 5 8860
subst 10464 10465 10336 10479 10480
= 10015 9301
refl 1725
law 10483
subst 10482 246 2186 8327 10484
subst 10461 10462 10336 10481 10485
refl 10458
law 10487
subst 10460 1725 10336 10486 10488
* 1 10015
= 10165 10490
refl 10159
law 10492
subst 10491 168 2184 2229 10493
subst 10167 10458 10337 10489 10494
subst 10167 10337 10178 10457 10495
subst 10167 10178 10169 10335 10496
subst 10167 10169 5724 10175 10497
subst 10166 10159 5724 10498 10493
* 6215 1
= 10500 10041
= 1 10162
= 10162 1
* 567 246
* 10504 5724
* 515 223
* 10506 6215
* 1 6215
= 10507 10508
* 515 1
= 10510 10099
spec 66 567 1612
spec 10511 246 10512
refl 10505
law 10514
subst 10509 10504 5724 10513 10515
= 1 10507
* 10506 1
* 515 234
= 10518 10519
* 655 5
* 10521 1
* 655 59
= 10522 10523
all 10524
spec 86 567 1612
spec 10525 246 10526
spec 10520 5724 10527
subst 10517 10505 10160 10528 10515
subst 10503 10505 9982 10516 10529
refl 10160
law 10531
subst 10502 10160 9982 10530 10532
refl 9983
law 10534
subst 10501 9982 10160 10533 10535
subst 10164 5724 10159 10499 10536
* 10015 1
* 4153 10538
* 10165 10510
= 10539 10540
* 4172 59
* 655 1
* 231 10543
= 10542 10544
all 10545
* 3265 59
* 664 70
= 10547 10548
all 10549
all 10550
spec 909 168 1612
spec 10551 567 10552
spec 10546 1725 10553
spec 10541 10024 10554
subst 10158 10161 9983 10537 10555
refl 10045
law 10557
subst 10157 10045 9983 10556 10558
refl 10039
law 10560
subst 10156 9983 10045 10559 10561
subst 10044 10047 10030 10154 10562
+ 10036 1
= 10037 10564
refl 10035
law 10566
subst 10565 9981 9984 1612 10567
subst 10038 10039 10030 10563 10568
+ 10017 1
* 6216 10570
+ 10036 10132
= 10571 10572
* 10005 8
+ 10006 10138
= 10574 10575
all 10576
spec 74 5725 1612
spec 10577 10025 10578
spec 10573 1 10579
subst 10033 10035 10030 10569 10580
mp 10031 10032 10581
intro 10582
mp 10023 10027 10583
intro 10584
mp 10014 1612 10585
intro 10586
gen 10587
mp 9987 10003 10588
intro 10589
dne 10590
mp 9980 1612 10591
intro 10592
gen 10593
mp 9876 9971 10594
intro 10595
dne 10596
mp 9873 1612 10597
intro 10598
gen 10599
mp 218 1612 10600
intro 10601
dne 10602
intro 10603
intro 10604
intro 10605
intro 10606
gen 10607
gen 10608
gen 10609
gen 10610
mp 951 9863 10611
intro 10612
* 7937 69
= 10614 1
* 112 83
* 112 69
* 127 10617
= 10618 1
* 112 8265
* 146 148
= 1 10621
spec 10237 70 10238
refl 905
law 10624
subst 10622 905 10620 10623 10625
= 10618 7813
= 10617 1
* 17 148
= 1 10629
= 10629 1
= 10629 70
refl 8265
law 10633
subst 10632 70 9301 9425 10634
subst 10631 9806 9669 9827 10635
subst 10630 8265 9669 10636 10634
* 17 64
= 10207 1
* 1 69
= 10216 59
refl 10640
law 10642
subst 10641 69 7966 9574 10643
* 9301 5
spec 9417 5 9418
* 70 5
= 10228 9301
refl 10647
law 10649
subst 10648 70 9301 9425 10650
= 1 10228
spec 9400 5 9430
subst 10652 10647 10638 10653 10650
subst 10639 10647 10645 10651 10654
subst 10639 10645 10640 10646 10655
subst 10639 10640 9669 10644 10656
= 10617 847
refl 83
law 10659
subst 10658 59 64 9393 10660
subst 10628 10638 9669 10657 10661
subst 10628 9669 8265 10637 10662
refl 10616
law 10664
subst 10627 83 8265 10663 10665
subst 10619 10620 905 10626 10666
spec 8665 59 8668
subst 10615 10616 905 10667 10668
gen 10669
gen 10670
gen 10671
gen 10672
mp 910 10613 10673
intro 10674
spec 892 1 1612
mp 838 10676 1612
* 168 1
* 17 9298
s 10679
= 10678 10680
imp 10681 89
all 10682
imp 10683 89
s 59
* 6 10685
= 10686 896
spec 10682 10685 1612
s 64
* 193 10689
* 1 1
* 1 10691
s 10692
= 10690 10693
subst 2582 5 193 1612 2614
* 6 5
s 10696
* 2551 10697
= 10698 1
+ 10691 10692
+ 10691 10700
+ 10691 10701
+ 1 10702
+ 1 10703
+ 1 10704
+ 51 10705
+ 51 10706
* 193 193
* 193 10708
s 10709
* 6 6
* 6 10711
s 10712
= 1 10713
= 10713 1
+ 10706 51
+ 894 895
+ 894 10717
+ 894 10718
+ 5 10719
+ 5 10720
+ 5 10721
+ 51 10722
+ 10723 51
= 10724 1
+ 10705 51
+ 51 10726
+ 10722 51
+ 51 10728
= 10729 341
= 10728 1
+ 51 10704
+ 1 10732
spec 8794 10704 8796
+ 10704 51
+ 1 10735
+ 10721 51
+ 5 10737
= 10738 8
= 10737 1
+ 51 10703
+ 1 10741
spec 8794 10703 8796
+ 10703 51
+ 1 10744
+ 10720 51
+ 5 10746
= 10747 8
= 10746 1
+ 51 10702
+ 1 10750
spec 8794 10702 8796
+ 10702 51
+ 1 10753
+ 10719 51
+ 5 10755
= 10756 8
= 10755 1
+ 51 10701
+ 10691 10759
+ 894 341
+ 894 1
+ 51 10762
= 10761 10763
+ 9298 8
+ 9298 1
+ 5 10766
= 10765 10767
all 10768
spec 34 10691 1612
spec 10769 51 10770
spec 10764 10701 10771
+ 10701 51
+ 10691 10773
+ 10718 51
+ 894 10775
= 10776 10762
= 10775 1
+ 51 10700
+ 10691 10779
spec 10764 10700 10771
+ 10700 51
+ 10691 10782
+ 10717 51
+ 894 10784
= 10785 10762
= 10784 1
+ 51 10692
+ 10691 10788
spec 10764 10692 10771
+ 10692 51
+ 10691 10791
+ 895 51
+ 894 10793
= 10794 10762
+ 895 1
+ 1 895
= 10796 10797
spec 15 10692 1612
spec 10798 51 10799
refl 10792
law 10801
subst 10795 10791 10788 10800 10802
+ 10717 1
+ 894 10796
= 10804 10805
+ 9298 5
+ 10807 1
= 10808 10765
all 10809
spec 23 10691 1612
spec 10810 10692 10811
spec 10806 51 10812
subst 10787 10792 10789 10803 10813
subst 10787 10789 10779 10790 10814
refl 10783
law 10816
subst 10786 10782 10779 10815 10817
+ 10718 1
+ 894 10804
= 10819 10820
spec 10810 10700 10811
spec 10821 51 10822
subst 10778 10783 10780 10818 10823
subst 10778 10780 10759 10781 10824
refl 10774
law 10826
subst 10777 10773 10759 10825 10827
+ 10719 1
+ 894 10819
= 10829 10830
spec 10810 10701 10811
spec 10831 51 10832
subst 10758 10774 10760 10828 10833
subst 10758 10760 10750 10772 10834
refl 10754
law 10836
subst 10757 10753 10750 10835 10837
+ 10720 1
+ 5 10829
= 10839 10840
spec 22 10702 7263
spec 10841 51 10842
subst 10749 10754 10751 10838 10843
subst 10749 10751 10741 10752 10844
refl 10745
law 10846
subst 10748 10744 10741 10845 10847
+ 10721 1
+ 5 10839
= 10849 10850
spec 22 10703 7263
spec 10851 51 10852
subst 10740 10745 10742 10848 10853
subst 10740 10742 10732 10743 10854
refl 10736
law 10856
subst 10739 10735 10732 10855 10857
+ 10722 1
+ 5 10849
= 10859 10860
spec 22 10704 7263
spec 10861 51 10862
subst 10731 10736 10733 10858 10863
subst 10731 10733 10706 10734 10864
refl 10727
law 10866
subst 10730 10726 10706 10865 10867
+ 10723 1
+ 51 10859
= 10869 10870
spec 9348 10705 9349
spec 10871 51 10872
subst 10725 10727 10707 10868 10873
s 10706
= 1 10724
+ 10706 0
s 10877
+ 10723 0
s 10879
= 10880 193
add0 10706
law 10882
refl 10878
law 10884
subst 10881 10877 10706 10883 10885
addS 10706 0
law 10887
subst 10725 10878 10875 10886 10888
refl 10716
law 10890
subst 10876 10716 10875 10889 10891
= 10713 193
= 10712 1
+ 1 10691
+ 1 10895
+ 51 10896
* 341 10897
+ 5 894
+ 5 10899
+ 51 10900
* 7479 10901
= 10902 1
+ 1 10701
+ 10897 10904
+ 5 10718
+ 10901 10906
= 10907 1
+ 10896 10904
+ 51 10909
+ 10900 10906
+ 51 10911
= 10912 341
= 10911 1
+ 10895 10904
+ 1 10915
+ 10899 10906
+ 5 10917
= 10918 8
= 10917 1
+ 10691 10904
+ 1 10921
+ 894 10906
+ 5 10923
= 10924 8
+ 894 8
+ 5 10762
= 10926 10927
spec 10769 1 10770
spec 10928 10701 10929
refl 10922
law 10931
subst 10925 10921 10703 10930 10932
+ 10899 1
= 10934 10927
spec 22 10691 7263
spec 10935 10904 10936
subst 10920 10922 10704 10933 10937
refl 10916
law 10939
subst 10919 10915 10704 10938 10940
+ 10900 1
+ 5 10934
= 10942 10943
spec 22 10895 7263
spec 10944 10904 10945
subst 10914 10916 10705 10941 10946
refl 10910
law 10948
subst 10913 10909 10705 10947 10949
+ 10901 1
+ 51 10942
= 10951 10952
spec 9348 10896 9349
spec 10953 10904 10954
subst 10908 10910 10706 10950 10955
* 51 10897
* 1 10897
+ 10957 10958
* 51 10901
* 5 10901
+ 10960 10961
= 10962 1
+ 10897 10958
+ 10901 10961
= 10965 10951
= 10961 1
* 1 10896
+ 52 10968
* 5 10900
+ 7313 10970
= 10971 1
+ 1 10968
+ 5 10970
= 10974 8
= 10970 1
* 1 10895
+ 10691 10977
* 5 10899
+ 894 10979
= 10980 10762
* 5 8
+ 894 59
= 10982 10983
spec 73 1 7367
spec 10984 10691 10985
refl 10978
law 10987
subst 10981 10977 10700 10986 10988
spec 10984 10895 10985
subst 10976 10978 10701 10989 10990
refl 10973
law 10992
subst 10975 10968 10701 10991 10993
+ 1 10970
= 10971 10995
refl 10969
law 10997
subst 10996 52 1 7375 10998
subst 10972 10973 10904 10994 10999
spec 7382 10896 7383
subst 10967 10969 10904 11000 11001
refl 10964
law 11003
subst 10966 10958 10904 11002 11004
+ 1 10961
= 10962 11006
= 10960 1
* 51 10896
+ 9473 11009
* 51 10900
+ 9473 11011
= 11012 1
+ 51 11009
+ 51 11011
= 11015 341
= 11011 1
* 51 10895
+ 55 11018
* 51 10899
+ 342 11020
= 11021 1
+ 1 11018
+ 5 11020
= 11024 8
= 11020 1
* 51 10691
+ 55 11027
* 51 894
+ 342 11029
= 11030 1
+ 1 11027
+ 5 11029
= 11033 8
spec 56 10691 1612
refl 11032
law 11036
subst 11034 11027 10691 11035 11037
+ 1 11029
= 11030 11039
refl 11028
law 11041
subst 11040 55 1 7872 11042
subst 11031 11032 10895 11038 11043
spec 8762 1 8763
spec 8761 10691 11045
subst 11026 11028 10895 11044 11046
refl 11023
law 11048
subst 11025 11018 10895 11047 11049
+ 1 11020
= 11021 11051
refl 11019
law 11053
subst 11052 55 1 7872 11054
subst 11022 11023 10896 11050 11055
spec 8761 10895 11045
subst 11017 11019 10896 11056 11057
refl 11014
law 11059
subst 11016 11009 10896 11058 11060
+ 1 11011
= 11012 11062
refl 11010
law 11064
subst 11063 9473 51 9488 11065
subst 11013 11014 10897 11061 11066
spec 9495 10896 9496
subst 11008 11010 10897 11067 11068
refl 10959
law 11070
subst 11007 10957 10897 11069 11071
subst 10963 10964 10905 11005 11072
spec 7483 1 7484
spec 7482 10897 11074
subst 10903 10959 10905 11073 11075
subst 10903 10905 10706 10956 11076
* 341 10708
* 7479 10711
= 11079 7480
= 10711 1
* 341 341
* 7479 7479
= 11083 1
+ 341 10895
spec 9347 10895 9937
* 1 341
+ 9493 11087
* 51 7479
* 5 7479
+ 11089 11090
= 11091 1
+ 341 11087
+ 7479 11090
= 11094 9346
= 11090 1
+ 52 10691
+ 7313 894
+ 1 894
= 11098 11099
refl 11097
law 11101
subst 11100 52 1 7375 11102
spec 7382 1 7383
subst 11096 11097 10895 11103 11104
refl 11093
law 11106
subst 11095 11087 10895 11105 11107
+ 1 11090
= 11091 11109
= 11089 1
+ 9473 342
= 11112 1
+ 51 55
+ 51 342
= 11115 341
refl 11114
law 11117
subst 11116 55 1 7872 11118
+ 1 342
= 11112 11120
refl 9494
law 11122
subst 11121 9473 51 9488 11123
subst 11113 11114 341 11119 11124
spec 9495 1 9496
subst 11111 9494 341 11125 11126
refl 11088
law 11128
subst 11110 9493 341 11127 11129
subst 11092 11093 11085 11108 11130
spec 7482 341 11074
subst 11084 11088 11085 11131 11132
subst 11084 11085 10897 11086 11133
* 341 193
* 7479 6
= 11136 7480
refl 11135
law 11138
subst 11137 193 341 9960 11139
* 1 6
= 10711 11141
refl 10708
law 11143
subst 11142 193 341 9960 11144
subst 11081 11135 11082 11140 11145
subst 11081 11082 10897 11134 11146
refl 11078
law 11148
subst 11080 10708 10897 11147 11149
* 1 10711
= 10712 11151
refl 10709
law 11153
subst 11152 193 341 9960 11154
subst 10894 11078 10898 11150 11155
subst 10894 10898 10706 11077 11156
refl 10710
law 11158
subst 10893 10709 10706 11157 11159
subst 10715 10875 10716 10892 11160
subst 10715 10716 10707 10874 11161
subst 10714 10710 10707 11162 11159
+ 51 341
+ 51 10895
* 11164 11165
+ 51 7479
+ 51 10899
* 11167 11168
= 11169 1
+ 1 10904
+ 51 11171
+ 11165 11172
+ 5 10906
+ 51 11174
+ 11168 11175
= 11176 1
+ 10895 11172
+ 51 11178
+ 10899 11175
+ 51 11180
= 11181 341
= 11180 1
+ 10691 11172
+ 1 11184
+ 894 11175
+ 5 11186
= 11187 8
= 11186 1
+ 10691 11171
+ 51 11190
+ 894 11174
+ 51 11192
= 11193 341
= 11192 1
spec 10928 10904 10929
subst 11195 10922 10704 10933 11196
refl 11191
law 11198
subst 11194 11190 10704 11197 11199
spec 10764 11171 10771
subst 11189 11191 10732 11200 11201
refl 11185
law 11203
subst 11188 11184 10732 11202 11204
spec 10935 11172 10936
subst 11183 11185 10733 11205 11206
subst 11183 10733 10706 10734 11207
refl 11179
law 11209
subst 11182 11178 10706 11208 11210
+ 11168 1
+ 51 10934
= 11212 11213
spec 9348 10895 9349
spec 11214 11172 11215
subst 11177 11179 10707 11211 11216
* 51 11165
* 341 11165
+ 11218 11219
* 51 11168
* 7479 11168
+ 11221 11222
= 11223 1
+ 11165 11219
+ 11168 11222
= 11226 11212
= 11222 1
+ 1 10700
+ 11165 11229
+ 5 10717
+ 11168 11231
= 11232 1
+ 10895 11229
+ 51 11234
+ 10899 11231
+ 51 11236
= 11237 341
= 11236 1
+ 10691 11229
+ 1 11240
+ 894 11231
+ 5 11242
= 11243 8
spec 10928 10700 10929
refl 11241
law 11246
subst 11244 11240 10904 11245 11247
spec 10935 11229 10936
subst 11239 11241 11171 11248 11249
refl 11235
law 11251
subst 11238 11234 11171 11250 11252
spec 11214 11229 11215
subst 11233 11235 11172 11253 11254
* 1 11165
+ 11218 11256
* 5 11168
+ 11221 11258
= 11259 1
+ 11165 11256
+ 11168 11258
= 11262 11212
= 11258 1
+ 52 10977
+ 7313 10979
= 11266 1
+ 1 10977
+ 5 10979
= 11269 8
refl 11268
law 11271
subst 11270 10977 10700 10986 11272
+ 1 10979
= 11266 11274
refl 11265
law 11276
subst 11275 52 1 7375 11277
subst 11267 11268 11229 11273 11278
spec 7382 10895 7383
subst 11264 11265 11229 11279 11280
refl 11261
law 11282
subst 11263 11256 11229 11281 11283
+ 1 11258
= 11259 11285
= 11221 1
+ 9473 11018
+ 9473 11020
= 11289 1
+ 51 11018
+ 51 11020
= 11292 341
refl 11291
law 11294
subst 11293 11018 10895 11047 11295
= 11289 11051
refl 11288
law 11298
subst 11297 9473 51 9488 11299
subst 11290 11291 11165 11296 11300
spec 9495 10895 9496
subst 11287 11288 11165 11301 11302
refl 11257
law 11304
subst 11286 11218 11165 11303 11305
subst 11260 11261 11230 11284 11306
spec 7482 11165 11074
subst 11228 11257 11230 11307 11308
subst 11228 11230 11172 11255 11309
refl 11225
law 11311
subst 11227 11219 11172 11310 11312
+ 1 11222
= 11223 11314
refl 11220
law 11316
subst 11315 11218 11165 11303 11317
subst 11224 11225 11173 11313 11318
* 11167 1
+ 55 7480
= 11320 11321
spec 7483 341 7484
spec 11322 11165 11323
subst 11170 11220 11173 11319 11324
subst 11170 11173 10707 11217 11325
* 193 1
s 11327
* 11164 11328
* 11167 10697
= 11330 11320
= 10697 1
+ 10895 51
+ 10899 51
= 11334 1
+ 51 10691
+ 1 11336
spec 8794 10691 8796
+ 10691 51
+ 1 11339
+ 894 51
+ 5 11341
= 11342 8
= 10762 11099
spec 15 10691 1612
spec 11344 51 11345
refl 11340
law 11347
subst 11343 11339 11336 11346 11348
spec 10935 51 10936
subst 11335 11340 11337 11349 11350
subst 11335 11337 11165 11338 11351
s 10895
= 1 11334
+ 10895 0
s 11355
+ 10899 0
s 11357
= 11358 193
add0 10895
law 11360
refl 11356
law 11362
subst 11359 11355 10895 11361 11363
addS 10895 0
law 11365
subst 11335 11356 11353 11364 11366
refl 11333
law 11368
subst 11354 11333 11353 11367 11369
= 10697 193
= 10696 1
* 341 1
* 7479 5
= 11374 1
+ 55 10691
+ 342 894
= 11377 11099
refl 11376
law 11379
subst 11378 55 1 7872 11380
spec 7482 1 11074
subst 11375 11376 10895 11381 11382
= 10696 64
refl 11327
law 11385
subst 11384 193 341 9960 11386
subst 11372 11373 10895 11383 11387
refl 11328
law 11389
subst 11371 11327 10895 11388 11390
subst 11332 11353 11333 11370 11391
subst 11332 11333 11165 11352 11392
refl 11329
law 11394
subst 11331 11328 11165 11393 11395
* 1 10697
= 10698 11397
s 193
= 2551 1
+ 341 51
+ 7479 51
= 11402 1
+ 51 9941
+ 51 9912
= 11405 341
refl 11404
law 11407
subst 11406 9941 341 9943 11408
spec 9347 51 9937
subst 11403 11404 11164 11409 11410
s 341
= 1 11402
+ 341 0
s 11414
+ 7479 0
s 11416
= 11417 193
add0 341
law 11419
refl 11415
law 11421
subst 11418 11414 341 11420 11422
addS 341 0
law 11424
subst 11403 11415 11412 11423 11425
refl 11401
law 11427
subst 11413 11401 11412 11426 11428
= 2551 193
refl 11399
law 11431
subst 11430 193 341 9960 11432
subst 11400 11412 11401 11429 11433
subst 11400 11401 11164 11411 11434
* 11399 11328
refl 11436
law 11437
subst 11398 11399 11164 11435 11438
subst 10699 11329 11166 11396 11439
subst 10699 11166 10707 11326 11440
subst 10699 10707 10710 11163 11441
subst 10694 193 5 10695 11442
mp 10687 10688 11443
intro 11444
mp 10684 1612 11445
intro 11446
gen 11447
mp 196 10677 11448
intro 11449
dne 11450
intro 11451
gen 11452
mp 902 10675 11453
intro 11454
spec 198 1 1612
= 0 1
imp 11457 89
imp 838 11458
spec 189 0 1612
spec 11459 1 11460
mp 838 11461 1612
subst 9193 1 0 1612 9195
mp 11457 11462 11463
intro 11464
mp 192 11456 11465
intro 11466
gen 11467
mp 893 11455 11468
intro 11469
= 8 246
imp 11471 89
all 11472
imp 11473 89
imp 11474 877
imp 838 11475
all 11476
imp 11477 881
imp 11478 89
imp 11479 89
imp 838 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 889 11485
all 11486
= 8 0
imp 11488 89
all 11489
imp 11490 89
imp 11491 877
imp 838 11492
all 11493
imp 11494 200
imp 11495 89
imp 11496 89
imp 838 11497
imp 11498 89
imp 11499 89
all 11500
imp 11501 89
ind 889
= 59 168
imp 11504 89
all 11505
imp 11506 89
imp 11491 11507
imp 838 11508
all 11509
imp 102 89
imp 11510 11511
imp 11512 89
imp 11513 89
imp 490 11514
imp 11515 89
spec 11500 193 1612
mp 490 1612 9878
= 341 0
imp 11519 89
all 11520
imp 11521 89
spec 181 0 1612
imp 108 838
imp 834 11524
all 11525
spec 125 51 1612
spec 11526 1 11527
spec 11525 0 11528
mp 838 11529 1612
mp 11491 11530 1612
mp 11522 11523 11531
intro 11532
dne 11533
intro 11534
intro 11535
gen 11536
mp 11510 1612 11537
mp 102 11538 6603
intro 11539
mp 11513 11518 11540
intro 11541
mp 11516 11517 11542
intro 11543
mp 11502 11503 11544
= 8 223
imp 11546 89
all 11547
imp 11548 89
imp 11549 877
imp 838 11550
all 11551
imp 1094 89
imp 11552 11553
imp 11554 89
imp 11555 89
imp 838 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
* 5 168
= 341 11562
imp 11563 89
all 11564
imp 11565 89
* 17 246
= 59 11567
imp 11568 89
all 11569
imp 11570 89
imp 11474 11571
imp 838 11572
all 11573
= 113 11562
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
imp 11574 11579
imp 11580 89
imp 11581 89
imp 11566 11582
imp 11583 89
spec 11559 11141 1612
= 341 168
imp 11586 89
all 11587
imp 11588 89
spec 845 1 1612
spec 844 6 11590
mp 838 11591 1612
spec 490 5 1612
mp 11589 11592 11593
mp 11566 1612 11594
= 1 168
imp 11596 89
= 70 112
imp 11598 89
all 11599
imp 11600 89
= 70 148
imp 11602 89
all 11603
imp 11604 89
imp 11601 11605
spec 858 1 1612
spec 857 5 11607
spec 11606 168 11608
imp 918 966
imp 838 11610
spec 11611 1 1612
mp 838 11612 1612
spec 860 17 9177
spec 209 168 9175
mp 11474 11615 1612
mp 11597 11616 1612
mp 263 11614 11617
mp 873 11613 11618
mp 877 11609 11619
mp 11571 1612 11620
intro 11621
= 64 11562
spec 11569 5 1612
= 9301 11567
subst 9193 1 168 1612 9195
* 1 246
= 251 11627
spec 66 168 1612
spec 11628 5 11629
subst 11625 168 1 11626 11630
mp 11623 11624 11631
intro 11632
mp 11571 1612 11633
intro 11634
mp 11597 11622 11635
intro 11636
dne 11637
intro 11638
intro 11639
gen 11640
mp 11574 1612 11641
= 8 11562
imp 11643 89
all 11644
imp 11645 89
spec 5680 1 5681
spec 6777 11141 11647
mp 121 11648 1612
spec 868 1 1612
spec 867 6 11650
mp 11589 11651 11593
mp 11646 11649 11652
mp 11578 11642 11653
intro 11654
mp 11581 11595 11655
intro 11656
mp 11584 11585 11657
intro 11658
intro 11659
mp 121 1612 1612
intro 11661
intro 11662
mp 882 1612 11663
intro 11664
dne 11665
mp 121 11660 11666
intro 11667
mp 880 1612 1612
intro 11669
intro 11670
mp 882 1612 11671
intro 11672
dne 11673
mp 880 11668 11674
intro 11675
mp 883 1612 1612
intro 11677
intro 11678
mp 885 1612 11679
intro 11680
dne 11681
mp 883 11676 11682
intro 11683
mp 885 1612 5852
intro 11685
dne 11686
mp 838 11684 11687
intro 11688
mp 886 11689 1612
mp 11561 1612 11690
intro 11691
gen 11692
mp 888 1612 11693
intro 11694
dne 11695
intro 11696
gen 11697
mp 11487 11545 11698
gen 11699
mp 891 11470 11700
intro 11701
+ 7316 1
= 11703 69
imp 11704 89
all 11705
imp 11706 89
= 25 7316
imp 11708 89
all 11709
imp 11710 89
= 113 8149
imp 11712 89
all 11713
imp 11714 89
+ 8149 1
= 11716 5
imp 11717 89
all 11718
imp 11719 89
imp 11720 121
imp 11715 11721
spec 6778 7313 6779
spec 11722 59 11723
= 5 7313
spec 1611 7313 1613
= 1 7316
refl 7313
law 11728
subst 11727 7313 5 7339 11729
mp 11725 11726 11730
mp 11711 11724 11731
= 11716 148
imp 11733 89
all 11734
imp 11735 89
imp 838 11736
imp 8984 11737
= 147 8160
imp 11739 89
all 11740
imp 11741 89
imp 108 11742
imp 6820 11743
all 11744
= 1812 112
imp 11746 89
all 11747
imp 11748 89
* 225 17
+ 11750 1
= 11751 148
imp 11752 89
all 11753
imp 11754 89
imp 108 11755
imp 11749 11756
all 11757
all 11758
spec 157 5 1612
spec 11759 5 11760
spec 11745 51 11761
spec 11738 1 11762
mp 5887 11763 5889
mp 838 11764 1612
mp 11707 11732 11765
intro 11766
gen 11767
gen 11768
mp 869 11702 11769
intro 11770
+ 2208 1
= 11772 9912
imp 11773 89
all 11774
imp 11775 89
= 2150 18
imp 11777 89
all 11778
imp 11779 89
imp 11780 1811
all 11781
spec 166 5 1612
spec 11782 1 11783
spec 164 51 11784
= 169 9912
imp 11786 89
all 11787
imp 11788 89
= 11772 168
imp 11790 89
all 11791
imp 11792 89
+ 2213 1
= 11794 246
imp 11795 89
all 11796
imp 11797 89
= 11794 5
imp 11799 89
all 11800
imp 11801 89
imp 5952 11802
imp 11798 11803
+ 2134 1
= 11805 17
imp 11806 89
all 11807
imp 11808 89
= 11805 5
imp 11810 89
all 11811
imp 11812 89
imp 108 11813
imp 11809 11814
all 11815
spec 125 9912 1612
spec 11816 6 11817
spec 11804 9941 11818
= 9912 6
imp 9915 11802
spec 110 9912 1612
spec 11821 6 11822
refl 6
law 11824
subst 11596 6 7479 9930 11825
subst 9915 7479 6 11826 9913
mp 11820 11823 11827
mp 11793 11819 11828
= 7 9912
imp 11830 89
all 11831
imp 11832 89
= 419 168
imp 11834 89
all 11835
imp 11836 89
imp 186 5952
imp 11837 11838
spec 5961 193 5962
spec 11839 9941 11840
mp 173 11841 1612
= 193 9941
imp 9940 186
spec 110 193 1612
spec 11844 9941 11845
subst 9944 9941 341 9943 9958
subst 9940 341 9941 11847 9960
mp 11843 11846 11848
mp 11833 11842 11849
mp 11789 11829 11850
mp 11776 11785 11851
intro 11852
gen 11853
gen 11854
mp 862 11771 11855
intro 11856
= 7813 903
imp 11858 89
all 11859
imp 11860 89
* 112 64
= 11862 69
spec 11859 64 1612
* 127 7966
= 11865 1
* 847 5
* 8160 17
= 11868 9301
refl 11867
law 11870
subst 11869 847 17 1612 11871
= 1 11868
spec 8666 1 8667
spec 8195 5 11874
subst 11873 11867 11862 11875 11871
subst 11866 11867 69 11872 11876
mp 11863 11864 11877
intro 11878
mp 11861 1612 11879
intro 11880
gen 11881
mp 850 1612 11882
intro 11883
dne 11884
intro 11885
gen 11886
gen 11887
gen 11888
mp 859 11857 11889
intro 11890
+ 9473 1
= 11892 69
imp 11893 89
all 11894
imp 11895 89
= 341 9473
imp 11897 89
all 11898
imp 11899 89
= 11892 5
imp 11901 89
all 11902
imp 11903 89
imp 11904 838
imp 11900 11905
spec 11526 9473 11527
spec 11906 59 11907
= 51 9473
= 51 1
imp 11910 838
spec 110 51 1612
spec 11911 9473 11912
= 1 9473
refl 9473
law 11915
subst 11914 9473 51 9488 11916
mp 11909 11913 11917
mp 11900 11908 11918
= 11892 148
imp 11920 89
all 11921
imp 11922 89
imp 838 11923
imp 1028 11924
= 6839 8160
imp 11926 89
all 11927
imp 11928 89
imp 108 11929
imp 914 11930
all 11931
spec 6854 5 6855
spec 11932 51 11933
spec 11925 1 11934
mp 834 11935 1612
mp 838 11936 1612
mp 11896 11919 11937
intro 11938
intro 11939
gen 11940
gen 11941
mp 846 11891 11942
intro 11943
s 357
s 11945
= 11946 349
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
imp 347 11951
imp 11952 89
= 11946 366
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
imp 364 11958
imp 11959 89
= 11946 314
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
imp 312 11965
imp 11966 89
= 11946 387
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
imp 385 11972
imp 11973 89
= 11946 405
imp 11975 89
all 11976
imp 11977 89
imp 11978 89
imp 403 11979
imp 11980 89
imp 11974 11981
imp 11967 11982
imp 452 11983
all 11984
all 11985
all 11986
imp 11960 89
imp 11987 11988
imp 11989 89
imp 11990 89
imp 11960 11991
imp 11992 89
imp 11993 89
imp 11953 11994
imp 11995 89
imp 11996 89
all 11997
imp 11998 89
spec 828 11946 1612
s 9473
= 341 12001
imp 12002 89
all 12003
imp 12004 89
* 1 12001
+ 12006 0
= 11946 12007
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
imp 12005 12012
imp 12013 89
* 357 51
s 12015
= 358 12016
imp 12017 89
all 12018
imp 12019 89
* 1 12016
+ 12021 51
= 11946 12022
imp 12023 89
all 12024
imp 12025 89
imp 12026 89
imp 12020 12027
imp 12028 89
* 246 51
s 12030
= 169 12031
imp 12032 89
all 12033
imp 12034 89
* 1 12031
+ 12036 17
= 11946 12037
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
imp 12035 12042
imp 12043 89
* 374 51
s 12045
= 7 12046
imp 12047 89
all 12048
imp 12049 89
* 1 12046
+ 12051 5
= 11946 12052
imp 12053 89
all 12054
imp 12055 89
imp 12056 89
imp 12050 12057
imp 12058 89
* 397 51
s 12060
= 396 12061
imp 12062 89
all 12063
imp 12064 89
* 1 12061
+ 12066 18
= 11946 12067
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
imp 12065 12072
imp 12073 89
imp 12059 12074
imp 12044 12075
imp 452 12076
all 12077
all 12078
all 12079
imp 12029 89
imp 12080 12081
imp 12082 89
imp 12083 89
imp 12029 12084
imp 12085 89
imp 12086 89
imp 12014 12087
imp 12088 89
spec 11997 51 1612
+ 51 51
= 12091 12001
spec 12003 51 1612
= 1 12001
= 12001 1
= 1 12091
= 12091 1
+ 51 0
s 12098
= 12099 193
add0 51
law 12101
refl 12099
law 12103
subst 12100 12098 51 12102 12104
addS 51 0
law 12106
subst 12097 12099 357 12105 12107
refl 12091
law 12109
subst 12096 12091 357 12108 12110
= 12001 193
refl 12001
law 12113
subst 12112 9473 51 9488 12114
subst 12095 357 12091 12111 12115
subst 12094 12001 12091 12116 12114
mp 12092 12093 12117
intro 12118
mp 12005 1612 12119
* 357 12001
+ 12121 0
= 11946 12122
spec 12009 357 1612
= 11946 1
+ 51 12091
+ 51 12126
= 1 12122
= 12122 1
+ 12127 0
add0 12127
law 12131
= 12122 9946
= 12121 1
* 12091 12091
= 12135 1
+ 12091 12091
+ 12091 1
= 12138 11164
spec 9348 51 9349
spec 12139 12091 12140
* 51 12091
+ 12142 12142
= 12143 1
+ 12091 12142
= 12145 12138
= 12142 1
+ 9473 9473
= 12148 1
+ 51 9473
= 12150 341
refl 12150
law 12152
subst 12151 9473 51 9488 12153
+ 1 9473
= 12148 12155
refl 12148
law 12157
subst 12156 9473 51 9488 12158
subst 12149 12150 12091 12154 12159
spec 9495 51 9496
subst 12147 12148 12091 12160 12161
refl 12145
law 12163
subst 12146 12142 12091 12162 12164
+ 1 12142
= 12143 12166
refl 12143
law 12168
subst 12167 12142 12091 12162 12169
subst 12144 12145 12137 12165 12170
* 12091 1
+ 55 55
= 12172 12173
spec 7483 51 7484
spec 12174 12091 12175
subst 12136 12143 12137 12171 12176
subst 12136 12137 12127 12141 12177
* 12091 12001
= 12179 12172
refl 12179
law 12181
subst 12180 12001 12091 12116 12182
= 12121 12006
refl 12121
law 12185
subst 12184 357 12091 12111 12186
subst 12134 12179 12135 12183 12187
subst 12134 12135 12127 12178 12188
refl 12122
law 12190
subst 12133 12121 12127 12189 12191
subst 12129 12130 12127 12132 12192
subst 12128 12122 12127 12193 12191
+ 12126 51
= 12195 1
+ 12091 51
+ 51 12197
= 12198 341
spec 12139 51 12140
refl 12198
law 12201
subst 12199 12197 12126 12200 12202
+ 12126 1
+ 51 12138
= 12204 12205
spec 9348 12091 9349
spec 12206 51 12207
subst 12196 12198 12127 12203 12208
s 12126
= 1 12195
+ 12126 0
s 12212
= 12213 193
add0 12126
law 12215
refl 12213
law 12217
subst 12214 12212 12126 12216 12218
addS 12126 0
law 12220
subst 12196 12213 12210 12219 12221
refl 12195
law 12223
subst 12211 12195 12210 12222 12224
= 11946 193
= 11945 1
s 12091
= 1 12197
= 12197 1
+ 12091 0
s 12231
= 12232 193
add0 12091
law 12234
refl 12232
law 12236
subst 12233 12231 12091 12235 12237
addS 12091 0
law 12239
subst 12230 12232 12228 12238 12240
refl 12197
law 12242
subst 12229 12197 12228 12241 12243
= 11945 193
refl 11945
law 12246
subst 12245 357 12091 12111 12247
subst 12227 12228 12197 12244 12248
subst 12227 12197 12126 12200 12249
refl 11946
law 12251
subst 12226 11945 12126 12250 12252
subst 12125 12210 12195 12225 12253
subst 12125 12195 12127 12209 12254
subst 12125 12127 12122 12194 12255
mp 12123 12124 12256
intro 12257
mp 12011 12120 12258
intro 12259
mp 12014 1612 12260
+ 357 51
= 12262 12016
spec 12018 51 1612
= 12262 1
= 1 12016
= 12016 1
= 12016 193
= 12015 1
* 12091 51
= 12270 1
spec 12174 51 12175
subst 12271 12148 12091 12160 12272
= 12015 52
refl 12015
law 12275
subst 12274 357 12091 12111 12276
subst 12269 12270 12091 12273 12277
refl 12016
law 12279
subst 12268 12015 12091 12278 12280
subst 12267 12228 12197 12244 12281
subst 12267 12197 12126 12200 12282
subst 12266 12016 12126 12283 12280
= 12262 9941
refl 12262
law 12286
subst 12285 357 12091 12111 12287
subst 12265 12197 12126 12200 12288
subst 12265 12126 12016 12284 12289
mp 12263 12264 12290
intro 12291
mp 12020 1612 12292
* 51 12016
+ 12294 51
= 11946 12295
spec 12024 51 1612
= 1 12295
= 12295 1
= 12295 9941
= 12294 1
* 51 12126
= 12302 1
+ 9473 12142
= 12304 1
+ 51 12142
= 12306 341
refl 12306
law 12308
subst 12307 12142 12091 12162 12309
= 12304 12166
refl 12304
law 12312
subst 12311 9473 51 9488 12313
subst 12305 12306 12126 12310 12314
spec 9495 12091 9496
subst 12303 12304 12126 12315 12316
= 12294 55
refl 12294
law 12319
subst 12318 12016 12126 12283 12320
subst 12301 12302 12126 12317 12321
refl 12295
law 12323
subst 12300 12294 12126 12322 12324
subst 12299 12195 12127 12209 12325
subst 12298 12295 12127 12326 12324
subst 12125 12127 12295 12327 12255
mp 12296 12297 12328
intro 12329
mp 12026 12293 12330
intro 12331
mp 12029 1612 12332
= 375 246
imp 12334 89
all 12335
imp 12336 89
spec 181 168 1612
= 3489 51
imp 12339 89
all 12340
imp 12341 89
imp 838 3668
imp 12342 12343
spec 3681 51 3683
spec 12344 168 12345
mp 452 12346 1612
mp 6824 12347 6859
mp 12337 12338 12348
intro 12349
dne 12350
intro 12351
intro 12352
intro 12353
gen 12354
gen 12355
gen 12356
mp 12080 1612 12357
mp 12029 12358 12332
intro 12359
mp 12083 12333 12360
intro 12361
mp 12086 12261 12362
intro 12363
mp 12089 12090 12364
intro 12365
mp 11999 12000 12366
intro 12367
mp 830 11944 12368
intro 12369
imp 379 11983
all 12371
all 12372
all 12373
imp 11953 89
imp 12374 12375
imp 12376 89
imp 12377 89
imp 11960 12378
imp 12379 89
imp 12380 89
imp 11953 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
spec 813 11946 1612
imp 379 12076
all 12388
all 12389
all 12390
imp 12014 89
imp 12391 12392
imp 12393 89
imp 12394 89
imp 12029 12395
imp 12396 89
imp 12397 89
imp 12014 12398
imp 12399 89
spec 12384 51 1612
= 2 246
imp 12402 89
all 12403
imp 12404 89
= 3489 0
imp 12406 89
all 12407
imp 12408 89
imp 97 3668
imp 12409 12410
spec 3681 0 3683
spec 12411 168 12412
mp 379 12413 1612
spec 97 168 1612
mp 12405 12414 12415
mp 12337 12338 12416
intro 12417
dne 12418
intro 12419
intro 12420
intro 12421
gen 12422
gen 12423
gen 12424
mp 12391 1612 12425
mp 12014 12426 12260
intro 12427
mp 12394 12333 12428
intro 12429
mp 12397 12261 12430
intro 12431
mp 12400 12401 12432
intro 12433
mp 12386 12387 12434
intro 12435
mp 815 12370 12436
intro 12437
spec 798 1 1612
mp 724 1612 1612
intro 12440
intro 12441
mp 797 12439 12442
intro 12443
dne 12444
gen 12445
mp 800 12438 12446
intro 12447
= 224 1266
imp 12449 89
all 12450
imp 12451 89
+ 1271 127
= 17 12453
imp 12454 89
all 12455
imp 12456 89
imp 12457 89
imp 12452 12458
imp 12459 89
imp 12460 89
imp 1260 12461
imp 12462 89
imp 12463 89
imp 373 12464
imp 12465 89
imp 12466 89
imp 356 12467
imp 12468 89
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
all 12473
imp 12474 89
imp 2373 104
imp 12475 12476
all 12477
all 12478
imp 12479 89
imp 795 12480
imp 12481 89
imp 798 12482
all 12483
imp 446 104
imp 2609 12485
all 12486
all 12487
= 224 360
imp 12489 89
all 12490
imp 12491 89
+ 365 127
= 17 12493
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
imp 12492 12498
imp 12499 89
imp 12500 89
imp 456 12501
imp 12502 89
imp 12503 89
imp 373 12504
imp 12505 89
imp 12506 89
imp 356 12507
imp 12508 89
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
imp 483 104
imp 12515 12516
all 12517
all 12518
imp 12519 89
imp 12488 12520
imp 12521 89
ind 798
spec 447 1 1612
mp 446 12524 1612
subst 9193 1 0 12525 9195
mp 2609 2610 1612
subst 1610 0 1 12526 12527
intro 12528
intro 12529
gen 12530
gen 12531
mp 12488 1612 12532
spec 485 1 1612
mp 483 12534 1612
subst 9193 1 51 12535 9195
spec 485 5 1612
mp 12515 12537 1612
subst 1610 51 1 12536 12538
intro 12539
intro 12540
gen 12541
gen 12542
mp 12519 12533 12543
intro 12544
mp 12522 12523 12545
mp 795 1612 1612
intro 12547
intro 12548
mp 797 1612 12549
intro 12550
dne 12551
mp 795 1612 12552
= 112 8
imp 12554 89
imp 2817 12555
imp 12556 89
imp 12557 89
imp 1682 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
all 12564
imp 2925 640
imp 12566 89
imp 12567 89
imp 2887 12568
imp 12569 89
imp 12570 89
all 12571
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
imp 1464 12576
spec 653 17 1612
spec 12577 5 12578
mp 12475 12579 1612
= 112 17
= 375 1993
imp 12582 89
all 12583
imp 12584 89
imp 12585 414
all 12586
all 12587
all 12588
* 599 5
s 12590
= 224 12591
imp 12592 89
all 12593
imp 12594 89
* 1 12591
+ 12596 127
= 17 12597
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
imp 12595 12602
imp 12603 89
imp 12604 89
imp 12589 12605
imp 12606 89
imp 12607 89
imp 373 12608
imp 12609 89
imp 12610 89
imp 356 12611
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
= 375 3812
imp 12620 89
all 12621
imp 12622 89
imp 12623 414
all 12624
all 12625
all 12626
* 1425 5
s 12628
= 419 12629
imp 12630 89
all 12631
imp 12632 89
* 1 12629
+ 12634 112
= 17 12635
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
imp 12633 12640
imp 12641 89
imp 12642 89
imp 12627 12643
imp 12644 89
imp 12645 89
imp 373 12646
imp 12647 89
imp 12648 89
imp 356 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
all 12655
imp 12656 89
= 127 8
imp 12658 89
imp 12657 12659
imp 12660 89
imp 12661 89
imp 12619 12662
imp 12663 89
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
all 12668
= 1370 2456
imp 12670 89
all 12671
imp 12672 89
+ 2461 225
= 17 12674
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
imp 12673 12679
imp 12680 89
imp 12681 89
imp 2453 12682
imp 12683 89
imp 12684 89
imp 373 12685
imp 12686 89
imp 12687 89
imp 356 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
all 12694
imp 12695 89
= 375 4270
imp 12697 89
all 12698
imp 12699 89
imp 12700 414
all 12701
all 12702
all 12703
* 2406 5
s 12705
= 224 12706
imp 12707 89
all 12708
imp 12709 89
* 1 12706
+ 12711 127
= 17 12712
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
imp 12710 12717
imp 12718 89
imp 12719 89
imp 12704 12720
imp 12721 89
imp 12722 89
imp 373 12723
imp 12724 89
imp 12725 89
imp 356 12726
imp 12727 89
imp 12728 89
all 12729
imp 12730 89
imp 12731 89
all 12732
imp 12733 89
imp 4275 414
all 12735
all 12736
all 12737
* 2445 5
s 12739
= 419 12740
imp 12741 89
all 12742
imp 12743 89
* 1 12740
+ 12745 112
= 17 12746
imp 12747 89
all 12748
imp 12749 89
imp 12750 89
imp 12744 12751
imp 12752 89
imp 12753 89
imp 12738 12754
imp 12755 89
imp 12756 89
imp 373 12757
imp 12758 89
imp 12759 89
imp 356 12760
imp 12761 89
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 12768 640
imp 12769 89
imp 12770 89
imp 12734 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 2756 12779
spec 653 127 1612
spec 12780 17 12781
mp 12696 12782 1612
= 127 112
= 225 127
= 1335 1
subst 6633 127 8 1612 6635
= 2209 18
= 2291 12591
imp 12789 89
all 12790
imp 12791 89
+ 12596 567
= 17 12793
imp 12794 89
all 12795
imp 12796 89
imp 12797 89
imp 12792 12798
imp 12799 89
imp 12800 89
imp 12589 12801
imp 12802 89
imp 12803 89
imp 373 12804
imp 12805 89
imp 12806 89
imp 356 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
= 2319 12706
imp 12816 89
all 12817
imp 12818 89
+ 12711 515
= 17 12820
imp 12821 89
all 12822
imp 12823 89
imp 12824 89
imp 12819 12825
imp 12826 89
imp 12827 89
imp 12704 12828
imp 12829 89
imp 12830 89
imp 373 12831
imp 12832 89
imp 12833 89
imp 356 12834
imp 12835 89
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
= 419 12706
imp 12843 89
all 12844
imp 12845 89
+ 12711 112
= 17 12847
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
imp 12846 12852
imp 12853 89
imp 12854 89
imp 12704 12855
imp 12856 89
imp 12857 89
imp 373 12858
imp 12859 89
imp 12860 89
imp 356 12861
imp 12862 89
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
all 12867
imp 12868 89
imp 12869 6433
imp 12842 12870
= 375 4393
imp 12872 89
all 12873
imp 12874 89
imp 12875 414
all 12876
all 12877
all 12878
* 2689 5
s 12880
= 224 12881
imp 12882 89
all 12883
imp 12884 89
* 1 12881
+ 12886 127
= 17 12887
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
imp 12885 12892
imp 12893 89
imp 12894 89
imp 12879 12895
imp 12896 89
imp 12897 89
imp 373 12898
imp 12899 89
imp 12900 89
imp 356 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
= 419 12881
imp 12910 89
all 12911
imp 12912 89
+ 12886 112
= 17 12914
imp 12915 89
all 12916
imp 12917 89
imp 12918 89
imp 12913 12919
imp 12920 89
imp 12921 89
imp 12879 12922
imp 12923 89
imp 12924 89
imp 373 12925
imp 12926 89
imp 12927 89
imp 356 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
all 12934
imp 12935 89
imp 12936 104
imp 12909 12937
all 12938
all 12939
= 375 4394
imp 12941 89
all 12942
imp 12943 89
imp 12944 414
all 12945
all 12946
all 12947
* 2690 5
s 12949
= 224 12950
imp 12951 89
all 12952
imp 12953 89
* 1 12950
+ 12955 127
= 17 12956
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
imp 12954 12961
imp 12962 89
imp 12963 89
imp 12948 12964
imp 12965 89
imp 12966 89
imp 373 12967
imp 12968 89
imp 12969 89
imp 356 12970
imp 12971 89
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
all 12976
imp 12977 89
= 419 12950
imp 12979 89
all 12980
imp 12981 89
+ 12955 112
= 17 12983
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
imp 12982 12988
imp 12989 89
imp 12990 89
imp 12948 12991
imp 12992 89
imp 12993 89
imp 373 12994
imp 12995 89
imp 12996 89
imp 356 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
imp 13005 104
imp 12978 13006
all 13007
all 13008
imp 13009 89
imp 12940 13010
mp 12940 1612 1612
intro 13012
intro 13013
mp 13011 1612 13014
intro 13015
dne 13016
spec 12939 112 13017
spec 12871 5 13018
mp 12815 13019 1612
mp 12619 13020 1612
refl 112
law 13022
subst 9131 112 5 13021 13023
= 25 18
= 1370 12629
imp 13026 89
all 13027
imp 13028 89
+ 12634 225
= 17 13030
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
imp 13029 13035
imp 13036 89
imp 13037 89
imp 12627 13038
imp 13039 89
imp 13040 89
imp 373 13041
imp 13042 89
imp 13043 89
imp 356 13044
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
= 2291 12740
imp 13053 89
all 13054
imp 13055 89
+ 12745 567
= 17 13057
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
imp 13056 13062
imp 13063 89
imp 13064 89
imp 12738 13065
imp 13066 89
imp 13067 89
imp 373 13068
imp 13069 89
imp 13070 89
imp 356 13071
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
all 13077
imp 13078 89
imp 12768 4627
imp 13079 13080
mp 13009 1612 1612
intro 13082
intro 13083
mp 13011 1612 13084
intro 13085
dne 13086
spec 13008 17 13087
spec 13081 1 13088
mp 13052 13089 1612
mp 12657 13090 1612
subst 2263 17 1 13091 2559
refl 8
law 13093
subst 13025 1 17 13092 13094
subst 12788 5 112 13024 13095
subst 12786 8 127 12787 13096
subst 4748 4655 127 13097 1612
intro 13098
mp 12658 1612 1612
intro 13100
intro 13101
mp 12660 1612 13102
intro 13103
dne 13104
mp 12658 13099 13105
intro 13106
mp 12657 1612 1612
intro 13108
intro 13109
mp 12660 1612 13110
intro 13111
dne 13112
mp 12657 13107 13113
intro 13114
mp 12661 1612 1612
intro 13116
intro 13117
mp 12663 1612 13118
intro 13119
dne 13120
mp 12661 13115 13121
intro 13122
mp 12619 1612 1612
intro 13124
intro 13125
mp 12663 1612 13126
intro 13127
dne 13128
mp 12619 13123 13129
intro 13130
mp 12664 13131 1612
mp 12785 1612 13132
intro 13133
gen 13134
mp 12666 1612 13135
intro 13136
dne 13137
mp 12784 1612 13138
intro 13139
gen 13140
mp 12669 12783 13141
intro 13142
dne 13143
intro 13144
mp 12554 1612 1612
intro 13146
intro 13147
mp 12556 1612 13148
intro 13149
dne 13150
mp 12554 13145 13151
intro 13152
mp 2817 1612 1612
intro 13154
intro 13155
mp 12556 1612 13156
intro 13157
dne 13158
mp 2817 13153 13159
intro 13160
mp 12557 1612 1612
intro 13162
intro 13163
mp 12559 1612 13164
intro 13165
dne 13166
mp 12557 13161 13167
intro 13168
mp 1682 1612 1612
intro 13170
intro 13171
mp 12559 1612 13172
intro 13173
dne 13174
mp 1682 13169 13175
intro 13176
mp 12560 13177 1612
mp 12581 1612 13178
intro 13179
gen 13180
mp 12562 1612 13181
intro 13182
dne 13183
mp 37 1612 13184
intro 13185
gen 13186
mp 12565 12580 13187
intro 13188
dne 13189
intro 13190
intro 13191
gen 13192
gen 13193
mp 12479 12553 13194
intro 13195
intro 13196
gen 13197
mp 12484 12546 13198
mp 799 12448 13199
intro 13200
imp 12565 89
imp 2925 12659
imp 13203 89
imp 13204 89
imp 2887 13205
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
= 225 8
imp 13214 89
imp 12657 13215
imp 13216 89
imp 13217 89
imp 12619 13218
imp 13219 89
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
all 13224
imp 13225 89
* 608 112
s 13227
= 7 13228
imp 13229 89
all 13230
imp 13231 89
* 1 13228
+ 13233 5
= 127 13234
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
imp 13232 13239
imp 13240 89
imp 13241 89
all 13242
imp 1203 89
all 13244
imp 13245 89
= 567 285
imp 13247 89
all 13248
imp 13249 89
imp 13250 89
imp 283 13251
imp 13252 89
imp 13253 89
all 13254
imp 13255 89
all 13256
spec 513 17 1612
spec 13257 5 13258
spec 13246 223 13259
= 567 8
imp 13261 89
imp 12768 13262
imp 13263 89
imp 13264 89
imp 12734 13265
imp 13266 89
imp 13267 89
all 13268
imp 13269 89
imp 13270 89
all 13271
imp 13272 89
= 1370 12591
imp 13274 89
all 13275
imp 13276 89
+ 12596 225
= 17 13278
imp 13279 89
all 13280
imp 13281 89
imp 13282 89
imp 13277 13283
imp 13284 89
imp 13285 89
imp 12589 13286
imp 13287 89
imp 13288 89
imp 373 13289
imp 13290 89
imp 13291 89
imp 356 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
all 13298
imp 13299 89
= 225 25
imp 13301 89
imp 12657 13302
imp 13303 89
imp 13304 89
imp 13300 13305
imp 13306 89
imp 13307 89
all 13308
imp 13309 89
spec 13271 5 1612
spec 13308 1 1612
= 225 349
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
imp 347 13317
imp 13318 89
= 225 366
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
imp 364 13324
imp 13325 89
= 655 314
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
imp 312 13331
imp 13332 89
= 655 387
imp 13334 89
all 13335
imp 13336 89
imp 13337 89
imp 385 13338
imp 13339 89
= 655 405
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
imp 403 13345
imp 13346 89
imp 13340 13347
imp 13333 13348
imp 1648 13349
all 13350
all 13351
all 13352
= 225 1687
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
imp 1686 13358
imp 13359 89
imp 13360 89
imp 13353 13361
imp 13362 89
imp 13363 89
imp 13326 13364
imp 13365 89
imp 13366 89
imp 13319 13367
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
spec 2885 112 1612
s 6803
= 341 13374
imp 13375 89
all 13376
imp 13377 89
* 1 13374
+ 13379 0
= 127 13380
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
imp 13378 13385
imp 13386 89
* 357 112
s 13388
= 358 13389
imp 13390 89
all 13391
imp 13392 89
* 1 13389
+ 13394 51
= 127 13395
imp 13396 89
all 13397
imp 13398 89
imp 13399 89
imp 13393 13400
imp 13401 89
= 169 5725
imp 13403 89
all 13404
imp 13405 89
+ 5730 17
= 515 13407
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
imp 13406 13412
imp 13413 89
* 374 567
s 13415
= 7 13416
imp 13417 89
all 13418
imp 13419 89
* 1 13416
+ 13421 5
= 515 13422
imp 13423 89
all 13424
imp 13425 89
imp 13426 89
imp 13420 13427
imp 13428 89
* 397 567
s 13430
= 396 13431
imp 13432 89
all 13433
imp 13434 89
* 1 13431
+ 13436 18
= 515 13437
imp 13438 89
all 13439
imp 13440 89
imp 13441 89
imp 13435 13442
imp 13443 89
imp 13429 13444
imp 13414 13445
imp 562 13446
all 13447
all 13448
all 13449
* 568 112
s 13451
= 169 13452
imp 13453 89
all 13454
imp 13455 89
* 1 13452
+ 13457 17
= 127 13458
imp 13459 89
all 13460
imp 13461 89
imp 13462 89
imp 13456 13463
imp 13464 89
imp 13465 89
imp 13450 13466
imp 13467 89
imp 13468 89
imp 13402 13469
imp 13470 89
imp 13471 89
imp 13387 13472
imp 13473 89
spec 13370 17 1612
mp 13387 1612 1612
mp 13402 1612 1612
= 3489 2445
imp 13478 89
all 13479
imp 13480 89
= 419 6216
imp 13482 89
all 13483
imp 13484 89
+ 6221 112
= 655 13486
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
imp 13485 13491
imp 13492 89
* 526 515
s 13494
= 7 13495
imp 13496 89
all 13497
imp 13498 89
* 1 13495
+ 13500 5
= 655 13501
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
imp 13499 13506
imp 13507 89
* 527 515
s 13509
= 3525 13510
imp 13511 89
all 13512
imp 13513 89
* 1 13510
+ 13515 135
= 655 13516
imp 13517 89
all 13518
imp 13519 89
imp 13520 89
imp 13514 13521
imp 13522 89
imp 13508 13523
imp 13493 13524
imp 13481 13525
= 3544 2690
imp 13527 89
all 13528
imp 13529 89
= 169 10005
imp 13531 89
all 13532
imp 13533 89
* 1 10005
+ 13535 17
= 558 13536
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
imp 13534 13541
imp 13542 89
* 734 655
s 13544
= 7 13545
imp 13546 89
all 13547
imp 13548 89
* 1 13545
+ 13550 5
= 558 13551
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
imp 13549 13556
imp 13557 89
* 1264 655
s 13559
= 396 13560
imp 13561 89
all 13562
imp 13563 89
* 1 13560
+ 13565 18
= 558 13566
imp 13567 89
all 13568
imp 13569 89
imp 13570 89
imp 13564 13571
imp 13572 89
imp 13558 13573
imp 13543 13574
imp 13530 13575
all 13576
* 374 558
s 13578
= 7 13579
imp 13580 89
all 13581
imp 13582 89
* 1 13579
+ 13584 5
= 1644 13585
imp 13586 89
all 13587
imp 13588 89
imp 13589 89
imp 13583 13590
imp 13591 89
* 397 558
s 13593
= 396 13594
imp 13595 89
all 13596
imp 13597 89
* 1 13594
+ 13599 18
= 1644 13600
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
imp 13598 13605
imp 13606 89
imp 13592 13607
imp 6976 13608
imp 3817 13609
all 13610
all 13611
spec 13612 17 1612
spec 13577 5 13613
spec 13526 1 13614
= 3660 1425
imp 13616 89
all 13617
imp 13618 89
= 3489 1644
imp 13620 89
all 13621
imp 13622 89
+ 1644 1
= 13624 5
imp 13625 89
all 13626
imp 13627 89
imp 13628 3668
imp 13623 13629
spec 3681 655 3683
spec 13630 1252 13631
mp 562 13632 1612
= 4948 1425
imp 13634 89
all 13635
imp 13636 89
= 3660 599
imp 13638 89
all 13639
imp 13640 89
= 13624 2406
imp 13642 89
all 13643
imp 13644 89
= 4836 5
imp 13646 89
all 13647
imp 13648 89
imp 13649 13628
imp 13645 13650
+ 1838 1
= 13652 17
imp 13653 89
all 13654
imp 13655 89
= 13652 5
imp 13657 89
all 13658
imp 13659 89
imp 108 13660
imp 13656 13661
all 13662
spec 125 655 1612
spec 13663 725 13664
spec 13651 1252 13665
spec 102 655 1612
mp 13641 13666 13667
= 4948 599
imp 13669 89
all 13670
imp 13671 89
imp 13649 13649
imp 4868 13673
= 4841 17
imp 13675 89
all 13676
imp 13677 89
imp 108 4876
imp 13678 13679
all 13680
spec 125 725 1612
spec 13681 725 13682
spec 13674 1252 13683
spec 92 725 1612
mp 13672 13684 13685
spec 102 725 1612
mp 13637 13686 13687
mp 13637 13668 13688
mp 13619 13633 13689
mp 1429 13615 13690
mp 13414 13691 1612
mp 13429 13692 1612
intro 13693
intro 13694
intro 13695
gen 13696
gen 13697
gen 13698
mp 13450 1612 13699
mp 13465 13700 1612
intro 13701
mp 13468 13477 13702
intro 13703
mp 13471 13476 13704
intro 13705
mp 13474 13475 13706
intro 13707
mp 13372 13373 13708
intro 13709
mp 2887 1612 13710
imp 2410 13349
all 13712
all 13713
all 13714
= 169 2416
imp 13716 89
all 13717
imp 13718 89
+ 2421 17
= 225 13720
imp 13721 89
all 13722
imp 13723 89
imp 13724 89
imp 13719 13725
imp 13726 89
imp 13727 89
imp 13715 13728
imp 13729 89
imp 13730 89
imp 13326 13731
imp 13732 89
imp 13733 89
imp 13319 13734
imp 13735 89
imp 13736 89
all 13737
imp 13738 89
spec 2923 112 1612
imp 603 13446
all 13741
all 13742
all 13743
imp 13744 13242
imp 13745 89
imp 13746 89
imp 13402 13747
imp 13748 89
imp 13749 89
imp 13387 13750
imp 13751 89
spec 13737 17 1612
= 3489 2406
imp 13754 89
all 13755
imp 13756 89
imp 13649 3668
imp 13757 13758
spec 3681 725 3683
spec 13759 1252 13760
mp 603 13761 1612
mp 13637 13762 13687
mp 1429 13615 13763
mp 13414 13764 1612
mp 13429 13765 1612
intro 13766
intro 13767
intro 13768
gen 13769
gen 13770
gen 13771
mp 13744 1612 13772
mp 13241 13773 1612
intro 13774
mp 13746 13477 13775
intro 13776
mp 13749 13476 13777
intro 13778
mp 13752 13753 13779
intro 13780
mp 13739 13740 13781
intro 13782
mp 2925 1612 13783
* 1434 112
s 13785
= 396 13786
imp 13787 89
all 13788
imp 13789 89
* 1 13786
+ 13791 18
= 127 13792
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
imp 13790 13797
imp 13798 89
= 1370 13786
imp 13800 89
all 13801
imp 13802 89
+ 13791 225
= 127 13804
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
imp 13803 13809
imp 13810 89
* 2454 127
s 13812
= 2291 13813
imp 13814 89
all 13815
imp 13816 89
* 1 13813
+ 13818 567
= 225 13819
imp 13820 89
all 13821
imp 13822 89
imp 13823 89
imp 13817 13824
imp 13825 89
= 7 13813
imp 13827 89
all 13828
imp 13829 89
+ 13818 5
= 225 13831
imp 13832 89
all 13833
imp 13834 89
imp 13835 89
imp 13830 13836
imp 13837 89
= 225 1
imp 13838 13839
imp 13826 13840
* 2699 225
s 13842
= 169 13843
imp 13844 89
all 13845
imp 13846 89
* 1 13843
+ 13848 17
= 567 13849
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
imp 13847 13854
imp 13855 89
= 7 13843
imp 13857 89
all 13858
imp 13859 89
+ 13848 5
= 567 13861
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
imp 13860 13866
imp 13867 89
imp 13868 104
imp 13856 13869
all 13870
imp 5997 104
imp 13414 13872
all 13873
all 13874
= 655 326
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
imp 325 13880
imp 13881 89
imp 13882 104
imp 13333 13883
all 13884
all 13885
all 13886
spec 339 112 1612
spec 13887 17 13888
spec 13875 734 13889
spec 13871 127 13890
spec 13841 8 13891
mp 13811 13892 1612
+ 608 1
= 13894 608
imp 13895 89
all 13896
imp 13897 89
+ 517 1
= 13899 517
imp 13900 89
all 13901
imp 13902 89
* 516 127
s 13904
= 419 13905
imp 13906 89
all 13907
imp 13908 89
* 1 13905
+ 13910 112
= 225 13911
imp 13912 89
all 13913
imp 13914 89
imp 13915 89
imp 13909 13916
imp 13917 89
* 517 127
s 13919
= 7 13920
imp 13921 89
all 13922
imp 13923 89
* 1 13920
+ 13925 5
= 225 13926
imp 13927 89
all 13928
imp 13929 89
imp 13930 89
imp 13924 13931
imp 13932 89
= 3525 13813
imp 13934 89
all 13935
imp 13936 89
+ 13818 135
= 225 13938
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
imp 13937 13943
imp 13944 89
imp 13933 13945
imp 13918 13946
imp 13903 13947
+ 1252 1
= 13949 1252
imp 13950 89
all 13951
imp 13952 89
* 725 225
s 13954
= 169 13955
imp 13956 89
all 13957
imp 13958 89
* 1 13955
+ 13960 17
= 567 13961
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
imp 13959 13966
imp 13967 89
* 1252 225
s 13969
= 7 13970
imp 13971 89
all 13972
imp 13973 89
* 1 13970
+ 13975 5
= 567 13976
imp 13977 89
all 13978
imp 13979 89
imp 13980 89
imp 13974 13981
imp 13982 89
= 396 13843
imp 13984 89
all 13985
imp 13986 89
+ 13848 18
= 567 13988
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
imp 13987 13993
imp 13994 89
imp 13983 13995
imp 13968 13996
imp 13953 13997
all 13998
imp 1429 13446
all 14000
all 14001
spec 14002 225 1612
spec 13999 5 14003
spec 13948 1 14004
spec 92 734 1612
mp 13898 14005 14006
mp 13465 14007 1612
mp 13241 14008 1612
mp 13799 13893 14009
mp 12658 13784 14010
intro 14011
mp 13204 13711 14012
intro 14013
mp 13207 13312 14014
intro 14015
mp 13310 13311 14016
intro 14017
mp 13273 1612 14018
intro 14019
gen 14020
mp 13243 13260 14021
intro 14022
dne 14023
mp 13226 1612 14024
intro 14025
gen 14026
mp 3281 3295 14027
intro 14028
dne 14029
intro 14030
mp 542 1612 1612
intro 14032
intro 14033
mp 544 1612 14034
intro 14035
dne 14036
mp 542 14031 14037
intro 14038
mp 525 1612 1612
intro 14040
intro 14041
mp 544 1612 14042
intro 14043
dne 14044
mp 525 14039 14045
intro 14046
mp 545 1612 1612
intro 14048
intro 14049
mp 547 1612 14050
intro 14051
dne 14052
mp 545 14047 14053
intro 14054
mp 547 1612 5181
intro 14056
dne 14057
mp 373 14055 14058
intro 14059
mp 548 1612 1612
intro 14061
intro 14062
mp 550 1612 14063
intro 14064
dne 14065
mp 548 14060 14066
intro 14067
mp 550 1612 5197
intro 14069
dne 14070
mp 356 14068 14071
intro 14072
mp 551 14073 1612
mp 13213 1612 14074
intro 14075
gen 14076
mp 553 1612 14077
intro 14078
dne 14079
mp 13202 1612 14080
intro 14081
gen 14082
mp 556 1612 14083
intro 14084
dne 14085
intro 14086
gen 14087
gen 14088
mp 654 13201 14089
intro 14090
imp 301 89
all 14092
+ 1005 5
= 14094 17
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
imp 325 14099
imp 14100 89
imp 14101 89
all 14102
imp 14103 89
* 193 5
spec 502 14105 1612
spec 14104 17 14106
imp 333 89
all 14108
imp 14109 89
spec 14108 1 1612
= 14094 225
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
imp 325 14116
imp 14117 89
imp 14118 333
* 931 1
+ 14120 5
= 14121 567
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
imp 5545 14126
imp 14127 89
imp 14128 5927
all 14129
= 294 515
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
imp 283 14135
imp 14136 89
= 515 285
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
imp 283 14142
imp 14143 89
imp 14137 14144
all 14145
all 14146
spec 507 112 1612
spec 14147 17 14148
spec 14130 5 14149
spec 14119 1 14150
mp 301 14151 1612
mp 292 14111 14152
intro 14153
mp 14110 1612 14154
intro 14155
gen 14156
mp 14093 14107 14157
intro 14158
dne 14159
gen 14160
gen 14161
gen 14162
mp 514 14091 14163
intro 14164
mp 283 1612 1612
intro 14166
intro 14167
mp 300 1612 14168
intro 14169
dne 14170
mp 283 1612 14171
mp 298 1612 1612
intro 14173
intro 14174
mp 300 1612 14175
intro 14176
dne 14177
spec 316 1 1612
+ 6716 17
= 14180 42
= 1005 313
spec 66 279 1612
spec 14182 1 14183
refl 294
law 14185
subst 14181 293 284 14184 14186
= 1 14180
subst 14188 294 127 1612 14186
subst 13839 294 285 14187 14189
mp 286 14179 14190
intro 14191
mp 318 1612 14192
intro 14193
gen 14194
mp 297 14178 14195
intro 14196
dne 14197
mp 289 14172 14198
intro 14199
intro 14200
gen 14201
gen 14202
gen 14203
gen 14204
mp 508 14165 14205
intro 14206
= 264 168
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
imp 263 14212
imp 14213 89
imp 14214 89
all 14215
imp 14216 89
imp 501 14217
all 14218
= 7 168
imp 14220 89
all 14221
imp 14222 89
+ 10678 5
= 14224 0
imp 14225 89
all 14226
imp 14227 89
imp 14228 89
imp 14223 14229
imp 14230 89
imp 14231 89
all 14232
imp 14233 89
ind 501
+ 58 0
= 14236 0
imp 14237 89
all 14238
imp 14239 89
imp 14240 89
imp 490 14241
imp 14242 89
spec 14232 0 1612
* 193 0
+ 14245 0
= 14246 0
spec 14238 0 1612
* 6 0
+ 14249 0
= 14250 1
mul0 193
law 14252
add0 14245
law 14254
subst 14251 14245 0 14253 14255
mp 14247 14248 14256
intro 14257
mp 14240 11518 14258
intro 14259
mp 14243 14244 14260
intro 14261
mp 14234 14235 14262
+ 234 5
= 14264 246
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
imp 8962 14269
imp 14270 89
imp 14271 89
all 14272
imp 14273 89
mp 495 1612 1612
intro 14275
intro 14276
mp 497 1612 14277
intro 14278
dne 14279
+ 10088 5
= 14281 223
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
imp 9053 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
= 6 246
imp 14292 89
+ 3682 1
= 14294 223
imp 14295 89
all 14296
imp 14297 89
+ 234 168
= 14299 246
imp 14300 89
all 14301
imp 14302 89
imp 14303 89
imp 14298 14304
imp 14305 89
spec 14289 6 1612
imp 9911 89
= 375 5
imp 14309 89
all 14310
imp 14311 89
imp 14308 14312
imp 5952 14313
spec 210 6 1612
spec 14314 246 14315
mp 5895 14316 1612
mp 14293 14317 1612
mp 14298 1612 14318
+ 251 6
= 14320 168
spec 14301 1 1612
+ 231 168
= 14323 1
s 264
+ 231 17
s 14326
= 14327 193
refl 14325
law 14329
subst 14328 264 17 1612 14330
addS 251 5
law 14332
subst 14324 14325 168 14331 14333
mp 14321 14322 14334
intro 14335
mp 14303 14319 14336
intro 14337
mp 14306 14307 14338
intro 14339
mp 14291 1612 14340
intro 14341
+ 234 0
= 14343 246
imp 14344 89
all 14345
imp 14346 89
imp 14347 89
imp 6828 14348
imp 14349 89
spec 14289 0 1612
spec 490 112 1612
mp 6828 1612 14352
* 246 193
+ 14354 0
= 14355 168
spec 14345 193 1612
* 223 6
+ 14358 0
= 14359 1
+ 251 246
+ 231 223
= 14362 1
+ 64 1
+ 64 168
= 14364 14365
= 1 223
subst 11596 6 246 1612 11825
refl 246
law 14369
subst 14367 246 6 14368 14370
+ 58 6
refl 14372
law 14373
subst 14366 6 246 14371 14374
subst 14363 14320 168 14334 14375
mulS 246 1
law 14377
add0 14354
law 14379
subst 14360 14354 14361 14378 14380
subst 14360 14361 168 14376 14381
mp 14356 14357 14382
intro 14383
mp 14347 14353 14384
intro 14385
mp 14350 14351 14386
intro 14387
mp 14291 1612 14388
intro 14389
mp 14293 14342 14390
intro 14391
dne 14392
mp 14291 1612 14393
intro 14394
gen 14395
mp 494 14280 14396
intro 14397
dne 14398
intro 14399
mp 263 1612 1612
intro 14401
intro 14402
mp 497 1612 14403
intro 14404
dne 14405
mp 263 14400 14406
mp 14274 1612 14407
intro 14408
gen 14409
mp 500 1612 14410
intro 14411
dne 14412
intro 14413
gen 14414
mp 14219 14263 14415
gen 14416
mp 503 14207 14417
intro 14418
imp 97 490
spec 175 0 1612
spec 14420 1 14421
mp 97 14422 2616
gen 14423
mp 491 14419 14424
intro 14425
= 5 51
= 17 51
= 224 3415
imp 14429 89
all 14430
imp 14431 89
+ 3420 127
= 112 14433
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
imp 14432 14438
imp 14439 89
imp 4025 4627
imp 14440 14441
= 169 13389
imp 14443 89
all 14444
imp 14445 89
+ 13394 17
= 127 14447
imp 14448 89
all 14449
imp 14450 89
imp 14451 89
imp 14446 14452
imp 14453 89
= 7 13389
imp 14455 89
all 14456
imp 14457 89
+ 13394 5
= 127 14459
imp 14460 89
all 14461
imp 14462 89
imp 14463 89
imp 14458 14464
imp 14465 89
imp 14466 104
imp 14454 14467
all 14468
= 567 326
imp 14470 89
all 14471
imp 14472 89
imp 14473 89
imp 325 14474
imp 14475 89
imp 14476 104
imp 3876 14477
all 14478
all 14479
all 14480
spec 339 5 1612
spec 14481 1 14482
spec 337 51 14483
spec 14469 17 14484
spec 14442 51 14485
mp 468 14486 1612
mp 373 14487 1612
intro 14488
mp 468 1612 1612
intro 14490
intro 14491
mp 470 1612 14492
intro 14493
dne 14494
mp 468 14489 14495
intro 14496
mp 456 1612 1612
intro 14498
intro 14499
mp 470 1612 14500
intro 14501
dne 14502
mp 456 14497 14503
intro 14504
mp 471 1612 1612
intro 14506
intro 14507
mp 473 1612 14508
intro 14509
dne 14510
mp 471 14505 14511
intro 14512
mp 473 1612 5181
intro 14514
dne 14515
mp 373 14513 14516
intro 14517
mp 474 1612 1612
intro 14519
intro 14520
mp 476 1612 14521
intro 14522
dne 14523
mp 474 14518 14524
intro 14525
mp 476 1612 5197
intro 14527
dne 14528
mp 356 14526 14529
intro 14530
mp 477 14531 1612
mp 14428 1612 14532
intro 14533
gen 14534
mp 479 1612 14535
intro 14536
dne 14537
mp 14427 1612 14538
intro 14539
gen 14540
mp 482 1612 14541
intro 14542
dne 14543
intro 14544
gen 14545
mp 486 14426 14546
intro 14547
= 5 0
= 224 3400
imp 14550 89
all 14551
imp 14552 89
+ 3405 127
= 112 14554
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
imp 14553 14559
imp 14560 89
imp 3967 4627
imp 14561 14562
= 169 13374
imp 14564 89
all 14565
imp 14566 89
+ 13379 17
= 127 14568
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
imp 14567 14573
imp 14574 89
= 7 13374
imp 14576 89
all 14577
imp 14578 89
+ 13379 5
= 127 14580
imp 14581 89
all 14582
imp 14583 89
imp 14584 89
imp 14579 14585
imp 14586 89
imp 14587 104
imp 14575 14588
all 14589
spec 337 0 14483
spec 14590 17 14591
spec 14563 0 14592
mp 431 14593 1612
mp 356 14594 1612
intro 14595
mp 431 1612 1612
intro 14597
intro 14598
mp 433 1612 14599
intro 14600
dne 14601
mp 431 14596 14602
intro 14603
mp 418 1612 1612
intro 14605
intro 14606
mp 433 1612 14607
intro 14608
dne 14609
mp 418 14604 14610
intro 14611
mp 434 1612 1612
intro 14613
intro 14614
mp 436 1612 14615
intro 14616
dne 14617
mp 434 14612 14618
intro 14619
mp 436 1612 5181
intro 14621
dne 14622
mp 373 14620 14623
intro 14624
mp 437 1612 1612
intro 14626
intro 14627
mp 439 1612 14628
intro 14629
dne 14630
mp 437 14625 14631
intro 14632
mp 439 1612 5197
intro 14634
dne 14635
mp 356 14633 14636
intro 14637
mp 440 14638 1612
mp 2253 1612 14639
intro 14640
gen 14641
mp 442 1612 14642
intro 14643
dne 14644
mp 14549 1612 14645
intro 14646
gen 14647
mp 445 1612 14648
intro 14649
dne 14650
intro 14651
gen 14652
mp 448 14548 14653
intro 14654
+ 1005 17
= 14656 225
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
imp 312 14661
imp 14662 89
+ 6881 112
= 14664 567
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
imp 6697 14669
imp 14670 89
+ 6881 5
= 14672 567
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
imp 4368 14677
imp 14678 89
imp 14679 1610
imp 14671 14680
+ 6893 17
= 14682 515
imp 14683 89
all 14684
imp 14685 89
imp 14686 89
imp 6065 14687
imp 14688 89
= 7 6061
imp 14690 89
all 14691
imp 14692 89
+ 6893 5
= 14694 515
imp 14695 89
all 14696
imp 14697 89
imp 14698 89
imp 14693 14699
imp 14700 89
imp 14701 104
imp 14689 14702
all 14703
= 252 655
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
imp 250 14709
imp 14710 89
= 264 655
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
imp 263 14716
imp 14717 89
imp 14718 104
imp 14711 14719
all 14720
all 14721
spec 276 127 1612
spec 14722 278 14723
spec 14704 5 14724
spec 14681 1 14725
imp 4377 14679
+ 6915 5
= 14728 515
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
imp 1052 14733
imp 14734 89
imp 1061 14735
all 14736
= 655 285
imp 14738 89
all 14739
imp 14740 89
imp 14741 89
imp 283 14742
imp 14743 89
= 294 655
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
imp 283 14749
imp 14750 89
imp 14744 14751
all 14752
all 14753
spec 305 127 1612
spec 14754 112 14755
spec 14737 17 14756
spec 14727 5 14757
mp 321 14758 1612
mp 14663 14726 14759
spec 14727 1 14757
mp 333 14761 1612
mp 14118 14760 14762
intro 14763
intro 14764
gen 14765
gen 14766
gen 14767
gen 14768
gen 14769
mp 340 14655 14770
intro 14771
mp 291 1612 14168
intro 14773
dne 14774
mp 283 1612 14775
spec 14658 1 1612
= 14180 1
subst 14778 285 127 6636 14187
mp 295 14777 14779
intro 14780
mp 14660 1612 14781
intro 14782
gen 14783
mp 288 6626 14784
intro 14785
dne 14786
mp 298 14776 14787
intro 14788
intro 14789
gen 14790
gen 14791
gen 14792
gen 14793
mp 306 14772 14794
intro 14795
imp 236 89
all 14797
= 232 14326
= 2561 2209
imp 14800 12784
= 2139 13
= 225 5
imp 14802 14803
all 14804
spec 46 112 1612
spec 14805 17 14806
spec 14801 231 14807
+ 3265 127
= 14809 1
+ 10088 112
+ 3265 112
= 14811 14812
imp 873 1610
imp 121 14814
spec 214 5 1612
spec 14815 1 14816
= 419 226
imp 14818 89
all 14819
imp 14820 89
= 224 568
imp 14822 89
all 14823
imp 14824 89
+ 664 112
= 14826 567
+ 10088 127
= 14828 567
imp 14829 204
imp 14827 14830
imp 14825 14831
= 1370 516
imp 14833 89
all 14834
imp 14835 89
+ 569 127
= 14837 515
* 568 1
+ 14839 225
= 14840 515
imp 14841 204
imp 14838 14842
imp 14836 14843
all 14844
= 2291 725
imp 14846 89
all 14847
imp 14848 89
+ 1653 225
= 14850 655
* 516 1
+ 14852 17
= 14853 655
imp 14854 204
imp 14851 14855
imp 14849 14856
all 14857
all 14858
= 224 599
imp 14860 89
all 14861
imp 14862 89
+ 2858 112
= 14864 558
* 725 1
+ 14866 17
= 14867 558
imp 14868 204
imp 14865 14869
imp 14863 14870
all 14871
all 14872
all 14873
= 232 1644
= 235 1644
imp 14876 204
imp 14875 14877
imp 230 14878
all 14879
all 14880
all 14881
all 14882
spec 244 225 1612
spec 14883 127 14884
spec 14874 17 14885
spec 14859 112 14886
spec 14845 1 14887
spec 14832 5 14888
mp 14821 14889 1612
mp 236 14890 1612
mp 233 14891 1612
mp 108 14817 14892
= 1370 568
imp 14894 89
all 14895
imp 14896 89
= 14809 567
= 14811 567
imp 14899 873
imp 14898 14900
imp 14897 14901
= 2291 516
imp 14903 89
all 14904
imp 14905 89
+ 569 225
= 14907 515
+ 14839 127
= 14909 515
imp 14910 204
imp 14908 14911
imp 14906 14912
all 14913
= 2319 725
imp 14915 89
all 14916
imp 14917 89
+ 1653 567
= 14919 655
imp 14920 14855
imp 14918 14921
all 14922
all 14923
spec 14874 112 14885
spec 14924 17 14925
spec 14914 5 14926
spec 14902 1 14927
mp 230 14928 1612
mp 233 14929 1612
mp 236 14930 1612
mp 204 14893 14931
subst 2582 5 1 14932 2614
subst 9193 1 5 14933 9195
refl 14326
law 14935
subst 14813 5 1 14934 14936
= 1 14826
refl 235
law 14939
subst 14938 235 225 1612 14940
subst 4748 235 14326 14937 14941
subst 14810 225 14326 14942 1612
mp 14799 14808 14943
mp 12581 1612 14944
intro 14945
gen 14946
mp 14798 1612 14947
intro 14948
dne 14949
mp 37 1612 14950
intro 14951
gen 14952
mp 255 1612 14953
intro 14954
dne 14955
intro 14956
mp 268 1612 1612
intro 14958
intro 14959
mp 270 1612 14960
intro 14961
dne 14962
mp 268 14957 14963
intro 14964
mp 270 1612 14403
intro 14966
dne 14967
mp 263 14965 14968
intro 14969
mp 271 14970 1612
intro 14971
mp 256 1612 1612
intro 14973
intro 14974
mp 258 1612 14975
intro 14976
dne 14977
mp 256 14972 14978
intro 14979
mp 250 1612 1612
intro 14981
intro 14982
mp 258 1612 14983
intro 14984
dne 14985
mp 250 14980 14986
intro 14987
mp 259 14988 1612
intro 14989
intro 14990
gen 14991
gen 14992
gen 14993
gen 14994
mp 277 14796 14995
intro 14996
s 14809
+ 14998 1
= 14999 14809
imp 15000 89
all 15001
imp 15002 89
spec 181 232 1612
+ 14826 1
= 15005 14809
imp 15006 89
all 15007
imp 15008 89
= 14999 14826
imp 15010 89
all 15011
imp 15012 89
+ 13451 225
s 15014
+ 15015 1
* 568 17
+ 15017 127
= 15016 15018
imp 15019 89
all 15020
imp 15021 89
+ 15018 1
= 15023 5
imp 15024 89
all 15025
imp 15026 89
= 15016 5
imp 15028 89
all 15029
imp 15030 89
imp 15027 15031
imp 15022 15032
+ 13904 567
s 15034
+ 15035 1
= 15036 17
imp 15037 89
all 15038
imp 15039 89
= 15036 5
imp 15041 89
all 15042
imp 15043 89
imp 108 15044
imp 15040 15045
all 15046
s 232
spec 125 15048 1612
spec 15047 235 15049
spec 15033 232 15050
+ 3265 226
+ 15052 1
= 15053 14826
imp 15054 89
all 15055
imp 15056 89
= 14999 15052
imp 15058 89
all 15059
imp 15060 89
+ 13451 568
= 15016 15062
imp 15063 89
all 15064
imp 15065 89
+ 15062 1
= 15067 5
imp 15068 89
all 15069
imp 15070 89
imp 15071 15031
imp 15066 15072
spec 15047 14362 15049
spec 15073 235 15074
+ 3265 223
+ 15076 1
= 15077 15052
imp 15078 89
all 15079
imp 15080 89
= 14999 15076
imp 15082 89
all 15083
imp 15084 89
+ 13451 226
= 15016 15086
imp 15087 89
all 15088
imp 15089 89
+ 15086 1
= 15091 5
imp 15092 89
all 15093
imp 15094 89
imp 15095 15031
imp 15090 15096
+ 231 246
spec 15047 15098 15049
spec 15097 14362 15099
= 15048 15098
= 14998 1
imp 15102 15031
spec 110 15048 1612
spec 15103 15098 15104
= 1 15076
addS 231 112
law 15107
refl 15098
law 15109
subst 15106 15098 15048 15108 15110
mp 15101 15105 15111
mp 15085 15100 15112
+ 3265 1
= 15114 3265
imp 15115 89
all 15116
imp 15117 89
+ 13451 1
= 15119 13451
imp 15120 89
all 15121
imp 15122 89
+ 13451 5
= 15091 15124
imp 15125 89
all 15126
imp 15127 89
imp 4569 15128
imp 15123 15129
+ 13904 1
= 15131 13904
imp 15132 89
all 15133
imp 15134 89
+ 13904 17
+ 15136 1
+ 13904 5
= 15137 15138
imp 15139 89
all 15140
imp 15141 89
imp 108 15142
imp 15135 15143
all 15144
+ 13954 1
= 15146 112
imp 15147 89
all 15148
imp 15149 89
+ 13954 17
+ 15151 1
= 15152 135
imp 15153 89
all 15154
imp 15155 89
imp 108 15156
imp 15150 15157
all 15158
all 15159
spec 144 231 1612
spec 15160 231 15161
spec 15145 246 15162
spec 15130 223 15163
spec 92 231 1612
mp 15118 15164 15165
mp 230 15166 1612
mp 15081 15113 15167
mp 15061 15075 15168
+ 664 1
= 15170 14826
imp 15171 89
all 15172
imp 15173 89
= 15053 664
imp 15175 89
all 15176
imp 15177 89
= 15067 15017
imp 15179 89
all 15180
imp 15181 89
+ 15017 1
= 15183 5
imp 15184 89
all 15185
imp 15186 89
imp 15187 15071
imp 15182 15188
+ 13904 516
+ 15190 1
= 15191 17
imp 15192 89
all 15193
imp 15194 89
= 15191 5
imp 15196 89
all 15197
imp 15198 89
imp 108 15199
imp 15195 15200
all 15201
spec 125 14362 1612
spec 15202 234 15203
spec 15189 235 15204
* 226 168
+ 15206 1
= 15207 664
imp 15208 89
all 15209
imp 15210 89
= 15053 15206
imp 15212 89
all 15213
imp 15214 89
* 568 246
= 15067 15216
imp 15217 89
all 15218
imp 15219 89
+ 15216 1
= 15221 5
imp 15222 89
all 15223
imp 15224 89
imp 15225 15071
imp 15220 15226
spec 15202 14358 15203
spec 15227 234 15228
= 14362 14358
= 15052 1
imp 15231 15071
spec 110 14362 1612
spec 15232 14358 15233
= 1 15206
mulS 223 5
law 15236
refl 14358
law 15238
subst 15235 14358 14362 15237 15239
mp 15230 15234 15240
mp 15215 15229 15241
= 1370 226
imp 15243 89
all 15244
imp 15245 89
= 2291 568
imp 15247 89
all 15248
imp 15249 89
= 15221 569
imp 15251 89
all 15252
imp 15253 89
imp 5952 15254
imp 15250 15255
= 2319 516
imp 15257 89
all 15258
imp 15259 89
* 516 17
+ 15261 1
= 15262 1653
imp 15263 89
all 15264
imp 15265 89
imp 108 15266
imp 15260 15267
all 15268
+ 725 1
= 15270 112
imp 15271 89
all 15272
imp 15273 89
* 725 17
+ 15275 1
= 15276 148
imp 15277 89
all 15278
imp 15279 89
imp 108 15280
imp 15274 15281
all 15282
all 15283
spec 157 223 1612
spec 15284 223 15285
spec 15269 6 15286
spec 15256 1 15287
spec 92 223 1612
mp 15246 15288 15289
mp 186 15290 1612
mp 15211 15242 15291
mp 15178 15205 15292
= 235 235
spec 15172 17 1612
mp 15294 15295 14940
intro 15296
mp 15174 15293 15297
mp 15057 15169 15298
mp 15013 15051 15299
= 235 232
= 14826 1
imp 15302 15027
spec 110 235 1612
spec 15303 232 15304
= 1 14809
refl 232
law 15307
subst 15306 232 225 1612 15308
subst 15302 225 232 15309 1612
mp 15301 15305 15310
mp 15009 15300 15311
mp 15003 15004 15312
intro 15313
imp 204 89
spec 221 1 1612
spec 220 5 15316
mp 15315 15317 1612
mp 186 15314 15318
intro 15319
dne 15320
intro 15321
intro 15322
intro 15323
gen 15324
gen 15325
gen 15326
gen 15327
gen 15328
gen 15329
mp 245 14997 15330
intro 15331
imp 9193 89
spec 209 5 9175
imp 881 873
spec 206 5 1612
spec 15335 1 15336
mp 200 15337 1612
mp 204 15334 15338
subst 9193 1 5 1612 9195
mp 104 1614 15340
mp 108 1612 15341
intro 15342
mp 15333 15339 15343
intro 15344
gen 15345
gen 15346
mp 222 15332 15347
intro 15348
spec 5961 1 5962
spec 8939 5 15350
spec 6332 1 6333
mp 108 15352 1612
mp 187 15353 1612
mp 186 15351 15354
mp 204 15355 1612
mp 5943 5944 15356
intro 15357
dne 15358
intro 15359
intro 15360
gen 15361
gen 15362
mp 215 15349 15363
intro 15364
mp 192 11456 1612
= 224 112
imp 15367 89
all 15368
imp 15369 89
spec 15368 1 1612
+ 223 5
= 15372 1
= 1 133
refl 135
law 15375
subst 15374 135 17 1612 15376
subst 2263 17 135 15377 2559
= 15372 128
+ 51 2209
+ 112 193
+ 127 6
= 1 15382
= 15382 1
+ 127 7479
= 15385 1
+ 51 2149
= 15387 341
refl 2125
law 15389
subst 15388 113 2209 2564 15390
+ 127 341
+ 51 128
= 15392 15393
spec 7721 51 7722
spec 15394 1 15395
subst 15386 2125 15380 15391 15396
= 15382 128
refl 15381
law 15399
subst 15398 193 341 9960 15400
subst 15384 2124 15380 15397 15401
subst 15383 15381 15380 15402 15400
+ 2186 1
+ 2122 5
= 15405 1
+ 2122 1
= 15407 15393
spec 9348 112 9349
spec 15408 1 15409
subst 15406 2125 15380 15391 15410
= 15372 13
refl 419
law 15413
subst 15412 246 2186 8327 15414
subst 15373 15404 15380 15411 15415
subst 15373 15380 15381 15403 15416
subst 15379 193 5 10695 15417
subst 15373 135 17 15378 15418
mp 8934 15371 15419
intro 15420
mp 15370 1612 15421
intro 15422
gen 15423
mp 196 15366 15424
intro 15425
dne 15426
mp 8937 1612 15427
intro 15428
= 112 113
= 1 2217
refl 1755
law 15432
subst 15431 1755 17 1757 15433
subst 15430 0 1 11463 15434
subst 4627 25 5 1612 15435
mp 37 1612 15436
intro 15437
dne 15438
mp 8937 1612 15439
intro 15440
mp 192 15429 15441
intro 15442
dne 15443
mp 8937 1612 15444
intro 15445
gen 15446
mp 107 1612 15447
intro 15448
dne 15449
intro 15450
intro 15451
gen 15452
gen 15453
mp 211 15365 15454
intro 15455
imp 186 89
= 8 168
imp 15458 89
all 15459
imp 15460 89
imp 15457 15461
all 15462
imp 206 15463
all 15464
imp 97 89
imp 15466 11491
all 15467
ind 206
mp 97 1612 2616
intro 15470
dne 15471
intro 15472
gen 15473
mp 15468 15469 15474
= 25 246
imp 15476 89
all 15477
imp 15478 89
spec 175 1 1612
spec 174 17 15480
imp 11553 918
spec 15482 1 1612
imp 1094 4640
spec 175 17 1612
spec 15484 1 15485
mp 121 15486 1612
subst 4559 193 5 10695 15487
mp 8937 1612 15488
intro 15489
mp 881 15483 15490
mp 873 15481 15491
subst 11549 193 5 10695 15492
mp 15479 1612 15493
intro 15494
gen 15495
mp 196 15366 15496
intro 15497
dne 15498
mp 15461 1612 15499
intro 15500
spec 97 6 1612
subst 11474 0 1 11463 15502
mp 15461 1612 15503
intro 15504
mp 192 15501 15505
intro 15506
dne 15507
intro 15508
gen 15509
intro 15510
gen 15511
mp 15465 15475 15512
mp 207 15456 15513
intro 15514
= 193 0
imp 15516 89
= 6 193
imp 15518 89
all 15519
imp 15520 89
imp 15517 15521
imp 198 15522
all 15523
= 0 0
imp 15525 89
= 0 193
imp 15527 89
all 15528
imp 15529 89
imp 15526 15530
ind 198
refl 0
law 15533
mp 15525 1612 15534
intro 15535
dne 15536
intro 15537
mp 15531 15532 15538
= 193 193
spec 15519 1 1612
refl 193
law 15542
mp 15540 15541 15543
intro 15544
intro 15545
intro 15546
gen 15547
mp 15524 15539 15548
mp 199 15515 15549
intro 15550
mp 186 15351 1612
spec 110 1 1612
spec 109 5 15553
subst 2582 5 1 1612 2614
mp 9193 15554 15555
mp 204 15552 15556
mp 5943 5944 15557
intro 15558
intro 15559
gen 15560
gen 15561
mp 190 15551 15562
intro 15563
nz 1
law 15565
+ 5 193
= 15567 9916
+ 1 6
= 15569 9946
= 6 0
imp 15570 15571
+ 1 168
= 15573 13
= 168 5
imp 15574 15575
all 15576
spec 46 193 1612
spec 15577 0 15578
spec 15572 5 15579
+ 17 6
= 15581 1
= 1 1755
refl 9916
law 15584
subst 15583 9916 5 9920 15585
subst 9896 5 9916 15586 1612
+ 17 7479
= 15588 1
+ 17 341
= 15590 9905
spec 7564 51 7565
spec 15591 1 15592
subst 15589 8793 9893 9903 15593
= 15581 25
refl 15567
law 15596
subst 15595 193 341 9960 15597
subst 15582 8792 9893 15594 15598
subst 15582 9893 7 9935 15599
subst 15582 7 9916 15587 15600
mp 15568 15580 15601
mp 15516 15566 15602
mp 89 1612 15603
intro 15604
gen 15605
mp 179 1612 15606
intro 15607
dne 15608
intro 15609
gen 15610
mp 182 15564 15611
intro 15612
spec 11835 1 1612
+ 246 5
= 15615 193
= 1 135
refl 25
law 15618
subst 15617 25 5 1612 15619
subst 2582 5 25 15620 2614
= 15615 1
+ 51 42
s 25
= 1 3524
= 3524 1
+ 42 51
+ 5 112
+ 15628 51
= 15629 1
+ 1 2184
spec 8794 17 8796
+ 1 2208
+ 5 2213
= 15634 8
refl 15633
law 15636
subst 15635 2208 2184 2212 15637
+ 15628 1
= 15639 7562
spec 22 17 7263
spec 15640 51 15641
subst 15630 15633 15631 15638 15642
subst 15630 15631 15623 15632 15643
s 42
= 1 15629
+ 42 0
s 15647
+ 15628 0
s 15649
= 15650 193
add0 42
law 15652
refl 15648
law 15654
subst 15651 15647 42 15653 15655
addS 42 0
law 15657
subst 15630 15648 15645 15656 15658
refl 15627
law 15660
subst 15646 15627 15645 15659 15661
= 3524 193
spec 2210 1 2211
refl 15624
law 15665
subst 15663 25 42 15664 15666
subst 15626 15645 15627 15662 15667
subst 15626 15627 15623 15644 15668
subst 15625 15624 15623 15669 15666
+ 2186 5
= 15671 1
+ 51 135
= 15673 341
refl 9905
law 15675
subst 15674 25 42 15664 15676
= 15404 2125
spec 9348 17 9349
spec 15678 1 15679
subst 15672 9905 15623 15677 15680
= 15615 13
refl 169
law 15683
subst 15682 168 2184 2229 15684
subst 15622 9904 15623 15681 15685
subst 15622 15623 15624 15670 15686
subst 15616 25 5 15621 15687
mp 170 15614 15688
intro 15689
mp 11837 1612 15690
intro 15691
gen 15692
mp 107 1612 15693
intro 15694
dne 15695
intro 15696
gen 15697
gen 15698
mp 176 15613 15699
intro 15700
+ 113 5
= 15702 18
= 2150 113
= 2149 112
imp 15704 15705
= 5375 8
= 5374 5
imp 15707 15708
all 15709
spec 40 113 1612
spec 15710 17 15711
spec 15706 5 15712
+ 2149 17
= 15714 1
+ 1 15628
+ 133 5
= 1 15717
= 15717 1
+ 2112 5
= 15720 1
+ 5 2209
spec 32 112 7580
+ 17 2149
= 15724 25
refl 7562
law 15726
subst 15725 113 2209 2564 15727
+ 2112 1
+ 17 128
= 15729 15730
spec 7220 112 7221
spec 15731 1 15732
subst 15721 7562 15722 15728 15733
subst 15721 15722 15716 15723 15734
= 15717 13
spec 2562 5 2563
refl 159
law 15738
subst 15736 135 15628 15737 15739
subst 15719 15639 15716 15735 15740
subst 15718 159 15716 15741 15739
+ 2209 5
+ 2374 17
= 15744 1
+ 1 135
+ 5 133
= 15747 8
refl 15746
law 15749
subst 15748 135 15628 15737 15750
+ 2374 1
= 15752 2128
spec 22 112 7263
spec 15753 5 15754
subst 15745 15746 15716 15751 15755
= 15714 42
refl 15702
law 15758
subst 15757 113 2209 2564 15759
subst 15715 15743 15716 15756 15760
subst 15715 15716 159 15742 15761
subst 15715 159 18 1612 15762
mp 15703 15713 15763
mp 114 2261 15764
intro 15765
mp 132 1612 15766
intro 15767
gen 15768
mp 162 1612 15769
intro 15770
dne 15771
intro 15772
gen 15773
gen 15774
gen 15775
mp 167 15701 15776
intro 15777
* 225 112
+ 15779 1
= 15780 146
imp 15781 89
all 15782
imp 15783 89
* 567 127
+ 15785 1
= 15786 15779
imp 15787 89
all 15788
imp 15789 89
+ 7942 7813
+ 15779 15791
= 15792 146
spec 15788 15791 1612
+ 7967 64
+ 15785 15795
= 15796 8450
= 1 7103
refl 1010
law 15799
subst 15798 1010 127 1612 15800
subst 6633 127 1010 15801 6635
* 7103 5
+ 7967 15803
+ 15785 15804
* 7103 1
= 15805 15806
= 1 2149
refl 113
law 15809
subst 15808 113 17 1612 15810
subst 2263 17 113 15811 2559
= 15805 1
+ 7942 8076
+ 7144 15814
+ 64 15815
* 1010 113
* 7103 2149
= 1 15818
= 15818 1
+ 5 225
* 15821 2209
+ 17 567
* 15823 2374
= 15824 1
+ 64 7942
+ 7144 8076
+ 15826 15827
+ 7966 7967
* 127 567
+ 7163 15830
+ 15829 15831
= 15832 1
+ 7942 15827
+ 64 15834
+ 7967 15831
+ 7966 15836
= 15837 7985
+ 7967 7190
+ 7163 9333
= 15839 15840
spec 10366 7144 10367
spec 15841 8076 15842
refl 15835
law 15844
subst 15838 15834 15815 15843 15845
+ 15829 1
+ 7966 9333
= 15847 15848
spec 8096 7942 8097
spec 15849 15827 15850
subst 15833 15835 15816 15846 15851
* 5 2209
* 225 2209
+ 15853 15854
* 17 2374
* 567 2374
+ 15856 15857
= 15858 1
+ 15826 15854
+ 15829 15857
= 15861 15847
= 15857 1
+ 7476 15779
+ 7786 15785
= 15865 1
+ 7144 15779
+ 7163 15785
= 15868 7190
spec 7793 112 7794
refl 15867
law 15871
subst 15869 15779 8076 15870 15872
+ 1 15785
= 15865 15874
refl 15864
law 15876
subst 15875 7476 7144 7795 15877
subst 15866 15867 15827 15873 15878
* 567 8
+ 7786 7792
= 15880 15881
* 515 8
* 515 5
+ 15884 10510
= 15883 15885
all 15886
spec 74 225 1612
spec 15887 1 15888
spec 15882 112 15889
subst 15863 15864 15827 15879 15890
refl 15860
law 15892
subst 15862 15854 15827 15891 15893
+ 1 15857
= 15858 15895
= 15856 1
+ 59 7942
+ 69 7967
= 15899 10203
refl 15898
law 15901
subst 15900 59 64 9393 15902
spec 7330 1 7331
spec 72 112 15904
subst 15897 15898 15826 15903 15905
refl 15855
law 15907
subst 15896 15853 15826 15906 15908
subst 15859 15860 15828 15894 15909
* 15823 1
+ 70 7792
= 15911 15912
* 135 1
+ 847 59
= 15914 15915
all 15916
spec 80 5 1612
spec 15917 225 15918
spec 15913 2209 15919
subst 15825 15855 15828 15910 15920
subst 15825 15828 15816 15852 15921
* 15821 113
* 15823 2149
= 15924 15911
refl 15923
law 15926
subst 15925 113 2209 2564 15927
* 1 2149
= 15818 15929
spec 7423 5 7424
refl 15817
law 15932
subst 15930 1010 15821 15931 15933
subst 15820 15923 15822 15928 15934
subst 15820 15822 15816 15922 15935
subst 15819 15817 15816 15936 15933
+ 7144 7942
+ 64 15938
+ 8076 15939
+ 7163 7967
+ 7966 15941
+ 15830 15942
= 15943 1
+ 8076 15938
+ 64 15945
+ 15830 15941
+ 7966 15947
= 15948 7985
= 15947 1
+ 8076 7942
+ 7144 15951
+ 15830 7967
+ 7163 15953
= 15954 7190
+ 15830 1
+ 1 15830
= 15956 15957
spec 15 8076 1612
spec 15958 7942 15959
refl 15952
law 15961
subst 15955 15951 15814 15960 15962
+ 15830 7190
+ 7163 15956
= 15964 15965
* 225 515
+ 15967 8
+ 15967 1
+ 5 15969
= 15968 15970
all 15971
spec 34 8076 1612
spec 15972 7144 15973
spec 15966 7942 15974
subst 15950 15952 15815 15963 15975
refl 15946
law 15977
subst 15949 15945 15815 15976 15978
+ 15830 7985
+ 7966 15956
= 15980 15981
spec 15972 64 15973
spec 15982 15938 15983
subst 15944 15946 15816 15979 15984
* 1010 1
+ 7942 15986
+ 8076 15987
+ 15830 15804
= 15989 15956
= 15804 1
+ 64 7144
+ 7942 15992
+ 7966 7163
+ 7967 15994
= 15995 1
+ 7942 7144
+ 64 15997
+ 7967 7163
+ 7966 15999
= 16000 7985
spec 10204 7144 10205
refl 15998
law 16003
subst 16001 15997 15938 16002 16004
+ 7967 7985
= 16006 15848
spec 10366 64 10367
spec 16007 7144 16008
subst 15996 15998 15939 16005 16009
= 15804 9333
= 15803 1
* 15821 1
* 15823 5
= 16014 1
+ 59 7476
+ 69 7786
= 16017 1
+ 64 7476
+ 7966 7786
= 16020 7985
refl 16019
law 16022
subst 16021 7476 7144 7795 16023
= 16017 7799
refl 16016
law 16026
subst 16025 59 64 9393 16027
subst 16018 16019 15992 16024 16028
spec 15913 1 15919
subst 16015 16016 15992 16029 16030
= 15803 64
refl 15986
law 16033
subst 16032 1010 15821 15931 16034
subst 16012 16013 15992 16031 16035
refl 15987
law 16037
subst 16011 15986 15992 16036 16038
subst 15991 15993 15939 16010 16039
refl 15988
law 16041
subst 15990 15987 15939 16040 16042
+ 1 15804
= 15805 16044
+ 15779 15987
refl 16046
law 16047
subst 16045 15779 8076 15870 16048
subst 15813 15988 15940 16043 16049
subst 15813 15940 15816 15985 16050
subst 15813 15816 15817 15937 16051
subst 15807 113 17 15812 16052
subst 15797 1010 127 15802 16053
mp 15793 15794 16054
intro 16055
mp 15790 1612 16056
intro 16057
gen 16058
mp 116 1612 16059
intro 16060
dne 16061
mp 15784 1612 16062
intro 16063
gen 16064
mp 131 1612 16065
intro 16066
dne 16067
intro 16068
intro 16069
gen 16070
gen 16071
gen 16072
gen 16073
mp 158 15778 16074
intro 16075
+ 2114 1
= 16077 133
imp 16078 89
all 16079
imp 16080 89
+ 1487 1
= 16082 2114
imp 16083 89
all 16084
imp 16085 89
+ 2114 8
= 16087 133
spec 16084 8 1612
+ 1487 18
= 16090 2209
+ 7103 1
= 16090 16092
= 16090 1
+ 5 2119
+ 1 16095
+ 1010 113
+ 7103 2149
= 1 16098
= 16098 1
+ 15821 2209
+ 15823 2374
= 16102 1
+ 1 2119
+ 5 16104
spec 32 2119 7580
+ 225 2209
+ 5 16107
+ 567 2374
+ 17 16109
= 16110 25
= 16109 1
+ 1 2114
+ 5 1487
= 16114 8
spec 7423 112 7424
refl 16113
law 16117
subst 16115 2114 2119 16116 16118
+ 515 8
+ 5 5443
= 16120 16121
all 16122
spec 34 225 1612
spec 16123 1 16124
spec 2200 112 16125
subst 16112 16113 16104 16119 16126
refl 16108
law 16128
subst 16111 16107 16104 16127 16129
+ 15823 1
+ 17 1823
= 16131 16132
spec 7220 225 7221
spec 16133 2209 16134
subst 16103 16108 16105 16130 16135
subst 16103 16105 16096 16106 16136
+ 15821 113
+ 15823 2149
= 16139 16131
refl 16138
law 16141
subst 16140 113 2209 2564 16142
+ 1 2149
= 16098 16144
refl 16097
law 16146
subst 16145 1010 15821 15931 16147
subst 16100 16138 16101 16143 16148
subst 16100 16101 16096 16137 16149
subst 16099 16097 16096 16150 16147
+ 2119 13
+ 127 567
+ 16153 4675
= 16154 1
+ 1 15821
+ 112 16156
+ 5 15823
+ 127 16158
= 16159 1
+ 112 15821
+ 1 16161
+ 127 15823
+ 5 16163
= 16164 8
+ 127 25
= 16166 15730
spec 7721 5 7722
spec 16167 225 16168
refl 16162
law 16170
subst 16165 16161 16095 16169 16171
spec 2129 15821 7729
subst 16160 16162 16096 16172 16173
+ 225 13
+ 112 16175
+ 567 4675
+ 127 16177
= 16178 128
= 16177 1
+ 1 1010
+ 5 7103
= 16182 8
refl 16181
law 16184
subst 16183 1010 15821 15931 16185
spec 2200 5 16125
subst 16180 16181 16156 16186 16187
refl 16176
law 16189
subst 16179 16175 16156 16188 16190
+ 16153 1
+ 127 1823
= 16192 16193
+ 1010 1
= 16195 7718
all 16196
spec 23 112 1612
spec 16197 225 16198
spec 16194 13 16199
subst 16155 16176 16157 16191 16200
subst 16155 16157 16096 16174 16201
+ 2119 8
+ 16153 18
= 16204 16192
refl 16203
law 16206
subst 16205 8 13 7522 16207
+ 1 18
= 16090 16209
refl 16087
law 16211
subst 16210 2114 2119 16116 16212
subst 16094 16203 16152 16208 16213
subst 16094 16152 16096 16202 16214
subst 16094 16096 16097 16151 16215
subst 16093 113 17 15812 16216
subst 16091 1010 127 15802 16217
mp 16088 16089 16218
intro 16219
mp 16086 1612 16220
intro 16221
gen 16222
mp 116 1612 16223
intro 16224
dne 16225
mp 16081 1612 16226
intro 16227
gen 16228
mp 131 1612 16229
intro 16230
dne 16231
intro 16232
intro 16233
gen 16234
gen 16235
gen 16236
gen 16237
mp 145 16076 16238
intro 16239
= 2127 17
spec 11747 8 1612
+ 225 18
= 16243 1
= 16243 13
= 1 5374
subst 16246 2149 112 1612 5504
subst 9131 112 2149 16247 13023
+ 1 2374
+ 5374 5
= 1 16250
= 16250 1
+ 5684 5
= 16253 1
+ 5 2561
spec 32 127 7580
+ 17 1010
= 16257 25
spec 2140 1 2141
refl 2128
law 16260
subst 16258 128 2561 16259 16261
+ 5684 1
+ 17 1812
= 16263 16264
spec 7220 127 7221
spec 16265 1 16266
subst 16254 2128 16255 16262 16267
subst 16254 16255 16249 16256 16268
= 16250 13
spec 2140 5 2141
refl 2150
law 16272
subst 16270 2149 2374 16271 16273
subst 16252 15752 16249 16269 16274
subst 16251 2150 16249 16275 16273
+ 127 13
+ 225 4675
= 16278 1
+ 5 5374
= 16280 8
refl 16144
law 16282
subst 16281 2149 2374 16271 16283
spec 2201 1 2202
spec 7720 5 16285
subst 16279 16144 16249 16284 16286
= 16243 1812
refl 2127
law 16289
subst 16288 8 13 7522 16290
subst 16244 16277 16249 16287 16291
subst 16244 16249 2150 16276 16292
subst 16245 2149 112 16248 16293
subst 16244 113 17 15812 16294
mp 16241 16242 16295
intro 16296
mp 11749 1612 16297
intro 16298
gen 16299
mp 116 1612 16300
intro 16301
dne 16302
mp 1811 1612 16303
intro 16304
gen 16305
mp 116 1612 16306
intro 16307
dne 16308
intro 16309
intro 16310
gen 16311
gen 16312
gen 16313
mp 126 16240 16314
intro 16315
= 9916 1
spec 106 0 1612
= 1755 1
subst 16319 5 1 1612 9920
mp 16317 16318 16320
intro 16321
intro 16322
gen 16323
gen 16324
mp 111 16316 16325
intro 16326
= 9941 193
spec 100 51 1612
= 1 6
subst 16330 193 341 9960 15543
subst 9945 341 193 16331 9943
mp 16328 16329 16332
intro 16333
gen 16334
mp 103 16327 16335
intro 16336
spec 95 1 1612
spec 3 1 1612
mp 3 16338 16339
intro 16340
gen 16341
mp 98 16337 16342
intro 16343
= 9946 1
spec 90 0 1612
mp 16345 16346 9950
intro 16347
gen 16348
mp 93 16344 16349
intro 16350
* 69 193
* 5 193
* 17 16353
= 16352 16354
imp 84 16355
all 16356
* 59 0
* 1 0
* 5 16359
= 16358 16360
ind 84
* 69 0
= 16363 1
* 5 0
* 17 0
= 16366 70
= 1 16365
mul0 1
law 16369
refl 16359
law 16371
subst 16368 16359 0 16370 16372
refl 16365
law 16374
subst 16367 0 16359 16373 16375
= 1 16366
mul0 5
law 16378
subst 16377 16365 0 16379 16375
subst 11457 16365 16360 16376 16380
mul0 59
law 16382
subst 16364 0 16360 16381 16383
mp 16361 16362 16384
* 903 6
= 16386 1
+ 82 69
* 903 5
+ 16389 903
= 16390 1
+ 83 69
+ 10617 903
= 16393 1
+ 59 5
* 17 16395
+ 69 17
* 112 16397
= 16398 847
* 17 6
= 1 16400
mulS 5 1
law 16402
refl 16353
law 16404
subst 16401 16353 16395 16403 16405
refl 16396
law 16407
subst 16399 16395 16353 16406 16408
= 1 16398
+ 69 1
* 112 16411
+ 10617 847
= 16412 16413
spec 8163 59 8164
spec 16414 5 16415
subst 16410 16396 16392 16416 16408
subst 16394 16396 16354 16409 16417
= 16390 9698
refl 16388
law 16420
subst 16419 82 83 1612 16421
subst 16391 16392 16354 16418 16422
mulS 69 1
law 16424
subst 16387 16388 16354 16423 16425
intro 16426
gen 16427
mp 16357 16385 16428
gen 16429
gen 16430
mp 87 16351 16431
intro 16432
* 4655 5
= 16434 1
* 1 18
* 5 4655
= 16437 1
+ 9301 64
+ 7942 7966
= 16440 1
+ 70 64
+ 148 7966
+ 148 1
= 16443 16444
spec 66 1 1612
spec 65 5 16446
refl 16442
law 16448
subst 16445 64 59 16447 16449
+ 1 7966
= 16440 16451
spec 65 17 16446
refl 16439
law 16454
subst 16452 9301 70 16453 16455
subst 16441 16442 77 16450 16456
* 5 113
+ 7942 59
= 16458 16459
spec 73 17 7367
spec 16460 5 16461
subst 16438 16439 77 16457 16462
* 4655 1
* 1 4655
= 16464 16465
spec 66 18 1612
spec 16466 1 16467
subst 16435 16436 77 16463 16468
gen 16469
gen 16470
gen 16471
mp 81 16433 16472
intro 16473
* 17 15567
* 17 193
+ 69 16476
= 16475 16477
imp 72 16478
all 16479
* 5 9946
+ 59 16365
= 16481 16482
ind 72
* 17 9916
= 16485 1
= 69 1
+ 59 0
+ 69 0
= 16489 16411
refl 16488
law 16491
subst 16490 0 16365 16380 16492
= 1 16489
add0 59
law 16495
subst 16494 16488 59 16496 16492
subst 16487 16488 16482 16493 16497
= 16485 70
refl 16481
law 16500
subst 16499 9946 1 9950 16501
subst 16486 59 16482 16498 16502
mp 16483 16484 16503
* 112 15581
= 16505 1
* 17 9
* 112 395
= 16508 1
+ 68 17
* 112 18
+ 16511 112
= 16512 1
+ 71 17
+ 903 148
+ 16515 112
= 16516 1
+ 70 17
+ 69 16518
+ 148 112
+ 903 16520
+ 903 1
= 16521 16522
* 112 6
= 1 16524
mulS 17 1
law 16526
refl 16476
law 16528
subst 16525 16476 16518 16527 16529
refl 16519
law 16531
subst 16523 16518 16476 16530 16532
+ 16515 1
+ 903 16444
= 16534 16535
+ 7937 5
+ 16537 1
+ 7937 8
= 16538 16539
all 16540
spec 23 69 1612
spec 16541 70 16542
spec 16536 17 16543
subst 16517 16519 16477 16533 16544
= 16512 2209
refl 16510
law 16547
subst 16546 68 71 1612 16548
subst 16513 16514 16477 16545 16549
mulS 17 8
law 16551
subst 16509 16510 16477 16550 16552
= 16505 847
addS 5 1
law 16555
refl 16475
law 16557
subst 16554 15567 9 16556 16558
subst 16506 16507 16477 16553 16559
intro 16560
gen 16561
mp 16480 16504 16562
gen 16563
gen 16564
mp 75 16474 16565
intro 16566
= 16353 14105
imp 65 16568
all 16569
= 16359 48
ind 65
= 16365 1
* 0 5
= 1 16574
spec 49 1 1612
refl 48
law 16577
subst 16575 48 0 16576 16578
subst 16573 0 48 16579 16370
mp 16571 16572 16580
= 16400 1
= 16397 1
+ 64 5
* 6 17
= 1 16585
spec 62 1 1612
spec 61 5 16587
refl 14105
law 16589
subst 16586 14105 16584 16588 16590
= 16397 42
refl 16395
law 16593
subst 16592 59 64 1612 16594
subst 16583 16584 14105 16591 16595
subst 16582 16395 14105 16596 16403
intro 16597
gen 16598
mp 16570 16581 16599
gen 16600
mp 67 16567 16601
intro 16602
* 6 193
+ 16353 193
= 16604 16605
imp 61 16606
all 16607
+ 16359 0
= 14245 16609
ind 61
= 14249 1
+ 16365 0
= 1 16613
add0 16359
law 16615
refl 16609
law 16617
subst 16614 16609 16359 16616 16618
subst 11457 16359 16609 16619 16373
subst 16612 0 16609 16620 14253
mp 16610 16611 16621
* 168 6
= 16623 1
+ 10168 168
= 16625 1
+ 60 6
+ 69 5
+ 16628 168
= 16629 1
+ 60 5
s 16631
+ 16628 17
s 16633
= 16634 1
+ 16395 1
s 16636
+ 16397 5
s 16638
= 16639 1
+ 16395 193
+ 16397 6
= 16642 15569
refl 16641
law 16644
subst 16643 16395 16353 16406 16645
= 1 16642
addS 16395 1
law 16648
subst 16647 16641 16637 16649 16645
subst 16640 16641 16605 16646 16650
= 16634 193
+ 16628 1
+ 16411 5
= 16653 16654
+ 993 1
+ 16522 5
= 16656 16657
all 16658
spec 29 59 1612
spec 16659 1 16660
spec 16655 5 16661
refl 16632
law 16663
subst 16652 16631 16636 16662 16664
subst 16635 16637 16605 16651 16665
addS 60 5
law 16667
subst 16630 16632 16605 16666 16668
= 16625 15573
subst 16670 58 60 1612 14374
subst 16626 16627 16605 16669 16671
mulS 6 1
law 16673
subst 16624 14372 16605 16672 16674
intro 16675
gen 16676
mp 16608 16622 16677
gen 16678
mp 63 16603 16679
intro 16680
* 51 193
= 16682 193
imp 56 16683
all 16684
* 51 0
= 16686 0
ind 56
mul0 51
law 16689
mp 16687 16688 16690
* 51 6
= 16692 1
+ 55 51
+ 342 51
= 16695 1
+ 55 0
s 16697
+ 342 0
s 16699
= 16700 1
s 55
= 343 193
refl 16702
law 16704
subst 16703 55 1 1612 16705
= 16700 193
add0 55
law 16708
refl 16698
law 16710
subst 16707 16697 55 16709 16711
subst 16701 16702 193 16706 16712
addS 55 0
law 16714
subst 16696 16698 193 16713 16715
mulS 51 1
law 16717
subst 16693 16694 193 16716 16718
intro 16719
gen 16720
mp 16685 16691 16721
mp 57 16681 16722
intro 16723
= 7313 1
+ 16359 1
+ 16365 5
= 16727 1
= 16727 13
refl 16726
law 16730
subst 16729 16359 0 16370 16731
subst 16728 2 1 16339 16732
mulS 1 0
law 16734
subst 16725 16726 1 16733 16735
gen 16736
mp 54 16724 16737
intro 16738
* 0 193
= 16740 0
imp 49 16741
all 16742
* 0 0
= 16744 0
ind 49
mul0 0
law 16747
mp 16745 16746 16748
* 0 6
= 16750 1
+ 48 0
+ 16574 0
= 16753 1
add0 48
law 16755
subst 16754 48 0 1612 16756
mulS 0 1
law 16758
subst 16751 16752 0 16757 16759
intro 16760
gen 16761
mp 16743 16749 16762
mp 50 16739 16763
intro 16764
= 113 25
imp 16766 12581
= 128 8
= 127 5
imp 16768 16769
all 16770
spec 40 17 1612
spec 16771 5 16772
spec 16767 1 16773
= 135 1
= 15628 1
spec 14 5 9942
subst 16776 13 8 16777 1612
subst 16775 42 8 16778 15664
mp 36 16774 16779
intro 16780
gen 16781
gen 16782
gen 16783
mp 47 16765 16784
intro 16785
+ 17 193
= 16787 15567
imp 16788 37
imp 38 16789
all 16790
= 9916 9946
imp 16792 104
ind 38
subst 16319 9946 1 9950 1612
subst 1610 9916 1 16795 15586
intro 16796
mp 16793 16794 16797
= 15624 9
inj 25 8
law 16800
+ 112 6
= 16802 1
subst 16803 15567 9 16556 1612
= 1 16802
addS 17 1
law 16806
refl 16787
law 16808
subst 16805 16787 15624 16807 16809
subst 15626 16787 9 16804 16810
mp 16799 16801 16811
mp 36 1612 16812
intro 16813
intro 16814
gen 16815
mp 16791 16798 16816
gen 16817
gen 16818
mp 41 16786 16819
intro 16820
+ 112 18
= 16822 1
+ 4655 5
= 16824 1
+ 4675 1
+ 17 112
+ 16827 1
= 16828 8012
spec 7220 17 7221
spec 16829 1 16830
= 16824 13
spec 2210 5 2211
refl 19
law 16834
subst 16832 18 4675 16833 16835
subst 16825 16826 31 16831 16836
= 1 16824
+ 4655 1
= 16839 8011
spec 2152 5 2153
spec 16840 1 16841
subst 16838 19 20 16842 16835
subst 16823 19 31 16837 16843
gen 16844
gen 16845
gen 16846
mp 35 16821 16847
intro 16848
+ 17 13
+ 135 17
= 1 16851
spec 2152 1 2153
spec 7219 5 16853
refl 26
law 16855
subst 16852 26 16850 16854 16856
= 16822 113
refl 20
law 16859
subst 16858 8 13 7522 16860
subst 16823 16850 26 16857 16861
subst 16825 20 26 16862 16842
gen 16863
gen 16864
gen 16865
mp 30 16849 16866
intro 16867
+ 18 193
+ 17 15567
= 16869 16870
imp 21 16871
all 16872
+ 8 0
+ 5 9946
= 16874 16875
ind 21
+ 18 0
= 16878 1
= 18 25
= 1 9916
refl 9946
law 16882
subst 16881 9946 1 9950 16883
subst 16880 1 9946 16884 13094
add0 8
law 16886
subst 16879 8 16875 16885 16887
mp 16876 16877 16888
+ 4655 6
= 16890 1
s 19
s 16824
= 16893 1
s 20
s 16822
= 16896 1
+ 17 9
+ 112 395
= 16899 113
= 1 15581
subst 16901 15567 9 16556 15597
refl 16898
law 16903
subst 16900 9 15567 16902 16904
= 1 16899
addS 17 8
law 16907
subst 16906 16898 16895 16908 16904
subst 16897 16898 16870 16905 16909
= 16893 193
refl 16892
law 16912
subst 16911 19 20 1612 16913
subst 16894 16895 16870 16910 16914
addS 18 1
law 16916
subst 16891 16892 16870 16915 16917
intro 16918
gen 16919
mp 16873 16889 16920
gen 16921
gen 16922
mp 24 16868 16923
intro 16924
= 15567 9888
imp 14 16926
all 16927
= 9946 2
ind 14
+ 0 5
= 1 16931
refl 2
law 16933
subst 16932 2 1 16339 16934
subst 16317 1 2 16935 9950
mp 16929 16930 16936
= 395 1
s 13
= 1 9891
spec 11 1 1612
spec 10 5 16941
subst 16940 9888 16939 16942 9962
= 395 193
refl 9
law 16945
subst 16944 8 13 1612 16946
subst 16938 16939 9888 16943 16947
subst 15582 9 9888 16948 16556
intro 16949
gen 16950
mp 16928 16937 16951
gen 16952
mp 16 16925 16953
intro 16954
+ 6 193
s 15567
= 16956 16957
imp 10 16958
all 16959
+ 193 0
= 16961 9947
ind 10
+ 6 0
= 16964 1
subst 15518 1 9946 16884 15543
add0 193
law 16967
subst 16965 193 9947 16966 16968
mp 16962 16963 16969
+ 168 6
= 16971 1
s 7
s 9894
= 16974 1
s 9
s 395
= 16977 193
refl 16976
law 16979
subst 16978 9 15567 16902 16980
= 16974 193
refl 16973
law 16983
subst 16982 7 9 1612 16984
subst 16975 16976 16957 16981 16985
addS 6 1
law 16987
subst 16972 16973 16957 16986 16988
intro 16989
gen 16990
mp 16960 16970 16991
gen 16992
mp 12 16955 16993
intro 16994
+ 0 193
= 16996 193
imp 3 16997
all 16998
+ 0 0
= 17000 0
ind 3
add0 0
law 17003
mp 17001 17002 17004
+ 0 6
= 17006 1
s 2
s 16931
= 17009 193
refl 17008
law 17011
subst 17010 2 1 1612 17012
addS 0 1
law 17014
subst 17007 17008 193 17013 17015
intro 17016
gen 17017
mp 16999 17005 17018
mp 4 16995 17019"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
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
    (link Peanis.Theory.pa target part9.rest 6 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = (n0 + n2)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 + n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + n2)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1))))))))) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = (n0 + n2))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 + n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + n2)) * n5))) + n3))))))))) → (∃ n4 : Nat, ((n1 + n4) = n3)))))))) :=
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
