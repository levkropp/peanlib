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
s 44
= 42 45
imp 46 8
all 47
imp 48 8
s 12
+ 50 2
v n4
* 40 52
s 53
= 51 54
imp 55 8
all 56
imp 57 8
v n5
* 2 54
+ 60 12
= 59 61
imp 62 8
all 63
imp 64 8
imp 65 8
imp 58 66
imp 67 8
s 4
+ 69 2
* 41 52
s 71
= 70 72
imp 73 8
all 74
imp 75 8
* 2 72
+ 77 4
= 59 78
imp 79 8
all 80
imp 81 8
imp 82 8
imp 76 83
imp 84 8
+ 12 4
s 86
+ 87 2
s 41
* 89 52
s 90
= 88 91
imp 92 8
all 93
imp 94 8
* 2 91
+ 96 86
= 59 97
imp 98 8
all 99
imp 100 8
imp 101 8
imp 95 102
imp 103 8
imp 85 104
imp 68 105
imp 49 106
all 107
all 108
all 109
+ 40 2
s 52
s 112
s 113
* 114 4
s 115
= 111 116
imp 117 8
all 118
imp 119 8
* 2 116
+ 121 39
= 12 122
imp 123 8
all 124
imp 125 8
imp 126 8
imp 120 127
imp 128 8
imp 129 8
imp 110 130
imp 131 8
imp 132 8
imp 38 133
imp 134 8
imp 135 8
imp 21 136
imp 137 8
imp 138 8
all 139
imp 140 8
imp 141 8
all 142
imp 143 8
v n9
= 42 145
imp 146 8
all 147
imp 148 8
imp 149 106
all 150
all 151
all 152
+ 112 2
v n6
s 155
* 156 4
s 157
= 154 158
imp 159 8
all 160
imp 161 8
* 2 158
+ 163 52
= 12 164
imp 165 8
all 166
imp 167 8
imp 168 8
imp 162 169
imp 170 8
imp 171 8
imp 153 172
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
s 145
= 42 187
imp 188 8
all 189
imp 190 8
imp 191 106
all 192
all 193
all 194
s 156
* 196 4
s 197
= 111 198
imp 199 8
all 200
imp 201 8
* 2 198
+ 203 39
= 12 204
imp 205 8
all 206
imp 207 8
imp 208 8
imp 202 209
imp 210 8
imp 211 8
imp 195 212
imp 213 8
imp 214 8
imp 38 215
imp 216 8
imp 217 8
imp 21 218
imp 219 8
imp 220 8
all 221
imp 222 8
imp 223 8
all 224
imp 225 8
+ 4 2
= 12 227
imp 228 8
imp 226 229
imp 230 8
imp 231 8
imp 186 232
imp 233 8
imp 234 8
all 235
imp 236 8
imp 237 8
all 238
imp 239 8
imp 144 240
all 241
all 242"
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
+ 51 1
= 204 6
imp 205 89
all 206
imp 207 89
all 208
s 112
= 7 210
imp 211 89
all 212
imp 213 89
* 210 1
+ 215 5
= 216 17
imp 217 89
all 218
imp 219 89
imp 220 89
imp 214 221
imp 222 89
imp 223 89
all 224
imp 225 89
all 226
all 227
* 159 112
s 229
= 7 230
imp 231 89
all 232
imp 233 89
* 230 1
+ 235 5
= 236 127
imp 237 89
all 238
imp 239 89
imp 240 89
imp 234 241
imp 242 89
* 1 230
+ 244 5
= 127 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 234 250
imp 251 89
imp 243 252
all 253
all 254
all 255
all 256
imp 252 89
all 258
imp 259 89
all 260
all 261
all 262
= 7 17
imp 264 89
all 265
imp 266 89
imp 183 267
all 268
all 269
s 127
+ 271 1
v n5
s 273
= 272 274
imp 275 89
all 276
imp 277 89
* 271 5
+ 279 112
= 280 273
* 271 1
+ 282 17
= 283 273
imp 284 187
imp 281 285
imp 278 286
all 287
all 288
all 289
all 290
all 291
all 292
= 160 210
imp 294 89
all 295
imp 296 89
+ 215 17
= 298 127
imp 299 89
all 300
imp 301 89
imp 302 89
imp 297 303
imp 304 89
= 216 127
imp 306 89
all 307
imp 308 89
imp 309 89
imp 214 310
imp 311 89
imp 312 104
imp 305 313
all 314
all 315
all 316
all 317
imp 252 243
all 319
all 320
all 321
all 322
* 210 127
s 324
= 160 325
imp 326 89
all 327
imp 328 89
* 1 325
+ 330 17
= 273 331
imp 332 89
all 333
imp 334 89
imp 335 89
imp 329 336
imp 337 89
= 7 325
imp 339 89
all 340
imp 341 89
+ 330 5
= 273 343
imp 344 89
all 345
imp 346 89
imp 347 89
imp 342 348
imp 349 89
imp 350 104
imp 338 351
all 352
all 353
all 354
all 355
all 356
* 51 5
s 358
= 204 359
imp 360 89
all 361
imp 362 89
* 1 359
+ 364 0
= 17 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
s 51
+ 373 1
* 373 5
s 375
= 374 376
imp 377 89
all 378
imp 379 89
* 1 376
+ 381 51
= 17 382
imp 383 89
all 384
imp 385 89
imp 386 89
imp 380 387
imp 388 89
s 210
+ 390 1
v n7
s 392
s 393
= 391 394
imp 395 89
all 396
imp 397 89
* 390 127
s 399
= 7 400
imp 401 89
all 402
imp 403 89
* 1 400
+ 405 5
= 273 406
imp 407 89
all 408
imp 409 89
imp 410 89
imp 404 411
imp 412 89
s 18
+ 414 1
s 390
* 416 127
s 417
= 415 418
imp 419 89
all 420
imp 421 89
* 1 418
+ 423 18
= 273 424
imp 425 89
all 426
imp 427 89
imp 428 89
imp 422 429
imp 430 89
imp 413 431
imp 338 432
imp 398 433
all 434
all 435
all 436
+ 210 1
s 271
s 439
* 440 5
s 441
= 438 442
imp 443 89
all 444
imp 445 89
* 1 442
+ 447 112
= 17 448
imp 449 89
all 450
imp 451 89
imp 452 89
imp 446 453
imp 454 89
imp 455 89
imp 437 456
imp 457 89
imp 458 89
imp 389 459
imp 460 89
imp 461 89
imp 372 462
imp 463 89
imp 464 89
all 465
imp 466 89
imp 467 89
all 468
hyp
v n10
= 391 471
imp 472 89
all 473
imp 474 89
imp 475 433
all 476
all 477
all 478
* 393 5
s 480
= 272 481
imp 482 89
all 483
imp 484 89
* 1 481
+ 486 127
= 17 487
imp 488 89
all 489
imp 490 89
imp 491 89
imp 485 492
imp 493 89
imp 494 89
imp 479 495
imp 496 89
imp 497 89
imp 389 498
imp 499 89
imp 500 89
imp 372 501
imp 502 89
imp 503 89
all 504
imp 505 89
imp 506 89
all 507
imp 508 89
s 471
= 391 510
imp 511 89
all 512
imp 513 89
imp 514 433
all 515
all 516
all 517
* 394 5
s 519
= 438 520
imp 521 89
all 522
imp 523 89
* 1 520
+ 525 112
= 17 526
imp 527 89
all 528
imp 529 89
imp 530 89
imp 524 531
imp 532 89
imp 533 89
imp 518 534
imp 535 89
imp 536 89
imp 389 537
imp 538 89
imp 539 89
imp 372 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 545 89
all 546
imp 547 89
= 112 8
imp 549 89
imp 548 550
imp 551 89
imp 552 89
imp 509 553
imp 554 89
imp 555 89
all 556
imp 557 89
imp 558 89
all 559
imp 560 89
v n11
= 391 562
imp 563 89
all 564
imp 565 89
imp 566 433
all 567
all 568
all 569
v n8
s 571
* 572 5
s 573
= 272 574
imp 575 89
all 576
imp 577 89
* 1 574
+ 579 127
= 17 580
imp 581 89
all 582
imp 583 89
imp 584 89
imp 578 585
imp 586 89
imp 587 89
imp 570 588
imp 589 89
imp 590 89
imp 389 591
imp 592 89
imp 593 89
imp 372 594
imp 595 89
imp 596 89
all 597
imp 598 89
imp 599 89
all 600
imp 601 89
s 562
= 391 603
imp 604 89
all 605
imp 606 89
imp 607 433
all 608
all 609
all 610
s 572
* 612 5
s 613
= 438 614
imp 615 89
all 616
imp 617 89
* 1 614
+ 619 112
= 17 620
imp 621 89
all 622
imp 623 89
imp 624 89
imp 618 625
imp 626 89
imp 627 89
imp 611 628
imp 629 89
imp 630 89
imp 389 631
imp 632 89
imp 633 89
imp 372 634
imp 635 89
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
= 127 8
imp 643 89
imp 642 644
imp 645 89
imp 646 89
imp 602 647
imp 648 89
imp 649 89
all 650
imp 651 89
imp 652 89
all 653
imp 654 89
* 274 17
s 656
= 7 657
imp 658 89
all 659
imp 660 89
* 1 657
+ 662 5
= 112 663
imp 664 89
all 665
imp 666 89
imp 667 89
imp 661 668
imp 669 89
imp 670 89
all 671
= 273 245
imp 673 89
all 674
imp 675 89
imp 676 89
imp 234 677
imp 678 89
imp 679 89
all 680
imp 681 89
all 682
spec 262 5 470
spec 683 1 684
spec 260 112 685
v n12
= 391 687
imp 688 89
all 689
imp 690 89
imp 691 433
all 692
all 693
all 694
v n9
s 696
* 697 5
s 698
= 272 699
imp 700 89
all 701
imp 702 89
* 1 699
+ 704 127
= 17 705
imp 706 89
all 707
imp 708 89
imp 709 89
imp 703 710
imp 711 89
imp 712 89
imp 695 713
imp 714 89
imp 715 89
imp 389 716
imp 717 89
imp 718 89
imp 372 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 724 89
all 725
imp 726 89
s 687
= 391 728
imp 729 89
all 730
imp 731 89
imp 732 433
all 733
all 734
all 735
s 697
* 737 5
s 738
= 438 739
imp 740 89
all 741
imp 742 89
* 1 739
+ 744 112
= 17 745
imp 746 89
all 747
imp 748 89
imp 749 89
imp 743 750
imp 751 89
imp 752 89
imp 736 753
imp 754 89
imp 755 89
imp 389 756
imp 757 89
imp 758 89
imp 372 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 764 89
all 765
imp 766 89
= 273 8
imp 768 89
imp 767 769
imp 770 89
imp 771 89
imp 727 772
imp 773 89
imp 774 89
all 775
imp 776 89
imp 777 89
all 778
imp 779 89
v n6
s 781
s 782
* 783 112
s 784
= 7 785
imp 786 89
all 787
imp 788 89
* 1 785
+ 790 5
= 127 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
imp 798 89
all 799
* 159 127
s 801
= 7 802
imp 803 89
all 804
imp 805 89
* 1 802
+ 807 5
= 273 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 806 813
imp 814 89
imp 815 89
all 816
imp 817 89
= 781 245
imp 819 89
all 820
imp 821 89
imp 822 89
imp 234 823
imp 824 89
imp 825 89
all 826
imp 827 89
all 828
spec 262 17 470
spec 829 5 830
spec 818 271 831
v n13
= 391 833
imp 834 89
all 835
imp 836 89
imp 837 433
all 838
all 839
all 840
* 510 5
s 842
= 272 843
imp 844 89
all 845
imp 846 89
* 1 843
+ 848 127
= 17 849
imp 850 89
all 851
imp 852 89
imp 853 89
imp 847 854
imp 855 89
imp 856 89
imp 841 857
imp 858 89
imp 859 89
imp 389 860
imp 861 89
imp 862 89
imp 372 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 868 89
all 869
imp 870 89
s 833
= 391 872
imp 873 89
all 874
imp 875 89
imp 876 433
all 877
all 878
all 879
s 510
* 881 5
s 882
= 438 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
imp 896 89
imp 880 897
imp 898 89
imp 899 89
imp 389 900
imp 901 89
imp 902 89
imp 372 903
imp 904 89
imp 905 89
all 906
imp 907 89
imp 908 89
all 909
imp 910 89
= 781 8
imp 912 89
imp 911 913
imp 914 89
imp 915 89
imp 871 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
+ 274 1
= 925 699
imp 926 89
all 927
imp 928 89
+ 704 273
= 17 930
imp 931 89
all 932
imp 933 89
imp 934 89
imp 929 935
imp 936 89
imp 937 89
imp 695 938
imp 939 89
imp 940 89
imp 389 941
imp 942 89
imp 943 89
imp 372 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 949 89
all 950
imp 951 89
= 273 25
imp 953 89
imp 767 954
imp 955 89
imp 956 89
imp 952 957
imp 958 89
imp 959 89
all 960
imp 961 89
spec 922 5 470
spec 960 1 470
= 273 365
imp 965 89
all 966
imp 967 89
imp 968 89
imp 363 969
imp 970 89
= 273 382
imp 972 89
all 973
imp 974 89
imp 975 89
imp 380 976
imp 977 89
= 571 331
imp 979 89
all 980
imp 981 89
imp 982 89
imp 329 983
imp 984 89
= 571 406
imp 986 89
all 987
imp 988 89
imp 989 89
imp 404 990
imp 991 89
= 571 424
imp 993 89
all 994
imp 995 89
imp 996 89
imp 422 997
imp 998 89
imp 992 999
imp 985 1000
imp 475 1001
all 1002
all 1003
all 1004
= 438 481
imp 1006 89
all 1007
imp 1008 89
+ 486 112
= 273 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1009 1015
imp 1016 89
imp 1017 89
imp 1005 1018
imp 1019 89
imp 1020 89
imp 978 1021
imp 1022 89
imp 1023 89
imp 971 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
spec 600 112 470
* 51 112
s 1031
= 204 1032
imp 1033 89
all 1034
imp 1035 89
* 1 1032
+ 1037 0
= 127 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 1036 1043
imp 1044 89
* 373 112
s 1046
= 374 1047
imp 1048 89
all 1049
imp 1050 89
* 1 1047
+ 1052 51
= 127 1053
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
imp 1051 1058
imp 1059 89
= 391 696
imp 1061 89
all 1062
imp 1063 89
* 210 781
s 1065
= 160 1066
imp 1067 89
all 1068
imp 1069 89
* 1 1066
+ 1071 17
= 392 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1070 1077
imp 1078 89
* 390 781
s 1080
= 7 1081
imp 1082 89
all 1083
imp 1084 89
* 1 1081
+ 1086 5
= 392 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 1085 1092
imp 1093 89
* 416 781
s 1095
= 415 1096
imp 1097 89
all 1098
imp 1099 89
* 1 1096
+ 1101 18
= 392 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1100 1107
imp 1108 89
imp 1094 1109
imp 1079 1110
imp 1064 1111
all 1112
all 1113
all 1114
* 782 112
s 1116
= 160 1117
imp 1118 89
all 1119
imp 1120 89
* 1 1117
+ 1122 17
= 127 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 1121 1128
imp 1129 89
imp 1130 89
imp 1115 1131
imp 1132 89
imp 1133 89
imp 1060 1134
imp 1135 89
imp 1136 89
imp 1045 1137
imp 1138 89
spec 1027 17 470
mp 1045 470 470
mp 1060 470 470
= 391 737
imp 1143 89
all 1144
imp 1145 89
+ 439 1
= 1147 881
imp 1148 89
all 1149
imp 1150 89
* 271 392
s 1152
= 438 1153
imp 1154 89
all 1155
imp 1156 89
* 1 1153
+ 1158 112
= 571 1159
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
imp 1157 1164
imp 1165 89
* 439 392
s 1167
= 7 1168
imp 1169 89
all 1170
imp 1171 89
* 1 1168
+ 1173 5
= 571 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
imp 1172 1179
imp 1180 89
s 135
+ 1182 1
* 440 392
s 1184
= 1183 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 135
= 571 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1181 1198
imp 1166 1199
imp 1151 1200
s 274
+ 1202 1
s 603
= 1203 1204
imp 1205 89
all 1206
imp 1207 89
* 274 571
s 1209
= 160 1210
imp 1211 89
all 1212
imp 1213 89
* 1 1210
+ 1215 17
= 696 1216
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
imp 1214 1221
imp 1222 89
* 1202 571
s 1224
= 7 1225
imp 1226 89
all 1227
imp 1228 89
* 1 1225
+ 1230 5
= 696 1231
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1229 1236
imp 1237 89
s 1202
* 1239 571
s 1240
= 415 1241
imp 1242 89
all 1243
imp 1244 89
* 1 1241
+ 1246 18
= 696 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1245 1252
imp 1253 89
imp 1238 1254
imp 1223 1255
imp 1208 1256
all 1257
s 728
= 391 1259
imp 1260 89
all 1261
imp 1262 89
* 210 696
s 1264
= 160 1265
imp 1266 89
all 1267
imp 1268 89
* 1 1265
+ 1270 17
= 471 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1269 1276
imp 1277 89
* 390 696
s 1279
= 7 1280
imp 1281 89
all 1282
imp 1283 89
* 1 1280
+ 1285 5
= 471 1286
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
imp 1284 1291
imp 1292 89
* 416 696
s 1294
= 415 1295
imp 1296 89
all 1297
imp 1298 89
* 1 1295
+ 1300 18
= 471 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1299 1306
imp 1307 89
imp 1293 1308
imp 1278 1309
imp 1263 1310
all 1311
all 1312
spec 1313 17 470
spec 1258 5 1314
spec 1201 1 1315
+ 696 1
= 1317 737
imp 1318 89
all 1319
imp 1320 89
= 1147 471
imp 1322 89
all 1323
imp 1324 89
+ 471 1
= 1326 5
imp 1327 89
all 1328
imp 1329 89
= 1147 5
imp 1331 89
all 1332
imp 1333 89
imp 1330 1334
imp 1325 1335
= 1203 17
imp 1337 89
all 1338
imp 1339 89
= 1203 5
imp 1341 89
all 1342
imp 1343 89
imp 108 1344
imp 1340 1345
all 1346
s 159
spec 125 1348 470
spec 1347 571 1349
spec 1336 612 1350
mp 1064 1351 470
+ 697 1
= 1353 737
imp 1354 89
all 1355
imp 1356 89
= 1317 697
imp 1358 89
all 1359
imp 1360 89
= 1326 510
imp 1362 89
all 1363
imp 1364 89
+ 510 1
= 1366 5
imp 1367 89
all 1368
imp 1369 89
imp 1370 1330
imp 1365 1371
+ 562 1
= 1373 17
imp 1374 89
all 1375
imp 1376 89
= 1373 5
imp 1378 89
all 1379
imp 1380 89
imp 108 1381
imp 1377 1382
all 1383
spec 125 571 470
spec 1384 572 1385
spec 1372 612 1386
spec 102 571 470
mp 1361 1387 1388
= 1353 697
imp 1390 89
all 1391
imp 1392 89
= 1366 510
imp 1394 89
all 1395
imp 1396 89
imp 1370 1370
imp 1397 1398
+ 603 1
= 1400 17
imp 1401 89
all 1402
imp 1403 89
= 1400 5
imp 1405 89
all 1406
imp 1407 89
imp 108 1408
imp 1404 1409
all 1410
spec 125 572 470
spec 1411 572 1412
spec 1399 612 1413
spec 92 572 470
mp 1393 1414 1415
spec 102 572 470
mp 1357 1416 1417
mp 1357 1389 1418
mp 1321 1352 1419
mp 1146 1316 1420
mp 1079 1421 470
mp 1094 1422 470
intro 1423
intro 1424
intro 1425
gen 1426
gen 1427
gen 1428
mp 1115 470 1429
mp 1130 1430 470
intro 1431
mp 1133 1142 1432
intro 1433
mp 1136 1141 1434
intro 1435
mp 1139 1140 1436
intro 1437
mp 1029 1030 1438
intro 1439
mp 602 470 1440
imp 514 1001
all 1442
all 1443
all 1444
= 160 520
imp 1446 89
all 1447
imp 1448 89
+ 525 17
= 273 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
imp 1449 1455
imp 1456 89
imp 1457 89
imp 1445 1458
imp 1459 89
imp 1460 89
imp 978 1461
imp 1462 89
imp 1463 89
imp 971 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
spec 640 112 470
= 391 697
imp 1471 89
all 1472
imp 1473 89
imp 1474 1111
all 1475
all 1476
all 1477
imp 1478 799
imp 1479 89
imp 1480 89
imp 1060 1481
imp 1482 89
imp 1483 89
imp 1045 1484
imp 1485 89
spec 1467 17 470
= 1147 510
imp 1488 89
all 1489
imp 1490 89
imp 1370 1334
imp 1491 1492
spec 1347 572 1349
spec 1493 612 1494
mp 1474 1495 470
mp 1357 1496 1417
mp 1146 1316 1497
mp 1079 1498 470
mp 1094 1499 470
intro 1500
intro 1501
intro 1502
gen 1503
gen 1504
gen 1505
mp 1478 470 1506
mp 798 1507 470
intro 1508
mp 1480 1142 1509
intro 1510
mp 1483 1141 1511
intro 1512
mp 1486 1487 1513
intro 1514
mp 1469 1470 1515
intro 1516
mp 642 470 1517
s 783
* 1519 112
s 1520
= 415 1521
imp 1522 89
all 1523
imp 1524 89
* 1 1521
+ 1526 18
= 127 1527
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
imp 1525 1532
imp 1533 89
= 925 1521
imp 1535 89
all 1536
imp 1537 89
+ 1526 273
= 127 1539
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
+ 782 1
s 394
* 1548 127
s 1549
= 1547 1550
imp 1551 89
all 1552
imp 1553 89
* 1 1550
+ 1555 781
= 273 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1554 1561
imp 1562 89
= 7 1550
imp 1564 89
all 1565
imp 1566 89
+ 1555 5
= 273 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1567 1573
imp 1574 89
= 273 1
imp 1575 1576
imp 1563 1577
s 612
* 1579 273
s 1580
= 160 1581
imp 1582 89
all 1583
imp 1584 89
* 1 1581
+ 1586 17
= 781 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1585 1592
imp 1593 89
= 7 1581
imp 1595 89
all 1596
imp 1597 89
+ 1586 5
= 781 1599
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 1598 1604
imp 1605 89
imp 1606 104
imp 1594 1607
all 1608
= 7 1066
imp 1610 89
all 1611
imp 1612 89
+ 1071 5
= 392 1614
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 1613 1619
imp 1620 89
imp 1621 104
imp 1079 1622
all 1623
all 1624
= 571 343
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 342 1630
imp 1631 89
imp 1632 104
imp 985 1633
all 1634
all 1635
all 1636
spec 356 112 470
spec 1637 17 1638
spec 1625 1202 1639
spec 1609 127 1640
spec 1578 8 1641
mp 1546 1642 470
+ 783 1
= 1644 783
imp 1645 89
all 1646
imp 1647 89
+ 394 1
= 1649 394
imp 1650 89
all 1651
imp 1652 89
* 393 127
s 1654
= 438 1655
imp 1656 89
all 1657
imp 1658 89
* 1 1655
+ 1660 112
= 273 1661
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
imp 1659 1666
imp 1667 89
* 394 127
s 1669
= 7 1670
imp 1671 89
all 1672
imp 1673 89
* 1 1670
+ 1675 5
= 273 1676
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 1674 1681
imp 1682 89
= 1183 1550
imp 1684 89
all 1685
imp 1686 89
+ 1555 135
= 273 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1687 1693
imp 1694 89
imp 1683 1695
imp 1668 1696
imp 1653 1697
+ 612 1
= 1699 612
imp 1700 89
all 1701
imp 1702 89
* 572 273
s 1704
= 160 1705
imp 1706 89
all 1707
imp 1708 89
* 1 1705
+ 1710 17
= 781 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1709 1716
imp 1717 89
* 612 273
s 1719
= 7 1720
imp 1721 89
all 1722
imp 1723 89
* 1 1720
+ 1725 5
= 781 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
imp 1724 1731
imp 1732 89
= 415 1581
imp 1734 89
all 1735
imp 1736 89
+ 1586 18
= 781 1738
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
imp 1737 1743
imp 1744 89
imp 1733 1745
imp 1718 1746
imp 1703 1747
all 1748
imp 1146 1111
all 1750
all 1751
spec 1752 273 470
spec 1749 5 1753
spec 1698 1 1754
spec 92 1202 470
mp 1648 1755 1756
mp 1130 1757 470
mp 798 1758 470
mp 1534 1643 1759
mp 643 1518 1760
intro 1761
mp 646 1441 1762
intro 1763
mp 649 964 1764
intro 1765
mp 962 963 1766
intro 1767
mp 924 470 1768
intro 1769
gen 1770
mp 800 832 1771
intro 1772
dne 1773
mp 780 470 1774
intro 1775
gen 1776
mp 672 686 1777
intro 1778
dne 1779
intro 1780
mp 455 470 470
intro 1782
intro 1783
mp 457 470 1784
intro 1785
dne 1786
mp 455 1781 1787
intro 1788
mp 437 470 470
intro 1790
intro 1791
mp 457 470 1792
intro 1793
dne 1794
mp 437 1789 1795
intro 1796
mp 458 470 470
intro 1798
intro 1799
mp 460 470 1800
intro 1801
dne 1802
mp 458 1797 1803
intro 1804
mp 389 470 470
intro 1806
intro 1807
mp 460 470 1808
intro 1809
dne 1810
mp 389 1805 1811
intro 1812
mp 461 470 470
intro 1814
intro 1815
mp 463 470 1816
intro 1817
dne 1818
mp 461 1813 1819
intro 1820
mp 372 470 470
intro 1822
intro 1823
mp 463 470 1824
intro 1825
dne 1826
mp 372 1821 1827
intro 1828
mp 464 1829 470
mp 655 470 1830
intro 1831
gen 1832
mp 466 470 1833
intro 1834
dne 1835
mp 561 470 1836
intro 1837
gen 1838
mp 469 470 1839
intro 1840
dne 1841
intro 1842
gen 1843
gen 1844
intro 1845
* 325 1
+ 1847 5
= 1848 273
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
imp 342 1853
imp 1854 89
+ 1847 17
= 1856 273
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 329 1861
imp 1862 89
* 271 273
s 1864
= 438 1865
imp 1866 89
all 1867
imp 1868 89
* 1865 1
+ 1870 112
= 1871 781
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
imp 1869 1876
imp 1877 89
= 7 1865
imp 1879 89
all 1880
imp 1881 89
+ 1870 5
= 1883 781
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1882 1888
imp 1889 89
= 17 1
imp 1890 1891
imp 1878 1892
* 274 781
s 1894
= 160 1895
imp 1896 89
all 1897
imp 1898 89
* 1895 1
+ 1900 17
= 1901 392
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1899 1906
imp 1907 89
= 7 1895
imp 1909 89
all 1910
imp 1911 89
+ 1900 5
= 1913 392
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1912 1918
imp 1919 89
imp 1920 104
imp 1908 1921
all 1922
= 298 571
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 297 1928
imp 1929 89
= 216 571
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 214 1935
imp 1936 89
imp 1937 104
imp 1930 1938
all 1939
all 1940
spec 317 127 470
spec 1941 229 1942
spec 1923 5 1943
spec 1893 1 1944
* 1 1865
+ 1946 5
= 781 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1882 1952
imp 1953 89
imp 1954 1890
* 159 781
s 1956
= 7 1957
imp 1958 89
all 1959
imp 1960 89
* 1 1957
+ 1962 5
= 392 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1961 1968
imp 1969 89
* 1957 1
+ 1971 5
= 1972 392
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 1961 1977
imp 1978 89
imp 1970 1979
all 1980
= 571 245
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 234 1986
imp 1987 89
= 236 571
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 234 1993
imp 1994 89
imp 1988 1995
all 1996
all 1997
spec 322 127 470
spec 1998 112 1999
spec 1981 17 2000
spec 1955 5 2001
mp 338 2002 470
mp 1863 1945 2003
spec 1955 1 2001
mp 350 2005 470
mp 1855 2004 2006
intro 2007
intro 2008
gen 2009
gen 2010
gen 2011
gen 2012
gen 2013
mp 357 1846 2014
intro 2015
mp 234 470 470
intro 2017
intro 2018
mp 251 470 2019
intro 2020
dne 2021
mp 234 470 2022
mp 249 470 470
intro 2024
intro 2025
mp 251 470 2026
intro 2027
dne 2028
spec 1858 1 470
* 325 5
+ 2031 17
= 2032 1
= 1 273
refl 127
law 2035
subst 2034 127 245 470 2036
= 2032 42
= 1847 330
spec 66 230 470
spec 2039 1 2040
refl 236
law 2042
subst 2038 235 244 2041 2043
subst 2033 245 127 2037 2044
mp 237 2030 2045
intro 2046
mp 1860 470 2047
intro 2048
gen 2049
mp 248 2029 2050
intro 2051
dne 2052
mp 240 2023 2053
intro 2054
intro 2055
gen 2056
gen 2057
gen 2058
gen 2059
mp 323 2016 2060
intro 2061
imp 284 89
all 2063
= 112 17
+ 279 17
= 280 2066
+ 1 127
+ 1 112
= 2068 2069
= 127 112
imp 2070 2071
+ 1 273
= 2073 13
= 273 5
imp 2074 2075
all 2076
spec 46 112 470
spec 2077 17 2078
spec 2072 279 2079
+ 656 127
= 2081 1
= 781 1
* 274 1
+ 2084 112
+ 656 112
= 2085 2086
= 1 5
= 1 17
= 8 112
imp 2090 89
all 2091
imp 2092 89
imp 2093 1891
imp 121 2094
spec 202 5 470
spec 2095 1 2096
= 438 274
imp 2098 89
all 2099
imp 2100 89
= 272 782
imp 2102 89
all 2103
imp 2104 89
* 274 5
+ 2106 112
= 2107 781
+ 2084 127
= 2109 781
imp 2110 187
imp 2108 2111
imp 2105 2112
= 925 393
imp 2114 89
all 2115
imp 2116 89
* 782 5
+ 2118 127
= 2119 392
* 782 1
+ 2121 273
= 2122 392
imp 2123 187
imp 2120 2124
imp 2117 2125
all 2126
= 1547 572
imp 2128 89
all 2129
imp 2130 89
+ 480 273
= 2132 571
* 393 1
+ 2134 17
= 2135 571
imp 2136 187
imp 2133 2137
imp 2131 2138
all 2139
all 2140
= 272 697
imp 2142 89
all 2143
imp 2144 89
+ 573 112
= 2146 696
* 572 1
+ 2148 17
= 2149 696
imp 2150 187
imp 2147 2151
imp 2145 2152
all 2153
all 2154
all 2155
= 280 471
= 283 471
imp 2158 187
imp 2157 2159
imp 278 2160
all 2161
all 2162
all 2163
all 2164
spec 292 273 470
spec 2165 127 2166
spec 2156 17 2167
spec 2141 112 2168
spec 2127 1 2169
spec 2113 5 2170
mp 2101 2171 470
mp 284 2172 470
mp 281 2173 470
mp 108 2097 2174
= 925 782
imp 2176 89
all 2177
imp 2178 89
= 2081 781
= 2085 781
imp 2181 2093
imp 2180 2182
imp 2179 2183
= 1547 393
imp 2185 89
all 2186
imp 2187 89
+ 2118 273
= 2189 392
+ 2121 127
= 2191 392
imp 2192 187
imp 2190 2193
imp 2188 2194
all 2195
+ 393 1
= 2197 572
imp 2198 89
all 2199
imp 2200 89
+ 480 781
= 2202 571
imp 2203 2137
imp 2201 2204
all 2205
all 2206
spec 2156 112 2167
spec 2207 17 2208
spec 2196 5 2209
spec 2184 1 2210
mp 278 2211 470
mp 281 2212 470
mp 284 2213 470
mp 187 2175 2214
refl 5
law 2216
subst 2089 5 1 2215 2217
refl 1
law 2219
subst 2088 1 5 2218 2220
refl 2066
law 2222
subst 2087 5 1 2221 2223
= 1 2107
refl 283
law 2226
subst 2225 283 273 470 2227
subst 2083 283 2066 2224 2228
subst 2082 273 2066 2229 470
mp 2067 2080 2230
mp 2065 470 2231
intro 2232
gen 2233
mp 2064 470 2234
intro 2235
dne 2236
mp 37 470 2237
intro 2238
gen 2239
mp 301 470 2240
intro 2241
dne 2242
intro 2243
mp 309 470 470
intro 2245
intro 2246
mp 311 470 2247
intro 2248
dne 2249
mp 309 2244 2250
intro 2251
mp 214 470 470
intro 2253
intro 2254
mp 311 470 2255
intro 2256
dne 2257
mp 214 2252 2258
intro 2259
mp 312 2260 470
intro 2261
mp 302 470 470
intro 2263
intro 2264
mp 304 470 2265
intro 2266
dne 2267
mp 302 2262 2268
intro 2269
mp 297 470 470
intro 2271
intro 2272
mp 304 470 2273
intro 2274
dne 2275
mp 297 2270 2276
intro 2277
mp 305 2278 470
intro 2279
intro 2280
gen 2281
gen 2282
gen 2283
gen 2284
mp 318 2062 2285
intro 2286
s 2081
+ 2288 1
= 2289 2081
imp 2290 89
all 2291
imp 2292 89
spec 172 280 470
+ 2107 1
= 2295 2081
imp 2296 89
all 2297
imp 2298 89
= 2289 2107
imp 2300 89
all 2301
imp 2302 89
+ 1116 273
s 2304
+ 2305 1
* 782 17
+ 2307 127
= 2306 2308
imp 2309 89
all 2310
imp 2311 89
+ 2308 1
= 2313 5
imp 2314 89
all 2315
imp 2316 89
= 2306 5
imp 2318 89
all 2319
imp 2320 89
imp 2317 2321
imp 2312 2322
+ 1654 781
s 2324
+ 2325 1
= 2326 17
imp 2327 89
all 2328
imp 2329 89
= 2326 5
imp 2331 89
all 2332
imp 2333 89
imp 108 2334
imp 2330 2335
all 2336
s 280
spec 125 2338 470
spec 2337 283 2339
spec 2323 280 2340
+ 656 274
+ 2342 1
= 2343 2107
imp 2344 89
all 2345
imp 2346 89
= 2289 2342
imp 2348 89
all 2349
imp 2350 89
+ 1116 782
= 2306 2352
imp 2353 89
all 2354
imp 2355 89
+ 2352 1
= 2357 5
imp 2358 89
all 2359
imp 2360 89
imp 2361 2321
imp 2356 2362
+ 279 271
spec 2337 2364 2339
spec 2363 283 2365
+ 656 271
+ 2367 1
= 2368 2342
imp 2369 89
all 2370
imp 2371 89
= 2289 2367
imp 2373 89
all 2374
imp 2375 89
+ 1116 274
= 2306 2377
imp 2378 89
all 2379
imp 2380 89
+ 2377 1
= 2382 5
imp 2383 89
all 2384
imp 2385 89
imp 2386 2321
imp 2381 2387
+ 279 210
spec 2337 2389 2339
spec 2388 2364 2390
= 2338 2389
= 2288 1
imp 2393 2321
spec 110 2338 470
spec 2394 2389 2395
= 1 2367
addS 279 112
law 2398
refl 2389
law 2400
subst 2397 2389 2338 2399 2401
mp 2392 2396 2402
mp 2376 2391 2403
+ 656 1
= 2405 656
imp 2406 89
all 2407
imp 2408 89
+ 1116 1
= 2410 1116
imp 2411 89
all 2412
imp 2413 89
= 925 5
imp 2415 89
all 2416
imp 2417 89
+ 1116 5
= 2382 2419
imp 2420 89
all 2421
imp 2422 89
imp 2418 2423
imp 2414 2424
+ 1654 1
= 2426 1654
imp 2427 89
all 2428
imp 2429 89
+ 1654 17
+ 2431 1
+ 1654 5
= 2432 2433
imp 2434 89
all 2435
imp 2436 89
imp 108 2437
imp 2430 2438
all 2439
+ 1704 1
= 2441 112
imp 2442 89
all 2443
imp 2444 89
+ 1704 17
+ 2446 1
= 2447 135
imp 2448 89
all 2449
imp 2450 89
imp 108 2451
imp 2445 2452
all 2453
all 2454
spec 144 279 470
spec 2455 279 2456
spec 2440 210 2457
spec 2425 271 2458
spec 92 279 470
mp 2409 2459 2460
mp 278 2461 470
mp 2372 2404 2462
mp 2351 2366 2463
+ 2106 1
= 2465 2107
imp 2466 89
all 2467
imp 2468 89
= 2343 2106
imp 2470 89
all 2471
imp 2472 89
= 2357 2307
imp 2474 89
all 2475
imp 2476 89
+ 2307 1
= 2478 5
imp 2479 89
all 2480
imp 2481 89
imp 2482 2361
imp 2477 2483
+ 1654 393
+ 2485 1
= 2486 17
imp 2487 89
all 2488
imp 2489 89
= 2486 5
imp 2491 89
all 2492
imp 2493 89
imp 108 2494
imp 2490 2495
all 2496
spec 125 2364 470
spec 2497 282 2498
spec 2484 283 2499
* 274 159
+ 2501 1
= 2502 2106
imp 2503 89
all 2504
imp 2505 89
= 2343 2501
imp 2507 89
all 2508
imp 2509 89
* 782 210
= 2357 2511
imp 2512 89
all 2513
imp 2514 89
+ 2511 1
= 2516 5
imp 2517 89
all 2518
imp 2519 89
imp 2520 2361
imp 2515 2521
* 271 6
spec 2497 2523 2498
spec 2522 282 2524
= 2364 2523
= 2342 1
imp 2527 2361
spec 110 2364 470
spec 2528 2523 2529
= 1 2501
mulS 271 5
law 2532
refl 2523
law 2534
subst 2531 2523 2364 2533 2535
mp 2526 2530 2536
mp 2510 2525 2537
= 925 274
imp 2539 89
all 2540
imp 2541 89
= 1547 782
imp 2543 89
all 2544
imp 2545 89
= 438 5
imp 2547 89
all 2548
imp 2549 89
= 2516 2118
imp 2551 89
all 2552
imp 2553 89
imp 2550 2554
imp 2546 2555
= 2197 393
imp 2557 89
all 2558
imp 2559 89
* 393 17
+ 2561 1
= 2562 480
imp 2563 89
all 2564
imp 2565 89
imp 108 2566
imp 2560 2567
all 2568
+ 572 1
= 2570 112
imp 2571 89
all 2572
imp 2573 89
* 572 17
+ 2575 1
= 2576 148
imp 2577 89
all 2578
imp 2579 89
imp 108 2580
imp 2574 2581
all 2582
all 2583
spec 157 271 470
spec 2584 271 2585
spec 2569 6 2586
spec 2556 1 2587
spec 92 271 470
mp 2542 2588 2589
mp 195 2590 470
mp 2506 2538 2591
mp 2473 2500 2592
= 283 283
spec 2467 17 470
mp 2594 2595 2227
intro 2596
mp 2469 2593 2597
mp 2347 2464 2598
mp 2303 2341 2599
= 283 280
= 2107 1
imp 2602 2317
spec 110 283 470
spec 2603 280 2604
= 1 2081
refl 280
law 2607
subst 2606 280 273 470 2608
subst 2602 273 280 2609 470
mp 2601 2605 2610
mp 2299 2600 2611
mp 2293 2294 2612
intro 2613
imp 187 89
spec 269 1 470
spec 268 5 2616
mp 2615 2617 470
mp 195 2614 2618
intro 2619
dne 2620
intro 2621
intro 2622
intro 2623
gen 2624
gen 2625
gen 2626
gen 2627
gen 2628
gen 2629
mp 293 2287 2630
intro 2631
imp 2088 89
spec 198 1 470
spec 197 5 2634
imp 121 89
imp 2636 2093
spec 189 5 470
spec 2637 1 2638
mp 183 2639 470
mp 187 2635 2640
imp 1891 121
spec 110 5 470
spec 2642 1 2643
subst 2088 1 5 470 2220
mp 104 2644 2645
mp 108 470 2646
intro 2647
mp 2633 2641 2648
intro 2649
gen 2650
gen 2651
mp 270 2632 2652
intro 2653
imp 243 89
all 2655
= 1848 17
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 342 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
* 176 5
spec 227 2667 470
spec 2666 17 2668
imp 350 89
all 2670
imp 2671 89
spec 2670 1 470
imp 1855 350
* 159 273
s 2675
= 7 2676
imp 2677 89
all 2678
imp 2679 89
* 2676 1
+ 2681 5
= 2682 781
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 2680 2687
imp 2688 89
* 1 2676
+ 2690 5
= 781 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2680 2696
imp 2697 89
imp 2689 2698
all 2699
= 236 392
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 234 2705
imp 2706 89
= 392 245
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
imp 234 2712
imp 2713 89
imp 2707 2714
all 2715
all 2716
spec 256 112 470
spec 2717 17 2718
spec 2700 5 2719
spec 2674 1 2720
mp 243 2721 470
mp 252 2673 2722
intro 2723
mp 2672 470 2724
intro 2725
gen 2726
mp 2656 2669 2727
intro 2728
dne 2729
gen 2730
gen 2731
gen 2732
mp 263 2654 2733
intro 2734
mp 242 470 2019
intro 2736
dne 2737
mp 234 470 2738
mp 240 470 470
intro 2740
intro 2741
mp 242 470 2742
intro 2743
dne 2744
spec 333 1 470
= 1 2032
subst 2747 236 127 470 2043
subst 1576 236 245 2044 2748
mp 246 2746 2749
intro 2750
mp 335 470 2751
intro 2752
gen 2753
mp 239 2745 2754
intro 2755
dne 2756
mp 249 2739 2757
intro 2758
intro 2759
gen 2760
gen 2761
gen 2762
gen 2763
mp 257 2735 2764
intro 2765
= 216 159
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 214 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 226 2776
all 2777
= 7 159
imp 2779 89
all 2780
imp 2781 89
* 159 1
+ 2783 5
= 2784 0
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2782 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
ind 226
+ 58 0
= 2796 0
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 208 2801
imp 2802 89
spec 2792 0 470
spec 208 1 470
mp 208 470 2805
* 176 0
+ 2807 0
= 2808 0
spec 2798 0 470
* 6 0
+ 2811 0
= 2812 1
mul0 176
law 2814
add0 2807
law 2816
subst 2813 2807 0 2815 2817
mp 2809 2810 2818
intro 2819
mp 2800 2806 2820
intro 2821
mp 2803 2804 2822
intro 2823
mp 2794 2795 2824
= 7 271
imp 2826 89
all 2827
imp 2828 89
+ 282 5
= 2830 210
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
imp 2829 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
mp 220 470 470
intro 2841
intro 2842
mp 222 470 2843
intro 2844
dne 2845
= 7 274
imp 2847 89
all 2848
imp 2849 89
+ 2084 5
= 2851 271
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2850 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
= 6 210
imp 2862 89
+ 1348 1
= 2864 271
imp 2865 89
all 2866
imp 2867 89
+ 282 159
= 2869 210
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2868 2874
imp 2875 89
spec 2859 6 470
= 160 271
imp 2878 89
all 2879
imp 2880 89
= 159 1
imp 2882 89
= 391 5
imp 2884 89
all 2885
imp 2886 89
imp 2883 2887
imp 2550 2888
spec 198 6 470
spec 2889 210 2890
mp 2881 2891 470
mp 2863 2892 470
mp 2868 470 2893
+ 215 6
= 2895 159
spec 2871 1 470
+ 279 159
= 2898 1
s 216
s 2066
= 2901 176
refl 2900
law 2903
subst 2902 216 17 470 2904
addS 215 5
law 2906
subst 2899 2900 159 2905 2907
mp 2896 2897 2908
intro 2909
mp 2873 2894 2910
intro 2911
mp 2876 2877 2912
intro 2913
mp 2861 470 2914
intro 2915
= 204 271
imp 2917 89
all 2918
imp 2919 89
+ 282 0
= 2921 210
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2920 2926
imp 2927 89
spec 2859 0 470
spec 208 112 470
mp 2920 470 2930
* 210 176
+ 2932 0
= 2933 159
spec 2923 176 470
+ 2523 0
= 2936 1
+ 215 210
= 2364 1
+ 64 1
+ 64 159
= 2940 2941
= 1 271
= 1 159
refl 6
law 2945
subst 2944 6 210 470 2946
refl 210
law 2948
subst 2943 210 6 2947 2949
+ 58 6
refl 2951
law 2952
subst 2942 6 210 2950 2953
subst 2939 2895 159 2908 2954
mulS 210 1
law 2956
add0 2932
law 2958
subst 2937 2932 2938 2957 2959
subst 2937 2938 159 2955 2960
mp 2934 2935 2961
intro 2962
mp 2925 2931 2963
intro 2964
mp 2928 2929 2965
intro 2966
mp 2861 470 2967
intro 2968
mp 2863 2916 2969
intro 2970
dne 2971
mp 2861 470 2972
intro 2973
gen 2974
mp 219 2846 2975
intro 2976
dne 2977
intro 2978
mp 222 470 2255
intro 2980
dne 2981
mp 214 2979 2982
mp 2840 470 2983
intro 2984
gen 2985
mp 225 470 2986
intro 2987
dne 2988
intro 2989
gen 2990
mp 2778 2825 2991
gen 2992
mp 228 2766 2993
intro 2994
imp 97 208
spec 166 0 470
spec 2996 1 2997
spec 97 1 470
mp 97 2998 2999
gen 3000
mp 209 2995 3001
intro 3002
= 160 17
imp 3004 89
all 3005
imp 3006 89
spec 172 5 470
= 438 17
imp 3009 89
all 3010
imp 3011 89
imp 108 2550
imp 3012 3013
= 272 17
imp 3015 89
all 3016
imp 3017 89
= 272 5
imp 3019 89
all 3020
imp 3021 89
imp 108 3022
imp 3018 3023
all 3024
spec 125 6 470
spec 3025 1 3026
spec 3014 5 3027
imp 1891 89
imp 3029 2550
imp 121 3030
spec 198 5 470
spec 3031 1 3032
mp 108 3033 470
mp 191 3034 470
mp 195 3028 3035
mp 187 3036 470
mp 3007 3008 3037
intro 3038
dne 3039
intro 3040
intro 3041
gen 3042
gen 3043
mp 203 3003 3044
intro 3045
spec 181 1 470
mp 175 3047 470
= 272 112
imp 3049 89
all 3050
imp 3051 89
spec 3050 1 470
+ 271 5
= 3054 1
= 1 112
= 1 133
refl 135
law 3058
subst 3057 135 17 470 3059
refl 17
law 3061
subst 3056 17 135 3060 3062
= 3054 128
subst 2089 5 176 470 2217
+ 51 2069
+ 112 176
+ 127 6
= 1 3068
= 3068 1
+ 112 204
+ 51 5
+ 127 3072
= 3073 1
+ 51 113
+ 127 5
+ 51 3076
= 3077 204
= 128 2068
spec 15 112 470
spec 3079 1 3080
refl 3075
law 3082
subst 3078 113 2069 3081 3083
+ 127 204
+ 51 128
= 3085 3086
+ 273 8
+ 273 1
+ 5 3089
= 3088 3090
all 3091
spec 34 112 470
spec 3092 51 3093
spec 3087 1 3094
subst 3074 3075 3066 3084 3095
= 3068 128
= 6 1
+ 1 51
spec 15 1 470
spec 14 51 3100
+ 5 51
= 1 3102
= 3102 1
+ 1 0
s 3105
+ 5 0
s 3107
= 3108 176
add0 1
law 3110
refl 3106
law 3112
subst 3109 3105 1 3111 3113
addS 1 0
law 3115
subst 3104 3106 176 3114 3116
refl 3099
law 3118
subst 3103 3099 176 3117 3119
subst 3098 3099 204 3101 3120
refl 3067
law 3122
subst 3097 176 204 3121 3123
subst 3070 3071 3066 3096 3124
subst 3069 3067 3066 3125 3123
+ 51 112
+ 3127 1
+ 51 127
+ 3129 5
= 3130 1
+ 3129 1
= 3132 3086
+ 3072 1
+ 51 8
= 3134 3135
all 3136
spec 23 51 470
spec 3137 112 3138
spec 3133 1 3139
subst 3131 3075 3066 3084 3140
= 3054 13
= 271 1
+ 112 51
spec 3079 51 3080
+ 127 51
= 1 3146
= 3146 1
+ 112 0
s 3149
+ 127 0
s 3151
= 3152 176
add0 112
law 3154
refl 3150
law 3156
subst 3153 3149 112 3155 3157
addS 112 0
law 3159
subst 3148 3150 210 3158 3160
refl 3144
law 3162
subst 3147 3144 210 3161 3163
subst 3143 3144 3127 3145 3164
refl 438
law 3166
subst 3142 210 3127 3165 3167
subst 3055 3128 3066 3141 3168
subst 3055 3066 3067 3126 3169
subst 3064 176 5 3065 3170
subst 3055 135 17 3063 3171
mp 3009 3053 3172
intro 3173
mp 3052 470 3174
intro 3175
gen 3176
mp 179 3048 3177
intro 3178
dne 3179
mp 3012 470 3180
intro 3181
= 112 1
= 112 113
subst 2088 1 0 470 2220
= 1 3149
+ 17 0
add0 17
law 3188
refl 3187
law 3190
subst 3186 3187 17 3189 3191
subst 3184 0 1 3185 3192
subst 3183 25 5 470 3193
mp 37 470 3194
intro 3195
dne 3196
mp 3012 470 3197
intro 3198
mp 175 3182 3199
intro 3200
dne 3201
mp 3012 470 3202
intro 3203
gen 3204
mp 107 470 3205
intro 3206
dne 3207
intro 3208
intro 3209
gen 3210
gen 3211
mp 199 3046 3212
intro 3213
imp 195 89
= 8 159
imp 3216 89
all 3217
imp 3218 89
imp 3215 3219
all 3220
imp 189 3221
all 3222
imp 97 89
= 8 0
imp 3225 89
all 3226
imp 3227 89
imp 3224 3228
all 3229
ind 189
mp 97 470 2999
intro 3232
dne 3233
intro 3234
gen 3235
mp 3230 3231 3236
= 25 210
imp 3238 89
all 3239
imp 3240 89
= 8 271
imp 3242 89
all 3243
imp 3244 89
spec 166 1 470
spec 165 17 3246
= 128 5
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
= 8 127
imp 3253 89
all 3254
imp 3255 89
imp 3252 3256
spec 3257 1 470
= 272 6
imp 3259 89
all 3260
imp 3261 89
imp 3251 3262
spec 166 17 470
spec 3263 1 3264
mp 121 3265 470
subst 3022 176 5 3065 3266
mp 3012 470 3267
intro 3268
mp 2636 3258 3269
mp 2093 3247 3270
subst 3245 176 5 3065 3271
mp 3241 470 3272
intro 3273
gen 3274
mp 179 3048 3275
intro 3276
dne 3277
mp 3219 470 3278
intro 3279
= 8 210
imp 3281 89
all 3282
imp 3283 89
spec 97 6 470
subst 3284 0 1 3185 3285
mp 3219 470 3286
intro 3287
mp 175 3280 3288
intro 3289
dne 3290
intro 3291
gen 3292
intro 3293
gen 3294
mp 3223 3237 3295
mp 190 3214 3296
intro 3297
= 176 0
imp 3299 89
= 6 176
imp 3301 89
all 3302
imp 3303 89
imp 3300 3304
imp 181 3305
all 3306
= 0 0
imp 3308 89
= 0 176
imp 3310 89
all 3311
imp 3312 89
imp 3309 3313
ind 181
refl 0
law 3316
mp 3308 470 3317
intro 3318
dne 3319
intro 3320
mp 3314 3315 3321
= 176 176
spec 3302 1 470
refl 176
law 3325
mp 3323 3324 3326
intro 3327
intro 3328
intro 3329
gen 3330
mp 3307 3322 3331
mp 182 3298 3332
intro 3333
nz 1
law 3335
+ 5 176
= 3337 3107
+ 1 6
= 3339 3105
= 6 0
imp 3340 3341
+ 1 159
= 3343 13
= 159 5
imp 3344 3345
all 3346
spec 46 176 470
spec 3347 0 3348
spec 3342 5 3349
+ 17 6
= 3351 1
+ 159 5
= 3353 1
= 1 3187
add0 5
law 3356
refl 3107
law 3358
subst 3355 3107 5 3357 3359
subst 3354 5 3107 3360 470
+ 51 13
= 1 3353
+ 51 17
+ 3364 5
= 3365 1
+ 51 18
= 3367 204
= 25 42
spec 15 5 470
spec 3369 1 3370
refl 3135
law 3372
subst 3368 8 13 3371 3373
+ 3364 1
+ 51 25
= 3375 3376
spec 3137 5 3138
spec 3377 1 3378
subst 3366 3135 3362 3374 3379
= 3353 13
spec 3369 51 3370
+ 17 51
= 1 3383
= 3383 1
s 3187
= 3386 176
refl 3108
law 3388
subst 3387 3107 5 3357 3389
addS 5 0
law 3391
subst 3385 3108 6 3390 3392
refl 3102
law 3394
subst 3384 3102 6 3393 3395
subst 2882 3102 3072 3382 3396
refl 7
law 3398
subst 3381 6 3072 3397 3399
subst 3354 3134 3362 3380 3400
subst 3363 7 3362 3401 3399
+ 5 204
+ 17 3072
= 3404 1
+ 17 204
= 3406 3376
+ 112 8
+ 5 113
= 3408 3409
all 3410
spec 34 5 470
spec 3411 51 3412
spec 3407 1 3413
subst 3405 3135 3362 3374 3414
= 3351 25
refl 3337
law 3417
subst 3416 176 204 3121 3418
subst 3352 3403 3362 3415 3419
subst 3352 3362 7 3402 3420
subst 3352 7 3107 3361 3421
mp 3338 3350 3422
mp 3299 3336 3423
mp 89 470 3424
intro 3425
gen 3426
mp 170 470 3427
intro 3428
dne 3429
intro 3430
gen 3431
mp 173 3334 3432
intro 3433
= 438 159
imp 3435 89
all 3436
imp 3437 89
spec 3436 1 470
+ 210 5
= 3440 176
= 1 135
refl 25
law 3443
subst 3442 25 5 470 3444
subst 2089 5 25 3445 2217
= 3440 1
+ 51 42
s 25
= 1 1182
= 1182 1
+ 42 51
+ 5 112
+ 3453 51
= 3454 1
+ 1 3364
= 3403 3135
spec 34 1 470
spec 33 51 3458
spec 3457 17 3459
+ 1 3383
+ 5 3144
= 3462 8
= 113 2069
spec 15 17 470
spec 3464 51 3465
refl 3461
law 3467
subst 3463 3383 3364 3466 3468
+ 3453 1
= 3470 3409
spec 23 1 470
spec 22 17 3472
spec 3471 51 3473
subst 3455 3461 3456 3469 3474
subst 3455 3456 3448 3460 3475
s 42
= 1 3454
+ 42 0
s 3479
+ 3453 0
s 3481
= 3482 176
add0 42
law 3484
refl 3480
law 3486
subst 3483 3479 42 3485 3487
addS 42 0
law 3489
subst 3455 3480 3477 3488 3490
refl 3452
law 3492
subst 3478 3452 3477 3491 3493
= 1182 176
spec 3464 1 3465
refl 3449
law 3497
subst 3495 25 42 3496 3498
subst 3451 3477 3452 3494 3499
subst 3451 3452 3448 3476 3500
subst 3450 3449 3448 3501 3498
+ 3127 5
= 3503 1
+ 51 135
= 3505 204
refl 3376
law 3507
subst 3506 25 42 3496 3508
= 3128 3075
spec 3137 17 3138
spec 3510 1 3511
subst 3504 3376 3448 3509 3512
= 3440 13
= 210 1
= 1 3144
= 3144 1
= 3150 176
refl 3386
law 3519
subst 3518 3187 17 3189 3520
addS 17 0
law 3522
subst 3517 3386 159 3521 3523
refl 3383
law 3525
subst 3516 3383 159 3524 3526
subst 3515 3383 3364 3466 3527
refl 160
law 3529
subst 3514 159 3364 3528 3530
subst 3447 3375 3448 3513 3531
subst 3447 3448 3449 3502 3532
subst 3441 25 5 3446 3533
mp 161 3439 3534
intro 3535
mp 3438 470 3536
intro 3537
gen 3538
mp 107 470 3539
intro 3540
dne 3541
intro 3542
gen 3543
gen 3544
mp 167 3434 3545
intro 3546
* 273 112
+ 3548 1
= 3549 146
imp 3550 89
all 3551
imp 3552 89
* 781 127
+ 3554 1
= 3555 3548
imp 3556 89
all 3557
imp 3558 89
* 5 112
* 127 1
+ 3560 3561
+ 3548 3562
= 3563 146
spec 3557 3562 470
* 17 127
+ 3566 64
+ 3554 3567
* 1 112
= 3568 3569
+ 273 5
+ 781 17
= 1 3572
refl 3571
law 3574
subst 3573 3571 127 470 3575
subst 2034 127 3571 3576 2036
* 3572 5
+ 3566 3578
+ 3554 3579
* 3572 1
= 3580 3581
= 1 3076
refl 113
law 3584
subst 3583 113 17 470 3585
subst 3056 17 113 3586 3062
= 3580 1
* 1 273
* 112 273
+ 3560 3590
+ 3589 3591
+ 64 3592
* 3571 113
* 3572 3076
= 1 3595
= 3595 1
+ 5 273
* 3598 2069
+ 17 781
+ 5 127
* 3600 3601
= 3602 1
+ 64 3560
+ 3589 3590
+ 3604 3605
* 5 17
+ 3607 3566
* 5 781
* 127 781
+ 3609 3610
+ 3608 3611
= 3612 1
+ 3560 3605
+ 64 3614
+ 3566 3611
+ 3607 3616
+ 3607 1
= 3617 3618
+ 3609 1
+ 3566 3620
+ 3566 1
+ 3609 3622
= 3621 3623
+ 3590 8
+ 3590 1
+ 5 3626
= 3625 3627
all 3628
spec 34 3560 470
spec 3629 3589 3630
spec 3624 3590 3631
refl 3615
law 3633
subst 3619 3614 3592 3632 3634
+ 3608 1
+ 3607 3622
= 3636 3637
* 17 112
+ 3639 5
+ 3640 1
+ 3639 8
= 3641 3642
all 3643
spec 23 64 470
spec 3644 3560 3645
spec 3638 3605 3646
subst 3613 3615 3593 3635 3647
* 5 2069
* 273 2069
+ 3649 3650
* 17 3601
* 781 3601
+ 3652 3653
= 3654 1
+ 3604 3650
+ 3608 3653
= 3657 3636
= 3653 1
* 273 1
+ 3660 3548
* 781 5
+ 3662 3554
= 3663 1
+ 3589 3548
+ 3609 3554
= 3666 3620
* 781 1
* 1 781
= 3668 3669
spec 66 273 470
spec 3670 112 3671
refl 3665
law 3673
subst 3667 3548 3590 3672 3674
+ 1 3554
= 3663 3676
spec 3670 1 3671
refl 3661
law 3679
subst 3677 3660 3589 3678 3680
subst 3664 3665 3605 3675 3681
* 781 8
+ 3662 3668
= 3683 3684
* 392 8
* 392 5
* 392 1
+ 3687 3688
= 3686 3689
all 3690
spec 74 273 470
spec 3691 1 3692
spec 3685 112 3693
subst 3659 3661 3605 3682 3694
refl 3656
law 3696
subst 3658 3650 3605 3695 3697
+ 1 3653
= 3654 3699
= 3652 1
+ 59 3560
+ 69 3566
+ 1 3566
= 3703 3704
* 1 17
= 70 3706
spec 66 5 470
spec 3707 1 3708
refl 3702
law 3710
subst 3705 59 64 3709 3711
* 112 8
* 112 1
+ 148 3714
= 3713 3715
all 3716
spec 74 5 470
spec 3717 1 3718
spec 72 112 3719
subst 3701 3702 3604 3712 3720
refl 3651
law 3722
subst 3700 3649 3604 3721 3723
subst 3655 3656 3606 3698 3724
* 3600 1
+ 70 3668
= 3726 3727
* 135 1
+ 3714 59
= 3729 3730
all 3731
spec 80 5 470
spec 3732 273 3733
spec 3728 2069 3734
subst 3603 3651 3606 3725 3735
subst 3603 3606 3593 3648 3736
* 3598 113
* 3600 3076
= 3739 3726
refl 3738
law 3741
subst 3740 113 2069 3081 3742
* 1 3076
= 3595 3744
+ 781 1
+ 1 781
= 3746 3747
spec 15 273 470
spec 3748 5 3749
refl 3594
law 3751
subst 3745 3571 3598 3750 3752
subst 3597 3738 3599 3743 3753
subst 3597 3599 3593 3737 3754
subst 3596 3594 3593 3755 3752
+ 3589 3560
+ 64 3757
+ 3590 3758
+ 3609 3566
+ 3607 3760
+ 3610 3761
= 3762 1
+ 3590 3757
+ 64 3764
+ 3610 3760
+ 3607 3766
= 3767 3618
= 3766 1
+ 3590 3560
+ 3589 3770
+ 3610 3566
+ 3609 3772
= 3773 3620
+ 3610 1
+ 1 3610
= 3775 3776
spec 15 3590 470
spec 3777 3560 3778
refl 3771
law 3780
subst 3774 3770 3591 3779 3781
+ 3610 3620
+ 3609 3775
= 3783 3784
* 273 392
+ 3786 8
+ 3786 1
+ 5 3788
= 3787 3789
all 3790
spec 34 3590 470
spec 3791 3589 3792
spec 3785 3560 3793
subst 3769 3771 3592 3782 3794
refl 3765
law 3796
subst 3768 3764 3592 3795 3797
+ 3610 3618
+ 3607 3775
= 3799 3800
spec 3791 64 3792
spec 3801 3757 3802
subst 3763 3765 3593 3798 3803
* 3571 1
+ 3560 3805
+ 3590 3806
+ 3610 3579
= 3808 3775
= 3579 1
+ 64 3589
+ 3560 3811
+ 3607 3609
+ 3566 3813
= 3814 1
+ 3560 3589
+ 64 3816
+ 3566 3609
+ 3607 3818
= 3819 3618
= 3622 3704
spec 15 3560 470
spec 3821 3589 3822
refl 3817
law 3824
subst 3820 3816 3757 3823 3825
+ 3566 3618
= 3827 3637
spec 3629 64 3630
spec 3828 3589 3829
subst 3815 3817 3758 3826 3830
= 3579 3622
= 3578 1
* 3598 1
* 3600 5
= 3835 1
+ 59 3660
+ 69 3662
= 3838 1
+ 64 3660
+ 3607 3662
= 3841 3618
refl 3840
law 3843
subst 3842 3660 3589 3678 3844
+ 1 3662
= 3838 3846
refl 3837
law 3848
subst 3847 59 64 3709 3849
subst 3839 3840 3811 3845 3850
spec 3728 1 3734
subst 3836 3837 3811 3851 3852
= 3578 64
refl 3805
law 3855
subst 3854 3571 3598 3750 3856
subst 3833 3834 3811 3853 3857
refl 3806
law 3859
subst 3832 3805 3811 3858 3860
subst 3810 3812 3758 3831 3861
refl 3807
law 3863
subst 3809 3806 3758 3862 3864
+ 1 3579
= 3580 3866
+ 3548 3806
refl 3868
law 3869
subst 3867 3548 3590 3672 3870
subst 3588 3807 3759 3865 3871
subst 3588 3759 3593 3804 3872
subst 3588 3593 3594 3756 3873
subst 3582 113 17 3587 3874
subst 3570 3571 127 3577 3875
mp 3564 3565 3876
intro 3877
mp 3559 470 3878
intro 3879
gen 3880
mp 116 470 3881
intro 3882
dne 3883
mp 3553 470 3884
intro 3885
gen 3886
mp 131 470 3887
intro 3888
dne 3889
intro 3890
intro 3891
gen 3892
gen 3893
gen 3894
gen 3895
mp 158 3547 3896
intro 3897
+ 273 112
+ 3899 1
= 3900 133
imp 3901 89
all 3902
imp 3903 89
+ 781 127
+ 3905 1
= 3906 3899
imp 3907 89
all 3908
imp 3909 89
+ 3899 8
= 3911 133
spec 3908 8 470
+ 3905 18
= 3914 2069
+ 3572 1
= 3914 3916
= 3914 1
+ 112 273
+ 5 3919
+ 1 3920
+ 3571 113
+ 3572 3076
= 1 3923
= 3923 1
+ 3598 2069
+ 3600 3601
= 3927 1
+ 1 3919
+ 5 3929
spec 3411 1 3412
spec 32 3919 3931
+ 273 2069
+ 5 3933
+ 781 3601
+ 17 3935
= 3936 25
= 3935 1
+ 1 3899
+ 5 3905
= 3940 8
spec 3748 112 3749
refl 3939
law 3943
subst 3941 3899 3919 3942 3944
+ 781 8
+ 5 3746
= 3946 3947
+ 392 8
+ 392 1
+ 5 3950
= 3949 3951
all 3952
spec 34 273 470
spec 3953 1 3954
spec 3948 112 3955
subst 3938 3939 3929 3945 3956
refl 3934
law 3958
subst 3937 3933 3929 3957 3959
+ 3600 1
+ 17 3746
= 3961 3962
+ 135 1
= 3964 3408
all 3965
spec 23 5 470
spec 3966 273 3967
spec 3963 2069 3968
subst 3928 3934 3930 3960 3969
subst 3928 3930 3921 3932 3970
+ 3598 113
+ 3600 3076
= 3973 3961
refl 3972
law 3975
subst 3974 113 2069 3081 3976
+ 1 3076
= 3923 3978
refl 3922
law 3980
subst 3979 3571 3598 3750 3981
subst 3925 3972 3926 3977 3982
subst 3925 3926 3921 3971 3983
subst 3924 3922 3921 3984 3981
+ 3919 13
+ 127 781
+ 5 17
+ 3987 3988
= 3989 1
+ 1 3598
+ 112 3991
+ 5 3600
+ 127 3993
= 3994 1
+ 112 3598
+ 1 3996
+ 127 3600
+ 5 3998
= 3999 8
+ 127 25
+ 17 128
= 4001 4002
spec 3092 5 3093
spec 4003 273 4004
refl 3997
law 4006
subst 4000 3996 3920 4005 4007
+ 127 8
+ 5 128
= 4009 4010
spec 3092 1 3093
spec 4011 3598 4012
subst 3995 3997 3921 4008 4013
+ 273 13
+ 112 4015
+ 781 3988
+ 127 4017
= 4018 128
= 4017 1
+ 1 3571
+ 5 3572
= 4022 8
refl 4021
law 4024
subst 4023 3571 3598 3750 4025
spec 3948 5 3955
subst 4020 4021 3991 4026 4027
refl 4016
law 4029
subst 4019 4015 3991 4028 4030
+ 3987 1
+ 127 3746
= 4032 4033
+ 3571 1
= 4035 3088
all 4036
spec 23 112 470
spec 4037 273 4038
spec 4034 13 4039
subst 3990 4016 3992 4031 4040
subst 3990 3992 3921 4014 4041
+ 3919 8
+ 3987 18
= 4044 4032
refl 4043
law 4046
subst 4045 8 13 3371 4047
+ 1 18
= 3914 4049
refl 3911
law 4051
subst 4050 3899 3919 3942 4052
subst 3918 4043 3986 4048 4053
subst 3918 3986 3921 4042 4054
subst 3918 3921 3922 3985 4055
subst 3917 113 17 3587 4056
subst 3915 3571 127 3577 4057
mp 3912 3913 4058
intro 4059
mp 3910 470 4060
intro 4061
gen 4062
mp 116 470 4063
intro 4064
dne 4065
mp 3904 470 4066
intro 4067
gen 4068
mp 131 470 4069
intro 4070
dne 4071
intro 4072
intro 4073
gen 4074
gen 4075
gen 4076
gen 4077
mp 145 3898 4078
intro 4079
= 128 17
imp 4081 89
all 4082
imp 4083 89
= 3089 112
imp 4085 89
all 4086
imp 4087 89
= 4009 17
spec 4086 8 470
+ 273 18
= 4091 1
= 4091 13
= 1 127
+ 273 17
= 1 4095
refl 3076
law 4097
subst 4096 3076 112 470 4098
refl 112
law 4100
subst 4094 112 3076 4099 4101
+ 1 3601
+ 3076 1
+ 4095 5
= 1 4105
= 4105 1
+ 3601 1
+ 17 273
+ 4109 5
= 4110 1
+ 5 2068
spec 32 127 3931
+ 17 3571
= 4114 25
= 3089 2073
spec 15 127 470
spec 4116 1 4117
refl 4010
law 4119
subst 4115 128 2068 4118 4120
+ 4109 1
+ 17 3089
= 4122 4123
spec 3966 127 3967
spec 4124 1 4125
subst 4111 4010 4112 4121 4126
subst 4111 4112 4103 4113 4127
= 4105 13
spec 4116 5 4117
refl 4104
law 4131
subst 4129 3076 3601 4130 4132
subst 4107 4108 4103 4128 4133
subst 4106 4104 4103 4134 4132
+ 127 13
+ 273 3988
= 4137 1
+ 5 4095
= 4139 8
refl 3978
law 4141
subst 4140 3076 3601 4130 4142
all 3948
spec 34 127 470
spec 4144 1 4145
spec 3091 5 4146
subst 4138 3978 4103 4143 4147
= 4091 3089
refl 4009
law 4150
subst 4149 8 13 3371 4151
subst 4092 4136 4103 4148 4152
subst 4092 4103 4104 4135 4153
subst 4093 3076 112 4102 4154
subst 4092 113 17 3587 4155
mp 4089 4090 4156
intro 4157
mp 4088 470 4158
intro 4159
gen 4160
mp 116 470 4161
intro 4162
dne 4163
mp 4084 470 4164
intro 4165
gen 4166
mp 116 470 4167
intro 4168
dne 4169
intro 4170
intro 4171
gen 4172
gen 4173
gen 4174
mp 126 4080 4175
intro 4176
= 3107 1
spec 106 0 470
= 3187 1
subst 4180 5 1 470 3357
mp 4178 4179 4181
intro 4182
intro 4183
gen 4184
gen 4185
mp 111 4177 4186
intro 4187
= 3099 176
spec 100 51 470
= 1 6
subst 4191 176 204 3121 3326
subst 3104 204 176 4192 3101
mp 4189 4190 4193
intro 4194
gen 4195
mp 103 4188 4196
intro 4197
spec 95 1 470
spec 3 1 470
mp 3 4199 4200
intro 4201
gen 4202
mp 98 4198 4203
intro 4204
= 3105 1
spec 90 0 470
mp 4206 4207 3111
intro 4208
gen 4209
mp 93 4205 4210
intro 4211
* 69 176
* 5 176
* 17 4214
= 4213 4215
imp 84 4216
all 4217
* 59 0
* 1 0
* 5 4220
= 4219 4221
ind 84
* 69 0
= 4224 1
= 0 1
* 5 0
* 17 0
= 4228 70
= 1 4227
mul0 1
law 4231
refl 4220
law 4233
subst 4230 4220 0 4232 4234
refl 4227
law 4236
subst 4229 0 4220 4235 4237
= 1 4228
mul0 5
law 4240
subst 4239 4227 0 4241 4237
subst 4226 4227 4221 4238 4242
mul0 59
law 4244
subst 4225 0 4221 4243 4245
mp 4222 4223 4246
* 112 17
* 4248 6
= 4249 1
+ 82 69
* 4248 5
+ 4252 4248
= 4253 1
+ 83 69
* 112 69
+ 4256 4248
= 4257 1
+ 59 5
* 17 4259
+ 69 17
* 112 4261
= 4262 3714
* 17 6
= 1 4264
mulS 5 1
law 4266
refl 4214
law 4268
subst 4265 4214 4259 4267 4269
refl 4260
law 4271
subst 4263 4259 4214 4270 4272
= 1 4262
+ 69 1
* 112 4275
+ 4256 3714
= 4276 4277
* 127 8
* 127 5
+ 4280 3561
= 4279 4281
all 4282
spec 74 17 470
spec 4283 59 4284
spec 4278 5 4285
subst 4274 4260 4255 4286 4272
subst 4258 4260 4215 4273 4287
+ 1 4248
= 4253 4289
refl 4251
law 4291
subst 4290 82 83 470 4292
subst 4254 4255 4215 4288 4293
mulS 69 1
law 4295
subst 4250 4251 4215 4294 4296
intro 4297
gen 4298
mp 4218 4247 4299
gen 4300
gen 4301
mp 87 4212 4302
intro 4303
+ 112 17
* 4305 5
= 4306 1
* 1 18
* 5 4305
= 4309 1
+ 3706 64
+ 3560 3607
= 4312 1
+ 70 64
+ 148 3607
+ 148 1
= 4315 4316
spec 66 1 470
spec 65 5 4318
refl 4314
law 4320
subst 4317 64 59 4319 4321
+ 1 3607
= 4312 4323
spec 65 17 4318
refl 4311
law 4326
subst 4324 3706 70 4325 4327
subst 4313 4314 77 4322 4328
* 5 113
+ 3560 59
= 4330 4331
spec 74 1 470
spec 73 17 4333
spec 4332 5 4334
subst 4310 4311 77 4329 4335
* 4305 1
* 1 4305
= 4337 4338
spec 66 18 470
spec 4339 1 4340
subst 4307 4308 77 4336 4341
gen 4342
gen 4343
gen 4344
mp 81 4304 4345
intro 4346
* 17 3337
* 17 176
+ 69 4349
= 4348 4350
imp 72 4351
all 4352
* 5 3105
+ 59 4227
= 4354 4355
ind 72
* 17 3107
= 4358 1
= 69 1
+ 59 0
+ 69 0
= 4362 4275
refl 4361
law 4364
subst 4363 0 4227 4242 4365
= 1 4362
add0 59
law 4368
subst 4367 4361 59 4369 4365
subst 4360 4361 4355 4366 4370
= 4358 70
refl 4354
law 4373
subst 4372 3105 1 3111 4374
subst 4359 59 4355 4371 4375
mp 4356 4357 4376
* 112 3351
= 4378 1
* 17 9
* 112 414
= 4381 1
+ 68 17
* 112 18
+ 4384 112
= 4385 1
+ 71 17
+ 4248 148
+ 4388 112
= 4389 1
+ 70 17
+ 69 4391
+ 148 112
+ 4248 4393
+ 4248 1
= 4394 4395
* 112 6
= 1 4397
mulS 17 1
law 4399
refl 4349
law 4401
subst 4398 4349 4391 4400 4402
refl 4392
law 4404
subst 4396 4391 4349 4403 4405
+ 4388 1
+ 4248 4316
= 4407 4408
* 127 112
+ 4410 5
+ 4411 1
+ 4410 8
= 4412 4413
all 4414
spec 23 69 470
spec 4415 70 4416
spec 4409 17 4417
subst 4390 4392 4350 4406 4418
= 4385 2069
refl 4383
law 4421
subst 4420 68 71 470 4422
subst 4386 4387 4350 4419 4423
mulS 17 8
law 4425
subst 4382 4383 4350 4424 4426
= 4378 3714
addS 5 1
law 4429
refl 4348
law 4431
subst 4428 3337 9 4430 4432
subst 4379 4380 4350 4427 4433
intro 4434
gen 4435
mp 4353 4377 4436
gen 4437
gen 4438
mp 75 4347 4439
intro 4440
= 4214 2667
imp 65 4442
all 4443
= 4220 48
ind 65
= 4227 1
* 0 5
= 1 4448
spec 49 1 470
refl 48
law 4451
subst 4449 48 0 4450 4452
subst 4447 0 48 4453 4232
mp 4445 4446 4454
= 4264 1
= 4261 1
+ 64 5
* 6 17
= 1 4459
spec 62 1 470
spec 61 5 4461
refl 2667
law 4463
subst 4460 2667 4458 4462 4464
= 4261 42
refl 4259
law 4467
subst 4466 59 64 470 4468
subst 4457 4458 2667 4465 4469
subst 4456 4259 2667 4470 4267
intro 4471
gen 4472
mp 4444 4455 4473
gen 4474
mp 67 4441 4475
intro 4476
* 6 176
+ 4214 176
= 4478 4479
imp 61 4480
all 4481
+ 4220 0
= 2807 4483
ind 61
= 2811 1
+ 4227 0
= 1 4487
add0 4220
law 4489
refl 4483
law 4491
subst 4488 4483 4220 4490 4492
subst 4226 4220 4483 4493 4235
subst 4486 0 4483 4494 2815
mp 4484 4485 4495
* 159 6
= 4497 1
* 159 5
+ 4499 159
= 4500 1
+ 60 6
+ 69 5
+ 4503 159
= 4504 1
+ 60 5
s 4506
+ 4503 17
s 4508
= 4509 1
+ 4259 1
s 4511
+ 4261 5
s 4513
= 4514 1
+ 4259 176
+ 4261 6
= 4517 3339
refl 4516
law 4519
subst 4518 4259 4214 4270 4520
= 1 4517
addS 4259 1
law 4523
subst 4522 4516 4512 4524 4520
subst 4515 4516 4479 4521 4525
= 4509 176
+ 4503 1
+ 4275 5
= 4528 4529
+ 4248 5
+ 4531 1
+ 4395 5
= 4532 4533
all 4534
spec 29 59 470
spec 4535 1 4536
spec 4530 5 4537
refl 4507
law 4539
subst 4527 4506 4511 4538 4540
subst 4510 4512 4479 4526 4541
addS 60 5
law 4543
subst 4505 4507 4479 4542 4544
= 4500 3343
subst 4546 58 60 470 2953
subst 4501 4502 4479 4545 4547
mulS 6 1
law 4549
subst 4498 2951 4479 4548 4550
intro 4551
gen 4552
mp 4482 4496 4553
gen 4554
mp 63 4477 4555
intro 4556
* 51 176
= 4558 176
imp 56 4559
all 4560
* 51 0
= 4562 0
ind 56
mul0 51
law 4565
mp 4563 4564 4566
* 51 6
= 4568 1
+ 55 51
+ 358 51
= 4571 1
+ 55 0
s 4573
+ 358 0
s 4575
= 4576 1
s 55
= 359 176
refl 4578
law 4580
subst 4579 55 1 470 4581
= 4576 176
add0 55
law 4584
refl 4574
law 4586
subst 4583 4573 55 4585 4587
subst 4577 4578 176 4582 4588
addS 55 0
law 4590
subst 4572 4574 176 4589 4591
mulS 51 1
law 4593
subst 4569 4570 176 4592 4594
intro 4595
gen 4596
mp 4561 4567 4597
mp 57 4557 4598
intro 4599
* 5 51
= 4601 1
+ 4220 1
+ 4227 5
= 4604 1
= 4604 13
refl 4603
law 4607
subst 4606 4220 0 4232 4608
subst 4605 2 1 4200 4609
mulS 1 0
law 4611
subst 4602 4603 1 4610 4612
gen 4613
mp 54 4600 4614
intro 4615
* 0 176
= 4617 0
imp 49 4618
all 4619
* 0 0
= 4621 0
ind 49
mul0 0
law 4624
mp 4622 4623 4625
* 0 6
= 4627 1
+ 48 0
+ 4448 0
= 4630 1
add0 48
law 4632
subst 4631 48 0 470 4633
mulS 0 1
law 4635
subst 4628 4629 0 4634 4636
intro 4637
gen 4638
mp 4620 4626 4639
mp 50 4616 4640
intro 4641
= 113 25
imp 4643 2065
= 128 8
= 127 5
imp 4645 4646
all 4647
spec 40 17 470
spec 4648 5 4649
spec 4644 1 4650
= 135 1
= 3453 1
spec 14 5 3100
subst 4653 13 8 4654 470
subst 4652 42 8 4655 3496
mp 36 4651 4656
intro 4657
gen 4658
gen 4659
gen 4660
mp 47 4642 4661
intro 4662
+ 17 176
= 4664 3337
imp 4665 37
imp 38 4666
all 4667
= 3107 3105
imp 4669 104
ind 38
subst 4180 3105 1 3111 470
subst 1891 3107 1 4672 3360
intro 4673
mp 4670 4671 4674
= 3449 9
inj 25 8
law 4677
+ 112 6
= 4679 1
subst 4680 3337 9 4430 470
= 1 4679
addS 17 1
law 4683
refl 4664
law 4685
subst 4682 4664 3449 4684 4686
subst 3451 4664 9 4681 4687
mp 4676 4678 4688
mp 36 470 4689
intro 4690
intro 4691
gen 4692
mp 4668 4675 4693
gen 4694
gen 4695
mp 41 4663 4696
intro 4697
+ 112 18
= 4699 1
+ 4305 5
= 4701 1
+ 3988 1
+ 17 112
+ 4704 1
+ 17 113
= 4705 4706
spec 3966 17 3967
spec 4707 1 4708
= 4701 13
spec 3464 5 3465
refl 19
law 4712
subst 4710 18 3988 4711 4713
subst 4702 4703 31 4709 4714
= 1 4701
+ 4305 1
+ 112 25
= 4717 4718
= 4104 4009
all 4720
spec 23 17 470
spec 4721 5 4722
spec 4719 1 4723
subst 4716 19 20 4724 4713
subst 4700 19 31 4715 4725
gen 4726
gen 4727
gen 4728
mp 35 4698 4729
intro 4730
+ 17 13
+ 135 17
= 1 4733
spec 4721 1 4722
spec 3965 5 4735
refl 26
law 4737
subst 4734 26 4732 4736 4738
= 4699 113
refl 20
law 4741
subst 4740 8 13 3371 4742
subst 4700 4732 26 4739 4743
subst 4702 20 26 4744 4724
gen 4745
gen 4746
gen 4747
mp 30 4731 4748
intro 4749
+ 18 176
+ 17 3337
= 4751 4752
imp 21 4753
all 4754
+ 8 0
+ 5 3105
= 4756 4757
ind 21
+ 18 0
= 4760 1
= 18 25
= 1 3107
refl 3105
law 4764
subst 4763 3105 1 3111 4765
refl 8
law 4767
subst 4762 1 3105 4766 4768
add0 8
law 4770
subst 4761 8 4757 4769 4771
mp 4758 4759 4772
+ 4305 6
= 4774 1
s 19
s 4701
= 4777 1
s 20
s 4699
= 4780 1
+ 17 9
+ 112 414
= 4783 113
= 1 3351
subst 4785 3337 9 4430 3418
refl 4782
law 4787
subst 4784 9 3337 4786 4788
= 1 4783
addS 17 8
law 4791
subst 4790 4782 4779 4792 4788
subst 4781 4782 4752 4789 4793
= 4777 176
refl 4776
law 4796
subst 4795 19 20 470 4797
subst 4778 4779 4752 4794 4798
addS 18 1
law 4800
subst 4775 4776 4752 4799 4801
intro 4802
gen 4803
mp 4755 4773 4804
gen 4805
gen 4806
mp 24 4750 4807
intro 4808
+ 176 5
= 3337 4810
imp 14 4811
all 4812
= 3105 2
ind 14
+ 0 5
= 1 4816
refl 2
law 4818
subst 4817 2 1 4200 4819
subst 4178 1 2 4820 3111
mp 4814 4815 4821
= 414 1
s 13
+ 6 17
= 1 4825
spec 11 1 470
spec 10 5 4827
refl 4810
law 4829
subst 4826 4810 4824 4828 4830
= 414 176
refl 9
law 4833
subst 4832 8 13 470 4834
subst 4823 4824 4810 4831 4835
subst 3352 9 4810 4836 4430
intro 4837
gen 4838
mp 4813 4822 4839
gen 4840
mp 16 4809 4841
intro 4842
+ 6 176
s 3337
= 4844 4845
imp 10 4846
all 4847
+ 176 0
= 4849 3106
ind 10
+ 6 0
= 4852 1
subst 3301 1 3105 4766 3326
add0 176
law 4855
subst 4853 176 3106 4854 4856
mp 4850 4851 4857
+ 159 6
= 4859 1
s 7
s 3353
= 4862 1
s 9
s 414
= 4865 176
refl 4864
law 4867
subst 4866 9 3337 4786 4868
= 4862 176
refl 4861
law 4871
subst 4870 7 9 470 4872
subst 4863 4864 4845 4869 4873
addS 6 1
law 4875
subst 4860 4861 4845 4874 4876
intro 4877
gen 4878
mp 4848 4858 4879
gen 4880
mp 12 4843 4881
intro 4882
+ 0 176
= 4884 176
imp 3 4885
all 4886
+ 0 0
= 4888 0
ind 3
add0 0
law 4891
mp 4889 4890 4892
+ 0 6
= 4894 1
s 2
s 4816
= 4897 176
refl 4896
law 4899
subst 4898 2 1 470 4900
addS 0 1
law 4902
subst 4895 4896 176 4901 4903
intro 4904
gen 4905
mp 4887 4893 4906
mp 4 4883 4907"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = (Nat.succ n0)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n1 = (n2 + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = (Nat.succ (Nat.succ n0)))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n3))) + n1))))))))) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2))))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = (Nat.succ n0))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n3))))))))) ∧ (n1 = (n2 + n3))))))))) :=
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
