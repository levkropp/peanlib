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
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
* 1 10
s 11
= 3 12
imp 13 6
all 14
imp 15 6
* 2 12
+ 17 0
= 4 18
imp 19 6
all 20
imp 21 6
imp 22 6
imp 16 23
imp 24 6
s 1
+ 26 2
* 26 10
s 28
= 27 29
imp 30 6
all 31
imp 32 6
* 2 29
+ 34 1
= 4 35
imp 36 6
all 37
imp 38 6
imp 39 6
imp 33 40
imp 41 6
v n3
s 43
s 44
+ 45 2
v n7
= 46 47
imp 48 6
all 49
imp 50 6
s 4
+ 52 2
v n4
* 44 54
s 55
= 53 56
imp 57 6
all 58
imp 59 6
v n5
* 2 56
+ 62 4
= 61 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 60 68
imp 69 6
s 10
+ 71 2
* 45 54
s 73
= 72 74
imp 75 6
all 76
imp 77 6
* 2 74
+ 79 10
= 61 80
imp 81 6
all 82
imp 83 6
imp 84 6
imp 78 85
imp 86 6
+ 4 10
s 88
+ 89 2
s 45
* 91 54
s 92
= 90 93
imp 94 6
all 95
imp 96 6
* 2 93
+ 98 88
= 61 99
imp 100 6
all 101
imp 102 6
imp 103 6
imp 97 104
imp 105 6
imp 87 106
imp 70 107
imp 51 108
all 109
all 110
all 111
+ 44 2
s 54
* 114 10
s 115
= 113 116
imp 117 6
all 118
imp 119 6
* 2 116
+ 121 43
= 4 122
imp 123 6
all 124
imp 125 6
imp 126 6
imp 120 127
imp 128 6
imp 129 6
imp 112 130
imp 131 6
imp 132 6
imp 42 133
imp 134 6
imp 135 6
imp 25 136
imp 137 6
imp 138 6
all 139
imp 140 6
imp 141 6
all 142
imp 143 6
= 3 10
imp 145 6
all 146
imp 147 6
imp 144 148
imp 9 149
all 150
all 151"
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
= 7 17
imp 223 89
all 224
imp 225 89
imp 200 226
all 227
all 228
s 127
+ 230 1
v n5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 230 5
+ 238 112
= 239 232
* 230 1
+ 241 17
= 242 232
imp 243 204
imp 240 244
imp 237 245
all 246
all 247
all 248
all 249
all 250
all 251
s 112
= 169 253
imp 254 89
all 255
imp 256 89
* 253 1
+ 258 17
= 259 127
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
= 7 253
imp 267 89
all 268
imp 269 89
+ 258 5
= 271 127
imp 272 89
all 273
imp 274 89
imp 275 89
imp 270 276
imp 277 89
imp 278 104
imp 266 279
all 280
all 281
all 282
all 283
* 168 112
s 285
= 7 286
imp 287 89
all 288
imp 289 89
* 1 286
+ 291 5
= 127 292
imp 293 89
all 294
imp 295 89
imp 296 89
imp 290 297
imp 298 89
* 286 1
+ 300 5
= 301 127
imp 302 89
all 303
imp 304 89
imp 305 89
imp 290 306
imp 307 89
imp 299 308
all 309
all 310
all 311
all 312
* 253 127
s 314
= 169 315
imp 316 89
all 317
imp 318 89
* 1 315
+ 320 17
= 232 321
imp 322 89
all 323
imp 324 89
imp 325 89
imp 319 326
imp 327 89
= 7 315
imp 329 89
all 330
imp 331 89
+ 320 5
= 232 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 332 338
imp 339 89
imp 340 104
imp 328 341
all 342
all 343
all 344
all 345
all 346
* 51 5
s 348
= 216 349
imp 350 89
all 351
imp 352 89
* 1 349
+ 354 0
= 17 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 353 360
imp 361 89
s 51
+ 363 1
* 363 5
s 365
= 364 366
imp 367 89
all 368
imp 369 89
* 1 366
+ 371 51
= 17 372
imp 373 89
all 374
imp 375 89
imp 376 89
imp 370 377
imp 378 89
s 253
+ 380 1
= 381 51
imp 382 89
all 383
imp 384 89
* 380 127
s 386
= 7 387
imp 388 89
all 389
imp 390 89
* 1 387
+ 392 5
= 232 393
imp 394 89
all 395
imp 396 89
imp 397 89
imp 391 398
imp 399 89
s 18
+ 401 1
s 380
* 403 127
s 404
= 402 405
imp 406 89
all 407
imp 408 89
* 1 405
+ 410 18
= 232 411
imp 412 89
all 413
imp 414 89
imp 415 89
imp 409 416
imp 417 89
imp 400 418
imp 328 419
imp 385 420
all 421
all 422
all 423
+ 253 1
= 425 366
imp 426 89
all 427
imp 428 89
+ 371 112
= 17 430
imp 431 89
all 432
imp 433 89
imp 434 89
imp 429 435
imp 436 89
imp 437 89
imp 424 438
imp 439 89
imp 440 89
imp 379 441
imp 442 89
imp 443 89
imp 362 444
imp 445 89
imp 446 89
all 447
imp 448 89
imp 449 89
all 450
imp 451 89
= 1 51
imp 452 453
all 454
= 381 0
imp 456 89
all 457
imp 458 89
imp 459 420
all 460
all 461
all 462
imp 362 89
imp 463 464
imp 465 89
imp 466 89
imp 379 467
imp 468 89
imp 469 89
imp 362 470
imp 471 89
imp 472 89
all 473
imp 474 89
imp 475 89
all 476
imp 477 89
= 216 6
imp 479 89
all 480
imp 481 89
all 482
imp 379 89
imp 424 484
imp 485 89
imp 486 89
imp 379 487
imp 488 89
imp 489 89
imp 362 490
imp 491 89
imp 492 89
all 493
imp 494 89
imp 495 89
all 496
imp 497 89
= 271 17
imp 499 89
all 500
imp 501 89
imp 502 89
imp 270 503
imp 504 89
imp 505 89
all 506
imp 507 89
all 508
all 509
imp 308 299
all 511
all 512
all 513
all 514
imp 299 89
all 516
imp 517 89
all 518
all 519
all 520
= 216 17
imp 522 89
all 523
imp 524 89
= 216 69
imp 526 89
all 527
imp 528 89
imp 220 529
imp 525 530
all 531
all 532
* 112 1
= 534 17
imp 535 89
all 536
imp 537 89
= 534 69
imp 539 89
all 540
imp 541 89
imp 538 542
all 543
all 544
all 545
imp 173 108
all 547
all 548
= 25 69
imp 550 89
all 551
imp 552 89
imp 220 553
all 554
all 555
= 8 112
imp 557 89
all 558
imp 559 89
= 59 17
imp 561 89
all 562
imp 563 89
imp 560 564
imp 220 565
all 566
imp 121 89
imp 567 568
imp 569 89
imp 570 89
imp 220 571
imp 572 89
imp 573 89
all 574
imp 575 89
all 576
all 577
* 5 5
* 5 579
s 580
= 58 581
imp 582 89
all 583
imp 584 89
imp 220 585
all 586
* 112 17
* 588 59
* 148 70
= 589 590
all 591
all 592
all 593
all 594
= 216 127
imp 596 89
all 597
imp 598 89
= 8 127
imp 600 89
all 601
imp 602 89
= 59 232
imp 604 89
all 605
imp 606 89
imp 603 607
imp 220 608
all 609
= 25 112
imp 611 89
all 612
imp 613 89
* 168 232
s 615
* 616 5
* 253 232
s 618
* 619 1
s 620
= 617 621
imp 622 89
all 623
imp 624 89
imp 625 89
all 626
imp 627 89
imp 226 628
imp 614 629
imp 610 630
imp 599 631
all 632
all 633
all 634
all 635
s 70
* 5 637
+ 638 1
* 17 639
s 640
s 69
* 642 637
= 641 643
all 644
all 645
all 646
= 59 112
imp 648 89
all 649
imp 650 89
imp 204 651
imp 220 652
all 653
= 7 112
imp 655 89
all 656
imp 657 89
* 6 127
s 659
* 660 1
* 315 17
s 662
= 661 663
imp 664 89
all 665
imp 666 89
imp 658 667
all 668
imp 669 89
all 670
imp 671 89
imp 654 672
imp 525 673
all 674
all 675
s 258
+ 588 5
* 677 678
+ 17 679
* 1 678
+ 681 17
* 682 253
+ 683 5
= 680 684
all 685
all 686
all 687
all 688
* 315 1
= 690 5
imp 691 89
all 692
imp 693 89
+ 232 5
= 695 321
imp 696 89
all 697
imp 698 89
imp 699 89
imp 319 700
imp 701 89
imp 694 702
imp 328 703
all 704
all 705
all 706
all 707
all 708
= 216 112
imp 710 89
all 711
imp 712 89
= 59 127
imp 714 89
all 715
imp 716 89
imp 560 717
imp 220 718
all 719
= 5 321
imp 721 89
all 722
imp 723 89
imp 724 89
imp 319 725
imp 726 89
= 169 232
imp 728 89
all 729
imp 730 89
v n6
* 168 732
s 733
= 7 734
imp 735 89
all 736
imp 737 89
v n7
* 1 734
+ 740 5
= 739 741
imp 742 89
all 743
imp 744 89
imp 745 89
imp 738 746
imp 747 89
= 112 741
imp 749 89
all 750
imp 751 89
imp 752 89
imp 738 753
imp 754 89
imp 748 755
imp 731 756
all 757
all 758
imp 759 89
imp 727 760
imp 761 89
imp 762 89
all 763
imp 764 89
imp 560 765
imp 720 766
imp 713 767
all 768
all 769
all 770
all 771
imp 299 603
all 773
all 774
all 775
all 776
= 128 5
imp 778 89
all 779
imp 780 89
* 168 127
s 782
= 7 783
imp 784 89
all 785
imp 786 89
* 1 783
+ 788 5
= 112 789
imp 790 89
all 791
imp 792 89
imp 793 89
imp 787 794
imp 795 89
imp 748 796
imp 731 797
all 798
all 799
imp 800 89
all 801
imp 802 89
imp 781 803
imp 567 804
imp 220 805
all 806
all 807
all 808
all 809
s 238
= 425 811
imp 812 89
all 813
imp 814 89
* 1 811
+ 816 112
= 17 817
imp 818 89
all 819
imp 820 89
imp 821 89
imp 815 822
imp 823 89
= 169 732
imp 825 89
all 826
imp 827 89
* 168 739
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
imp 844 299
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
* 168 835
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
imp 877 748
imp 731 878
all 879
all 880
= 169 112
imp 882 89
all 883
imp 884 89
= 232 789
imp 886 89
all 887
imp 888 89
imp 889 89
imp 787 890
imp 891 89
imp 892 748
imp 885 893
imp 881 894
all 895
all 896
all 897
all 898
all 899
all 900
all 901
s 739
= 381 903
imp 904 89
all 905
imp 906 89
imp 907 420
all 908
all 909
all 910
s 230
* 912 5
s 913
= 425 914
imp 915 89
all 916
imp 917 89
* 1 914
+ 919 112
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
imp 379 931
imp 932 89
imp 933 89
imp 362 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 939 89
all 940
imp 941 89
= 381 835
imp 943 89
all 944
imp 945 89
imp 946 420
all 947
all 948
all 949
* 233 5
s 951
= 425 952
imp 953 89
all 954
imp 955 89
* 1 952
+ 957 112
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
imp 379 969
imp 970 89
imp 971 89
imp 362 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 977 89
all 978
imp 979 89
s 835
s 981
= 381 982
imp 983 89
all 984
imp 985 89
imp 986 420
all 987
all 988
all 989
+ 112 127
s 991
+ 992 1
s 233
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
imp 379 1014
imp 1015 89
imp 1016 89
imp 362 1017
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
= 381 739
imp 1039 89
all 1040
imp 1041 89
imp 1042 420
all 1043
all 1044
all 1045
imp 824 89
imp 1046 1047
imp 1048 89
imp 1049 89
imp 379 1050
imp 1051 89
imp 1052 89
imp 362 1053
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
= 425 349
imp 1066 89
all 1067
imp 1068 89
+ 354 112
= 17 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1069 1075
imp 1076 89
imp 1077 89
imp 463 1078
imp 1079 89
imp 1080 89
imp 379 1081
imp 1082 89
imp 1083 89
imp 362 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 1092 191
all 1093
s 903
= 381 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 420
all 1100
all 1101
all 1102
s 912
* 1104 5
s 1105
= 425 1106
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
imp 379 1123
imp 1124 89
imp 1125 89
imp 362 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
= 381 868
imp 1135 89
all 1136
imp 1137 89
imp 1138 420
all 1139
all 1140
all 1141
s 732
* 1143 5
s 1144
= 231 1145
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
imp 379 1162
imp 1163 89
imp 1164 89
imp 362 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
s 868
= 381 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 420
all 1179
all 1180
all 1181
s 1143
* 1183 5
s 1184
= 425 1185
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
imp 379 1202
imp 1203 89
imp 1204 89
imp 362 1205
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
= 231 952
imp 1230 89
all 1231
imp 1232 89
+ 957 127
= 17 1234
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 1233 1239
imp 1240 89
imp 1241 89
imp 950 1242
imp 1243 89
imp 1244 89
imp 379 1245
imp 1246 89
imp 1247 89
imp 362 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 980 104
imp 1256 1257
all 1258
all 1259
= 381 981
imp 1261 89
all 1262
imp 1263 89
imp 1264 420
all 1265
all 1266
all 1267
* 994 5
s 1269
= 231 1270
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
imp 379 1287
imp 1288 89
imp 1289 89
imp 362 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
= 425 1270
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
imp 379 1314
imp 1315 89
imp 1316 89
imp 362 1317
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
= 1337 997
imp 1338 89
all 1339
imp 1340 89
+ 1002 1335
= 17 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1341 1347
imp 1348 89
imp 1349 89
imp 990 1350
imp 1351 89
imp 1352 89
imp 379 1353
imp 1354 89
imp 1355 89
imp 362 1356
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
+ 233 1
= 1370 1145
imp 1371 89
all 1372
imp 1373 89
+ 1150 232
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
imp 379 1386
imp 1387 89
imp 1388 89
imp 362 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
= 231 1185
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
imp 379 1413
imp 1414 89
imp 1415 89
imp 362 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
s 1174
= 381 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 420
all 1430
all 1431
all 1432
s 1183
* 1434 5
s 1435
= 425 1436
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
imp 379 1453
imp 1454 89
imp 1455 89
imp 362 1456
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
imp 1325 108
imp 1256 1473
all 1474
all 1475
all 1476
imp 942 220
all 1478
all 1479
= 17 193
imp 1481 89
all 1482
hyp
spec 221 5 1484
mp 525 1485 1484
= 381 1143
imp 1487 89
all 1488
imp 1489 89
imp 1490 420
all 1491
all 1492
all 1493
* 380 5
s 1495
= 231 1496
imp 1497 89
all 1498
imp 1499 89
* 1 1496
+ 1501 127
= 17 1502
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
imp 1500 1507
imp 1508 89
imp 1509 89
imp 1494 1510
imp 1511 89
imp 1512 89
imp 379 1513
imp 1514 89
imp 1515 89
imp 362 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
spec 1479 1 1484
spec 1478 5 1525
= 381 732
imp 1527 89
all 1528
imp 1529 89
imp 1530 420
all 1531
all 1532
all 1533
* 253 5
s 1535
= 1370 1536
imp 1537 89
all 1538
imp 1539 89
* 1 1536
+ 1541 232
= 17 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 1540 1547
imp 1548 89
imp 1549 89
imp 1534 1550
imp 1551 89
imp 1552 89
imp 379 1553
imp 1554 89
imp 1555 89
imp 362 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
subst 1564 17 193 1484 1484
mp 1524 1526 1565
mp 525 1484 1566
intro 1567
gen 1568
mp 1483 1486 1569
intro 1570
dne 1571
intro 1572
intro 1573
gen 1574
gen 1575
intro 1576
imp 1134 220
all 1578
imp 1479 1579
all 1580
imp 452 220
all 1582
ind 1479
= 1 5
spec 454 1 1484
mp 452 1586 1484
refl 1
law 1588
subst 1585 1 51 1587 1589
spec 92 51 1484
subst 220 51 1 1590 1591
intro 1592
gen 1593
mp 1583 1584 1594
imp 1325 89
all 1596
spec 1064 6 1484
imp 108 220
imp 525 1599
all 1600
spec 125 51 1484
spec 1601 1 1602
spec 1600 5 1603
imp 1213 220
spec 1605 1 1484
mp 1325 1606 1484
mp 220 1604 1607
= 231 997
imp 1609 89
all 1610
imp 1611 89
+ 1002 127
= 17 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1612 1618
imp 1619 89
imp 1620 89
imp 990 1621
imp 1622 89
imp 1623 89
imp 379 1624
imp 1625 89
imp 1626 89
imp 362 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1464 108
imp 1424 1636
v n10
s 1638
= 381 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 420
all 1644
all 1645
all 1646
* 1095 5
s 1648
= 231 1649
imp 1650 89
all 1651
imp 1652 89
* 1 1649
+ 1654 127
= 17 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1653 1660
imp 1661 89
imp 1662 89
imp 1647 1663
imp 1664 89
imp 1665 89
imp 379 1666
imp 1667 89
imp 1668 89
imp 362 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
s 1639
= 381 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 420
all 1683
all 1684
all 1685
s 1095
* 1687 5
s 1688
= 425 1689
imp 1690 89
all 1691
imp 1692 89
* 1 1689
+ 1694 112
= 17 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1693 1700
imp 1701 89
imp 1702 89
imp 1686 1703
imp 1704 89
imp 1705 89
imp 379 1706
imp 1707 89
imp 1708 89
imp 362 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 108
imp 1677 1718
all 1719
spec 1476 168 1484
spec 1720 1 1721
spec 1637 5 1722
mp 1325 1723 1484
mp 1635 1724 1484
mp 204 1608 1725
mp 525 1484 1726
intro 1727
gen 1728
mp 1597 1598 1729
intro 1730
dne 1731
intro 1732
gen 1733
intro 1734
gen 1735
mp 1581 1595 1736
mp 1480 1577 1737
intro 1738
= 17 0
imp 1740 89
= 112 193
imp 1742 89
all 1743
spec 198 17 1484
mp 1741 1745 1484
spec 1064 1 1484
spec 130 1 1484
+ 127 5
= 1749 1
+ 1 112
= 1 112
= 1370 1106
imp 1753 89
all 1754
imp 1755 89
+ 1111 232
= 17 1757
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 1756 1762
imp 1763 89
imp 1764 89
imp 1103 1765
imp 1766 89
imp 1767 89
imp 379 1768
imp 1769 89
imp 1770 89
imp 362 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
+ 1143 1
= 1780 914
imp 1781 89
all 1782
imp 1783 89
+ 919 732
= 17 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1784 1790
imp 1791 89
imp 1792 89
imp 911 1793
imp 1794 89
imp 1795 89
imp 379 1796
imp 1797 89
imp 1798 89
imp 362 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
+ 903 1
= 1808 1270
imp 1809 89
all 1810
imp 1811 89
+ 1275 739
= 17 1813
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
imp 1812 1818
imp 1819 89
imp 1820 89
imp 1268 1821
imp 1822 89
imp 1823 89
imp 379 1824
imp 1825 89
imp 1826 89
imp 362 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
= 425 997
imp 1836 89
all 1837
imp 1838 89
+ 1002 112
= 17 1840
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
imp 1839 1845
imp 1846 89
imp 1847 89
imp 990 1848
imp 1849 89
imp 1850 89
imp 379 1851
imp 1852 89
imp 1853 89
imp 362 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
+ 5 127
= 1 1863
imp 1862 1864
imp 1835 1865
imp 1256 1866
= 381 1638
imp 1868 89
all 1869
imp 1870 89
imp 1871 420
all 1872
all 1873
all 1874
* 903 5
s 1876
= 1370 1877
imp 1878 89
all 1879
imp 1880 89
* 1 1877
+ 1882 232
= 17 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1881 1888
imp 1889 89
imp 1890 89
imp 1875 1891
imp 1892 89
imp 1893 89
imp 379 1894
imp 1895 89
imp 1896 89
imp 362 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1717 1465
imp 1677 1906
imp 1905 1907
all 1908
all 1909
spec 1471 5 1484
spec 1910 1 1911
spec 1469 112 1912
spec 1867 17 1913
mp 1061 1914 1484
= 1808 1536
imp 1916 89
all 1917
imp 1918 89
+ 1541 739
= 17 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1919 1925
imp 1926 89
imp 1927 89
imp 1534 1928
imp 1929 89
imp 1930 89
imp 379 1931
imp 1932 89
imp 1933 89
imp 362 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
subst 1942 127 6 1484 1484
mp 1807 1915 1943
= 1780 1536
imp 1945 89
all 1946
imp 1947 89
+ 1541 732
= 17 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1948 1954
imp 1955 89
imp 1956 89
imp 1534 1957
imp 1958 89
imp 1959 89
imp 379 1960
imp 1961 89
imp 1962 89
imp 362 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
s 6
= 233 193
refl 230
law 1974
subst 1973 127 6 1484 1975
subst 1971 230 1972 1976 1484
mp 1779 1944 1977
refl 17
law 1979
subst 1752 17 1751 1978 1980
+ 1 127
= 128 1982
spec 15 112 1484
spec 1983 1 1984
subst 1750 1751 17 1981 1985
mp 114 1748 1986
intro 1987
mp 132 1484 1988
intro 1989
gen 1990
mp 1063 1747 1991
intro 1992
dne 1993
mp 117 1484 1994
intro 1995
gen 1996
mp 1744 1746 1997
intro 1998
dne 1999
mp 108 1484 2000
intro 2001
= 1 17
= 231 349
imp 2004 89
all 2005
imp 2006 89
+ 354 127
= 17 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2007 2013
imp 2014 89
imp 2015 89
imp 463 2016
imp 2017 89
imp 2018 89
imp 379 2019
imp 2020 89
imp 2021 89
imp 362 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
spec 1093 5 1484
subst 1564 17 0 1484 1484
mp 2030 2031 2032
refl 5
law 2034
subst 2003 5 0 2033 2035
spec 97 1 1484
subst 204 0 5 2036 2037
mp 108 1484 2038
intro 2039
mp 1741 2002 2040
intro 2041
dne 2042
intro 2043
intro 2044
gen 2045
gen 2046
gen 2047
mp 1477 1739 2048
intro 2049
+ 232 127
s 2051
+ 2052 1
= 2053 1436
imp 2054 89
all 2055
imp 2056 89
+ 1441 2051
= 17 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 2057 2063
imp 2064 89
imp 2065 89
imp 1433 2066
imp 2067 89
imp 2068 89
imp 379 2069
imp 2070 89
imp 2071 89
imp 362 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
= 231 1689
imp 2081 89
all 2082
imp 2083 89
+ 1694 127
= 17 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2084 2090
imp 2091 89
imp 2092 89
imp 1686 2093
imp 2094 89
imp 2095 89
imp 379 2096
imp 2097 89
imp 2098 89
imp 362 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 1717 104
imp 2107 2108
v n11
s 2110
s 2111
= 381 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 420
all 2117
all 2118
all 2119
s 982
* 2121 5
s 2122
= 231 2123
imp 2124 89
all 2125
imp 2126 89
* 1 2123
+ 2128 127
= 17 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2127 2134
imp 2135 89
imp 2136 89
imp 2120 2137
imp 2138 89
imp 2139 89
imp 379 2140
imp 2141 89
imp 2142 89
imp 362 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
= 425 2123
imp 2152 89
all 2153
imp 2154 89
+ 2128 112
= 17 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2155 2161
imp 2162 89
imp 2163 89
imp 2120 2164
imp 2165 89
imp 2166 89
imp 379 2167
imp 2168 89
imp 2169 89
imp 362 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 104
imp 2151 2179
all 2180
spec 1260 380 1484
spec 2181 1 2182
spec 2109 18 2183
mp 1464 2184 1484
= 1780 1877
imp 2186 89
all 2187
imp 2188 89
+ 1882 732
= 17 2190
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 2189 2195
imp 2196 89
imp 2197 89
imp 1875 2198
imp 2199 89
imp 2200 89
imp 379 2201
imp 2202 89
imp 2203 89
imp 362 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
= 425 1649
imp 2213 89
all 2214
imp 2215 89
+ 1654 112
= 17 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 2216 2222
imp 2223 89
imp 2224 89
imp 1647 2225
imp 2226 89
imp 2227 89
imp 379 2228
imp 2229 89
imp 2230 89
imp 362 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
+ 732 112
s 2240
+ 2241 1
= 2242 1689
imp 2243 89
all 2244
imp 2245 89
+ 1694 2240
= 17 2247
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 2246 2252
imp 2253 89
imp 2254 89
imp 1686 2255
imp 2256 89
imp 2257 89
imp 379 2258
imp 2259 89
imp 2260 89
imp 362 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2239 2269
imp 2212 2270
= 381 2110
imp 2272 89
all 2273
imp 2274 89
imp 2275 420
all 2276
all 2277
all 2278
* 981 5
s 2280
= 231 2281
imp 2282 89
all 2283
imp 2284 89
* 1 2281
+ 2286 127
= 17 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2285 2292
imp 2293 89
imp 2294 89
imp 2279 2295
imp 2296 89
imp 2297 89
imp 379 2298
imp 2299 89
imp 2300 89
imp 362 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
= 381 2111
imp 2310 89
all 2311
imp 2312 89
imp 2313 420
all 2314
all 2315
all 2316
* 982 5
s 2318
= 425 2319
imp 2320 89
all 2321
imp 2322 89
* 1 2319
+ 2324 112
= 17 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2323 2330
imp 2331 89
imp 2332 89
imp 2317 2333
imp 2334 89
imp 2335 89
imp 379 2336
imp 2337 89
imp 2338 89
imp 362 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
= 1337 2123
imp 2348 89
all 2349
imp 2350 89
+ 2128 1335
= 17 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2351 2357
imp 2358 89
imp 2359 89
imp 2120 2360
imp 2361 89
imp 2362 89
imp 379 2363
imp 2364 89
imp 2365 89
imp 362 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2347 2374
imp 2309 2375
all 2376
spec 1368 112 1484
spec 2377 17 2378
spec 2271 5 2379
mp 1397 2380 1484
mp 1424 2381 1484
mp 2080 2185 2382
intro 2383
intro 2384
intro 2385
gen 2386
gen 2387
gen 2388
gen 2389
mp 1472 2050 2390
intro 2391
= 425 1145
imp 2393 89
all 2394
imp 2395 89
+ 1150 112
= 17 2397
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 2396 2402
imp 2403 89
imp 2404 89
imp 1142 2405
imp 2406 89
imp 2407 89
imp 379 2408
imp 2409 89
imp 2410 89
imp 362 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
= 993 1436
imp 2420 89
all 2421
imp 2422 89
+ 1441 991
= 17 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2423 2429
imp 2430 89
imp 2431 89
imp 1433 2432
imp 2433 89
imp 2434 89
imp 379 2435
imp 2436 89
imp 2437 89
imp 362 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2419 2447
imp 2448 89
imp 2449 89
all 2450
= 425 1877
imp 2452 89
all 2453
imp 2454 89
+ 1882 112
= 17 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2455 2461
imp 2462 89
imp 2463 89
imp 1875 2464
imp 2465 89
imp 2466 89
imp 379 2467
imp 2468 89
imp 2469 89
imp 362 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
= 993 1689
imp 2479 89
all 2480
imp 2481 89
+ 1694 991
= 17 2483
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 2482 2488
imp 2489 89
imp 2490 89
imp 1686 2491
imp 2492 89
imp 2493 89
imp 379 2494
imp 2495 89
imp 2496 89
imp 362 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 2478 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 1213 2511
spec 1033 17 1484
spec 2512 1 2513
mp 1325 2514 1484
+ 112 232
s 2516
+ 2517 1
= 2518 1689
imp 2519 89
all 2520
imp 2521 89
+ 1694 2516
= 17 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2522 2528
imp 2529 89
imp 2530 89
imp 1686 2531
imp 2532 89
imp 2533 89
imp 379 2534
imp 2535 89
imp 2536 89
imp 362 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
= 231 1877
imp 2546 89
all 2547
imp 2548 89
+ 1882 127
= 17 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2549 2555
imp 2556 89
imp 2557 89
imp 1875 2558
imp 2559 89
imp 2560 89
imp 379 2561
imp 2562 89
imp 2563 89
imp 362 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2478 104
imp 2572 2573
= 425 2281
imp 2575 89
all 2576
imp 2577 89
+ 2286 112
= 17 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2578 2584
imp 2585 89
imp 2586 89
imp 2279 2587
imp 2588 89
imp 2589 89
imp 379 2590
imp 2591 89
imp 2592 89
imp 362 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 104
imp 2309 2602
all 2603
spec 1260 112 1484
spec 2604 1 2605
spec 2574 17 2606
mp 2419 1484 1484
intro 2608
intro 2609
mp 2448 1484 2610
intro 2611
dne 2612
mp 2419 2607 2613
mp 1397 2614 1484
mp 2446 1484 1484
intro 2616
intro 2617
mp 2448 1484 2618
intro 2619
dne 2620
subst 2545 1 17 2615 2621
mp 2080 1484 2622
intro 2623
gen 2624
mp 2451 2515 2625
intro 2626
dne 2627
intro 2628
intro 2629
gen 2630
gen 2631
gen 2632
mp 1369 2392 2633
intro 2634
spec 1332 1 1484
mp 1260 1484 1484
intro 2637
intro 2638
mp 1331 2636 2639
intro 2640
dne 2641
gen 2642
mp 1334 2635 2643
intro 2644
imp 1862 104
imp 1635 2646
all 2647
all 2648
imp 2649 89
imp 1329 2650
imp 2651 89
imp 1332 2652
all 2653
imp 1092 104
imp 2030 2655
all 2656
all 2657
= 231 366
imp 2659 89
all 2660
imp 2661 89
+ 371 127
= 17 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 2662 2668
imp 2669 89
imp 2670 89
imp 424 2671
imp 2672 89
imp 2673 89
imp 379 2674
imp 2675 89
imp 2676 89
imp 362 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 452 104
imp 2685 2686
all 2687
all 2688
imp 2689 89
imp 2658 2690
imp 2691 89
ind 1332
= 17 1
spec 1093 1 1484
mp 1092 2695 1484
subst 1585 1 0 2696 1589
mp 2030 2031 1484
subst 2694 0 1 2697 2698
intro 2699
intro 2700
gen 2701
gen 2702
mp 2658 1484 2703
spec 454 5 1484
mp 2685 2705 1484
subst 2694 51 1 1590 2706
intro 2707
intro 2708
gen 2709
gen 2710
mp 2689 2704 2711
intro 2712
mp 2692 2693 2713
mp 1329 1484 1484
intro 2715
intro 2716
mp 1331 1484 2717
intro 2718
dne 2719
mp 1329 1484 2720
= 112 8
imp 2722 89
imp 2239 2723
imp 2724 89
imp 2725 89
imp 2572 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2347 1215
imp 2734 89
imp 2735 89
imp 2309 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 1464 2744
spec 1228 17 1484
spec 2745 5 2746
mp 1635 2747 1484
= 112 17
v n12
= 381 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 420
all 2755
all 2756
all 2757
* 1174 5
s 2759
= 231 2760
imp 2761 89
all 2762
imp 2763 89
* 1 2760
+ 2765 127
= 17 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2764 2771
imp 2772 89
imp 2773 89
imp 2758 2774
imp 2775 89
imp 2776 89
imp 379 2777
imp 2778 89
imp 2779 89
imp 362 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
s 2750
= 381 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 420
all 2794
all 2795
all 2796
* 1425 5
s 2798
= 425 2799
imp 2800 89
all 2801
imp 2802 89
* 1 2799
+ 2804 112
= 17 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2803 2810
imp 2811 89
imp 2812 89
imp 2797 2813
imp 2814 89
imp 2815 89
imp 379 2816
imp 2817 89
imp 2818 89
imp 362 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
= 127 8
imp 2828 89
imp 2827 2829
imp 2830 89
imp 2831 89
imp 2788 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
= 1370 1689
imp 2840 89
all 2841
imp 2842 89
+ 1694 232
= 17 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 2843 2849
imp 2850 89
imp 2851 89
imp 1686 2852
imp 2853 89
imp 2854 89
imp 379 2855
imp 2856 89
imp 2857 89
imp 362 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
v n13
= 381 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 420
all 2872
all 2873
all 2874
* 1639 5
s 2876
= 231 2877
imp 2878 89
all 2879
imp 2880 89
* 1 2877
+ 2882 127
= 17 2883
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 2881 2888
imp 2889 89
imp 2890 89
imp 2875 2891
imp 2892 89
imp 2893 89
imp 379 2894
imp 2895 89
imp 2896 89
imp 362 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
s 2867
= 381 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 420
all 2911
all 2912
all 2913
* 1678 5
s 2915
= 425 2916
imp 2917 89
all 2918
imp 2919 89
* 1 2916
+ 2921 112
= 17 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2920 2927
imp 2928 89
imp 2929 89
imp 2914 2930
imp 2931 89
imp 2932 89
imp 379 2933
imp 2934 89
imp 2935 89
imp 362 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 1215
imp 2945 89
imp 2946 89
imp 2905 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2178 2955
spec 1228 127 1484
spec 2956 17 2957
mp 2866 2958 1484
= 127 112
= 232 127
= 732 1
+ 112 17
= 1335 1
= 1 232
refl 127
law 2966
subst 2965 127 8 1484 2967
= 1751 18
= 1 127
= 1780 2760
imp 2971 89
all 2972
imp 2973 89
+ 2765 732
= 17 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 2974 2980
imp 2981 89
imp 2982 89
imp 2758 2983
imp 2984 89
imp 2985 89
imp 379 2986
imp 2987 89
imp 2988 89
imp 362 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
= 1808 2877
imp 2998 89
all 2999
imp 3000 89
+ 2882 739
= 17 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
imp 3001 3007
imp 3008 89
imp 3009 89
imp 2875 3010
imp 3011 89
imp 3012 89
imp 379 3013
imp 3014 89
imp 3015 89
imp 362 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
= 425 2877
imp 3025 89
all 3026
imp 3027 89
+ 2882 112
= 17 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3028 3034
imp 3035 89
imp 3036 89
imp 2875 3037
imp 3038 89
imp 3039 89
imp 379 3040
imp 3041 89
imp 3042 89
imp 362 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
= 127 1
imp 3051 3052
imp 3024 3053
v n14
= 381 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 420
all 3060
all 3061
all 3062
* 2111 5
s 3064
= 231 3065
imp 3066 89
all 3067
imp 3068 89
* 1 3065
+ 3070 127
= 17 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3069 3076
imp 3077 89
imp 3078 89
imp 3063 3079
imp 3080 89
imp 3081 89
imp 379 3082
imp 3083 89
imp 3084 89
imp 362 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
= 425 3065
imp 3094 89
all 3095
imp 3096 89
+ 3070 112
= 17 3098
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 3097 3103
imp 3104 89
imp 3105 89
imp 3063 3106
imp 3107 89
imp 3108 89
imp 379 3109
imp 3110 89
imp 3111 89
imp 362 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 104
imp 3093 3121
all 3122
all 3123
s 3055
= 381 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 420
all 3130
all 3131
all 3132
* 2112 5
s 3134
= 231 3135
imp 3136 89
all 3137
imp 3138 89
* 1 3135
+ 3140 127
= 17 3141
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
imp 3139 3146
imp 3147 89
imp 3148 89
imp 3133 3149
imp 3150 89
imp 3151 89
imp 379 3152
imp 3153 89
imp 3154 89
imp 362 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
= 425 3135
imp 3164 89
all 3165
imp 3166 89
+ 3140 112
= 17 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3167 3173
imp 3174 89
imp 3175 89
imp 3133 3176
imp 3177 89
imp 3178 89
imp 379 3179
imp 3180 89
imp 3181 89
imp 362 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 104
imp 3163 3191
all 3192
all 3193
imp 3194 89
imp 3124 3195
mp 3124 1484 1484
intro 3197
intro 3198
mp 3196 1484 3199
intro 3200
dne 3201
spec 3123 112 3202
spec 3054 5 3203
mp 2997 3204 1484
mp 2788 3205 1484
refl 112
law 3207
subst 2970 112 5 3206 3208
= 25 18
= 1370 2799
imp 3211 89
all 3212
imp 3213 89
+ 2804 232
= 17 3215
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 3214 3220
imp 3221 89
imp 3222 89
imp 2797 3223
imp 3224 89
imp 3225 89
imp 379 3226
imp 3227 89
imp 3228 89
imp 362 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
= 1780 2916
imp 3238 89
all 3239
imp 3240 89
+ 2921 732
= 17 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3241 3247
imp 3248 89
imp 3249 89
imp 2914 3250
imp 3251 89
imp 3252 89
imp 379 3253
imp 3254 89
imp 3255 89
imp 362 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
= 112 1
imp 2944 3265
imp 3264 3266
mp 3194 1484 1484
intro 3268
intro 3269
mp 3196 1484 3270
intro 3271
dne 3272
spec 3193 17 3273
spec 3267 1 3274
mp 3237 3275 1484
mp 2827 3276 1484
subst 1752 17 1 3277 1980
refl 8
law 3279
subst 3210 1 17 3278 3280
subst 2969 5 112 3209 3281
subst 2964 8 127 2968 3282
subst 2962 2963 127 3283 1484
intro 3284
mp 2828 1484 1484
intro 3286
intro 3287
mp 2830 1484 3288
intro 3289
dne 3290
mp 2828 3285 3291
intro 3292
mp 2827 1484 1484
intro 3294
intro 3295
mp 2830 1484 3296
intro 3297
dne 3298
mp 2827 3293 3299
intro 3300
mp 2831 1484 1484
intro 3302
intro 3303
mp 2833 1484 3304
intro 3305
dne 3306
mp 2831 3301 3307
intro 3308
mp 2788 1484 1484
intro 3310
intro 3311
mp 2833 1484 3312
intro 3313
dne 3314
mp 2788 3309 3315
intro 3316
mp 2834 3317 1484
mp 2961 1484 3318
intro 3319
gen 3320
mp 2836 1484 3321
intro 3322
dne 3323
mp 2960 1484 3324
intro 3325
gen 3326
mp 2839 2959 3327
intro 3328
dne 3329
intro 3330
mp 2722 1484 1484
intro 3332
intro 3333
mp 2724 1484 3334
intro 3335
dne 3336
mp 2722 3331 3337
intro 3338
mp 2239 1484 1484
intro 3340
intro 3341
mp 2724 1484 3342
intro 3343
dne 3344
mp 2239 3339 3345
intro 3346
mp 2725 1484 1484
intro 3348
intro 3349
mp 2727 1484 3350
intro 3351
dne 3352
mp 2725 3347 3353
intro 3354
mp 2572 1484 1484
intro 3356
intro 3357
mp 2727 1484 3358
intro 3359
dne 3360
mp 2572 3355 3361
intro 3362
mp 2728 3363 1484
mp 2749 1484 3364
intro 3365
gen 3366
mp 2730 1484 3367
intro 3368
dne 3369
mp 37 1484 3370
intro 3371
gen 3372
mp 2733 2748 3373
intro 3374
dne 3375
intro 3376
intro 3377
gen 3378
gen 3379
mp 2649 2721 3380
intro 3381
intro 3382
gen 3383
mp 2654 2714 3384
mp 1333 2645 3385
intro 3386
imp 2733 89
imp 2347 2829
imp 3389 89
imp 3390 89
imp 2309 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
* 233 17
s 3400
= 7 3401
imp 3402 89
all 3403
imp 3404 89
* 1 3401
+ 3406 5
= 112 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3405 3412
imp 3413 89
imp 3414 89
all 3415
= 232 292
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
imp 290 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
all 3426
spec 520 5 1484
spec 3427 1 3428
spec 518 112 3429
= 232 8
imp 3431 89
imp 2827 3432
imp 3433 89
imp 3434 89
imp 2788 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
* 1183 112
s 3444
= 7 3445
imp 3446 89
all 3447
imp 3448 89
* 1 3445
+ 3450 5
= 127 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 3449 3456
imp 3457 89
imp 3458 89
all 3459
imp 892 89
all 3461
imp 3462 89
= 732 292
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 290 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
all 3473
spec 520 17 1484
spec 3474 5 3475
spec 3463 230 3476
= 732 8
imp 3478 89
imp 2944 3479
imp 3480 89
imp 3481 89
imp 2905 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
= 1370 2760
imp 3491 89
all 3492
imp 3493 89
+ 2765 232
= 17 3495
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 3494 3500
imp 3501 89
imp 3502 89
imp 2758 3503
imp 3504 89
imp 3505 89
imp 379 3506
imp 3507 89
imp 3508 89
imp 362 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
= 232 25
imp 3518 89
imp 2827 3519
imp 3520 89
imp 3521 89
imp 3517 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
spec 3488 5 1484
spec 3525 1 1484
= 232 355
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 353 3534
imp 3535 89
= 232 372
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 370 3541
imp 3542 89
= 835 321
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 319 3548
imp 3549 89
= 835 393
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 391 3555
imp 3556 89
= 835 411
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 409 3562
imp 3563 89
imp 3557 3564
imp 3550 3565
imp 1871 3566
all 3567
all 3568
all 3569
= 232 2456
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
imp 2455 3575
imp 3576 89
imp 3577 89
imp 3570 3578
imp 3579 89
imp 3580 89
imp 3543 3581
imp 3582 89
imp 3583 89
imp 3536 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
spec 2307 112 1484
* 51 112
s 3591
= 216 3592
imp 3593 89
all 3594
imp 3595 89
* 1 3592
+ 3597 0
= 127 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3596 3603
imp 3604 89
* 363 112
s 3606
= 364 3607
imp 3608 89
all 3609
imp 3610 89
* 1 3607
+ 3612 51
= 127 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3611 3618
imp 3619 89
* 253 732
s 3621
= 169 3622
imp 3623 89
all 3624
imp 3625 89
* 1 3622
+ 3627 17
= 739 3628
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
imp 3626 3633
imp 3634 89
* 380 732
s 3636
= 7 3637
imp 3638 89
all 3639
imp 3640 89
* 1 3637
+ 3642 5
= 739 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 3641 3648
imp 3649 89
* 403 732
s 3651
= 402 3652
imp 3653 89
all 3654
imp 3655 89
* 1 3652
+ 3657 18
= 739 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 3656 3663
imp 3664 89
imp 3650 3665
imp 3635 3666
imp 1138 3667
all 3668
all 3669
all 3670
* 1143 112
s 3672
= 169 3673
imp 3674 89
all 3675
imp 3676 89
* 1 3673
+ 3678 17
= 127 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3677 3684
imp 3685 89
imp 3686 89
imp 3671 3687
imp 3688 89
imp 3689 89
imp 3620 3690
imp 3691 89
imp 3692 89
imp 3605 3693
imp 3694 89
spec 3587 17 1484
mp 3605 1484 1484
mp 3620 1484 1484
+ 912 1
= 3699 1678
imp 3700 89
all 3701
imp 3702 89
* 230 739
s 3704
= 425 3705
imp 3706 89
all 3707
imp 3708 89
* 1 3705
+ 3710 112
= 835 3711
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
imp 3709 3716
imp 3717 89
* 912 739
s 3719
= 7 3720
imp 3721 89
all 3722
imp 3723 89
* 1 3720
+ 3725 5
= 835 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 3724 3731
imp 3732 89
s 135
+ 3734 1
* 1104 739
s 3736
= 3735 3737
imp 3738 89
all 3739
imp 3740 89
* 1 3737
+ 3742 135
= 835 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3741 3748
imp 3749 89
imp 3733 3750
imp 3718 3751
imp 3703 3752
+ 994 1
= 3754 2112
imp 3755 89
all 3756
imp 3757 89
* 233 835
s 3759
= 169 3760
imp 3761 89
all 3762
imp 3763 89
* 1 3760
+ 3765 17
= 868 3766
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 3764 3771
imp 3772 89
* 994 835
s 3774
= 7 3775
imp 3776 89
all 3777
imp 3778 89
* 1 3775
+ 3780 5
= 868 3781
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
imp 3779 3786
imp 3787 89
* 995 835
s 3789
= 402 3790
imp 3791 89
all 3792
imp 3793 89
* 1 3790
+ 3795 18
= 868 3796
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 3794 3801
imp 3802 89
imp 3788 3803
imp 3773 3804
imp 3758 3805
all 3806
s 2789
= 381 3808
imp 3809 89
all 3810
imp 3811 89
* 253 868
s 3813
= 169 3814
imp 3815 89
all 3816
imp 3817 89
* 1 3814
+ 3819 17
= 1638 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 3818 3825
imp 3826 89
* 380 868
s 3828
= 7 3829
imp 3830 89
all 3831
imp 3832 89
* 1 3829
+ 3834 5
= 1638 3835
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 3833 3840
imp 3841 89
* 403 868
s 3843
= 402 3844
imp 3845 89
all 3846
imp 3847 89
* 1 3844
+ 3849 18
= 1638 3850
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
imp 3848 3855
imp 3856 89
imp 3842 3857
imp 3827 3858
imp 3812 3859
all 3860
all 3861
spec 3862 17 1484
spec 3807 5 3863
spec 3753 1 3864
+ 868 1
= 3866 1425
imp 3867 89
all 3868
imp 3869 89
= 3699 1638
imp 3871 89
all 3872
imp 3873 89
+ 1638 1
= 3875 5
imp 3876 89
all 3877
imp 3878 89
= 3699 5
imp 3880 89
all 3881
imp 3882 89
imp 3879 3883
imp 3874 3884
= 3754 17
imp 3886 89
all 3887
imp 3888 89
= 3754 5
imp 3890 89
all 3891
imp 3892 89
imp 108 3893
imp 3889 3894
all 3895
s 168
spec 125 3897 1484
spec 3896 835 3898
spec 3885 982 3899
mp 1138 3900 1484
+ 1174 1
= 3902 1425
imp 3903 89
all 3904
imp 3905 89
= 3866 1174
imp 3907 89
all 3908
imp 3909 89
= 3875 1639
imp 3911 89
all 3912
imp 3913 89
+ 1639 1
= 3915 5
imp 3916 89
all 3917
imp 3918 89
imp 3919 3879
imp 3914 3920
+ 2110 1
= 3922 17
imp 3923 89
all 3924
imp 3925 89
= 3922 5
imp 3927 89
all 3928
imp 3929 89
imp 108 3930
imp 3926 3931
all 3932
spec 125 835 1484
spec 3933 981 3934
spec 3921 982 3935
spec 102 835 1484
mp 3910 3936 3937
= 3902 1174
imp 3939 89
all 3940
imp 3941 89
= 3915 1639
imp 3943 89
all 3944
imp 3945 89
imp 3919 3919
imp 3946 3947
+ 2111 1
= 3949 17
imp 3950 89
all 3951
imp 3952 89
= 3949 5
imp 3954 89
all 3955
imp 3956 89
imp 108 3957
imp 3953 3958
all 3959
spec 125 981 1484
spec 3960 981 3961
spec 3948 982 3962
spec 92 981 1484
mp 3942 3963 3964
spec 102 981 1484
mp 3906 3965 3966
mp 3906 3938 3967
mp 3870 3901 3968
mp 1429 3865 3969
mp 3635 3970 1484
mp 3650 3971 1484
intro 3972
intro 3973
intro 3974
gen 3975
gen 3976
gen 3977
mp 3671 1484 3978
mp 3686 3979 1484
intro 3980
mp 3689 3698 3981
intro 3982
mp 3692 3697 3983
intro 3984
mp 3695 3696 3985
intro 3986
mp 3589 3590 3987
intro 3988
mp 2309 1484 3989
imp 1643 3566
all 3991
all 3992
all 3993
= 169 1649
imp 3995 89
all 3996
imp 3997 89
+ 1654 17
= 232 3999
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
imp 3998 4004
imp 4005 89
imp 4006 89
imp 3994 4007
imp 4008 89
imp 4009 89
imp 3543 4010
imp 4011 89
imp 4012 89
imp 3536 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
spec 2345 112 1484
imp 1178 3667
all 4020
all 4021
all 4022
imp 4023 3459
imp 4024 89
imp 4025 89
imp 3620 4026
imp 4027 89
imp 4028 89
imp 3605 4029
imp 4030 89
spec 4016 17 1484
= 3699 1639
imp 4033 89
all 4034
imp 4035 89
imp 3919 3883
imp 4036 4037
spec 3896 981 3898
spec 4038 982 4039
mp 1178 4040 1484
mp 3906 4041 3966
mp 1429 3865 4042
mp 3635 4043 1484
mp 3650 4044 1484
intro 4045
intro 4046
intro 4047
gen 4048
gen 4049
gen 4050
mp 4023 1484 4051
mp 3458 4052 1484
intro 4053
mp 4025 3698 4054
intro 4055
mp 4028 3697 4056
intro 4057
mp 4031 4032 4058
intro 4059
mp 4018 4019 4060
intro 4061
mp 2347 1484 4062
* 1434 112
s 4064
= 402 4065
imp 4066 89
all 4067
imp 4068 89
* 1 4065
+ 4070 18
= 127 4071
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 4069 4076
imp 4077 89
= 1370 4065
imp 4079 89
all 4080
imp 4081 89
+ 4070 232
= 127 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 4082 4088
imp 4089 89
* 1687 127
s 4091
= 1780 4092
imp 4093 89
all 4094
imp 4095 89
* 1 4092
+ 4097 732
= 232 4098
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 4096 4103
imp 4104 89
= 7 4092
imp 4106 89
all 4107
imp 4108 89
+ 4097 5
= 232 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 4109 4115
imp 4116 89
= 232 1
imp 4117 4118
imp 4105 4119
* 2121 232
s 4121
= 169 4122
imp 4123 89
all 4124
imp 4125 89
* 1 4122
+ 4127 17
= 732 4128
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
imp 4126 4133
imp 4134 89
= 7 4122
imp 4136 89
all 4137
imp 4138 89
+ 4127 5
= 732 4140
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
imp 4139 4145
imp 4146 89
imp 4147 104
imp 4135 4148
all 4149
= 7 3622
imp 4151 89
all 4152
imp 4153 89
+ 3627 5
= 739 4155
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 4154 4160
imp 4161 89
imp 4162 104
imp 3635 4163
all 4164
all 4165
= 835 333
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 332 4171
imp 4172 89
imp 4173 104
imp 3550 4174
all 4175
all 4176
all 4177
spec 346 112 1484
spec 4178 17 4179
spec 4166 994 4180
spec 4150 127 4181
spec 4120 8 4182
mp 4090 4183 1484
+ 1183 1
= 4185 1183
imp 4186 89
all 4187
imp 4188 89
+ 1095 1
= 4190 1095
imp 4191 89
all 4192
imp 4193 89
* 903 127
s 4195
= 425 4196
imp 4197 89
all 4198
imp 4199 89
* 1 4196
+ 4201 112
= 232 4202
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
imp 4200 4207
imp 4208 89
* 1095 127
s 4210
= 7 4211
imp 4212 89
all 4213
imp 4214 89
* 1 4211
+ 4216 5
= 232 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4215 4222
imp 4223 89
= 3735 4092
imp 4225 89
all 4226
imp 4227 89
+ 4097 135
= 232 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4228 4234
imp 4235 89
imp 4224 4236
imp 4209 4237
imp 4194 4238
+ 982 1
= 4240 982
imp 4241 89
all 4242
imp 4243 89
* 981 232
s 4245
= 169 4246
imp 4247 89
all 4248
imp 4249 89
* 1 4246
+ 4251 17
= 732 4252
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
imp 4250 4257
imp 4258 89
* 982 232
s 4260
= 7 4261
imp 4262 89
all 4263
imp 4264 89
* 1 4261
+ 4266 5
= 732 4267
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 4265 4272
imp 4273 89
= 402 4122
imp 4275 89
all 4276
imp 4277 89
+ 4127 18
= 732 4279
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
imp 4278 4284
imp 4285 89
imp 4274 4286
imp 4259 4287
imp 4244 4288
all 4289
imp 1429 3667
all 4291
all 4292
spec 4293 232 1484
spec 4290 5 4294
spec 4239 1 4295
spec 92 994 1484
mp 4189 4296 4297
mp 3686 4298 1484
mp 3458 4299 1484
mp 4078 4184 4300
mp 2828 4063 4301
intro 4302
mp 3390 3990 4303
intro 4304
mp 3393 3529 4305
intro 4306
mp 3527 3528 4307
intro 4308
mp 3490 1484 4309
intro 4310
gen 4311
mp 3460 3477 4312
intro 4313
dne 4314
mp 3443 1484 4315
intro 4316
gen 4317
mp 3416 3430 4318
intro 4319
dne 4320
intro 4321
mp 1119 1484 1484
intro 4323
intro 4324
mp 1121 1484 4325
intro 4326
dne 4327
mp 1119 4322 4328
intro 4329
mp 1103 1484 1484
intro 4331
intro 4332
mp 1121 1484 4333
intro 4334
dne 4335
mp 1103 4330 4336
intro 4337
mp 1122 1484 1484
intro 4339
intro 4340
mp 1124 1484 4341
intro 4342
dne 4343
mp 1122 4338 4344
intro 4345
mp 379 1484 1484
intro 4347
intro 4348
mp 1124 1484 4349
intro 4350
dne 4351
mp 379 4346 4352
intro 4353
mp 1125 1484 1484
intro 4355
intro 4356
mp 1127 1484 4357
intro 4358
dne 4359
mp 1125 4354 4360
intro 4361
mp 362 1484 1484
intro 4363
intro 4364
mp 1127 1484 4365
intro 4366
dne 4367
mp 362 4362 4368
intro 4369
mp 1128 4370 1484
mp 3399 1484 4371
intro 4372
gen 4373
mp 1130 1484 4374
intro 4375
dne 4376
mp 3388 1484 4377
intro 4378
gen 4379
mp 1133 1484 4380
intro 4381
dne 4382
intro 4383
gen 4384
gen 4385
mp 1229 3387 4386
intro 4387
= 5 0
* 51 17
s 4390
= 231 4391
imp 4392 89
all 4393
imp 4394 89
* 1 4391
+ 4396 127
= 112 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 4395 4402
imp 4403 89
= 7 4391
imp 4405 89
all 4406
imp 4407 89
+ 4396 5
= 112 4409
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
imp 4408 4414
imp 4415 89
imp 4416 3265
imp 4404 4417
= 169 3592
imp 4419 89
all 4420
imp 4421 89
+ 3597 17
= 127 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 4422 4428
imp 4429 89
= 7 3592
imp 4431 89
all 4432
imp 4433 89
+ 3597 5
= 127 4435
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
imp 4434 4440
imp 4441 89
imp 4442 104
imp 4430 4443
all 4444
= 732 321
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 319 4450
imp 4451 89
= 732 333
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 332 4457
imp 4458 89
imp 4459 104
imp 4452 4460
all 4461
all 4462
all 4463
spec 346 5 1484
spec 4464 1 4465
spec 344 0 4466
spec 4445 17 4467
spec 4418 0 4468
mp 1077 4469 1484
mp 362 4470 1484
intro 4471
mp 1077 1484 1484
intro 4473
intro 4474
mp 1079 1484 4475
intro 4476
dne 4477
mp 1077 4472 4478
intro 4479
mp 463 1484 1484
intro 4481
intro 4482
mp 1079 1484 4483
intro 4484
dne 4485
mp 463 4480 4486
intro 4487
mp 1080 1484 1484
intro 4489
intro 4490
mp 1082 1484 4491
intro 4492
dne 4493
mp 1080 4488 4494
intro 4495
mp 1082 1484 4349
intro 4497
dne 4498
mp 379 4496 4499
intro 4500
mp 1083 1484 1484
intro 4502
intro 4503
mp 1085 1484 4504
intro 4505
dne 4506
mp 1083 4501 4507
intro 4508
mp 1085 1484 4365
intro 4510
dne 4511
mp 362 4509 4512
intro 4513
mp 1086 4514 1484
mp 1740 1484 4515
intro 4516
gen 4517
mp 1088 1484 4518
intro 4519
dne 4520
mp 4389 1484 4521
intro 4522
gen 4523
mp 1091 1484 4524
intro 4525
dne 4526
intro 4527
gen 4528
mp 1094 4388 4529
intro 4530
imp 1064 1037
all 4532
imp 1092 89
all 4534
imp 4535 89
ind 1064
spec 4534 0 1484
mp 478 4538 1484
intro 4539
mp 4536 4537 4540
spec 1037 1 1484
intro 4542
gen 4543
mp 4533 4541 4544
mp 1065 4531 4545
intro 4546
imp 1134 89
all 4548
imp 4549 89
imp 1037 4550
all 4551
imp 452 89
all 4553
imp 4554 89
ind 1037
spec 4553 51 1484
mp 498 4557 1484
intro 4558
mp 4555 4556 4559
imp 1862 89
all 4561
imp 4562 89
imp 2451 89
imp 1325 4564
spec 1033 5 1484
spec 4565 1 4566
mp 942 4567 1484
imp 1464 89
all 4569
imp 4570 89
spec 4569 13 1484
mp 1025 1484 1484
intro 4573
intro 4574
mp 1027 1484 4575
intro 4576
dne 4577
mp 1025 4572 4578
intro 4579
mp 4571 1484 4580
intro 4581
gen 4582
mp 1030 4568 4583
intro 4584
dne 4585
mp 4563 1484 4586
intro 4587
gen 4588
mp 1036 1484 4589
intro 4590
dne 4591
intro 4592
gen 4593
mp 4552 4560 4594
mp 1038 4547 4595
intro 4596
= 2518 1436
imp 4598 89
all 4599
imp 4600 89
+ 1441 2516
= 17 4602
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
imp 4601 4607
imp 4608 89
imp 4609 89
imp 1433 4610
imp 4611 89
imp 4612 89
imp 379 4613
imp 4614 89
imp 4615 89
imp 362 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 2419 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
+ 112 732
s 4631
+ 4632 1
= 4633 1689
imp 4634 89
all 4635
imp 4636 89
+ 1694 4631
= 17 4638
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
imp 4637 4643
imp 4644 89
imp 4645 89
imp 1686 4646
imp 4647 89
imp 4648 89
imp 379 4649
imp 4650 89
imp 4651 89
imp 362 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
imp 2478 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
+ 112 739
s 4667
+ 4668 1
= 4669 2123
imp 4670 89
all 4671
imp 4672 89
+ 2128 4667
= 17 4674
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4673 4679
imp 4680 89
imp 4681 89
imp 2120 4682
imp 4683 89
imp 4684 89
imp 379 4685
imp 4686 89
imp 4687 89
imp 362 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
imp 2601 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
spec 4700 1 1484
= 127 355
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 353 4708
imp 4709 89
= 127 372
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
imp 370 4715
imp 4716 89
= 739 321
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 319 4722
imp 4723 89
= 739 393
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 391 4729
imp 4730 89
= 739 411
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 409 4736
imp 4737 89
imp 4731 4738
imp 4724 4739
imp 1138 4740
all 4741
all 4742
all 4743
= 169 1145
imp 4745 89
all 4746
imp 4747 89
+ 1150 17
= 127 4749
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 4748 4754
imp 4755 89
imp 4756 89
imp 4744 4757
imp 4758 89
imp 4759 89
imp 4717 4760
imp 4761 89
imp 4762 89
imp 4710 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
spec 2476 17 1484
= 216 4391
imp 4770 89
all 4771
imp 4772 89
+ 4396 0
= 112 4774
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 4773 4779
imp 4780 89
* 363 17
s 4782
= 364 4783
imp 4784 89
all 4785
imp 4786 89
* 1 4783
+ 4788 51
= 112 4789
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
imp 4787 4794
imp 4795 89
= 169 619
imp 4797 89
all 4798
imp 4799 89
* 1 619
+ 4801 17
= 732 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 4800 4807
imp 4808 89
* 380 232
s 4810
= 7 4811
imp 4812 89
all 4813
imp 4814 89
* 1 4811
+ 4816 5
= 732 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4815 4822
imp 4823 89
* 403 232
s 4825
= 402 4826
imp 4827 89
all 4828
imp 4829 89
* 1 4826
+ 4831 18
= 732 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4830 4837
imp 4838 89
imp 4824 4839
imp 4809 4840
imp 946 4841
all 4842
all 4843
all 4844
imp 4845 3415
imp 4846 89
imp 4847 89
imp 4796 4848
imp 4849 89
imp 4850 89
imp 4781 4851
imp 4852 89
spec 4766 5 1484
mp 4781 1484 1484
mp 4796 1484 1484
= 3699 1174
imp 4857 89
all 4858
imp 4859 89
* 230 732
s 4861
= 425 4862
imp 4863 89
all 4864
imp 4865 89
* 1 4862
+ 4867 112
= 739 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 4866 4873
imp 4874 89
* 912 732
s 4876
= 7 4877
imp 4878 89
all 4879
imp 4880 89
* 1 4877
+ 4882 5
= 739 4883
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
imp 4881 4888
imp 4889 89
* 1104 732
s 4891
= 3735 4892
imp 4893 89
all 4894
imp 4895 89
* 1 4892
+ 4897 135
= 739 4898
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 4896 4903
imp 4904 89
imp 4890 4905
imp 4875 4906
imp 4860 4907
= 3754 1639
imp 4909 89
all 4910
imp 4911 89
* 233 739
s 4913
= 169 4914
imp 4915 89
all 4916
imp 4917 89
* 1 4914
+ 4919 17
= 835 4920
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 4918 4925
imp 4926 89
* 994 739
s 4928
= 7 4929
imp 4930 89
all 4931
imp 4932 89
* 1 4929
+ 4934 5
= 835 4935
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
imp 4933 4940
imp 4941 89
* 995 739
s 4943
= 402 4944
imp 4945 89
all 4946
imp 4947 89
* 1 4944
+ 4949 18
= 835 4950
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 4948 4955
imp 4956 89
imp 4942 4957
imp 4927 4958
imp 4912 4959
all 4960
* 253 835
s 4962
= 169 4963
imp 4964 89
all 4965
imp 4966 89
* 1 4963
+ 4968 17
= 868 4969
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
imp 4967 4974
imp 4975 89
* 380 835
s 4977
= 7 4978
imp 4979 89
all 4980
imp 4981 89
* 1 4978
+ 4983 5
= 868 4984
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 4982 4989
imp 4990 89
* 403 835
s 4992
= 402 4993
imp 4994 89
all 4995
imp 4996 89
* 1 4993
+ 4998 18
= 868 4999
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 4997 5004
imp 5005 89
imp 4991 5006
imp 4976 5007
imp 2313 5008
all 5009
all 5010
spec 5011 17 1484
spec 4961 5 5012
spec 4908 1 5013
+ 835 1
= 5015 981
imp 5016 89
all 5017
imp 5018 89
= 3699 868
imp 5020 89
all 5021
imp 5022 89
= 3866 5
imp 5024 89
all 5025
imp 5026 89
imp 5027 3883
imp 5023 5028
spec 3896 739 3898
spec 5029 903 5030
mp 946 5031 1484
spec 102 739 1484
mp 5019 5032 5033
mp 1264 5014 5034
mp 4809 5035 1484
mp 4824 5036 1484
intro 5037
intro 5038
intro 5039
gen 5040
gen 5041
gen 5042
mp 4845 1484 5043
mp 3414 5044 1484
intro 5045
mp 4847 4856 5046
intro 5047
mp 4850 4855 5048
intro 5049
mp 4853 4854 5050
intro 5051
mp 4768 4769 5052
intro 5053
mp 2478 1484 5054
= 169 1425
imp 5056 89
all 5057
imp 5058 89
imp 748 299
imp 5059 5060
all 5061
all 5062
imp 5063 89
imp 4645 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
= 169 1678
imp 5072 89
all 5073
imp 5074 89
imp 5075 845
all 5076
all 5077
imp 5078 89
imp 2163 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 877 299
imp 828 5088
all 5089
all 5090
imp 5091 89
imp 824 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
all 5100
= 1638 837
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
imp 834 5106
imp 5107 89
imp 5108 299
imp 828 5109
all 5110
all 5111
imp 5112 89
imp 824 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
all 5121
all 5122
spec 860 17 1484
spec 5123 5 5124
spec 5101 912 5125
spec 5087 1751 5126
+ 127 739
s 5128
+ 5129 1
= 5130 2123
imp 5131 89
all 5132
imp 5133 89
+ 2128 5128
= 17 5135
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 5134 5140
imp 5141 89
imp 5142 89
imp 2120 5143
imp 5144 89
imp 5145 89
imp 379 5146
imp 5147 89
imp 5148 89
imp 362 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 3812 420
all 5158
all 5159
all 5160
+ 232 835
s 5162
+ 5163 1
s 1425
* 5165 5
s 5166
= 5164 5167
imp 5168 89
all 5169
imp 5170 89
* 1 5167
+ 5172 5162
= 17 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5171 5178
imp 5179 89
imp 5180 89
imp 5161 5181
imp 5182 89
imp 5183 89
imp 379 5184
imp 5185 89
imp 5186 89
imp 362 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
= 112 355
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
imp 353 5200
imp 5201 89
= 112 372
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 370 5207
imp 5208 89
= 732 393
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 391 5214
imp 5215 89
= 732 411
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 409 5221
imp 5222 89
imp 5216 5223
imp 4452 5224
imp 2116 5225
all 5226
all 5227
all 5228
= 112 5135
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5134 5234
imp 5235 89
imp 5236 89
imp 5229 5237
imp 5238 89
imp 5239 89
imp 5209 5240
imp 5241 89
imp 5242 89
imp 5202 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
spec 5193 5 1484
spec 5246 1 1484
* 51 127
s 5251
= 216 5252
imp 5253 89
all 5254
imp 5255 89
* 1 5252
+ 5257 0
= 232 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5256 5263
imp 5264 89
= 216 1095
imp 5266 89
all 5267
imp 5268 89
= 216 982
imp 5270 89
all 5271
imp 5272 89
* 51 232
s 5274
= 7 5275
imp 5276 89
all 5277
imp 5278 89
* 1 5275
+ 5280 5
= 732 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 5279 5286
imp 5287 89
imp 5288 4416
imp 5273 5289
spec 5062 0 1484
spec 5290 0 5291
spec 482 1143 1484
mp 5269 5292 5293
mp 5265 5294 1484
mp 362 1484 5295
* 363 127
s 5297
= 364 5298
imp 5299 89
all 5300
imp 5301 89
* 1 5298
+ 5303 51
= 232 5304
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 5302 5309
imp 5310 89
= 364 1095
imp 5312 89
all 5313
imp 5314 89
= 364 982
imp 5316 89
all 5317
imp 5318 89
* 363 232
s 5320
= 7 5321
imp 5322 89
all 5323
imp 5324 89
* 1 5321
+ 5326 5
= 732 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5325 5332
imp 5333 89
= 7 4783
imp 5335 89
all 5336
imp 5337 89
+ 4788 5
= 112 5339
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
imp 5338 5344
imp 5345 89
imp 5334 5346
imp 5319 5347
spec 5062 51 1484
spec 5348 51 5349
= 216 903
imp 5351 89
all 5352
imp 5353 89
= 364 6
imp 5355 89
all 5356
imp 5357 89
imp 220 5358
spec 175 51 1484
spec 5359 1143 5360
spec 482 732 1484
mp 5354 5361 5362
mp 5315 5350 5363
mp 5311 5364 1484
mp 379 1484 5365
= 17 868
imp 5367 89
* 403 739
s 5369
= 402 5370
imp 5371 89
all 5372
imp 5373 89
* 1 5370
+ 5375 18
= 835 5376
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
imp 5374 5381
imp 5382 89
+ 403 1
= 5384 1678
imp 5385 89
all 5386
imp 5387 89
+ 1104 1
= 5389 2112
imp 5390 89
all 5391
imp 5392 89
* 1104 835
s 5394
= 7 5395
imp 5396 89
all 5397
imp 5398 89
* 1 5395
+ 5400 5
= 868 5401
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
imp 5399 5406
imp 5407 89
* 1104 232
s 5409
= 7 5410
imp 5411 89
all 5412
imp 5413 89
* 1 5410
+ 5415 5
= 732 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5414 5421
imp 5422 89
imp 5408 5423
imp 5393 5424
= 169 3808
imp 5426 89
all 5427
imp 5428 89
* 168 868
s 5430
= 7 5431
imp 5432 89
all 5433
imp 5434 89
* 1 5431
+ 5436 5
= 1638 5437
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
imp 5435 5442
imp 5443 89
imp 5444 748
imp 5429 5445
all 5446
spec 5447 3897 1484
spec 5425 8 5448
= 5389 6
imp 5450 89
all 5451
imp 5452 89
imp 3883 5453
spec 175 3897 1484
spec 5454 1174 5455
mp 1643 5456 1484
mp 5388 5449 5457
* 380 739
s 5459
= 7 5460
imp 5461 89
all 5462
imp 5463 89
* 1 5460
+ 5465 5
= 835 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 5464 5471
imp 5472 89
* 253 739
s 5474
= 169 5475
imp 5476 89
all 5477
imp 5478 89
* 1 5475
+ 5480 17
= 835 5481
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
imp 5479 5486
imp 5487 89
= 3699 2111
imp 5489 89
all 5490
imp 5491 89
* 230 835
s 5493
= 425 5494
imp 5495 89
all 5496
imp 5497 89
* 1 5494
+ 5499 112
= 868 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5498 5505
imp 5506 89
* 912 835
s 5508
= 7 5509
imp 5510 89
all 5511
imp 5512 89
* 1 5509
+ 5514 5
= 868 5515
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
imp 5513 5520
imp 5521 89
= 3735 5395
imp 5523 89
all 5524
imp 5525 89
+ 5400 135
= 868 5527
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 5526 5532
imp 5533 89
imp 5522 5534
imp 5507 5535
imp 5492 5536
= 3754 2789
imp 5538 89
all 5539
imp 5540 89
* 233 868
s 5542
= 169 5543
imp 5544 89
all 5545
imp 5546 89
* 1 5543
+ 5548 17
= 1638 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 5547 5554
imp 5555 89
* 994 868
s 5557
= 7 5558
imp 5559 89
all 5560
imp 5561 89
* 1 5558
+ 5563 5
= 1638 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5562 5569
imp 5570 89
* 995 868
s 5572
= 402 5573
imp 5574 89
all 5575
imp 5576 89
* 1 5573
+ 5578 18
= 1638 5579
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
imp 5577 5584
imp 5585 89
imp 5571 5586
imp 5556 5587
imp 5541 5588
all 5589
* 253 1638
s 5591
= 169 5592
imp 5593 89
all 5594
imp 5595 89
* 1 5592
+ 5597 17
= 2110 5598
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
imp 5596 5603
imp 5604 89
* 380 1638
s 5606
= 7 5607
imp 5608 89
all 5609
imp 5610 89
* 1 5607
+ 5612 5
= 2110 5613
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 5611 5618
imp 5619 89
* 403 1638
s 5621
= 402 5622
imp 5623 89
all 5624
imp 5625 89
* 1 5622
+ 5627 18
= 2110 5628
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
imp 5626 5633
imp 5634 89
imp 5620 5635
imp 5605 5636
imp 2910 5637
all 5638
all 5639
spec 5640 17 1484
spec 5590 5 5641
spec 5537 1 5642
mp 1643 5643 1484
= 425 1678
imp 5645 89
all 5646
imp 5647 89
all 5447
s 2906
= 169 5650
imp 5651 89
all 5652
imp 5653 89
* 168 1638
s 5655
= 7 5656
imp 5657 89
all 5658
imp 5659 89
* 1 5656
+ 5661 5
= 2110 5662
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
imp 5660 5667
imp 5668 89
imp 5669 844
imp 5654 5670
all 5671
all 5672
= 231 2112
imp 5674 89
all 5675
imp 5676 89
* 230 232
s 5678
= 7 5679
imp 5680 89
all 5681
imp 5682 89
* 1 5679
+ 5684 5
= 732 5685
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 5683 5690
imp 5691 89
= 7 5494
imp 5693 89
all 5694
imp 5695 89
+ 5499 5
= 868 5697
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 5696 5702
imp 5703 89
imp 5692 5704
imp 5677 5705
imp 5673 5706
s 3125
= 169 5708
imp 5709 89
all 5710
imp 5711 89
* 168 2110
s 5713
= 7 5714
imp 5715 89
all 5716
imp 5717 89
* 1 5714
+ 5719 5
= 2750 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
imp 5718 5725
imp 5726 89
imp 5727 877
imp 5712 5728
all 5729
all 5730
imp 748 5444
imp 5429 5732
imp 5731 5733
all 5734
* 168 2750
s 5736
= 7 5737
imp 5738 89
all 5739
imp 5740 89
* 1 5737
+ 5742 5
= 2867 5743
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
imp 5741 5748
imp 5749 89
imp 5750 5444
imp 731 5751
all 5752
all 5753
imp 844 5669
imp 885 5755
imp 5754 5756
all 5757
all 5758
* 168 2867
s 5760
= 7 5761
imp 5762 89
all 5763
imp 5764 89
* 1 5761
+ 5766 5
= 3055 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 5765 5772
imp 5773 89
= 2110 741
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
imp 738 5779
imp 5780 89
imp 5774 5781
imp 731 5782
all 5783
all 5784
= 868 789
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 787 5790
imp 5791 89
imp 5792 5727
imp 885 5793
imp 5785 5794
all 5795
all 5796
all 5797
* 168 3055
s 5799
= 7 5800
imp 5801 89
all 5802
imp 5803 89
v n15
* 1 5800
+ 5806 5
= 5805 5807
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 5804 5812
imp 5813 89
imp 5814 748
imp 731 5815
all 5816
all 5817
imp 892 5750
imp 885 5819
imp 5818 5820
all 5821
all 5822
all 5823
all 5824
v n16
= 5826 870
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
imp 867 5831
imp 5832 89
imp 5833 748
imp 731 5834
all 5835
all 5836
= 3055 741
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
imp 738 5842
imp 5843 89
imp 892 5844
imp 885 5845
imp 5837 5846
all 5847
all 5848
all 5849
all 5850
all 5851
spec 901 739 1484
spec 5852 732 5853
spec 5825 127 5854
spec 5798 112 5855
spec 5759 1425 5856
spec 5735 17 5857
spec 5707 5 5858
mp 5649 5859 1484
= 425 380
imp 5861 89
all 5862
imp 5863 89
= 231 912
imp 5865 89
all 5866
imp 5867 89
= 231 5
imp 5869 89
all 5870
imp 5871 89
imp 3883 5872
imp 5868 5873
= 1370 17
imp 5875 89
all 5876
imp 5877 89
= 1370 5
imp 5879 89
all 5880
imp 5881 89
imp 108 5882
imp 5878 5883
all 5884
spec 125 168 1484
spec 5885 3897 5886
spec 5874 1425 5887
spec 102 168 1484
mp 5864 5888 5889
mp 1682 5890 1484
mp 5648 5860 5891
mp 328 5892 1484
mp 5488 5644 5893
= 3699 2112
imp 5895 89
all 5896
imp 5897 89
* 912 232
s 5899
= 7 5900
imp 5901 89
all 5902
imp 5903 89
* 1 5900
+ 5905 5
= 732 5906
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
imp 5904 5911
imp 5912 89
imp 5913 5522
imp 5898 5914
imp 5673 5915
spec 5735 168 5857
spec 5916 1 5917
mp 5649 5918 1484
mp 1682 5919 1484
mp 400 5920 1484
mp 5473 5894 5921
mp 5383 5458 5922
intro 5923
= 425 1638
imp 5925 89
all 5926
imp 5927 89
= 3699 6
imp 5929 89
all 5930
imp 5931 89
imp 5872 5932
spec 175 168 1484
spec 5933 868 5934
= 113 1638
imp 5936 89
all 5937
imp 5938 89
imp 3265 89
imp 5940 5872
imp 781 5941
spec 210 17 1484
spec 5942 868 5943
= 425 1639
imp 5945 89
all 5946
imp 5947 89
= 231 6
imp 5949 89
all 5950
imp 5951 89
imp 5952 781
spec 548 17 1484
spec 5953 868 5954
imp 5932 5872
spec 548 168 1484
spec 5956 1174 5957
mp 1682 5958 1484
mp 5948 5955 5959
mp 5939 5944 5960
mp 5368 5961 1484
mp 5928 5935 5962
mp 1643 5924 5963
mp 418 1484 5964
intro 5965
s 2963
+ 5967 1
s 1972
* 5969 232
s 5970
= 5968 5971
imp 5972 89
all 5973
imp 5974 89
* 1 5971
+ 5976 2963
= 732 5977
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
imp 5975 5982
imp 5983 89
subst 1752 17 868 1484 1980
+ 5 17
s 5986
+ 5987 1
s 2112
* 5989 232
s 5990
= 5988 5991
imp 5992 89
all 5993
imp 5994 89
* 1 5991
+ 5996 5986
= 732 5997
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
imp 5995 6002
imp 6003 89
* 1639 127
s 6005
= 169 6006
imp 6007 89
all 6008
imp 6009 89
* 1 6006
+ 6011 17
= 232 6012
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
imp 6010 6017
imp 6018 89
= 1780 6006
imp 6020 89
all 6021
imp 6022 89
+ 6011 732
= 232 6024
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 6023 6029
imp 6030 89
* 2111 232
s 6032
= 1808 6033
imp 6034 89
all 6035
imp 6036 89
* 1 6033
+ 6038 739
= 732 6039
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 6037 6044
imp 6045 89
= 7 6033
imp 6047 89
all 6048
imp 6049 89
+ 6038 5
= 732 6051
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 6050 6056
imp 6057 89
imp 6058 2962
imp 6046 6059
* 2789 732
s 6061
= 169 6062
imp 6063 89
all 6064
imp 6065 89
* 1 6062
+ 6067 17
= 739 6068
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
imp 6066 6073
imp 6074 89
= 7 6062
imp 6076 89
all 6077
imp 6078 89
+ 6067 5
= 739 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 6079 6085
imp 6086 89
imp 6087 104
imp 6075 6088
all 6089
= 7 5475
imp 6091 89
all 6092
imp 6093 89
+ 5480 5
= 835 6095
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 6094 6100
imp 6101 89
imp 6102 104
imp 5488 6103
all 6104
all 6105
= 868 321
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 319 6111
imp 6112 89
= 868 333
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 332 6118
imp 6119 89
imp 6120 104
imp 6113 6121
all 6122
all 6123
all 6124
spec 346 127 1484
spec 6125 112 6126
spec 6106 868 6127
spec 6090 232 6128
spec 6060 5 6129
* 1639 739
s 6131
= 1780 6132
imp 6133 89
all 6134
imp 6135 89
* 1 6132
+ 6137 732
= 835 6138
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
imp 6136 6143
imp 6144 89
= 3915 1678
imp 6146 89
all 6147
imp 6148 89
= 3949 2112
imp 6150 89
all 6151
imp 6152 89
* 2111 835
s 6154
= 7 6155
imp 6156 89
all 6157
imp 6158 89
* 1 6155
+ 6160 5
= 868 6161
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
imp 6159 6166
imp 6167 89
imp 6168 6058
imp 6153 6169
spec 5447 868 1484
spec 6170 232 6171
= 3949 2111
imp 6173 89
all 6174
imp 6175 89
imp 3957 3957
imp 6176 6177
+ 2789 1
= 6179 17
imp 6180 89
all 6181
imp 6182 89
= 6179 5
imp 6184 89
all 6185
imp 6186 89
imp 108 6187
imp 6183 6188
all 6189
spec 125 1174 1484
spec 6190 1174 6191
spec 6178 1425 6192
spec 92 1174 1484
mp 3946 6193 6194
spec 102 1174 1484
mp 6149 6195 6196
mp 6149 6172 6197
mp 6145 6198 1484
mp 6031 6130 6199
* 6 232
s 6201
= 425 6202
imp 6203 89
all 6204
imp 6205 89
* 1 6202
+ 6207 112
= 732 6208
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
imp 6206 6213
imp 6214 89
subst 6215 17 868 1484 1484
mp 6019 6200 6216
+ 739 5
s 6218
+ 6219 1
= 6220 5991
imp 6221 89
all 6222
imp 6223 89
+ 5996 6218
= 732 6225
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
imp 6224 6230
imp 6231 89
* 1678 127
s 6233
= 7 6234
imp 6235 89
all 6236
imp 6237 89
* 1 6234
+ 6239 5
= 232 6240
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
imp 6238 6245
imp 6246 89
= 3902 6234
imp 6248 89
all 6249
imp 6250 89
+ 6239 868
= 232 6252
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
imp 6251 6257
imp 6258 89
* 2112 232
s 6260
= 3915 6261
imp 6262 89
all 6263
imp 6264 89
* 1 6261
+ 6266 1638
= 732 6267
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 6265 6272
imp 6273 89
= 7 6261
imp 6275 89
all 6276
imp 6277 89
+ 6266 5
= 732 6279
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 6278 6284
imp 6285 89
= 868 1
imp 6286 6287
imp 6274 6288
* 3808 732
s 6290
= 169 6291
imp 6292 89
all 6293
imp 6294 89
* 1 6291
+ 6296 17
= 739 6297
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 6295 6302
imp 6303 89
= 7 6291
imp 6305 89
all 6306
imp 6307 89
+ 6296 5
= 739 6309
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
imp 6308 6314
imp 6315 89
imp 6316 104
imp 6304 6317
all 6318
spec 6106 1174 6127
spec 6319 835 6320
spec 6289 1 6321
* 1678 739
s 6323
= 3902 6324
imp 6325 89
all 6326
imp 6327 89
* 1 6324
+ 6329 868
= 835 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6328 6335
imp 6336 89
+ 1678 1
= 6338 1678
imp 6339 89
all 6340
imp 6341 89
+ 2112 1
= 6343 2112
imp 6344 89
all 6345
imp 6346 89
* 2112 835
s 6348
= 7 6349
imp 6350 89
all 6351
imp 6352 89
* 1 6349
+ 6354 5
= 868 6355
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
imp 6353 6360
imp 6361 89
imp 6362 6286
imp 6347 6363
spec 5447 1174 1484
spec 6364 835 6365
spec 92 1425 1484
mp 6342 6366 6367
mp 6337 6368 1484
mp 6259 6322 6369
* 1972 232
s 6371
= 169 6372
imp 6373 89
all 6374
imp 6375 89
* 1 6372
+ 6377 17
= 732 6378
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 6376 6383
imp 6384 89
subst 6385 17 868 1484 1484
mp 6247 6370 6386
subst 6232 835 1 6387 1484
subst 6004 232 5 6217 6388
subst 5984 868 17 5985 6389
mp 418 1484 6390
intro 6391
mp 5368 5966 6392
intro 6393
dne 6394
intro 6395
intro 6396
intro 6397
gen 6398
gen 6399
gen 6400
mp 1686 1484 6401
mp 4645 6402 1484
intro 6403
mp 4648 5366 6404
intro 6405
mp 4651 5296 6406
intro 6407
mp 4654 5250 6408
intro 6409
mp 5248 5249 6410
intro 6411
intro 6412
mp 5063 1484 1484
intro 6414
intro 6415
mp 5065 1484 6416
intro 6417
dne 6418
mp 5063 6413 6419
intro 6420
mp 4645 1484 1484
intro 6422
intro 6423
mp 5065 1484 6424
intro 6425
dne 6426
mp 4645 6421 6427
intro 6428
mp 5066 6429 1484
mp 5195 1484 6430
intro 6431
gen 6432
mp 5068 1484 6433
intro 6434
dne 6435
mp 5157 1484 6436
intro 6437
gen 6438
mp 5071 5127 6439
intro 6440
dne 6441
mp 4660 5055 6442
intro 6443
mp 4663 4703 6444
intro 6445
mp 4702 1484 6446
intro 6447
gen 6448
mp 3416 3430 6449
intro 6450
dne 6451
intro 6452
mp 927 1484 1484
intro 6454
intro 6455
mp 929 1484 6456
intro 6457
dne 6458
mp 927 6453 6459
intro 6460
mp 911 1484 1484
intro 6462
intro 6463
mp 929 1484 6464
intro 6465
dne 6466
mp 911 6461 6467
intro 6468
mp 930 1484 1484
intro 6470
intro 6471
mp 932 1484 6472
intro 6473
dne 6474
mp 930 6469 6475
intro 6476
mp 932 1484 4349
intro 6478
dne 6479
mp 379 6477 6480
intro 6481
mp 933 1484 1484
intro 6483
intro 6484
mp 935 1484 6485
intro 6486
dne 6487
mp 933 6482 6488
intro 6489
mp 935 1484 4365
intro 6491
dne 6492
mp 362 6490 6493
intro 6494
mp 936 6495 1484
mp 4666 1484 6496
intro 6497
gen 6498
mp 938 1484 6499
intro 6500
dne 6501
mp 4630 1484 6502
intro 6503
gen 6504
mp 941 1484 6505
intro 6506
dne 6507
intro 6508
gen 6509
gen 6510
mp 1034 4597 6511
intro 6512
imp 6102 89
all 6514
imp 877 89
all 6516
imp 6517 89
= 1638 292
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
imp 290 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
all 6528
spec 520 732 1484
spec 6529 232 6530
spec 6518 5 6531
= 7 619
imp 6533 89
all 6534
imp 6535 89
+ 4801 5
= 732 6537
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
imp 6536 6542
imp 6543 89
= 169 4862
imp 6545 89
all 6546
imp 6547 89
+ 4867 17
= 739 6549
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
imp 6548 6554
imp 6555 89
= 7 4862
imp 6557 89
all 6558
imp 6559 89
+ 4867 5
= 739 6561
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
imp 6560 6566
imp 6567 89
imp 6568 104
imp 6556 6569
= 7 4914
imp 6571 89
all 6572
imp 6573 89
+ 4919 5
= 835 6575
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 6574 6580
imp 6581 89
imp 6582 104
imp 4927 6583
all 6584
= 7 4963
imp 6586 89
all 6587
imp 6588 89
+ 4968 5
= 868 6590
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
imp 6589 6595
imp 6596 89
imp 6597 104
imp 4976 6598
all 6599
all 6600
= 1638 321
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 319 6606
imp 6607 89
= 1638 333
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 332 6613
imp 6614 89
imp 6615 104
imp 6608 6616
all 6617
all 6618
all 6619
spec 346 232 1484
spec 6620 127 6621
spec 6601 17 6622
spec 6585 1 6623
spec 6570 5 6624
= 425 127
imp 6626 89
all 6627
imp 6628 89
= 231 232
imp 6630 89
all 6631
imp 6632 89
imp 5704 6568
imp 6633 6634
imp 5444 844
imp 828 6636
all 6637
spec 6638 17 1484
spec 6635 1 6639
mp 6629 6640 1484
mp 6102 6641 1484
mp 6544 6625 6642
mp 4809 6643 1484
subst 5704 1 5 6644 1484
mp 5488 1484 6645
intro 6646
gen 6647
mp 6515 6532 6648
intro 6649
dne 6650
intro 6651
intro 6652
intro 6653
gen 6654
gen 6655
gen 6656
gen 6657
gen 6658
gen 6659
gen 6660
mp 902 6513 6661
intro 6662
imp 603 564
imp 220 6664
all 6665
+ 232 17
+ 6667 1
= 6668 5
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
imp 6666 6673
imp 6674 89
imp 6675 89
imp 220 6676
imp 6677 89
imp 6678 89
all 6679
+ 2240 1
= 6681 5
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
imp 567 6686
imp 6687 89
imp 6688 89
imp 220 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
spec 577 113 1484
spec 6694 5 6695
= 169 739
imp 6697 89
all 6698
imp 6699 89
imp 6700 5088
all 6701
all 6702
imp 6703 89
imp 1241 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 844 796
imp 828 6713
all 6714
all 6715
imp 6716 89
all 6717
+ 232 1
= 6719 5
imp 6720 89
all 6721
imp 6722 89
= 8 232
imp 6724 89
all 6725
imp 6726 89
imp 6727 564
imp 220 6728
all 6729
+ 732 1
= 6731 5
imp 6732 89
all 6733
imp 6734 89
imp 877 796
imp 6700 6736
all 6737
all 6738
imp 6739 89
all 6740
imp 6741 89
imp 6735 6742
imp 6730 6743
imp 220 6744
+ 739 1
= 6746 5
imp 6747 89
all 6748
imp 6749 89
imp 5444 796
imp 731 6751
all 6752
all 6753
imp 6754 89
all 6755
imp 6756 89
imp 6750 6757
imp 567 6758
imp 220 6759
all 6760
= 5015 5
imp 6762 89
all 6763
imp 6764 89
imp 5781 796
imp 731 6766
all 6767
all 6768
imp 6769 89
all 6770
imp 6771 89
imp 6765 6772
imp 567 6773
imp 220 6774
all 6775
all 6776
spec 809 127 1484
spec 6777 112 6778
spec 6761 17 6779
spec 6745 1 6780
mp 220 6781 1484
mp 6666 6782 1484
= 6719 6667
imp 6784 89
all 6785
imp 6786 89
= 6731 2240
imp 6788 89
all 6789
imp 6790 89
imp 6685 6735
imp 6791 6792
= 6746 17
imp 6794 89
all 6795
imp 6796 89
imp 108 6750
imp 6797 6798
all 6799
spec 125 127 1484
spec 6800 1749 6801
spec 6793 1 6802
= 1749 1749
spec 6785 5 1484
refl 1749
law 6806
mp 6804 6805 6807
intro 6808
mp 6787 6803 6809
mp 6672 6810 1484
mp 6723 6783 6811
= 169 835
imp 6813 89
all 6814
imp 6815 89
imp 5444 299
imp 6816 6817
all 6818
all 6819
imp 6820 89
imp 1382 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
* 233 112
s 6830
= 231 6831
imp 6832 89
all 6833
imp 6834 89
* 1 6831
+ 6836 127
= 5 6837
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 6835 6842
imp 6843 89
= 7 616
imp 6845 89
all 6846
imp 6847 89
* 1 616
+ 6849 5
= 127 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6848 6855
imp 6856 89
= 112 6850
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 6848 6862
imp 6863 89
imp 6857 6864
imp 6700 6865
all 6866
all 6867
imp 6868 89
imp 6844 6869
imp 6870 89
imp 6871 89
all 6872
imp 6727 651
imp 220 6874
all 6875
= 8 732
imp 6877 89
all 6878
imp 6879 89
imp 6880 717
imp 220 6881
all 6882
* 1143 127
s 6884
= 169 6885
imp 6886 89
all 6887
imp 6888 89
* 1 6885
+ 6890 17
= 5 6891
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 6889 6896
imp 6897 89
= 232 741
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
imp 738 6903
imp 6904 89
imp 6905 755
imp 6816 6906
all 6907
all 6908
imp 6909 89
imp 6898 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 560 6915
imp 6883 6916
imp 713 6917
imp 560 607
imp 220 6919
all 6920
= 5 4802
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 4800 6926
imp 6927 89
= 732 837
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 834 6933
imp 6934 89
= 112 837
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 834 6940
imp 6941 89
imp 6935 6942
imp 731 6943
all 6944
all 6945
imp 6946 89
imp 6928 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 603 6952
imp 6921 6953
imp 599 6954
all 6955
spec 771 1 1484
spec 770 5 6957
spec 6956 112 6958
spec 6918 17 6959
mp 525 6960 1484
mp 6876 6961 1484
= 6681 17
imp 6963 89
all 6964
imp 6965 89
= 113 2240
imp 6967 89
all 6968
imp 6969 89
+ 739 127
= 128 6971
imp 6972 89
all 6973
imp 6974 89
+ 6971 1
= 6976 5
imp 6977 89
all 6978
imp 6979 89
imp 6980 781
imp 6975 6981
= 6719 17
imp 6983 89
all 6984
imp 6985 89
imp 108 6723
imp 6986 6987
all 6988
spec 125 17 1484
spec 6989 6667 6990
spec 6982 5 6991
+ 17 232
= 6993 6667
spec 6968 232 1484
= 113 1751
spec 15 17 1484
spec 6996 232 6997
mp 6994 6995 6998
intro 6999
mp 6970 6992 7000
mp 6966 7001 1484
mp 117 6962 7002
= 169 868
imp 7004 89
all 7005
imp 7006 89
imp 5669 299
imp 7007 7008
all 7009
all 7010
imp 7011 89
imp 2197 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
spec 7018 1 1484
imp 877 6864
imp 6700 7022
all 7023
all 7024
imp 7025 89
imp 6844 7026
imp 7027 89
spec 6824 17 1484
mp 6844 1484 1484
= 425 835
imp 7031 89
all 7032
imp 7033 89
= 232 4155
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
imp 4154 7039
imp 7040 89
= 127 4155
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
imp 4154 7046
imp 7047 89
imp 7041 7048
imp 7034 7049
= 232 837
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 834 7055
imp 7056 89
imp 6935 7057
imp 7007 7058
all 7059
spec 7060 5 1484
spec 7050 1 7061
mp 6700 7062 1484
= 7 3814
imp 7064 89
all 7065
imp 7066 89
+ 3819 5
= 1638 7068
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 7067 7073
imp 7074 89
imp 7075 7041
imp 7034 7076
imp 5669 6935
imp 7007 7078
all 7079
spec 7080 5 1484
spec 7077 1 7081
mp 6700 7082 1484
mp 877 7083 1484
mp 6857 7063 7084
intro 7085
intro 7086
gen 7087
gen 7088
mp 7025 7030 7089
intro 7090
mp 7028 7029 7091
intro 7092
mp 6826 7021 7093
intro 7094
intro 7095
mp 6868 1484 1484
intro 7097
intro 7098
mp 6870 1484 7099
intro 7100
dne 7101
mp 6868 7096 7102
intro 7103
intro 7030
intro 7105
mp 6870 1484 7106
intro 7107
dne 7108
mp 6844 7104 7109
intro 7110
mp 6871 7111 1484
mp 7020 1484 7112
intro 7113
gen 7114
mp 6873 7003 7115
intro 7116
dne 7117
mp 6829 1484 7118
intro 7119
gen 7120
mp 6718 6812 7121
intro 7122
dne 7123
intro 7124
mp 6672 1484 1484
intro 7126
intro 7127
mp 6674 1484 7128
intro 7129
dne 7130
mp 6672 7125 7131
intro 7132
mp 6666 1484 1484
intro 7134
intro 7135
mp 6674 1484 7136
intro 7137
dne 7138
mp 6666 7133 7139
intro 7140
mp 6675 1484 1484
intro 7142
intro 7143
mp 6677 1484 7144
intro 7145
dne 7146
mp 6675 7141 7147
intro 7148
mp 220 1484 1484
intro 7150
intro 7151
mp 6677 1484 7152
intro 7153
dne 7154
mp 220 7149 7155
intro 7156
mp 6678 7157 1484
mp 6712 1484 7158
intro 7159
gen 7160
mp 6680 6696 7161
intro 7162
dne 7163
gen 7164
gen 7165
gen 7166
gen 7167
mp 861 6663 7168
intro 7169
= 169 127
imp 7171 89
all 7172
imp 7173 89
imp 844 6864
imp 7174 7175
all 7176
all 7177
imp 7178 89
all 7179
imp 7180 89
imp 560 7181
all 7182
= 25 17
imp 7184 89
all 7185
imp 7186 89
spec 7182 5 1484
spec 92 5 1484
mp 7187 7188 7189
intro 7190
= 169 230
imp 7192 89
all 7193
imp 7194 89
imp 7195 7175
all 7196
all 7197
imp 7198 89
all 7199
imp 7200 89
imp 658 7201
imp 7182 7202
all 7203
= 2 17
imp 7205 89
all 7206
imp 7207 89
= 169 0
imp 7209 89
all 7210
imp 7211 89
imp 7212 797
all 7213
all 7214
imp 7215 89
all 7216
imp 7217 89
imp 7208 7218
ind 7182
= 732 6850
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 6848 7225
imp 7226 89
= 0 292
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 290 7232
imp 7233 89
imp 7227 7234
imp 7212 7235
all 7236
all 7237
spec 7216 0 1484
= 169 17
imp 7240 89
all 7241
imp 7242 89
spec 181 5 1484
= 425 0
imp 7245 89
all 7246
imp 7247 89
= 425 5
imp 7249 89
all 7250
imp 7251 89
imp 97 7252
imp 7248 7253
= 231 17
imp 7255 89
all 7256
imp 7257 89
imp 108 5872
imp 7258 7259
all 7260
spec 125 6 1484
spec 7261 0 7262
spec 7254 5 7263
mp 7212 7264 1484
spec 97 5 1484
mp 7208 7265 7266
mp 7243 7244 7267
intro 7268
dne 7269
intro 7270
intro 7271
gen 7272
gen 7273
mp 7238 7239 7274
intro 7275
intro 7276
mp 7219 7220 7277
mp 560 1484 1484
= 169 233
imp 7280 89
all 7281
imp 7282 89
imp 877 755
imp 7283 7284
all 7285
all 7286
imp 7287 89
all 7288
imp 7289 89
imp 4162 89
all 7291
imp 844 89
all 7293
imp 7294 89
= 868 292
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
imp 290 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
all 7305
spec 520 232 1484
spec 7306 127 7307
spec 7295 5 7308
= 169 1143
imp 7310 89
all 7311
imp 7312 89
imp 5444 6942
imp 7313 7314
all 7315
all 7316
imp 7317 89
all 7318
imp 7319 89
= 169 5679
imp 7321 89
all 7322
imp 7323 89
+ 5684 17
= 5 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 7324 7330
imp 7331 89
imp 7057 6942
imp 828 7333
all 7334
all 7335
imp 7336 89
imp 7332 7337
imp 7338 89
imp 7339 89
all 7340
= 216 232
imp 7342 89
all 7343
imp 7344 89
= 59 732
imp 7346 89
all 7347
imp 7348 89
imp 6727 7349
imp 220 7350
all 7351
* 233 732
s 7353
= 169 7354
imp 7355 89
all 7356
imp 7357 89
* 1 7354
+ 7359 17
= 5 7360
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 7358 7365
imp 7366 89
= 732 870
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 867 7372
imp 7373 89
= 112 870
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
imp 867 7379
imp 7380 89
imp 7374 7381
imp 6700 7382
all 7383
all 7384
imp 7385 89
imp 7367 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 6727 7391
imp 7352 7392
imp 7345 7393
= 216 732
imp 7395 89
all 7396
imp 7397 89
= 59 739
imp 7399 89
all 7400
imp 7401 89
imp 560 7402
imp 220 7403
all 7404
= 5 5481
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 5479 7410
imp 7411 89
= 739 5437
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
imp 5435 7417
imp 7418 89
= 112 5437
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 5435 7424
imp 7425 89
imp 7419 7426
imp 731 7427
all 7428
all 7429
imp 7430 89
imp 7412 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
imp 6880 7436
imp 7405 7437
imp 7398 7438
all 7439
= 835 741
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
imp 738 7445
imp 7446 89
imp 7447 755
imp 731 7448
all 7449
all 7450
imp 7451 89
imp 727 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 560 7457
imp 720 7458
imp 713 7459
all 7460
all 7461
spec 771 5 1484
spec 7462 112 7463
spec 7440 17 7464
spec 7394 1 7465
mp 599 7466 1484
= 8 739
imp 7468 89
all 7469
imp 7470 89
imp 7471 7349
imp 220 7472
spec 7473 1 1484
mp 220 7474 1484
= 128 732
imp 7476 89
all 7477
imp 7478 89
= 25 232
imp 7480 89
all 7481
imp 7482 89
imp 6723 108
imp 7483 7484
spec 125 1 1484
spec 124 112 7486
spec 7485 232 7487
mp 603 7488 1484
mp 7479 7489 1484
mp 6880 7475 7490
intro 7491
intro 7492
gen 7493
mp 610 7467 7494
= 6746 127
imp 7496 89
all 7497
imp 7498 89
= 25 835
imp 7500 89
all 7501
imp 7502 89
imp 6765 108
imp 7503 7504
spec 124 732 7486
spec 7505 112 7506
= 7 3705
imp 7508 89
all 7509
imp 7510 89
+ 3710 5
= 835 7512
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 7511 7517
imp 7518 89
= 8 835
imp 7520 89
all 7521
imp 7522 89
imp 7519 7523
= 8 868
imp 7525 89
all 7526
imp 7527 89
imp 877 7528
all 7529
= 8 1638
imp 7531 89
all 7532
imp 7533 89
imp 6525 7534
all 7535
all 7536
spec 776 732 1484
spec 7537 232 7538
spec 7530 17 7539
spec 7524 1 7540
mp 4162 7541 1484
mp 7471 7507 7542
mp 7499 7543 1484
mp 603 7495 7544
= 169 903
imp 7546 89
all 7547
imp 7548 89
imp 5669 7381
imp 7549 7550
all 7551
all 7552
imp 7553 89
all 7554
imp 7555 89
spec 7554 1 1484
= 5 232
imp 7558 89
= 425 739
imp 7560 89
all 7561
imp 7562 89
= 732 6590
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
imp 6589 7568
imp 7569 89
= 127 6590
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 6589 7575
imp 7576 89
imp 7570 7577
imp 7563 7578
= 232 5437
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
imp 5435 7584
imp 7585 89
imp 7419 7586
imp 6816 7587
all 7588
spec 7589 5 1484
spec 7579 1 7590
mp 828 7591 1484
= 7 5592
imp 7593 89
all 7594
imp 7595 89
+ 5597 5
= 2110 7597
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
imp 7596 7602
imp 7603 89
imp 7604 7570
imp 7563 7605
imp 5727 7419
imp 6816 7607
all 7608
spec 7609 5 1484
spec 7606 1 7610
mp 828 7611 1484
mp 5444 7612 1484
mp 7057 7592 7613
intro 7614
= 25 732
imp 7616 89
all 7617
imp 7618 89
imp 2694 89
imp 7620 7252
imp 121 7621
spec 210 5 1484
spec 7622 232 7623
= 425 6
imp 7625 89
all 7626
imp 7627 89
imp 7628 121
spec 548 5 1484
spec 7629 232 7630
mp 7313 7631 1484
mp 7619 7624 7632
mp 7559 7633 1484
mp 828 7615 7634
mp 6942 1484 7635
intro 7636
* 6 835
s 7638
= 169 7639
imp 7640 89
all 7641
imp 7642 89
* 1 7639
+ 7644 17
= 127 7645
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
imp 7643 7650
imp 7651 89
subst 2003 5 232 1484 2035
* 1143 868
s 7654
= 7 7655
imp 7656 89
all 7657
imp 7658 89
* 1 7655
+ 7660 5
= 1638 7661
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
imp 7659 7666
imp 7667 89
* 903 835
s 7669
= 7 7670
imp 7671 89
all 7672
imp 7673 89
* 1 7670
+ 7675 5
= 127 7676
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
imp 7674 7681
imp 7682 89
= 231 7655
imp 7684 89
all 7685
imp 7686 89
+ 7660 127
= 1638 7688
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
imp 7687 7693
imp 7694 89
* 903 1638
s 7696
= 1370 7697
imp 7698 89
all 7699
imp 7700 89
* 1 7697
+ 7702 232
= 2110 7703
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
imp 7701 7708
imp 7709 89
= 7 7697
imp 7711 89
all 7712
imp 7713 89
+ 7702 5
= 2110 7715
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
imp 7714 7720
imp 7721 89
imp 7722 3052
imp 7710 7723
* 981 2110
s 7725
= 169 7726
imp 7727 89
all 7728
imp 7729 89
* 1 7726
+ 7731 17
= 2750 7732
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 7730 7737
imp 7738 89
= 7 7726
imp 7740 89
all 7741
imp 7742 89
+ 7731 5
= 2750 7744
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
imp 7743 7749
imp 7750 89
imp 7751 104
imp 7739 7752
all 7753
* 253 2750
s 7755
= 169 7756
imp 7757 89
all 7758
imp 7759 89
* 1 7756
+ 7761 17
= 2867 7762
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 7760 7767
imp 7768 89
= 7 7756
imp 7770 89
all 7771
imp 7772 89
+ 7761 5
= 2867 7774
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
imp 7773 7779
imp 7780 89
imp 7781 104
imp 7769 7782
all 7783
all 7784
= 3055 321
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
imp 319 7790
imp 7791 89
= 3055 333
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 332 7797
imp 7798 89
imp 7799 104
imp 7792 7800
all 7801
all 7802
all 7803
spec 346 868 1484
spec 7804 835 7805
spec 7785 232 7806
spec 7754 112 7807
spec 7724 1 7808
mp 7695 7809 1484
mp 7668 7810 1484
subst 7683 112 1 7811 1484
intro 7812
* 6 1638
s 7814
= 169 7815
imp 7816 89
all 7817
imp 7818 89
* 1 7815
+ 7820 17
= 2110 7821
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
imp 7819 7826
imp 7827 89
= 1 732
refl 232
law 7830
subst 7829 232 5 7653 7831
subst 7828 5 232 7832 1484
mp 7668 7813 7833
subst 7652 232 5 7653 7834
mp 6942 1484 7835
intro 7836
mp 7559 7637 7837
intro 7838
dne 7839
intro 7840
intro 7841
gen 7842
gen 7843
mp 7317 7557 7844
intro 7845
intro 7846
mp 7336 1484 1484
intro 7848
intro 7849
mp 7338 1484 7850
intro 7851
dne 7852
mp 7336 7847 7853
intro 7854
mp 7332 1484 1484
intro 7856
intro 7857
mp 7338 1484 7858
intro 7859
dne 7860
mp 7332 7855 7861
intro 7862
mp 7339 7863 1484
mp 7556 1484 7864
intro 7865
gen 7866
mp 7341 7545 7867
intro 7868
dne 7869
mp 7320 1484 7870
intro 7871
gen 7872
mp 7292 7309 7873
intro 7874
dne 7875
mp 7290 1484 7876
intro 7877
gen 7878
mp 7180 7279 7879
intro 7880
dne 7881
intro 7882
= 25 168
imp 7884 89
all 7885
imp 7886 89
imp 186 108
imp 7887 7888
spec 124 193 7486
spec 7889 17 7890
spec 102 1 1484
mp 102 7891 7892
mp 658 7893 1484
mp 560 7883 7894
intro 7895
intro 7896
gen 7897
mp 7204 7278 7898
mp 7183 7191 7899
intro 7900
intro 7901
intro 7902
gen 7903
gen 7904
gen 7905
gen 7906
mp 810 7170 7907
intro 7908
mp 296 1484 1484
intro 7910
intro 7911
mp 298 1484 7912
intro 7913
dne 7914
+ 5 291
= 7916 127
spec 7481 291 1484
* 5 315
+ 17 7919
= 7920 1
subst 2965 127 292 1484 2967
= 25 42
spec 15 5 1484
spec 7923 291 7924
subst 7921 292 127 7922 7925
mp 7917 7918 7926
intro 7927
mp 7483 1484 7928
intro 7929
gen 7930
mp 295 7915 7931
intro 7932
dne 7933
intro 7934
gen 7935
gen 7936
gen 7937
gen 7938
mp 777 7909 7939
intro 7940
= 7 127
imp 7942 89
all 7943
imp 7944 89
* 6202 1
* 5679 17
s 7947
= 7946 7948
imp 7949 89
all 7950
imp 7951 89
imp 7945 7952
all 7953
imp 7954 89
all 7955
imp 204 607
imp 220 7957
all 7958
* 6 732
s 7960
* 7961 1
* 3622 17
s 7963
= 7962 7964
imp 7965 89
all 7966
imp 7967 89
imp 658 7968
all 7969
imp 7970 89
all 7971
imp 7972 89
imp 7959 7973
imp 599 7974
spec 675 17 1484
spec 7975 5 7976
mp 713 7977 1484
mp 720 7978 1484
= 425 5679
imp 7980 89
all 7981
imp 7982 89
+ 5684 112
= 5 7984
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
imp 7983 7989
imp 7990 89
imp 844 6942
imp 828 7992
all 7993
all 7994
imp 7995 89
imp 7991 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
* 315 5
s 8002
* 314 232
+ 8004 17
* 8003 8005
+ 232 8006
= 8007 321
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
imp 319 8012
imp 8013 89
* 7354 112
s 8015
* 7353 739
+ 8017 127
* 8016 8018
+ 739 8019
= 8020 741
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 738 8025
imp 8026 89
imp 748 8027
imp 731 8028
all 8029
all 8030
imp 8031 89
imp 8014 8032
imp 8033 89
s 300
* 285 127
+ 8036 5
* 8035 8037
+ 127 8038
spec 7999 8039 1484
= 25 314
imp 8041 89
all 8042
imp 8043 89
imp 121 7628
spec 175 5 1484
spec 8045 285 8046
= 128 314
imp 8048 89
all 8049
imp 8050 89
= 25 127
imp 8052 89
all 8053
imp 8054 89
= 113 232
imp 8056 89
all 8057
imp 8058 89
imp 6723 121
imp 8059 8060
= 128 17
imp 8062 89
all 8063
imp 8064 89
imp 108 781
imp 8065 8066
all 8067
spec 125 5 1484
spec 8068 112 8069
spec 8061 285 8070
mp 8055 8071 1484
+ 5251 1
= 8073 314
imp 8074 89
all 8075
imp 8076 89
= 128 5251
imp 8078 89
all 8079
imp 8080 89
= 6719 5274
imp 8082 89
all 8083
imp 8084 89
+ 5274 1
= 8086 5
imp 8087 89
all 8088
imp 8089 89
imp 8090 6723
imp 8085 8091
= 6731 17
imp 8093 89
all 8094
imp 8095 89
imp 108 6735
imp 8096 8097
all 8098
spec 125 112 1484
spec 8099 3591 8100
spec 8092 285 8101
= 112 3591
imp 3052 6723
spec 110 112 1484
spec 8104 3591 8105
= 1 5251
spec 56 112 1484
refl 3591
law 8109
subst 8107 3591 112 8108 8110
mp 8103 8106 8111
mp 8081 8102 8112
= 128 127
imp 8114 89
all 8115
imp 8116 89
= 216 253
imp 8118 89
all 8119
imp 8120 89
= 216 230
imp 8122 89
all 8123
imp 8124 89
= 8086 238
imp 8126 89
all 8127
imp 8128 89
imp 6723 8129
imp 8125 8130
= 216 233
imp 8132 89
all 8133
imp 8134 89
+ 4390 1
= 8136 951
imp 8137 89
all 8138
imp 8139 89
imp 108 8140
imp 8135 8141
all 8142
= 8136 148
imp 8144 89
all 8145
imp 8146 89
imp 108 8147
imp 713 8148
all 8149
all 8150
spec 157 51 1484
spec 8151 168 8152
spec 8143 112 8153
spec 8131 112 8154
spec 482 17 1484
mp 8121 8155 8156
spec 92 112 1484
mp 8117 8157 8158
mp 8077 8113 8159
mp 8051 8072 8160
mp 8044 8047 8161
mp 319 1484 8162
* 1 8037
+ 8164 127
* 8165 286
+ 8166 5
= 8039 8167
spec 8009 8165 1484
s 690
* 8170 8005
+ 232 8171
* 1 8005
+ 8173 232
* 8174 315
+ 8175 17
= 8172 8176
* 5679 1
s 8178
* 5678 732
+ 8180 5
* 8179 8181
+ 732 8182
* 1 8181
+ 8184 732
* 8185 5679
+ 8186 5
= 8183 8187
all 8188
* 7354 1
s 8190
* 7353 17
+ 8192 5
* 8191 8193
+ 17 8194
* 1 8193
+ 8196 17
* 8197 7354
+ 8198 5
= 8195 8199
all 8200
all 8201
spec 688 285 1484
spec 8202 127 8203
spec 8189 5 8204
spec 8177 1 8205
mp 8168 8169 8206
intro 8207
mp 8011 8163 8208
intro 8209
mp 8014 1484 8210
* 734 1
= 8212 8019
imp 8213 89
all 8214
imp 8215 89
* 5475 1
= 8217 5
imp 8218 89
all 8219
imp 8220 89
+ 835 5
= 8222 5481
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 5479 8227
imp 8228 89
imp 8221 8229
imp 5488 8230
+ 8180 112
* 7948 8232
= 169 5494
imp 8234 89
all 8235
imp 8236 89
+ 5499 17
= 868 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 8237 8243
imp 8244 89
* 5494 1
= 8246 5
imp 8247 89
all 8248
imp 8249 89
+ 868 5
= 8251 8238
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
imp 8237 8256
imp 8257 89
imp 8250 8258
imp 8245 8259
all 8260
* 3814 1
= 8262 5
imp 8263 89
all 8264
imp 8265 89
+ 1638 5
= 8267 3820
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
imp 3818 8272
imp 8273 89
imp 8266 8274
imp 3827 8275
all 8276
all 8277
= 2110 321
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
imp 319 8283
imp 8284 89
+ 2110 5
= 8286 321
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
imp 319 8291
imp 8292 89
imp 694 8293
imp 8285 8294
all 8295
all 8296
all 8297
spec 708 732 1484
spec 8298 232 8299
spec 8278 5 8300
spec 8261 1 8301
spec 8231 8233 8302
mp 748 8303 1484
= 8212 8016
imp 8305 89
all 8306
imp 8307 89
* 1143 739
s 8309
* 8310 127
s 8311
= 8217 8312
imp 8313 89
all 8314
imp 8315 89
* 8312 5
= 8217 8317
imp 8318 89
all 8319
imp 8320 89
imp 8316 8321
= 8246 17
imp 8323 89
all 8324
imp 8325 89
= 8246 69
imp 8327 89
all 8328
imp 8329 89
imp 8326 8330
all 8331
spec 545 6202 1484
spec 8332 7948 8333
spec 8322 8232 8334
= 7 732
imp 8336 89
all 8337
imp 8338 89
* 6 739
s 8340
* 8341 1
= 8342 8312
imp 8343 89
all 8344
imp 8345 89
imp 8339 8346
spec 8347 5 1484
mp 731 8348 1484
mp 8308 8335 8349
mp 8216 8304 8350
intro 8351
intro 8352
gen 8353
gen 8354
mp 8031 8211 8355
intro 8356
mp 8034 8040 8357
intro 8358
mp 8001 1484 8359
intro 8360
gen 8361
mp 7956 7979 8362
intro 8363
dne 8364
intro 8365
intro 8366
intro 8367
gen 8368
gen 8369
gen 8370
gen 8371
mp 772 7941 8372
intro 8373
mp 319 1484 1484
intro 8375
intro 8376
mp 327 1484 8377
intro 8378
dne 8379
mp 319 1484 8380
mp 325 1484 1484
intro 8382
intro 8383
mp 327 1484 8384
intro 8385
dne 8386
+ 732 17
= 8388 7984
imp 8389 89
all 8390
imp 8391 89
= 8178 17
imp 8393 89
all 8394
+ 739 112
+ 7359 127
= 8396 8397
imp 8398 89
all 8399
imp 8400 89
* 8 5679
+ 8402 112
= 8388 8403
spec 8399 8 1484
* 18 7354
+ 8406 127
= 1751 8407
* 5 5679
+ 8409 112
= 1 739
refl 732
law 8412
subst 8411 732 8410 1484 8413
* 17 7354
+ 8415 127
+ 8416 1
= 8417 8407
* 7354 5
= 1 8419
refl 8178
law 8421
subst 8420 8178 17 1484 8422
subst 1752 17 8178 8423 1980
+ 8416 8419
= 8425 1
* 127 232
* 1 8427
* 1 232
* 5 8427
* 5 232
+ 8431 112
+ 8430 8432
+ 5 8433
+ 8429 8434
+ 8428 8435
+ 1 8436
= 1 8407
= 8407 1
+ 8430 8431
+ 5 8440
+ 8429 8441
+ 8428 8442
+ 1 8443
+ 8444 112
* 232 732
* 5 8446
* 5 732
* 17 8446
* 17 732
+ 8449 8450
+ 17 8451
+ 8448 8452
+ 8447 8453
+ 5 8454
+ 8455 127
= 8456 1
+ 8443 112
+ 1 8458
+ 8454 127
+ 5 8460
= 8461 8
= 8460 1
+ 8442 112
+ 8428 8464
+ 8453 127
+ 8447 8466
+ 8447 1
= 8467 8468
= 8466 1
+ 8441 112
+ 8429 8471
+ 8452 127
+ 8448 8473
+ 8448 1
= 8474 8475
= 8473 1
+ 8440 112
+ 5 8478
+ 8451 127
+ 17 8480
= 8481 25
+ 8451 1
+ 8450 1
+ 8449 8484
= 8483 8485
* 732 739
* 112 8487
+ 8488 5
+ 8489 1
+ 8488 8
= 8490 8491
all 8492
spec 23 8430 1484
spec 8493 8431 8494
spec 8486 112 8495
refl 8479
law 8497
subst 8482 8478 8433 8496 8498
+ 8452 1
+ 17 8483
= 8500 8501
+ 112 8
= 159 8503
all 8504
spec 23 5 1484
spec 8505 8440 8506
spec 8502 112 8507
subst 8477 8479 8434 8499 8508
refl 8472
law 8510
subst 8476 8471 8434 8509 8511
+ 8453 1
+ 8448 8500
= 8513 8514
* 17 739
+ 8516 5
+ 8517 1
+ 8516 8
= 8518 8519
all 8520
spec 23 8429 1484
spec 8521 8441 8522
spec 8515 112 8523
subst 8470 8472 8435 8512 8524
refl 8465
law 8526
subst 8469 8464 8435 8525 8527
+ 8454 1
+ 8447 8513
= 8529 8530
* 17 8487
+ 8532 5
+ 8533 1
+ 8532 8
= 8534 8535
all 8536
spec 23 8428 1484
spec 8537 8442 8538
spec 8531 112 8539
subst 8463 8465 8436 8528 8540
refl 8459
law 8542
subst 8462 8458 8436 8541 8543
+ 8455 1
+ 5 8529
= 8545 8546
spec 23 1 1484
spec 22 8443 8548
spec 8547 112 8549
subst 8457 8459 8437 8544 8550
= 8407 1982
= 8406 1
+ 8427 232
+ 51 8554
* 13 8555
+ 8446 732
+ 51 8557
* 5986 8558
= 8559 1
+ 8428 8429
+ 1 8561
+ 8562 8441
+ 8447 8448
+ 5 8564
+ 8565 8452
= 8566 1
+ 8561 8441
+ 1 8568
+ 8564 8452
+ 5 8570
= 8571 8
+ 8564 1
+ 8447 8475
= 8573 8574
spec 8537 8429 8538
spec 8575 8441 8576
refl 8569
law 8578
subst 8572 8568 8443 8577 8579
+ 8565 1
+ 5 8573
= 8581 8582
spec 22 8561 8548
spec 8583 8441 8584
subst 8567 8569 8444 8580 8585
* 1 8555
* 5 8555
+ 8587 8588
* 5 8558
* 17 8558
+ 8590 8591
= 8592 1
+ 8562 8588
+ 8565 8591
= 8595 8581
= 8591 1
* 5 51
* 5 8554
+ 8598 8599
* 17 51
* 17 8557
+ 8601 8602
= 8603 1
+ 5 8599
+ 17 8602
= 8606 25
+ 8446 1
* 17 8608
+ 8449 70
= 8609 8610
* 112 8
+ 148 534
= 8612 8613
all 8614
spec 74 5 1484
spec 8615 8427 8616
spec 8611 232 8617
refl 8605
law 8619
subst 8607 8599 8440 8618 8620
+ 1 8602
= 8603 8622
spec 53 5 1484
refl 8600
law 8625
subst 8623 8598 5 8624 8626
subst 8604 8605 8441 8621 8627
* 17 216
+ 8601 70
= 8629 8630
spec 8615 51 8616
spec 8631 8554 8632
subst 8597 8600 8441 8628 8633
refl 8594
law 8635
subst 8596 8588 8441 8634 8636
+ 1 8591
= 8592 8638
= 8590 1
* 1 8554
+ 52 8641
* 5 8557
+ 8598 8643
= 8644 1
+ 1 8641
+ 5 8643
= 8647 8
* 5 8608
+ 8447 59
= 8649 8650
spec 74 1 1484
spec 73 8427 8652
spec 8651 232 8653
refl 8646
law 8655
subst 8648 8641 8561 8654 8656
+ 1 8643
= 8644 8658
spec 53 1 1484
refl 8642
law 8661
subst 8659 52 1 8660 8662
subst 8645 8646 8562 8657 8663
* 5 216
+ 8598 59
= 8665 8666
spec 73 51 8652
spec 8667 8554 8668
subst 8640 8642 8562 8664 8669
refl 8589
law 8671
subst 8639 8587 8562 8670 8672
subst 8593 8594 8563 8637 8673
* 5986 1
+ 59 70
= 8675 8676
spec 80 1 1484
spec 79 5 8678
spec 8677 8555 8679
subst 8560 8589 8563 8674 8680
subst 8560 8563 8444 8586 8681
* 13 5679
* 5986 7354
= 8684 8675
= 7354 1
+ 8554 51
+ 8557 51
= 8688 1
+ 51 232
+ 8427 8690
+ 8446 216
+ 51 8608
= 8692 8693
+ 8487 8
+ 8487 1
+ 5 8696
= 8695 8697
all 8698
spec 34 8427 1484
spec 8699 51 8700
spec 8694 232 8701
+ 232 51
+ 8427 8703
+ 732 51
+ 8446 8705
= 8706 8608
+ 1 732
= 6731 8708
spec 15 232 1484
spec 8709 51 8710
refl 8704
law 8712
subst 8707 8703 8690 8711 8713
+ 8557 1
+ 8446 6731
= 8715 8716
+ 8487 5
+ 8718 1
= 8719 8695
all 8720
spec 23 8427 1484
spec 8721 232 8722
spec 8717 51 8723
subst 8689 8704 8691 8714 8724
subst 8689 8691 8555 8702 8725
s 8554
= 1 8688
+ 8554 0
s 8729
+ 8557 0
s 8731
= 8732 193
add0 8554
law 8734
refl 8730
law 8736
subst 8733 8729 8554 8735 8737
addS 8554 0
law 8739
subst 8689 8730 8727 8738 8740
refl 8687
law 8742
subst 8728 8687 8727 8741 8743
= 7354 193
= 7353 1
+ 51 127
* 8747 232
* 8690 732
= 8749 1
+ 232 8427
spec 8709 8427 8710
+ 5274 8427
* 51 732
+ 8754 8446
+ 1 8446
= 8755 8756
spec 56 232 1484
refl 8753
law 8759
subst 8757 5274 232 8758 8760
* 8690 1
* 232 1
+ 55 8763
= 8762 8764
+ 51 5
* 8766 1
+ 55 59
= 8767 8768
all 8769
spec 80 51 1484
spec 8770 127 8771
spec 8765 232 8772
subst 8750 8753 8751 8761 8773
subst 8750 8751 8554 8752 8774
* 1 732
= 7353 8776
= 233 1
+ 127 51
+ 1 232
= 6719 8780
spec 15 127 1484
spec 8781 51 8782
= 1 8703
= 8703 1
+ 127 0
s 8786
+ 232 0
s 8788
= 8789 193
add0 127
law 8791
refl 8787
law 8793
subst 8790 8786 127 8792 8794
addS 127 0
law 8796
subst 8785 8787 230 8795 8797
refl 8779
law 8799
subst 8784 8779 230 8798 8800
subst 8778 8779 8747 8783 8801
refl 5678
law 8803
subst 8777 230 8747 8802 8804
subst 8746 8748 8554 8775 8805
refl 5679
law 8807
subst 8745 5678 8554 8806 8808
subst 8686 8727 8687 8744 8809
subst 8686 8687 8555 8726 8810
refl 8683
law 8812
subst 8685 5679 8555 8811 8813
= 8406 7359
spec 7923 1 7924
refl 8402
law 8817
subst 8815 8 13 8816 8818
subst 8553 8683 8556 8814 8819
subst 8553 8556 8444 8682 8820
refl 8403
law 8822
subst 8552 8402 8444 8821 8823
subst 8439 8445 8437 8551 8824
subst 8438 8403 8437 8825 8823
+ 8434 8562
+ 8450 127
+ 8449 8828
+ 17 8829
+ 8830 8565
= 8831 1
+ 8429 8433
+ 8428 8833
+ 1 8834
+ 5 8835
+ 8448 8829
+ 8447 8837
+ 5 8838
+ 17 8839
= 8840 1
+ 5 8834
+ 1 8842
+ 17 8838
+ 5 8844
= 8845 8
= 8844 1
+ 5 8833
+ 8428 8848
+ 17 8837
+ 8447 8850
= 8851 8468
+ 17 8475
+ 8448 25
= 8853 8854
+ 5 113
= 8503 8856
all 8857
spec 34 5 1484
spec 8858 8429 8859
spec 8855 8433 8860
refl 8849
law 8862
subst 8852 8848 8435 8861 8863
+ 17 8468
+ 8447 25
= 8865 8866
spec 8858 8428 8859
spec 8867 8833 8868
subst 8847 8849 8436 8864 8869
refl 8843
law 8871
subst 8846 8842 8436 8870 8872
spec 8858 1 8859
spec 32 8834 8874
subst 8841 8843 8437 8873 8875
+ 8433 8562
+ 5 8877
+ 8829 8565
+ 17 8879
= 8880 25
= 8879 1
+ 8429 8432
+ 8428 8883
+ 1 8884
+ 8430 8885
+ 8448 8828
+ 8447 8887
+ 5 8888
+ 8449 8889
= 8890 1
+ 8430 8884
+ 1 8892
+ 8449 8888
+ 5 8894
= 8895 8
= 8894 1
+ 8430 8883
+ 8428 8898
+ 8449 8887
+ 8447 8900
= 8901 8468
+ 8449 8475
+ 8449 1
+ 8448 8904
= 8903 8905
+ 8488 1
+ 5 8907
= 8491 8908
all 8909
spec 34 8430 1484
spec 8910 8429 8911
spec 8906 8432 8912
refl 8899
law 8914
subst 8902 8898 8833 8913 8915
+ 8449 8468
+ 8447 8904
= 8917 8918
spec 8910 8428 8911
spec 8919 8883 8920
subst 8897 8899 8834 8916 8921
refl 8893
law 8923
subst 8896 8892 8834 8922 8924
+ 8449 8
+ 5 8904
= 8926 8927
spec 8910 1 8911
spec 8928 8884 8929
subst 8891 8893 8835 8925 8930
+ 8432 8562
+ 8430 8932
+ 8828 8565
+ 8449 8934
= 8935 8904
= 8934 1
+ 8429 112
+ 8428 8938
+ 1 8939
+ 8431 8940
+ 8448 127
+ 8447 8942
+ 5 8943
+ 8450 8944
= 8945 1
+ 8431 8939
+ 1 8947
+ 8450 8943
+ 5 8949
= 8950 8
= 8949 1
+ 8431 8938
+ 8428 8953
+ 8450 8942
+ 8447 8955
= 8956 8468
+ 8450 8475
+ 8448 8484
= 8958 8959
* 112 739
+ 8961 8
+ 8961 1
+ 5 8963
= 8962 8964
all 8965
spec 34 8431 1484
spec 8966 8429 8967
spec 8960 112 8968
refl 8954
law 8970
subst 8957 8953 8883 8969 8971
+ 8450 8468
+ 8447 8484
= 8973 8974
spec 8966 8428 8967
spec 8975 8938 8976
subst 8952 8954 8884 8972 8977
refl 8948
law 8979
subst 8951 8947 8884 8978 8980
+ 8450 8
+ 5 8484
= 8982 8983
spec 8966 1 8967
spec 8984 8939 8985
subst 8946 8948 8885 8981 8986
+ 112 8562
+ 8431 8988
+ 127 8565
+ 8450 8990
= 8991 8484
= 8990 1
+ 112 8561
+ 1 8994
+ 127 8564
+ 5 8996
= 8997 8
= 8996 1
+ 112 8429
+ 8428 9000
+ 127 8448
+ 8447 9002
= 9003 8468
spec 1983 8429 1984
refl 9001
law 9006
subst 9004 9000 8938 9005 9007
+ 127 8468
+ 8447 128
= 9009 9010
+ 232 8
+ 5 6719
= 9012 9013
all 9014
spec 34 112 1484
spec 9015 8428 9016
spec 9011 8429 9017
subst 8999 9001 8939 9008 9018
refl 8995
law 9020
subst 8998 8994 8939 9019 9021
+ 127 8
+ 5 128
= 9023 9024
spec 9015 1 9016
spec 9025 8561 9026
subst 8993 8995 8940 9022 9027
refl 8989
law 9029
subst 8992 8988 8940 9028 9030
+ 8828 1
+ 8450 128
= 9032 9033
+ 8961 5
+ 9035 1
= 9036 8962
all 9037
spec 23 8431 1484
spec 9038 112 9039
spec 9034 8562 9040
subst 8937 8989 8941 9031 9041
subst 8937 8941 8885 8987 9042
refl 8933
law 9044
subst 8936 8932 8885 9043 9045
+ 8829 1
+ 8449 9032
= 9047 9048
spec 8493 8432 8494
spec 9049 8562 9050
subst 8882 8933 8886 9046 9051
subst 8882 8886 8835 8931 9052
refl 8878
law 9054
subst 8881 8877 8835 9053 9055
+ 8830 1
+ 17 9047
= 9057 9058
spec 8505 8433 8506
spec 9059 8562 9060
subst 8832 8878 8836 9056 9061
subst 8832 8836 8437 8876 9062
+ 8434 8178
+ 8830 8419
= 9065 9057
= 8419 1
* 8555 1
* 8558 5
= 9069 1
* 8554 1
+ 55 9071
* 8557 5
+ 348 9073
= 9074 1
+ 1 9071
+ 5 9073
= 9077 8
= 9073 1
* 8427 1
+ 9080 8763
* 8446 5
* 732 5
+ 9082 9083
= 9084 1
+ 8428 8763
+ 8447 9083
= 9087 8468
* 732 1
= 9089 8776
spec 66 232 1484
spec 9090 1 9091
refl 9086
law 9093
subst 9088 8763 8429 9092 9094
+ 1 9083
= 9084 9096
= 9082 1
* 127 8429
* 232 8448
= 9100 1
* 1 127
* 9102 232
* 8431 1
* 5 8763
= 9104 9105
spec 86 1 1484
spec 85 127 9107
spec 9106 232 9108
* 127 1
* 9110 232
* 232 5
* 9112 732
= 9113 8776
= 8763 8429
spec 66 127 1484
spec 9115 1 9116
refl 9111
law 9118
subst 9114 9110 9102 9117 9119
= 1 9113
* 9112 1
* 232 59
= 9122 9123
* 9083 1
* 732 59
= 9125 9126
all 9127
spec 86 127 1484
spec 9128 1 9129
spec 9124 232 9130
subst 9121 9111 9099 9131 9119
subst 9101 9111 9103 9120 9132
subst 9101 9103 8428 9109 9133
* 127 8763
* 232 9083
= 9136 8763
refl 9135
law 9138
subst 9137 8763 8429 9092 9139
* 8446 1
* 232 9089
= 9141 9142
spec 9128 232 9129
spec 9143 1 9144
subst 9098 9135 9099 9140 9145
subst 9098 9099 8428 9134 9146
refl 9081
law 9148
subst 9097 9080 8428 9147 9149
subst 9085 9086 8561 9095 9150
* 8557 1
+ 9141 9089
= 9152 9153
* 8718 1
* 8487 1
+ 9156 59
= 9155 9157
all 9158
spec 80 8427 1484
spec 9159 232 9160
spec 9154 1 9161
subst 9079 9081 8561 9151 9162
refl 9076
law 9164
subst 9078 9071 8561 9163 9165
+ 1 9073
= 9074 9167
spec 56 1 1484
refl 9072
law 9170
subst 9168 55 1 9169 9171
subst 9075 9076 8562 9166 9172
* 8558 1
+ 55 9152
= 9174 9175
spec 8770 8554 8771
spec 9176 1 9177
subst 9070 9072 8562 9173 9178
= 8419 64
subst 9180 5679 8555 8811 8422
subst 9067 9068 8562 9179 9181
refl 9064
law 9183
subst 9066 8178 8562 9182 9184
+ 1 8419
= 8425 9186
= 8416 1
= 8416 1982
= 8415 1
= 8415 70
refl 8409
law 9192
subst 9191 5679 8555 8811 9193
subst 9190 8588 8441 8634 9194
refl 8410
law 9196
subst 9189 8409 8441 9195 9197
subst 9188 8471 8434 8509 9198
+ 8410 8178
refl 9200
law 9201
subst 9187 8410 8434 9199 9202
subst 8426 9064 8827 9185 9203
subst 8426 8827 8437 9063 9204
subst 8426 8437 8403 8826 9205
subst 8418 8178 17 8424 9206
subst 8408 8410 732 8414 9207
mp 8404 8405 9208
intro 9209
mp 8401 1484 9210
intro 9211
gen 9212
mp 8395 1484 9213
intro 9214
dne 9215
mp 8392 1484 9216
intro 9217
gen 9218
mp 324 8387 9219
intro 9220
dne 9221
mp 699 8381 9222
intro 9223
intro 9224
intro 9225
gen 9226
gen 9227
gen 9228
gen 9229
gen 9230
mp 709 8374 9231
intro 9232
* 127 112
+ 9234 17
* 811 9235
+ 112 9236
= 9237 1
* 5 112
* 1 9239
* 17 112
* 1 9241
* 112 112
* 17 9243
* 1 9244
+ 17 9241
+ 5 9246
+ 9245 9247
+ 9242 9248
+ 9240 9249
+ 64 9250
* 5 9235
+ 9252 112
* 9253 230
+ 9254 17
= 1 9255
= 9255 1
+ 9245 9246
+ 9242 9258
+ 9240 9259
+ 64 9260
+ 9261 5
* 5 17
* 17 127
* 5 9264
* 112 127
* 5 9266
* 127 127
* 112 9268
* 5 9269
+ 112 9266
+ 9270 9271
+ 9267 9272
+ 9265 9273
+ 9263 9274
+ 9275 17
= 9276 1
+ 9260 5
+ 64 9278
+ 9274 17
+ 9263 9280
+ 9263 1
= 9281 9282
= 9280 1
+ 9259 5
+ 9240 9285
+ 9273 17
+ 9265 9287
+ 9265 1
= 9288 9289
= 9287 1
+ 9258 5
+ 9242 9292
+ 9272 17
+ 9267 9294
+ 9267 1
= 9295 9296
= 9294 1
+ 9246 5
+ 9245 9299
+ 9271 17
+ 9270 9301
+ 9270 1
= 9302 9303
= 9301 1
+ 5 9241
+ 17 9306
+ 112 25
+ 17 113
= 9308 9309
all 9025
spec 34 17 1484
spec 9311 5 9312
spec 9310 9241 9313
+ 9241 5
+ 17 9315
+ 9266 17
+ 112 9317
= 9318 113
+ 9266 1
+ 1 9266
= 9320 9321
spec 15 9241 1484
spec 9322 5 9323
refl 9316
law 9325
subst 9319 9315 9306 9324 9326
+ 9271 1
+ 112 9320
= 9328 9329
+ 1749 1
= 9331 9023
all 9332
spec 23 17 1484
spec 9333 9241 9334
spec 9330 5 9335
subst 9305 9316 9307 9327 9336
subst 9305 9307 9247 9314 9337
refl 9300
law 9339
subst 9304 9299 9247 9338 9340
+ 9272 1
+ 9270 9328
= 9342 9343
* 232 232
* 127 9345
* 17 9346
+ 9347 5
+ 9348 1
+ 9347 8
= 9349 9350
all 9351
spec 23 9245 1484
spec 9352 9246 9353
spec 9344 5 9354
subst 9298 9300 9248 9341 9355
refl 9293
law 9357
subst 9297 9292 9248 9356 9358
+ 9273 1
+ 9267 9342
= 9360 9361
* 17 8427
+ 9363 5
+ 9364 1
+ 9363 8
= 9365 9366
all 9367
spec 23 9242 1484
spec 9368 9258 9369
spec 9362 5 9370
subst 9291 9293 9249 9359 9371
refl 9286
law 9373
subst 9290 9285 9249 9372 9374
+ 9274 1
+ 9265 9360
= 9376 9377
* 112 232
* 17 9379
+ 9380 5
+ 9381 1
+ 9380 8
= 9382 9383
all 9384
spec 23 9240 1484
spec 9385 9259 9386
spec 9378 5 9387
subst 9284 9286 9250 9375 9388
refl 9279
law 9390
subst 9283 9278 9250 9389 9391
+ 9275 1
+ 9263 9376
= 9393 9394
+ 9315 1
+ 9241 8
= 9396 9397
all 9398
spec 23 64 1484
spec 9399 9260 9400
spec 9395 5 9401
subst 9277 9279 9251 9392 9402
= 9255 42
= 9254 1
+ 9242 17
+ 64 9406
+ 51 112
* 9407 9408
+ 9267 112
+ 9263 9410
* 9411 8747
= 9412 1
+ 64 9240
+ 9414 9259
+ 9263 9265
+ 9416 1
+ 9263 9289
= 9417 9418
spec 9399 9240 9400
spec 9419 9259 9420
* 64 9408
* 9406 9408
+ 9422 9423
* 9263 8747
* 9410 8747
+ 9425 9426
= 9427 1
+ 9414 9423
+ 9416 9426
= 9430 9417
= 9426 1
+ 9242 9245
+ 9433 9246
+ 9267 9270
+ 9435 1
+ 9267 9303
= 9436 9437
spec 9368 9245 9369
spec 9438 9246 9439
* 9242 9408
* 17 9408
+ 9441 9442
* 9267 8747
* 112 8747
+ 9444 9445
= 9446 1
+ 9433 9442
+ 9435 9445
= 9449 9436
= 9445 1
+ 8601 9241
* 112 51
+ 9453 9266
= 9454 9321
spec 53 17 1484
refl 9452
law 9457
subst 9455 8601 17 9456 9458
* 112 216
+ 9453 534
= 9460 9461
* 127 8
* 127 5
+ 9464 9110
= 9463 9465
all 9466
spec 74 17 1484
spec 9467 51 9468
spec 9462 112 9469
subst 9451 9452 9246 9459 9470
refl 9448
law 9472
subst 9450 9442 9246 9471 9473
+ 1 9445
= 9446 9475
= 9444 1
* 9242 51
* 9242 112
+ 9478 9479
* 9267 51
* 9267 127
+ 9481 9482
= 9483 1
+ 9242 9479
+ 9267 9482
= 9486 9296
= 9482 1
* 9241 112
* 1 9489
* 9266 127
* 5 9491
= 9492 59
* 9266 1
* 112 9110
= 9494 9495
* 9464 1
* 127 59
= 9497 9498
all 9499
spec 86 17 1484
spec 9500 112 9501
spec 9496 112 9502
refl 9490
law 9504
subst 9493 9489 9244 9503 9505
* 9267 1
* 5 9494
= 9507 9508
spec 85 9241 9107
spec 9509 112 9510
subst 9488 9490 9245 9506 9511
refl 9485
law 9513
subst 9487 9479 9245 9512 9514
+ 1 9482
= 9483 9516
spec 53 9242 1484
refl 9480
law 9519
subst 9517 9478 9242 9518 9520
subst 9484 9485 9433 9515 9521
* 9267 216
+ 9481 9507
= 9523 9524
* 9363 8
* 9363 5
* 9363 1
+ 9527 9528
= 9526 9529
all 9530
spec 74 9242 1484
spec 9531 51 9532
spec 9525 112 9533
subst 9477 9480 9433 9522 9534
refl 9443
law 9536
subst 9476 9441 9433 9535 9537
subst 9447 9448 9434 9474 9538
* 9410 1
+ 9507 534
= 9540 9541
* 9364 1
+ 9528 59
= 9543 9544
all 9545
spec 80 9242 1484
spec 9546 17 9547
spec 9542 9408 9548
subst 9432 9443 9434 9539 9549
subst 9432 9434 9259 9440 9550
refl 9429
law 9552
subst 9431 9423 9259 9551 9553
+ 1 9426
= 9427 9555
= 9425 1
* 64 51
* 64 112
+ 9558 9559
* 9263 51
* 9263 127
+ 9561 9562
= 9563 1
+ 64 9559
+ 9263 9562
= 9566 9282
* 9263 1
* 5 70
= 9568 9569
spec 85 5 9107
spec 9570 112 9571
refl 9565
law 9573
subst 9567 9559 9240 9572 9574
+ 1 9562
= 9563 9576
spec 53 64 1484
refl 9560
law 9579
subst 9577 9558 64 9578 9580
subst 9564 9565 9414 9575 9581
* 9263 216
+ 9561 9568
= 9583 9584
* 9241 8
* 9241 5
* 9241 1
+ 9587 9588
= 9586 9589
all 9590
spec 74 64 1484
spec 9591 51 9592
spec 9585 112 9593
subst 9557 9560 9414 9582 9594
refl 9424
law 9596
subst 9556 9422 9414 9595 9597
subst 9428 9429 9415 9554 9598
* 9411 1
+ 9568 9540
= 9600 9601
* 9315 1
+ 9588 59
= 9603 9604
all 9605
spec 80 64 1484
spec 9606 9406 9607
spec 9602 9408 9608
subst 9413 9424 9415 9599 9609
subst 9413 9415 9261 9421 9610
* 9407 253
* 9411 230
= 9613 9600
= 230 1
+ 112 51
spec 1983 51 1984
= 1 8779
= 8779 1
+ 112 0
s 9620
= 8787 193
add0 112
law 9623
refl 9621
law 9625
subst 9622 9620 112 9624 9626
addS 112 0
law 9628
subst 9619 9621 253 9627 9629
refl 9616
law 9631
subst 9618 9616 253 9630 9632
subst 9615 9616 9408 9617 9633
refl 9612
law 9635
subst 9614 253 9408 9634 9636
* 1 230
= 9254 9638
= 9253 1
+ 64 9242
+ 9641 17
+ 9263 9267
+ 9643 1
+ 9263 9296
= 9644 9645
spec 9399 9242 9400
spec 9646 17 9647
= 9253 1751
= 9252 1
* 1 9306
* 5 25
+ 9263 59
= 9652 9653
spec 73 5 8652
spec 9654 9241 9655
= 9252 59
= 9235 1
= 9235 42
= 9110 9102
spec 66 112 1484
spec 9660 17 9661
refl 678
law 9663
subst 9659 588 9241 9662 9664
subst 9658 9315 9306 9324 9665
refl 681
law 9667
subst 9657 678 9306 9666 9668
subst 9650 9651 9641 9656 9669
refl 682
law 9671
subst 9649 681 9641 9670 9672
subst 9640 9642 9407 9648 9673
refl 683
law 9675
subst 9639 682 9407 9674 9676
subst 9405 9612 9409 9637 9677
subst 9405 9409 9261 9611 9678
refl 684
law 9680
subst 9404 683 9261 9679 9681
subst 9257 9262 9251 9403 9682
subst 9256 684 9251 9683 9681
+ 9245 9306
+ 9242 9685
+ 9240 9686
+ 64 9687
+ 17 9688
+ 17 9266
+ 9270 9690
+ 9267 9691
+ 9265 9692
+ 9263 9693
+ 112 9694
= 9695 1
+ 17 9687
+ 64 9697
+ 112 9693
+ 9263 9699
= 9700 9282
= 9699 1
+ 17 9686
+ 9240 9703
+ 112 9692
+ 9265 9705
= 9706 9289
= 9705 1
+ 17 9685
+ 9242 9709
+ 112 9691
+ 9267 9711
= 9712 9296
= 9711 1
+ 9245 9307
+ 112 9690
+ 9270 9716
= 9717 9303
refl 9715
law 9719
subst 9718 9307 9247 9314 9720
+ 112 9303
+ 9270 113
= 9722 9723
spec 9311 9245 9312
spec 9724 9306 9725
subst 9714 9715 9248 9721 9726
refl 9710
law 9728
subst 9713 9709 9248 9727 9729
+ 112 9296
+ 9267 113
= 9731 9732
spec 9311 9242 9312
spec 9733 9685 9734
subst 9708 9710 9249 9730 9735
refl 9704
law 9737
subst 9707 9703 9249 9736 9738
+ 112 9289
+ 9265 113
= 9740 9741
spec 9311 9240 9312
spec 9742 9686 9743
subst 9702 9704 9250 9739 9744
refl 9698
law 9746
subst 9701 9697 9250 9745 9747
+ 112 9282
+ 9263 113
= 9749 9750
spec 9311 64 9312
spec 9751 9687 9752
subst 9696 9698 9251 9748 9753
= 9237 113
= 9236 1
* 1 112
+ 1 9757
+ 51 9758
* 9759 9306
* 5 127
+ 5 9761
+ 51 9762
* 9763 9690
= 9764 1
+ 9240 9433
+ 64 9766
+ 9306 9767
+ 9265 9435
+ 9263 9769
+ 9690 9770
= 9771 1
+ 9245 9241
+ 9242 9773
+ 9240 9774
+ 64 9775
+ 5 9776
+ 9270 9266
+ 9267 9778
+ 9265 9779
+ 9263 9780
+ 17 9781
= 9782 1
+ 5 9775
+ 64 9784
+ 17 9780
+ 9263 9786
= 9787 9282
= 9786 1
+ 5 9774
+ 9240 9790
+ 17 9779
+ 9265 9792
= 9793 9289
= 9792 1
+ 5 9773
+ 9242 9796
+ 17 9778
+ 9267 9798
= 9799 9296
+ 17 9303
+ 9270 25
= 9801 9802
spec 8858 9245 8859
spec 9803 9241 9804
refl 9797
law 9806
subst 9800 9796 9685 9805 9807
+ 17 9296
+ 9267 25
= 9809 9810
spec 8858 9242 8859
spec 9811 9773 9812
subst 9795 9797 9686 9808 9813
refl 9791
law 9815
subst 9794 9790 9686 9814 9816
+ 17 9289
+ 9265 25
= 9818 9819
spec 8858 9240 8859
spec 9820 9774 9821
subst 9789 9791 9687 9817 9822
refl 9785
law 9824
subst 9788 9784 9687 9823 9825
+ 17 9282
+ 9263 25
= 9827 9828
spec 8858 64 8859
spec 9829 9775 9830
subst 9783 9785 9688 9826 9831
+ 9241 9767
+ 5 9833
+ 9266 9770
+ 17 9835
= 9836 25
= 9835 1
+ 9241 9766
+ 64 9839
+ 9266 9769
+ 9263 9841
= 9842 9282
= 9841 1
+ 9241 9433
+ 9240 9845
+ 9266 9435
+ 9265 9847
= 9848 9289
= 9847 1
+ 9241 9245
+ 9242 9851
+ 9266 9270
+ 9267 9853
= 9854 9296
spec 9322 9245 9323
refl 9852
law 9857
subst 9855 9851 9773 9856 9858
+ 9266 9296
+ 9267 9320
= 9860 9861
+ 8427 8
+ 8427 1
+ 5 9864
= 9863 9865
all 9866
spec 34 9241 1484
spec 9867 9242 9868
spec 9862 9245 9869
subst 9850 9852 9774 9859 9870
refl 9846
law 9872
subst 9849 9845 9774 9871 9873
+ 9266 9289
+ 9265 9320
= 9875 9876
spec 9867 9240 9868
spec 9877 9433 9878
subst 9844 9846 9775 9874 9879
refl 9840
law 9881
subst 9843 9839 9775 9880 9882
+ 9266 9282
+ 9263 9320
= 9884 9885
spec 9867 64 9868
spec 9886 9766 9887
subst 9838 9840 9776 9883 9888
refl 9834
law 9890
subst 9837 9833 9776 9889 9891
+ 9690 1
+ 17 9320
= 9893 9894
spec 8505 9241 8506
spec 9895 9767 9896
subst 9772 9834 9777 9892 9897
subst 9772 9777 9688 9832 9898
* 51 9306
* 9758 9306
+ 9900 9901
* 51 9690
* 9762 9690
+ 9903 9904
= 9905 1
+ 9306 9901
+ 9690 9904
= 9908 9893
= 9904 1
+ 9240 9245
+ 9641 9911
+ 9265 9270
+ 9643 9913
= 9914 1
+ 9242 9911
+ 64 9916
+ 9267 9913
+ 9263 9918
= 9919 9282
+ 9267 9289
+ 9265 9296
= 9921 9922
+ 9363 1
+ 5 9924
= 9366 9925
all 9926
spec 34 9242 1484
spec 9927 9240 9928
spec 9923 9245 9929
refl 9917
law 9931
subst 9920 9916 9766 9930 9932
spec 9646 9911 9647
subst 9915 9917 9767 9933 9934
* 9757 9306
+ 9651 9936
* 5 9690
* 9761 9690
+ 9938 9939
= 9940 1
+ 9641 9936
+ 9643 9939
= 9943 9644
= 9939 1
* 9757 5
* 9757 9241
+ 9946 9947
* 9761 17
* 9761 9266
+ 9949 9950
= 9951 1
+ 9240 9947
+ 9265 9950
= 9954 9289
= 9950 1
* 112 9241
* 1 9957
* 127 9266
* 5 9959
= 9960 59
= 9959 1
* 588 112
* 9234 127
= 9964 9102
refl 9963
law 9966
subst 9965 588 9241 9662 9967
= 1 9964
* 9234 1
* 127 534
= 9970 9971
all 9124
spec 86 112 1484
spec 9973 17 9974
spec 9972 112 9975
subst 9969 9963 9957 9976 9967
subst 9962 9963 9489 9968 9977
subst 9962 9489 9244 9503 9978
refl 9958
law 9980
subst 9961 9957 9244 9979 9981
* 9761 1
* 5 9110
= 9983 9984
spec 85 112 9107
spec 9985 9241 9986
subst 9956 9958 9245 9982 9987
refl 9953
law 9989
subst 9955 9947 9245 9988 9990
+ 1 9950
= 9951 9992
= 9949 1
* 1 148
* 5 146
= 9996 59
spec 9660 5 9661
refl 9995
law 9999
subst 9997 148 9239 9998 10000
spec 9985 5 9986
subst 9994 9995 9240 10001 10002
refl 9948
law 10004
subst 9993 9946 9240 10003 10005
subst 9952 9953 9911 9991 10006
* 9761 25
+ 9949 9983
= 10008 10009
* 17 232
* 10011 8
* 10011 5
* 10011 1
+ 10013 10014
= 10012 10015
all 10016
spec 74 9757 1484
spec 10017 5 10018
spec 10010 9241 10019
subst 9945 9948 9911 10007 10020
refl 9942
law 10022
subst 9944 9936 9911 10021 10023
+ 1 9939
= 9940 10025
refl 9937
law 10027
subst 10026 9651 9641 9656 10028
subst 9941 9942 9912 10024 10029
* 9762 1
+ 59 9983
= 10031 10032
spec 79 9757 8678
spec 10033 9306 10034
subst 9910 9937 9912 10030 10035
subst 9910 9912 9767 9935 10036
refl 9907
law 10038
subst 9909 9901 9767 10037 10039
+ 1 9904
= 9905 10041
= 9903 1
* 51 9241
+ 348 10044
* 51 9266
+ 4390 10046
= 10047 1
+ 5 10044
+ 17 10046
= 10050 25
spec 56 9241 1484
refl 10049
law 10053
subst 10051 10044 9241 10052 10054
+ 1 10046
= 10047 10056
spec 56 5 1484
refl 10045
law 10059
subst 10057 348 5 10058 10060
subst 10048 10049 9306 10055 10061
* 51 25
+ 4390 55
= 10063 10064
* 51 8
+ 348 55
= 10066 10067
all 10068
spec 74 51 1484
spec 10069 5 10070
spec 10065 9241 10071
subst 10043 10045 9306 10062 10072
refl 9902
law 10074
subst 10042 9900 9306 10073 10075
subst 9906 9907 9768 10040 10076
* 9763 1
+ 55 10031
= 10078 10079
spec 8770 9758 8771
spec 10080 9306 10081
subst 9765 9902 9768 10077 10082
subst 9765 9768 9688 9899 10083
* 9759 678
* 9763 9235
= 10086 10078
refl 10085
law 10088
subst 10087 678 9306 9666 10089
* 1 9235
= 9236 10091
= 811 1
+ 9758 51
+ 9762 51
= 10095 1
+ 51 9757
+ 1 10097
+ 5 216
+ 51 8
= 10099 10100
spec 34 1 1484
spec 33 51 10102
spec 10101 9757 10103
+ 9757 51
+ 1 10105
+ 9761 51
+ 5 10107
= 10108 8
+ 9761 1
+ 1 9761
= 10110 10111
spec 15 9757 1484
spec 10112 51 10113
refl 10106
law 10115
subst 10109 10105 10097 10114 10116
+ 9762 1
+ 5 10110
= 10118 10119
spec 22 9757 8548
spec 10120 51 10121
subst 10096 10106 10098 10117 10122
subst 10096 10098 9759 10104 10123
s 9758
= 1 10095
+ 9758 0
s 10127
+ 9762 0
s 10129
= 10130 193
add0 9758
law 10132
refl 10128
law 10134
subst 10131 10127 9758 10133 10135
addS 9758 0
law 10137
subst 10096 10128 10125 10136 10138
refl 10094
law 10140
subst 10126 10094 10125 10139 10141
= 811 193
= 238 1
* 9408 1
* 8747 5
= 10146 1
+ 55 534
+ 348 9464
= 10149 1
+ 1 534
+ 5 9464
= 10152 8
spec 9660 1 9661
refl 10151
law 10155
subst 10153 534 9757 10154 10156
+ 1 9464
= 10149 10158
refl 10148
law 10160
subst 10159 55 1 9169 10161
subst 10150 10151 9758 10157 10162
* 8747 1
+ 55 9110
= 10164 10165
spec 8770 112 8771
spec 10166 1 10167
subst 10147 10148 9758 10163 10168
= 238 64
refl 258
law 10171
subst 10170 253 9408 9634 10172
subst 10144 10145 9758 10169 10173
refl 677
law 10175
subst 10143 258 9758 10174 10176
subst 10093 10125 10094 10142 10177
subst 10093 10094 9759 10124 10178
refl 679
law 10180
subst 10092 677 9759 10179 10181
subst 9756 10085 9760 10090 10182
subst 9756 9760 9688 10084 10183
refl 680
law 10185
subst 9755 679 9688 10184 10186
subst 9238 9689 9251 9754 10187
subst 9238 9251 684 9684 10188
gen 10189
gen 10190
gen 10191
gen 10192
mp 689 9233 10193
intro 10194
imp 658 7952
all 10196
imp 10197 89
all 10198
imp 10199 89
imp 204 10200
all 10201
spec 10201 1 1484
spec 92 1 1484
mp 92 10203 10204
intro 10205
imp 270 7952
all 10207
imp 10208 89
all 10209
imp 10210 89
imp 226 10211
imp 10201 10212
all 10213
= 7 0
imp 10215 89
all 10216
imp 10217 89
imp 10218 667
all 10219
imp 10220 89
all 10221
imp 10222 89
imp 97 10223
ind 10201
* 6 112
s 10226
* 10227 1
* 286 0
s 10229
= 10228 10230
imp 10231 89
all 10232
imp 10233 89
imp 10218 10234
all 10235
spec 10221 0 1484
spec 181 1 1484
imp 97 186
imp 7212 10239
= 425 17
imp 10241 89
all 10242
imp 10243 89
imp 108 7252
imp 10244 10245
all 10246
spec 125 193 1484
spec 10247 0 10248
spec 10240 1 10249
mp 10218 10250 1484
mp 97 10251 2037
mp 180 10238 10252
intro 10253
dne 10254
intro 10255
gen 10256
mp 10236 10237 10257
intro 10258
intro 10259
mp 10224 10225 10260
spec 7889 5 7890
mp 102 10262 7892
mp 226 10263 1484
mp 204 1484 10264
= 7 230
imp 10266 89
all 10267
imp 10268 89
* 7354 17
s 10270
= 7962 10271
imp 10272 89
all 10273
imp 10274 89
imp 10269 10275
all 10276
imp 10277 89
all 10278
imp 10279 89
* 619 5
= 10281 8179
imp 10282 89
all 10283
imp 10284 89
imp 10285 89
all 10286
= 113 112
imp 10288 89
all 10289
imp 10290 89
* 734 5
= 10292 8191
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 7945 10299
imp 8117 10300
imp 7352 10301
imp 7345 10302
imp 6880 7402
imp 220 10304
all 10305
* 830 5
s 8217
= 10307 10308
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
all 10313
imp 10314 89
imp 226 10315
imp 7483 10316
imp 10306 10317
imp 7398 10318
all 10319
= 216 739
imp 10321 89
all 10322
imp 10323 89
= 59 835
imp 10325 89
all 10326
imp 10327 89
imp 603 10328
imp 220 10329
all 10330
* 863 5
* 4963 1
s 10333
= 10332 10334
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 226 10341
imp 614 10342
imp 10331 10343
imp 10324 10344
all 10345
all 10346
spec 635 112 1484
spec 10347 17 10348
spec 10320 17 10349
spec 10303 5 10350
mp 599 10351 1484
mp 610 10352 1484
spec 92 17 1484
mp 10291 10353 10354
mp 885 10355 1484
= 7 233
imp 10357 89
all 10358
imp 10359 89
* 8310 17
s 10361
= 8342 10362
imp 10363 89
all 10364
imp 10365 89
imp 10360 10366
all 10367
imp 10368 89
all 10369
imp 10370 89
= 7 1143
imp 10372 89
all 10373
imp 10374 89
* 7639 1
* 7670 17
s 10377
= 10376 10378
imp 10379 89
all 10380
imp 10381 89
imp 10375 10382
all 10383
imp 10384 89
all 10385
imp 10386 89
* 127 10362
+ 10388 17
* 8310 10389
s 10390
= 8342 10391
imp 10392 89
all 10393
imp 10394 89
imp 10360 10395
all 10396
* 17 8179
+ 10398 1
spec 10385 10399 1484
* 863 1
= 10401 5
imp 10402 89
all 10403
imp 10404 89
s 8419
* 8016 10406
* 112 10406
+ 10408 5
* 7354 10409
s 10410
= 1 10391
* 8310 1
s 10413
* 127 10414
+ 10415 1
* 8310 10416
s 10417
* 8312 10414
= 10418 10419
* 7670 1
s 10421
* 5 10422
+ 10423 1
* 7670 10424
s 10425
* 7670 5
s 10427
* 10428 10422
= 10426 10429
all 10430
spec 646 7354 1484
spec 10431 112 10432
spec 10420 5 10433
refl 10411
law 10435
subst 10412 10411 10407 10434 10436
imp 2970 89
* 8312 10362
= 8342 10439
imp 10440 89
all 10441
imp 10442 89
* 7670 232
s 10444
= 10401 10445
imp 10446 89
all 10447
imp 10448 89
* 10445 5
= 10401 10450
imp 10451 89
all 10452
imp 10453 89
imp 10449 10454
= 8262 17
imp 10456 89
all 10457
imp 10458 89
= 8262 69
imp 10460 89
all 10461
imp 10462 89
imp 10459 10463
all 10464
* 193 732
s 10466
spec 545 10467 1484
spec 10465 8016 10468
spec 10455 10406 10469
= 7 232
imp 10471 89
all 10472
imp 10473 89
= 10376 10445
imp 10475 89
all 10476
imp 10477 89
imp 8339 10478
spec 10479 1 1484
spec 210 1 1484
spec 209 127 10481
spec 548 1 1484
spec 547 127 10483
mp 10360 10484 1484
mp 6727 10482 10485
mp 10438 10486 1484
mp 10474 10480 10487
mp 8346 10470 10488
mp 10443 1484 10489
intro 10490
* 7670 112
s 10492
* 10445 10493
= 10376 10494
imp 10495 89
all 10496
imp 10497 89
subst 1585 1 127 1484 1589
* 1143 835
s 10500
* 10501 1
= 10502 5
imp 10503 89
all 10504
imp 10505 89
* 10406 8016
= 1 10439
* 8312 1
* 1 8312
= 10509 10510
spec 66 8016 1484
spec 10511 10406 10512
refl 10407
law 10514
subst 10508 10407 10507 10513 10515
* 4914 1
= 10517 10362
imp 10518 89
all 10519
imp 10520 89
= 10502 10493
imp 10522 89
all 10523
imp 10524 89
* 10493 5
= 10502 10526
imp 10527 89
all 10528
imp 10529 89
imp 10525 10530
* 903 868
s 10532
* 10533 1
= 10534 17
imp 10535 89
all 10536
imp 10537 89
= 10534 69
imp 10539 89
all 10540
imp 10541 89
imp 10538 10542
all 10543
spec 545 4862 1484
spec 10544 10406 10545
spec 10531 8016 10546
* 4862 17
= 10548 10406
spec 10519 17 1484
mp 10549 10550 1484
intro 10551
mp 10521 10547 10552
subst 10506 10507 10407 10516 10553
subst 10498 127 1 10499 10554
mp 10443 1484 10555
intro 10556
mp 10438 10491 10557
intro 10558
dne 10559
subst 10405 10407 10411 10437 10560
intro 10561
gen 10562
mp 10397 10400 10563
intro 10564
mp 10387 1484 10565
intro 10566
gen 10567
mp 10284 1484 10568
intro 10569
dne 10570
mp 10371 1484 10571
intro 10572
gen 10573
mp 10287 10356 10574
intro 10575
dne 10576
mp 10280 1484 10577
intro 10578
gen 10579
mp 10199 10265 10580
intro 10581
dne 10582
intro 10583
intro 10584
gen 10585
mp 10214 10261 10586
mp 10202 10206 10587
intro 10588
intro 10589
gen 10590
gen 10591
mp 676 10195 10592
intro 10593
s 148
* 17 10595
+ 10596 5
* 112 10597
s 10598
= 10599 1
* 17 17
* 5 10601
* 1 10602
* 1 17
+ 10604 9263
+ 10603 10605
+ 51 10606
s 588
* 10608 10595
= 1 10609
= 10609 1
+ 51 9263
+ 51 10604
* 10612 10613
+ 51 9241
+ 51 9239
* 10615 10616
= 10617 1
+ 10603 9263
+ 10613 10619
* 5 9244
+ 10621 9241
+ 10616 10622
= 10623 1
+ 10604 10619
+ 51 10625
+ 9239 10622
+ 51 10627
= 10628 216
+ 10621 1
+ 9239 10630
+ 9239 1
+ 10621 10632
= 10631 10633
+ 9264 8
+ 9264 1
+ 5 10636
= 10635 10637
all 10638
spec 34 10604 1484
spec 10639 10603 10640
spec 10634 9263 10641
refl 10626
law 10643
subst 10629 10625 10606 10642 10644
+ 10616 1
+ 51 10632
= 10646 10647
+ 8766 1
= 10649 10100
all 10650
spec 23 51 1484
spec 10651 10604 10652
spec 10648 10619 10653
subst 10624 10626 10607 10645 10654
* 51 10613
* 9263 10613
+ 10656 10657
* 51 10616
* 9241 10616
+ 10659 10660
= 10661 1
+ 10613 10657
+ 10616 10660
= 10664 10646
= 10660 1
+ 9263 10603
+ 9241 1
+ 1 9241
= 10668 10669
spec 15 9263 1484
spec 10670 10603 10671
* 9263 10604
+ 9561 10673
* 9241 51
* 9241 9239
+ 10675 10676
= 10677 1
+ 9263 10673
+ 9241 10676
= 10680 10668
= 10676 1
* 1 10601
* 5 10683
* 5 9243
* 17 10685
= 10686 1
* 64 10601
spec 9570 10601 9571
* 59 10601
* 69 9243
* 1 9243
= 10691 10692
= 70 10604
spec 66 5 1484
spec 10694 1 10695
refl 10690
law 10697
subst 10693 59 64 10696 10698
= 1 10691
* 148 1
* 112 59
= 10701 10702
all 10703
spec 86 5 1484
spec 10704 1 10705
spec 84 10601 10706
subst 10700 10690 10684 10707 10698
subst 10687 10690 10688 10699 10708
subst 10687 10688 10603 10689 10709
* 17 10604
* 5 10711
* 112 9239
* 17 10713
= 10714 70
= 10713 1
* 10604 17
* 9239 1
* 5 534
= 10718 10719
spec 85 17 9107
spec 10720 17 10721
* 70 17
* 148 112
= 10724 9757
= 534 9757
spec 66 17 1484
spec 10726 1 10727
refl 10723
law 10729
subst 10725 70 10604 10728 10730
= 1 10724
spec 9500 1 9501
spec 10703 17 10733
subst 10732 10723 10711 10734 10730
subst 10716 10723 10717 10731 10735
subst 10716 10717 10683 10722 10736
refl 10712
law 10738
subst 10715 10711 10683 10737 10739
* 17 534
= 9588 10741
spec 10704 17 10705
spec 10742 10604 10743
subst 10682 10712 10684 10740 10744
subst 10682 10684 10603 10710 10745
refl 10679
law 10747
subst 10681 10673 10603 10746 10748
+ 1 10676
= 10677 10750
spec 53 9263 1484
refl 10674
law 10753
subst 10751 9561 9263 10752 10754
subst 10678 10679 10667 10749 10755
* 9241 216
+ 10675 9588
= 10757 10758
* 9266 8
* 9266 5
+ 10761 9494
= 10760 10762
all 10763
spec 74 9263 1484
spec 10764 51 10765
spec 10759 10604 10766
subst 10666 10674 10667 10756 10767
subst 10666 10667 10619 10672 10768
refl 10663
law 10770
subst 10665 10657 10619 10769 10771
+ 1 10660
= 10661 10773
= 10659 1
* 51 51
* 51 10604
+ 10776 10777
* 51 9239
+ 10776 10779
= 10780 1
+ 51 10777
+ 51 10779
= 10783 216
spec 56 10604 1484
refl 10782
law 10786
subst 10784 10777 10604 10785 10787
+ 1 10779
= 10780 10789
spec 56 51 1484
refl 10778
law 10792
subst 10790 10776 51 10791 10793
subst 10781 10782 10613 10788 10794
* 51 216
+ 10776 55
= 10796 10797
spec 10069 51 10070
spec 10798 10604 10799
subst 10775 10778 10613 10795 10800
refl 10658
law 10802
subst 10774 10656 10613 10801 10803
subst 10662 10663 10620 10772 10804
* 10615 1
+ 55 9588
= 10806 10807
spec 8770 9263 8771
spec 10808 10613 10809
subst 10618 10658 10620 10805 10810
subst 10618 10620 10607 10655 10811
* 10612 637
* 10615 10595
= 10814 10806
= 10595 1
+ 10604 51
+ 1 9239
= 10632 10818
spec 15 10604 1484
spec 10819 51 10820
s 10604
+ 9239 51
= 1 10823
= 10823 1
+ 10604 0
s 10826
+ 9239 0
s 10828
= 10829 193
add0 10604
law 10831
refl 10827
law 10833
subst 10830 10826 10604 10832 10834
addS 10604 0
law 10836
subst 10825 10827 10822 10835 10837
refl 10817
law 10839
subst 10824 10817 10822 10838 10840
= 10595 193
refl 637
law 10843
subst 10842 70 10604 10728 10844
subst 10816 10822 10817 10841 10845
subst 10816 10817 10613 10821 10846
refl 10813
law 10848
subst 10815 637 10613 10847 10849
* 1 10595
= 10609 10851
= 10608 1
+ 9263 51
spec 10670 51 10671
s 9263
+ 9241 51
= 1 10857
= 10857 1
+ 9263 0
s 10860
+ 9241 0
s 10862
= 10863 193
add0 9263
law 10865
refl 10861
law 10867
subst 10864 10860 9263 10866 10868
addS 9263 0
law 10870
subst 10859 10861 10856 10869 10871
refl 10854
law 10873
subst 10858 10854 10856 10872 10874
= 10608 193
spec 10726 5 10727
refl 642
law 10878
subst 10876 69 9263 10877 10879
subst 10853 10856 10854 10875 10880
subst 10853 10854 10612 10855 10881
refl 643
law 10883
subst 10852 642 10612 10882 10884
subst 10611 10813 10614 10850 10885
subst 10611 10614 10607 10812 10886
subst 10610 643 10607 10887 10884
+ 10606 51
+ 9239 9241
+ 10621 10890
+ 10891 51
= 10892 1
+ 51 10605
+ 10603 10894
+ 10621 216
+ 51 10630
= 10896 10897
* 17 9269
+ 10899 8
+ 10899 1
+ 5 10901
= 10900 10902
all 10903
spec 34 10603 1484
spec 10904 51 10905
spec 10898 10605 10906
+ 10605 51
+ 10603 10908
+ 10890 51
+ 10621 10910
= 10911 10630
= 10910 1
+ 10604 10612
+ 9239 216
= 10915 10647
spec 10639 51 10640
spec 10916 9263 10917
+ 10604 10854
+ 9239 10857
= 10920 10632
refl 10919
law 10922
subst 10921 10854 10612 10855 10923
+ 10890 1
+ 9239 10668
= 10925 10926
+ 9264 5
+ 10928 1
= 10929 10635
all 10930
spec 23 10604 1484
spec 10931 9263 10932
spec 10927 51 10933
subst 10913 10919 10914 10924 10934
subst 10913 10914 10894 10918 10935
refl 10909
law 10937
subst 10912 10908 10894 10936 10938
+ 10891 1
+ 10621 10925
= 10940 10941
+ 10899 5
+ 10943 1
= 10944 10900
all 10945
spec 23 10603 1484
spec 10946 10605 10947
spec 10942 51 10948
subst 10893 10909 10895 10939 10949
subst 10893 10895 10607 10907 10950
s 10606
= 1 10892
+ 10606 0
s 10954
+ 10891 0
s 10956
= 10957 193
add0 10606
law 10959
refl 10955
law 10961
subst 10958 10954 10606 10960 10962
addS 10606 0
law 10964
subst 10893 10955 10952 10963 10965
refl 10889
law 10967
subst 10953 10889 10952 10966 10968
= 10599 193
= 10598 1
* 1 9263
+ 10972 5
+ 1 10973
* 17 10974
* 5 9241
+ 10976 17
+ 5 10977
* 112 10978
= 10979 1
* 17 10973
+ 70 10981
* 112 10977
+ 148 10983
= 10984 1
+ 10604 10981
+ 9239 10983
= 10987 10632
= 10983 1
* 17 10972
+ 10990 69
* 112 10976
+ 10992 588
= 10993 1
+ 10603 69
+ 10621 588
= 10996 10630
refl 10995
law 10998
subst 10997 69 9263 10877 10999
+ 1 588
= 10993 11001
= 10992 1
* 17 9263
* 1 11004
* 5 9957
= 11006 59
= 9957 1
* 9263 17
spec 10742 17 10743
* 69 17
= 9963 9757
refl 11011
law 11013
subst 11012 69 9263 10877 11014
= 1 9963
* 588 1
* 112 70
= 11017 11018
spec 9500 5 9501
spec 11019 17 11020
subst 11016 11011 11004 11021 11014
subst 11008 11011 11009 11015 11022
subst 11008 11009 10602 11010 11023
refl 11005
law 11025
subst 11007 11004 10602 11024 11026
* 10604 9263
spec 10720 9263 10721
* 70 9263
* 148 9241
= 11031 9242
refl 11030
law 11033
subst 11032 70 10604 10728 11034
= 1 11031
spec 10703 9263 10733
subst 11036 11030 10990 11037 11034
subst 11003 11030 11028 11035 11038
subst 11003 11028 11005 11029 11039
subst 11003 11005 10603 11027 11040
refl 10991
law 11042
subst 11002 10990 10603 11041 11043
subst 10994 10995 10619 11000 11044
+ 10976 1
* 112 11046
+ 10992 534
= 11047 11048
spec 9467 10972 9468
spec 11049 5 11050
subst 10989 10991 10619 11045 11051
refl 10986
law 11053
subst 10988 10981 10619 11052 11054
+ 1 10983
= 10984 11056
refl 10982
law 11058
subst 11057 70 10604 10728 11059
subst 10985 10986 10625 11055 11060
spec 9467 1 9468
spec 8614 10973 11062
subst 10980 10982 10625 11061 11063
subst 10980 10625 10606 10642 11064
= 10598 534
= 10597 1
+ 10973 1
+ 10977 5
= 11069 1
+ 10972 13
+ 10976 8
+ 5 11046
= 11072 11073
* 17 9266
+ 11075 8
+ 11075 1
+ 5 11077
= 11076 11078
all 11079
spec 34 10972 1484
spec 11080 1 11081
spec 11074 5 11082
+ 10972 8
+ 10976 18
= 11085 11046
refl 11084
law 11087
subst 11086 8 13 8816 11088
+ 10977 1
+ 10976 25
= 11090 11091
+ 11075 5
+ 11093 1
= 11094 11076
all 11095
spec 23 10972 1484
spec 11096 5 11097
spec 11092 1 11098
subst 11070 11084 11071 11089 11099
subst 11070 11071 10974 11083 11100
= 10597 13
= 10596 1
* 5 10613
* 17 10616
= 11105 1
+ 5 10972
spec 7923 10972 7924
* 5 10604
+ 8598 11109
* 17 9239
+ 8601 11111
= 11112 1
+ 5 11109
+ 17 11111
= 11115 25
= 11111 1
* 64 17
spec 9570 17 9571
* 59 17
* 69 112
= 11121 9757
refl 11120
law 11123
subst 11122 59 64 10696 11124
= 1 11121
spec 84 17 10706
subst 11126 11120 11109 11127 11124
subst 11117 11120 11118 11125 11128
subst 11117 11118 10972 11119 11129
refl 11114
law 11131
subst 11116 11109 10972 11130 11132
+ 1 11111
= 11112 11134
refl 11110
law 11136
subst 11135 8598 5 8624 11137
subst 11113 11114 11107 11133 11138
spec 8631 10604 8632
subst 11106 11110 11107 11139 11140
subst 11106 11107 10973 11108 11141
= 10596 70
refl 638
law 11144
subst 11143 637 10613 10847 11145
subst 11103 11104 10973 11142 11146
refl 639
law 11148
subst 11102 638 10973 11147 11149
subst 11067 11068 10974 11101 11150
refl 640
law 11152
subst 11066 639 10974 11151 11153
subst 10971 10975 10606 11065 11154
refl 641
law 11156
subst 10970 640 10606 11155 11157
subst 10600 10952 10889 10969 11158
subst 10600 10889 10607 10951 11159
subst 10600 10607 643 10888 11160
gen 11161
gen 11162
gen 11163
mp 647 10594 11164
intro 11165
* 3622 5
* 4862 1
s 11168
= 11167 11169
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
= 58 232
imp 11177 89
all 11178
spec 7351 193 1484
spec 482 1 1484
mp 482 11180 11181
= 113 127
imp 11183 89
all 11184
imp 11185 89
imp 781 186
imp 7174 11187
spec 10247 17 10248
spec 11188 112 11189
+ 193 5
= 11191 17
spec 656 5 1484
+ 6 17
= 11194 1
+ 51 13
+ 168 5
= 1 11197
= 11197 1
+ 51 17
+ 11200 5
= 11201 1
+ 51 18
= 11203 216
refl 10100
law 11205
subst 11204 8 13 8816 11206
+ 11200 1
+ 51 25
= 11208 11209
spec 10651 5 10652
spec 11210 1 11211
subst 11202 10100 11196 11207 11212
= 11197 13
= 168 1
+ 5 51
spec 7923 51 7924
+ 17 51
= 1 11218
= 11218 1
+ 5 0
s 11221
+ 17 0
s 11223
= 11224 193
add0 5
law 11226
refl 11222
law 11228
subst 11225 11221 5 11227 11229
addS 5 0
law 11231
subst 11220 11222 6 11230 11232
refl 11216
law 11234
subst 11219 11216 6 11233 11235
subst 11215 11216 8766 11217 11236
refl 7
law 11238
subst 11214 6 8766 11237 11239
subst 11199 10649 11196 11213 11240
subst 11198 7 11196 11241 11239
+ 216 5
spec 10651 1 10652
spec 10650 5 11244
= 11194 42
= 6 1
+ 1 51
spec 15 1 1484
spec 14 51 11249
= 1 11216
= 11216 1
+ 1 0
s 11253
= 11222 193
add0 1
law 11256
refl 11254
law 11258
subst 11255 11253 1 11257 11259
addS 1 0
law 11261
subst 11252 11254 193 11260 11262
refl 11248
law 11264
subst 11251 11248 193 11263 11265
subst 11247 11248 216 11250 11266
refl 11191
law 11268
subst 11246 193 216 11267 11269
subst 11195 11243 11196 11245 11270
subst 11195 11196 7 11242 11271
subst 11195 7 17 1484 11272
mp 11192 11193 11273
intro 11274
mp 658 11190 11275
mp 11186 11276 1484
mp 7945 11182 11277
* 3705 5
s 10517
= 11279 11280
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
* 3622 1
* 3621 3621
* 3621 11289
s 11290
= 11288 11291
imp 11292 89
all 11293
= 216 3621
imp 11295 89
all 11296
imp 11297 89
spec 586 615 1484
= 216 238
imp 11300 89
all 11301
imp 11302 89
imp 220 11303
imp 8125 11304
spec 532 168 1484
spec 11305 232 11306
mp 8121 11307 8156
mp 7398 11308 1484
mp 11298 11299 11309
* 3760 5
s 10502
= 11311 11312
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
* 230 17
* 230 3704
* 11320 11321
+ 11322 5
* 3705 11323
= 11324 11280
imp 11325 89
all 11326
imp 11327 89
* 253 3621
* 1535 11329
+ 11330 1
spec 11317 11331 1484
* 3622 11331
* 4862 11330
s 11334
= 11333 11335
spec 11326 11330 1484
= 11324 1
* 3622 11330
+ 11339 11288
* 3705 11322
+ 11341 11279
= 11342 1
+ 11339 11291
* 3704 3704
* 3704 11345
s 11346
+ 11341 11347
= 11348 1
* 733 11330
s 11350
+ 11339 11351
* 5474 11322
s 11353
+ 11341 11354
= 11355 1
+ 3622 733
* 11357 11330
s 11358
+ 3705 5474
* 11360 11322
s 11361
* 1 11322
s 11363
= 11362 11364
= 1 4914
= 4914 1
+ 253 168
* 11368 732
s 11369
+ 230 253
* 11371 739
s 11372
= 11373 1
+ 3621 733
s 11375
= 1 11360
+ 3705 1
+ 3704 1
s 11379
= 11378 11380
spec 11 3621 1484
spec 11381 733 11382
refl 11357
law 11384
subst 11377 11357 11376 11383 11385
= 11373 193
* 11371 1
+ 241 258
= 11388 11389
+ 233 5
* 11391 1
* 233 1
+ 11393 59
= 11392 11394
all 11395
spec 80 253 1484
spec 11396 168 11397
spec 11390 732 11398
refl 11370
law 11400
subst 11387 11369 11375 11399 11401
subst 11374 11376 11357 11386 11402
* 1 739
s 11404
= 4914 11405
+ 253 17
s 11407
= 1 11371
addS 253 17
law 11410
refl 11368
law 11412
subst 11409 11368 11408 11411 11413
+ 230 112
= 1 11415
refl 11407
law 11417
subst 11416 11407 127 1484 11418
subst 1973 127 11407 11419 1975
subst 8778 11408 11368 11414 11420
refl 4862
law 11422
subst 11406 230 11368 11421 11423
subst 11367 11370 11357 11403 11424
subst 11366 4862 11357 11425 11423
refl 11359
law 11427
subst 11365 11357 4862 11426 11428
+ 11339 11350
s 11430
+ 11341 11353
s 11432
= 11433 193
= 1 11361
* 11360 1
* 3705 1
* 5474 1
+ 11437 11438
= 11436 11439
+ 3760 5
* 11441 1
* 3760 1
+ 11443 59
= 11442 11444
all 11445
spec 80 3622 1484
spec 11446 733 11447
spec 11440 11330 11448
refl 11358
law 11450
subst 11435 11358 11430 11449 11451
refl 11431
law 11453
subst 11434 11430 11358 11452 11454
addS 11339 11350
law 11456
subst 11356 11431 11359 11455 11457
subst 11356 11359 11335 11429 11458
+ 11341 193
= 11348 11460
= 1 11353
= 11353 1
* 168 1535
* 732 11329
* 11464 11465
* 739 11321
* 1 11467
= 11468 11346
* 253 11320
= 1 11470
= 11470 1
* 168 5
* 253 11473
* 253 17
* 230 11475
= 11476 241
refl 11474
law 11478
subst 11477 11473 732 1484 11479
+ 10976 9239
+ 9263 11481
+ 5 11482
= 1 11476
= 11476 1
+ 5 9263
* 9408 11486
* 8747 9246
= 11488 1
+ 11486 11481
+ 9246 1
+ 17 10668
= 11491 11492
spec 8505 9263 8506
spec 11493 11481 11494
* 51 11486
* 112 11486
+ 11496 11497
* 51 9246
* 127 9246
+ 11499 11500
= 11501 1
+ 11486 11497
+ 9246 11500
= 11504 11491
= 11500 1
+ 9239 10976
+ 1 9264
= 10636 11508
spec 15 9239 1484
spec 11509 10976 11510
* 112 9263
+ 148 11512
* 127 9241
+ 146 11514
= 11515 1
+ 9239 11512
+ 9264 11514
= 11518 10636
= 11514 1
* 5 588
* 17 9234
= 11522 70
refl 11521
law 11524
subst 11523 588 9241 9662 11525
* 9239 17
* 9264 1
* 17 9110
= 11528 11529
spec 10704 112 10705
spec 11530 17 11531
* 148 17
* 146 112
= 11534 9757
refl 11533
law 11536
subst 11535 148 9239 9998 11537
= 1 11534
* 146 1
* 127 70
= 11540 11541
spec 9973 5 9974
spec 11542 17 11543
subst 11539 11533 11512 11544 11537
subst 11520 11533 11527 11538 11545
subst 11520 11527 11521 11532 11546
subst 11520 11521 10976 11526 11547
refl 11517
law 11549
subst 11519 11512 10976 11548 11550
+ 1 11514
= 11515 11552
refl 11513
law 11554
subst 11553 148 9239 9998 11555
subst 11516 11517 11507 11551 11556
* 127 25
+ 146 9110
= 11558 11559
* 232 8
+ 9112 8763
= 11561 11562
all 11563
spec 74 112 1484
spec 11564 5 11565
spec 11560 9263 11566
subst 11506 11513 11507 11557 11567
subst 11506 11507 11481 11511 11568
refl 11503
law 11570
subst 11505 11497 11481 11569 11571
+ 1 11500
= 11501 11573
= 11499 1
* 51 9263
+ 348 11576
+ 4390 10044
= 11578 1
+ 5 11576
+ 17 10044
= 11581 25
spec 56 9263 1484
refl 11580
law 11584
subst 11582 11576 9263 11583 11585
+ 1 10044
= 11578 11587
refl 11577
law 11589
subst 11588 348 5 10058 11590
subst 11579 11580 11486 11586 11591
spec 10065 9263 10071
subst 11575 11577 11486 11592 11593
refl 11498
law 11595
subst 11574 11496 11486 11594 11596
subst 11502 11503 11490 11572 11597
spec 10166 11486 10167
subst 11489 11498 11490 11598 11599
subst 11489 11490 11483 11495 11600
* 9408 11473
* 8747 11475
= 11603 10164
= 11475 1
* 11200 5
* 9408 17
= 11607 1
+ 348 69
+ 4390 588
= 11610 1
+ 5 69
+ 17 588
= 11613 25
refl 11612
law 11615
subst 11614 69 9263 10877 11616
= 11610 11001
refl 11609
law 11619
subst 11618 348 5 10058 11620
subst 11611 11612 11486 11617 11621
= 10145 10148
spec 8770 17 8771
spec 11623 5 11624
subst 11608 11609 11486 11622 11625
= 11475 10604
= 253 1
spec 6996 51 6997
= 1 9616
= 9616 1
= 9621 193
add0 17
law 11633
refl 11224
law 11635
subst 11632 11223 17 11634 11636
addS 17 0
law 11638
subst 11631 11224 168 11637 11639
refl 11218
law 11641
subst 11630 11218 168 11640 11642
subst 11628 11218 11200 11629 11643
refl 11473
law 11645
subst 11627 168 11200 11644 11646
subst 11605 11606 11486 11626 11647
refl 11602
law 11649
subst 11604 11473 11486 11648 11650
* 1 11475
= 11476 11652
subst 11653 253 9408 9634 11479
subst 11485 11602 11487 11651 11654
subst 11485 11487 11483 11601 11655
subst 11484 11474 11483 11656 11479
+ 5 9239
* 11200 11658
+ 17 9264
* 9408 11660
= 11661 1
+ 9263 10976
+ 11658 11663
+ 9241 11075
+ 11660 11665
= 11666 1
+ 9239 11663
+ 5 11668
+ 9264 11665
+ 17 11670
= 11671 25
= 11670 1
+ 9263 11507
+ 9264 11075
+ 9241 11675
= 11676 10668
refl 11674
law 11678
subst 11677 11507 11481 11511 11679
+ 9264 10668
+ 9241 10636
= 11681 11682
+ 9379 8
+ 9379 1
+ 5 11685
= 11684 11686
all 11687
spec 34 9239 1484
spec 11688 9263 11689
spec 11683 10976 11690
subst 11673 11674 11482 11680 11691
refl 11669
law 11693
subst 11672 11668 11482 11692 11694
+ 11660 1
+ 17 10636
= 11696 11697
spec 8505 9239 8506
spec 11698 11663 11699
subst 11667 11669 11483 11695 11700
* 51 11658
* 17 11658
+ 11702 11703
* 51 11660
* 112 11660
+ 11705 11706
= 11707 1
+ 11658 11703
+ 11660 11706
= 11710 11696
= 11706 1
+ 69 11111
* 112 9264
+ 588 11714
= 11715 1
+ 9263 11111
+ 9241 11714
= 11718 10668
= 11714 1
* 9263 112
spec 10742 112 10743
* 588 127
= 11723 9102
refl 11121
law 11725
subst 11724 69 9263 10877 11726
= 1 11723
spec 11019 112 11020
subst 11728 11121 11111 11729 11726
subst 11720 11121 11721 11727 11730
subst 11720 11721 10976 11722 11731
refl 11717
law 11733
subst 11719 11111 10976 11732 11734
+ 1 11714
= 11715 11736
refl 11713
law 11738
subst 11737 69 9263 10877 11739
subst 11716 11717 11663 11735 11740
* 112 25
+ 588 534
= 11742 11743
spec 9467 5 9468
spec 11744 9239 11745
subst 11712 11713 11663 11741 11746
refl 11709
law 11748
subst 11711 11703 11663 11747 11749
+ 1 11706
= 11707 11751
= 11705 1
+ 348 10779
* 51 9264
+ 4390 11755
= 11756 1
+ 5 10779
+ 17 11755
= 11759 25
spec 56 9239 1484
refl 11758
law 11762
subst 11760 10779 9239 11761 11763
+ 1 11755
= 11756 11765
refl 11754
law 11767
subst 11766 348 5 10058 11768
subst 11757 11758 11658 11764 11769
spec 10065 9239 10071
subst 11753 11754 11658 11770 11771
refl 11704
law 11773
subst 11752 11702 11658 11772 11774
subst 11708 11709 11664 11750 11775
spec 11623 11658 11624
subst 11662 11704 11664 11776 11777
subst 11662 11664 11483 11701 11778
* 11200 1535
* 9408 11320
= 11781 10145
= 11320 1
* 9408 5
* 8747 17
= 11785 1
+ 348 148
+ 4390 146
= 11788 1
+ 5 148
+ 17 146
= 11791 25
refl 11790
law 11793
subst 11792 148 9239 9998 11794
+ 1 146
= 11788 11796
refl 11787
law 11798
subst 11797 348 5 10058 11799
subst 11789 11790 11658 11795 11800
spec 10166 5 10167
subst 11786 11787 11658 11801 11802
= 11320 10604
refl 1535
law 11805
subst 11804 253 9408 9634 11806
subst 11783 11784 11658 11803 11807
refl 11780
law 11809
subst 11782 1535 11658 11808 11810
* 1 11320
= 11470 11812
refl 11464
law 11814
subst 11813 168 11200 11644 11815
subst 11472 11780 11659 11811 11816
subst 11472 11659 11483 11779 11817
subst 11472 11483 11474 11657 11818
subst 11472 11474 3621 11480 11819
subst 11471 11464 3621 11820 11815
* 3704 1
= 11822 11346
= 1 11467
= 11467 1
* 732 253
* 11826 3621
* 739 230
* 11828 3704
* 1 3704
= 11829 11830
* 739 1
= 11832 11404
spec 66 732 1484
spec 11833 253 11834
refl 11827
law 11836
subst 11831 11826 3621 11835 11837
= 1 11829
* 11828 1
* 739 241
= 11840 11841
* 835 5
* 11843 1
* 835 59
= 11844 11845
all 11846
spec 86 732 1484
spec 11847 253 11848
spec 11842 3621 11849
subst 11839 11827 11465 11850 11837
subst 11825 11827 11289 11838 11851
refl 11465
law 11853
subst 11824 11465 11289 11852 11854
refl 11290
law 11856
subst 11823 11289 11465 11855 11857
subst 11469 3621 11464 11821 11858
* 11320 1
* 5474 11860
* 11470 11832
= 11861 11862
* 5493 59
* 835 1
* 238 11865
= 11864 11866
all 11867
* 3400 59
* 951 70
= 11869 11870
all 11871
all 11872
spec 594 168 1484
spec 11873 732 11874
spec 11868 1535 11875
spec 11863 11329 11876
subst 11463 11466 11290 11859 11877
refl 11350
law 11879
subst 11462 11350 11290 11878 11880
refl 11344
law 11882
subst 11461 11290 11350 11881 11883
subst 11349 11352 11335 11459 11884
+ 11341 1
= 11342 11886
refl 11340
law 11888
subst 11887 11288 11291 1484 11889
subst 11343 11344 11335 11885 11890
+ 11322 1
* 3705 11892
+ 11341 11437
= 11893 11894
* 3760 8
+ 11311 11443
= 11896 11897
all 11898
spec 74 3622 1484
spec 11899 11330 11900
spec 11895 1 11901
subst 11338 11340 11335 11891 11902
mp 11336 11337 11903
intro 11904
mp 11328 11332 11905
intro 11906
mp 11319 1484 11907
intro 11908
gen 11909
mp 11294 11310 11910
intro 11911
dne 11912
mp 11287 1484 11913
intro 11914
gen 11915
mp 11179 11278 11916
intro 11917
dne 11918
mp 11176 1484 11919
intro 11920
gen 11921
mp 225 1484 11922
intro 11923
dne 11924
intro 11925
intro 11926
intro 11927
intro 11928
gen 11929
gen 11930
gen 11931
gen 11932
mp 636 11166 11933
intro 11934
* 9234 69
= 11936 1
* 112 83
* 112 69
* 127 11939
= 11940 1
* 112 9569
* 146 148
= 1 11943
spec 11542 70 11543
refl 590
law 11946
subst 11944 590 11942 11945 11947
= 11940 9110
= 11939 1
* 17 148
= 1 11951
= 11951 1
= 11951 70
refl 9569
law 11955
subst 11954 70 10604 10728 11956
subst 11953 11109 10972 11130 11957
subst 11952 9569 10972 11958 11956
* 17 64
= 11512 1
* 1 69
= 11521 59
refl 11962
law 11964
subst 11963 69 9263 10877 11965
* 10604 5
spec 10720 5 10721
* 70 5
= 11533 10604
refl 11969
law 11971
subst 11970 70 10604 10728 11972
= 1 11533
spec 10703 5 10733
subst 11974 11969 11960 11975 11972
subst 11961 11969 11967 11973 11976
subst 11961 11967 11962 11968 11977
subst 11961 11962 10972 11966 11978
= 11939 534
refl 83
law 11981
subst 11980 59 64 10696 11982
subst 11950 11960 10972 11979 11983
subst 11950 10972 9569 11959 11984
refl 11938
law 11986
subst 11949 83 9569 11985 11987
subst 11941 11942 590 11948 11988
spec 9972 59 9975
subst 11937 11938 590 11989 11990
gen 11991
gen 11992
gen 11993
gen 11994
mp 595 11935 11995
intro 11996
spec 221 1 1484
mp 220 11998 1484
* 168 1
* 17 10601
s 12001
= 12000 12002
imp 12003 89
all 12004
imp 12005 89
s 59
* 6 12007
= 12008 581
spec 12004 12007 1484
s 64
* 193 12011
* 1 1
* 1 12013
s 12014
= 12012 12015
subst 2003 5 193 1484 2035
* 6 5
s 12018
* 1972 12019
= 12020 1
+ 12013 12014
+ 12013 12022
+ 12013 12023
+ 1 12024
+ 1 12025
+ 1 12026
+ 51 12027
+ 51 12028
* 193 193
* 193 12030
s 12031
* 6 6
* 6 12033
s 12034
= 1 12035
= 12035 1
+ 12028 51
+ 579 580
+ 579 12039
+ 579 12040
+ 5 12041
+ 5 12042
+ 5 12043
+ 51 12044
+ 12045 51
= 12046 1
+ 12027 51
+ 51 12048
+ 12044 51
+ 51 12050
= 12051 216
= 12050 1
+ 51 12026
+ 1 12054
spec 10101 12026 10103
+ 12026 51
+ 1 12057
+ 12043 51
+ 5 12059
= 12060 8
= 12059 1
+ 51 12025
+ 1 12063
spec 10101 12025 10103
+ 12025 51
+ 1 12066
+ 12042 51
+ 5 12068
= 12069 8
= 12068 1
+ 51 12024
+ 1 12072
spec 10101 12024 10103
+ 12024 51
+ 1 12075
+ 12041 51
+ 5 12077
= 12078 8
= 12077 1
+ 51 12023
+ 12013 12081
+ 579 216
+ 579 1
+ 51 12084
= 12083 12085
+ 10601 8
+ 10601 1
+ 5 12088
= 12087 12089
all 12090
spec 34 12013 1484
spec 12091 51 12092
spec 12086 12023 12093
+ 12023 51
+ 12013 12095
+ 12040 51
+ 579 12097
= 12098 12084
= 12097 1
+ 51 12022
+ 12013 12101
spec 12086 12022 12093
+ 12022 51
+ 12013 12104
+ 12039 51
+ 579 12106
= 12107 12084
= 12106 1
+ 51 12014
+ 12013 12110
spec 12086 12014 12093
+ 12014 51
+ 12013 12113
+ 580 51
+ 579 12115
= 12116 12084
+ 580 1
+ 1 580
= 12118 12119
spec 15 12014 1484
spec 12120 51 12121
refl 12114
law 12123
subst 12117 12113 12110 12122 12124
+ 12039 1
+ 579 12118
= 12126 12127
+ 10601 5
+ 12129 1
= 12130 12087
all 12131
spec 23 12013 1484
spec 12132 12014 12133
spec 12128 51 12134
subst 12109 12114 12111 12125 12135
subst 12109 12111 12101 12112 12136
refl 12105
law 12138
subst 12108 12104 12101 12137 12139
+ 12040 1
+ 579 12126
= 12141 12142
spec 12132 12022 12133
spec 12143 51 12144
subst 12100 12105 12102 12140 12145
subst 12100 12102 12081 12103 12146
refl 12096
law 12148
subst 12099 12095 12081 12147 12149
+ 12041 1
+ 579 12141
= 12151 12152
spec 12132 12023 12133
spec 12153 51 12154
subst 12080 12096 12082 12150 12155
subst 12080 12082 12072 12094 12156
refl 12076
law 12158
subst 12079 12075 12072 12157 12159
+ 12042 1
+ 5 12151
= 12161 12162
spec 22 12024 8548
spec 12163 51 12164
subst 12071 12076 12073 12160 12165
subst 12071 12073 12063 12074 12166
refl 12067
law 12168
subst 12070 12066 12063 12167 12169
+ 12043 1
+ 5 12161
= 12171 12172
spec 22 12025 8548
spec 12173 51 12174
subst 12062 12067 12064 12170 12175
subst 12062 12064 12054 12065 12176
refl 12058
law 12178
subst 12061 12057 12054 12177 12179
+ 12044 1
+ 5 12171
= 12181 12182
spec 22 12026 8548
spec 12183 51 12184
subst 12053 12058 12055 12180 12185
subst 12053 12055 12028 12056 12186
refl 12049
law 12188
subst 12052 12048 12028 12187 12189
+ 12045 1
+ 51 12181
= 12191 12192
spec 10651 12027 10652
spec 12193 51 12194
subst 12047 12049 12029 12190 12195
s 12028
= 1 12046
+ 12028 0
s 12199
+ 12045 0
s 12201
= 12202 193
add0 12028
law 12204
refl 12200
law 12206
subst 12203 12199 12028 12205 12207
addS 12028 0
law 12209
subst 12047 12200 12197 12208 12210
refl 12038
law 12212
subst 12198 12038 12197 12211 12213
= 12035 193
= 12034 1
+ 1 12013
+ 1 12217
+ 51 12218
* 216 12219
+ 5 579
+ 5 12221
+ 51 12222
* 8766 12223
= 12224 1
+ 1 12023
+ 12219 12226
+ 5 12040
+ 12223 12228
= 12229 1
+ 12218 12226
+ 51 12231
+ 12222 12228
+ 51 12233
= 12234 216
= 12233 1
+ 12217 12226
+ 1 12237
+ 12221 12228
+ 5 12239
= 12240 8
= 12239 1
+ 12013 12226
+ 1 12243
+ 579 12228
+ 5 12245
= 12246 8
+ 579 8
+ 5 12084
= 12248 12249
spec 12091 1 12092
spec 12250 12023 12251
refl 12244
law 12253
subst 12247 12243 12025 12252 12254
+ 12221 1
= 12256 12249
spec 22 12013 8548
spec 12257 12226 12258
subst 12242 12244 12026 12255 12259
refl 12238
law 12261
subst 12241 12237 12026 12260 12262
+ 12222 1
+ 5 12256
= 12264 12265
spec 22 12217 8548
spec 12266 12226 12267
subst 12236 12238 12027 12263 12268
refl 12232
law 12270
subst 12235 12231 12027 12269 12271
+ 12223 1
+ 51 12264
= 12273 12274
spec 10651 12218 10652
spec 12275 12226 12276
subst 12230 12232 12028 12272 12277
* 51 12219
* 1 12219
+ 12279 12280
* 51 12223
* 5 12223
+ 12282 12283
= 12284 1
+ 12219 12280
+ 12223 12283
= 12287 12273
= 12283 1
* 1 12218
+ 52 12290
* 5 12222
+ 8598 12292
= 12293 1
+ 1 12290
+ 5 12292
= 12296 8
= 12292 1
* 1 12217
+ 12013 12299
* 5 12221
+ 579 12301
= 12302 12084
* 5 8
+ 579 59
= 12304 12305
spec 73 1 8652
spec 12306 12013 12307
refl 12300
law 12309
subst 12303 12299 12022 12308 12310
spec 12306 12217 12307
subst 12298 12300 12023 12311 12312
refl 12295
law 12314
subst 12297 12290 12023 12313 12315
+ 1 12292
= 12293 12317
refl 12291
law 12319
subst 12318 52 1 8660 12320
subst 12294 12295 12226 12316 12321
spec 8667 12218 8668
subst 12289 12291 12226 12322 12323
refl 12286
law 12325
subst 12288 12280 12226 12324 12326
+ 1 12283
= 12284 12328
= 12282 1
* 51 12218
+ 10776 12331
* 51 12222
+ 10776 12333
= 12334 1
+ 51 12331
+ 51 12333
= 12337 216
= 12333 1
* 51 12217
+ 55 12340
* 51 12221
+ 348 12342
= 12343 1
+ 1 12340
+ 5 12342
= 12346 8
= 12342 1
* 51 12013
+ 55 12349
* 51 579
+ 348 12351
= 12352 1
+ 1 12349
+ 5 12351
= 12355 8
spec 56 12013 1484
refl 12354
law 12358
subst 12356 12349 12013 12357 12359
+ 1 12351
= 12352 12361
refl 12350
law 12363
subst 12362 55 1 9169 12364
subst 12353 12354 12217 12360 12365
spec 10069 1 10070
spec 10068 12013 12367
subst 12348 12350 12217 12366 12368
refl 12345
law 12370
subst 12347 12340 12217 12369 12371
+ 1 12342
= 12343 12373
refl 12341
law 12375
subst 12374 55 1 9169 12376
subst 12344 12345 12218 12372 12377
spec 10068 12217 12367
subst 12339 12341 12218 12378 12379
refl 12336
law 12381
subst 12338 12331 12218 12380 12382
+ 1 12333
= 12334 12384
refl 12332
law 12386
subst 12385 10776 51 10791 12387
subst 12335 12336 12219 12383 12388
spec 10798 12218 10799
subst 12330 12332 12219 12389 12390
refl 12281
law 12392
subst 12329 12279 12219 12391 12393
subst 12285 12286 12227 12327 12394
spec 8770 1 8771
spec 8769 12219 12396
subst 12225 12281 12227 12395 12397
subst 12225 12227 12028 12278 12398
* 216 12030
* 8766 12033
= 12401 8767
= 12033 1
* 216 216
* 8766 8766
= 12405 1
+ 216 12217
spec 10650 12217 11244
* 1 216
+ 10796 12409
* 51 8766
* 5 8766
+ 12411 12412
= 12413 1
+ 216 12409
+ 8766 12412
= 12416 10649
= 12412 1
+ 52 12013
+ 8598 579
+ 1 579
= 12420 12421
refl 12419
law 12423
subst 12422 52 1 8660 12424
spec 8667 1 8668
subst 12418 12419 12217 12425 12426
refl 12415
law 12428
subst 12417 12409 12217 12427 12429
+ 1 12412
= 12413 12431
= 12411 1
+ 10776 348
= 12434 1
+ 51 55
+ 51 348
= 12437 216
refl 12436
law 12439
subst 12438 55 1 9169 12440
+ 1 348
= 12434 12442
refl 10797
law 12444
subst 12443 10776 51 10791 12445
subst 12435 12436 216 12441 12446
spec 10798 1 10799
subst 12433 10797 216 12447 12448
refl 12410
law 12450
subst 12432 10796 216 12449 12451
subst 12414 12415 12407 12430 12452
spec 8769 216 12396
subst 12406 12410 12407 12453 12454
subst 12406 12407 12219 12408 12455
* 216 193
* 8766 6
= 12458 8767
refl 12457
law 12460
subst 12459 193 216 11267 12461
* 1 6
= 12033 12463
refl 12030
law 12465
subst 12464 193 216 11267 12466
subst 12403 12457 12404 12462 12467
subst 12403 12404 12219 12456 12468
refl 12400
law 12470
subst 12402 12030 12219 12469 12471
* 1 12033
= 12034 12473
refl 12031
law 12475
subst 12474 193 216 11267 12476
subst 12216 12400 12220 12472 12477
subst 12216 12220 12028 12399 12478
refl 12032
law 12480
subst 12215 12031 12028 12479 12481
subst 12037 12197 12038 12214 12482
subst 12037 12038 12029 12196 12483
subst 12036 12032 12029 12484 12481
+ 51 216
+ 51 12217
* 12486 12487
+ 51 8766
+ 51 12221
* 12489 12490
= 12491 1
+ 1 12226
+ 51 12493
+ 12487 12494
+ 5 12228
+ 51 12496
+ 12490 12497
= 12498 1
+ 12217 12494
+ 51 12500
+ 12221 12497
+ 51 12502
= 12503 216
= 12502 1
+ 12013 12494
+ 1 12506
+ 579 12497
+ 5 12508
= 12509 8
= 12508 1
+ 12013 12493
+ 51 12512
+ 579 12496
+ 51 12514
= 12515 216
= 12514 1
spec 12250 12226 12251
subst 12517 12244 12026 12255 12518
refl 12513
law 12520
subst 12516 12512 12026 12519 12521
spec 12086 12493 12093
subst 12511 12513 12054 12522 12523
refl 12507
law 12525
subst 12510 12506 12054 12524 12526
spec 12257 12494 12258
subst 12505 12507 12055 12527 12528
subst 12505 12055 12028 12056 12529
refl 12501
law 12531
subst 12504 12500 12028 12530 12532
+ 12490 1
+ 51 12256
= 12534 12535
spec 10651 12217 10652
spec 12536 12494 12537
subst 12499 12501 12029 12533 12538
* 51 12487
* 216 12487
+ 12540 12541
* 51 12490
* 8766 12490
+ 12543 12544
= 12545 1
+ 12487 12541
+ 12490 12544
= 12548 12534
= 12544 1
+ 1 12022
+ 12487 12551
+ 5 12039
+ 12490 12553
= 12554 1
+ 12217 12551
+ 51 12556
+ 12221 12553
+ 51 12558
= 12559 216
= 12558 1
+ 12013 12551
+ 1 12562
+ 579 12553
+ 5 12564
= 12565 8
spec 12250 12022 12251
refl 12563
law 12568
subst 12566 12562 12226 12567 12569
spec 12257 12551 12258
subst 12561 12563 12493 12570 12571
refl 12557
law 12573
subst 12560 12556 12493 12572 12574
spec 12536 12551 12537
subst 12555 12557 12494 12575 12576
* 1 12487
+ 12540 12578
* 5 12490
+ 12543 12580
= 12581 1
+ 12487 12578
+ 12490 12580
= 12584 12534
= 12580 1
+ 52 12299
+ 8598 12301
= 12588 1
+ 1 12299
+ 5 12301
= 12591 8
refl 12590
law 12593
subst 12592 12299 12022 12308 12594
+ 1 12301
= 12588 12596
refl 12587
law 12598
subst 12597 52 1 8660 12599
subst 12589 12590 12551 12595 12600
spec 8667 12217 8668
subst 12586 12587 12551 12601 12602
refl 12583
law 12604
subst 12585 12578 12551 12603 12605
+ 1 12580
= 12581 12607
= 12543 1
+ 10776 12340
+ 10776 12342
= 12611 1
+ 51 12340
+ 51 12342
= 12614 216
refl 12613
law 12616
subst 12615 12340 12217 12369 12617
= 12611 12373
refl 12610
law 12620
subst 12619 10776 51 10791 12621
subst 12612 12613 12487 12618 12622
spec 10798 12217 10799
subst 12609 12610 12487 12623 12624
refl 12579
law 12626
subst 12608 12540 12487 12625 12627
subst 12582 12583 12552 12606 12628
spec 8769 12487 12396
subst 12550 12579 12552 12629 12630
subst 12550 12552 12494 12577 12631
refl 12547
law 12633
subst 12549 12541 12494 12632 12634
+ 1 12544
= 12545 12636
refl 12542
law 12638
subst 12637 12540 12487 12625 12639
subst 12546 12547 12495 12635 12640
* 12489 1
+ 55 8767
= 12642 12643
spec 8770 216 8771
spec 12644 12487 12645
subst 12492 12542 12495 12641 12646
subst 12492 12495 12029 12539 12647
* 193 1
s 12649
* 12486 12650
* 12489 12019
= 12652 12642
= 12019 1
+ 12217 51
+ 12221 51
= 12656 1
+ 51 12013
+ 1 12658
spec 10101 12013 10103
+ 12013 51
+ 1 12661
+ 579 51
+ 5 12663
= 12664 8
= 12084 12421
spec 15 12013 1484
spec 12666 51 12667
refl 12662
law 12669
subst 12665 12661 12658 12668 12670
spec 12257 51 12258
subst 12657 12662 12659 12671 12672
subst 12657 12659 12487 12660 12673
s 12217
= 1 12656
+ 12217 0
s 12677
+ 12221 0
s 12679
= 12680 193
add0 12217
law 12682
refl 12678
law 12684
subst 12681 12677 12217 12683 12685
addS 12217 0
law 12687
subst 12657 12678 12675 12686 12688
refl 12655
law 12690
subst 12676 12655 12675 12689 12691
= 12019 193
= 12018 1
* 216 1
* 8766 5
= 12696 1
+ 55 12013
+ 348 579
= 12699 12421
refl 12698
law 12701
subst 12700 55 1 9169 12702
spec 8769 1 12396
subst 12697 12698 12217 12703 12704
= 12018 64
refl 12649
law 12707
subst 12706 193 216 11267 12708
subst 12694 12695 12217 12705 12709
refl 12650
law 12711
subst 12693 12649 12217 12710 12712
subst 12654 12675 12655 12692 12713
subst 12654 12655 12487 12674 12714
refl 12651
law 12716
subst 12653 12650 12487 12715 12717
* 1 12019
= 12020 12719
s 193
= 1972 1
+ 216 51
+ 8766 51
= 12724 1
+ 51 11248
+ 51 11216
= 12727 216
refl 12726
law 12729
subst 12728 11248 216 11250 12730
spec 10650 51 11244
subst 12725 12726 12486 12731 12732
s 216
= 1 12724
+ 216 0
s 12736
+ 8766 0
s 12738
= 12739 193
add0 216
law 12741
refl 12737
law 12743
subst 12740 12736 216 12742 12744
addS 216 0
law 12746
subst 12725 12737 12734 12745 12747
refl 12723
law 12749
subst 12735 12723 12734 12748 12750
= 1972 193
refl 12721
law 12753
subst 12752 193 216 11267 12754
subst 12722 12734 12723 12751 12755
subst 12722 12723 12486 12733 12756
* 12721 12650
refl 12758
law 12759
subst 12720 12721 12486 12757 12760
subst 12021 12651 12488 12718 12761
subst 12021 12488 12029 12648 12762
subst 12021 12029 12032 12485 12763
subst 12016 193 5 12017 12764
mp 12009 12010 12765
intro 12766
mp 12006 1484 12767
intro 12768
gen 12769
mp 196 11999 12770
intro 12771
dne 12772
intro 12773
gen 12774
mp 587 11997 12775
intro 12776
= 8 253
imp 12778 89
all 12779
imp 12780 89
imp 12781 564
imp 220 12782
all 12783
imp 12784 568
imp 12785 89
imp 12786 89
imp 220 12787
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
imp 576 12792
all 12793
= 8 0
imp 12795 89
all 12796
imp 12797 89
imp 12798 564
imp 220 12799
all 12800
imp 12801 200
imp 12802 89
imp 12803 89
imp 220 12804
imp 12805 89
imp 12806 89
all 12807
imp 12808 89
ind 576
= 59 168
imp 12811 89
all 12812
imp 12813 89
imp 12798 12814
imp 220 12815
all 12816
imp 102 89
imp 12817 12818
imp 12819 89
imp 12820 89
imp 482 12821
imp 12822 89
spec 12807 193 1484
mp 482 1484 11181
= 216 0
imp 12826 89
all 12827
imp 12828 89
spec 181 0 1484
spec 1600 0 1603
mp 220 12831 1484
mp 12798 12832 1484
mp 12829 12830 12833
intro 12834
dne 12835
intro 12836
intro 12837
gen 12838
mp 12817 1484 12839
mp 102 12840 7892
intro 12841
mp 12820 12825 12842
intro 12843
mp 12823 12824 12844
intro 12845
mp 12809 12810 12846
= 8 230
imp 12848 89
all 12849
imp 12850 89
imp 12851 564
imp 220 12852
all 12853
imp 781 89
imp 12854 12855
imp 12856 89
imp 12857 89
imp 220 12858
imp 12859 89
imp 12860 89
all 12861
imp 12862 89
* 5 168
= 216 12864
imp 12865 89
all 12866
imp 12867 89
* 17 253
= 59 12869
imp 12870 89
all 12871
imp 12872 89
imp 12781 12873
imp 220 12874
all 12875
= 113 12864
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
imp 12876 12881
imp 12882 89
imp 12883 89
imp 12868 12884
imp 12885 89
spec 12861 12463 1484
= 216 168
imp 12888 89
all 12889
imp 12890 89
spec 532 1 1484
spec 531 6 12892
mp 220 12893 1484
spec 482 5 1484
mp 12891 12894 12895
mp 12868 1484 12896
= 1 168
imp 12898 89
= 70 112
imp 12900 89
all 12901
imp 12902 89
= 70 148
imp 12904 89
all 12905
imp 12906 89
imp 12903 12907
spec 545 1 1484
spec 544 5 12909
spec 12908 168 12910
imp 603 651
imp 220 12912
spec 12913 1 1484
mp 220 12914 1484
spec 547 17 10483
spec 209 168 10481
mp 12781 12917 1484
mp 12899 12918 1484
mp 270 12916 12919
mp 560 12915 12920
mp 564 12911 12921
mp 12873 1484 12922
intro 12923
= 64 12864
spec 12871 5 1484
= 10604 12869
subst 1585 1 168 1484 1589
* 1 253
= 258 12929
spec 66 168 1484
spec 12930 5 12931
subst 12927 168 1 12928 12932
mp 12925 12926 12933
intro 12934
mp 12873 1484 12935
intro 12936
mp 12899 12924 12937
intro 12938
dne 12939
intro 12940
intro 12941
gen 12942
mp 12876 1484 12943
= 8 12864
imp 12945 89
all 12946
imp 12947 89
spec 6989 1 6990
spec 8067 12463 12949
mp 121 12950 1484
spec 555 1 1484
spec 554 6 12952
mp 12891 12953 12895
mp 12948 12951 12954
mp 12880 12944 12955
intro 12956
mp 12883 12897 12957
intro 12958
mp 12886 12887 12959
intro 12960
intro 12961
mp 121 1484 1484
intro 12963
intro 12964
mp 569 1484 12965
intro 12966
dne 12967
mp 121 12962 12968
intro 12969
mp 567 1484 1484
intro 12971
intro 12972
mp 569 1484 12973
intro 12974
dne 12975
mp 567 12970 12976
intro 12977
mp 570 1484 1484
intro 12979
intro 12980
mp 572 1484 12981
intro 12982
dne 12983
mp 570 12978 12984
intro 12985
mp 572 1484 7152
intro 12987
dne 12988
mp 220 12986 12989
intro 12990
mp 573 12991 1484
mp 12863 1484 12992
intro 12993
gen 12994
mp 575 1484 12995
intro 12996
dne 12997
intro 12998
gen 12999
mp 12794 12847 13000
gen 13001
mp 578 12777 13002
intro 13003
+ 8601 1
= 13005 69
imp 13006 89
all 13007
imp 13008 89
= 25 8601
imp 13010 89
all 13011
imp 13012 89
= 113 9453
imp 13014 89
all 13015
imp 13016 89
+ 9453 1
= 13018 5
imp 13019 89
all 13020
imp 13021 89
imp 13022 121
imp 13017 13023
spec 8068 8598 8069
spec 13024 59 13025
= 5 8598
imp 2694 121
spec 110 5 1484
spec 13028 8598 13029
= 1 8601
refl 8598
law 13032
subst 13031 8598 5 8624 13033
mp 13027 13030 13034
mp 13013 13026 13035
= 13018 148
imp 13037 89
all 13038
imp 13039 89
imp 220 13040
imp 10291 13041
= 147 9464
imp 13043 89
all 13044
imp 13045 89
imp 108 13046
imp 8117 13047
all 13048
= 6719 112
imp 13050 89
all 13051
imp 13052 89
* 232 17
+ 13054 1
= 13055 148
imp 13056 89
all 13057
imp 13058 89
imp 108 13059
imp 13053 13060
all 13061
all 13062
spec 157 5 1484
spec 13063 5 13064
spec 13049 51 13065
spec 13042 1 13066
mp 7187 13067 7189
mp 220 13068 1484
mp 13009 13036 13069
intro 13070
gen 13071
gen 13072
mp 556 13004 13073
intro 13074
+ 11218 1
= 13076 11216
imp 13077 89
all 13078
imp 13079 89
= 9331 18
imp 13081 89
all 13082
imp 13083 89
imp 13084 8065
all 13085
spec 166 5 1484
spec 13086 1 13087
spec 164 51 13088
= 169 11216
imp 13090 89
all 13091
imp 13092 89
= 13076 168
imp 13094 89
all 13095
imp 13096 89
+ 9616 1
= 13098 253
imp 13099 89
all 13100
imp 13101 89
= 13098 5
imp 13103 89
all 13104
imp 13105 89
imp 7252 13106
imp 13102 13107
+ 8779 1
= 13109 17
imp 13110 89
all 13111
imp 13112 89
= 13109 5
imp 13114 89
all 13115
imp 13116 89
imp 108 13117
imp 13113 13118
all 13119
spec 125 11216 1484
spec 13120 6 13121
spec 13108 11248 13122
= 11216 6
imp 11220 13106
spec 110 11216 1484
spec 13125 6 13126
refl 6
law 13128
subst 12898 6 8766 11237 13129
subst 11220 8766 6 13130 11217
mp 13124 13127 13131
mp 13097 13123 13132
= 7 11216
imp 13134 89
all 13135
imp 13136 89
= 425 168
imp 13138 89
all 13139
imp 13140 89
imp 186 7252
imp 13141 13142
spec 7261 193 7262
spec 13143 11248 13144
mp 173 13145 1484
= 193 11248
imp 11247 186
spec 110 193 1484
spec 13148 11248 13149
subst 11251 11248 216 11250 11265
subst 11247 216 11248 13151 11267
mp 13147 13150 13152
mp 13137 13146 13153
mp 13093 13133 13154
mp 13080 13089 13155
intro 13156
gen 13157
gen 13158
mp 549 13075 13159
intro 13160
= 9110 588
imp 13162 89
all 13163
imp 13164 89
* 112 64
= 13166 69
spec 13163 64 1484
* 127 9263
= 13169 1
* 534 5
* 9464 17
= 13172 10604
refl 13171
law 13174
subst 13173 534 17 1484 13175
= 1 13172
spec 9973 1 9974
spec 9499 5 13178
subst 13177 13171 13166 13179 13175
subst 13170 13171 69 13176 13180
mp 13167 13168 13181
intro 13182
mp 13165 1484 13183
intro 13184
gen 13185
mp 537 1484 13186
intro 13187
dne 13188
intro 13189
gen 13190
gen 13191
gen 13192
mp 546 13161 13193
intro 13194
+ 10776 1
= 13196 69
imp 13197 89
all 13198
imp 13199 89
= 216 10776
imp 13201 89
all 13202
imp 13203 89
= 13196 5
imp 13205 89
all 13206
imp 13207 89
imp 13208 220
imp 13204 13209
spec 1601 10776 1602
spec 13210 59 13211
= 51 10776
= 51 1
imp 13214 220
spec 110 51 1484
spec 13215 10776 13216
= 1 10776
refl 10776
law 13219
subst 13218 10776 51 10791 13220
mp 13213 13217 13221
mp 13204 13212 13222
= 13196 148
imp 13224 89
all 13225
imp 13226 89
imp 220 13227
imp 713 13228
= 8136 9464
imp 13230 89
all 13231
imp 13232 89
imp 108 13233
imp 599 13234
all 13235
spec 8151 5 8152
spec 13236 51 13237
spec 13229 1 13238
mp 525 13239 1484
mp 220 13240 1484
mp 13200 13223 13241
intro 13242
intro 13243
gen 13244
gen 13245
mp 533 13195 13246
intro 13247
imp 308 89
all 13249
+ 690 5
= 13251 17
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
imp 332 13256
imp 13257 89
imp 13258 89
all 13259
imp 13260 89
* 193 5
spec 509 13262 1484
spec 13261 17 13263
imp 340 89
all 13265
imp 13266 89
spec 13265 1 1484
= 13251 232
imp 13269 89
all 13270
imp 13271 89
imp 13272 89
imp 332 13273
imp 13274 89
imp 13275 340
* 616 1
+ 13277 5
= 13278 732
imp 13279 89
all 13280
imp 13281 89
imp 13282 89
imp 6848 13283
imp 13284 89
imp 13285 7227
all 13286
= 301 739
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
imp 290 13292
imp 13293 89
= 739 292
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
imp 290 13299
imp 13300 89
imp 13294 13301
all 13302
all 13303
spec 514 112 1484
spec 13304 17 13305
spec 13287 5 13306
spec 13276 1 13307
mp 308 13308 1484
mp 299 13268 13309
intro 13310
mp 13267 1484 13311
intro 13312
gen 13313
mp 13250 13264 13314
intro 13315
dne 13316
gen 13317
gen 13318
gen 13319
mp 521 13248 13320
intro 13321
mp 290 1484 1484
intro 13323
intro 13324
mp 307 1484 13325
intro 13326
dne 13327
mp 290 1484 13328
mp 305 1484 1484
intro 13330
intro 13331
mp 307 1484 13332
intro 13333
dne 13334
spec 323 1 1484
+ 8002 17
= 13337 42
= 690 320
spec 66 286 1484
spec 13339 1 13340
refl 301
law 13342
subst 13338 300 291 13341 13343
= 1 13337
subst 13345 301 127 1484 13343
subst 4118 301 292 13344 13346
mp 293 13336 13347
intro 13348
mp 325 1484 13349
intro 13350
gen 13351
mp 304 13335 13352
intro 13353
dne 13354
mp 296 13329 13355
intro 13356
intro 13357
gen 13358
gen 13359
gen 13360
gen 13361
mp 515 13322 13362
intro 13363
= 271 168
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
imp 270 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
imp 508 13374
all 13375
= 7 168
imp 13377 89
all 13378
imp 13379 89
+ 12000 5
= 13381 0
imp 13382 89
all 13383
imp 13384 89
imp 13385 89
imp 13380 13386
imp 13387 89
imp 13388 89
all 13389
imp 13390 89
ind 508
+ 58 0
= 13393 0
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
imp 482 13398
imp 13399 89
spec 13389 0 1484
* 193 0
+ 13402 0
= 13403 0
spec 13395 0 1484
* 6 0
+ 13406 0
= 13407 1
mul0 193
law 13409
add0 13402
law 13411
subst 13408 13402 0 13410 13412
mp 13404 13405 13413
intro 13414
mp 13397 12825 13415
intro 13416
mp 13400 13401 13417
intro 13418
mp 13391 13392 13419
+ 241 5
= 13421 253
imp 13422 89
all 13423
imp 13424 89
imp 13425 89
imp 10269 13426
imp 13427 89
imp 13428 89
all 13429
imp 13430 89
mp 502 1484 1484
intro 13432
intro 13433
mp 504 1484 13434
intro 13435
dne 13436
+ 11393 5
= 13438 230
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
imp 10360 13443
imp 13444 89
imp 13445 89
all 13446
imp 13447 89
= 6 253
imp 13449 89
+ 3897 1
= 13451 230
imp 13452 89
all 13453
imp 13454 89
+ 241 168
= 13456 253
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
imp 13455 13461
imp 13462 89
spec 13446 6 1484
imp 11215 89
= 381 5
imp 13466 89
all 13467
imp 13468 89
imp 13465 13469
imp 7252 13470
spec 210 6 1484
spec 13471 253 13472
mp 7195 13473 1484
mp 13450 13474 1484
mp 13455 1484 13475
+ 258 6
= 13477 168
spec 13458 1 1484
+ 238 168
= 13480 1
s 271
+ 238 17
s 13483
= 13484 193
refl 13482
law 13486
subst 13485 271 17 1484 13487
addS 258 5
law 13489
subst 13481 13482 168 13488 13490
mp 13478 13479 13491
intro 13492
mp 13460 13476 13493
intro 13494
mp 13463 13464 13495
intro 13496
mp 13448 1484 13497
intro 13498
+ 241 0
= 13500 253
imp 13501 89
all 13502
imp 13503 89
imp 13504 89
imp 8125 13505
imp 13506 89
spec 13446 0 1484
spec 482 112 1484
mp 8125 1484 13509
* 253 193
+ 13511 0
= 13512 168
spec 13502 193 1484
* 230 6
+ 13515 0
= 13516 1
+ 258 253
+ 238 230
= 13519 1
+ 64 1
+ 64 168
= 13521 13522
= 1 230
subst 12898 6 253 1484 13129
refl 253
law 13526
subst 13524 253 6 13525 13527
+ 58 6
refl 13529
law 13530
subst 13523 6 253 13528 13531
subst 13520 13477 168 13491 13532
mulS 253 1
law 13534
add0 13511
law 13536
subst 13517 13511 13518 13535 13537
subst 13517 13518 168 13533 13538
mp 13513 13514 13539
intro 13540
mp 13504 13510 13541
intro 13542
mp 13507 13508 13543
intro 13544
mp 13448 1484 13545
intro 13546
mp 13450 13499 13547
intro 13548
dne 13549
mp 13448 1484 13550
intro 13551
gen 13552
mp 501 13437 13553
intro 13554
dne 13555
intro 13556
mp 270 1484 1484
intro 13558
intro 13559
mp 504 1484 13560
intro 13561
dne 13562
mp 270 13557 13563
mp 13431 1484 13564
intro 13565
gen 13566
mp 507 1484 13567
intro 13568
dne 13569
intro 13570
gen 13571
mp 13376 13420 13572
gen 13573
mp 510 13364 13574
intro 13575
s 363
s 13577
= 13578 355
imp 13579 89
all 13580
imp 13581 89
imp 13582 89
imp 353 13583
imp 13584 89
= 13578 372
imp 13586 89
all 13587
imp 13588 89
imp 13589 89
imp 370 13590
imp 13591 89
= 13578 321
imp 13593 89
all 13594
imp 13595 89
imp 13596 89
imp 319 13597
imp 13598 89
= 13578 393
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
imp 391 13604
imp 13605 89
= 13578 411
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
imp 409 13611
imp 13612 89
imp 13606 13613
imp 13599 13614
imp 385 13615
all 13616
all 13617
all 13618
imp 13592 89
imp 13619 13620
imp 13621 89
imp 13622 89
imp 13592 13623
imp 13624 89
imp 13625 89
imp 13585 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
spec 496 13578 1484
s 10776
= 216 13633
imp 13634 89
all 13635
imp 13636 89
* 1 13633
+ 13638 0
= 13578 13639
imp 13640 89
all 13641
imp 13642 89
imp 13643 89
imp 13637 13644
imp 13645 89
* 363 51
s 13647
= 364 13648
imp 13649 89
all 13650
imp 13651 89
* 1 13648
+ 13653 51
= 13578 13654
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
imp 13652 13659
imp 13660 89
* 253 51
s 13662
= 169 13663
imp 13664 89
all 13665
imp 13666 89
* 1 13663
+ 13668 17
= 13578 13669
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
imp 13667 13674
imp 13675 89
* 380 51
s 13677
= 7 13678
imp 13679 89
all 13680
imp 13681 89
* 1 13678
+ 13683 5
= 13578 13684
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
imp 13682 13689
imp 13690 89
* 403 51
s 13692
= 402 13693
imp 13694 89
all 13695
imp 13696 89
* 1 13693
+ 13698 18
= 13578 13699
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
imp 13697 13704
imp 13705 89
imp 13691 13706
imp 13676 13707
imp 385 13708
all 13709
all 13710
all 13711
imp 13661 89
imp 13712 13713
imp 13714 89
imp 13715 89
imp 13661 13716
imp 13717 89
imp 13718 89
imp 13646 13719
imp 13720 89
spec 13629 51 1484
+ 51 51
= 13723 13633
spec 13635 51 1484
= 1 13633
= 13633 1
= 1 13723
= 13723 1
+ 51 0
s 13730
= 13731 193
add0 51
law 13733
refl 13731
law 13735
subst 13732 13730 51 13734 13736
addS 51 0
law 13738
subst 13729 13731 363 13737 13739
refl 13723
law 13741
subst 13728 13723 363 13740 13742
= 13633 193
refl 13633
law 13745
subst 13744 10776 51 10791 13746
subst 13727 363 13723 13743 13747
subst 13726 13633 13723 13748 13746
mp 13724 13725 13749
intro 13750
mp 13637 1484 13751
* 363 13633
+ 13753 0
= 13578 13754
spec 13641 363 1484
= 13578 1
+ 51 13723
+ 51 13758
= 1 13754
= 13754 1
+ 13759 0
add0 13759
law 13763
= 13754 11253
= 13753 1
* 13723 13723
= 13767 1
+ 13723 13723
+ 13723 1
= 13770 12486
spec 10651 51 10652
spec 13771 13723 13772
* 51 13723
+ 13774 13774
= 13775 1
+ 13723 13774
= 13777 13770
= 13774 1
+ 10776 10776
= 13780 1
+ 51 10776
= 13782 216
refl 13782
law 13784
subst 13783 10776 51 10791 13785
+ 1 10776
= 13780 13787
refl 13780
law 13789
subst 13788 10776 51 10791 13790
subst 13781 13782 13723 13786 13791
spec 10798 51 10799
subst 13779 13780 13723 13792 13793
refl 13777
law 13795
subst 13778 13774 13723 13794 13796
+ 1 13774
= 13775 13798
refl 13775
law 13800
subst 13799 13774 13723 13794 13801
subst 13776 13777 13769 13797 13802
* 13723 1
+ 55 55
= 13804 13805
spec 8770 51 8771
spec 13806 13723 13807
subst 13768 13775 13769 13803 13808
subst 13768 13769 13759 13773 13809
* 13723 13633
= 13811 13804
refl 13811
law 13813
subst 13812 13633 13723 13748 13814
= 13753 13638
refl 13753
law 13817
subst 13816 363 13723 13743 13818
subst 13766 13811 13767 13815 13819
subst 13766 13767 13759 13810 13820
refl 13754
law 13822
subst 13765 13753 13759 13821 13823
subst 13761 13762 13759 13764 13824
subst 13760 13754 13759 13825 13823
+ 13758 51
= 13827 1
+ 13723 51
+ 51 13829
= 13830 216
spec 13771 51 13772
refl 13830
law 13833
subst 13831 13829 13758 13832 13834
+ 13758 1
+ 51 13770
= 13836 13837
spec 10651 13723 10652
spec 13838 51 13839
subst 13828 13830 13759 13835 13840
s 13758
= 1 13827
+ 13758 0
s 13844
= 13845 193
add0 13758
law 13847
refl 13845
law 13849
subst 13846 13844 13758 13848 13850
addS 13758 0
law 13852
subst 13828 13845 13842 13851 13853
refl 13827
law 13855
subst 13843 13827 13842 13854 13856
= 13578 193
= 13577 1
s 13723
= 1 13829
= 13829 1
+ 13723 0
s 13863
= 13864 193
add0 13723
law 13866
refl 13864
law 13868
subst 13865 13863 13723 13867 13869
addS 13723 0
law 13871
subst 13862 13864 13860 13870 13872
refl 13829
law 13874
subst 13861 13829 13860 13873 13875
= 13577 193
refl 13577
law 13878
subst 13877 363 13723 13743 13879
subst 13859 13860 13829 13876 13880
subst 13859 13829 13758 13832 13881
refl 13578
law 13883
subst 13858 13577 13758 13882 13884
subst 13757 13842 13827 13857 13885
subst 13757 13827 13759 13841 13886
subst 13757 13759 13754 13826 13887
mp 13755 13756 13888
intro 13889
mp 13643 13752 13890
intro 13891
mp 13646 1484 13892
+ 363 51
= 13894 13648
spec 13650 51 1484
= 13894 1
= 1 13648
= 13648 1
= 13648 193
= 13647 1
* 13723 51
= 13902 1
spec 13806 51 13807
subst 13903 13780 13723 13792 13904
= 13647 52
refl 13647
law 13907
subst 13906 363 13723 13743 13908
subst 13901 13902 13723 13905 13909
refl 13648
law 13911
subst 13900 13647 13723 13910 13912
subst 13899 13860 13829 13876 13913
subst 13899 13829 13758 13832 13914
subst 13898 13648 13758 13915 13912
= 13894 11248
refl 13894
law 13918
subst 13917 363 13723 13743 13919
subst 13897 13829 13758 13832 13920
subst 13897 13758 13648 13916 13921
mp 13895 13896 13922
intro 13923
mp 13652 1484 13924
* 51 13648
+ 13926 51
= 13578 13927
spec 13656 51 1484
= 1 13927
= 13927 1
= 13927 11248
= 13926 1
* 51 13758
= 13934 1
+ 10776 13774
= 13936 1
+ 51 13774
= 13938 216
refl 13938
law 13940
subst 13939 13774 13723 13794 13941
= 13936 13798
refl 13936
law 13944
subst 13943 10776 51 10791 13945
subst 13937 13938 13758 13942 13946
spec 10798 13723 10799
subst 13935 13936 13758 13947 13948
= 13926 55
refl 13926
law 13951
subst 13950 13648 13758 13915 13952
subst 13933 13934 13758 13949 13953
refl 13927
law 13955
subst 13932 13926 13758 13954 13956
subst 13931 13827 13759 13841 13957
subst 13930 13927 13759 13958 13956
subst 13757 13759 13927 13959 13887
mp 13928 13929 13960
intro 13961
mp 13658 13925 13962
intro 13963
mp 13661 1484 13964
= 381 253
imp 13966 89
all 13967
imp 13968 89
spec 181 168 1484
= 3699 51
imp 13971 89
all 13972
imp 13973 89
imp 220 3883
imp 13974 13975
spec 3896 51 3898
spec 13976 168 13977
mp 385 13978 1484
mp 8121 13979 8156
mp 13969 13970 13980
intro 13981
dne 13982
intro 13983
intro 13984
intro 13985
gen 13986
gen 13987
gen 13988
mp 13712 1484 13989
mp 13661 13990 13964
intro 13991
mp 13715 13965 13992
intro 13993
mp 13718 13893 13994
intro 13995
mp 13721 13722 13996
intro 13997
mp 13631 13632 13998
intro 13999
mp 498 13576 14000
intro 14001
imp 97 482
spec 175 0 1484
spec 14003 1 14004
mp 97 14005 2037
gen 14006
mp 483 14002 14007
intro 14008
imp 459 13615
all 14010
all 14011
all 14012
imp 13585 89
imp 14013 14014
imp 14015 89
imp 14016 89
imp 13592 14017
imp 14018 89
imp 14019 89
imp 13585 14020
imp 14021 89
imp 14022 89
all 14023
imp 14024 89
spec 476 13578 1484
imp 459 13708
all 14027
all 14028
all 14029
imp 13646 89
imp 14030 14031
imp 14032 89
imp 14033 89
imp 13661 14034
imp 14035 89
imp 14036 89
imp 13646 14037
imp 14038 89
spec 14023 51 1484
= 2 253
imp 14041 89
all 14042
imp 14043 89
= 3699 0
imp 14045 89
all 14046
imp 14047 89
imp 97 3883
imp 14048 14049
spec 3896 0 3898
spec 14050 168 14051
mp 459 14052 1484
spec 97 168 1484
mp 14044 14053 14054
mp 13969 13970 14055
intro 14056
dne 14057
intro 14058
intro 14059
intro 14060
gen 14061
gen 14062
gen 14063
mp 14030 1484 14064
mp 13646 14065 13892
intro 14066
mp 14033 13965 14067
intro 14068
mp 14036 13893 14069
intro 14070
mp 14039 14040 14071
intro 14072
mp 14025 14026 14073
intro 14074
mp 478 14009 14075
intro 14076
= 5 51
= 17 51
= 231 4783
imp 14080 89
all 14081
imp 14082 89
+ 4788 127
= 112 14084
imp 14085 89
all 14086
imp 14087 89
imp 14088 89
imp 14083 14089
imp 14090 89
imp 5346 3265
imp 14091 14092
= 169 3607
imp 14094 89
all 14095
imp 14096 89
+ 3612 17
= 127 14098
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
imp 14097 14103
imp 14104 89
= 7 3607
imp 14106 89
all 14107
imp 14108 89
+ 3612 5
= 127 14110
imp 14111 89
all 14112
imp 14113 89
imp 14114 89
imp 14109 14115
imp 14116 89
imp 14117 104
imp 14105 14118
all 14119
spec 344 51 4466
spec 14120 17 14121
spec 14093 51 14122
mp 437 14123 1484
mp 379 14124 1484
intro 14125
mp 437 1484 1484
intro 14127
intro 14128
mp 439 1484 14129
intro 14130
dne 14131
mp 437 14126 14132
intro 14133
mp 424 1484 1484
intro 14135
intro 14136
mp 439 1484 14137
intro 14138
dne 14139
mp 424 14134 14140
intro 14141
mp 440 1484 1484
intro 14143
intro 14144
mp 442 1484 14145
intro 14146
dne 14147
mp 440 14142 14148
intro 14149
mp 442 1484 4349
intro 14151
dne 14152
mp 379 14150 14153
intro 14154
mp 443 1484 1484
intro 14156
intro 14157
mp 445 1484 14158
intro 14159
dne 14160
mp 443 14155 14161
intro 14162
mp 445 1484 4365
intro 14164
dne 14165
mp 362 14163 14166
intro 14167
mp 446 14168 1484
mp 14079 1484 14169
intro 14170
gen 14171
mp 448 1484 14172
intro 14173
dne 14174
mp 14078 1484 14175
intro 14176
gen 14177
mp 451 1484 14178
intro 14179
dne 14180
intro 14181
gen 14182
mp 455 14077 14183
intro 14184
+ 690 17
= 14186 232
imp 14187 89
all 14188
imp 14189 89
imp 14190 89
imp 319 14191
imp 14192 89
+ 8178 112
= 14194 732
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
imp 7983 14199
imp 14200 89
+ 8178 5
= 14202 732
imp 14203 89
all 14204
imp 14205 89
imp 14206 89
imp 5683 14207
imp 14208 89
imp 14209 2694
imp 14201 14210
+ 8190 17
= 14212 739
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
imp 7358 14217
imp 14218 89
= 7 7354
imp 14220 89
all 14221
imp 14222 89
+ 8190 5
= 14224 739
imp 14225 89
all 14226
imp 14227 89
imp 14228 89
imp 14223 14229
imp 14230 89
imp 14231 104
imp 14219 14232
all 14233
= 259 835
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
imp 257 14239
imp 14240 89
= 271 835
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
imp 270 14246
imp 14247 89
imp 14248 104
imp 14241 14249
all 14250
all 14251
spec 283 127 1484
spec 14252 285 14253
spec 14234 5 14254
spec 14211 1 14255
imp 5692 14209
+ 8212 5
= 14258 739
imp 14259 89
all 14260
imp 14261 89
imp 14262 89
imp 738 14263
imp 14264 89
imp 748 14265
all 14266
= 835 292
imp 14268 89
all 14269
imp 14270 89
imp 14271 89
imp 290 14272
imp 14273 89
= 301 835
imp 14275 89
all 14276
imp 14277 89
imp 14278 89
imp 290 14279
imp 14280 89
imp 14274 14281
all 14282
all 14283
spec 312 127 1484
spec 14284 112 14285
spec 14267 17 14286
spec 14257 5 14287
mp 328 14288 1484
mp 14193 14256 14289
spec 14257 1 14287
mp 340 14291 1484
mp 13275 14290 14292
intro 14293
intro 14294
gen 14295
gen 14296
gen 14297
gen 14298
gen 14299
mp 347 14185 14300
intro 14301
mp 298 1484 13325
intro 14303
dne 14304
mp 290 1484 14305
spec 14188 1 1484
= 13337 1
subst 14308 292 127 7922 13344
mp 302 14307 14309
intro 14310
mp 14190 1484 14311
intro 14312
gen 14313
mp 295 7915 14314
intro 14315
dne 14316
mp 305 14306 14317
intro 14318
intro 14319
gen 14320
gen 14321
gen 14322
gen 14323
mp 313 14302 14324
intro 14325
imp 243 89
all 14327
= 239 13483
= 1982 1751
imp 14330 2960
= 8780 13
= 232 5
imp 14332 14333
all 14334
spec 46 112 1484
spec 14335 17 14336
spec 14331 238 14337
+ 3400 127
= 14339 1
+ 11393 112
+ 3400 112
= 14341 14342
imp 560 2694
imp 121 14344
spec 214 5 1484
spec 14345 1 14346
= 425 233
imp 14348 89
all 14349
imp 14350 89
= 231 1143
imp 14352 89
all 14353
imp 14354 89
+ 951 112
= 14356 732
+ 11393 127
= 14358 732
imp 14359 204
imp 14357 14360
imp 14355 14361
= 1370 903
imp 14363 89
all 14364
imp 14365 89
+ 1144 127
= 14367 739
* 1143 1
+ 14369 232
= 14370 739
imp 14371 204
imp 14368 14372
imp 14366 14373
all 14374
= 1780 981
imp 14376 89
all 14377
imp 14378 89
+ 1876 232
= 14380 835
* 903 1
+ 14382 17
= 14383 835
imp 14384 204
imp 14381 14385
imp 14379 14386
all 14387
all 14388
= 231 1174
imp 14390 89
all 14391
imp 14392 89
+ 2280 112
= 14394 868
* 981 1
+ 14396 17
= 14397 868
imp 14398 204
imp 14395 14399
imp 14393 14400
all 14401
all 14402
all 14403
= 239 1638
= 242 1638
imp 14406 204
imp 14405 14407
imp 237 14408
all 14409
all 14410
all 14411
all 14412
spec 251 232 1484
spec 14413 127 14414
spec 14404 17 14415
spec 14389 112 14416
spec 14375 1 14417
spec 14362 5 14418
mp 14351 14419 1484
mp 243 14420 1484
mp 240 14421 1484
mp 108 14347 14422
= 1370 1143
imp 14424 89
all 14425
imp 14426 89
= 14339 732
= 14341 732
imp 14429 560
imp 14428 14430
imp 14427 14431
= 1780 903
imp 14433 89
all 14434
imp 14435 89
+ 1144 232
= 14437 739
+ 14369 127
= 14439 739
imp 14440 204
imp 14438 14441
imp 14436 14442
all 14443
= 1808 981
imp 14445 89
all 14446
imp 14447 89
+ 1876 732
= 14449 835
imp 14450 14385
imp 14448 14451
all 14452
all 14453
spec 14404 112 14415
spec 14454 17 14455
spec 14444 5 14456
spec 14432 1 14457
mp 237 14458 1484
mp 240 14459 1484
mp 243 14460 1484
mp 204 14423 14461
subst 2003 5 1 14462 2035
subst 1585 1 5 14463 1589
refl 13483
law 14465
subst 14343 5 1 14464 14466
= 1 14356
refl 242
law 14469
subst 14468 242 232 1484 14470
subst 2962 242 13483 14467 14471
subst 14340 232 13483 14472 1484
mp 14329 14338 14473
mp 2749 1484 14474
intro 14475
gen 14476
mp 14328 1484 14477
intro 14478
dne 14479
mp 37 1484 14480
intro 14481
gen 14482
mp 262 1484 14483
intro 14484
dne 14485
intro 14486
mp 275 1484 1484
intro 14488
intro 14489
mp 277 1484 14490
intro 14491
dne 14492
mp 275 14487 14493
intro 14494
mp 277 1484 13560
intro 14496
dne 14497
mp 270 14495 14498
intro 14499
mp 278 14500 1484
intro 14501
mp 263 1484 1484
intro 14503
intro 14504
mp 265 1484 14505
intro 14506
dne 14507
mp 263 14502 14508
intro 14509
mp 257 1484 1484
intro 14511
intro 14512
mp 265 1484 14513
intro 14514
dne 14515
mp 257 14510 14516
intro 14517
mp 266 14518 1484
intro 14519
intro 14520
gen 14521
gen 14522
gen 14523
gen 14524
mp 284 14326 14525
intro 14526
s 14339
+ 14528 1
= 14529 14339
imp 14530 89
all 14531
imp 14532 89
spec 181 239 1484
+ 14356 1
= 14535 14339
imp 14536 89
all 14537
imp 14538 89
= 14529 14356
imp 14540 89
all 14541
imp 14542 89
+ 3672 232
s 14544
+ 14545 1
* 1143 17
+ 14547 127
= 14546 14548
imp 14549 89
all 14550
imp 14551 89
+ 14548 1
= 14553 5
imp 14554 89
all 14555
imp 14556 89
= 14546 5
imp 14558 89
all 14559
imp 14560 89
imp 14557 14561
imp 14552 14562
+ 4195 732
s 14564
+ 14565 1
= 14566 17
imp 14567 89
all 14568
imp 14569 89
= 14566 5
imp 14571 89
all 14572
imp 14573 89
imp 108 14574
imp 14570 14575
all 14576
s 239
spec 125 14578 1484
spec 14577 242 14579
spec 14563 239 14580
+ 3400 233
+ 14582 1
= 14583 14356
imp 14584 89
all 14585
imp 14586 89
= 14529 14582
imp 14588 89
all 14589
imp 14590 89
+ 3672 1143
= 14546 14592
imp 14593 89
all 14594
imp 14595 89
+ 14592 1
= 14597 5
imp 14598 89
all 14599
imp 14600 89
imp 14601 14561
imp 14596 14602
spec 14577 13519 14579
spec 14603 242 14604
+ 3400 230
+ 14606 1
= 14607 14582
imp 14608 89
all 14609
imp 14610 89
= 14529 14606
imp 14612 89
all 14613
imp 14614 89
+ 3672 233
= 14546 14616
imp 14617 89
all 14618
imp 14619 89
+ 14616 1
= 14621 5
imp 14622 89
all 14623
imp 14624 89
imp 14625 14561
imp 14620 14626
+ 238 253
spec 14577 14628 14579
spec 14627 13519 14629
= 14578 14628
= 14528 1
imp 14632 14561
spec 110 14578 1484
spec 14633 14628 14634
= 1 14606
addS 238 112
law 14637
refl 14628
law 14639
subst 14636 14628 14578 14638 14640
mp 14631 14635 14641
mp 14615 14630 14642
+ 3400 1
= 14644 3400
imp 14645 89
all 14646
imp 14647 89
+ 3672 1
= 14649 3672
imp 14650 89
all 14651
imp 14652 89
+ 3672 5
= 14621 14654
imp 14655 89
all 14656
imp 14657 89
imp 5882 14658
imp 14653 14659
+ 4195 1
= 14661 4195
imp 14662 89
all 14663
imp 14664 89
+ 4195 17
+ 14666 1
+ 4195 5
= 14667 14668
imp 14669 89
all 14670
imp 14671 89
imp 108 14672
imp 14665 14673
all 14674
+ 4245 1
= 14676 112
imp 14677 89
all 14678
imp 14679 89
+ 4245 17
+ 14681 1
= 14682 135
imp 14683 89
all 14684
imp 14685 89
imp 108 14686
imp 14680 14687
all 14688
all 14689
spec 144 238 1484
spec 14690 238 14691
spec 14675 253 14692
spec 14660 230 14693
spec 92 238 1484
mp 14648 14694 14695
mp 237 14696 1484
mp 14611 14643 14697
mp 14591 14605 14698
+ 951 1
= 14700 14356
imp 14701 89
all 14702
imp 14703 89
= 14583 951
imp 14705 89
all 14706
imp 14707 89
= 14597 14547
imp 14709 89
all 14710
imp 14711 89
+ 14547 1
= 14713 5
imp 14714 89
all 14715
imp 14716 89
imp 14717 14601
imp 14712 14718
+ 4195 903
+ 14720 1
= 14721 17
imp 14722 89
all 14723
imp 14724 89
= 14721 5
imp 14726 89
all 14727
imp 14728 89
imp 108 14729
imp 14725 14730
all 14731
spec 125 13519 1484
spec 14732 241 14733
spec 14719 242 14734
* 233 168
+ 14736 1
= 14737 951
imp 14738 89
all 14739
imp 14740 89
= 14583 14736
imp 14742 89
all 14743
imp 14744 89
* 1143 253
= 14597 14746
imp 14747 89
all 14748
imp 14749 89
+ 14746 1
= 14751 5
imp 14752 89
all 14753
imp 14754 89
imp 14755 14601
imp 14750 14756
spec 14732 13515 14733
spec 14757 241 14758
= 13519 13515
= 14582 1
imp 14761 14601
spec 110 13519 1484
spec 14762 13515 14763
= 1 14736
mulS 230 5
law 14766
refl 13515
law 14768
subst 14765 13515 13519 14767 14769
mp 14760 14764 14770
mp 14745 14759 14771
= 1370 233
imp 14773 89
all 14774
imp 14775 89
= 1780 1143
imp 14777 89
all 14778
imp 14779 89
= 14751 1144
imp 14781 89
all 14782
imp 14783 89
imp 7252 14784
imp 14780 14785
= 1808 903
imp 14787 89
all 14788
imp 14789 89
* 903 17
+ 14791 1
= 14792 1876
imp 14793 89
all 14794
imp 14795 89
imp 108 14796
imp 14790 14797
all 14798
+ 981 1
= 14800 112
imp 14801 89
all 14802
imp 14803 89
* 981 17
+ 14805 1
= 14806 148
imp 14807 89
all 14808
imp 14809 89
imp 108 14810
imp 14804 14811
all 14812
all 14813
spec 157 230 1484
spec 14814 230 14815
spec 14799 6 14816
spec 14786 1 14817
spec 92 230 1484
mp 14776 14818 14819
mp 186 14820 1484
mp 14741 14772 14821
mp 14708 14735 14822
= 242 242
spec 14702 17 1484
mp 14824 14825 14470
intro 14826
mp 14704 14823 14827
mp 14587 14699 14828
mp 14543 14581 14829
= 242 239
= 14356 1
imp 14832 14557
spec 110 242 1484
spec 14833 239 14834
= 1 14339
refl 239
law 14837
subst 14836 239 232 1484 14838
subst 14832 232 239 14839 1484
mp 14831 14835 14840
mp 14539 14830 14841
mp 14533 14534 14842
intro 14843
imp 204 89
spec 228 1 1484
spec 227 5 14846
mp 14845 14847 1484
mp 186 14844 14848
intro 14849
dne 14850
intro 14851
intro 14852
intro 14853
gen 14854
gen 14855
gen 14856
gen 14857
gen 14858
gen 14859
mp 252 14527 14860
intro 14861
imp 1585 89
spec 209 5 10481
imp 568 560
spec 206 5 1484
spec 14865 1 14866
mp 200 14867 1484
mp 204 14864 14868
spec 13028 1 13029
subst 1585 1 5 1484 1589
mp 104 14870 14871
mp 108 1484 14872
intro 14873
mp 14863 14869 14874
intro 14875
gen 14876
gen 14877
mp 229 14862 14878
intro 14879
spec 198 1 1484
= 0 1
imp 14882 89
imp 220 14883
spec 189 0 1484
spec 14884 1 14885
mp 220 14886 1484
subst 1585 1 0 1484 1589
mp 14882 14887 14888
intro 14889
mp 192 14881 14890
intro 14891
gen 14892
mp 222 14880 14893
intro 14894
spec 7261 1 7262
spec 10246 5 14896
spec 7622 1 7623
mp 108 14898 1484
mp 187 14899 1484
mp 186 14897 14900
mp 204 14901 1484
mp 7243 7244 14902
intro 14903
dne 14904
intro 14905
intro 14906
gen 14907
gen 14908
mp 215 14895 14909
intro 14910
mp 192 14881 1484
= 231 112
imp 14913 89
all 14914
imp 14915 89
spec 14914 1 1484
+ 230 5
= 14918 1
= 1 133
refl 135
law 14921
subst 14920 135 17 1484 14922
subst 1752 17 135 14923 1980
= 14918 128
+ 51 1751
+ 112 193
+ 127 6
= 1 14928
= 14928 1
+ 112 216
+ 127 8766
= 14932 1
+ 51 113
+ 51 1749
= 14935 216
refl 14934
law 14937
subst 14936 113 1751 1985 14938
+ 127 216
+ 51 128
= 14940 14941
spec 9015 51 9016
spec 14942 1 14943
subst 14933 14934 14926 14939 14944
= 14928 128
refl 14927
law 14947
subst 14946 193 216 11267 14948
subst 14930 14931 14926 14945 14949
subst 14929 14927 14926 14950 14948
+ 9408 1
+ 8747 5
= 14953 1
+ 8747 1
= 14955 14941
spec 10651 112 10652
spec 14956 1 14957
subst 14954 14934 14926 14939 14958
= 14918 13
refl 425
law 14961
subst 14960 253 9408 9634 14962
subst 14919 14952 14926 14959 14963
subst 14919 14926 14927 14951 14964
subst 14925 193 5 12017 14965
subst 14919 135 17 14924 14966
mp 10241 14917 14967
intro 14968
mp 14916 1484 14969
intro 14970
gen 14971
mp 196 14912 14972
intro 14973
dne 14974
mp 10244 1484 14975
intro 14976
= 112 113
= 1 9620
refl 11223
law 14980
subst 14979 11223 17 11634 14981
subst 14978 0 1 14888 14982
subst 3265 25 5 1484 14983
mp 37 1484 14984
intro 14985
dne 14986
mp 10244 1484 14987
intro 14988
mp 192 14977 14989
intro 14990
dne 14991
mp 10244 1484 14992
intro 14993
gen 14994
mp 107 1484 14995
intro 14996
dne 14997
intro 14998
intro 14999
gen 15000
gen 15001
mp 211 14911 15002
intro 15003
imp 186 89
= 8 168
imp 15006 89
all 15007
imp 15008 89
imp 15005 15009
all 15010
imp 206 15011
all 15012
imp 97 89
imp 15014 12798
all 15015
ind 206
mp 97 1484 2037
intro 15018
dne 15019
intro 15020
gen 15021
mp 15016 15017 15022
= 25 253
imp 15024 89
all 15025
imp 15026 89
spec 175 1 1484
spec 174 17 15028
imp 12855 603
spec 15030 1 1484
imp 781 5952
spec 175 17 1484
spec 15032 1 15033
mp 121 15034 1484
subst 5872 193 5 12017 15035
mp 10244 1484 15036
intro 15037
mp 568 15031 15038
mp 560 15029 15039
subst 12851 193 5 12017 15040
mp 15027 1484 15041
intro 15042
gen 15043
mp 196 14912 15044
intro 15045
dne 15046
mp 15009 1484 15047
intro 15048
spec 97 6 1484
subst 12781 0 1 14888 15050
mp 15009 1484 15051
intro 15052
mp 192 15049 15053
intro 15054
dne 15055
intro 15056
gen 15057
intro 15058
gen 15059
mp 15013 15023 15060
mp 207 15004 15061
intro 15062
= 193 0
imp 15064 89
= 6 193
imp 15066 89
all 15067
imp 15068 89
imp 15065 15069
imp 198 15070
all 15071
= 0 0
imp 15073 89
= 0 193
imp 15075 89
all 15076
imp 15077 89
imp 15074 15078
ind 198
refl 0
law 15081
mp 15073 1484 15082
intro 15083
dne 15084
intro 15085
mp 15079 15080 15086
= 193 193
spec 15067 1 1484
refl 193
law 15090
mp 15088 15089 15091
intro 15092
intro 15093
intro 15094
gen 15095
mp 15072 15087 15096
mp 199 15063 15097
intro 15098
mp 186 14897 1484
spec 110 1 1484
spec 109 5 15101
subst 2003 5 1 1484 2035
mp 1585 15102 15103
mp 204 15100 15104
mp 7243 7244 15105
intro 15106
intro 15107
gen 15108
gen 15109
mp 190 15099 15110
intro 15111
nz 1
law 15113
+ 5 193
= 15115 11221
+ 1 6
= 15117 11253
= 6 0
imp 15118 15119
+ 1 168
= 15121 13
= 168 5
imp 15122 15123
all 15124
spec 46 193 1484
spec 15125 0 15126
spec 15120 5 15127
+ 17 6
= 15129 1
= 1 11223
refl 11221
law 15132
subst 15131 11221 5 11227 15133
subst 11199 5 11221 15134 1484
+ 17 8766
= 15136 1
+ 17 216
= 15138 11209
spec 8858 51 8859
spec 15139 1 15140
subst 15137 10100 11196 11207 15141
= 15129 25
refl 15115
law 15144
subst 15143 193 216 11267 15145
subst 15130 10099 11196 15142 15146
subst 15130 11196 7 11242 15147
subst 15130 7 11221 15135 15148
mp 15116 15128 15149
mp 15064 15114 15150
mp 89 1484 15151
intro 15152
gen 15153
mp 179 1484 15154
intro 15155
dne 15156
intro 15157
gen 15158
mp 182 15112 15159
intro 15160
spec 13139 1 1484
+ 253 5
= 15163 193
= 1 135
refl 25
law 15166
subst 15165 25 5 1484 15167
subst 2003 5 25 15168 2035
= 15163 1
+ 51 42
s 25
= 1 3734
= 3734 1
+ 42 51
+ 5 112
+ 15176 51
= 15177 1
+ 1 11200
spec 10101 17 10103
+ 1 11218
+ 5 9616
= 15182 8
refl 15181
law 15184
subst 15183 11218 11200 11629 15185
+ 15176 1
= 15187 8856
spec 22 17 8548
spec 15188 51 15189
subst 15178 15181 15179 15186 15190
subst 15178 15179 15171 15180 15191
s 42
= 1 15177
+ 42 0
s 15195
+ 15176 0
s 15197
= 15198 193
add0 42
law 15200
refl 15196
law 15202
subst 15199 15195 42 15201 15203
addS 42 0
law 15205
subst 15178 15196 15193 15204 15206
refl 15175
law 15208
subst 15194 15175 15193 15207 15209
= 3734 193
spec 6996 1 6997
refl 15172
law 15213
subst 15211 25 42 15212 15214
subst 15174 15193 15175 15210 15215
subst 15174 15175 15171 15192 15216
subst 15173 15172 15171 15217 15214
+ 9408 5
= 15219 1
+ 51 135
= 15221 216
refl 11209
law 15223
subst 15222 25 42 15212 15224
= 14952 14934
spec 10651 17 10652
spec 15226 1 15227
subst 15220 11209 15171 15225 15228
= 15163 13
refl 169
law 15231
subst 15230 168 11200 11644 15232
subst 15170 11208 15171 15229 15233
subst 15170 15171 15172 15218 15234
subst 15164 25 5 15169 15235
mp 170 15162 15236
intro 15237
mp 13141 1484 15238
intro 15239
gen 15240
mp 107 1484 15241
intro 15242
dne 15243
intro 15244
gen 15245
gen 15246
mp 176 15161 15247
intro 15248
+ 113 5
= 15250 18
= 9331 113
= 1749 112
imp 15252 15253
= 6668 8
= 6667 5
imp 15255 15256
all 15257
spec 40 113 1484
spec 15258 17 15259
spec 15254 5 15260
+ 1749 17
= 15262 1
+ 1 15176
+ 133 5
= 1 15265
= 15265 1
+ 17 127
+ 15268 5
= 15269 1
+ 5 1751
spec 32 112 8874
+ 17 1749
= 15273 25
refl 8856
law 15275
subst 15274 113 1751 1985 15276
+ 15268 1
+ 17 128
= 15278 15279
spec 8505 112 8506
spec 15280 1 15281
subst 15270 8856 15271 15277 15282
subst 15270 15271 15264 15272 15283
= 15265 13
spec 1983 5 1984
refl 159
law 15287
subst 15285 135 15176 15286 15288
subst 15267 15187 15264 15284 15289
subst 15266 159 15264 15290 15288
+ 1751 5
+ 1863 17
= 15293 1
+ 1 135
+ 5 133
= 15296 8
refl 15295
law 15298
subst 15297 135 15176 15286 15299
+ 1863 1
= 15301 9024
spec 22 112 8548
spec 15302 5 15303
subst 15294 15295 15264 15300 15304
= 15262 42
refl 15250
law 15307
subst 15306 113 1751 1985 15308
subst 15263 15292 15264 15305 15309
subst 15263 15264 159 15291 15310
subst 15263 159 18 1484 15311
mp 15251 15261 15312
mp 114 1748 15313
intro 15314
mp 132 1484 15315
intro 15316
gen 15317
mp 162 1484 15318
intro 15319
dne 15320
intro 15321
gen 15322
gen 15323
gen 15324
mp 167 15249 15325
intro 15326
* 232 112
+ 15328 1
= 15329 146
imp 15330 89
all 15331
imp 15332 89
* 732 127
+ 15334 1
= 15335 15328
imp 15336 89
all 15337
imp 15338 89
+ 9239 9110
+ 15328 15340
= 15341 146
spec 15337 15340 1484
+ 9264 64
+ 15334 15344
= 15345 9757
= 1 8388
refl 695
law 15348
subst 15347 695 127 1484 15349
subst 2965 127 695 15350 2967
* 8388 5
+ 9264 15352
+ 15334 15353
* 8388 1
= 15354 15355
= 1 1749
refl 113
law 15358
subst 15357 113 17 1484 15359
subst 1752 17 113 15360 1980
= 15354 1
+ 9239 9379
+ 8429 15363
+ 64 15364
* 695 113
* 8388 1749
= 1 15367
= 15367 1
+ 5 232
* 15370 1751
+ 17 732
* 15372 1863
= 15373 1
+ 64 9239
+ 8429 9379
+ 15375 15376
+ 9263 9264
* 127 732
+ 8448 15379
+ 15378 15380
= 15381 1
+ 9239 15376
+ 64 15383
+ 9264 15380
+ 9263 15385
= 15386 9282
+ 9264 8475
+ 8448 10636
= 15388 15389
spec 11688 8429 11689
spec 15390 9379 15391
refl 15384
law 15393
subst 15387 15383 15364 15392 15394
+ 15378 1
+ 9263 10636
= 15396 15397
spec 9399 9239 9400
spec 15398 15376 15399
subst 15382 15384 15365 15395 15400
* 5 1751
* 232 1751
+ 15402 15403
* 17 1863
* 732 1863
+ 15405 15406
= 15407 1
+ 15375 15403
+ 15378 15406
= 15410 15396
= 15406 1
+ 8763 15328
+ 9083 15334
= 15414 1
+ 8429 15328
+ 8448 15334
= 15417 8475
spec 9090 112 9091
refl 15416
law 15420
subst 15418 15328 9379 15419 15421
+ 1 15334
= 15414 15423
refl 15413
law 15425
subst 15424 8763 8429 9092 15426
subst 15415 15416 15376 15422 15427
* 732 8
+ 9083 9089
= 15429 15430
* 739 8
* 739 5
+ 15433 11832
= 15432 15434
all 15435
spec 74 232 1484
spec 15436 1 15437
spec 15431 112 15438
subst 15412 15413 15376 15428 15439
refl 15409
law 15441
subst 15411 15403 15376 15440 15442
+ 1 15406
= 15407 15444
= 15405 1
+ 59 9239
+ 69 9264
= 15448 11508
refl 15447
law 15450
subst 15449 59 64 10696 15451
spec 8615 1 8616
spec 72 112 15453
subst 15446 15447 15375 15452 15454
refl 15404
law 15456
subst 15445 15402 15375 15455 15457
subst 15408 15409 15377 15443 15458
* 15372 1
+ 70 9089
= 15460 15461
* 135 1
+ 534 59
= 15463 15464
all 15465
spec 80 5 1484
spec 15466 232 15467
spec 15462 1751 15468
subst 15374 15404 15377 15459 15469
subst 15374 15377 15365 15401 15470
* 15370 113
* 15372 1749
= 15473 15460
refl 15472
law 15475
subst 15474 113 1751 1985 15476
* 1 1749
= 15367 15478
spec 8709 5 8710
refl 15366
law 15481
subst 15479 695 15370 15480 15482
subst 15369 15472 15371 15477 15483
subst 15369 15371 15365 15471 15484
subst 15368 15366 15365 15485 15482
+ 8429 9239
+ 64 15487
+ 9379 15488
+ 8448 9264
+ 9263 15490
+ 15379 15491
= 15492 1
+ 9379 15487
+ 64 15494
+ 15379 15490
+ 9263 15496
= 15497 9282
= 15496 1
+ 9379 9239
+ 8429 15500
+ 15379 9264
+ 8448 15502
= 15503 8475
+ 15379 1
+ 1 15379
= 15505 15506
spec 15 9379 1484
spec 15507 9239 15508
refl 15501
law 15510
subst 15504 15500 15363 15509 15511
+ 15379 8475
+ 8448 15505
= 15513 15514
* 232 739
+ 15516 8
+ 15516 1
+ 5 15518
= 15517 15519
all 15520
spec 34 9379 1484
spec 15521 8429 15522
spec 15515 9239 15523
subst 15499 15501 15364 15512 15524
refl 15495
law 15526
subst 15498 15494 15364 15525 15527
+ 15379 9282
+ 9263 15505
= 15529 15530
spec 15521 64 15522
spec 15531 15487 15532
subst 15493 15495 15365 15528 15533
* 695 1
+ 9239 15535
+ 9379 15536
+ 15379 15353
= 15538 15505
= 15353 1
+ 64 8429
+ 9239 15541
+ 9263 8448
+ 9264 15543
= 15544 1
+ 9239 8429
+ 64 15546
+ 9264 8448
+ 9263 15548
= 15549 9282
spec 11509 8429 11510
refl 15547
law 15552
subst 15550 15546 15487 15551 15553
+ 9264 9282
= 15555 15397
spec 11688 64 11689
spec 15556 8429 15557
subst 15545 15547 15488 15554 15558
= 15353 10636
= 15352 1
* 15370 1
* 15372 5
= 15563 1
+ 59 8763
+ 69 9083
= 15566 1
+ 64 8763
+ 9263 9083
= 15569 9282
refl 15568
law 15571
subst 15570 8763 8429 9092 15572
= 15566 9096
refl 15565
law 15575
subst 15574 59 64 10696 15576
subst 15567 15568 15541 15573 15577
spec 15462 1 15468
subst 15564 15565 15541 15578 15579
= 15352 64
refl 15535
law 15582
subst 15581 695 15370 15480 15583
subst 15561 15562 15541 15580 15584
refl 15536
law 15586
subst 15560 15535 15541 15585 15587
subst 15540 15542 15488 15559 15588
refl 15537
law 15590
subst 15539 15536 15488 15589 15591
+ 1 15353
= 15354 15593
+ 15328 15536
refl 15595
law 15596
subst 15594 15328 9379 15419 15597
subst 15362 15537 15489 15592 15598
subst 15362 15489 15365 15534 15599
subst 15362 15365 15366 15486 15600
subst 15356 113 17 15361 15601
subst 15346 695 127 15351 15602
mp 15342 15343 15603
intro 15604
mp 15339 1484 15605
intro 15606
gen 15607
mp 116 1484 15608
intro 15609
dne 15610
mp 15333 1484 15611
intro 15612
gen 15613
mp 131 1484 15614
intro 15615
dne 15616
intro 15617
intro 15618
gen 15619
gen 15620
gen 15621
gen 15622
mp 158 15327 15623
intro 15624
+ 232 112
+ 15626 1
= 15627 133
imp 15628 89
all 15629
imp 15630 89
+ 732 127
+ 15632 1
= 15633 15626
imp 15634 89
all 15635
imp 15636 89
+ 15626 8
= 15638 133
spec 15635 8 1484
+ 15632 18
= 15641 1751
+ 8388 1
= 15641 15643
= 15641 1
+ 5 2516
+ 1 15646
+ 695 113
+ 8388 1749
= 1 15649
= 15649 1
+ 15370 1751
+ 15372 1863
= 15653 1
+ 1 2516
+ 5 15655
spec 32 2516 8874
+ 232 1751
+ 5 15658
+ 732 1863
+ 17 15660
= 15661 25
= 15660 1
+ 1 15626
+ 5 15632
= 15665 8
spec 8709 112 8710
refl 15664
law 15668
subst 15666 15626 2516 15667 15669
+ 732 8
+ 5 6731
= 15671 15672
+ 739 8
+ 5 6746
= 15674 15675
all 15676
spec 34 232 1484
spec 15677 1 15678
spec 15673 112 15679
subst 15663 15664 15655 15670 15680
refl 15659
law 15682
subst 15662 15658 15655 15681 15683
+ 15372 1
+ 17 6731
= 15685 15686
spec 8505 232 8506
spec 15687 1751 15688
subst 15654 15659 15656 15684 15689
subst 15654 15656 15647 15657 15690
+ 15370 113
+ 15372 1749
= 15693 15685
refl 15692
law 15695
subst 15694 113 1751 1985 15696
+ 1 1749
= 15649 15698
refl 15648
law 15700
subst 15699 695 15370 15480 15701
subst 15651 15692 15652 15697 15702
subst 15651 15652 15647 15691 15703
subst 15650 15648 15647 15704 15701
+ 2516 13
+ 127 732
+ 15707 5986
= 15708 1
+ 1 15370
+ 112 15710
+ 5 15372
+ 127 15712
= 15713 1
+ 112 15370
+ 1 15715
+ 127 15372
+ 5 15717
= 15718 8
+ 127 25
= 15720 15279
spec 9015 5 9016
spec 15721 232 15722
refl 15716
law 15724
subst 15719 15715 15646 15723 15725
spec 9025 15370 9026
subst 15714 15716 15647 15726 15727
+ 232 13
+ 112 15729
+ 732 5986
+ 127 15731
= 15732 128
= 15731 1
+ 1 695
+ 5 8388
= 15736 8
refl 15735
law 15738
subst 15737 695 15370 15480 15739
spec 15673 5 15679
subst 15734 15735 15710 15740 15741
refl 15730
law 15743
subst 15733 15729 15710 15742 15744
+ 15707 1
+ 127 6731
= 15746 15747
+ 695 1
= 15749 9012
all 15750
spec 23 112 1484
spec 15751 232 15752
spec 15748 13 15753
subst 15709 15730 15711 15745 15754
subst 15709 15711 15647 15728 15755
+ 2516 8
+ 15707 18
= 15758 15746
refl 15757
law 15760
subst 15759 8 13 8816 15761
+ 1 18
= 15641 15763
refl 15638
law 15765
subst 15764 15626 2516 15667 15766
subst 15645 15757 15706 15762 15767
subst 15645 15706 15647 15756 15768
subst 15645 15647 15648 15705 15769
subst 15644 113 17 15361 15770
subst 15642 695 127 15351 15771
mp 15639 15640 15772
intro 15773
mp 15637 1484 15774
intro 15775
gen 15776
mp 116 1484 15777
intro 15778
dne 15779
mp 15631 1484 15780
intro 15781
gen 15782
mp 131 1484 15783
intro 15784
dne 15785
intro 15786
intro 15787
gen 15788
gen 15789
gen 15790
gen 15791
mp 145 15625 15792
intro 15793
= 9023 17
spec 13051 8 1484
+ 232 18
= 15797 1
= 15797 13
= 1 6667
subst 15800 1749 112 1484 6807
subst 2970 112 1749 15801 3208
+ 1 1863
+ 6667 5
= 1 15804
= 15804 1
+ 6993 5
= 15807 1
+ 5 1982
spec 32 127 8874
+ 17 695
= 15811 25
spec 8781 1 8782
refl 9024
law 15814
subst 15812 128 1982 15813 15815
+ 6993 1
+ 17 6719
= 15817 15818
spec 8505 127 8506
spec 15819 1 15820
subst 15808 9024 15809 15816 15821
subst 15808 15809 15803 15810 15822
= 15804 13
spec 8781 5 8782
refl 9331
law 15826
subst 15824 1749 1863 15825 15827
subst 15806 15301 15803 15823 15828
subst 15805 9331 15803 15829 15827
+ 127 13
+ 232 5986
= 15832 1
+ 5 6667
= 15834 8
refl 15698
law 15836
subst 15835 1749 1863 15825 15837
all 15673
spec 34 127 1484
spec 15839 1 15840
spec 9014 5 15841
subst 15833 15698 15803 15838 15842
= 15797 6719
refl 9023
law 15845
subst 15844 8 13 8816 15846
subst 15798 15831 15803 15843 15847
subst 15798 15803 9331 15830 15848
subst 15799 1749 112 15802 15849
subst 15798 113 17 15361 15850
mp 15795 15796 15851
intro 15852
mp 13053 1484 15853
intro 15854
gen 15855
mp 116 1484 15856
intro 15857
dne 15858
mp 8065 1484 15859
intro 15860
gen 15861
mp 116 1484 15862
intro 15863
dne 15864
intro 15865
intro 15866
gen 15867
gen 15868
gen 15869
mp 126 15794 15870
intro 15871
= 11221 1
spec 106 0 1484
= 11223 1
subst 15875 5 1 1484 11227
mp 15873 15874 15876
intro 15877
intro 15878
gen 15879
gen 15880
mp 111 15872 15881
intro 15882
= 11248 193
spec 100 51 1484
= 1 6
subst 15886 193 216 11267 15091
subst 11252 216 193 15887 11250
mp 15884 15885 15888
intro 15889
gen 15890
mp 103 15883 15891
intro 15892
spec 95 1 1484
spec 3 1 1484
mp 3 15894 15895
intro 15896
gen 15897
mp 98 15893 15898
intro 15899
= 11253 1
spec 90 0 1484
mp 15901 15902 11257
intro 15903
gen 15904
mp 93 15900 15905
intro 15906
* 69 193
* 5 193
* 17 15909
= 15908 15910
imp 84 15911
all 15912
* 59 0
* 1 0
* 5 15915
= 15914 15916
ind 84
* 69 0
= 15919 1
* 5 0
* 17 0
= 15922 70
= 1 15921
mul0 1
law 15925
refl 15915
law 15927
subst 15924 15915 0 15926 15928
refl 15921
law 15930
subst 15923 0 15915 15929 15931
= 1 15922
mul0 5
law 15934
subst 15933 15921 0 15935 15931
subst 14882 15921 15916 15932 15936
mul0 59
law 15938
subst 15920 0 15916 15937 15939
mp 15917 15918 15940
* 588 6
= 15942 1
+ 82 69
* 588 5
+ 15945 588
= 15946 1
+ 83 69
+ 11939 588
= 15949 1
+ 59 5
* 17 15951
+ 69 17
* 112 15953
= 15954 534
* 17 6
= 1 15956
mulS 5 1
law 15958
refl 15909
law 15960
subst 15957 15909 15951 15959 15961
refl 15952
law 15963
subst 15955 15951 15909 15962 15964
= 1 15954
+ 69 1
* 112 15967
+ 11939 534
= 15968 15969
spec 9467 59 9468
spec 15970 5 15971
subst 15966 15952 15948 15972 15964
subst 15950 15952 15910 15965 15973
= 15946 11001
refl 15944
law 15976
subst 15975 82 83 1484 15977
subst 15947 15948 15910 15974 15978
mulS 69 1
law 15980
subst 15943 15944 15910 15979 15981
intro 15982
gen 15983
mp 15913 15941 15984
gen 15985
gen 15986
mp 87 15907 15987
intro 15988
* 2963 5
= 15990 1
* 1 18
* 5 2963
= 15993 1
+ 10604 64
+ 9239 9263
= 15996 1
+ 70 64
+ 148 9263
+ 148 1
= 15999 16000
spec 66 1 1484
spec 65 5 16002
refl 15998
law 16004
subst 16001 64 59 16003 16005
+ 1 9263
= 15996 16007
spec 65 17 16002
refl 15995
law 16010
subst 16008 10604 70 16009 16011
subst 15997 15998 77 16006 16012
* 5 113
+ 9239 59
= 16014 16015
spec 73 17 8652
spec 16016 5 16017
subst 15994 15995 77 16013 16018
* 2963 1
* 1 2963
= 16020 16021
spec 66 18 1484
spec 16022 1 16023
subst 15991 15992 77 16019 16024
gen 16025
gen 16026
gen 16027
mp 81 15989 16028
intro 16029
* 17 15115
* 17 193
+ 69 16032
= 16031 16033
imp 72 16034
all 16035
* 5 11253
+ 59 15921
= 16037 16038
ind 72
* 17 11221
= 16041 1
= 69 1
+ 59 0
+ 69 0
= 16045 15967
refl 16044
law 16047
subst 16046 0 15921 15936 16048
= 1 16045
add0 59
law 16051
subst 16050 16044 59 16052 16048
subst 16043 16044 16038 16049 16053
= 16041 70
refl 16037
law 16056
subst 16055 11253 1 11257 16057
subst 16042 59 16038 16054 16058
mp 16039 16040 16059
* 112 15129
= 16061 1
* 17 9
* 112 401
= 16064 1
+ 68 17
* 112 18
+ 16067 112
= 16068 1
+ 71 17
+ 588 148
+ 16071 112
= 16072 1
+ 70 17
+ 69 16074
+ 148 112
+ 588 16076
+ 588 1
= 16077 16078
* 112 6
= 1 16080
mulS 17 1
law 16082
refl 16032
law 16084
subst 16081 16032 16074 16083 16085
refl 16075
law 16087
subst 16079 16074 16032 16086 16088
+ 16071 1
+ 588 16000
= 16090 16091
+ 9234 5
+ 16093 1
+ 9234 8
= 16094 16095
all 16096
spec 23 69 1484
spec 16097 70 16098
spec 16092 17 16099
subst 16073 16075 16033 16089 16100
= 16068 1751
refl 16066
law 16103
subst 16102 68 71 1484 16104
subst 16069 16070 16033 16101 16105
mulS 17 8
law 16107
subst 16065 16066 16033 16106 16108
= 16061 534
addS 5 1
law 16111
refl 16031
law 16113
subst 16110 15115 9 16112 16114
subst 16062 16063 16033 16109 16115
intro 16116
gen 16117
mp 16036 16060 16118
gen 16119
gen 16120
mp 75 16030 16121
intro 16122
= 15909 13262
imp 65 16124
all 16125
= 15915 48
ind 65
= 15921 1
* 0 5
= 1 16130
spec 49 1 1484
refl 48
law 16133
subst 16131 48 0 16132 16134
subst 16129 0 48 16135 15926
mp 16127 16128 16136
= 15956 1
= 15953 1
+ 64 5
* 6 17
= 1 16141
spec 62 1 1484
spec 61 5 16143
refl 13262
law 16145
subst 16142 13262 16140 16144 16146
= 15953 42
refl 15951
law 16149
subst 16148 59 64 1484 16150
subst 16139 16140 13262 16147 16151
subst 16138 15951 13262 16152 15959
intro 16153
gen 16154
mp 16126 16137 16155
gen 16156
mp 67 16123 16157
intro 16158
* 6 193
+ 15909 193
= 16160 16161
imp 61 16162
all 16163
+ 15915 0
= 13402 16165
ind 61
= 13406 1
+ 15921 0
= 1 16169
add0 15915
law 16171
refl 16165
law 16173
subst 16170 16165 15915 16172 16174
subst 14882 15915 16165 16175 15929
subst 16168 0 16165 16176 13410
mp 16166 16167 16177
* 168 6
= 16179 1
+ 11473 168
= 16181 1
+ 60 6
+ 69 5
+ 16184 168
= 16185 1
+ 60 5
s 16187
+ 16184 17
s 16189
= 16190 1
+ 15951 1
s 16192
+ 15953 5
s 16194
= 16195 1
+ 15951 193
+ 15953 6
= 16198 15117
refl 16197
law 16200
subst 16199 15951 15909 15962 16201
= 1 16198
addS 15951 1
law 16204
subst 16203 16197 16193 16205 16201
subst 16196 16197 16161 16202 16206
= 16190 193
+ 16184 1
+ 15967 5
= 16209 16210
+ 678 1
+ 16078 5
= 16212 16213
all 16214
spec 29 59 1484
spec 16215 1 16216
spec 16211 5 16217
refl 16188
law 16219
subst 16208 16187 16192 16218 16220
subst 16191 16193 16161 16207 16221
addS 60 5
law 16223
subst 16186 16188 16161 16222 16224
= 16181 15121
subst 16226 58 60 1484 13531
subst 16182 16183 16161 16225 16227
mulS 6 1
law 16229
subst 16180 13529 16161 16228 16230
intro 16231
gen 16232
mp 16164 16178 16233
gen 16234
mp 63 16159 16235
intro 16236
* 51 193
= 16238 193
imp 56 16239
all 16240
* 51 0
= 16242 0
ind 56
mul0 51
law 16245
mp 16243 16244 16246
* 51 6
= 16248 1
+ 55 51
+ 348 51
= 16251 1
+ 55 0
s 16253
+ 348 0
s 16255
= 16256 1
s 55
= 349 193
refl 16258
law 16260
subst 16259 55 1 1484 16261
= 16256 193
add0 55
law 16264
refl 16254
law 16266
subst 16263 16253 55 16265 16267
subst 16257 16258 193 16262 16268
addS 55 0
law 16270
subst 16252 16254 193 16269 16271
mulS 51 1
law 16273
subst 16249 16250 193 16272 16274
intro 16275
gen 16276
mp 16241 16247 16277
mp 57 16237 16278
intro 16279
= 8598 1
+ 15915 1
+ 15921 5
= 16283 1
= 16283 13
refl 16282
law 16286
subst 16285 15915 0 15926 16287
subst 16284 2 1 15895 16288
mulS 1 0
law 16290
subst 16281 16282 1 16289 16291
gen 16292
mp 54 16280 16293
intro 16294
* 0 193
= 16296 0
imp 49 16297
all 16298
* 0 0
= 16300 0
ind 49
mul0 0
law 16303
mp 16301 16302 16304
* 0 6
= 16306 1
+ 48 0
+ 16130 0
= 16309 1
add0 48
law 16311
subst 16310 48 0 1484 16312
mulS 0 1
law 16314
subst 16307 16308 0 16313 16315
intro 16316
gen 16317
mp 16299 16305 16318
mp 50 16295 16319
intro 16320
= 113 25
imp 16322 2749
= 128 8
= 127 5
imp 16324 16325
all 16326
spec 40 17 1484
spec 16327 5 16328
spec 16323 1 16329
= 135 1
= 15176 1
spec 14 5 11249
subst 16332 13 8 16333 1484
subst 16331 42 8 16334 15212
mp 36 16330 16335
intro 16336
gen 16337
gen 16338
gen 16339
mp 47 16321 16340
intro 16341
+ 17 193
= 16343 15115
imp 16344 37
imp 38 16345
all 16346
= 11221 11253
imp 16348 104
ind 38
subst 15875 11253 1 11257 1484
subst 2694 11221 1 16351 15134
intro 16352
mp 16349 16350 16353
= 15172 9
inj 25 8
law 16356
+ 112 6
= 16358 1
subst 16359 15115 9 16112 1484
= 1 16358
addS 17 1
law 16362
refl 16343
law 16364
subst 16361 16343 15172 16363 16365
subst 15174 16343 9 16360 16366
mp 16355 16357 16367
mp 36 1484 16368
intro 16369
intro 16370
gen 16371
mp 16347 16354 16372
gen 16373
gen 16374
mp 41 16342 16375
intro 16376
+ 112 18
= 16378 1
+ 2963 5
= 16380 1
+ 5986 1
+ 17 112
+ 16383 1
= 16384 9309
spec 8505 17 8506
spec 16385 1 16386
= 16380 13
spec 6996 5 6997
refl 19
law 16390
subst 16388 18 5986 16389 16391
subst 16381 16382 31 16387 16392
= 1 16380
+ 2963 1
= 16395 9308
spec 9333 5 9334
spec 16396 1 16397
subst 16394 19 20 16398 16391
subst 16379 19 31 16393 16399
gen 16400
gen 16401
gen 16402
mp 35 16377 16403
intro 16404
+ 17 13
+ 135 17
= 1 16407
spec 9333 1 9334
spec 8504 5 16409
refl 26
law 16411
subst 16408 26 16406 16410 16412
= 16378 113
refl 20
law 16415
subst 16414 8 13 8816 16416
subst 16379 16406 26 16413 16417
subst 16381 20 26 16418 16398
gen 16419
gen 16420
gen 16421
mp 30 16405 16422
intro 16423
+ 18 193
+ 17 15115
= 16425 16426
imp 21 16427
all 16428
+ 8 0
+ 5 11253
= 16430 16431
ind 21
+ 18 0
= 16434 1
= 18 25
= 1 11221
refl 11253
law 16438
subst 16437 11253 1 11257 16439
subst 16436 1 11253 16440 3280
add0 8
law 16442
subst 16435 8 16431 16441 16443
mp 16432 16433 16444
+ 2963 6
= 16446 1
s 19
s 16380
= 16449 1
s 20
s 16378
= 16452 1
+ 17 9
+ 112 401
= 16455 113
= 1 15129
subst 16457 15115 9 16112 15145
refl 16454
law 16459
subst 16456 9 15115 16458 16460
= 1 16455
addS 17 8
law 16463
subst 16462 16454 16451 16464 16460
subst 16453 16454 16426 16461 16465
= 16449 193
refl 16448
law 16468
subst 16467 19 20 1484 16469
subst 16450 16451 16426 16466 16470
addS 18 1
law 16472
subst 16447 16448 16426 16471 16473
intro 16474
gen 16475
mp 16429 16445 16476
gen 16477
gen 16478
mp 24 16424 16479
intro 16480
= 15115 11191
imp 14 16482
all 16483
= 11253 2
ind 14
+ 0 5
= 1 16487
refl 2
law 16489
subst 16488 2 1 15895 16490
subst 15873 1 2 16491 11257
mp 16485 16486 16492
= 401 1
s 13
= 1 11194
spec 11 1 1484
spec 10 5 16497
subst 16496 11191 16495 16498 11269
= 401 193
refl 9
law 16501
subst 16500 8 13 1484 16502
subst 16494 16495 11191 16499 16503
subst 15130 9 11191 16504 16112
intro 16505
gen 16506
mp 16484 16493 16507
gen 16508
mp 16 16481 16509
intro 16510
+ 6 193
s 15115
= 16512 16513
imp 10 16514
all 16515
+ 193 0
= 16517 11254
ind 10
+ 6 0
= 16520 1
subst 15066 1 11253 16440 15091
add0 193
law 16523
subst 16521 193 11254 16522 16524
mp 16518 16519 16525
+ 168 6
= 16527 1
s 7
s 11197
= 16530 1
s 9
s 401
= 16533 193
refl 16532
law 16535
subst 16534 9 15115 16458 16536
= 16530 193
refl 16529
law 16539
subst 16538 7 9 1484 16540
subst 16531 16532 16513 16537 16541
addS 6 1
law 16543
subst 16528 16529 16513 16542 16544
intro 16545
gen 16546
mp 16516 16526 16547
gen 16548
mp 12 16511 16549
intro 16550
+ 0 193
= 16552 193
imp 3 16553
all 16554
+ 0 0
= 16556 0
ind 3
add0 0
law 16559
mp 16557 16558 16560
+ 0 6
= 16562 1
s 2
s 16487
= 16565 193
refl 16564
law 16567
subst 16566 2 1 1484 16568
addS 0 1
law 16570
subst 16563 16564 193 16569 16571
intro 16572
gen 16573
mp 16555 16561 16574
mp 4 16551 16575"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 3 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 4 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 6 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1))))))))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)))))) :=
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
