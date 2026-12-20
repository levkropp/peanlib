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
imp 142 8
all 143
imp 144 8
all 145"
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
* 51 5
s 222
= 216 223
imp 224 89
all 225
imp 226 89
* 1 223
+ 228 0
= 17 229
imp 230 89
all 231
imp 232 89
imp 233 89
imp 227 234
imp 235 89
s 51
+ 237 1
* 237 5
s 239
= 238 240
imp 241 89
all 242
imp 243 89
* 1 240
+ 245 51
= 17 246
imp 247 89
all 248
imp 249 89
imp 250 89
imp 244 251
imp 252 89
s 112
s 254
+ 255 1
= 256 51
imp 257 89
all 258
imp 259 89
* 254 127
s 261
= 169 262
imp 263 89
all 264
imp 265 89
v n5
* 1 262
+ 268 17
= 267 269
imp 270 89
all 271
imp 272 89
imp 273 89
imp 266 274
imp 275 89
* 255 127
s 277
= 7 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 5
= 267 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
s 18
+ 292 1
s 255
* 294 127
s 295
= 293 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 18
= 267 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
imp 291 309
imp 276 310
imp 260 311
all 312
all 313
all 314
imp 253 89
imp 315 316
imp 317 89
imp 318 89
imp 253 319
imp 320 89
imp 321 89
imp 236 322
imp 323 89
imp 324 89
all 325
imp 326 89
imp 327 89
all 328
imp 329 89
= 7 254
imp 331 89
all 332
imp 333 89
* 254 1
+ 335 5
= 336 17
imp 337 89
all 338
imp 339 89
imp 340 89
imp 334 341
imp 342 89
imp 343 89
all 344
imp 345 89
all 346
all 347
* 168 112
s 349
= 7 350
imp 351 89
all 352
imp 353 89
* 350 1
+ 355 5
= 356 127
imp 357 89
all 358
imp 359 89
imp 360 89
imp 354 361
imp 362 89
* 1 350
+ 364 5
= 127 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 354 370
imp 371 89
imp 363 372
all 373
all 374
all 375
all 376
imp 372 89
all 378
imp 379 89
all 380
all 381
all 382
= 216 17
imp 384 89
all 385
imp 386 89
= 216 5
imp 388 89
all 389
imp 390 89
= 216 69
imp 392 89
all 393
imp 394 89
imp 391 395
imp 387 396
all 397
all 398
* 112 1
= 400 17
imp 401 89
all 402
imp 403 89
= 400 69
imp 405 89
all 406
imp 407 89
imp 404 408
all 409
all 410
all 411
imp 173 108
all 413
all 414
= 25 69
imp 416 89
all 417
imp 418 89
imp 391 419
all 420
all 421
= 8 112
imp 423 89
all 424
imp 425 89
= 59 17
imp 427 89
all 428
imp 429 89
imp 426 430
imp 391 431
all 432
imp 121 89
imp 433 434
imp 435 89
imp 436 89
imp 391 437
imp 438 89
imp 439 89
all 440
imp 441 89
all 442
all 443
imp 391 197
all 445
* 5 5
* 5 447
s 448
= 58 449
imp 450 89
all 451
imp 452 89
imp 391 453
all 454
* 112 17
* 456 59
* 148 70
= 457 458
all 459
all 460
all 461
all 462
= 216 127
imp 464 89
all 465
imp 466 89
= 8 127
imp 468 89
all 469
imp 470 89
= 59 267
imp 472 89
all 473
imp 474 89
imp 471 475
imp 391 476
all 477
= 25 112
imp 479 89
all 480
imp 481 89
= 7 17
imp 483 89
all 484
imp 485 89
* 168 267
s 487
* 488 5
* 254 267
s 490
* 491 1
s 492
= 489 493
imp 494 89
all 495
imp 496 89
imp 497 89
all 498
imp 499 89
imp 486 500
imp 482 501
imp 478 502
imp 467 503
all 504
all 505
all 506
all 507
s 70
* 5 509
+ 510 1
* 17 511
s 512
s 69
* 514 509
= 513 515
all 516
all 517
all 518
= 59 112
imp 520 89
all 521
imp 522 89
imp 204 523
imp 391 524
all 525
= 7 112
imp 527 89
all 528
imp 529 89
* 6 127
s 531
* 532 1
* 262 17
s 534
= 533 535
imp 536 89
all 537
imp 538 89
imp 530 539
all 540
imp 541 89
all 542
imp 543 89
imp 526 544
imp 387 545
all 546
all 547
s 335
+ 456 5
* 549 550
+ 17 551
* 1 550
+ 553 17
* 554 254
+ 555 5
= 552 556
all 557
all 558
all 559
all 560
* 262 1
= 562 5
imp 563 89
all 564
imp 565 89
+ 267 5
= 567 269
imp 568 89
all 569
imp 570 89
imp 571 89
imp 266 572
imp 573 89
imp 566 574
imp 276 575
all 576
all 577
all 578
all 579
all 580
= 216 112
imp 582 89
all 583
imp 584 89
= 59 127
imp 586 89
all 587
imp 588 89
imp 426 589
imp 391 590
all 591
= 5 269
imp 593 89
all 594
imp 595 89
imp 596 89
imp 266 597
imp 598 89
= 169 267
imp 600 89
all 601
imp 602 89
v n6
* 168 604
s 605
= 7 606
imp 607 89
all 608
imp 609 89
v n7
* 1 606
+ 612 5
= 611 613
imp 614 89
all 615
imp 616 89
imp 617 89
imp 610 618
imp 619 89
= 112 613
imp 621 89
all 622
imp 623 89
imp 624 89
imp 610 625
imp 626 89
imp 620 627
imp 603 628
all 629
all 630
imp 631 89
imp 599 632
imp 633 89
imp 634 89
all 635
imp 636 89
imp 426 637
imp 592 638
imp 585 639
all 640
all 641
all 642
all 643
imp 372 471
all 645
all 646
all 647
all 648
imp 200 486
all 650
all 651
s 127
+ 653 1
s 267
= 654 655
imp 656 89
all 657
imp 658 89
* 653 5
+ 660 112
= 661 267
* 653 1
+ 663 17
= 664 267
imp 665 204
imp 662 666
imp 659 667
all 668
all 669
all 670
all 671
all 672
all 673
= 169 254
imp 675 89
all 676
imp 677 89
+ 335 17
= 679 127
imp 680 89
all 681
imp 682 89
imp 683 89
imp 678 684
imp 685 89
= 336 127
imp 687 89
all 688
imp 689 89
imp 690 89
imp 334 691
imp 692 89
imp 693 104
imp 686 694
all 695
all 696
all 697
all 698
imp 372 363
all 700
all 701
all 702
all 703
= 7 262
imp 705 89
all 706
imp 707 89
+ 268 5
= 267 709
imp 710 89
all 711
imp 712 89
imp 713 89
imp 708 714
imp 715 89
imp 716 104
imp 276 717
all 718
all 719
all 720
all 721
all 722
= 128 5
imp 724 89
all 725
imp 726 89
* 168 127
s 728
= 7 729
imp 730 89
all 731
imp 732 89
* 1 729
+ 734 5
= 112 735
imp 736 89
all 737
imp 738 89
imp 739 89
imp 733 740
imp 741 89
imp 620 742
imp 603 743
all 744
all 745
imp 746 89
all 747
imp 748 89
imp 727 749
imp 433 750
imp 391 751
all 752
all 753
all 754
all 755
+ 254 1
s 660
= 757 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 112
= 17 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
= 169 604
imp 772 89
all 773
imp 774 89
* 168 611
s 776
= 7 777
imp 778 89
all 779
imp 780 89
v n8
* 1 777
+ 783 5
= 782 784
imp 785 89
all 786
imp 787 89
imp 788 89
imp 781 789
imp 790 89
imp 791 372
imp 775 792
all 793
all 794
imp 795 89
imp 771 796
imp 797 89
imp 798 89
all 799
imp 800 89
imp 801 89
all 802
imp 803 89
all 804
all 805
all 806
all 807
* 168 782
s 809
= 7 810
imp 811 89
all 812
imp 813 89
v n9
* 1 810
+ 816 5
= 815 817
imp 818 89
all 819
imp 820 89
imp 821 89
imp 814 822
imp 823 89
imp 824 620
imp 603 825
all 826
all 827
= 169 112
imp 829 89
all 830
imp 831 89
= 267 735
imp 833 89
all 834
imp 835 89
imp 836 89
imp 733 837
imp 838 89
imp 839 620
imp 832 840
imp 828 841
all 842
all 843
all 844
all 845
all 846
all 847
all 848
s 611
= 256 850
imp 851 89
all 852
imp 853 89
imp 854 311
all 855
all 856
all 857
s 653
* 859 5
s 860
= 757 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 112
= 17 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 858 875
imp 876 89
imp 877 89
imp 253 878
imp 879 89
imp 880 89
imp 236 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 886 89
all 887
imp 888 89
= 256 782
imp 890 89
all 891
imp 892 89
imp 893 311
all 894
all 895
all 896
* 655 5
s 898
= 757 899
imp 900 89
all 901
imp 902 89
* 1 899
+ 904 112
= 17 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 903 910
imp 911 89
imp 912 89
imp 897 913
imp 914 89
imp 915 89
imp 253 916
imp 917 89
imp 918 89
imp 236 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 924 89
all 925
imp 926 89
s 782
s 928
= 256 929
imp 930 89
all 931
imp 932 89
imp 933 311
all 934
all 935
all 936
+ 112 127
s 938
+ 939 1
s 655
s 941
* 942 5
s 943
= 940 944
imp 945 89
all 946
imp 947 89
* 1 944
+ 949 938
= 17 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 948 955
imp 956 89
imp 957 89
imp 937 958
imp 959 89
imp 960 89
imp 253 961
imp 962 89
imp 963 89
imp 236 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 972 89
imp 927 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 889 978
all 979
all 980
imp 889 89
all 982
imp 983 89
s 850
= 256 985
imp 986 89
all 987
imp 988 89
imp 989 311
all 990
all 991
all 992
s 859
* 994 5
s 995
= 757 996
imp 997 89
all 998
imp 999 89
* 1 996
+ 1001 112
= 17 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 1000 1007
imp 1008 89
imp 1009 89
imp 993 1010
imp 1011 89
imp 1012 89
imp 253 1013
imp 1014 89
imp 1015 89
imp 236 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 984 1027
all 1028
= 757 240
imp 1030 89
all 1031
imp 1032 89
+ 245 112
= 17 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1033 1039
imp 1040 89
imp 1041 89
imp 315 1042
imp 1043 89
imp 1044 89
imp 253 1045
imp 1046 89
imp 1047 89
imp 236 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
ind 984
hyp
spec 1057 51 1061
mp 330 1062 1061
intro 1063
mp 1059 1060 1064
= 757 944
imp 1066 89
all 1067
imp 1068 89
+ 949 112
= 17 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1069 1075
imp 1076 89
imp 1077 89
imp 937 1078
imp 1079 89
imp 1080 89
imp 253 1081
imp 1082 89
imp 1083 89
imp 236 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
= 256 928
imp 1096 89
all 1097
imp 1098 89
imp 1099 311
all 1100
all 1101
all 1102
* 941 5
s 1104
= 757 1105
imp 1106 89
all 1107
imp 1108 89
* 1 1105
+ 1110 112
= 17 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 1109 1116
imp 1117 89
imp 1118 89
imp 1103 1119
imp 1120 89
imp 1121 89
imp 253 1122
imp 1123 89
imp 1124 89
imp 236 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
= 256 815
imp 1134 89
all 1135
imp 1136 89
imp 1137 311
all 1138
all 1139
all 1140
s 604
* 1142 5
s 1143
= 757 1144
imp 1145 89
all 1146
imp 1147 89
* 1 1144
+ 1149 112
= 17 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1148 1155
imp 1156 89
imp 1157 89
imp 1141 1158
imp 1159 89
imp 1160 89
imp 253 1161
imp 1162 89
imp 1163 89
imp 236 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
s 815
s 1173
= 256 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 311
all 1179
all 1180
all 1181
s 1142
s 1183
* 1184 5
s 1185
= 940 1186
imp 1187 89
all 1188
imp 1189 89
* 1 1186
+ 1191 938
= 17 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1190 1197
imp 1198 89
imp 1199 89
imp 1182 1200
imp 1201 89
imp 1202 89
imp 253 1203
imp 1204 89
imp 1205 89
imp 236 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
imp 1172 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1133 1220
spec 980 5 1061
spec 1221 1 1222
mp 889 1223 1061
= 757 1186
imp 1225 89
all 1226
imp 1227 89
+ 1191 112
= 17 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1228 1234
imp 1235 89
imp 1236 89
imp 1182 1237
imp 1238 89
imp 1239 89
imp 253 1240
imp 1241 89
imp 1242 89
imp 236 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
spec 1252 13 1061
mp 972 1061 1061
intro 1256
intro 1257
mp 974 1061 1258
intro 1259
dne 1260
mp 972 1255 1261
intro 1262
mp 1254 1061 1263
intro 1264
gen 1265
mp 977 1224 1266
intro 1267
dne 1268
mp 1095 1061 1269
intro 1270
gen 1271
mp 983 1061 1272
intro 1273
dne 1274
intro 1275
gen 1276
mp 1029 1065 1277
intro 1278
+ 112 267
s 1280
+ 1281 1
= 1282 1186
imp 1283 89
all 1284
imp 1285 89
+ 1191 1280
= 17 1287
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
imp 1286 1292
imp 1293 89
imp 1294 89
imp 1182 1295
imp 1296 89
imp 1297 89
imp 253 1298
imp 1299 89
imp 1300 89
imp 236 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 1172 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
v n10
= 256 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 311
all 1321
all 1322
all 1323
* 850 5
s 1325
= 757 1326
imp 1327 89
all 1328
imp 1329 89
* 1 1326
+ 1331 112
= 17 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1330 1337
imp 1338 89
imp 1339 89
imp 1324 1340
imp 1341 89
imp 1342 89
imp 253 1343
imp 1344 89
imp 1345 89
imp 236 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
s 1316
s 1355
= 256 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 311
all 1361
all 1362
all 1363
+ 112 604
s 1365
+ 1366 1
s 985
* 1368 5
s 1369
= 1367 1370
imp 1371 89
all 1372
imp 1373 89
* 1 1370
+ 1375 1365
= 17 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 1374 1381
imp 1382 89
imp 1383 89
imp 1364 1384
imp 1385 89
imp 1386 89
imp 253 1387
imp 1388 89
imp 1389 89
imp 236 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1354 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
* 655 17
s 1405
= 7 1406
imp 1407 89
all 1408
imp 1409 89
* 1 1406
+ 1411 5
= 112 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 1410 1417
imp 1418 89
imp 1419 89
all 1420
= 267 365
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 354 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
all 1431
spec 382 5 1061
spec 1432 1 1433
spec 380 112 1434
v n11
= 256 1436
imp 1437 89
all 1438
imp 1439 89
imp 1440 311
all 1441
all 1442
all 1443
* 928 5
s 1445
= 757 1446
imp 1447 89
all 1448
imp 1449 89
* 1 1446
+ 1451 112
= 17 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 1450 1457
imp 1458 89
imp 1459 89
imp 1444 1460
imp 1461 89
imp 1462 89
imp 253 1463
imp 1464 89
imp 1465 89
imp 236 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
s 1436
s 1475
= 256 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 311
all 1481
all 1482
all 1483
+ 112 611
s 1485
+ 1486 1
s 929
* 1488 5
s 1489
= 1487 1490
imp 1491 89
all 1492
imp 1493 89
* 1 1490
+ 1495 1485
= 17 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1494 1501
imp 1502 89
imp 1503 89
imp 1484 1504
imp 1505 89
imp 1506 89
imp 253 1507
imp 1508 89
imp 1509 89
imp 236 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1474 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
spec 1522 1 1061
= 127 229
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
imp 227 1530
imp 1531 89
= 127 246
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 244 1537
imp 1538 89
= 611 269
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 266 1544
imp 1545 89
= 611 284
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 282 1551
imp 1552 89
= 611 302
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 300 1558
imp 1559 89
imp 1553 1560
imp 1546 1561
imp 1137 1562
all 1563
all 1564
all 1565
= 169 1144
imp 1567 89
all 1568
imp 1569 89
+ 1149 17
= 127 1571
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 1570 1576
imp 1577 89
imp 1578 89
imp 1566 1579
imp 1580 89
imp 1581 89
imp 1539 1582
imp 1583 89
imp 1584 89
imp 1532 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
spec 1352 17 1061
* 51 17
s 1592
= 216 1593
imp 1594 89
all 1595
imp 1596 89
* 1 1593
+ 1598 0
= 112 1599
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 1597 1604
imp 1605 89
* 237 17
s 1607
= 238 1608
imp 1609 89
all 1610
imp 1611 89
* 1 1608
+ 1613 51
= 112 1614
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 1612 1619
imp 1620 89
= 169 491
imp 1622 89
all 1623
imp 1624 89
* 1 491
+ 1626 17
= 604 1627
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 1625 1632
imp 1633 89
* 255 267
s 1635
= 7 1636
imp 1637 89
all 1638
imp 1639 89
* 1 1636
+ 1641 5
= 604 1642
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1640 1647
imp 1648 89
* 294 267
s 1650
= 293 1651
imp 1652 89
all 1653
imp 1654 89
* 1 1651
+ 1656 18
= 604 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1655 1662
imp 1663 89
imp 1649 1664
imp 1634 1665
imp 893 1666
all 1667
all 1668
all 1669
imp 1670 1420
imp 1671 89
imp 1672 89
imp 1621 1673
imp 1674 89
imp 1675 89
imp 1606 1676
imp 1677 89
spec 1588 5 1061
mp 1606 1061 1061
mp 1621 1061 1061
+ 859 1
= 1682 1173
imp 1683 89
all 1684
imp 1685 89
* 653 604
s 1687
= 757 1688
imp 1689 89
all 1690
imp 1691 89
* 1 1688
+ 1693 112
= 611 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 1692 1699
imp 1700 89
* 859 604
s 1702
= 7 1703
imp 1704 89
all 1705
imp 1706 89
* 1 1703
+ 1708 5
= 611 1709
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
imp 1707 1714
imp 1715 89
s 135
+ 1717 1
* 994 604
s 1719
= 1718 1720
imp 1721 89
all 1722
imp 1723 89
* 1 1720
+ 1725 135
= 611 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
imp 1724 1731
imp 1732 89
imp 1716 1733
imp 1701 1734
imp 1686 1735
+ 941 1
= 1737 1355
imp 1738 89
all 1739
imp 1740 89
* 655 611
s 1742
= 169 1743
imp 1744 89
all 1745
imp 1746 89
* 1 1743
+ 1748 17
= 782 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 1747 1754
imp 1755 89
* 941 611
s 1757
= 7 1758
imp 1759 89
all 1760
imp 1761 89
* 1 1758
+ 1763 5
= 782 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 1762 1769
imp 1770 89
* 942 611
s 1772
= 293 1773
imp 1774 89
all 1775
imp 1776 89
* 1 1773
+ 1778 18
= 782 1779
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
imp 1777 1784
imp 1785 89
imp 1771 1786
imp 1756 1787
imp 1741 1788
all 1789
= 256 1475
imp 1791 89
all 1792
imp 1793 89
* 254 782
s 1795
= 169 1796
imp 1797 89
all 1798
imp 1799 89
* 1 1796
+ 1801 17
= 815 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1800 1807
imp 1808 89
* 255 782
s 1810
= 7 1811
imp 1812 89
all 1813
imp 1814 89
* 1 1811
+ 1816 5
= 815 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
imp 1815 1822
imp 1823 89
* 294 782
s 1825
= 293 1826
imp 1827 89
all 1828
imp 1829 89
* 1 1826
+ 1831 18
= 815 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 1830 1837
imp 1838 89
imp 1824 1839
imp 1809 1840
imp 1794 1841
all 1842
all 1843
spec 1844 17 1061
spec 1790 5 1845
spec 1736 1 1846
+ 782 1
= 1848 928
imp 1849 89
all 1850
imp 1851 89
= 1682 815
imp 1853 89
all 1854
imp 1855 89
+ 815 1
= 1857 5
imp 1858 89
all 1859
imp 1860 89
= 1682 5
imp 1862 89
all 1863
imp 1864 89
imp 1861 1865
imp 1856 1866
= 1737 17
imp 1868 89
all 1869
imp 1870 89
= 1737 5
imp 1872 89
all 1873
imp 1874 89
imp 108 1875
imp 1871 1876
all 1877
s 168
spec 125 1879 1061
spec 1878 611 1880
spec 1867 850 1881
mp 893 1882 1061
spec 102 611 1061
mp 1852 1883 1884
mp 1099 1847 1885
mp 1634 1886 1061
mp 1649 1887 1061
intro 1888
intro 1889
intro 1890
gen 1891
gen 1892
gen 1893
mp 1670 1061 1894
mp 1419 1895 1061
intro 1896
mp 1672 1681 1897
intro 1898
mp 1675 1680 1899
intro 1900
mp 1678 1679 1901
intro 1902
mp 1590 1591 1903
intro 1904
mp 1354 1061 1905
= 169 1174
imp 1907 89
all 1908
imp 1909 89
imp 620 372
imp 1910 1911
all 1912
all 1913
imp 1914 89
imp 1383 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
= 757 1490
imp 1923 89
all 1924
imp 1925 89
+ 1495 112
= 17 1927
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
imp 1926 1932
imp 1933 89
= 169 1356
imp 1935 89
all 1936
imp 1937 89
imp 1938 792
all 1939
all 1940
imp 1941 89
imp 1934 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
+ 1 112
imp 824 372
imp 775 1952
all 1953
all 1954
imp 1955 89
imp 771 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
all 1964
= 1316 784
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 781 1970
imp 1971 89
imp 1972 372
imp 775 1973
all 1974
all 1975
imp 1976 89
imp 771 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
all 1985
all 1986
spec 807 17 1061
spec 1987 5 1988
spec 1965 859 1989
spec 1950 1951 1990
+ 127 611
s 1992
+ 1993 1
= 1994 1490
imp 1995 89
all 1996
imp 1997 89
+ 1495 1992
= 17 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
imp 1998 2004
imp 2005 89
imp 2006 89
imp 1484 2007
imp 2008 89
imp 2009 89
imp 253 2010
imp 2011 89
imp 2012 89
imp 236 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
v n12
s 2022
s 2023
= 256 2024
imp 2025 89
all 2026
imp 2027 89
imp 2028 311
all 2029
all 2030
all 2031
+ 267 782
s 2033
+ 2034 1
s 1174
* 2036 5
s 2037
= 2035 2038
imp 2039 89
all 2040
imp 2041 89
* 1 2038
+ 2043 2033
= 17 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2042 2049
imp 2050 89
imp 2051 89
imp 2032 2052
imp 2053 89
imp 2054 89
imp 253 2055
imp 2056 89
imp 2057 89
imp 236 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
= 112 229
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
imp 227 2071
imp 2072 89
= 112 246
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
imp 244 2078
imp 2079 89
= 604 269
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
imp 266 2085
imp 2086 89
= 604 284
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 282 2092
imp 2093 89
= 604 302
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 300 2099
imp 2100 89
imp 2094 2101
imp 2087 2102
imp 1480 2103
all 2104
all 2105
all 2106
= 112 1999
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
imp 1998 2112
imp 2113 89
imp 2114 89
imp 2107 2115
imp 2116 89
imp 2117 89
imp 2080 2118
imp 2119 89
imp 2120 89
imp 2073 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
spec 2064 5 1061
spec 2124 1 1061
* 51 127
s 2129
= 216 2130
imp 2131 89
all 2132
imp 2133 89
* 1 2130
+ 2135 0
= 267 2136
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2134 2141
imp 2142 89
= 216 985
imp 2144 89
all 2145
imp 2146 89
= 216 929
imp 2148 89
all 2149
imp 2150 89
* 51 267
s 2152
= 7 2153
imp 2154 89
all 2155
imp 2156 89
* 1 2153
+ 2158 5
= 604 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2157 2164
imp 2165 89
= 7 1593
imp 2167 89
all 2168
imp 2169 89
+ 1598 5
= 112 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 2170 2176
imp 2177 89
imp 2166 2178
imp 2151 2179
spec 1913 0 1061
spec 2180 0 2181
spec 220 1142 1061
mp 2147 2182 2183
mp 2143 2184 1061
mp 236 1061 2185
* 237 127
s 2187
= 238 2188
imp 2189 89
all 2190
imp 2191 89
* 1 2188
+ 2193 51
= 267 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
imp 2192 2199
imp 2200 89
= 238 985
imp 2202 89
all 2203
imp 2204 89
= 238 929
imp 2206 89
all 2207
imp 2208 89
* 237 267
s 2210
= 7 2211
imp 2212 89
all 2213
imp 2214 89
* 1 2211
+ 2216 5
= 604 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 2215 2222
imp 2223 89
= 7 1608
imp 2225 89
all 2226
imp 2227 89
+ 1613 5
= 112 2229
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 2228 2234
imp 2235 89
imp 2224 2236
imp 2209 2237
spec 1913 51 1061
spec 2238 51 2239
= 216 850
imp 2241 89
all 2242
imp 2243 89
= 238 6
imp 2245 89
all 2246
imp 2247 89
imp 391 2248
spec 175 51 1061
spec 2249 1142 2250
spec 220 604 1061
mp 2244 2251 2252
mp 2205 2240 2253
mp 2201 2254 1061
mp 253 1061 2255
= 17 815
imp 2257 89
= 256 1355
imp 2259 89
all 2260
imp 2261 89
* 294 611
s 2263
= 293 2264
imp 2265 89
all 2266
imp 2267 89
* 1 2264
+ 2269 18
= 782 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2268 2275
imp 2276 89
+ 294 1
= 2278 1356
imp 2279 89
all 2280
imp 2281 89
+ 994 1
= 2283 1476
imp 2284 89
all 2285
imp 2286 89
* 994 782
s 2288
= 7 2289
imp 2290 89
all 2291
imp 2292 89
* 1 2289
+ 2294 5
= 815 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2293 2300
imp 2301 89
* 994 267
s 2303
= 7 2304
imp 2305 89
all 2306
imp 2307 89
* 1 2304
+ 2309 5
= 604 2310
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
imp 2308 2315
imp 2316 89
imp 2302 2317
imp 2287 2318
= 169 2024
imp 2320 89
all 2321
imp 2322 89
* 168 815
s 2324
= 7 2325
imp 2326 89
all 2327
imp 2328 89
* 1 2325
+ 2330 5
= 1316 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
imp 2329 2336
imp 2337 89
imp 2338 620
imp 2323 2339
all 2340
spec 2341 1879 1061
spec 2319 8 2342
= 2283 6
imp 2344 89
all 2345
imp 2346 89
imp 1865 2347
spec 175 1879 1061
spec 2348 1173 2349
mp 2262 2350 1061
mp 2282 2343 2351
* 255 611
s 2353
= 7 2354
imp 2355 89
all 2356
imp 2357 89
* 1 2354
+ 2359 5
= 782 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2358 2365
imp 2366 89
* 254 611
s 2368
= 169 2369
imp 2370 89
all 2371
imp 2372 89
* 1 2369
+ 2374 17
= 782 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2373 2380
imp 2381 89
= 1682 1475
imp 2383 89
all 2384
imp 2385 89
* 653 782
s 2387
= 757 2388
imp 2389 89
all 2390
imp 2391 89
* 1 2388
+ 2393 112
= 815 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2392 2399
imp 2400 89
* 859 782
s 2402
= 7 2403
imp 2404 89
all 2405
imp 2406 89
* 1 2403
+ 2408 5
= 815 2409
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
imp 2407 2414
imp 2415 89
= 1718 2289
imp 2417 89
all 2418
imp 2419 89
+ 2294 135
= 815 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2420 2426
imp 2427 89
imp 2416 2428
imp 2401 2429
imp 2386 2430
= 1737 2023
imp 2432 89
all 2433
imp 2434 89
* 655 815
s 2436
= 169 2437
imp 2438 89
all 2439
imp 2440 89
* 1 2437
+ 2442 17
= 1316 2443
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 2441 2448
imp 2449 89
* 941 815
s 2451
= 7 2452
imp 2453 89
all 2454
imp 2455 89
* 1 2452
+ 2457 5
= 1316 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 2456 2463
imp 2464 89
* 942 815
s 2466
= 293 2467
imp 2468 89
all 2469
imp 2470 89
* 1 2467
+ 2472 18
= 1316 2473
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
imp 2471 2478
imp 2479 89
imp 2465 2480
imp 2450 2481
imp 2435 2482
all 2483
v n13
s 2485
= 256 2486
imp 2487 89
all 2488
imp 2489 89
* 254 1316
s 2491
= 169 2492
imp 2493 89
all 2494
imp 2495 89
* 1 2492
+ 2497 17
= 1436 2498
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 2496 2503
imp 2504 89
* 255 1316
s 2506
= 7 2507
imp 2508 89
all 2509
imp 2510 89
* 1 2507
+ 2512 5
= 1436 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
imp 2511 2518
imp 2519 89
* 294 1316
s 2521
= 293 2522
imp 2523 89
all 2524
imp 2525 89
* 1 2522
+ 2527 18
= 1436 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2526 2533
imp 2534 89
imp 2520 2535
imp 2505 2536
imp 2490 2537
all 2538
all 2539
spec 2540 17 1061
spec 2484 5 2541
spec 2431 1 2542
mp 2262 2543 1061
= 757 1356
imp 2545 89
all 2546
imp 2547 89
all 2341
s 2486
= 169 2550
imp 2551 89
all 2552
imp 2553 89
* 168 1316
s 2555
= 7 2556
imp 2557 89
all 2558
imp 2559 89
* 1 2556
+ 2561 5
= 1436 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 2560 2567
imp 2568 89
imp 2569 791
imp 2554 2570
all 2571
all 2572
= 654 1476
imp 2574 89
all 2575
imp 2576 89
* 653 267
s 2578
= 7 2579
imp 2580 89
all 2581
imp 2582 89
* 1 2579
+ 2584 5
= 604 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 2583 2590
imp 2591 89
= 7 2388
imp 2593 89
all 2594
imp 2595 89
+ 2393 5
= 815 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2596 2602
imp 2603 89
imp 2592 2604
imp 2577 2605
imp 2573 2606
v n14
s 2608
s 2609
= 169 2610
imp 2611 89
all 2612
imp 2613 89
* 168 1436
s 2615
= 7 2616
imp 2617 89
all 2618
imp 2619 89
* 1 2616
+ 2621 5
= 2022 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2620 2627
imp 2628 89
imp 2629 824
imp 2614 2630
all 2631
all 2632
imp 620 2338
imp 2323 2634
imp 2633 2635
all 2636
* 168 2022
s 2638
= 7 2639
imp 2640 89
all 2641
imp 2642 89
* 1 2639
+ 2644 5
= 2485 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 2643 2650
imp 2651 89
imp 2652 2338
imp 603 2653
all 2654
all 2655
imp 791 2569
imp 832 2657
imp 2656 2658
all 2659
all 2660
* 168 2485
s 2662
= 7 2663
imp 2664 89
all 2665
imp 2666 89
* 1 2663
+ 2668 5
= 2608 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 2667 2674
imp 2675 89
= 1436 613
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 610 2681
imp 2682 89
imp 2676 2683
imp 603 2684
all 2685
all 2686
= 815 735
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
imp 733 2692
imp 2693 89
imp 2694 2629
imp 832 2695
imp 2687 2696
all 2697
all 2698
all 2699
* 168 2608
s 2701
= 7 2702
imp 2703 89
all 2704
imp 2705 89
v n15
* 1 2702
+ 2708 5
= 2707 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2706 2714
imp 2715 89
imp 2716 620
imp 603 2717
all 2718
all 2719
imp 839 2652
imp 832 2721
imp 2720 2722
all 2723
all 2724
all 2725
all 2726
v n16
= 2728 817
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 814 2733
imp 2734 89
imp 2735 620
imp 603 2736
all 2737
all 2738
= 2608 613
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 610 2744
imp 2745 89
imp 839 2746
imp 832 2747
imp 2739 2748
all 2749
all 2750
all 2751
all 2752
all 2753
spec 848 611 1061
spec 2754 604 2755
spec 2727 127 2756
spec 2700 112 2757
spec 2661 1174 2758
spec 2637 17 2759
spec 2607 5 2760
mp 2549 2761 1061
= 757 255
imp 2763 89
all 2764
imp 2765 89
= 654 859
imp 2767 89
all 2768
imp 2769 89
= 654 5
imp 2771 89
all 2772
imp 2773 89
imp 1865 2774
imp 2770 2775
+ 655 1
= 2777 17
imp 2778 89
all 2779
imp 2780 89
= 2777 5
imp 2782 89
all 2783
imp 2784 89
imp 108 2785
imp 2781 2786
all 2787
spec 125 168 1061
spec 2788 1879 2789
spec 2776 1174 2790
spec 102 168 1061
mp 2766 2791 2792
mp 1360 2793 1061
mp 2548 2762 2794
mp 276 2795 1061
mp 2382 2544 2796
= 1682 1476
imp 2798 89
all 2799
imp 2800 89
* 859 267
s 2802
= 7 2803
imp 2804 89
all 2805
imp 2806 89
* 1 2803
+ 2808 5
= 604 2809
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
imp 2807 2814
imp 2815 89
imp 2816 2416
imp 2801 2817
imp 2573 2818
spec 2637 168 2759
spec 2819 1 2820
mp 2549 2821 1061
mp 1360 2822 1061
mp 291 2823 1061
mp 2367 2797 2824
mp 2277 2352 2825
intro 2826
= 757 1316
imp 2828 89
all 2829
imp 2830 89
= 1682 6
imp 2832 89
all 2833
imp 2834 89
imp 2774 2835
spec 175 168 1061
spec 2836 815 2837
= 113 1316
imp 2839 89
all 2840
imp 2841 89
= 112 1
imp 2843 89
imp 2844 2774
imp 727 2845
spec 210 17 1061
spec 2846 815 2847
= 757 1355
imp 2849 89
all 2850
imp 2851 89
= 654 6
imp 2853 89
all 2854
imp 2855 89
imp 2856 727
spec 414 17 1061
spec 2857 815 2858
imp 2835 2774
spec 414 168 1061
spec 2860 1173 2861
mp 1360 2862 1061
mp 2852 2859 2863
mp 2842 2848 2864
mp 2258 2865 1061
mp 2831 2838 2866
mp 2262 2827 2867
mp 309 1061 2868
intro 2869
+ 112 17
s 2871
+ 2872 1
s 6
s 2874
* 2875 267
s 2876
= 2873 2877
imp 2878 89
all 2879
imp 2880 89
* 1 2877
+ 2882 2871
= 604 2883
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 2881 2888
imp 2889 89
= 1 112
refl 17
law 2892
subst 2891 17 815 1061 2893
+ 5 17
s 2895
+ 2896 1
s 1476
* 2898 267
s 2899
= 2897 2900
imp 2901 89
all 2902
imp 2903 89
* 1 2900
+ 2905 2895
= 604 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2904 2911
imp 2912 89
* 1355 127
s 2914
= 169 2915
imp 2916 89
all 2917
imp 2918 89
* 1 2915
+ 2920 17
= 267 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2919 2926
imp 2927 89
+ 1142 1
= 2929 2915
imp 2930 89
all 2931
imp 2932 89
+ 2920 604
= 267 2934
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 2933 2939
imp 2940 89
+ 850 1
* 1475 267
s 2943
= 2942 2944
imp 2945 89
all 2946
imp 2947 89
* 1 2944
+ 2949 611
= 604 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2948 2955
imp 2956 89
= 7 2944
imp 2958 89
all 2959
imp 2960 89
+ 2949 5
= 604 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 2961 2967
imp 2968 89
= 604 1
imp 2969 2970
imp 2957 2971
* 2023 604
s 2973
= 169 2974
imp 2975 89
all 2976
imp 2977 89
* 1 2974
+ 2979 17
= 611 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2978 2985
imp 2986 89
= 7 2974
imp 2988 89
all 2989
imp 2990 89
+ 2979 5
= 611 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 2991 2997
imp 2998 89
imp 2999 104
imp 2987 3000
all 3001
= 7 2369
imp 3003 89
all 3004
imp 3005 89
+ 2374 5
= 782 3007
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
imp 3006 3012
imp 3013 89
imp 3014 104
imp 2382 3015
all 3016
all 3017
= 815 269
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 266 3023
imp 3024 89
= 815 709
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 708 3030
imp 3031 89
imp 3032 104
imp 3025 3033
all 3034
all 3035
all 3036
spec 722 127 1061
spec 3037 112 3038
spec 3018 815 3039
spec 3002 267 3040
spec 2972 5 3041
* 1355 611
s 3043
= 2929 3044
imp 3045 89
all 3046
imp 3047 89
* 1 3044
+ 3049 604
= 782 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 3048 3055
imp 3056 89
+ 1355 1
= 3058 1356
imp 3059 89
all 3060
imp 3061 89
+ 1475 1
= 3063 1476
imp 3064 89
all 3065
imp 3066 89
* 1475 782
s 3068
= 7 3069
imp 3070 89
all 3071
imp 3072 89
* 1 3069
+ 3074 5
= 815 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3073 3080
imp 3081 89
imp 3082 2969
imp 3067 3083
spec 2341 815 1061
spec 3084 267 3085
= 3058 1355
imp 3087 89
all 3088
imp 3089 89
= 3063 1475
imp 3091 89
all 3092
imp 3093 89
= 3063 5
imp 3095 89
all 3096
imp 3097 89
imp 3098 3098
imp 3094 3099
+ 2023 1
= 3101 17
imp 3102 89
all 3103
imp 3104 89
= 3101 5
imp 3106 89
all 3107
imp 3108 89
imp 108 3109
imp 3105 3110
all 3111
spec 125 1173 1061
spec 3112 1173 3113
spec 3100 1174 3114
spec 92 1173 1061
mp 3090 3115 3116
spec 102 1173 1061
mp 3062 3117 3118
mp 3062 3086 3119
mp 3057 3120 1061
mp 2941 3042 3121
* 6 267
s 3123
= 757 3124
imp 3125 89
all 3126
imp 3127 89
* 1 3124
+ 3129 112
= 604 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3128 3135
imp 3136 89
subst 3137 17 815 1061 1061
mp 2928 3122 3138
+ 611 5
s 3140
+ 3141 1
= 3142 2900
imp 3143 89
all 3144
imp 3145 89
+ 2905 3140
= 604 3147
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 3146 3152
imp 3153 89
* 1356 127
s 3155
= 7 3156
imp 3157 89
all 3158
imp 3159 89
* 1 3156
+ 3161 5
= 267 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 3160 3167
imp 3168 89
+ 1173 1
= 3170 3156
imp 3171 89
all 3172
imp 3173 89
+ 3161 815
= 267 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 3174 3180
imp 3181 89
* 1476 267
s 3183
= 3058 3184
imp 3185 89
all 3186
imp 3187 89
* 1 3184
+ 3189 1316
= 604 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 3188 3195
imp 3196 89
= 7 3184
imp 3198 89
all 3199
imp 3200 89
+ 3189 5
= 604 3202
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 3201 3207
imp 3208 89
= 815 1
imp 3209 3210
imp 3197 3211
* 2024 604
s 3213
= 169 3214
imp 3215 89
all 3216
imp 3217 89
* 1 3214
+ 3219 17
= 611 3220
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 3218 3225
imp 3226 89
= 7 3214
imp 3228 89
all 3229
imp 3230 89
+ 3219 5
= 611 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 3231 3237
imp 3238 89
imp 3239 104
imp 3227 3240
all 3241
spec 3018 1173 3039
spec 3242 782 3243
spec 3212 1 3244
* 1356 611
s 3246
= 3170 3247
imp 3248 89
all 3249
imp 3250 89
* 1 3247
+ 3252 815
= 782 3253
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 3251 3258
imp 3259 89
+ 1356 1
= 3261 1356
imp 3262 89
all 3263
imp 3264 89
+ 1476 1
= 3266 1476
imp 3267 89
all 3268
imp 3269 89
* 1476 782
s 3271
= 7 3272
imp 3273 89
all 3274
imp 3275 89
* 1 3272
+ 3277 5
= 815 3278
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 3276 3283
imp 3284 89
imp 3285 3209
imp 3270 3286
spec 2341 1173 1061
spec 3287 782 3288
spec 92 1174 1061
mp 3265 3289 3290
mp 3260 3291 1061
mp 3182 3245 3292
* 2874 267
s 3294
= 169 3295
imp 3296 89
all 3297
imp 3298 89
* 1 3295
+ 3300 17
= 604 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3299 3306
imp 3307 89
subst 3308 17 815 1061 1061
mp 3169 3293 3309
subst 3154 782 1 3310 1061
subst 2913 267 5 3139 3311
subst 2890 815 17 2894 3312
mp 309 1061 3313
intro 3314
mp 2258 2870 3315
intro 3316
dne 3317
intro 3318
intro 3319
intro 3320
gen 3321
gen 3322
gen 3323
mp 1364 1061 3324
mp 1383 3325 1061
intro 3326
mp 1386 2256 3327
intro 3328
mp 1389 2186 3329
intro 3330
mp 1392 2128 3331
intro 3332
mp 2126 2127 3333
intro 3334
intro 3335
mp 1914 1061 1061
intro 3337
intro 3338
mp 1916 1061 3339
intro 3340
dne 3341
mp 1914 3336 3342
intro 3343
mp 1383 1061 1061
intro 3345
intro 3346
mp 1916 1061 3347
intro 3348
dne 3349
mp 1383 3344 3350
intro 3351
mp 1917 3352 1061
mp 2066 1061 3353
intro 3354
gen 3355
mp 1919 1061 3356
intro 3357
dne 3358
mp 2021 1061 3359
intro 3360
gen 3361
mp 1922 1991 3362
intro 3363
dne 3364
mp 1398 1906 3365
intro 3366
mp 1401 1525 3367
intro 3368
mp 1524 1061 3369
intro 3370
gen 3371
mp 1421 1435 3372
intro 3373
dne 3374
intro 3375
mp 874 1061 1061
intro 3377
intro 3378
mp 876 1061 3379
intro 3380
dne 3381
mp 874 3376 3382
intro 3383
mp 858 1061 1061
intro 3385
intro 3386
mp 876 1061 3387
intro 3388
dne 3389
mp 858 3384 3390
intro 3391
mp 877 1061 1061
intro 3393
intro 3394
mp 879 1061 3395
intro 3396
dne 3397
mp 877 3392 3398
intro 3399
mp 253 1061 1061
intro 3401
intro 3402
mp 879 1061 3403
intro 3404
dne 3405
mp 253 3400 3406
intro 3407
mp 880 1061 1061
intro 3409
intro 3410
mp 882 1061 3411
intro 3412
dne 3413
mp 880 3408 3414
intro 3415
mp 236 1061 1061
intro 3417
intro 3418
mp 882 1061 3419
intro 3420
dne 3421
mp 236 3416 3422
intro 3423
mp 883 3424 1061
mp 1404 1061 3425
intro 3426
gen 3427
mp 885 1061 3428
intro 3429
dne 3430
mp 1315 1061 3431
intro 3432
gen 3433
mp 888 1061 3434
intro 3435
dne 3436
intro 3437
gen 3438
gen 3439
mp 981 1279 3440
intro 3441
imp 3014 89
all 3443
imp 824 89
all 3445
imp 3446 89
= 1316 365
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 354 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
all 3457
spec 382 604 1061
spec 3458 267 3459
spec 3447 5 3460
= 7 491
imp 3462 89
all 3463
imp 3464 89
+ 1626 5
= 604 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 3465 3471
imp 3472 89
= 169 1688
imp 3474 89
all 3475
imp 3476 89
+ 1693 17
= 611 3478
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
imp 3477 3483
imp 3484 89
= 7 1688
imp 3486 89
all 3487
imp 3488 89
+ 1693 5
= 611 3490
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
imp 3489 3495
imp 3496 89
imp 3497 104
imp 3485 3498
= 7 1743
imp 3500 89
all 3501
imp 3502 89
+ 1748 5
= 782 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3503 3509
imp 3510 89
imp 3511 104
imp 1756 3512
all 3513
= 7 1796
imp 3515 89
all 3516
imp 3517 89
+ 1801 5
= 815 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 3518 3524
imp 3525 89
imp 3526 104
imp 1809 3527
all 3528
all 3529
= 1316 269
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
imp 266 3535
imp 3536 89
= 1316 709
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 708 3542
imp 3543 89
imp 3544 104
imp 3537 3545
all 3546
all 3547
all 3548
spec 722 267 1061
spec 3549 127 3550
spec 3530 17 3551
spec 3514 1 3552
spec 3499 5 3553
= 757 127
imp 3555 89
all 3556
imp 3557 89
= 654 267
imp 3559 89
all 3560
imp 3561 89
imp 2604 3497
imp 3562 3563
imp 2338 791
imp 775 3565
all 3566
spec 3567 17 1061
spec 3564 1 3568
mp 3558 3569 1061
mp 3014 3570 1061
mp 3473 3554 3571
mp 1634 3572 1061
subst 2604 1 5 3573 1061
mp 2382 1061 3574
intro 3575
gen 3576
mp 3444 3461 3577
intro 3578
dne 3579
intro 3580
intro 3581
intro 3582
gen 3583
gen 3584
gen 3585
gen 3586
gen 3587
gen 3588
gen 3589
mp 849 3442 3590
intro 3591
imp 471 430
imp 391 3593
all 3594
+ 267 17
+ 3596 1
= 3597 5
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3595 3602
imp 3603 89
imp 3604 89
imp 391 3605
imp 3606 89
imp 3607 89
all 3608
+ 604 112
+ 3610 1
= 3611 5
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
imp 433 3616
imp 3617 89
imp 3618 89
imp 391 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
spec 443 113 1061
spec 3624 5 3625
= 654 899
imp 3627 89
all 3628
imp 3629 89
+ 904 127
= 17 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 3630 3636
imp 3637 89
= 169 611
imp 3639 89
all 3640
imp 3641 89
imp 3642 1952
all 3643
all 3644
imp 3645 89
imp 3638 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 791 742
imp 775 3655
all 3656
all 3657
imp 3658 89
all 3659
+ 267 1
= 3661 5
imp 3662 89
all 3663
imp 3664 89
= 8 267
imp 3666 89
all 3667
imp 3668 89
imp 3669 430
imp 391 3670
all 3671
+ 604 1
= 3673 5
imp 3674 89
all 3675
imp 3676 89
imp 824 742
imp 3642 3678
all 3679
all 3680
imp 3681 89
all 3682
imp 3683 89
imp 3677 3684
imp 3672 3685
imp 391 3686
+ 611 1
= 3688 5
imp 3689 89
all 3690
imp 3691 89
imp 2338 742
imp 603 3693
all 3694
all 3695
imp 3696 89
all 3697
imp 3698 89
imp 3692 3699
imp 433 3700
imp 391 3701
all 3702
= 1848 5
imp 3704 89
all 3705
imp 3706 89
imp 2683 742
imp 603 3708
all 3709
all 3710
imp 3711 89
all 3712
imp 3713 89
imp 3707 3714
imp 433 3715
imp 391 3716
all 3717
all 3718
spec 755 127 1061
spec 3719 112 3720
spec 3703 17 3721
spec 3687 1 3722
mp 391 3723 1061
mp 3595 3724 1061
= 3661 3596
imp 3726 89
all 3727
imp 3728 89
= 3673 3610
imp 3730 89
all 3731
imp 3732 89
imp 3615 3677
imp 3733 3734
= 3688 17
imp 3736 89
all 3737
imp 3738 89
imp 108 3692
imp 3739 3740
all 3741
+ 127 5
spec 125 127 1061
spec 3742 3743 3744
spec 3735 1 3745
= 3743 3743
spec 3727 5 1061
refl 3743
law 3749
mp 3747 3748 3750
intro 3751
mp 3729 3746 3752
mp 3601 3753 1061
mp 3665 3725 3754
= 2777 1144
imp 3756 89
all 3757
imp 3758 89
+ 1149 267
= 17 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 3759 3765
imp 3766 89
= 169 782
imp 3768 89
all 3769
imp 3770 89
imp 2338 372
imp 3771 3772
all 3773
all 3774
imp 3775 89
imp 3767 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
* 655 112
s 3785
= 654 3786
imp 3787 89
all 3788
imp 3789 89
* 1 3786
+ 3791 127
= 5 3792
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 3790 3797
imp 3798 89
= 7 488
imp 3800 89
all 3801
imp 3802 89
* 1 488
+ 3804 5
= 127 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3803 3810
imp 3811 89
= 112 3805
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
imp 3803 3817
imp 3818 89
imp 3812 3819
imp 3642 3820
all 3821
all 3822
imp 3823 89
imp 3799 3824
imp 3825 89
imp 3826 89
all 3827
imp 3669 523
imp 391 3829
all 3830
= 8 604
imp 3832 89
all 3833
imp 3834 89
imp 3835 589
imp 391 3836
all 3837
* 1142 127
s 3839
= 169 3840
imp 3841 89
all 3842
imp 3843 89
* 1 3840
+ 3845 17
= 5 3846
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 3844 3851
imp 3852 89
= 267 613
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
imp 610 3858
imp 3859 89
imp 3860 627
imp 3771 3861
all 3862
all 3863
imp 3864 89
imp 3853 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 426 3870
imp 3838 3871
imp 585 3872
imp 426 475
imp 391 3874
all 3875
= 5 1627
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 1625 3881
imp 3882 89
= 604 784
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 781 3888
imp 3889 89
= 112 784
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
imp 781 3895
imp 3896 89
imp 3890 3897
imp 603 3898
all 3899
all 3900
imp 3901 89
imp 3883 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 471 3907
imp 3876 3908
imp 467 3909
all 3910
spec 643 1 1061
spec 642 5 3912
spec 3911 112 3913
spec 3873 17 3914
mp 387 3915 1061
mp 3831 3916 1061
= 3611 17
imp 3918 89
all 3919
imp 3920 89
= 113 3610
imp 3922 89
all 3923
imp 3924 89
+ 611 127
= 128 3926
imp 3927 89
all 3928
imp 3929 89
+ 3926 1
= 3931 5
imp 3932 89
all 3933
imp 3934 89
imp 3935 727
imp 3930 3936
= 3661 17
imp 3938 89
all 3939
imp 3940 89
imp 108 3665
imp 3941 3942
all 3943
spec 125 17 1061
spec 3944 3596 3945
spec 3937 5 3946
+ 17 267
= 3948 3596
spec 3923 267 1061
= 113 1951
spec 15 17 1061
spec 3951 267 3952
mp 3949 3950 3953
intro 3954
mp 3925 3947 3955
mp 3921 3956 1061
mp 117 3917 3957
= 2929 1326
imp 3959 89
all 3960
imp 3961 89
+ 1331 604
= 17 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 3962 3968
imp 3969 89
= 169 815
imp 3971 89
all 3972
imp 3973 89
imp 2569 372
imp 3974 3975
all 3976
all 3977
imp 3978 89
imp 3970 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
spec 3985 1 1061
imp 824 3819
imp 3642 3989
all 3990
all 3991
imp 3992 89
imp 3799 3993
imp 3994 89
spec 3779 17 1061
mp 3799 1061 1061
= 757 782
imp 3998 89
all 3999
imp 4000 89
* 254 604
s 4002
= 7 4003
imp 4004 89
all 4005
imp 4006 89
* 1 4003
+ 4008 5
= 267 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4007 4014
imp 4015 89
= 127 4009
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 4007 4021
imp 4022 89
imp 4016 4023
imp 4001 4024
= 267 784
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 781 4030
imp 4031 89
imp 3890 4032
imp 3974 4033
all 4034
spec 4035 5 1061
spec 4025 1 4036
mp 3642 4037 1061
* 254 815
s 4039
= 7 4040
imp 4041 89
all 4042
imp 4043 89
* 1 4040
+ 4045 5
= 1316 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4044 4051
imp 4052 89
imp 4053 4016
imp 4001 4054
imp 2569 3890
imp 3974 4056
all 4057
spec 4058 5 1061
spec 4055 1 4059
mp 3642 4060 1061
mp 824 4061 1061
mp 3812 4038 4062
intro 4063
intro 4064
gen 4065
gen 4066
mp 3992 3997 4067
intro 4068
mp 3995 3996 4069
intro 4070
mp 3781 3988 4071
intro 4072
intro 4073
mp 3823 1061 1061
intro 4075
intro 4076
mp 3825 1061 4077
intro 4078
dne 4079
mp 3823 4074 4080
intro 4081
intro 3997
intro 4083
mp 3825 1061 4084
intro 4085
dne 4086
mp 3799 4082 4087
intro 4088
mp 3826 4089 1061
mp 3987 1061 4090
intro 4091
gen 4092
mp 3828 3958 4093
intro 4094
dne 4095
mp 3784 1061 4096
intro 4097
gen 4098
mp 3660 3755 4099
intro 4100
dne 4101
intro 4102
mp 3601 1061 1061
intro 4104
intro 4105
mp 3603 1061 4106
intro 4107
dne 4108
mp 3601 4103 4109
intro 4110
mp 3595 1061 1061
intro 4112
intro 4113
mp 3603 1061 4114
intro 4115
dne 4116
mp 3595 4111 4117
intro 4118
mp 3604 1061 1061
intro 4120
intro 4121
mp 3606 1061 4122
intro 4123
dne 4124
mp 3604 4119 4125
intro 4126
mp 391 1061 1061
intro 4128
intro 4129
mp 3606 1061 4130
intro 4131
dne 4132
mp 391 4127 4133
intro 4134
mp 3607 4135 1061
mp 3654 1061 4136
intro 4137
gen 4138
mp 3609 3626 4139
intro 4140
dne 4141
gen 4142
gen 4143
gen 4144
gen 4145
mp 808 3592 4146
intro 4147
= 169 127
imp 4149 89
all 4150
imp 4151 89
imp 791 3819
imp 4152 4153
all 4154
all 4155
imp 4156 89
all 4157
imp 4158 89
imp 426 4159
all 4160
= 25 17
imp 4162 89
all 4163
imp 4164 89
spec 4160 5 1061
spec 92 5 1061
mp 4165 4166 4167
intro 4168
= 169 653
imp 4170 89
all 4171
imp 4172 89
imp 4173 4153
all 4174
all 4175
imp 4176 89
all 4177
imp 4178 89
imp 530 4179
imp 4160 4180
all 4181
= 2 17
imp 4183 89
all 4184
imp 4185 89
= 169 0
imp 4187 89
all 4188
imp 4189 89
imp 4190 743
all 4191
all 4192
imp 4193 89
all 4194
imp 4195 89
imp 4186 4196
ind 4160
= 604 3805
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 3803 4203
imp 4204 89
= 0 365
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
imp 354 4210
imp 4211 89
imp 4205 4212
imp 4190 4213
all 4214
all 4215
spec 4194 0 1061
= 169 17
imp 4218 89
all 4219
imp 4220 89
spec 181 5 1061
= 757 0
imp 4223 89
all 4224
imp 4225 89
= 757 5
imp 4227 89
all 4228
imp 4229 89
imp 97 4230
imp 4226 4231
= 654 17
imp 4233 89
all 4234
imp 4235 89
imp 108 2774
imp 4236 4237
all 4238
spec 125 6 1061
spec 4239 0 4240
spec 4232 5 4241
mp 4190 4242 1061
spec 97 5 1061
mp 4186 4243 4244
mp 4221 4222 4245
intro 4246
dne 4247
intro 4248
intro 4249
gen 4250
gen 4251
mp 4216 4217 4252
intro 4253
intro 4254
mp 4197 4198 4255
mp 426 1061 1061
= 169 655
imp 4258 89
all 4259
imp 4260 89
imp 824 627
imp 4261 4262
all 4263
all 4264
imp 4265 89
all 4266
imp 4267 89
= 611 4009
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 4007 4273
imp 4274 89
imp 4275 89
all 4276
imp 791 89
all 4278
imp 4279 89
= 815 365
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 354 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
all 4290
spec 382 267 1061
spec 4291 127 4292
spec 4280 5 4293
= 169 1142
imp 4295 89
all 4296
imp 4297 89
imp 2338 3897
imp 4298 4299
all 4300
all 4301
imp 4302 89
all 4303
imp 4304 89
= 169 2579
imp 4306 89
all 4307
imp 4308 89
+ 2584 17
= 5 4310
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 4309 4315
imp 4316 89
imp 4032 3897
imp 775 4318
all 4319
all 4320
imp 4321 89
imp 4317 4322
imp 4323 89
imp 4324 89
all 4325
= 216 267
imp 4327 89
all 4328
imp 4329 89
= 59 604
imp 4331 89
all 4332
imp 4333 89
imp 3669 4334
imp 391 4335
all 4336
* 655 604
s 4338
= 169 4339
imp 4340 89
all 4341
imp 4342 89
* 1 4339
+ 4344 17
= 5 4345
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
imp 4343 4350
imp 4351 89
= 604 817
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
imp 814 4357
imp 4358 89
= 112 817
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 814 4364
imp 4365 89
imp 4359 4366
imp 3642 4367
all 4368
all 4369
imp 4370 89
imp 4352 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 3669 4376
imp 4337 4377
imp 4330 4378
= 216 604
imp 4380 89
all 4381
imp 4382 89
= 59 611
imp 4384 89
all 4385
imp 4386 89
imp 426 4387
imp 391 4388
all 4389
= 5 2375
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
imp 2373 4395
imp 4396 89
= 611 2331
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 2329 4402
imp 4403 89
= 112 2331
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 2329 4409
imp 4410 89
imp 4404 4411
imp 603 4412
all 4413
all 4414
imp 4415 89
imp 4397 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 3835 4421
imp 4390 4422
imp 4383 4423
all 4424
= 782 613
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 610 4430
imp 4431 89
imp 4432 627
imp 603 4433
all 4434
all 4435
imp 4436 89
imp 599 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 426 4442
imp 592 4443
imp 585 4444
all 4445
all 4446
spec 643 5 1061
spec 4447 112 4448
spec 4425 17 4449
spec 4379 1 4450
mp 467 4451 1061
= 8 611
imp 4453 89
all 4454
imp 4455 89
imp 4456 4334
imp 391 4457
spec 4458 1 1061
mp 391 4459 1061
= 128 604
imp 4461 89
all 4462
imp 4463 89
= 25 267
imp 4465 89
all 4466
imp 4467 89
imp 3665 108
imp 4468 4469
spec 125 1 1061
spec 124 112 4471
spec 4470 267 4472
mp 471 4473 1061
mp 4464 4474 1061
mp 3835 4460 4475
intro 4476
intro 4477
gen 4478
mp 478 4452 4479
= 3688 127
imp 4481 89
all 4482
imp 4483 89
= 25 782
imp 4485 89
all 4486
imp 4487 89
imp 3707 108
imp 4488 4489
spec 124 604 4471
spec 4490 112 4491
* 653 611
s 4493
= 7 4494
imp 4495 89
all 4496
imp 4497 89
* 1 4494
+ 4499 5
= 782 4500
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
imp 4498 4505
imp 4506 89
= 8 782
imp 4508 89
all 4509
imp 4510 89
imp 4507 4511
= 8 815
imp 4513 89
all 4514
imp 4515 89
imp 824 4516
all 4517
= 8 1316
imp 4519 89
all 4520
imp 4521 89
imp 3454 4522
all 4523
all 4524
spec 648 604 1061
spec 4525 267 4526
spec 4518 17 4527
spec 4512 1 4528
mp 4275 4529 1061
mp 4456 4492 4530
mp 4484 4531 1061
mp 471 4480 4532
= 169 850
imp 4534 89
all 4535
imp 4536 89
imp 2569 4366
imp 4537 4538
all 4539
all 4540
imp 4541 89
all 4542
imp 4543 89
spec 4542 1 1061
= 5 267
imp 4546 89
= 757 611
imp 4548 89
all 4549
imp 4550 89
= 604 3519
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 3518 4556
imp 4557 89
= 127 3519
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 3518 4563
imp 4564 89
imp 4558 4565
imp 4551 4566
= 267 2331
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
imp 2329 4572
imp 4573 89
imp 4404 4574
imp 3771 4575
all 4576
spec 4577 5 1061
spec 4567 1 4578
mp 775 4579 1061
= 7 2492
imp 4581 89
all 4582
imp 4583 89
+ 2497 5
= 1436 4585
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 4584 4590
imp 4591 89
imp 4592 4558
imp 4551 4593
imp 2629 4404
imp 3771 4595
all 4596
spec 4597 5 1061
spec 4594 1 4598
mp 775 4599 1061
mp 2338 4600 1061
mp 4032 4580 4601
intro 4602
= 25 604
imp 4604 89
all 4605
imp 4606 89
= 17 1
imp 4608 89
imp 4609 4230
imp 121 4610
spec 210 5 1061
spec 4611 267 4612
= 757 6
imp 4614 89
all 4615
imp 4616 89
imp 4617 121
spec 414 5 1061
spec 4618 267 4619
mp 4298 4620 1061
mp 4607 4613 4621
mp 4547 4622 1061
mp 775 4603 4623
mp 3897 1061 4624
intro 4625
* 6 782
s 4627
= 169 4628
imp 4629 89
all 4630
imp 4631 89
* 1 4628
+ 4633 17
= 127 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 4632 4639
imp 4640 89
= 1 17
refl 5
law 4643
subst 4642 5 267 1061 4644
* 1142 815
s 4646
= 7 4647
imp 4648 89
all 4649
imp 4650 89
* 1 4647
+ 4652 5
= 1316 4653
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
imp 4651 4658
imp 4659 89
* 850 782
s 4661
= 7 4662
imp 4663 89
all 4664
imp 4665 89
* 1 4662
+ 4667 5
= 127 4668
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
imp 4666 4673
imp 4674 89
= 654 4647
imp 4676 89
all 4677
imp 4678 89
+ 4652 127
= 1316 4680
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
imp 4679 4685
imp 4686 89
* 850 1316
s 4688
= 2777 4689
imp 4690 89
all 4691
imp 4692 89
* 1 4689
+ 4694 267
= 1436 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 4693 4700
imp 4701 89
= 7 4689
imp 4703 89
all 4704
imp 4705 89
+ 4694 5
= 1436 4707
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
imp 4706 4712
imp 4713 89
= 127 1
imp 4714 4715
imp 4702 4716
* 928 1436
s 4718
= 169 4719
imp 4720 89
all 4721
imp 4722 89
* 1 4719
+ 4724 17
= 2022 4725
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 4723 4730
imp 4731 89
= 7 4719
imp 4733 89
all 4734
imp 4735 89
+ 4724 5
= 2022 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4736 4742
imp 4743 89
imp 4744 104
imp 4732 4745
all 4746
* 254 2022
s 4748
= 169 4749
imp 4750 89
all 4751
imp 4752 89
* 1 4749
+ 4754 17
= 2485 4755
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
imp 4753 4760
imp 4761 89
= 7 4749
imp 4763 89
all 4764
imp 4765 89
+ 4754 5
= 2485 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4766 4772
imp 4773 89
imp 4774 104
imp 4762 4775
all 4776
all 4777
= 2608 269
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 266 4783
imp 4784 89
= 2608 709
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 708 4790
imp 4791 89
imp 4792 104
imp 4785 4793
all 4794
all 4795
all 4796
spec 722 815 1061
spec 4797 782 4798
spec 4778 267 4799
spec 4747 112 4800
spec 4717 1 4801
mp 4687 4802 1061
mp 4660 4803 1061
subst 4675 112 1 4804 1061
intro 4805
* 6 1316
s 4807
= 169 4808
imp 4809 89
all 4810
imp 4811 89
* 1 4808
+ 4813 17
= 1436 4814
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
imp 4812 4819
imp 4820 89
= 1 604
refl 267
law 4823
subst 4822 267 5 4645 4824
subst 4821 5 267 4825 1061
mp 4660 4806 4826
subst 4641 267 5 4645 4827
mp 3897 1061 4828
intro 4829
mp 4547 4626 4830
intro 4831
dne 4832
intro 4833
intro 4834
gen 4835
gen 4836
mp 4302 4545 4837
intro 4838
intro 4839
mp 4321 1061 1061
intro 4841
intro 4842
mp 4323 1061 4843
intro 4844
dne 4845
mp 4321 4840 4846
intro 4847
mp 4317 1061 1061
intro 4849
intro 4850
mp 4323 1061 4851
intro 4852
dne 4853
mp 4317 4848 4854
intro 4855
mp 4324 4856 1061
mp 4544 1061 4857
intro 4858
gen 4859
mp 4326 4533 4860
intro 4861
dne 4862
mp 4305 1061 4863
intro 4864
gen 4865
mp 4277 4294 4866
intro 4867
dne 4868
mp 4268 1061 4869
intro 4870
gen 4871
mp 4158 4257 4872
intro 4873
dne 4874
intro 4875
= 25 168
imp 4877 89
all 4878
imp 4879 89
imp 186 108
imp 4880 4881
spec 124 193 4471
spec 4882 17 4883
spec 102 1 1061
mp 102 4884 4885
mp 530 4886 1061
mp 426 4876 4887
intro 4888
intro 4889
gen 4890
mp 4182 4256 4891
mp 4161 4169 4892
intro 4893
intro 4894
intro 4895
gen 4896
gen 4897
gen 4898
gen 4899
mp 756 4148 4900
intro 4901
+ 562 5
= 4903 267
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
imp 708 4908
imp 4909 89
+ 562 17
= 4911 267
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 266 4916
imp 4917 89
= 757 2579
imp 4919 89
all 4920
imp 4921 89
* 2579 1
+ 4923 112
= 4924 604
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 4922 4929
imp 4930 89
+ 4923 5
= 4932 604
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 2583 4937
imp 4938 89
imp 4939 4608
imp 4931 4940
* 4339 1
+ 4942 17
= 4943 611
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 4343 4948
imp 4949 89
= 7 4339
imp 4951 89
all 4952
imp 4953 89
+ 4942 5
= 4955 611
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
imp 4954 4960
imp 4961 89
imp 4962 104
imp 4950 4963
all 4964
= 679 782
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 678 4970
imp 4971 89
= 336 782
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 334 4977
imp 4978 89
imp 4979 104
imp 4972 4980
all 4981
all 4982
spec 698 127 1061
spec 4983 349 4984
spec 4965 5 4985
spec 4941 1 4986
imp 2592 4939
* 606 1
+ 4989 5
= 4990 611
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
imp 610 4995
imp 4996 89
imp 620 4997
all 4998
= 782 365
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 354 5004
imp 5005 89
= 356 782
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
imp 354 5011
imp 5012 89
imp 5006 5013
all 5014
all 5015
spec 703 127 1061
spec 5016 112 5017
spec 4999 17 5018
spec 4988 5 5019
mp 276 5020 1061
mp 4918 4987 5021
spec 4988 1 5019
mp 716 5023 1061
mp 4910 5022 5024
intro 5025
intro 5026
gen 5027
gen 5028
gen 5029
gen 5030
gen 5031
mp 723 4902 5032
intro 5033
mp 354 1061 1061
intro 5035
intro 5036
mp 371 1061 5037
intro 5038
dne 5039
mp 354 1061 5040
mp 369 1061 1061
intro 5042
intro 5043
mp 371 1061 5044
intro 5045
dne 5046
spec 4913 1 1061
* 262 5
+ 5049 17
= 5050 1
= 1 267
refl 127
law 5053
subst 5052 127 365 1061 5054
= 5050 42
= 562 268
spec 66 350 1061
spec 5057 1 5058
refl 356
law 5060
subst 5056 355 364 5059 5061
subst 5051 365 127 5055 5062
mp 357 5048 5063
intro 5064
mp 4915 1061 5065
intro 5066
gen 5067
mp 368 5047 5068
intro 5069
dne 5070
mp 360 5041 5071
intro 5072
intro 5073
gen 5074
gen 5075
gen 5076
gen 5077
mp 704 5034 5078
intro 5079
imp 665 89
all 5081
= 112 17
+ 660 17
= 661 5084
+ 1 127
= 5086 1951
= 127 112
imp 5087 5088
+ 1 267
= 5090 13
= 267 5
imp 5091 5092
all 5093
spec 46 112 1061
spec 5094 17 5095
spec 5089 660 5096
+ 1405 127
= 5098 1
* 655 1
+ 5100 112
+ 1405 112
= 5101 5102
= 1 5
imp 426 4608
imp 121 5105
spec 214 5 1061
spec 5106 1 5107
= 757 655
imp 5109 89
all 5110
imp 5111 89
= 654 1142
imp 5113 89
all 5114
imp 5115 89
+ 898 112
= 5117 604
+ 5100 127
= 5119 604
imp 5120 204
imp 5118 5121
imp 5116 5122
= 2777 850
imp 5124 89
all 5125
imp 5126 89
+ 1143 127
= 5128 611
* 1142 1
+ 5130 267
= 5131 611
imp 5132 204
imp 5129 5133
imp 5127 5134
all 5135
= 2929 928
imp 5137 89
all 5138
imp 5139 89
+ 1325 267
= 5141 782
* 850 1
+ 5143 17
= 5144 782
imp 5145 204
imp 5142 5146
imp 5140 5147
all 5148
all 5149
= 654 1173
imp 5151 89
all 5152
imp 5153 89
+ 1445 112
= 5155 815
* 928 1
+ 5157 17
= 5158 815
imp 5159 204
imp 5156 5160
imp 5154 5161
all 5162
all 5163
all 5164
= 661 1316
= 664 1316
imp 5167 204
imp 5166 5168
imp 659 5169
all 5170
all 5171
all 5172
all 5173
spec 673 267 1061
spec 5174 127 5175
spec 5165 17 5176
spec 5150 112 5177
spec 5136 1 5178
spec 5123 5 5179
mp 5112 5180 1061
mp 665 5181 1061
mp 662 5182 1061
mp 108 5108 5183
= 2777 1142
imp 5185 89
all 5186
imp 5187 89
= 5098 604
= 5101 604
imp 5190 426
imp 5189 5191
imp 5188 5192
= 2929 850
imp 5194 89
all 5195
imp 5196 89
+ 1143 267
= 5198 611
+ 5130 127
= 5200 611
imp 5201 204
imp 5199 5202
imp 5197 5203
all 5204
= 2942 928
imp 5206 89
all 5207
imp 5208 89
+ 1325 604
= 5210 782
imp 5211 5146
imp 5209 5212
all 5213
all 5214
spec 5165 112 5176
spec 5215 17 5216
spec 5205 5 5217
spec 5193 1 5218
mp 659 5219 1061
mp 662 5220 1061
mp 665 5221 1061
mp 204 5184 5222
subst 4642 5 1 5223 4644
refl 1
law 5225
subst 5104 1 5 5224 5226
refl 5084
law 5228
subst 5103 5 1 5227 5229
= 1 5117
refl 664
law 5232
subst 5231 664 267 1061 5233
subst 2970 664 5084 5230 5234
subst 5099 267 5084 5235 1061
mp 5085 5097 5236
mp 5083 1061 5237
intro 5238
gen 5239
mp 5082 1061 5240
intro 5241
dne 5242
mp 37 1061 5243
intro 5244
gen 5245
mp 682 1061 5246
intro 5247
dne 5248
intro 5249
mp 690 1061 1061
intro 5251
intro 5252
mp 692 1061 5253
intro 5254
dne 5255
mp 690 5250 5256
intro 5257
mp 334 1061 1061
intro 5259
intro 5260
mp 692 1061 5261
intro 5262
dne 5263
mp 334 5258 5264
intro 5265
mp 693 5266 1061
intro 5267
mp 683 1061 1061
intro 5269
intro 5270
mp 685 1061 5271
intro 5272
dne 5273
mp 683 5268 5274
intro 5275
mp 678 1061 1061
intro 5277
intro 5278
mp 685 1061 5279
intro 5280
dne 5281
mp 678 5276 5282
intro 5283
mp 686 5284 1061
intro 5285
intro 5286
gen 5287
gen 5288
gen 5289
gen 5290
mp 699 5080 5291
intro 5292
s 5098
+ 5294 1
= 5295 5098
imp 5296 89
all 5297
imp 5298 89
spec 181 661 1061
+ 5117 1
= 5301 5098
imp 5302 89
all 5303
imp 5304 89
= 5295 5117
imp 5306 89
all 5307
imp 5308 89
* 1142 112
+ 5310 267
s 5311
+ 5312 1
* 1142 17
+ 5314 127
= 5313 5315
imp 5316 89
all 5317
imp 5318 89
+ 5315 1
= 5320 5
imp 5321 89
all 5322
imp 5323 89
= 5313 5
imp 5325 89
all 5326
imp 5327 89
imp 5324 5328
imp 5319 5329
* 850 127
+ 5331 604
s 5332
+ 5333 1
= 5334 17
imp 5335 89
all 5336
imp 5337 89
= 5334 5
imp 5339 89
all 5340
imp 5341 89
imp 108 5342
imp 5338 5343
all 5344
s 661
spec 125 5346 1061
spec 5345 664 5347
spec 5330 661 5348
+ 1405 655
+ 5350 1
= 5351 5117
imp 5352 89
all 5353
imp 5354 89
= 5295 5350
imp 5356 89
all 5357
imp 5358 89
+ 5310 1142
= 5313 5360
imp 5361 89
all 5362
imp 5363 89
+ 5360 1
= 5365 5
imp 5366 89
all 5367
imp 5368 89
imp 5369 5328
imp 5364 5370
+ 660 653
spec 5345 5372 5347
spec 5371 664 5373
+ 1405 653
+ 5375 1
= 5376 5350
imp 5377 89
all 5378
imp 5379 89
= 5295 5375
imp 5381 89
all 5382
imp 5383 89
+ 5310 655
= 5313 5385
imp 5386 89
all 5387
imp 5388 89
+ 5385 1
= 5390 5
imp 5391 89
all 5392
imp 5393 89
imp 5394 5328
imp 5389 5395
+ 660 254
spec 5345 5397 5347
spec 5396 5372 5398
= 5346 5397
= 5294 1
imp 5401 5328
spec 110 5346 1061
spec 5402 5397 5403
= 1 5375
addS 660 112
law 5406
refl 5397
law 5408
subst 5405 5397 5346 5407 5409
mp 5400 5404 5410
mp 5384 5399 5411
+ 1405 1
= 5413 1405
imp 5414 89
all 5415
imp 5416 89
+ 5310 1
= 5418 5310
imp 5419 89
all 5420
imp 5421 89
+ 5310 5
= 5390 5423
imp 5424 89
all 5425
imp 5426 89
imp 2785 5427
imp 5422 5428
+ 5331 1
= 5430 5331
imp 5431 89
all 5432
imp 5433 89
+ 5331 17
+ 5435 1
+ 5331 5
= 5436 5437
imp 5438 89
all 5439
imp 5440 89
imp 108 5441
imp 5434 5442
all 5443
* 928 267
+ 5445 1
= 5446 112
imp 5447 89
all 5448
imp 5449 89
+ 5445 17
+ 5451 1
= 5452 135
imp 5453 89
all 5454
imp 5455 89
imp 108 5456
imp 5450 5457
all 5458
all 5459
spec 144 660 1061
spec 5460 660 5461
spec 5444 254 5462
spec 5429 653 5463
spec 92 660 1061
mp 5417 5464 5465
mp 659 5466 1061
mp 5380 5412 5467
mp 5359 5374 5468
+ 898 1
= 5470 5117
imp 5471 89
all 5472
imp 5473 89
= 5351 898
imp 5475 89
all 5476
imp 5477 89
= 5365 5314
imp 5479 89
all 5480
imp 5481 89
+ 5314 1
= 5483 5
imp 5484 89
all 5485
imp 5486 89
imp 5487 5369
imp 5482 5488
+ 5331 850
+ 5490 1
= 5491 17
imp 5492 89
all 5493
imp 5494 89
= 5491 5
imp 5496 89
all 5497
imp 5498 89
imp 108 5499
imp 5495 5500
all 5501
spec 125 5372 1061
spec 5502 663 5503
spec 5489 664 5504
* 655 168
+ 5506 1
= 5507 898
imp 5508 89
all 5509
imp 5510 89
= 5351 5506
imp 5512 89
all 5513
imp 5514 89
* 1142 254
= 5365 5516
imp 5517 89
all 5518
imp 5519 89
+ 5516 1
= 5521 5
imp 5522 89
all 5523
imp 5524 89
imp 5525 5369
imp 5520 5526
* 653 6
spec 5502 5528 5503
spec 5527 663 5529
= 5372 5528
= 5350 1
imp 5532 5369
spec 110 5372 1061
spec 5533 5528 5534
= 1 5506
mulS 653 5
law 5537
refl 5528
law 5539
subst 5536 5528 5372 5538 5540
mp 5531 5535 5541
mp 5515 5530 5542
= 2777 655
imp 5544 89
all 5545
imp 5546 89
= 2929 1142
imp 5548 89
all 5549
imp 5550 89
= 5521 1143
imp 5552 89
all 5553
imp 5554 89
imp 4230 5555
imp 5551 5556
= 2942 850
imp 5558 89
all 5559
imp 5560 89
* 850 17
+ 5562 1
= 5563 1325
imp 5564 89
all 5565
imp 5566 89
imp 108 5567
imp 5561 5568
all 5569
+ 928 1
= 5571 112
imp 5572 89
all 5573
imp 5574 89
* 928 17
+ 5576 1
= 5577 148
imp 5578 89
all 5579
imp 5580 89
imp 108 5581
imp 5575 5582
all 5583
all 5584
spec 157 653 1061
spec 5585 653 5586
spec 5570 6 5587
spec 5557 1 5588
spec 92 653 1061
mp 5547 5589 5590
mp 186 5591 1061
mp 5511 5543 5592
mp 5478 5505 5593
= 664 664
spec 5472 17 1061
mp 5595 5596 5233
intro 5597
mp 5474 5594 5598
mp 5355 5469 5599
mp 5309 5349 5600
= 664 661
= 5117 1
imp 5603 5324
spec 110 664 1061
spec 5604 661 5605
= 1 5098
refl 661
law 5608
subst 5607 661 267 1061 5609
subst 5603 267 661 5610 1061
mp 5602 5606 5611
mp 5305 5601 5612
mp 5299 5300 5613
intro 5614
imp 204 89
spec 651 1 1061
spec 650 5 5617
mp 5616 5618 1061
mp 186 5615 5619
intro 5620
dne 5621
intro 5622
intro 5623
intro 5624
gen 5625
gen 5626
gen 5627
gen 5628
gen 5629
gen 5630
mp 674 5293 5631
intro 5632
imp 5104 89
spec 210 1 1061
spec 209 5 5635
imp 434 426
spec 206 5 1061
spec 5637 1 5638
mp 200 5639 1061
mp 204 5636 5640
imp 4608 121
spec 110 5 1061
spec 5642 1 5643
subst 5104 1 5 1061 5226
mp 104 5644 5645
mp 108 1061 5646
intro 5647
mp 5634 5641 5648
intro 5649
gen 5650
gen 5651
mp 652 5633 5652
intro 5653
+ 5 364
= 5655 127
spec 4466 364 1061
* 5 262
+ 17 5658
= 5659 1
= 25 42
spec 15 5 1061
spec 5661 364 5662
subst 5660 365 127 5055 5663
mp 5656 5657 5664
intro 5665
mp 4468 1061 5666
intro 5667
gen 5668
mp 368 5047 5669
intro 5670
dne 5671
intro 5672
gen 5673
gen 5674
gen 5675
gen 5676
mp 649 5654 5677
intro 5678
= 7 127
imp 5680 89
all 5681
imp 5682 89
* 3124 1
* 2579 17
s 5685
= 5684 5686
imp 5687 89
all 5688
imp 5689 89
imp 5683 5690
all 5691
imp 5692 89
all 5693
imp 204 475
imp 391 5695
all 5696
* 6 604
s 5698
* 5699 1
* 4003 17
s 5701
= 5700 5702
imp 5703 89
all 5704
imp 5705 89
imp 530 5706
all 5707
imp 5708 89
all 5709
imp 5710 89
imp 5697 5711
imp 467 5712
spec 547 17 1061
spec 5713 5 5714
mp 585 5715 1061
mp 592 5716 1061
+ 2584 112
= 5 5718
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 4922 5723
imp 5724 89
imp 791 3897
imp 775 5726
all 5727
all 5728
imp 5729 89
imp 5725 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
s 5049
* 261 267
+ 5737 17
* 5736 5738
+ 267 5739
= 5740 269
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 266 5745
imp 5746 89
* 4339 112
s 5748
* 4338 611
+ 5750 127
* 5749 5751
+ 611 5752
= 5753 613
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 610 5758
imp 5759 89
imp 620 5760
imp 603 5761
all 5762
all 5763
imp 5764 89
imp 5747 5765
imp 5766 89
s 355
* 349 127
+ 5769 5
* 5768 5770
+ 127 5771
spec 5733 5772 1061
= 25 261
imp 5774 89
all 5775
imp 5776 89
imp 121 4617
spec 175 5 1061
spec 5778 349 5779
= 128 261
imp 5781 89
all 5782
imp 5783 89
= 25 127
imp 5785 89
all 5786
imp 5787 89
= 113 267
imp 5789 89
all 5790
imp 5791 89
imp 3665 121
imp 5792 5793
= 128 17
imp 5795 89
all 5796
imp 5797 89
imp 108 727
imp 5798 5799
all 5800
spec 125 5 1061
spec 5801 112 5802
spec 5794 349 5803
mp 5788 5804 1061
+ 2129 1
= 5806 261
imp 5807 89
all 5808
imp 5809 89
= 128 2129
imp 5811 89
all 5812
imp 5813 89
= 3661 2152
imp 5815 89
all 5816
imp 5817 89
+ 2152 1
= 5819 5
imp 5820 89
all 5821
imp 5822 89
imp 5823 3665
imp 5818 5824
= 3673 17
imp 5826 89
all 5827
imp 5828 89
imp 108 3677
imp 5829 5830
all 5831
* 51 112
spec 125 112 1061
spec 5832 5833 5834
spec 5825 349 5835
= 112 5833
imp 4715 3665
spec 110 112 1061
spec 5838 5833 5839
= 1 2129
spec 56 112 1061
refl 5833
law 5843
subst 5841 5833 112 5842 5844
mp 5837 5840 5845
mp 5814 5836 5846
= 128 127
imp 5848 89
all 5849
imp 5850 89
= 216 254
imp 5852 89
all 5853
imp 5854 89
= 216 653
imp 5856 89
all 5857
imp 5858 89
= 5819 660
imp 5860 89
all 5861
imp 5862 89
imp 3665 5863
imp 5859 5864
= 216 655
imp 5866 89
all 5867
imp 5868 89
+ 1592 1
= 5870 898
imp 5871 89
all 5872
imp 5873 89
imp 108 5874
imp 5869 5875
all 5876
= 5870 148
imp 5878 89
all 5879
imp 5880 89
imp 108 5881
imp 585 5882
all 5883
all 5884
spec 157 51 1061
spec 5885 168 5886
spec 5877 112 5887
spec 5865 112 5888
spec 220 17 1061
mp 5855 5889 5890
spec 92 112 1061
mp 5851 5891 5892
mp 5810 5847 5893
mp 5784 5805 5894
mp 5777 5780 5895
mp 266 1061 5896
* 1 5770
+ 5898 127
* 5899 350
+ 5900 5
= 5772 5901
spec 5742 5899 1061
s 562
* 5904 5738
+ 267 5905
* 1 5738
+ 5907 267
* 5908 262
+ 5909 17
= 5906 5910
s 4923
* 2578 604
+ 5913 5
* 5912 5914
+ 604 5915
* 1 5914
+ 5917 604
* 5918 2579
+ 5919 5
= 5916 5920
all 5921
s 4942
* 4338 17
+ 5924 5
* 5923 5925
+ 17 5926
* 1 5925
+ 5928 17
* 5929 4339
+ 5930 5
= 5927 5931
all 5932
all 5933
spec 560 349 1061
spec 5934 127 5935
spec 5922 5 5936
spec 5911 1 5937
mp 5902 5903 5938
intro 5939
mp 5744 5897 5940
intro 5941
mp 5747 1061 5942
= 4989 5752
imp 5944 89
all 5945
imp 5946 89
* 2369 1
= 5948 5
imp 5949 89
all 5950
imp 5951 89
+ 782 5
= 5953 2375
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
imp 2373 5958
imp 5959 89
imp 5952 5960
imp 2382 5961
+ 5913 112
* 5686 5963
= 169 2388
imp 5965 89
all 5966
imp 5967 89
+ 2393 17
= 815 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 5968 5974
imp 5975 89
* 2388 1
= 5977 5
imp 5978 89
all 5979
imp 5980 89
+ 815 5
= 5982 5969
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5968 5987
imp 5988 89
imp 5981 5989
imp 5976 5990
all 5991
= 169 4040
imp 5993 89
all 5994
imp 5995 89
+ 4045 17
= 1316 5997
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
imp 5996 6002
imp 6003 89
* 4040 1
= 6005 5
imp 6006 89
all 6007
imp 6008 89
+ 1316 5
= 6010 5997
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
imp 5996 6015
imp 6016 89
imp 6009 6017
imp 6004 6018
all 6019
all 6020
= 1436 269
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
imp 266 6026
imp 6027 89
+ 1436 5
= 6029 269
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 266 6034
imp 6035 89
imp 566 6036
imp 6028 6037
all 6038
all 6039
all 6040
spec 580 604 1061
spec 6041 267 6042
spec 6021 5 6043
spec 5992 1 6044
spec 5962 5964 6045
mp 620 6046 1061
= 4989 5749
imp 6048 89
all 6049
imp 6050 89
* 1142 611
s 6052
* 6053 127
s 6054
= 5948 6055
imp 6056 89
all 6057
imp 6058 89
* 6055 5
= 5948 6060
imp 6061 89
all 6062
imp 6063 89
imp 6059 6064
= 5977 17
imp 6066 89
all 6067
imp 6068 89
= 5977 69
imp 6070 89
all 6071
imp 6072 89
imp 6069 6073
all 6074
spec 411 3124 1061
spec 6075 5686 6076
spec 6065 5963 6077
= 7 604
imp 6079 89
all 6080
imp 6081 89
* 6 611
s 6083
* 6084 1
= 6085 6055
imp 6086 89
all 6087
imp 6088 89
imp 6082 6089
spec 6090 5 1061
mp 603 6091 1061
mp 6051 6078 6092
mp 5947 6047 6093
intro 6094
intro 6095
gen 6096
gen 6097
mp 5764 5943 6098
intro 6099
mp 5767 5773 6100
intro 6101
mp 5735 1061 6102
intro 6103
gen 6104
mp 5694 5717 6105
intro 6106
dne 6107
intro 6108
intro 6109
intro 6110
gen 6111
gen 6112
gen 6113
gen 6114
mp 644 5679 6115
intro 6116
mp 266 1061 1061
intro 6118
intro 6119
mp 275 1061 6120
intro 6121
dne 6122
mp 266 1061 6123
mp 273 1061 1061
intro 6125
intro 6126
mp 275 1061 6127
intro 6128
dne 6129
+ 604 17
= 6131 5718
imp 6132 89
all 6133
imp 6134 89
= 4923 17
imp 6136 89
all 6137
+ 611 112
+ 4344 127
= 6139 6140
imp 6141 89
all 6142
imp 6143 89
* 8 2579
+ 6145 112
= 6131 6146
spec 6142 8 1061
* 18 4339
+ 6149 127
= 1951 6150
* 5 2579
+ 6152 112
= 1 611
refl 604
law 6155
subst 6154 604 6153 1061 6156
* 17 4339
+ 6158 127
+ 6159 1
= 6160 6150
* 4339 5
= 1 6162
refl 4923
law 6164
subst 6163 4923 17 1061 6165
subst 2891 17 4923 6166 2893
+ 6159 6162
= 6168 1
* 127 267
* 1 6170
* 1 267
* 5 6170
* 5 267
+ 6174 112
+ 6173 6175
+ 5 6176
+ 6172 6177
+ 6171 6178
+ 1 6179
= 1 6150
= 6150 1
+ 6173 6174
+ 5 6183
+ 6172 6184
+ 6171 6185
+ 1 6186
+ 6187 112
* 267 604
* 5 6189
* 5 604
* 17 6189
* 17 604
+ 6192 6193
+ 17 6194
+ 6191 6195
+ 6190 6196
+ 5 6197
+ 6198 127
= 6199 1
+ 6186 112
+ 1 6201
+ 6197 127
+ 5 6203
= 6204 8
= 6203 1
+ 6185 112
+ 6171 6207
+ 6196 127
+ 6190 6209
+ 6190 1
= 6210 6211
= 6209 1
+ 6184 112
+ 6172 6214
+ 6195 127
+ 6191 6216
+ 6191 1
= 6217 6218
= 6216 1
+ 6183 112
+ 5 6221
+ 6194 127
+ 17 6223
= 6224 25
+ 6194 1
+ 6193 1
+ 6192 6227
= 6226 6228
* 604 611
* 112 6230
+ 6231 5
+ 6232 1
+ 6231 8
= 6233 6234
all 6235
spec 23 6173 1061
spec 6236 6174 6237
spec 6229 112 6238
refl 6222
law 6240
subst 6225 6221 6176 6239 6241
+ 6195 1
+ 17 6226
= 6243 6244
+ 112 8
= 159 6246
all 6247
spec 23 5 1061
spec 6248 6183 6249
spec 6245 112 6250
subst 6220 6222 6177 6242 6251
refl 6215
law 6253
subst 6219 6214 6177 6252 6254
+ 6196 1
+ 6191 6243
= 6256 6257
* 17 611
+ 6259 5
+ 6260 1
+ 6259 8
= 6261 6262
all 6263
spec 23 6172 1061
spec 6264 6184 6265
spec 6258 112 6266
subst 6213 6215 6178 6255 6267
refl 6208
law 6269
subst 6212 6207 6178 6268 6270
+ 6197 1
+ 6190 6256
= 6272 6273
* 17 6230
+ 6275 5
+ 6276 1
+ 6275 8
= 6277 6278
all 6279
spec 23 6171 1061
spec 6280 6185 6281
spec 6274 112 6282
subst 6206 6208 6179 6271 6283
refl 6202
law 6285
subst 6205 6201 6179 6284 6286
+ 6198 1
+ 5 6272
= 6288 6289
spec 23 1 1061
spec 22 6186 6291
spec 6290 112 6292
subst 6200 6202 6180 6287 6293
= 6150 5086
= 6149 1
+ 6170 267
+ 51 6297
* 13 6298
+ 6189 604
+ 51 6300
* 2895 6301
= 6302 1
+ 6171 6172
+ 1 6304
+ 6305 6184
+ 6190 6191
+ 5 6307
+ 6308 6195
= 6309 1
+ 6304 6184
+ 1 6311
+ 6307 6195
+ 5 6313
= 6314 8
+ 6307 1
+ 6190 6218
= 6316 6317
spec 6280 6172 6281
spec 6318 6184 6319
refl 6312
law 6321
subst 6315 6311 6186 6320 6322
+ 6308 1
+ 5 6316
= 6324 6325
spec 22 6304 6291
spec 6326 6184 6327
subst 6310 6312 6187 6323 6328
* 1 6298
* 5 6298
+ 6330 6331
* 5 6301
* 17 6301
+ 6333 6334
= 6335 1
+ 6305 6331
+ 6308 6334
= 6338 6324
= 6334 1
* 5 51
* 5 6297
+ 6341 6342
* 17 51
* 17 6300
+ 6344 6345
= 6346 1
+ 5 6342
+ 17 6345
= 6349 25
+ 6189 1
* 17 6351
+ 6192 70
= 6352 6353
* 112 8
+ 148 400
= 6355 6356
all 6357
spec 74 5 1061
spec 6358 6170 6359
spec 6354 267 6360
refl 6348
law 6362
subst 6350 6342 6183 6361 6363
+ 1 6345
= 6346 6365
spec 53 5 1061
refl 6343
law 6368
subst 6366 6341 5 6367 6369
subst 6347 6348 6184 6364 6370
* 17 216
+ 6344 70
= 6372 6373
spec 6358 51 6359
spec 6374 6297 6375
subst 6340 6343 6184 6371 6376
refl 6337
law 6378
subst 6339 6331 6184 6377 6379
+ 1 6334
= 6335 6381
= 6333 1
* 1 6297
+ 52 6384
* 5 6300
+ 6341 6386
= 6387 1
+ 1 6384
+ 5 6386
= 6390 8
* 5 6351
+ 6190 59
= 6392 6393
spec 74 1 1061
spec 73 6170 6395
spec 6394 267 6396
refl 6389
law 6398
subst 6391 6384 6304 6397 6399
+ 1 6386
= 6387 6401
spec 53 1 1061
refl 6385
law 6404
subst 6402 52 1 6403 6405
subst 6388 6389 6305 6400 6406
* 5 216
+ 6341 59
= 6408 6409
spec 73 51 6395
spec 6410 6297 6411
subst 6383 6385 6305 6407 6412
refl 6332
law 6414
subst 6382 6330 6305 6413 6415
subst 6336 6337 6306 6380 6416
* 2895 1
+ 59 70
= 6418 6419
spec 80 1 1061
spec 79 5 6421
spec 6420 6298 6422
subst 6303 6332 6306 6417 6423
subst 6303 6306 6187 6329 6424
* 13 2579
* 2895 4339
= 6427 6418
= 4339 1
+ 6297 51
+ 6300 51
= 6431 1
+ 51 267
+ 6170 6433
+ 6189 216
+ 51 6351
= 6435 6436
+ 6230 8
+ 6230 1
+ 5 6439
= 6438 6440
all 6441
spec 34 6170 1061
spec 6442 51 6443
spec 6437 267 6444
+ 267 51
+ 6170 6446
+ 604 51
+ 6189 6448
= 6449 6351
+ 1 604
= 3673 6451
spec 15 267 1061
spec 6452 51 6453
refl 6447
law 6455
subst 6450 6446 6433 6454 6456
+ 6300 1
+ 6189 3673
= 6458 6459
+ 6230 5
+ 6461 1
= 6462 6438
all 6463
spec 23 6170 1061
spec 6464 267 6465
spec 6460 51 6466
subst 6432 6447 6434 6457 6467
subst 6432 6434 6298 6445 6468
s 6297
= 1 6431
+ 6297 0
s 6472
+ 6300 0
s 6474
= 6475 193
add0 6297
law 6477
refl 6473
law 6479
subst 6476 6472 6297 6478 6480
addS 6297 0
law 6482
subst 6432 6473 6470 6481 6483
refl 6430
law 6485
subst 6471 6430 6470 6484 6486
= 4339 193
= 4338 1
+ 51 127
* 6490 267
* 6433 604
= 6492 1
+ 267 6170
spec 6452 6170 6453
+ 2152 6170
* 51 604
+ 6497 6189
+ 1 6189
= 6498 6499
spec 56 267 1061
refl 6496
law 6502
subst 6500 2152 267 6501 6503
* 6433 1
* 267 1
+ 55 6506
= 6505 6507
+ 51 5
* 6509 1
+ 55 59
= 6510 6511
all 6512
spec 80 51 1061
spec 6513 127 6514
spec 6508 267 6515
subst 6493 6496 6494 6504 6516
subst 6493 6494 6297 6495 6517
* 1 604
= 4338 6519
= 655 1
+ 127 51
= 3661 5090
spec 15 127 1061
spec 6523 51 6524
= 1 6446
= 6446 1
+ 127 0
s 6528
+ 267 0
s 6530
= 6531 193
add0 127
law 6533
refl 6529
law 6535
subst 6532 6528 127 6534 6536
addS 127 0
law 6538
subst 6527 6529 653 6537 6539
refl 6522
law 6541
subst 6526 6522 653 6540 6542
subst 6521 6522 6490 6525 6543
refl 2578
law 6545
subst 6520 653 6490 6544 6546
subst 6489 6491 6297 6518 6547
refl 2579
law 6549
subst 6488 2578 6297 6548 6550
subst 6429 6470 6430 6487 6551
subst 6429 6430 6298 6469 6552
refl 6426
law 6554
subst 6428 2579 6298 6553 6555
= 6149 4344
spec 5661 1 5662
refl 6145
law 6559
subst 6557 8 13 6558 6560
subst 6296 6426 6299 6556 6561
subst 6296 6299 6187 6425 6562
refl 6146
law 6564
subst 6295 6145 6187 6563 6565
subst 6182 6188 6180 6294 6566
subst 6181 6146 6180 6567 6565
+ 6177 6305
+ 6193 127
+ 6192 6570
+ 17 6571
+ 6572 6308
= 6573 1
+ 6172 6176
+ 6171 6575
+ 1 6576
+ 5 6577
+ 6191 6571
+ 6190 6579
+ 5 6580
+ 17 6581
= 6582 1
+ 5 6576
+ 1 6584
+ 17 6580
+ 5 6586
= 6587 8
= 6586 1
+ 5 6575
+ 6171 6590
+ 17 6579
+ 6190 6592
= 6593 6211
+ 17 6218
+ 6191 25
= 6595 6596
+ 5 113
= 6246 6598
all 6599
spec 34 5 1061
spec 6600 6172 6601
spec 6597 6176 6602
refl 6591
law 6604
subst 6594 6590 6178 6603 6605
+ 17 6211
+ 6190 25
= 6607 6608
spec 6600 6171 6601
spec 6609 6575 6610
subst 6589 6591 6179 6606 6611
refl 6585
law 6613
subst 6588 6584 6179 6612 6614
spec 6600 1 6601
spec 32 6576 6616
subst 6583 6585 6180 6615 6617
+ 6176 6305
+ 5 6619
+ 6571 6308
+ 17 6621
= 6622 25
= 6621 1
+ 6172 6175
+ 6171 6625
+ 1 6626
+ 6173 6627
+ 6191 6570
+ 6190 6629
+ 5 6630
+ 6192 6631
= 6632 1
+ 6173 6626
+ 1 6634
+ 6192 6630
+ 5 6636
= 6637 8
= 6636 1
+ 6173 6625
+ 6171 6640
+ 6192 6629
+ 6190 6642
= 6643 6211
+ 6192 6218
+ 6192 1
+ 6191 6646
= 6645 6647
+ 6231 1
+ 5 6649
= 6234 6650
all 6651
spec 34 6173 1061
spec 6652 6172 6653
spec 6648 6175 6654
refl 6641
law 6656
subst 6644 6640 6575 6655 6657
+ 6192 6211
+ 6190 6646
= 6659 6660
spec 6652 6171 6653
spec 6661 6625 6662
subst 6639 6641 6576 6658 6663
refl 6635
law 6665
subst 6638 6634 6576 6664 6666
+ 6192 8
+ 5 6646
= 6668 6669
spec 6652 1 6653
spec 6670 6626 6671
subst 6633 6635 6577 6667 6672
+ 6175 6305
+ 6173 6674
+ 6570 6308
+ 6192 6676
= 6677 6646
= 6676 1
+ 6172 112
+ 6171 6680
+ 1 6681
+ 6174 6682
+ 6191 127
+ 6190 6684
+ 5 6685
+ 6193 6686
= 6687 1
+ 6174 6681
+ 1 6689
+ 6193 6685
+ 5 6691
= 6692 8
= 6691 1
+ 6174 6680
+ 6171 6695
+ 6193 6684
+ 6190 6697
= 6698 6211
+ 6193 6218
+ 6191 6227
= 6700 6701
* 112 611
+ 6703 8
+ 6703 1
+ 5 6705
= 6704 6706
all 6707
spec 34 6174 1061
spec 6708 6172 6709
spec 6702 112 6710
refl 6696
law 6712
subst 6699 6695 6625 6711 6713
+ 6193 6211
+ 6190 6227
= 6715 6716
spec 6708 6171 6709
spec 6717 6680 6718
subst 6694 6696 6626 6714 6719
refl 6690
law 6721
subst 6693 6689 6626 6720 6722
+ 6193 8
+ 5 6227
= 6724 6725
spec 6708 1 6709
spec 6726 6681 6727
subst 6688 6690 6627 6723 6728
+ 112 6305
+ 6174 6730
+ 127 6308
+ 6193 6732
= 6733 6227
= 6732 1
+ 112 6304
+ 1 6736
+ 127 6307
+ 5 6738
= 6739 8
= 6738 1
+ 112 6172
+ 6171 6742
+ 127 6191
+ 6190 6744
= 6745 6211
= 128 5086
spec 15 112 1061
spec 6747 6172 6748
refl 6743
law 6750
subst 6746 6742 6680 6749 6751
+ 127 6211
+ 6190 128
= 6753 6754
+ 267 8
+ 5 3661
= 6756 6757
all 6758
spec 34 112 1061
spec 6759 6171 6760
spec 6755 6172 6761
subst 6741 6743 6681 6752 6762
refl 6737
law 6764
subst 6740 6736 6681 6763 6765
+ 127 8
+ 5 128
= 6767 6768
spec 6759 1 6760
spec 6769 6304 6770
subst 6735 6737 6682 6766 6771
refl 6731
law 6773
subst 6734 6730 6682 6772 6774
+ 6570 1
+ 6193 128
= 6776 6777
+ 6703 5
+ 6779 1
= 6780 6704
all 6781
spec 23 6174 1061
spec 6782 112 6783
spec 6778 6305 6784
subst 6679 6731 6683 6775 6785
subst 6679 6683 6627 6729 6786
refl 6675
law 6788
subst 6678 6674 6627 6787 6789
+ 6571 1
+ 6192 6776
= 6791 6792
spec 6236 6175 6237
spec 6793 6305 6794
subst 6624 6675 6628 6790 6795
subst 6624 6628 6577 6673 6796
refl 6620
law 6798
subst 6623 6619 6577 6797 6799
+ 6572 1
+ 17 6791
= 6801 6802
spec 6248 6176 6249
spec 6803 6305 6804
subst 6574 6620 6578 6800 6805
subst 6574 6578 6180 6618 6806
+ 6177 4923
+ 6572 6162
= 6809 6801
= 6162 1
* 6298 1
* 6301 5
= 6813 1
* 6297 1
+ 55 6815
* 6300 5
+ 222 6817
= 6818 1
+ 1 6815
+ 5 6817
= 6821 8
= 6817 1
* 6170 1
+ 6824 6506
* 6189 5
* 604 5
+ 6826 6827
= 6828 1
+ 6171 6506
+ 6190 6827
= 6831 6211
* 604 1
= 6833 6519
spec 66 267 1061
spec 6834 1 6835
refl 6830
law 6837
subst 6832 6506 6172 6836 6838
+ 1 6827
= 6828 6840
= 6826 1
* 127 6172
* 267 6191
= 6844 1
* 1 127
* 6846 267
* 6174 1
* 5 6506
= 6848 6849
spec 86 1 1061
spec 85 127 6851
spec 6850 267 6852
* 127 1
* 6854 267
* 267 5
* 6856 604
= 6857 6519
= 6506 6172
spec 66 127 1061
spec 6859 1 6860
refl 6855
law 6862
subst 6858 6854 6846 6861 6863
= 1 6857
* 6856 1
* 267 59
= 6866 6867
* 6827 1
* 604 59
= 6869 6870
all 6871
spec 86 127 1061
spec 6872 1 6873
spec 6868 267 6874
subst 6865 6855 6843 6875 6863
subst 6845 6855 6847 6864 6876
subst 6845 6847 6171 6853 6877
* 127 6506
* 267 6827
= 6880 6506
refl 6879
law 6882
subst 6881 6506 6172 6836 6883
* 6189 1
* 267 6833
= 6885 6886
spec 6872 267 6873
spec 6887 1 6888
subst 6842 6879 6843 6884 6889
subst 6842 6843 6171 6878 6890
refl 6825
law 6892
subst 6841 6824 6171 6891 6893
subst 6829 6830 6304 6839 6894
* 6300 1
+ 6885 6833
= 6896 6897
* 6461 1
* 6230 1
+ 6900 59
= 6899 6901
all 6902
spec 80 6170 1061
spec 6903 267 6904
spec 6898 1 6905
subst 6823 6825 6304 6895 6906
refl 6820
law 6908
subst 6822 6815 6304 6907 6909
+ 1 6817
= 6818 6911
spec 56 1 1061
refl 6816
law 6914
subst 6912 55 1 6913 6915
subst 6819 6820 6305 6910 6916
* 6301 1
+ 55 6896
= 6918 6919
spec 6513 6297 6514
spec 6920 1 6921
subst 6814 6816 6305 6917 6922
= 6162 64
subst 6924 2579 6298 6553 6165
subst 6811 6812 6305 6923 6925
refl 6808
law 6927
subst 6810 4923 6305 6926 6928
+ 1 6162
= 6168 6930
= 6159 1
= 6159 5086
= 6158 1
= 6158 70
refl 6152
law 6936
subst 6935 2579 6298 6553 6937
subst 6934 6331 6184 6377 6938
refl 6153
law 6940
subst 6933 6152 6184 6939 6941
subst 6932 6214 6177 6252 6942
+ 6153 4923
refl 6944
law 6945
subst 6931 6153 6177 6943 6946
subst 6169 6808 6569 6929 6947
subst 6169 6569 6180 6807 6948
subst 6169 6180 6146 6568 6949
subst 6161 4923 17 6167 6950
subst 6151 6153 604 6157 6951
mp 6147 6148 6952
intro 6953
mp 6144 1061 6954
intro 6955
gen 6956
mp 6138 1061 6957
intro 6958
dne 6959
mp 6135 1061 6960
intro 6961
gen 6962
mp 272 6130 6963
intro 6964
dne 6965
mp 571 6124 6966
intro 6967
intro 6968
intro 6969
gen 6970
gen 6971
gen 6972
gen 6973
gen 6974
mp 581 6117 6975
intro 6976
* 127 112
+ 6978 17
* 758 6979
+ 112 6980
= 6981 1
* 5 112
* 1 6983
* 17 112
* 1 6985
* 112 112
* 17 6987
* 1 6988
+ 17 6985
+ 5 6990
+ 6989 6991
+ 6986 6992
+ 6984 6993
+ 64 6994
* 5 6979
+ 6996 112
* 6997 653
+ 6998 17
= 1 6999
= 6999 1
+ 6989 6990
+ 6986 7002
+ 6984 7003
+ 64 7004
+ 7005 5
* 5 17
* 17 127
* 5 7008
* 112 127
* 5 7010
* 127 127
* 112 7012
* 5 7013
+ 112 7010
+ 7014 7015
+ 7011 7016
+ 7009 7017
+ 7007 7018
+ 7019 17
= 7020 1
+ 7004 5
+ 64 7022
+ 7018 17
+ 7007 7024
+ 7007 1
= 7025 7026
= 7024 1
+ 7003 5
+ 6984 7029
+ 7017 17
+ 7009 7031
+ 7009 1
= 7032 7033
= 7031 1
+ 7002 5
+ 6986 7036
+ 7016 17
+ 7011 7038
+ 7011 1
= 7039 7040
= 7038 1
+ 6990 5
+ 6989 7043
+ 7015 17
+ 7014 7045
+ 7014 1
= 7046 7047
= 7045 1
+ 5 6985
+ 17 7050
+ 112 25
+ 17 113
= 7052 7053
all 6769
spec 34 17 1061
spec 7055 5 7056
spec 7054 6985 7057
+ 6985 5
+ 17 7059
+ 7010 17
+ 112 7061
= 7062 113
+ 7010 1
+ 1 7010
= 7064 7065
spec 15 6985 1061
spec 7066 5 7067
refl 7060
law 7069
subst 7063 7059 7050 7068 7070
+ 7015 1
+ 112 7064
= 7072 7073
+ 3743 1
= 7075 6767
all 7076
spec 23 17 1061
spec 7077 6985 7078
spec 7074 5 7079
subst 7049 7060 7051 7071 7080
subst 7049 7051 6991 7058 7081
refl 7044
law 7083
subst 7048 7043 6991 7082 7084
+ 7016 1
+ 7014 7072
= 7086 7087
* 267 267
* 127 7089
* 17 7090
+ 7091 5
+ 7092 1
+ 7091 8
= 7093 7094
all 7095
spec 23 6989 1061
spec 7096 6990 7097
spec 7088 5 7098
subst 7042 7044 6992 7085 7099
refl 7037
law 7101
subst 7041 7036 6992 7100 7102
+ 7017 1
+ 7011 7086
= 7104 7105
* 17 6170
+ 7107 5
+ 7108 1
+ 7107 8
= 7109 7110
all 7111
spec 23 6986 1061
spec 7112 7002 7113
spec 7106 5 7114
subst 7035 7037 6993 7103 7115
refl 7030
law 7117
subst 7034 7029 6993 7116 7118
+ 7018 1
+ 7009 7104
= 7120 7121
* 112 267
* 17 7123
+ 7124 5
+ 7125 1
+ 7124 8
= 7126 7127
all 7128
spec 23 6984 1061
spec 7129 7003 7130
spec 7122 5 7131
subst 7028 7030 6994 7119 7132
refl 7023
law 7134
subst 7027 7022 6994 7133 7135
+ 7019 1
+ 7007 7120
= 7137 7138
+ 7059 1
+ 6985 8
= 7140 7141
all 7142
spec 23 64 1061
spec 7143 7004 7144
spec 7139 5 7145
subst 7021 7023 6995 7136 7146
= 6999 42
= 6998 1
+ 6986 17
+ 64 7150
+ 51 112
* 7151 7152
+ 7011 112
+ 7007 7154
* 7155 6490
= 7156 1
+ 64 6984
+ 7158 7003
+ 7007 7009
+ 7160 1
+ 7007 7033
= 7161 7162
spec 7143 6984 7144
spec 7163 7003 7164
* 64 7152
* 7150 7152
+ 7166 7167
* 7007 6490
* 7154 6490
+ 7169 7170
= 7171 1
+ 7158 7167
+ 7160 7170
= 7174 7161
= 7170 1
+ 6986 6989
+ 7177 6990
+ 7011 7014
+ 7179 1
+ 7011 7047
= 7180 7181
spec 7112 6989 7113
spec 7182 6990 7183
* 6986 7152
* 17 7152
+ 7185 7186
* 7011 6490
* 112 6490
+ 7188 7189
= 7190 1
+ 7177 7186
+ 7179 7189
= 7193 7180
= 7189 1
+ 6344 6985
* 112 51
+ 7197 7010
= 7198 7065
spec 53 17 1061
refl 7196
law 7201
subst 7199 6344 17 7200 7202
* 112 216
+ 7197 400
= 7204 7205
* 127 8
* 127 5
+ 7208 6854
= 7207 7209
all 7210
spec 74 17 1061
spec 7211 51 7212
spec 7206 112 7213
subst 7195 7196 6990 7203 7214
refl 7192
law 7216
subst 7194 7186 6990 7215 7217
+ 1 7189
= 7190 7219
= 7188 1
* 6986 51
* 6986 112
+ 7222 7223
* 7011 51
* 7011 127
+ 7225 7226
= 7227 1
+ 6986 7223
+ 7011 7226
= 7230 7040
= 7226 1
* 6985 112
* 1 7233
* 7010 127
* 5 7235
= 7236 59
* 7010 1
* 112 6854
= 7238 7239
* 7208 1
* 127 59
= 7241 7242
all 7243
spec 86 17 1061
spec 7244 112 7245
spec 7240 112 7246
refl 7234
law 7248
subst 7237 7233 6988 7247 7249
* 7011 1
* 5 7238
= 7251 7252
spec 85 6985 6851
spec 7253 112 7254
subst 7232 7234 6989 7250 7255
refl 7229
law 7257
subst 7231 7223 6989 7256 7258
+ 1 7226
= 7227 7260
spec 53 6986 1061
refl 7224
law 7263
subst 7261 7222 6986 7262 7264
subst 7228 7229 7177 7259 7265
* 7011 216
+ 7225 7251
= 7267 7268
* 7107 8
* 7107 5
* 7107 1
+ 7271 7272
= 7270 7273
all 7274
spec 74 6986 1061
spec 7275 51 7276
spec 7269 112 7277
subst 7221 7224 7177 7266 7278
refl 7187
law 7280
subst 7220 7185 7177 7279 7281
subst 7191 7192 7178 7218 7282
* 7154 1
+ 7251 400
= 7284 7285
* 7108 1
+ 7272 59
= 7287 7288
all 7289
spec 80 6986 1061
spec 7290 17 7291
spec 7286 7152 7292
subst 7176 7187 7178 7283 7293
subst 7176 7178 7003 7184 7294
refl 7173
law 7296
subst 7175 7167 7003 7295 7297
+ 1 7170
= 7171 7299
= 7169 1
* 64 51
* 64 112
+ 7302 7303
* 7007 51
* 7007 127
+ 7305 7306
= 7307 1
+ 64 7303
+ 7007 7306
= 7310 7026
* 7007 1
* 5 70
= 7312 7313
spec 85 5 6851
spec 7314 112 7315
refl 7309
law 7317
subst 7311 7303 6984 7316 7318
+ 1 7306
= 7307 7320
spec 53 64 1061
refl 7304
law 7323
subst 7321 7302 64 7322 7324
subst 7308 7309 7158 7319 7325
* 7007 216
+ 7305 7312
= 7327 7328
* 6985 8
* 6985 5
* 6985 1
+ 7331 7332
= 7330 7333
all 7334
spec 74 64 1061
spec 7335 51 7336
spec 7329 112 7337
subst 7301 7304 7158 7326 7338
refl 7168
law 7340
subst 7300 7166 7158 7339 7341
subst 7172 7173 7159 7298 7342
* 7155 1
+ 7312 7284
= 7344 7345
* 7059 1
+ 7332 59
= 7347 7348
all 7349
spec 80 64 1061
spec 7350 7150 7351
spec 7346 7152 7352
subst 7157 7168 7159 7343 7353
subst 7157 7159 7005 7165 7354
* 7151 254
* 7155 653
= 7357 7344
= 653 1
+ 112 51
spec 6747 51 6748
= 1 6522
= 6522 1
+ 112 0
s 7364
= 6529 193
add0 112
law 7367
refl 7365
law 7369
subst 7366 7364 112 7368 7370
addS 112 0
law 7372
subst 7363 7365 254 7371 7373
refl 7360
law 7375
subst 7362 7360 254 7374 7376
subst 7359 7360 7152 7361 7377
refl 7356
law 7379
subst 7358 254 7152 7378 7380
* 1 653
= 6998 7382
= 6997 1
+ 64 6986
+ 7385 17
+ 7007 7011
+ 7387 1
+ 7007 7040
= 7388 7389
spec 7143 6986 7144
spec 7390 17 7391
= 6997 1951
= 6996 1
* 1 7050
* 5 25
+ 7007 59
= 7396 7397
spec 73 5 6395
spec 7398 6985 7399
= 6996 59
= 6979 1
= 6979 42
= 6854 6846
spec 66 112 1061
spec 7404 17 7405
refl 550
law 7407
subst 7403 456 6985 7406 7408
subst 7402 7059 7050 7068 7409
refl 553
law 7411
subst 7401 550 7050 7410 7412
subst 7394 7395 7385 7400 7413
refl 554
law 7415
subst 7393 553 7385 7414 7416
subst 7384 7386 7151 7392 7417
refl 555
law 7419
subst 7383 554 7151 7418 7420
subst 7149 7356 7153 7381 7421
subst 7149 7153 7005 7355 7422
refl 556
law 7424
subst 7148 555 7005 7423 7425
subst 7001 7006 6995 7147 7426
subst 7000 556 6995 7427 7425
+ 6989 7050
+ 6986 7429
+ 6984 7430
+ 64 7431
+ 17 7432
+ 17 7010
+ 7014 7434
+ 7011 7435
+ 7009 7436
+ 7007 7437
+ 112 7438
= 7439 1
+ 17 7431
+ 64 7441
+ 112 7437
+ 7007 7443
= 7444 7026
= 7443 1
+ 17 7430
+ 6984 7447
+ 112 7436
+ 7009 7449
= 7450 7033
= 7449 1
+ 17 7429
+ 6986 7453
+ 112 7435
+ 7011 7455
= 7456 7040
= 7455 1
+ 6989 7051
+ 112 7434
+ 7014 7460
= 7461 7047
refl 7459
law 7463
subst 7462 7051 6991 7058 7464
+ 112 7047
+ 7014 113
= 7466 7467
spec 7055 6989 7056
spec 7468 7050 7469
subst 7458 7459 6992 7465 7470
refl 7454
law 7472
subst 7457 7453 6992 7471 7473
+ 112 7040
+ 7011 113
= 7475 7476
spec 7055 6986 7056
spec 7477 7429 7478
subst 7452 7454 6993 7474 7479
refl 7448
law 7481
subst 7451 7447 6993 7480 7482
+ 112 7033
+ 7009 113
= 7484 7485
spec 7055 6984 7056
spec 7486 7430 7487
subst 7446 7448 6994 7483 7488
refl 7442
law 7490
subst 7445 7441 6994 7489 7491
+ 112 7026
+ 7007 113
= 7493 7494
spec 7055 64 7056
spec 7495 7431 7496
subst 7440 7442 6995 7492 7497
= 6981 113
= 6980 1
* 1 112
+ 1 7501
+ 51 7502
* 7503 7050
* 5 127
+ 5 7505
+ 51 7506
* 7507 7434
= 7508 1
+ 6984 7177
+ 64 7510
+ 7050 7511
+ 7009 7179
+ 7007 7513
+ 7434 7514
= 7515 1
+ 6989 6985
+ 6986 7517
+ 6984 7518
+ 64 7519
+ 5 7520
+ 7014 7010
+ 7011 7522
+ 7009 7523
+ 7007 7524
+ 17 7525
= 7526 1
+ 5 7519
+ 64 7528
+ 17 7524
+ 7007 7530
= 7531 7026
= 7530 1
+ 5 7518
+ 6984 7534
+ 17 7523
+ 7009 7536
= 7537 7033
= 7536 1
+ 5 7517
+ 6986 7540
+ 17 7522
+ 7011 7542
= 7543 7040
+ 17 7047
+ 7014 25
= 7545 7546
spec 6600 6989 6601
spec 7547 6985 7548
refl 7541
law 7550
subst 7544 7540 7429 7549 7551
+ 17 7040
+ 7011 25
= 7553 7554
spec 6600 6986 6601
spec 7555 7517 7556
subst 7539 7541 7430 7552 7557
refl 7535
law 7559
subst 7538 7534 7430 7558 7560
+ 17 7033
+ 7009 25
= 7562 7563
spec 6600 6984 6601
spec 7564 7518 7565
subst 7533 7535 7431 7561 7566
refl 7529
law 7568
subst 7532 7528 7431 7567 7569
+ 17 7026
+ 7007 25
= 7571 7572
spec 6600 64 6601
spec 7573 7519 7574
subst 7527 7529 7432 7570 7575
+ 6985 7511
+ 5 7577
+ 7010 7514
+ 17 7579
= 7580 25
= 7579 1
+ 6985 7510
+ 64 7583
+ 7010 7513
+ 7007 7585
= 7586 7026
= 7585 1
+ 6985 7177
+ 6984 7589
+ 7010 7179
+ 7009 7591
= 7592 7033
= 7591 1
+ 6985 6989
+ 6986 7595
+ 7010 7014
+ 7011 7597
= 7598 7040
spec 7066 6989 7067
refl 7596
law 7601
subst 7599 7595 7517 7600 7602
+ 7010 7040
+ 7011 7064
= 7604 7605
+ 6170 8
+ 6170 1
+ 5 7608
= 7607 7609
all 7610
spec 34 6985 1061
spec 7611 6986 7612
spec 7606 6989 7613
subst 7594 7596 7518 7603 7614
refl 7590
law 7616
subst 7593 7589 7518 7615 7617
+ 7010 7033
+ 7009 7064
= 7619 7620
spec 7611 6984 7612
spec 7621 7177 7622
subst 7588 7590 7519 7618 7623
refl 7584
law 7625
subst 7587 7583 7519 7624 7626
+ 7010 7026
+ 7007 7064
= 7628 7629
spec 7611 64 7612
spec 7630 7510 7631
subst 7582 7584 7520 7627 7632
refl 7578
law 7634
subst 7581 7577 7520 7633 7635
+ 7434 1
+ 17 7064
= 7637 7638
spec 6248 6985 6249
spec 7639 7511 7640
subst 7516 7578 7521 7636 7641
subst 7516 7521 7432 7576 7642
* 51 7050
* 7502 7050
+ 7644 7645
* 51 7434
* 7506 7434
+ 7647 7648
= 7649 1
+ 7050 7645
+ 7434 7648
= 7652 7637
= 7648 1
+ 6984 6989
+ 7385 7655
+ 7009 7014
+ 7387 7657
= 7658 1
+ 6986 7655
+ 64 7660
+ 7011 7657
+ 7007 7662
= 7663 7026
+ 7011 7033
+ 7009 7040
= 7665 7666
+ 7107 1
+ 5 7668
= 7110 7669
all 7670
spec 34 6986 1061
spec 7671 6984 7672
spec 7667 6989 7673
refl 7661
law 7675
subst 7664 7660 7510 7674 7676
spec 7390 7655 7391
subst 7659 7661 7511 7677 7678
* 7501 7050
+ 7395 7680
* 5 7434
* 7505 7434
+ 7682 7683
= 7684 1
+ 7385 7680
+ 7387 7683
= 7687 7388
= 7683 1
* 7501 5
* 7501 6985
+ 7690 7691
* 7505 17
* 7505 7010
+ 7693 7694
= 7695 1
+ 6984 7691
+ 7009 7694
= 7698 7033
= 7694 1
* 112 6985
* 1 7701
* 127 7010
* 5 7703
= 7704 59
= 7703 1
* 456 112
* 6978 127
= 7708 6846
refl 7707
law 7710
subst 7709 456 6985 7406 7711
= 1 7708
* 6978 1
* 127 400
= 7714 7715
all 6868
spec 86 112 1061
spec 7717 17 7718
spec 7716 112 7719
subst 7713 7707 7701 7720 7711
subst 7706 7707 7233 7712 7721
subst 7706 7233 6988 7247 7722
refl 7702
law 7724
subst 7705 7701 6988 7723 7725
* 7505 1
* 5 6854
= 7727 7728
spec 85 112 6851
spec 7729 6985 7730
subst 7700 7702 6989 7726 7731
refl 7697
law 7733
subst 7699 7691 6989 7732 7734
+ 1 7694
= 7695 7736
= 7693 1
* 1 148
* 5 146
= 7740 59
spec 7404 5 7405
refl 7739
law 7743
subst 7741 148 6983 7742 7744
spec 7729 5 7730
subst 7738 7739 6984 7745 7746
refl 7692
law 7748
subst 7737 7690 6984 7747 7749
subst 7696 7697 7655 7735 7750
* 7505 25
+ 7693 7727
= 7752 7753
* 17 267
* 7755 8
* 7755 5
* 7755 1
+ 7757 7758
= 7756 7759
all 7760
spec 74 7501 1061
spec 7761 5 7762
spec 7754 6985 7763
subst 7689 7692 7655 7751 7764
refl 7686
law 7766
subst 7688 7680 7655 7765 7767
+ 1 7683
= 7684 7769
refl 7681
law 7771
subst 7770 7395 7385 7400 7772
subst 7685 7686 7656 7768 7773
* 7506 1
+ 59 7727
= 7775 7776
spec 79 7501 6421
spec 7777 7050 7778
subst 7654 7681 7656 7774 7779
subst 7654 7656 7511 7679 7780
refl 7651
law 7782
subst 7653 7645 7511 7781 7783
+ 1 7648
= 7649 7785
= 7647 1
* 51 6985
+ 222 7788
* 51 7010
+ 1592 7790
= 7791 1
+ 5 7788
+ 17 7790
= 7794 25
spec 56 6985 1061
refl 7793
law 7797
subst 7795 7788 6985 7796 7798
+ 1 7790
= 7791 7800
spec 56 5 1061
refl 7789
law 7803
subst 7801 222 5 7802 7804
subst 7792 7793 7050 7799 7805
* 51 25
+ 1592 55
= 7807 7808
* 51 8
+ 222 55
= 7810 7811
all 7812
spec 74 51 1061
spec 7813 5 7814
spec 7809 6985 7815
subst 7787 7789 7050 7806 7816
refl 7646
law 7818
subst 7786 7644 7050 7817 7819
subst 7650 7651 7512 7784 7820
* 7507 1
+ 55 7775
= 7822 7823
spec 6513 7502 6514
spec 7824 7050 7825
subst 7509 7646 7512 7821 7826
subst 7509 7512 7432 7643 7827
* 7503 550
* 7507 6979
= 7830 7822
refl 7829
law 7832
subst 7831 550 7050 7410 7833
* 1 6979
= 6980 7835
= 758 1
+ 7502 51
+ 7506 51
= 7839 1
+ 51 7501
+ 1 7841
+ 5 216
+ 51 8
= 7843 7844
spec 34 1 1061
spec 33 51 7846
spec 7845 7501 7847
+ 7501 51
+ 1 7849
+ 7505 51
+ 5 7851
= 7852 8
+ 7505 1
+ 1 7505
= 7854 7855
spec 15 7501 1061
spec 7856 51 7857
refl 7850
law 7859
subst 7853 7849 7841 7858 7860
+ 7506 1
+ 5 7854
= 7862 7863
spec 22 7501 6291
spec 7864 51 7865
subst 7840 7850 7842 7861 7866
subst 7840 7842 7503 7848 7867
s 7502
= 1 7839
+ 7502 0
s 7871
+ 7506 0
s 7873
= 7874 193
add0 7502
law 7876
refl 7872
law 7878
subst 7875 7871 7502 7877 7879
addS 7502 0
law 7881
subst 7840 7872 7869 7880 7882
refl 7838
law 7884
subst 7870 7838 7869 7883 7885
= 758 193
= 660 1
* 7152 1
* 6490 5
= 7890 1
+ 55 400
+ 222 7208
= 7893 1
+ 1 400
+ 5 7208
= 7896 8
spec 7404 1 7405
refl 7895
law 7899
subst 7897 400 7501 7898 7900
+ 1 7208
= 7893 7902
refl 7892
law 7904
subst 7903 55 1 6913 7905
subst 7894 7895 7502 7901 7906
* 6490 1
+ 55 6854
= 7908 7909
spec 6513 112 6514
spec 7910 1 7911
subst 7891 7892 7502 7907 7912
= 660 64
refl 335
law 7915
subst 7914 254 7152 7378 7916
subst 7888 7889 7502 7913 7917
refl 549
law 7919
subst 7887 335 7502 7918 7920
subst 7837 7869 7838 7886 7921
subst 7837 7838 7503 7868 7922
refl 551
law 7924
subst 7836 549 7503 7923 7925
subst 7500 7829 7504 7834 7926
subst 7500 7504 7432 7828 7927
refl 552
law 7929
subst 7499 551 7432 7928 7930
subst 6982 7433 6995 7498 7931
subst 6982 6995 556 7428 7932
gen 7933
gen 7934
gen 7935
gen 7936
mp 561 6977 7937
intro 7938
imp 530 5690
all 7940
imp 7941 89
all 7942
imp 7943 89
imp 204 7944
all 7945
spec 7945 1 1061
spec 92 1 1061
mp 92 7947 7948
intro 7949
imp 334 5690
all 7951
imp 7952 89
all 7953
imp 7954 89
imp 486 7955
imp 7945 7956
all 7957
= 7 0
imp 7959 89
all 7960
imp 7961 89
imp 7962 539
all 7963
imp 7964 89
all 7965
imp 7966 89
imp 97 7967
ind 7945
* 6 112
s 7970
* 7971 1
* 350 0
s 7973
= 7972 7974
imp 7975 89
all 7976
imp 7977 89
imp 7962 7978
all 7979
spec 7965 0 1061
spec 181 1 1061
imp 97 186
imp 4190 7983
= 757 17
imp 7985 89
all 7986
imp 7987 89
imp 108 4230
imp 7988 7989
all 7990
spec 125 193 1061
spec 7991 0 7992
spec 7984 1 7993
mp 7962 7994 1061
spec 97 1 1061
mp 97 7995 7996
mp 180 7982 7997
intro 7998
dne 7999
intro 8000
gen 8001
mp 7980 7981 8002
intro 8003
intro 8004
mp 7968 7969 8005
spec 4882 5 4883
mp 102 8007 4885
mp 486 8008 1061
mp 204 1061 8009
= 7 653
imp 8011 89
all 8012
imp 8013 89
* 4339 17
s 8015
= 5700 8016
imp 8017 89
all 8018
imp 8019 89
imp 8014 8020
all 8021
imp 8022 89
all 8023
imp 8024 89
* 491 5
= 8026 5912
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
all 8031
= 113 112
imp 8033 89
all 8034
imp 8035 89
* 606 5
= 8037 5923
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 5683 8044
imp 5851 8045
imp 4337 8046
imp 4330 8047
imp 3835 4387
imp 391 8049
all 8050
* 777 5
s 5948
= 8052 8053
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 486 8060
imp 4468 8061
imp 8051 8062
imp 4383 8063
all 8064
= 216 611
imp 8066 89
all 8067
imp 8068 89
= 59 782
imp 8070 89
all 8071
imp 8072 89
imp 471 8073
imp 391 8074
all 8075
* 810 5
* 1796 1
s 8078
= 8077 8079
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
imp 486 8086
imp 482 8087
imp 8076 8088
imp 8069 8089
all 8090
all 8091
spec 507 112 1061
spec 8092 17 8093
spec 8065 17 8094
spec 8048 5 8095
mp 467 8096 1061
mp 478 8097 1061
spec 92 17 1061
mp 8036 8098 8099
mp 832 8100 1061
= 7 655
imp 8102 89
all 8103
imp 8104 89
* 6053 17
s 8106
= 6085 8107
imp 8108 89
all 8109
imp 8110 89
imp 8105 8111
all 8112
imp 8113 89
all 8114
imp 8115 89
= 7 1142
imp 8117 89
all 8118
imp 8119 89
* 4628 1
* 4662 17
s 8122
= 8121 8123
imp 8124 89
all 8125
imp 8126 89
imp 8120 8127
all 8128
imp 8129 89
all 8130
imp 8131 89
* 127 8107
+ 8133 17
* 6053 8134
s 8135
= 6085 8136
imp 8137 89
all 8138
imp 8139 89
imp 8105 8140
all 8141
* 17 5912
+ 8143 1
spec 8130 8144 1061
* 810 1
= 8146 5
imp 8147 89
all 8148
imp 8149 89
s 6162
* 5749 8151
* 112 8151
+ 8153 5
* 4339 8154
s 8155
= 1 8136
* 6053 1
s 8158
* 127 8159
+ 8160 1
* 6053 8161
s 8162
* 6055 8159
= 8163 8164
* 4662 1
s 8166
* 5 8167
+ 8168 1
* 4662 8169
s 8170
* 4662 5
s 8172
* 8173 8167
= 8171 8174
all 8175
spec 518 4339 1061
spec 8176 112 8177
spec 8165 5 8178
refl 8156
law 8180
subst 8157 8156 8152 8179 8181
= 1 127
imp 8183 89
* 6055 8107
= 6085 8185
imp 8186 89
all 8187
imp 8188 89
* 4662 267
s 8190
= 8146 8191
imp 8192 89
all 8193
imp 8194 89
* 8191 5
= 8146 8196
imp 8197 89
all 8198
imp 8199 89
imp 8195 8200
= 6005 17
imp 8202 89
all 8203
imp 8204 89
= 6005 69
imp 8206 89
all 8207
imp 8208 89
imp 8205 8209
all 8210
* 193 604
s 8212
spec 411 8213 1061
spec 8211 5749 8214
spec 8201 8151 8215
= 7 267
imp 8217 89
all 8218
imp 8219 89
= 8121 8191
imp 8221 89
all 8222
imp 8223 89
imp 6082 8224
spec 8225 1 1061
spec 209 127 5635
spec 414 1 1061
spec 413 127 8228
mp 8105 8229 1061
mp 3669 8227 8230
mp 8184 8231 1061
mp 8220 8226 8232
mp 6089 8216 8233
mp 8189 1061 8234
intro 8235
* 4662 112
s 8237
* 8191 8238
= 8121 8239
imp 8240 89
all 8241
imp 8242 89
subst 5104 1 127 1061 5226
* 1142 782
s 8245
* 8246 1
= 8247 5
imp 8248 89
all 8249
imp 8250 89
* 8151 5749
= 1 8185
* 6055 1
* 1 6055
= 8254 8255
spec 66 5749 1061
spec 8256 8151 8257
refl 8152
law 8259
subst 8253 8152 8252 8258 8260
* 1743 1
= 8262 8107
imp 8263 89
all 8264
imp 8265 89
= 8247 8238
imp 8267 89
all 8268
imp 8269 89
* 8238 5
= 8247 8271
imp 8272 89
all 8273
imp 8274 89
imp 8270 8275
* 850 815
s 8277
* 8278 1
= 8279 17
imp 8280 89
all 8281
imp 8282 89
= 8279 69
imp 8284 89
all 8285
imp 8286 89
imp 8283 8287
all 8288
spec 411 1688 1061
spec 8289 8151 8290
spec 8276 5749 8291
* 1688 17
= 8293 8151
spec 8264 17 1061
mp 8294 8295 1061
intro 8296
mp 8266 8292 8297
subst 8251 8252 8152 8261 8298
subst 8243 127 1 8244 8299
mp 8189 1061 8300
intro 8301
mp 8184 8236 8302
intro 8303
dne 8304
subst 8150 8152 8156 8182 8305
intro 8306
gen 8307
mp 8142 8145 8308
intro 8309
mp 8132 1061 8310
intro 8311
gen 8312
mp 8029 1061 8313
intro 8314
dne 8315
mp 8116 1061 8316
intro 8317
gen 8318
mp 8032 8101 8319
intro 8320
dne 8321
mp 8025 1061 8322
intro 8323
gen 8324
mp 7943 8010 8325
intro 8326
dne 8327
intro 8328
intro 8329
gen 8330
mp 7958 8006 8331
mp 7946 7950 8332
intro 8333
intro 8334
gen 8335
gen 8336
mp 548 7939 8337
intro 8338
s 148
* 17 8340
+ 8341 5
* 112 8342
s 8343
= 8344 1
* 17 17
* 5 8346
* 1 8347
* 1 17
+ 8349 7007
+ 8348 8350
+ 51 8351
s 456
* 8353 8340
= 1 8354
= 8354 1
+ 51 7007
+ 51 8349
* 8357 8358
+ 51 6985
+ 51 6983
* 8360 8361
= 8362 1
+ 8348 7007
+ 8358 8364
* 5 6988
+ 8366 6985
+ 8361 8367
= 8368 1
+ 8349 8364
+ 51 8370
+ 6983 8367
+ 51 8372
= 8373 216
+ 8366 1
+ 6983 8375
+ 6983 1
+ 8366 8377
= 8376 8378
+ 7008 8
+ 7008 1
+ 5 8381
= 8380 8382
all 8383
spec 34 8349 1061
spec 8384 8348 8385
spec 8379 7007 8386
refl 8371
law 8388
subst 8374 8370 8351 8387 8389
+ 8361 1
+ 51 8377
= 8391 8392
+ 6509 1
= 8394 7844
all 8395
spec 23 51 1061
spec 8396 8349 8397
spec 8393 8364 8398
subst 8369 8371 8352 8390 8399
* 51 8358
* 7007 8358
+ 8401 8402
* 51 8361
* 6985 8361
+ 8404 8405
= 8406 1
+ 8358 8402
+ 8361 8405
= 8409 8391
= 8405 1
+ 7007 8348
+ 6985 1
+ 1 6985
= 8413 8414
spec 15 7007 1061
spec 8415 8348 8416
* 7007 8349
+ 7305 8418
* 6985 51
* 6985 6983
+ 8420 8421
= 8422 1
+ 7007 8418
+ 6985 8421
= 8425 8413
= 8421 1
* 1 8346
* 5 8428
* 5 6987
* 17 8430
= 8431 1
* 64 8346
spec 7314 8346 7315
* 59 8346
* 69 6987
* 1 6987
= 8436 8437
= 70 8349
spec 66 5 1061
spec 8439 1 8440
refl 8435
law 8442
subst 8438 59 64 8441 8443
= 1 8436
* 148 1
* 112 59
= 8446 8447
all 8448
spec 86 5 1061
spec 8449 1 8450
spec 84 8346 8451
subst 8445 8435 8429 8452 8443
subst 8432 8435 8433 8444 8453
subst 8432 8433 8348 8434 8454
* 17 8349
* 5 8456
* 112 6983
* 17 8458
= 8459 70
= 8458 1
* 8349 17
* 6983 1
* 5 400
= 8463 8464
spec 85 17 6851
spec 8465 17 8466
* 70 17
* 148 112
= 8469 7501
= 400 7501
spec 66 17 1061
spec 8471 1 8472
refl 8468
law 8474
subst 8470 70 8349 8473 8475
= 1 8469
spec 7244 1 7245
spec 8448 17 8478
subst 8477 8468 8456 8479 8475
subst 8461 8468 8462 8476 8480
subst 8461 8462 8428 8467 8481
refl 8457
law 8483
subst 8460 8456 8428 8482 8484
* 17 400
= 7332 8486
spec 8449 17 8450
spec 8487 8349 8488
subst 8427 8457 8429 8485 8489
subst 8427 8429 8348 8455 8490
refl 8424
law 8492
subst 8426 8418 8348 8491 8493
+ 1 8421
= 8422 8495
spec 53 7007 1061
refl 8419
law 8498
subst 8496 7305 7007 8497 8499
subst 8423 8424 8412 8494 8500
* 6985 216
+ 8420 7332
= 8502 8503
* 7010 8
* 7010 5
+ 8506 7238
= 8505 8507
all 8508
spec 74 7007 1061
spec 8509 51 8510
spec 8504 8349 8511
subst 8411 8419 8412 8501 8512
subst 8411 8412 8364 8417 8513
refl 8408
law 8515
subst 8410 8402 8364 8514 8516
+ 1 8405
= 8406 8518
= 8404 1
* 51 51
* 51 8349
+ 8521 8522
* 51 6983
+ 8521 8524
= 8525 1
+ 51 8522
+ 51 8524
= 8528 216
spec 56 8349 1061
refl 8527
law 8531
subst 8529 8522 8349 8530 8532
+ 1 8524
= 8525 8534
spec 56 51 1061
refl 8523
law 8537
subst 8535 8521 51 8536 8538
subst 8526 8527 8358 8533 8539
* 51 216
+ 8521 55
= 8541 8542
spec 7813 51 7814
spec 8543 8349 8544
subst 8520 8523 8358 8540 8545
refl 8403
law 8547
subst 8519 8401 8358 8546 8548
subst 8407 8408 8365 8517 8549
* 8360 1
+ 55 7332
= 8551 8552
spec 6513 7007 6514
spec 8553 8358 8554
subst 8363 8403 8365 8550 8555
subst 8363 8365 8352 8400 8556
* 8357 509
* 8360 8340
= 8559 8551
= 8340 1
+ 8349 51
+ 1 6983
= 8377 8563
spec 15 8349 1061
spec 8564 51 8565
s 8349
+ 6983 51
= 1 8568
= 8568 1
+ 8349 0
s 8571
+ 6983 0
s 8573
= 8574 193
add0 8349
law 8576
refl 8572
law 8578
subst 8575 8571 8349 8577 8579
addS 8349 0
law 8581
subst 8570 8572 8567 8580 8582
refl 8562
law 8584
subst 8569 8562 8567 8583 8585
= 8340 193
refl 509
law 8588
subst 8587 70 8349 8473 8589
subst 8561 8567 8562 8586 8590
subst 8561 8562 8358 8566 8591
refl 8558
law 8593
subst 8560 509 8358 8592 8594
* 1 8340
= 8354 8596
= 8353 1
+ 7007 51
spec 8415 51 8416
s 7007
+ 6985 51
= 1 8602
= 8602 1
+ 7007 0
s 8605
+ 6985 0
s 8607
= 8608 193
add0 7007
law 8610
refl 8606
law 8612
subst 8609 8605 7007 8611 8613
addS 7007 0
law 8615
subst 8604 8606 8601 8614 8616
refl 8599
law 8618
subst 8603 8599 8601 8617 8619
= 8353 193
spec 8471 5 8472
refl 514
law 8623
subst 8621 69 7007 8622 8624
subst 8598 8601 8599 8620 8625
subst 8598 8599 8357 8600 8626
refl 515
law 8628
subst 8597 514 8357 8627 8629
subst 8356 8558 8359 8595 8630
subst 8356 8359 8352 8557 8631
subst 8355 515 8352 8632 8629
+ 8351 51
+ 6983 6985
+ 8366 8635
+ 8636 51
= 8637 1
+ 51 8350
+ 8348 8639
+ 8366 216
+ 51 8375
= 8641 8642
* 17 7013
+ 8644 8
+ 8644 1
+ 5 8646
= 8645 8647
all 8648
spec 34 8348 1061
spec 8649 51 8650
spec 8643 8350 8651
+ 8350 51
+ 8348 8653
+ 8635 51
+ 8366 8655
= 8656 8375
= 8655 1
+ 8349 8357
+ 6983 216
= 8660 8392
spec 8384 51 8385
spec 8661 7007 8662
+ 8349 8599
+ 6983 8602
= 8665 8377
refl 8664
law 8667
subst 8666 8599 8357 8600 8668
+ 8635 1
+ 6983 8413
= 8670 8671
+ 7008 5
+ 8673 1
= 8674 8380
all 8675
spec 23 8349 1061
spec 8676 7007 8677
spec 8672 51 8678
subst 8658 8664 8659 8669 8679
subst 8658 8659 8639 8663 8680
refl 8654
law 8682
subst 8657 8653 8639 8681 8683
+ 8636 1
+ 8366 8670
= 8685 8686
+ 8644 5
+ 8688 1
= 8689 8645
all 8690
spec 23 8348 1061
spec 8691 8350 8692
spec 8687 51 8693
subst 8638 8654 8640 8684 8694
subst 8638 8640 8352 8652 8695
s 8351
= 1 8637
+ 8351 0
s 8699
+ 8636 0
s 8701
= 8702 193
add0 8351
law 8704
refl 8700
law 8706
subst 8703 8699 8351 8705 8707
addS 8351 0
law 8709
subst 8638 8700 8697 8708 8710
refl 8634
law 8712
subst 8698 8634 8697 8711 8713
= 8344 193
= 8343 1
* 1 7007
+ 8717 5
+ 1 8718
* 17 8719
* 5 6985
+ 8721 17
+ 5 8722
* 112 8723
= 8724 1
* 17 8718
+ 70 8726
* 112 8722
+ 148 8728
= 8729 1
+ 8349 8726
+ 6983 8728
= 8732 8377
= 8728 1
* 17 8717
+ 8735 69
* 112 8721
+ 8737 456
= 8738 1
+ 8348 69
+ 8366 456
= 8741 8375
refl 8740
law 8743
subst 8742 69 7007 8622 8744
+ 1 456
= 8738 8746
= 8737 1
* 17 7007
* 1 8749
* 5 7701
= 8751 59
= 7701 1
* 7007 17
spec 8487 17 8488
* 69 17
= 7707 7501
refl 8756
law 8758
subst 8757 69 7007 8622 8759
= 1 7707
* 456 1
* 112 70
= 8762 8763
spec 7244 5 7245
spec 8764 17 8765
subst 8761 8756 8749 8766 8759
subst 8753 8756 8754 8760 8767
subst 8753 8754 8347 8755 8768
refl 8750
law 8770
subst 8752 8749 8347 8769 8771
* 8349 7007
spec 8465 7007 8466
* 70 7007
* 148 6985
= 8776 6986
refl 8775
law 8778
subst 8777 70 8349 8473 8779
= 1 8776
spec 8448 7007 8478
subst 8781 8775 8735 8782 8779
subst 8748 8775 8773 8780 8783
subst 8748 8773 8750 8774 8784
subst 8748 8750 8348 8772 8785
refl 8736
law 8787
subst 8747 8735 8348 8786 8788
subst 8739 8740 8364 8745 8789
+ 8721 1
* 112 8791
+ 8737 400
= 8792 8793
spec 7211 8717 7212
spec 8794 5 8795
subst 8734 8736 8364 8790 8796
refl 8731
law 8798
subst 8733 8726 8364 8797 8799
+ 1 8728
= 8729 8801
refl 8727
law 8803
subst 8802 70 8349 8473 8804
subst 8730 8731 8370 8800 8805
spec 7211 1 7212
spec 6357 8718 8807
subst 8725 8727 8370 8806 8808
subst 8725 8370 8351 8387 8809
= 8343 400
= 8342 1
+ 8718 1
+ 8722 5
= 8814 1
+ 8717 13
+ 8721 8
+ 5 8791
= 8817 8818
* 17 7010
+ 8820 8
+ 8820 1
+ 5 8822
= 8821 8823
all 8824
spec 34 8717 1061
spec 8825 1 8826
spec 8819 5 8827
+ 8717 8
+ 8721 18
= 8830 8791
refl 8829
law 8832
subst 8831 8 13 6558 8833
+ 8722 1
+ 8721 25
= 8835 8836
+ 8820 5
+ 8838 1
= 8839 8821
all 8840
spec 23 8717 1061
spec 8841 5 8842
spec 8837 1 8843
subst 8815 8829 8816 8834 8844
subst 8815 8816 8719 8828 8845
= 8342 13
= 8341 1
* 5 8358
* 17 8361
= 8850 1
+ 5 8717
spec 5661 8717 5662
* 5 8349
+ 6341 8854
* 17 6983
+ 6344 8856
= 8857 1
+ 5 8854
+ 17 8856
= 8860 25
= 8856 1
* 64 17
spec 7314 17 7315
* 59 17
* 69 112
= 8866 7501
refl 8865
law 8868
subst 8867 59 64 8441 8869
= 1 8866
spec 84 17 8451
subst 8871 8865 8854 8872 8869
subst 8862 8865 8863 8870 8873
subst 8862 8863 8717 8864 8874
refl 8859
law 8876
subst 8861 8854 8717 8875 8877
+ 1 8856
= 8857 8879
refl 8855
law 8881
subst 8880 6341 5 6367 8882
subst 8858 8859 8852 8878 8883
spec 6374 8349 6375
subst 8851 8855 8852 8884 8885
subst 8851 8852 8718 8853 8886
= 8341 70
refl 510
law 8889
subst 8888 509 8358 8592 8890
subst 8848 8849 8718 8887 8891
refl 511
law 8893
subst 8847 510 8718 8892 8894
subst 8812 8813 8719 8846 8895
refl 512
law 8897
subst 8811 511 8719 8896 8898
subst 8716 8720 8351 8810 8899
refl 513
law 8901
subst 8715 512 8351 8900 8902
subst 8345 8697 8634 8714 8903
subst 8345 8634 8352 8696 8904
subst 8345 8352 515 8633 8905
gen 8906
gen 8907
gen 8908
mp 519 8339 8909
intro 8910
* 4003 5
* 1688 1
s 8913
= 8912 8914
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
= 58 267
imp 8922 89
all 8923
spec 4336 193 1061
spec 220 1 1061
mp 220 8925 8926
= 113 127
imp 8928 89
all 8929
imp 8930 89
imp 727 186
imp 4152 8932
spec 7991 17 7992
spec 8933 112 8934
+ 193 5
= 8936 17
spec 528 5 1061
+ 6 17
= 8939 1
+ 51 13
+ 168 5
= 1 8942
= 8942 1
+ 51 17
+ 8945 5
= 8946 1
+ 51 18
= 8948 216
refl 7844
law 8950
subst 8949 8 13 6558 8951
+ 8945 1
+ 51 25
= 8953 8954
spec 8396 5 8397
spec 8955 1 8956
subst 8947 7844 8941 8952 8957
= 8942 13
= 168 1
+ 5 51
spec 5661 51 5662
+ 17 51
= 1 8963
= 8963 1
+ 5 0
s 8966
+ 17 0
s 8968
= 8969 193
add0 5
law 8971
refl 8967
law 8973
subst 8970 8966 5 8972 8974
addS 5 0
law 8976
subst 8965 8967 6 8975 8977
refl 8961
law 8979
subst 8964 8961 6 8978 8980
subst 8960 8961 6509 8962 8981
refl 7
law 8983
subst 8959 6 6509 8982 8984
subst 8944 8394 8941 8958 8985
subst 8943 7 8941 8986 8984
+ 216 5
spec 8396 1 8397
spec 8395 5 8989
= 8939 42
= 6 1
+ 1 51
spec 15 1 1061
spec 14 51 8994
= 1 8961
= 8961 1
+ 1 0
s 8998
= 8967 193
add0 1
law 9001
refl 8999
law 9003
subst 9000 8998 1 9002 9004
addS 1 0
law 9006
subst 8997 8999 193 9005 9007
refl 8993
law 9009
subst 8996 8993 193 9008 9010
subst 8992 8993 216 8995 9011
refl 8936
law 9013
subst 8991 193 216 9012 9014
subst 8940 8988 8941 8990 9015
subst 8940 8941 7 8987 9016
subst 8940 7 17 1061 9017
mp 8937 8938 9018
intro 9019
mp 530 8935 9020
mp 8931 9021 1061
mp 5683 8927 9022
* 4494 5
s 8262
= 9024 9025
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
* 4003 1
* 4002 4002
* 4002 9034
s 9035
= 9033 9036
imp 9037 89
all 9038
= 216 4002
imp 9040 89
all 9041
imp 9042 89
spec 454 487 1061
= 216 660
imp 9045 89
all 9046
imp 9047 89
imp 391 9048
imp 5859 9049
spec 398 168 1061
spec 9050 267 9051
mp 5855 9052 5890
mp 4383 9053 1061
mp 9043 9044 9054
* 655 782
s 9056
* 9057 5
s 8247
= 9058 9059
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
* 653 17
* 653 4493
* 9067 9068
+ 9069 5
* 4494 9070
= 9071 9025
imp 9072 89
all 9073
imp 9074 89
* 254 5
* 254 4002
* 9076 9077
+ 9078 1
spec 9064 9079 1061
* 4003 9079
* 1688 9078
s 9082
= 9081 9083
spec 9073 9078 1061
= 9071 1
* 4003 9078
+ 9087 9033
* 4494 9069
+ 9089 9024
= 9090 1
+ 9087 9036
* 4493 4493
* 4493 9093
s 9094
+ 9089 9095
= 9096 1
* 605 9078
s 9098
+ 9087 9099
* 2368 9069
s 9101
+ 9089 9102
= 9103 1
+ 4003 605
* 9105 9078
s 9106
+ 4494 2368
* 9108 9069
s 9109
* 1 9069
s 9111
= 9110 9112
= 1 1743
= 1743 1
+ 254 168
* 9116 604
s 9117
+ 653 254
* 9119 611
s 9120
= 9121 1
+ 4002 605
s 9123
= 1 9108
+ 4494 1
+ 4493 1
s 9127
= 9126 9128
spec 11 4002 1061
spec 9129 605 9130
refl 9105
law 9132
subst 9125 9105 9124 9131 9133
= 9121 193
* 9119 1
+ 663 335
= 9136 9137
+ 655 5
* 9139 1
+ 5100 59
= 9140 9141
all 9142
spec 80 254 1061
spec 9143 168 9144
spec 9138 604 9145
refl 9118
law 9147
subst 9135 9117 9123 9146 9148
subst 9122 9124 9105 9134 9149
* 1 611
s 9151
= 1743 9152
+ 254 17
s 9154
= 1 9119
addS 254 17
law 9157
refl 9116
law 9159
subst 9156 9116 9155 9158 9160
= 655 193
+ 653 112
= 1 9163
refl 9154
law 9165
subst 9164 9154 127 1061 9166
refl 653
law 9168
subst 9162 127 9154 9167 9169
subst 6521 9155 9116 9161 9170
refl 1688
law 9172
subst 9153 653 9116 9171 9173
subst 9115 9118 9105 9150 9174
subst 9114 1688 9105 9175 9173
refl 9107
law 9177
subst 9113 9105 1688 9176 9178
+ 9087 9098
s 9180
+ 9089 9101
s 9182
= 9183 193
= 1 9109
* 9108 1
* 4494 1
* 2368 1
+ 9187 9188
= 9186 9189
+ 9057 5
* 9191 1
* 9057 1
+ 9193 59
= 9192 9194
all 9195
spec 80 4003 1061
spec 9196 605 9197
spec 9190 9078 9198
refl 9106
law 9200
subst 9185 9106 9180 9199 9201
refl 9181
law 9203
subst 9184 9180 9106 9202 9204
addS 9087 9098
law 9206
subst 9104 9181 9107 9205 9207
subst 9104 9107 9083 9179 9208
+ 9089 193
= 9096 9210
= 1 9101
= 9101 1
* 168 9076
* 604 9077
* 9214 9215
* 611 9068
* 1 9217
= 9218 9094
* 254 9067
= 1 9220
= 9220 1
* 168 5
* 254 9223
* 254 17
* 653 9225
= 9226 663
refl 9224
law 9228
subst 9227 9223 604 1061 9229
+ 8721 6983
+ 7007 9231
+ 5 9232
= 1 9226
= 9226 1
+ 5 7007
* 7152 9236
* 6490 6990
= 9238 1
+ 9236 9231
+ 6990 1
+ 17 8413
= 9241 9242
spec 6248 7007 6249
spec 9243 9231 9244
* 51 9236
* 112 9236
+ 9246 9247
* 51 6990
* 127 6990
+ 9249 9250
= 9251 1
+ 9236 9247
+ 6990 9250
= 9254 9241
= 9250 1
+ 6983 8721
+ 1 7008
= 8381 9258
spec 15 6983 1061
spec 9259 8721 9260
* 112 7007
+ 148 9262
* 127 6985
+ 146 9264
= 9265 1
+ 6983 9262
+ 7008 9264
= 9268 8381
= 9264 1
* 5 456
* 17 6978
= 9272 70
refl 9271
law 9274
subst 9273 456 6985 7406 9275
* 6983 17
* 7008 1
* 17 6854
= 9278 9279
spec 8449 112 8450
spec 9280 17 9281
* 148 17
* 146 112
= 9284 7501
refl 9283
law 9286
subst 9285 148 6983 7742 9287
= 1 9284
* 146 1
* 127 70
= 9290 9291
spec 7717 5 7718
spec 9292 17 9293
subst 9289 9283 9262 9294 9287
subst 9270 9283 9277 9288 9295
subst 9270 9277 9271 9282 9296
subst 9270 9271 8721 9276 9297
refl 9267
law 9299
subst 9269 9262 8721 9298 9300
+ 1 9264
= 9265 9302
refl 9263
law 9304
subst 9303 148 6983 7742 9305
subst 9266 9267 9257 9301 9306
* 127 25
+ 146 6854
= 9308 9309
* 267 8
+ 6856 6506
= 9311 9312
all 9313
spec 74 112 1061
spec 9314 5 9315
spec 9310 7007 9316
subst 9256 9263 9257 9307 9317
subst 9256 9257 9231 9261 9318
refl 9253
law 9320
subst 9255 9247 9231 9319 9321
+ 1 9250
= 9251 9323
= 9249 1
* 51 7007
+ 222 9326
+ 1592 7788
= 9328 1
+ 5 9326
+ 17 7788
= 9331 25
spec 56 7007 1061
refl 9330
law 9334
subst 9332 9326 7007 9333 9335
+ 1 7788
= 9328 9337
refl 9327
law 9339
subst 9338 222 5 7802 9340
subst 9329 9330 9236 9336 9341
spec 7809 7007 7815
subst 9325 9327 9236 9342 9343
refl 9248
law 9345
subst 9324 9246 9236 9344 9346
subst 9252 9253 9240 9322 9347
spec 7910 9236 7911
subst 9239 9248 9240 9348 9349
subst 9239 9240 9233 9245 9350
* 7152 9223
* 6490 9225
= 9353 7908
= 9225 1
* 8945 5
* 7152 17
= 9357 1
+ 222 69
+ 1592 456
= 9360 1
+ 5 69
+ 17 456
= 9363 25
refl 9362
law 9365
subst 9364 69 7007 8622 9366
= 9360 8746
refl 9359
law 9369
subst 9368 222 5 7802 9370
subst 9361 9362 9236 9367 9371
= 7889 7892
spec 6513 17 6514
spec 9373 5 9374
subst 9358 9359 9236 9372 9375
= 9225 8349
= 254 1
spec 3951 51 3952
= 1 7360
= 7360 1
= 7365 193
add0 17
law 9383
refl 8969
law 9385
subst 9382 8968 17 9384 9386
addS 17 0
law 9388
subst 9381 8969 168 9387 9389
refl 8963
law 9391
subst 9380 8963 168 9390 9392
subst 9378 8963 8945 9379 9393
refl 9223
law 9395
subst 9377 168 8945 9394 9396
subst 9355 9356 9236 9376 9397
refl 9352
law 9399
subst 9354 9223 9236 9398 9400
* 1 9225
= 9226 9402
subst 9403 254 7152 7378 9229
subst 9235 9352 9237 9401 9404
subst 9235 9237 9233 9351 9405
subst 9234 9224 9233 9406 9229
+ 5 6983
* 8945 9408
+ 17 7008
* 7152 9410
= 9411 1
+ 7007 8721
+ 9408 9413
+ 6985 8820
+ 9410 9415
= 9416 1
+ 6983 9413
+ 5 9418
+ 7008 9415
+ 17 9420
= 9421 25
= 9420 1
+ 7007 9257
+ 7008 8820
+ 6985 9425
= 9426 8413
refl 9424
law 9428
subst 9427 9257 9231 9261 9429
+ 7008 8413
+ 6985 8381
= 9431 9432
+ 7123 8
+ 7123 1
+ 5 9435
= 9434 9436
all 9437
spec 34 6983 1061
spec 9438 7007 9439
spec 9433 8721 9440
subst 9423 9424 9232 9430 9441
refl 9419
law 9443
subst 9422 9418 9232 9442 9444
+ 9410 1
+ 17 8381
= 9446 9447
spec 6248 6983 6249
spec 9448 9413 9449
subst 9417 9419 9233 9445 9450
* 51 9408
* 17 9408
+ 9452 9453
* 51 9410
* 112 9410
+ 9455 9456
= 9457 1
+ 9408 9453
+ 9410 9456
= 9460 9446
= 9456 1
+ 69 8856
* 112 7008
+ 456 9464
= 9465 1
+ 7007 8856
+ 6985 9464
= 9468 8413
= 9464 1
* 7007 112
spec 8487 112 8488
* 456 127
= 9473 6846
refl 8866
law 9475
subst 9474 69 7007 8622 9476
= 1 9473
spec 8764 112 8765
subst 9478 8866 8856 9479 9476
subst 9470 8866 9471 9477 9480
subst 9470 9471 8721 9472 9481
refl 9467
law 9483
subst 9469 8856 8721 9482 9484
+ 1 9464
= 9465 9486
refl 9463
law 9488
subst 9487 69 7007 8622 9489
subst 9466 9467 9413 9485 9490
* 112 25
+ 456 400
= 9492 9493
spec 7211 5 7212
spec 9494 6983 9495
subst 9462 9463 9413 9491 9496
refl 9459
law 9498
subst 9461 9453 9413 9497 9499
+ 1 9456
= 9457 9501
= 9455 1
+ 222 8524
* 51 7008
+ 1592 9505
= 9506 1
+ 5 8524
+ 17 9505
= 9509 25
spec 56 6983 1061
refl 9508
law 9512
subst 9510 8524 6983 9511 9513
+ 1 9505
= 9506 9515
refl 9504
law 9517
subst 9516 222 5 7802 9518
subst 9507 9508 9408 9514 9519
spec 7809 6983 7815
subst 9503 9504 9408 9520 9521
refl 9454
law 9523
subst 9502 9452 9408 9522 9524
subst 9458 9459 9414 9500 9525
spec 9373 9408 9374
subst 9412 9454 9414 9526 9527
subst 9412 9414 9233 9451 9528
* 8945 9076
* 7152 9067
= 9531 7889
= 9067 1
* 7152 5
* 6490 17
= 9535 1
+ 222 148
+ 1592 146
= 9538 1
+ 5 148
+ 17 146
= 9541 25
refl 9540
law 9543
subst 9542 148 6983 7742 9544
+ 1 146
= 9538 9546
refl 9537
law 9548
subst 9547 222 5 7802 9549
subst 9539 9540 9408 9545 9550
spec 7910 5 7911
subst 9536 9537 9408 9551 9552
= 9067 8349
refl 9076
law 9555
subst 9554 254 7152 7378 9556
subst 9533 9534 9408 9553 9557
refl 9530
law 9559
subst 9532 9076 9408 9558 9560
* 1 9067
= 9220 9562
refl 9214
law 9564
subst 9563 168 8945 9394 9565
subst 9222 9530 9409 9561 9566
subst 9222 9409 9233 9529 9567
subst 9222 9233 9224 9407 9568
subst 9222 9224 4002 9230 9569
subst 9221 9214 4002 9570 9565
* 4493 1
= 9572 9094
= 1 9217
= 9217 1
* 604 254
* 9576 4002
* 611 653
* 9578 4493
* 1 4493
= 9579 9580
* 611 1
= 9582 9151
spec 66 604 1061
spec 9583 254 9584
refl 9577
law 9586
subst 9581 9576 4002 9585 9587
= 1 9579
* 9578 1
* 611 663
= 9590 9591
* 782 5
* 9593 1
* 782 59
= 9594 9595
all 9596
spec 86 604 1061
spec 9597 254 9598
spec 9592 4002 9599
subst 9589 9577 9215 9600 9587
subst 9575 9577 9034 9588 9601
refl 9215
law 9603
subst 9574 9215 9034 9602 9604
refl 9035
law 9606
subst 9573 9034 9215 9605 9607
subst 9219 4002 9214 9571 9608
* 9067 1
* 2368 9610
* 9220 9582
= 9611 9612
* 2387 59
* 782 1
* 660 9615
= 9614 9616
all 9617
* 1405 59
* 898 70
= 9619 9620
all 9621
all 9622
spec 462 168 1061
spec 9623 604 9624
spec 9618 9076 9625
spec 9613 9077 9626
subst 9213 9216 9035 9609 9627
refl 9098
law 9629
subst 9212 9098 9035 9628 9630
refl 9092
law 9632
subst 9211 9035 9098 9631 9633
subst 9097 9100 9083 9209 9634
+ 9089 1
= 9090 9636
refl 9088
law 9638
subst 9637 9033 9036 1061 9639
subst 9091 9092 9083 9635 9640
+ 9069 1
* 4494 9642
+ 9089 9187
= 9643 9644
* 9057 8
+ 9058 9193
= 9646 9647
all 9648
spec 74 4003 1061
spec 9649 9078 9650
spec 9645 1 9651
subst 9086 9088 9083 9641 9652
mp 9084 9085 9653
intro 9654
mp 9075 9080 9655
intro 9656
mp 9066 1061 9657
intro 9658
gen 9659
mp 9039 9055 9660
intro 9661
dne 9662
mp 9032 1061 9663
intro 9664
gen 9665
mp 8924 9023 9666
intro 9667
dne 9668
mp 8921 1061 9669
intro 9670
gen 9671
mp 485 1061 9672
intro 9673
dne 9674
intro 9675
intro 9676
intro 9677
intro 9678
gen 9679
gen 9680
gen 9681
gen 9682
mp 508 8911 9683
intro 9684
* 6978 69
= 9686 1
* 112 83
* 112 69
* 127 9689
= 9690 1
* 112 7313
* 146 148
= 1 9693
spec 9292 70 9293
refl 458
law 9696
subst 9694 458 9692 9695 9697
= 9690 6854
= 9689 1
* 17 148
= 1 9701
= 9701 1
= 9701 70
refl 7313
law 9705
subst 9704 70 8349 8473 9706
subst 9703 8854 8717 8875 9707
subst 9702 7313 8717 9708 9706
* 17 64
= 9262 1
* 1 69
= 9271 59
refl 9712
law 9714
subst 9713 69 7007 8622 9715
* 8349 5
spec 8465 5 8466
* 70 5
= 9283 8349
refl 9719
law 9721
subst 9720 70 8349 8473 9722
= 1 9283
spec 8448 5 8478
subst 9724 9719 9710 9725 9722
subst 9711 9719 9717 9723 9726
subst 9711 9717 9712 9718 9727
subst 9711 9712 8717 9716 9728
= 9689 400
refl 83
law 9731
subst 9730 59 64 8441 9732
subst 9700 9710 8717 9729 9733
subst 9700 8717 7313 9709 9734
refl 9688
law 9736
subst 9699 83 7313 9735 9737
subst 9691 9692 458 9698 9738
spec 7716 59 7719
subst 9687 9688 458 9739 9740
gen 9741
gen 9742
gen 9743
gen 9744
mp 463 9685 9745
intro 9746
spec 445 1 1061
mp 391 9748 1061
* 168 1
* 17 8346
s 9751
= 9750 9752
imp 9753 89
all 9754
imp 9755 89
s 59
* 6 9757
= 9758 449
spec 9754 9757 1061
s 64
* 193 9761
* 1 1
* 1 9763
s 9764
= 9762 9765
subst 4642 5 193 1061 4644
* 6 5
s 9768
* 2874 9769
= 9770 1
+ 9763 9764
+ 9763 9772
+ 9763 9773
+ 1 9774
+ 1 9775
+ 1 9776
+ 51 9777
+ 51 9778
* 193 193
* 193 9780
s 9781
* 6 6
* 6 9783
s 9784
= 1 9785
= 9785 1
+ 9778 51
+ 447 448
+ 447 9789
+ 447 9790
+ 5 9791
+ 5 9792
+ 5 9793
+ 51 9794
+ 9795 51
= 9796 1
+ 9777 51
+ 51 9798
+ 9794 51
+ 51 9800
= 9801 216
= 9800 1
+ 51 9776
+ 1 9804
spec 7845 9776 7847
+ 9776 51
+ 1 9807
+ 9793 51
+ 5 9809
= 9810 8
= 9809 1
+ 51 9775
+ 1 9813
spec 7845 9775 7847
+ 9775 51
+ 1 9816
+ 9792 51
+ 5 9818
= 9819 8
= 9818 1
+ 51 9774
+ 1 9822
spec 7845 9774 7847
+ 9774 51
+ 1 9825
+ 9791 51
+ 5 9827
= 9828 8
= 9827 1
+ 51 9773
+ 9763 9831
+ 447 216
+ 447 1
+ 51 9834
= 9833 9835
+ 8346 8
+ 8346 1
+ 5 9838
= 9837 9839
all 9840
spec 34 9763 1061
spec 9841 51 9842
spec 9836 9773 9843
+ 9773 51
+ 9763 9845
+ 9790 51
+ 447 9847
= 9848 9834
= 9847 1
+ 51 9772
+ 9763 9851
spec 9836 9772 9843
+ 9772 51
+ 9763 9854
+ 9789 51
+ 447 9856
= 9857 9834
= 9856 1
+ 51 9764
+ 9763 9860
spec 9836 9764 9843
+ 9764 51
+ 9763 9863
+ 448 51
+ 447 9865
= 9866 9834
+ 448 1
+ 1 448
= 9868 9869
spec 15 9764 1061
spec 9870 51 9871
refl 9864
law 9873
subst 9867 9863 9860 9872 9874
+ 9789 1
+ 447 9868
= 9876 9877
+ 8346 5
+ 9879 1
= 9880 9837
all 9881
spec 23 9763 1061
spec 9882 9764 9883
spec 9878 51 9884
subst 9859 9864 9861 9875 9885
subst 9859 9861 9851 9862 9886
refl 9855
law 9888
subst 9858 9854 9851 9887 9889
+ 9790 1
+ 447 9876
= 9891 9892
spec 9882 9772 9883
spec 9893 51 9894
subst 9850 9855 9852 9890 9895
subst 9850 9852 9831 9853 9896
refl 9846
law 9898
subst 9849 9845 9831 9897 9899
+ 9791 1
+ 447 9891
= 9901 9902
spec 9882 9773 9883
spec 9903 51 9904
subst 9830 9846 9832 9900 9905
subst 9830 9832 9822 9844 9906
refl 9826
law 9908
subst 9829 9825 9822 9907 9909
+ 9792 1
+ 5 9901
= 9911 9912
spec 22 9774 6291
spec 9913 51 9914
subst 9821 9826 9823 9910 9915
subst 9821 9823 9813 9824 9916
refl 9817
law 9918
subst 9820 9816 9813 9917 9919
+ 9793 1
+ 5 9911
= 9921 9922
spec 22 9775 6291
spec 9923 51 9924
subst 9812 9817 9814 9920 9925
subst 9812 9814 9804 9815 9926
refl 9808
law 9928
subst 9811 9807 9804 9927 9929
+ 9794 1
+ 5 9921
= 9931 9932
spec 22 9776 6291
spec 9933 51 9934
subst 9803 9808 9805 9930 9935
subst 9803 9805 9778 9806 9936
refl 9799
law 9938
subst 9802 9798 9778 9937 9939
+ 9795 1
+ 51 9931
= 9941 9942
spec 8396 9777 8397
spec 9943 51 9944
subst 9797 9799 9779 9940 9945
s 9778
= 1 9796
+ 9778 0
s 9949
+ 9795 0
s 9951
= 9952 193
add0 9778
law 9954
refl 9950
law 9956
subst 9953 9949 9778 9955 9957
addS 9778 0
law 9959
subst 9797 9950 9947 9958 9960
refl 9788
law 9962
subst 9948 9788 9947 9961 9963
= 9785 193
= 9784 1
+ 1 9763
+ 1 9967
+ 51 9968
* 216 9969
+ 5 447
+ 5 9971
+ 51 9972
* 6509 9973
= 9974 1
+ 1 9773
+ 9969 9976
+ 5 9790
+ 9973 9978
= 9979 1
+ 9968 9976
+ 51 9981
+ 9972 9978
+ 51 9983
= 9984 216
= 9983 1
+ 9967 9976
+ 1 9987
+ 9971 9978
+ 5 9989
= 9990 8
= 9989 1
+ 9763 9976
+ 1 9993
+ 447 9978
+ 5 9995
= 9996 8
+ 447 8
+ 5 9834
= 9998 9999
spec 9841 1 9842
spec 10000 9773 10001
refl 9994
law 10003
subst 9997 9993 9775 10002 10004
+ 9971 1
= 10006 9999
spec 22 9763 6291
spec 10007 9976 10008
subst 9992 9994 9776 10005 10009
refl 9988
law 10011
subst 9991 9987 9776 10010 10012
+ 9972 1
+ 5 10006
= 10014 10015
spec 22 9967 6291
spec 10016 9976 10017
subst 9986 9988 9777 10013 10018
refl 9982
law 10020
subst 9985 9981 9777 10019 10021
+ 9973 1
+ 51 10014
= 10023 10024
spec 8396 9968 8397
spec 10025 9976 10026
subst 9980 9982 9778 10022 10027
* 51 9969
* 1 9969
+ 10029 10030
* 51 9973
* 5 9973
+ 10032 10033
= 10034 1
+ 9969 10030
+ 9973 10033
= 10037 10023
= 10033 1
* 1 9968
+ 52 10040
* 5 9972
+ 6341 10042
= 10043 1
+ 1 10040
+ 5 10042
= 10046 8
= 10042 1
* 1 9967
+ 9763 10049
* 5 9971
+ 447 10051
= 10052 9834
* 5 8
+ 447 59
= 10054 10055
spec 73 1 6395
spec 10056 9763 10057
refl 10050
law 10059
subst 10053 10049 9772 10058 10060
spec 10056 9967 10057
subst 10048 10050 9773 10061 10062
refl 10045
law 10064
subst 10047 10040 9773 10063 10065
+ 1 10042
= 10043 10067
refl 10041
law 10069
subst 10068 52 1 6403 10070
subst 10044 10045 9976 10066 10071
spec 6410 9968 6411
subst 10039 10041 9976 10072 10073
refl 10036
law 10075
subst 10038 10030 9976 10074 10076
+ 1 10033
= 10034 10078
= 10032 1
* 51 9968
+ 8521 10081
* 51 9972
+ 8521 10083
= 10084 1
+ 51 10081
+ 51 10083
= 10087 216
= 10083 1
* 51 9967
+ 55 10090
* 51 9971
+ 222 10092
= 10093 1
+ 1 10090
+ 5 10092
= 10096 8
= 10092 1
* 51 9763
+ 55 10099
* 51 447
+ 222 10101
= 10102 1
+ 1 10099
+ 5 10101
= 10105 8
spec 56 9763 1061
refl 10104
law 10108
subst 10106 10099 9763 10107 10109
+ 1 10101
= 10102 10111
refl 10100
law 10113
subst 10112 55 1 6913 10114
subst 10103 10104 9967 10110 10115
spec 7813 1 7814
spec 7812 9763 10117
subst 10098 10100 9967 10116 10118
refl 10095
law 10120
subst 10097 10090 9967 10119 10121
+ 1 10092
= 10093 10123
refl 10091
law 10125
subst 10124 55 1 6913 10126
subst 10094 10095 9968 10122 10127
spec 7812 9967 10117
subst 10089 10091 9968 10128 10129
refl 10086
law 10131
subst 10088 10081 9968 10130 10132
+ 1 10083
= 10084 10134
refl 10082
law 10136
subst 10135 8521 51 8536 10137
subst 10085 10086 9969 10133 10138
spec 8543 9968 8544
subst 10080 10082 9969 10139 10140
refl 10031
law 10142
subst 10079 10029 9969 10141 10143
subst 10035 10036 9977 10077 10144
spec 6513 1 6514
spec 6512 9969 10146
subst 9975 10031 9977 10145 10147
subst 9975 9977 9778 10028 10148
* 216 9780
* 6509 9783
= 10151 6510
= 9783 1
* 216 216
* 6509 6509
= 10155 1
+ 216 9967
spec 8395 9967 8989
* 1 216
+ 8541 10159
* 51 6509
* 5 6509
+ 10161 10162
= 10163 1
+ 216 10159
+ 6509 10162
= 10166 8394
= 10162 1
+ 52 9763
+ 6341 447
+ 1 447
= 10170 10171
refl 10169
law 10173
subst 10172 52 1 6403 10174
spec 6410 1 6411
subst 10168 10169 9967 10175 10176
refl 10165
law 10178
subst 10167 10159 9967 10177 10179
+ 1 10162
= 10163 10181
= 10161 1
+ 8521 222
= 10184 1
+ 51 55
+ 51 222
= 10187 216
refl 10186
law 10189
subst 10188 55 1 6913 10190
+ 1 222
= 10184 10192
refl 8542
law 10194
subst 10193 8521 51 8536 10195
subst 10185 10186 216 10191 10196
spec 8543 1 8544
subst 10183 8542 216 10197 10198
refl 10160
law 10200
subst 10182 8541 216 10199 10201
subst 10164 10165 10157 10180 10202
spec 6512 216 10146
subst 10156 10160 10157 10203 10204
subst 10156 10157 9969 10158 10205
* 216 193
* 6509 6
= 10208 6510
refl 10207
law 10210
subst 10209 193 216 9012 10211
* 1 6
= 9783 10213
refl 9780
law 10215
subst 10214 193 216 9012 10216
subst 10153 10207 10154 10212 10217
subst 10153 10154 9969 10206 10218
refl 10150
law 10220
subst 10152 9780 9969 10219 10221
* 1 9783
= 9784 10223
refl 9781
law 10225
subst 10224 193 216 9012 10226
subst 9966 10150 9970 10222 10227
subst 9966 9970 9778 10149 10228
refl 9782
law 10230
subst 9965 9781 9778 10229 10231
subst 9787 9947 9788 9964 10232
subst 9787 9788 9779 9946 10233
subst 9786 9782 9779 10234 10231
+ 51 216
+ 51 9967
* 10236 10237
+ 51 6509
+ 51 9971
* 10239 10240
= 10241 1
+ 1 9976
+ 51 10243
+ 10237 10244
+ 5 9978
+ 51 10246
+ 10240 10247
= 10248 1
+ 9967 10244
+ 51 10250
+ 9971 10247
+ 51 10252
= 10253 216
= 10252 1
+ 9763 10244
+ 1 10256
+ 447 10247
+ 5 10258
= 10259 8
= 10258 1
+ 9763 10243
+ 51 10262
+ 447 10246
+ 51 10264
= 10265 216
= 10264 1
spec 10000 9976 10001
subst 10267 9994 9776 10005 10268
refl 10263
law 10270
subst 10266 10262 9776 10269 10271
spec 9836 10243 9843
subst 10261 10263 9804 10272 10273
refl 10257
law 10275
subst 10260 10256 9804 10274 10276
spec 10007 10244 10008
subst 10255 10257 9805 10277 10278
subst 10255 9805 9778 9806 10279
refl 10251
law 10281
subst 10254 10250 9778 10280 10282
+ 10240 1
+ 51 10006
= 10284 10285
spec 8396 9967 8397
spec 10286 10244 10287
subst 10249 10251 9779 10283 10288
* 51 10237
* 216 10237
+ 10290 10291
* 51 10240
* 6509 10240
+ 10293 10294
= 10295 1
+ 10237 10291
+ 10240 10294
= 10298 10284
= 10294 1
+ 1 9772
+ 10237 10301
+ 5 9789
+ 10240 10303
= 10304 1
+ 9967 10301
+ 51 10306
+ 9971 10303
+ 51 10308
= 10309 216
= 10308 1
+ 9763 10301
+ 1 10312
+ 447 10303
+ 5 10314
= 10315 8
spec 10000 9772 10001
refl 10313
law 10318
subst 10316 10312 9976 10317 10319
spec 10007 10301 10008
subst 10311 10313 10243 10320 10321
refl 10307
law 10323
subst 10310 10306 10243 10322 10324
spec 10286 10301 10287
subst 10305 10307 10244 10325 10326
* 1 10237
+ 10290 10328
* 5 10240
+ 10293 10330
= 10331 1
+ 10237 10328
+ 10240 10330
= 10334 10284
= 10330 1
+ 52 10049
+ 6341 10051
= 10338 1
+ 1 10049
+ 5 10051
= 10341 8
refl 10340
law 10343
subst 10342 10049 9772 10058 10344
+ 1 10051
= 10338 10346
refl 10337
law 10348
subst 10347 52 1 6403 10349
subst 10339 10340 10301 10345 10350
spec 6410 9967 6411
subst 10336 10337 10301 10351 10352
refl 10333
law 10354
subst 10335 10328 10301 10353 10355
+ 1 10330
= 10331 10357
= 10293 1
+ 8521 10090
+ 8521 10092
= 10361 1
+ 51 10090
+ 51 10092
= 10364 216
refl 10363
law 10366
subst 10365 10090 9967 10119 10367
= 10361 10123
refl 10360
law 10370
subst 10369 8521 51 8536 10371
subst 10362 10363 10237 10368 10372
spec 8543 9967 8544
subst 10359 10360 10237 10373 10374
refl 10329
law 10376
subst 10358 10290 10237 10375 10377
subst 10332 10333 10302 10356 10378
spec 6512 10237 10146
subst 10300 10329 10302 10379 10380
subst 10300 10302 10244 10327 10381
refl 10297
law 10383
subst 10299 10291 10244 10382 10384
+ 1 10294
= 10295 10386
refl 10292
law 10388
subst 10387 10290 10237 10375 10389
subst 10296 10297 10245 10385 10390
* 10239 1
+ 55 6510
= 10392 10393
spec 6513 216 6514
spec 10394 10237 10395
subst 10242 10292 10245 10391 10396
subst 10242 10245 9779 10289 10397
* 193 1
s 10399
* 10236 10400
* 10239 9769
= 10402 10392
= 9769 1
+ 9967 51
+ 9971 51
= 10406 1
+ 51 9763
+ 1 10408
spec 7845 9763 7847
+ 9763 51
+ 1 10411
+ 447 51
+ 5 10413
= 10414 8
= 9834 10171
spec 15 9763 1061
spec 10416 51 10417
refl 10412
law 10419
subst 10415 10411 10408 10418 10420
spec 10007 51 10008
subst 10407 10412 10409 10421 10422
subst 10407 10409 10237 10410 10423
s 9967
= 1 10406
+ 9967 0
s 10427
+ 9971 0
s 10429
= 10430 193
add0 9967
law 10432
refl 10428
law 10434
subst 10431 10427 9967 10433 10435
addS 9967 0
law 10437
subst 10407 10428 10425 10436 10438
refl 10405
law 10440
subst 10426 10405 10425 10439 10441
= 9769 193
= 9768 1
* 216 1
* 6509 5
= 10446 1
+ 55 9763
+ 222 447
= 10449 10171
refl 10448
law 10451
subst 10450 55 1 6913 10452
spec 6512 1 10146
subst 10447 10448 9967 10453 10454
= 9768 64
refl 10399
law 10457
subst 10456 193 216 9012 10458
subst 10444 10445 9967 10455 10459
refl 10400
law 10461
subst 10443 10399 9967 10460 10462
subst 10404 10425 10405 10442 10463
subst 10404 10405 10237 10424 10464
refl 10401
law 10466
subst 10403 10400 10237 10465 10467
* 1 9769
= 9770 10469
s 193
= 2874 1
+ 216 51
+ 6509 51
= 10474 1
+ 51 8993
+ 51 8961
= 10477 216
refl 10476
law 10479
subst 10478 8993 216 8995 10480
spec 8395 51 8989
subst 10475 10476 10236 10481 10482
s 216
= 1 10474
+ 216 0
s 10486
+ 6509 0
s 10488
= 10489 193
add0 216
law 10491
refl 10487
law 10493
subst 10490 10486 216 10492 10494
addS 216 0
law 10496
subst 10475 10487 10484 10495 10497
refl 10473
law 10499
subst 10485 10473 10484 10498 10500
= 2874 193
refl 10471
law 10503
subst 10502 193 216 9012 10504
subst 10472 10484 10473 10501 10505
subst 10472 10473 10236 10483 10506
* 10471 10400
refl 10508
law 10509
subst 10470 10471 10236 10507 10510
subst 9771 10401 10238 10468 10511
subst 9771 10238 9779 10398 10512
subst 9771 9779 9782 10235 10513
subst 9766 193 5 9767 10514
mp 9759 9760 10515
intro 10516
mp 9756 1061 10517
intro 10518
gen 10519
mp 196 9749 10520
intro 10521
dne 10522
intro 10523
gen 10524
mp 455 9747 10525
intro 10526
spec 198 1 1061
= 0 1
imp 10529 89
imp 391 10530
spec 189 0 1061
spec 10531 1 10532
mp 391 10533 1061
subst 5104 1 0 1061 5226
mp 10529 10534 10535
intro 10536
mp 192 10528 10537
intro 10538
gen 10539
mp 446 10527 10540
intro 10541
= 8 254
imp 10543 89
all 10544
imp 10545 89
imp 10546 430
imp 391 10547
all 10548
imp 10549 434
imp 10550 89
imp 10551 89
imp 391 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 442 10557
all 10558
= 8 0
imp 10560 89
all 10561
imp 10562 89
imp 10563 430
imp 391 10564
all 10565
imp 10566 200
imp 10567 89
imp 10568 89
imp 391 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
ind 442
= 59 168
imp 10576 89
all 10577
imp 10578 89
imp 10563 10579
imp 391 10580
all 10581
imp 102 89
imp 10582 10583
imp 10584 89
imp 10585 89
imp 220 10586
imp 10587 89
spec 10572 193 1061
mp 220 1061 8926
= 216 0
imp 10591 89
all 10592
imp 10593 89
spec 181 0 1061
imp 108 391
imp 387 10596
all 10597
spec 125 51 1061
spec 10598 1 10599
spec 10597 0 10600
mp 391 10601 1061
mp 10563 10602 1061
mp 10594 10595 10603
intro 10604
dne 10605
intro 10606
intro 10607
gen 10608
mp 10582 1061 10609
mp 102 10610 4885
intro 10611
mp 10585 10590 10612
intro 10613
mp 10588 10589 10614
intro 10615
mp 10574 10575 10616
= 8 653
imp 10618 89
all 10619
imp 10620 89
imp 10621 430
imp 391 10622
all 10623
imp 727 89
imp 10624 10625
imp 10626 89
imp 10627 89
imp 391 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
* 5 168
= 216 10634
imp 10635 89
all 10636
imp 10637 89
* 17 254
= 59 10639
imp 10640 89
all 10641
imp 10642 89
imp 10546 10643
imp 391 10644
all 10645
= 113 10634
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
imp 10646 10651
imp 10652 89
imp 10653 89
imp 10638 10654
imp 10655 89
spec 10631 10213 1061
= 216 168
imp 10658 89
all 10659
imp 10660 89
spec 398 1 1061
spec 397 6 10662
mp 391 10663 1061
spec 220 5 1061
mp 10661 10664 10665
mp 10638 1061 10666
= 1 168
imp 10668 89
= 70 112
imp 10670 89
all 10671
imp 10672 89
= 70 148
imp 10674 89
all 10675
imp 10676 89
imp 10673 10677
spec 411 1 1061
spec 410 5 10679
spec 10678 168 10680
imp 471 523
imp 391 10682
spec 10683 1 1061
mp 391 10684 1061
spec 413 17 8228
spec 209 168 5635
mp 10546 10687 1061
mp 10669 10688 1061
mp 334 10686 10689
mp 426 10685 10690
mp 430 10681 10691
mp 10643 1061 10692
intro 10693
= 64 10634
spec 10641 5 1061
= 8349 10639
subst 5104 1 168 1061 5226
* 1 254
= 335 10699
spec 66 168 1061
spec 10700 5 10701
subst 10697 168 1 10698 10702
mp 10695 10696 10703
intro 10704
mp 10643 1061 10705
intro 10706
mp 10669 10694 10707
intro 10708
dne 10709
intro 10710
intro 10711
gen 10712
mp 10646 1061 10713
= 8 10634
imp 10715 89
all 10716
imp 10717 89
spec 3944 1 3945
spec 5800 10213 10719
mp 121 10720 1061
spec 421 1 1061
spec 420 6 10722
mp 10661 10723 10665
mp 10718 10721 10724
mp 10650 10714 10725
intro 10726
mp 10653 10667 10727
intro 10728
mp 10656 10657 10729
intro 10730
intro 10731
mp 121 1061 1061
intro 10733
intro 10734
mp 435 1061 10735
intro 10736
dne 10737
mp 121 10732 10738
intro 10739
mp 433 1061 1061
intro 10741
intro 10742
mp 435 1061 10743
intro 10744
dne 10745
mp 433 10740 10746
intro 10747
mp 436 1061 1061
intro 10749
intro 10750
mp 438 1061 10751
intro 10752
dne 10753
mp 436 10748 10754
intro 10755
mp 438 1061 4130
intro 10757
dne 10758
mp 391 10756 10759
intro 10760
mp 439 10761 1061
mp 10633 1061 10762
intro 10763
gen 10764
mp 441 1061 10765
intro 10766
dne 10767
intro 10768
gen 10769
mp 10559 10617 10770
gen 10771
mp 444 10542 10772
intro 10773
+ 6344 1
= 10775 69
imp 10776 89
all 10777
imp 10778 89
= 25 6344
imp 10780 89
all 10781
imp 10782 89
= 113 7197
imp 10784 89
all 10785
imp 10786 89
+ 7197 1
= 10788 5
imp 10789 89
all 10790
imp 10791 89
imp 10792 121
imp 10787 10793
spec 5801 6341 5802
spec 10794 59 10795
= 5 6341
spec 5642 6341 5643
= 1 6344
refl 6341
law 10800
subst 10799 6341 5 6367 10801
mp 10797 10798 10802
mp 10783 10796 10803
= 10788 148
imp 10805 89
all 10806
imp 10807 89
imp 391 10808
imp 8036 10809
= 147 7208
imp 10811 89
all 10812
imp 10813 89
imp 108 10814
imp 5851 10815
all 10816
= 3661 112
imp 10818 89
all 10819
imp 10820 89
* 267 17
+ 10822 1
= 10823 148
imp 10824 89
all 10825
imp 10826 89
imp 108 10827
imp 10821 10828
all 10829
all 10830
spec 157 5 1061
spec 10831 5 10832
spec 10817 51 10833
spec 10810 1 10834
mp 4165 10835 4167
mp 391 10836 1061
mp 10779 10804 10837
intro 10838
gen 10839
gen 10840
mp 422 10774 10841
intro 10842
+ 8963 1
= 10844 8961
imp 10845 89
all 10846
imp 10847 89
= 7075 18
imp 10849 89
all 10850
imp 10851 89
imp 10852 5798
all 10853
spec 166 5 1061
spec 10854 1 10855
spec 164 51 10856
= 169 8961
imp 10858 89
all 10859
imp 10860 89
= 10844 168
imp 10862 89
all 10863
imp 10864 89
+ 7360 1
= 10866 254
imp 10867 89
all 10868
imp 10869 89
= 10866 5
imp 10871 89
all 10872
imp 10873 89
imp 4230 10874
imp 10870 10875
+ 6522 1
= 10877 17
imp 10878 89
all 10879
imp 10880 89
= 10877 5
imp 10882 89
all 10883
imp 10884 89
imp 108 10885
imp 10881 10886
all 10887
spec 125 8961 1061
spec 10888 6 10889
spec 10876 8993 10890
= 8961 6
imp 8965 10874
spec 110 8961 1061
spec 10893 6 10894
refl 6
law 10896
subst 10668 6 6509 8982 10897
subst 8965 6509 6 10898 8962
mp 10892 10895 10899
mp 10865 10891 10900
= 7 8961
imp 10902 89
all 10903
imp 10904 89
= 757 168
imp 10906 89
all 10907
imp 10908 89
imp 186 4230
imp 10909 10910
spec 4239 193 4240
spec 10911 8993 10912
mp 173 10913 1061
= 193 8993
imp 8992 186
spec 110 193 1061
spec 10916 8993 10917
subst 8996 8993 216 8995 9010
subst 8992 216 8993 10919 9012
mp 10915 10918 10920
mp 10905 10914 10921
mp 10861 10901 10922
mp 10848 10857 10923
intro 10924
gen 10925
gen 10926
mp 415 10843 10927
intro 10928
= 6854 456
imp 10930 89
all 10931
imp 10932 89
* 112 64
= 10934 69
spec 10931 64 1061
* 127 7007
= 10937 1
* 400 5
* 7208 17
= 10940 8349
refl 10939
law 10942
subst 10941 400 17 1061 10943
= 1 10940
spec 7717 1 7718
spec 7243 5 10946
subst 10945 10939 10934 10947 10943
subst 10938 10939 69 10944 10948
mp 10935 10936 10949
intro 10950
mp 10933 1061 10951
intro 10952
gen 10953
mp 403 1061 10954
intro 10955
dne 10956
intro 10957
gen 10958
gen 10959
gen 10960
mp 412 10929 10961
intro 10962
+ 8521 1
= 10964 69
imp 10965 89
all 10966
imp 10967 89
= 216 8521
imp 10969 89
all 10970
imp 10971 89
= 10964 5
imp 10973 89
all 10974
imp 10975 89
imp 10976 391
imp 10972 10977
spec 10598 8521 10599
spec 10978 59 10979
= 51 8521
= 51 1
imp 10982 391
spec 110 51 1061
spec 10983 8521 10984
= 1 8521
refl 8521
law 10987
subst 10986 8521 51 8536 10988
mp 10981 10985 10989
mp 10972 10980 10990
= 10964 148
imp 10992 89
all 10993
imp 10994 89
imp 391 10995
imp 585 10996
= 5870 7208
imp 10998 89
all 10999
imp 11000 89
imp 108 11001
imp 467 11002
all 11003
spec 5885 5 5886
spec 11004 51 11005
spec 10997 1 11006
mp 387 11007 1061
mp 391 11008 1061
mp 10968 10991 11009
intro 11010
intro 11011
gen 11012
gen 11013
mp 399 10963 11014
intro 11015
imp 363 89
all 11017
= 4903 17
imp 11019 89
all 11020
imp 11021 89
imp 11022 89
imp 708 11023
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
* 193 5
spec 347 11029 1061
spec 11028 17 11030
imp 716 89
all 11032
imp 11033 89
spec 11032 1 1061
imp 4910 716
* 488 1
+ 11037 5
= 11038 604
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
imp 3803 11043
imp 11044 89
imp 11045 4205
all 11046
= 356 611
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
imp 354 11052
imp 11053 89
= 611 365
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
imp 354 11059
imp 11060 89
imp 11054 11061
all 11062
all 11063
spec 376 112 1061
spec 11064 17 11065
spec 11047 5 11066
spec 11036 1 11067
mp 363 11068 1061
mp 372 11035 11069
intro 11070
mp 11034 1061 11071
intro 11072
gen 11073
mp 11018 11031 11074
intro 11075
dne 11076
gen 11077
gen 11078
gen 11079
mp 383 11016 11080
intro 11081
mp 362 1061 5037
intro 11083
dne 11084
mp 354 1061 11085
mp 360 1061 1061
intro 11087
intro 11088
mp 362 1061 11089
intro 11090
dne 11091
spec 271 1 1061
= 267 1
= 1 5050
subst 11095 356 127 1061 5061
subst 11094 356 365 5062 11096
mp 366 11093 11097
intro 11098
mp 273 1061 11099
intro 11100
gen 11101
mp 359 11092 11102
intro 11103
dne 11104
mp 369 11086 11105
intro 11106
intro 11107
gen 11108
gen 11109
gen 11110
gen 11111
mp 377 11082 11112
intro 11113
= 336 168
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
imp 334 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
imp 346 11124
all 11125
= 7 168
imp 11127 89
all 11128
imp 11129 89
+ 9750 5
= 11131 0
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
imp 11130 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
ind 346
+ 58 0
= 11143 0
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
imp 220 11148
imp 11149 89
spec 11139 0 1061
* 193 0
+ 11152 0
= 11153 0
spec 11145 0 1061
* 6 0
+ 11156 0
= 11157 1
mul0 193
law 11159
add0 11152
law 11161
subst 11158 11152 0 11160 11162
mp 11154 11155 11163
intro 11164
mp 11147 10590 11165
intro 11166
mp 11150 11151 11167
intro 11168
mp 11141 11142 11169
+ 663 5
= 11171 254
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
imp 8014 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
mp 340 1061 1061
intro 11182
intro 11183
mp 342 1061 11184
intro 11185
dne 11186
+ 5100 5
= 11188 653
imp 11189 89
all 11190
imp 11191 89
imp 11192 89
imp 8105 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
= 6 254
imp 11199 89
+ 1879 1
= 11201 653
imp 11202 89
all 11203
imp 11204 89
+ 663 168
= 11206 254
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
imp 11205 11211
imp 11212 89
spec 11196 6 1061
imp 8960 89
= 256 5
imp 11216 89
all 11217
imp 11218 89
imp 11215 11219
imp 4230 11220
spec 210 6 1061
spec 11221 254 11222
mp 4173 11223 1061
mp 11200 11224 1061
mp 11205 1061 11225
+ 335 6
= 11227 168
spec 11208 1 1061
+ 660 168
= 11230 1
s 336
s 5084
= 11233 193
refl 11232
law 11235
subst 11234 336 17 1061 11236
addS 335 5
law 11238
subst 11231 11232 168 11237 11239
mp 11228 11229 11240
intro 11241
mp 11210 11226 11242
intro 11243
mp 11213 11214 11244
intro 11245
mp 11198 1061 11246
intro 11247
+ 663 0
= 11249 254
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
imp 5859 11254
imp 11255 89
spec 11196 0 1061
spec 220 112 1061
mp 5859 1061 11258
* 254 193
+ 11260 0
= 11261 168
spec 11251 193 1061
+ 5528 0
= 11264 1
+ 335 254
= 5372 1
+ 64 1
+ 64 168
= 11268 11269
= 1 653
subst 10668 6 254 1061 10897
refl 254
law 11273
subst 11271 254 6 11272 11274
+ 58 6
refl 11276
law 11277
subst 11270 6 254 11275 11278
subst 11267 11227 168 11240 11279
mulS 254 1
law 11281
add0 11260
law 11283
subst 11265 11260 11266 11282 11284
subst 11265 11266 168 11280 11285
mp 11262 11263 11286
intro 11287
mp 11253 11259 11288
intro 11289
mp 11256 11257 11290
intro 11291
mp 11198 1061 11292
intro 11293
mp 11200 11248 11294
intro 11295
dne 11296
mp 11198 1061 11297
intro 11298
gen 11299
mp 339 11187 11300
intro 11301
dne 11302
intro 11303
mp 342 1061 5261
intro 11305
dne 11306
mp 334 11304 11307
mp 11181 1061 11308
intro 11309
gen 11310
mp 345 1061 11311
intro 11312
dne 11313
intro 11314
gen 11315
mp 11126 11170 11316
gen 11317
mp 348 11114 11318
intro 11319
s 237
s 11321
= 11322 229
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
imp 227 11327
imp 11328 89
= 11322 246
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
imp 244 11334
imp 11335 89
= 11322 269
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
imp 266 11341
imp 11342 89
= 11322 284
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
imp 282 11348
imp 11349 89
= 11322 302
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
imp 300 11355
imp 11356 89
imp 11350 11357
imp 11343 11358
imp 260 11359
all 11360
all 11361
all 11362
imp 11336 89
imp 11363 11364
imp 11365 89
imp 11366 89
imp 11336 11367
imp 11368 89
imp 11369 89
imp 11329 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
spec 328 11322 1061
s 8521
= 216 11377
imp 11378 89
all 11379
imp 11380 89
* 1 11377
+ 11382 0
= 11322 11383
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
imp 11381 11388
imp 11389 89
* 237 51
s 11391
= 238 11392
imp 11393 89
all 11394
imp 11395 89
* 1 11392
+ 11397 51
= 11322 11398
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
imp 11396 11403
imp 11404 89
* 254 51
s 11406
= 169 11407
imp 11408 89
all 11409
imp 11410 89
* 1 11407
+ 11412 17
= 11322 11413
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
imp 11411 11418
imp 11419 89
* 255 51
s 11421
= 7 11422
imp 11423 89
all 11424
imp 11425 89
* 1 11422
+ 11427 5
= 11322 11428
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
imp 11426 11433
imp 11434 89
* 294 51
s 11436
= 293 11437
imp 11438 89
all 11439
imp 11440 89
* 1 11437
+ 11442 18
= 11322 11443
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
imp 11441 11448
imp 11449 89
imp 11435 11450
imp 11420 11451
imp 260 11452
all 11453
all 11454
all 11455
imp 11405 89
imp 11456 11457
imp 11458 89
imp 11459 89
imp 11405 11460
imp 11461 89
imp 11462 89
imp 11390 11463
imp 11464 89
spec 11373 51 1061
+ 51 51
= 11467 11377
spec 11379 51 1061
= 1 11377
= 11377 1
= 1 11467
= 11467 1
+ 51 0
s 11474
= 11475 193
add0 51
law 11477
refl 11475
law 11479
subst 11476 11474 51 11478 11480
addS 51 0
law 11482
subst 11473 11475 237 11481 11483
refl 11467
law 11485
subst 11472 11467 237 11484 11486
= 11377 193
refl 11377
law 11489
subst 11488 8521 51 8536 11490
subst 11471 237 11467 11487 11491
subst 11470 11377 11467 11492 11490
mp 11468 11469 11493
intro 11494
mp 11381 1061 11495
* 237 11377
+ 11497 0
= 11322 11498
spec 11385 237 1061
= 11322 1
+ 51 11467
+ 51 11502
= 1 11498
= 11498 1
+ 11503 0
add0 11503
law 11507
= 11498 8998
= 11497 1
* 11467 11467
= 11511 1
+ 11467 11467
+ 11467 1
= 11514 10236
spec 8396 51 8397
spec 11515 11467 11516
* 51 11467
+ 11518 11518
= 11519 1
+ 11467 11518
= 11521 11514
= 11518 1
+ 8521 8521
= 11524 1
+ 51 8521
= 11526 216
refl 11526
law 11528
subst 11527 8521 51 8536 11529
+ 1 8521
= 11524 11531
refl 11524
law 11533
subst 11532 8521 51 8536 11534
subst 11525 11526 11467 11530 11535
spec 8543 51 8544
subst 11523 11524 11467 11536 11537
refl 11521
law 11539
subst 11522 11518 11467 11538 11540
+ 1 11518
= 11519 11542
refl 11519
law 11544
subst 11543 11518 11467 11538 11545
subst 11520 11521 11513 11541 11546
* 11467 1
+ 55 55
= 11548 11549
spec 6513 51 6514
spec 11550 11467 11551
subst 11512 11519 11513 11547 11552
subst 11512 11513 11503 11517 11553
* 11467 11377
= 11555 11548
refl 11555
law 11557
subst 11556 11377 11467 11492 11558
= 11497 11382
refl 11497
law 11561
subst 11560 237 11467 11487 11562
subst 11510 11555 11511 11559 11563
subst 11510 11511 11503 11554 11564
refl 11498
law 11566
subst 11509 11497 11503 11565 11567
subst 11505 11506 11503 11508 11568
subst 11504 11498 11503 11569 11567
+ 11502 51
= 11571 1
+ 11467 51
+ 51 11573
= 11574 216
spec 11515 51 11516
refl 11574
law 11577
subst 11575 11573 11502 11576 11578
+ 11502 1
+ 51 11514
= 11580 11581
spec 8396 11467 8397
spec 11582 51 11583
subst 11572 11574 11503 11579 11584
s 11502
= 1 11571
+ 11502 0
s 11588
= 11589 193
add0 11502
law 11591
refl 11589
law 11593
subst 11590 11588 11502 11592 11594
addS 11502 0
law 11596
subst 11572 11589 11586 11595 11597
refl 11571
law 11599
subst 11587 11571 11586 11598 11600
= 11322 193
= 11321 1
s 11467
= 1 11573
= 11573 1
+ 11467 0
s 11607
= 11608 193
add0 11467
law 11610
refl 11608
law 11612
subst 11609 11607 11467 11611 11613
addS 11467 0
law 11615
subst 11606 11608 11604 11614 11616
refl 11573
law 11618
subst 11605 11573 11604 11617 11619
= 11321 193
refl 11321
law 11622
subst 11621 237 11467 11487 11623
subst 11603 11604 11573 11620 11624
subst 11603 11573 11502 11576 11625
refl 11322
law 11627
subst 11602 11321 11502 11626 11628
subst 11501 11586 11571 11601 11629
subst 11501 11571 11503 11585 11630
subst 11501 11503 11498 11570 11631
mp 11499 11500 11632
intro 11633
mp 11387 11496 11634
intro 11635
mp 11390 1061 11636
+ 237 51
= 11638 11392
spec 11394 51 1061
= 11638 1
= 1 11392
= 11392 1
= 11392 193
= 11391 1
* 11467 51
= 11646 1
spec 11550 51 11551
subst 11647 11524 11467 11536 11648
= 11391 52
refl 11391
law 11651
subst 11650 237 11467 11487 11652
subst 11645 11646 11467 11649 11653
refl 11392
law 11655
subst 11644 11391 11467 11654 11656
subst 11643 11604 11573 11620 11657
subst 11643 11573 11502 11576 11658
subst 11642 11392 11502 11659 11656
= 11638 8993
refl 11638
law 11662
subst 11661 237 11467 11487 11663
subst 11641 11573 11502 11576 11664
subst 11641 11502 11392 11660 11665
mp 11639 11640 11666
intro 11667
mp 11396 1061 11668
* 51 11392
+ 11670 51
= 11322 11671
spec 11400 51 1061
= 1 11671
= 11671 1
= 11671 8993
= 11670 1
* 51 11502
= 11678 1
+ 8521 11518
= 11680 1
+ 51 11518
= 11682 216
refl 11682
law 11684
subst 11683 11518 11467 11538 11685
= 11680 11542
refl 11680
law 11688
subst 11687 8521 51 8536 11689
subst 11681 11682 11502 11686 11690
spec 8543 11467 8544
subst 11679 11680 11502 11691 11692
= 11670 55
refl 11670
law 11695
subst 11694 11392 11502 11659 11696
subst 11677 11678 11502 11693 11697
refl 11671
law 11699
subst 11676 11670 11502 11698 11700
subst 11675 11571 11503 11585 11701
subst 11674 11671 11503 11702 11700
subst 11501 11503 11671 11703 11631
mp 11672 11673 11704
intro 11705
mp 11402 11669 11706
intro 11707
mp 11405 1061 11708
= 256 254
imp 11710 89
all 11711
imp 11712 89
spec 181 168 1061
= 1682 51
imp 11715 89
all 11716
imp 11717 89
imp 391 1865
imp 11718 11719
spec 1878 51 1880
spec 11720 168 11721
mp 260 11722 1061
mp 5855 11723 5890
mp 11713 11714 11724
intro 11725
dne 11726
intro 11727
intro 11728
intro 11729
gen 11730
gen 11731
gen 11732
mp 11456 1061 11733
mp 11405 11734 11708
intro 11735
mp 11459 11709 11736
intro 11737
mp 11462 11637 11738
intro 11739
mp 11465 11466 11740
intro 11741
mp 11375 11376 11742
intro 11743
mp 330 11320 11744
intro 11745
imp 97 220
spec 175 0 1061
spec 11747 1 11748
mp 97 11749 7996
gen 11750
mp 221 11746 11751
intro 11752
spec 4239 1 4240
spec 7990 5 11754
spec 4611 1 4612
mp 108 11756 1061
mp 187 11757 1061
mp 186 11755 11758
mp 204 11759 1061
mp 4221 4222 11760
intro 11761
dne 11762
intro 11763
intro 11764
gen 11765
gen 11766
mp 215 11753 11767
intro 11768
mp 192 10528 1061
= 654 112
imp 11771 89
all 11772
imp 11773 89
spec 11772 1 1061
+ 653 5
= 11776 1
= 1 133
refl 135
law 11779
subst 11778 135 17 1061 11780
subst 2891 17 135 11781 2893
= 11776 128
+ 51 1951
+ 112 193
+ 127 6
= 1 11786
= 11786 1
+ 112 216
+ 127 6509
= 11790 1
+ 51 113
+ 51 3743
= 11793 216
spec 6747 1 6748
refl 11792
law 11796
subst 11794 113 1951 11795 11797
+ 127 216
+ 51 128
= 11799 11800
spec 6759 51 6760
spec 11801 1 11802
subst 11791 11792 11784 11798 11803
= 11786 128
refl 11785
law 11806
subst 11805 193 216 9012 11807
subst 11788 11789 11784 11804 11808
subst 11787 11785 11784 11809 11807
+ 7152 1
+ 6490 5
= 11812 1
+ 6490 1
= 11814 11800
spec 8396 112 8397
spec 11815 1 11816
subst 11813 11792 11784 11798 11817
= 11776 13
refl 757
law 11820
subst 11819 254 7152 7378 11821
subst 11777 11811 11784 11818 11822
subst 11777 11784 11785 11810 11823
subst 11783 193 5 9767 11824
subst 11777 135 17 11782 11825
mp 7985 11775 11826
intro 11827
mp 11774 1061 11828
intro 11829
gen 11830
mp 196 11770 11831
intro 11832
dne 11833
mp 7988 1061 11834
intro 11835
= 112 113
= 1 7364
refl 8968
law 11839
subst 11838 8968 17 9384 11840
subst 11837 0 1 10535 11841
subst 2843 25 5 1061 11842
mp 37 1061 11843
intro 11844
dne 11845
mp 7988 1061 11846
intro 11847
mp 192 11836 11848
intro 11849
dne 11850
mp 7988 1061 11851
intro 11852
gen 11853
mp 107 1061 11854
intro 11855
dne 11856
intro 11857
intro 11858
gen 11859
gen 11860
mp 211 11769 11861
intro 11862
imp 186 89
= 8 168
imp 11865 89
all 11866
imp 11867 89
imp 11864 11868
all 11869
imp 206 11870
all 11871
imp 97 89
imp 11873 10563
all 11874
ind 206
mp 97 1061 7996
intro 11877
dne 11878
intro 11879
gen 11880
mp 11875 11876 11881
= 25 254
imp 11883 89
all 11884
imp 11885 89
spec 175 1 1061
spec 174 17 11887
imp 10625 471
spec 11889 1 1061
imp 727 2856
spec 175 17 1061
spec 11891 1 11892
mp 121 11893 1061
subst 2774 193 5 9767 11894
mp 7988 1061 11895
intro 11896
mp 434 11890 11897
mp 426 11888 11898
subst 10621 193 5 9767 11899
mp 11886 1061 11900
intro 11901
gen 11902
mp 196 11770 11903
intro 11904
dne 11905
mp 11868 1061 11906
intro 11907
spec 97 6 1061
subst 10546 0 1 10535 11909
mp 11868 1061 11910
intro 11911
mp 192 11908 11912
intro 11913
dne 11914
intro 11915
gen 11916
intro 11917
gen 11918
mp 11872 11882 11919
mp 207 11863 11920
intro 11921
= 193 0
imp 11923 89
= 6 193
imp 11925 89
all 11926
imp 11927 89
imp 11924 11928
imp 198 11929
all 11930
= 0 0
imp 11932 89
= 0 193
imp 11934 89
all 11935
imp 11936 89
imp 11933 11937
ind 198
refl 0
law 11940
mp 11932 1061 11941
intro 11942
dne 11943
intro 11944
mp 11938 11939 11945
= 193 193
spec 11926 1 1061
refl 193
law 11949
mp 11947 11948 11950
intro 11951
intro 11952
intro 11953
gen 11954
mp 11931 11946 11955
mp 199 11922 11956
intro 11957
mp 186 11755 1061
spec 110 1 1061
spec 109 5 11960
subst 4642 5 1 1061 4644
mp 5104 11961 11962
mp 204 11959 11963
mp 4221 4222 11964
intro 11965
intro 11966
gen 11967
gen 11968
mp 190 11958 11969
intro 11970
nz 1
law 11972
+ 5 193
= 11974 8966
+ 1 6
= 11976 8998
= 6 0
imp 11977 11978
+ 1 168
= 11980 13
= 168 5
imp 11981 11982
all 11983
spec 46 193 1061
spec 11984 0 11985
spec 11979 5 11986
+ 17 6
= 11988 1
= 1 8968
refl 8966
law 11991
subst 11990 8966 5 8972 11992
subst 8944 5 8966 11993 1061
+ 17 6509
= 11995 1
+ 17 216
= 11997 8954
spec 6600 51 6601
spec 11998 1 11999
subst 11996 7844 8941 8952 12000
= 11988 25
refl 11974
law 12003
subst 12002 193 216 9012 12004
subst 11989 7843 8941 12001 12005
subst 11989 8941 7 8987 12006
subst 11989 7 8966 11994 12007
mp 11975 11987 12008
mp 11923 11973 12009
mp 89 1061 12010
intro 12011
gen 12012
mp 179 1061 12013
intro 12014
dne 12015
intro 12016
gen 12017
mp 182 11971 12018
intro 12019
spec 10907 1 1061
+ 254 5
= 12022 193
= 1 135
refl 25
law 12025
subst 12024 25 5 1061 12026
subst 4642 5 25 12027 4644
= 12022 1
+ 51 42
s 25
= 1 1717
= 1717 1
+ 42 51
+ 5 112
+ 12035 51
= 12036 1
+ 1 8945
spec 7845 17 7847
+ 1 8963
+ 5 7360
= 12041 8
refl 12040
law 12043
subst 12042 8963 8945 9379 12044
+ 12035 1
= 12046 6598
spec 22 17 6291
spec 12047 51 12048
subst 12037 12040 12038 12045 12049
subst 12037 12038 12030 12039 12050
s 42
= 1 12036
+ 42 0
s 12054
+ 12035 0
s 12056
= 12057 193
add0 42
law 12059
refl 12055
law 12061
subst 12058 12054 42 12060 12062
addS 42 0
law 12064
subst 12037 12055 12052 12063 12065
refl 12034
law 12067
subst 12053 12034 12052 12066 12068
= 1717 193
spec 3951 1 3952
refl 12031
law 12072
subst 12070 25 42 12071 12073
subst 12033 12052 12034 12069 12074
subst 12033 12034 12030 12051 12075
subst 12032 12031 12030 12076 12073
+ 7152 5
= 12078 1
+ 51 135
= 12080 216
refl 8954
law 12082
subst 12081 25 42 12071 12083
= 11811 11792
spec 8396 17 8397
spec 12085 1 12086
subst 12079 8954 12030 12084 12087
= 12022 13
refl 169
law 12090
subst 12089 168 8945 9394 12091
subst 12029 8953 12030 12088 12092
subst 12029 12030 12031 12077 12093
subst 12023 25 5 12028 12094
mp 170 12021 12095
intro 12096
mp 10909 1061 12097
intro 12098
gen 12099
mp 107 1061 12100
intro 12101
dne 12102
intro 12103
gen 12104
gen 12105
mp 176 12020 12106
intro 12107
spec 130 1 1061
+ 113 5
= 12110 18
= 7075 113
= 3743 112
imp 12112 12113
= 3597 8
= 3596 5
imp 12115 12116
all 12117
spec 40 113 1061
spec 12118 17 12119
spec 12114 5 12120
+ 3743 17
= 12122 1
+ 1 12035
+ 133 5
= 1 12125
= 12125 1
+ 17 127
+ 12128 5
= 12129 1
+ 5 1951
spec 32 112 6616
+ 17 3743
= 12133 25
refl 6598
law 12135
subst 12134 113 1951 11795 12136
+ 12128 1
+ 17 128
= 12138 12139
spec 6248 112 6249
spec 12140 1 12141
subst 12130 6598 12131 12137 12142
subst 12130 12131 12124 12132 12143
= 12125 13
spec 6747 5 6748
refl 159
law 12147
subst 12145 135 12035 12146 12148
subst 12127 12046 12124 12144 12149
subst 12126 159 12124 12150 12148
+ 1951 5
+ 5 127
+ 12153 17
= 12154 1
+ 1 135
+ 5 133
= 12157 8
refl 12156
law 12159
subst 12158 135 12035 12146 12160
+ 12153 1
= 12162 6768
spec 22 112 6291
spec 12163 5 12164
subst 12155 12156 12124 12161 12165
= 12122 42
refl 12110
law 12168
subst 12167 113 1951 11795 12169
subst 12123 12152 12124 12166 12170
subst 12123 12124 159 12151 12171
subst 12123 159 18 1061 12172
mp 12111 12121 12173
mp 114 12109 12174
intro 12175
mp 132 1061 12176
intro 12177
gen 12178
mp 162 1061 12179
intro 12180
dne 12181
intro 12182
gen 12183
gen 12184
gen 12185
mp 167 12108 12186
intro 12187
* 267 112
+ 12189 1
= 12190 146
imp 12191 89
all 12192
imp 12193 89
* 604 127
+ 12195 1
= 12196 12189
imp 12197 89
all 12198
imp 12199 89
+ 6983 6854
+ 12189 12201
= 12202 146
spec 12198 12201 1061
+ 7008 64
+ 12195 12205
= 12206 7501
= 1 6131
refl 567
law 12209
subst 12208 567 127 1061 12210
subst 5052 127 567 12211 5054
* 6131 5
+ 7008 12213
+ 12195 12214
* 6131 1
= 12215 12216
= 1 3743
refl 113
law 12219
subst 12218 113 17 1061 12220
subst 2891 17 113 12221 2893
= 12215 1
+ 6983 7123
+ 6172 12224
+ 64 12225
* 567 113
* 6131 3743
= 1 12228
= 12228 1
+ 5 267
* 12231 1951
+ 17 604
* 12233 12153
= 12234 1
+ 64 6983
+ 6172 7123
+ 12236 12237
+ 7007 7008
* 127 604
+ 6191 12240
+ 12239 12241
= 12242 1
+ 6983 12237
+ 64 12244
+ 7008 12241
+ 7007 12246
= 12247 7026
+ 7008 6218
+ 6191 8381
= 12249 12250
spec 9438 6172 9439
spec 12251 7123 12252
refl 12245
law 12254
subst 12248 12244 12225 12253 12255
+ 12239 1
+ 7007 8381
= 12257 12258
spec 7143 6983 7144
spec 12259 12237 12260
subst 12243 12245 12226 12256 12261
* 5 1951
* 267 1951
+ 12263 12264
* 17 12153
* 604 12153
+ 12266 12267
= 12268 1
+ 12236 12264
+ 12239 12267
= 12271 12257
= 12267 1
+ 6506 12189
+ 6827 12195
= 12275 1
+ 6172 12189
+ 6191 12195
= 12278 6218
spec 6834 112 6835
refl 12277
law 12281
subst 12279 12189 7123 12280 12282
+ 1 12195
= 12275 12284
refl 12274
law 12286
subst 12285 6506 6172 6836 12287
subst 12276 12277 12237 12283 12288
* 604 8
+ 6827 6833
= 12290 12291
* 611 8
* 611 5
+ 12294 9582
= 12293 12295
all 12296
spec 74 267 1061
spec 12297 1 12298
spec 12292 112 12299
subst 12273 12274 12237 12289 12300
refl 12270
law 12302
subst 12272 12264 12237 12301 12303
+ 1 12267
= 12268 12305
= 12266 1
+ 59 6983
+ 69 7008
= 12309 9258
refl 12308
law 12311
subst 12310 59 64 8441 12312
spec 6358 1 6359
spec 72 112 12314
subst 12307 12308 12236 12313 12315
refl 12265
law 12317
subst 12306 12263 12236 12316 12318
subst 12269 12270 12238 12304 12319
* 12233 1
+ 70 6833
= 12321 12322
* 135 1
+ 400 59
= 12324 12325
all 12326
spec 80 5 1061
spec 12327 267 12328
spec 12323 1951 12329
subst 12235 12265 12238 12320 12330
subst 12235 12238 12226 12262 12331
* 12231 113
* 12233 3743
= 12334 12321
refl 12333
law 12336
subst 12335 113 1951 11795 12337
* 1 3743
= 12228 12339
spec 6452 5 6453
refl 12227
law 12342
subst 12340 567 12231 12341 12343
subst 12230 12333 12232 12338 12344
subst 12230 12232 12226 12332 12345
subst 12229 12227 12226 12346 12343
+ 6172 6983
+ 64 12348
+ 7123 12349
+ 6191 7008
+ 7007 12351
+ 12240 12352
= 12353 1
+ 7123 12348
+ 64 12355
+ 12240 12351
+ 7007 12357
= 12358 7026
= 12357 1
+ 7123 6983
+ 6172 12361
+ 12240 7008
+ 6191 12363
= 12364 6218
+ 12240 1
+ 1 12240
= 12366 12367
spec 15 7123 1061
spec 12368 6983 12369
refl 12362
law 12371
subst 12365 12361 12224 12370 12372
+ 12240 6218
+ 6191 12366
= 12374 12375
* 267 611
+ 12377 8
+ 12377 1
+ 5 12379
= 12378 12380
all 12381
spec 34 7123 1061
spec 12382 6172 12383
spec 12376 6983 12384
subst 12360 12362 12225 12373 12385
refl 12356
law 12387
subst 12359 12355 12225 12386 12388
+ 12240 7026
+ 7007 12366
= 12390 12391
spec 12382 64 12383
spec 12392 12348 12393
subst 12354 12356 12226 12389 12394
* 567 1
+ 6983 12396
+ 7123 12397
+ 12240 12214
= 12399 12366
= 12214 1
+ 64 6172
+ 6983 12402
+ 7007 6191
+ 7008 12404
= 12405 1
+ 6983 6172
+ 64 12407
+ 7008 6191
+ 7007 12409
= 12410 7026
spec 9259 6172 9260
refl 12408
law 12413
subst 12411 12407 12348 12412 12414
+ 7008 7026
= 12416 12258
spec 9438 64 9439
spec 12417 6172 12418
subst 12406 12408 12349 12415 12419
= 12214 8381
= 12213 1
* 12231 1
* 12233 5
= 12424 1
+ 59 6506
+ 69 6827
= 12427 1
+ 64 6506
+ 7007 6827
= 12430 7026
refl 12429
law 12432
subst 12431 6506 6172 6836 12433
= 12427 6840
refl 12426
law 12436
subst 12435 59 64 8441 12437
subst 12428 12429 12402 12434 12438
spec 12323 1 12329
subst 12425 12426 12402 12439 12440
= 12213 64
refl 12396
law 12443
subst 12442 567 12231 12341 12444
subst 12422 12423 12402 12441 12445
refl 12397
law 12447
subst 12421 12396 12402 12446 12448
subst 12401 12403 12349 12420 12449
refl 12398
law 12451
subst 12400 12397 12349 12450 12452
+ 1 12214
= 12215 12454
+ 12189 12397
refl 12456
law 12457
subst 12455 12189 7123 12280 12458
subst 12223 12398 12350 12453 12459
subst 12223 12350 12226 12395 12460
subst 12223 12226 12227 12347 12461
subst 12217 113 17 12222 12462
subst 12207 567 127 12212 12463
mp 12203 12204 12464
intro 12465
mp 12200 1061 12466
intro 12467
gen 12468
mp 116 1061 12469
intro 12470
dne 12471
mp 12194 1061 12472
intro 12473
gen 12474
mp 131 1061 12475
intro 12476
dne 12477
intro 12478
intro 12479
gen 12480
gen 12481
gen 12482
gen 12483
mp 158 12188 12484
intro 12485
+ 267 112
+ 12487 1
= 12488 133
imp 12489 89
all 12490
imp 12491 89
+ 604 127
+ 12493 1
= 12494 12487
imp 12495 89
all 12496
imp 12497 89
+ 12487 8
= 12499 133
spec 12496 8 1061
+ 12493 18
= 12502 1951
+ 6131 1
= 12502 12504
= 12502 1
+ 5 1280
+ 1 12507
+ 567 113
+ 6131 3743
= 1 12510
= 12510 1
+ 12231 1951
+ 12233 12153
= 12514 1
+ 1 1280
+ 5 12516
spec 32 1280 6616
+ 267 1951
+ 5 12519
+ 604 12153
+ 17 12521
= 12522 25
= 12521 1
+ 1 12487
+ 5 12493
= 12526 8
spec 6452 112 6453
refl 12525
law 12529
subst 12527 12487 1280 12528 12530
+ 604 8
+ 5 3673
= 12532 12533
+ 611 8
+ 5 3688
= 12535 12536
all 12537
spec 34 267 1061
spec 12538 1 12539
spec 12534 112 12540
subst 12524 12525 12516 12531 12541
refl 12520
law 12543
subst 12523 12519 12516 12542 12544
+ 12233 1
+ 17 3673
= 12546 12547
spec 6248 267 6249
spec 12548 1951 12549
subst 12515 12520 12517 12545 12550
subst 12515 12517 12508 12518 12551
+ 12231 113
+ 12233 3743
= 12554 12546
refl 12553
law 12556
subst 12555 113 1951 11795 12557
+ 1 3743
= 12510 12559
refl 12509
law 12561
subst 12560 567 12231 12341 12562
subst 12512 12553 12513 12558 12563
subst 12512 12513 12508 12552 12564
subst 12511 12509 12508 12565 12562
+ 1280 13
+ 127 604
+ 12568 2895
= 12569 1
+ 1 12231
+ 112 12571
+ 5 12233
+ 127 12573
= 12574 1
+ 112 12231
+ 1 12576
+ 127 12233
+ 5 12578
= 12579 8
+ 127 25
= 12581 12139
spec 6759 5 6760
spec 12582 267 12583
refl 12577
law 12585
subst 12580 12576 12507 12584 12586
spec 6769 12231 6770
subst 12575 12577 12508 12587 12588
+ 267 13
+ 112 12590
+ 604 2895
+ 127 12592
= 12593 128
= 12592 1
+ 1 567
+ 5 6131
= 12597 8
refl 12596
law 12599
subst 12598 567 12231 12341 12600
spec 12534 5 12540
subst 12595 12596 12571 12601 12602
refl 12591
law 12604
subst 12594 12590 12571 12603 12605
+ 12568 1
+ 127 3673
= 12607 12608
+ 567 1
= 12610 6756
all 12611
spec 23 112 1061
spec 12612 267 12613
spec 12609 13 12614
subst 12570 12591 12572 12606 12615
subst 12570 12572 12508 12589 12616
+ 1280 8
+ 12568 18
= 12619 12607
refl 12618
law 12621
subst 12620 8 13 6558 12622
+ 1 18
= 12502 12624
refl 12499
law 12626
subst 12625 12487 1280 12528 12627
subst 12506 12618 12567 12623 12628
subst 12506 12567 12508 12617 12629
subst 12506 12508 12509 12566 12630
subst 12505 113 17 12222 12631
subst 12503 567 127 12212 12632
mp 12500 12501 12633
intro 12634
mp 12498 1061 12635
intro 12636
gen 12637
mp 116 1061 12638
intro 12639
dne 12640
mp 12492 1061 12641
intro 12642
gen 12643
mp 131 1061 12644
intro 12645
dne 12646
intro 12647
intro 12648
gen 12649
gen 12650
gen 12651
gen 12652
mp 145 12486 12653
intro 12654
= 6767 17
spec 10819 8 1061
+ 267 18
= 12658 1
= 12658 13
= 1 3596
subst 12661 3743 112 1061 3750
refl 112
law 12663
subst 8183 112 3743 12662 12664
+ 1 12153
+ 3596 5
= 1 12667
= 12667 1
+ 3948 5
= 12670 1
+ 5 5086
spec 32 127 6616
+ 17 567
= 12674 25
spec 6523 1 6524
refl 6768
law 12677
subst 12675 128 5086 12676 12678
+ 3948 1
+ 17 3661
= 12680 12681
spec 6248 127 6249
spec 12682 1 12683
subst 12671 6768 12672 12679 12684
subst 12671 12672 12666 12673 12685
= 12667 13
spec 6523 5 6524
refl 7075
law 12689
subst 12687 3743 12153 12688 12690
subst 12669 12162 12666 12686 12691
subst 12668 7075 12666 12692 12690
+ 127 13
+ 267 2895
= 12695 1
+ 5 3596
= 12697 8
refl 12559
law 12699
subst 12698 3743 12153 12688 12700
all 12534
spec 34 127 1061
spec 12702 1 12703
spec 6758 5 12704
subst 12696 12559 12666 12701 12705
= 12658 3661
refl 6767
law 12708
subst 12707 8 13 6558 12709
subst 12659 12694 12666 12706 12710
subst 12659 12666 7075 12693 12711
subst 12660 3743 112 12665 12712
subst 12659 113 17 12222 12713
mp 12656 12657 12714
intro 12715
mp 10821 1061 12716
intro 12717
gen 12718
mp 116 1061 12719
intro 12720
dne 12721
mp 5798 1061 12722
intro 12723
gen 12724
mp 116 1061 12725
intro 12726
dne 12727
intro 12728
intro 12729
gen 12730
gen 12731
gen 12732
mp 126 12655 12733
intro 12734
= 8966 1
spec 106 0 1061
= 8968 1
subst 12738 5 1 1061 8972
mp 12736 12737 12739
intro 12740
intro 12741
gen 12742
gen 12743
mp 111 12735 12744
intro 12745
= 8993 193
spec 100 51 1061
= 1 6
subst 12749 193 216 9012 11950
subst 8997 216 193 12750 8995
mp 12747 12748 12751
intro 12752
gen 12753
mp 103 12746 12754
intro 12755
spec 95 1 1061
spec 3 1 1061
mp 3 12757 12758
intro 12759
gen 12760
mp 98 12756 12761
intro 12762
= 8998 1
spec 90 0 1061
mp 12764 12765 9002
intro 12766
gen 12767
mp 93 12763 12768
intro 12769
* 69 193
* 5 193
* 17 12772
= 12771 12773
imp 84 12774
all 12775
* 59 0
* 1 0
* 5 12778
= 12777 12779
ind 84
* 69 0
= 12782 1
* 5 0
* 17 0
= 12785 70
= 1 12784
mul0 1
law 12788
refl 12778
law 12790
subst 12787 12778 0 12789 12791
refl 12784
law 12793
subst 12786 0 12778 12792 12794
= 1 12785
mul0 5
law 12797
subst 12796 12784 0 12798 12794
subst 10529 12784 12779 12795 12799
mul0 59
law 12801
subst 12783 0 12779 12800 12802
mp 12780 12781 12803
* 456 6
= 12805 1
+ 82 69
* 456 5
+ 12808 456
= 12809 1
+ 83 69
+ 9689 456
= 12812 1
+ 59 5
* 17 12814
+ 69 17
* 112 12816
= 12817 400
* 17 6
= 1 12819
mulS 5 1
law 12821
refl 12772
law 12823
subst 12820 12772 12814 12822 12824
refl 12815
law 12826
subst 12818 12814 12772 12825 12827
= 1 12817
+ 69 1
* 112 12830
+ 9689 400
= 12831 12832
spec 7211 59 7212
spec 12833 5 12834
subst 12829 12815 12811 12835 12827
subst 12813 12815 12773 12828 12836
= 12809 8746
refl 12807
law 12839
subst 12838 82 83 1061 12840
subst 12810 12811 12773 12837 12841
mulS 69 1
law 12843
subst 12806 12807 12773 12842 12844
intro 12845
gen 12846
mp 12776 12804 12847
gen 12848
gen 12849
mp 87 12770 12850
intro 12851
* 2871 5
= 12853 1
* 1 18
* 5 2871
= 12856 1
+ 8349 64
+ 6983 7007
= 12859 1
+ 70 64
+ 148 7007
+ 148 1
= 12862 12863
spec 66 1 1061
spec 65 5 12865
refl 12861
law 12867
subst 12864 64 59 12866 12868
+ 1 7007
= 12859 12870
spec 65 17 12865
refl 12858
law 12873
subst 12871 8349 70 12872 12874
subst 12860 12861 77 12869 12875
* 5 113
+ 6983 59
= 12877 12878
spec 73 17 6395
spec 12879 5 12880
subst 12857 12858 77 12876 12881
* 2871 1
* 1 2871
= 12883 12884
spec 66 18 1061
spec 12885 1 12886
subst 12854 12855 77 12882 12887
gen 12888
gen 12889
gen 12890
mp 81 12852 12891
intro 12892
* 17 11974
* 17 193
+ 69 12895
= 12894 12896
imp 72 12897
all 12898
* 5 8998
+ 59 12784
= 12900 12901
ind 72
* 17 8966
= 12904 1
= 69 1
+ 59 0
+ 69 0
= 12908 12830
refl 12907
law 12910
subst 12909 0 12784 12799 12911
= 1 12908
add0 59
law 12914
subst 12913 12907 59 12915 12911
subst 12906 12907 12901 12912 12916
= 12904 70
refl 12900
law 12919
subst 12918 8998 1 9002 12920
subst 12905 59 12901 12917 12921
mp 12902 12903 12922
* 112 11988
= 12924 1
* 17 9
* 112 292
= 12927 1
+ 68 17
* 112 18
+ 12930 112
= 12931 1
+ 71 17
+ 456 148
+ 12934 112
= 12935 1
+ 70 17
+ 69 12937
+ 148 112
+ 456 12939
+ 456 1
= 12940 12941
* 112 6
= 1 12943
mulS 17 1
law 12945
refl 12895
law 12947
subst 12944 12895 12937 12946 12948
refl 12938
law 12950
subst 12942 12937 12895 12949 12951
+ 12934 1
+ 456 12863
= 12953 12954
+ 6978 5
+ 12956 1
+ 6978 8
= 12957 12958
all 12959
spec 23 69 1061
spec 12960 70 12961
spec 12955 17 12962
subst 12936 12938 12896 12952 12963
= 12931 1951
refl 12929
law 12966
subst 12965 68 71 1061 12967
subst 12932 12933 12896 12964 12968
mulS 17 8
law 12970
subst 12928 12929 12896 12969 12971
= 12924 400
addS 5 1
law 12974
refl 12894
law 12976
subst 12973 11974 9 12975 12977
subst 12925 12926 12896 12972 12978
intro 12979
gen 12980
mp 12899 12923 12981
gen 12982
gen 12983
mp 75 12893 12984
intro 12985
= 12772 11029
imp 65 12987
all 12988
= 12778 48
ind 65
= 12784 1
* 0 5
= 1 12993
spec 49 1 1061
refl 48
law 12996
subst 12994 48 0 12995 12997
subst 12992 0 48 12998 12789
mp 12990 12991 12999
= 12819 1
= 12816 1
+ 64 5
* 6 17
= 1 13004
spec 62 1 1061
spec 61 5 13006
refl 11029
law 13008
subst 13005 11029 13003 13007 13009
= 12816 42
refl 12814
law 13012
subst 13011 59 64 1061 13013
subst 13002 13003 11029 13010 13014
subst 13001 12814 11029 13015 12822
intro 13016
gen 13017
mp 12989 13000 13018
gen 13019
mp 67 12986 13020
intro 13021
* 6 193
+ 12772 193
= 13023 13024
imp 61 13025
all 13026
+ 12778 0
= 11152 13028
ind 61
= 11156 1
+ 12784 0
= 1 13032
add0 12778
law 13034
refl 13028
law 13036
subst 13033 13028 12778 13035 13037
subst 10529 12778 13028 13038 12792
subst 13031 0 13028 13039 11160
mp 13029 13030 13040
* 168 6
= 13042 1
+ 9223 168
= 13044 1
+ 60 6
+ 69 5
+ 13047 168
= 13048 1
+ 60 5
s 13050
+ 13047 17
s 13052
= 13053 1
+ 12814 1
s 13055
+ 12816 5
s 13057
= 13058 1
+ 12814 193
+ 12816 6
= 13061 11976
refl 13060
law 13063
subst 13062 12814 12772 12825 13064
= 1 13061
addS 12814 1
law 13067
subst 13066 13060 13056 13068 13064
subst 13059 13060 13024 13065 13069
= 13053 193
+ 13047 1
+ 12830 5
= 13072 13073
+ 550 1
+ 12941 5
= 13075 13076
all 13077
spec 29 59 1061
spec 13078 1 13079
spec 13074 5 13080
refl 13051
law 13082
subst 13071 13050 13055 13081 13083
subst 13054 13056 13024 13070 13084
addS 60 5
law 13086
subst 13049 13051 13024 13085 13087
= 13044 11980
subst 13089 58 60 1061 11278
subst 13045 13046 13024 13088 13090
mulS 6 1
law 13092
subst 13043 11276 13024 13091 13093
intro 13094
gen 13095
mp 13027 13041 13096
gen 13097
mp 63 13022 13098
intro 13099
* 51 193
= 13101 193
imp 56 13102
all 13103
* 51 0
= 13105 0
ind 56
mul0 51
law 13108
mp 13106 13107 13109
* 51 6
= 13111 1
+ 55 51
+ 222 51
= 13114 1
+ 55 0
s 13116
+ 222 0
s 13118
= 13119 1
s 55
= 223 193
refl 13121
law 13123
subst 13122 55 1 1061 13124
= 13119 193
add0 55
law 13127
refl 13117
law 13129
subst 13126 13116 55 13128 13130
subst 13120 13121 193 13125 13131
addS 55 0
law 13133
subst 13115 13117 193 13132 13134
mulS 51 1
law 13136
subst 13112 13113 193 13135 13137
intro 13138
gen 13139
mp 13104 13110 13140
mp 57 13100 13141
intro 13142
= 6341 1
+ 12778 1
+ 12784 5
= 13146 1
= 13146 13
refl 13145
law 13149
subst 13148 12778 0 12789 13150
subst 13147 2 1 12758 13151
mulS 1 0
law 13153
subst 13144 13145 1 13152 13154
gen 13155
mp 54 13143 13156
intro 13157
* 0 193
= 13159 0
imp 49 13160
all 13161
* 0 0
= 13163 0
ind 49
mul0 0
law 13166
mp 13164 13165 13167
* 0 6
= 13169 1
+ 48 0
+ 12993 0
= 13172 1
add0 48
law 13174
subst 13173 48 0 1061 13175
mulS 0 1
law 13177
subst 13170 13171 0 13176 13178
intro 13179
gen 13180
mp 13162 13168 13181
mp 50 13158 13182
intro 13183
= 113 25
imp 13185 5083
= 128 8
= 127 5
imp 13187 13188
all 13189
spec 40 17 1061
spec 13190 5 13191
spec 13186 1 13192
= 135 1
= 12035 1
spec 14 5 8994
subst 13195 13 8 13196 1061
subst 13194 42 8 13197 12071
mp 36 13193 13198
intro 13199
gen 13200
gen 13201
gen 13202
mp 47 13184 13203
intro 13204
+ 17 193
= 13206 11974
imp 13207 37
imp 38 13208
all 13209
= 8966 8998
imp 13211 104
ind 38
subst 12738 8998 1 9002 1061
subst 4608 8966 1 13214 11993
intro 13215
mp 13212 13213 13216
= 12031 9
inj 25 8
law 13219
+ 112 6
= 13221 1
subst 13222 11974 9 12975 1061
= 1 13221
addS 17 1
law 13225
refl 13206
law 13227
subst 13224 13206 12031 13226 13228
subst 12033 13206 9 13223 13229
mp 13218 13220 13230
mp 36 1061 13231
intro 13232
intro 13233
gen 13234
mp 13210 13217 13235
gen 13236
gen 13237
mp 41 13205 13238
intro 13239
+ 112 18
= 13241 1
+ 2871 5
= 13243 1
+ 2895 1
+ 17 112
+ 13246 1
= 13247 7053
spec 6248 17 6249
spec 13248 1 13249
= 13243 13
spec 3951 5 3952
refl 19
law 13253
subst 13251 18 2895 13252 13254
subst 13244 13245 31 13250 13255
= 1 13243
+ 2871 1
= 13258 7052
spec 7077 5 7078
spec 13259 1 13260
subst 13257 19 20 13261 13254
subst 13242 19 31 13256 13262
gen 13263
gen 13264
gen 13265
mp 35 13240 13266
intro 13267
+ 17 13
+ 135 17
= 1 13270
spec 7077 1 7078
spec 6247 5 13272
refl 26
law 13274
subst 13271 26 13269 13273 13275
= 13241 113
refl 20
law 13278
subst 13277 8 13 6558 13279
subst 13242 13269 26 13276 13280
subst 13244 20 26 13281 13261
gen 13282
gen 13283
gen 13284
mp 30 13268 13285
intro 13286
+ 18 193
+ 17 11974
= 13288 13289
imp 21 13290
all 13291
+ 8 0
+ 5 8998
= 13293 13294
ind 21
+ 18 0
= 13297 1
= 18 25
= 1 8966
refl 8998
law 13301
subst 13300 8998 1 9002 13302
refl 8
law 13304
subst 13299 1 8998 13303 13305
add0 8
law 13307
subst 13298 8 13294 13306 13308
mp 13295 13296 13309
+ 2871 6
= 13311 1
s 19
s 13243
= 13314 1
s 20
s 13241
= 13317 1
+ 17 9
+ 112 292
= 13320 113
= 1 11988
subst 13322 11974 9 12975 12004
refl 13319
law 13324
subst 13321 9 11974 13323 13325
= 1 13320
addS 17 8
law 13328
subst 13327 13319 13316 13329 13325
subst 13318 13319 13289 13326 13330
= 13314 193
refl 13313
law 13333
subst 13332 19 20 1061 13334
subst 13315 13316 13289 13331 13335
addS 18 1
law 13337
subst 13312 13313 13289 13336 13338
intro 13339
gen 13340
mp 13292 13310 13341
gen 13342
gen 13343
mp 24 13287 13344
intro 13345
= 11974 8936
imp 14 13347
all 13348
= 8998 2
ind 14
+ 0 5
= 1 13352
refl 2
law 13354
subst 13353 2 1 12758 13355
subst 12736 1 2 13356 9002
mp 13350 13351 13357
= 292 1
s 13
= 1 8939
spec 11 1 1061
spec 10 5 13362
subst 13361 8936 13360 13363 9014
= 292 193
refl 9
law 13366
subst 13365 8 13 1061 13367
subst 13359 13360 8936 13364 13368
subst 11989 9 8936 13369 12975
intro 13370
gen 13371
mp 13349 13358 13372
gen 13373
mp 16 13346 13374
intro 13375
+ 6 193
s 11974
= 13377 13378
imp 10 13379
all 13380
+ 193 0
= 13382 8999
ind 10
+ 6 0
= 13385 1
subst 11925 1 8998 13303 11950
add0 193
law 13388
subst 13386 193 8999 13387 13389
mp 13383 13384 13390
+ 168 6
= 13392 1
s 7
s 8942
= 13395 1
s 9
s 292
= 13398 193
refl 13397
law 13400
subst 13399 9 11974 13323 13401
= 13395 193
refl 13394
law 13404
subst 13403 7 9 1061 13405
subst 13396 13397 13378 13402 13406
addS 6 1
law 13408
subst 13393 13394 13378 13407 13409
intro 13410
gen 13411
mp 13381 13391 13412
gen 13413
mp 12 13376 13414
intro 13415
+ 0 193
= 13417 193
imp 3 13418
all 13419
+ 0 0
= 13421 0
ind 3
add0 0
law 13424
mp 13422 13423 13425
+ 0 6
= 13427 1
s 2
s 13352
= 13430 193
refl 13429
law 13432
subst 13431 2 1 1061 13433
addS 0 1
law 13435
subst 13428 13429 193 13434 13436
intro 13437
gen 13438
mp 13420 13426 13439
mp 4 13416 13440"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 9 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 1 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = (Nat.succ n0)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = (Nat.succ n0))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1))))))))))) :=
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
