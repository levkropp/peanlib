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


namespace Replay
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
= 42 1
imp 43 8
all 44
imp 45 8
s 12
+ 47 2
v n4
* 40 49
s 50
= 48 51
imp 52 8
all 53
imp 54 8
v n5
* 2 51
+ 57 12
= 56 58
imp 59 8
all 60
imp 61 8
imp 62 8
imp 55 63
imp 64 8
s 4
+ 66 2
* 41 49
s 68
= 67 69
imp 70 8
all 71
imp 72 8
* 2 69
+ 74 4
= 56 75
imp 76 8
all 77
imp 78 8
imp 79 8
imp 73 80
imp 81 8
+ 12 4
s 83
+ 84 2
s 41
* 86 49
s 87
= 85 88
imp 89 8
all 90
imp 91 8
* 2 88
+ 93 83
= 56 94
imp 95 8
all 96
imp 97 8
imp 98 8
imp 92 99
imp 100 8
imp 82 101
imp 65 102
imp 46 103
all 104
all 105
all 106
imp 38 8
imp 107 108
imp 109 8
imp 110 8
imp 38 111
imp 112 8
imp 113 8
imp 21 114
imp 115 8
imp 116 8
all 117
imp 118 8
imp 119 8
all 120
imp 121 8"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 2 5
bot
imp 79 80
all 81
imp 82 80
all 83
v n3
+ 85 1
= 86 17
imp 87 80
all 88
imp 89 80
= 25 5
imp 91 80
all 92
imp 93 80
= 86 5
imp 95 80
all 96
imp 97 80
imp 94 98
imp 90 99
all 100
all 101
all 102
s 17
+ 104 1
= 105 6
imp 106 80
all 107
imp 108 80
imp 94 109
all 110
all 111
= 7 5
imp 113 80
all 114
imp 115 80
imp 116 80
all 117
+ 51 1
= 119 6
imp 120 80
all 121
imp 122 80
all 123
* 51 5
s 125
= 119 126
imp 127 80
all 128
imp 129 80
s 51
s 131
s 132
* 1 126
+ 134 0
= 133 135
imp 136 80
all 137
imp 138 80
imp 139 80
imp 130 140
imp 141 80
+ 131 1
* 131 5
s 144
= 143 145
imp 146 80
all 147
imp 148 80
* 1 145
+ 150 51
= 133 151
imp 152 80
all 153
imp 154 80
imp 155 80
imp 149 156
imp 157 80
s 85
s 159
+ 160 1
= 161 51
imp 162 80
all 163
imp 164 80
v n4
* 159 166
s 167
= 105 168
imp 169 80
all 170
imp 171 80
* 1 168
+ 173 17
= 133 174
imp 175 80
all 176
imp 177 80
imp 178 80
imp 172 179
imp 180 80
* 160 166
s 182
= 7 183
imp 184 80
all 185
imp 186 80
* 1 183
+ 188 5
= 133 189
imp 190 80
all 191
imp 192 80
imp 193 80
imp 187 194
imp 195 80
s 18
+ 197 1
s 160
* 199 166
s 200
= 198 201
imp 202 80
all 203
imp 204 80
* 1 201
+ 206 18
= 133 207
imp 208 80
all 209
imp 210 80
imp 211 80
imp 205 212
imp 213 80
imp 196 214
imp 181 215
imp 165 216
all 217
all 218
all 219
imp 158 80
imp 220 221
imp 222 80
imp 223 80
imp 158 224
imp 225 80
imp 226 80
imp 142 227
imp 228 80
imp 229 80
all 230
imp 231 80
= 17 135
imp 233 80
all 234
imp 235 80
imp 236 80
imp 130 237
imp 238 80
= 17 151
imp 240 80
all 241
imp 242 80
imp 243 80
imp 149 244
imp 245 80
v n5
= 247 174
imp 248 80
all 249
imp 250 80
imp 251 80
imp 172 252
imp 253 80
= 247 189
imp 255 80
all 256
imp 257 80
imp 258 80
imp 187 259
imp 260 80
= 247 207
imp 262 80
all 263
imp 264 80
imp 265 80
imp 205 266
imp 267 80
imp 261 268
imp 254 269
imp 165 270
all 271
all 272
all 273
imp 246 80
imp 274 275
imp 276 80
imp 277 80
imp 246 278
imp 279 80
imp 280 80
imp 239 281
imp 282 80
imp 283 80
all 284
imp 285 80
imp 286 80
hyp
spec 287 133 288
* 51 51
s 290
= 119 291
imp 292 80
all 293
imp 294 80
* 1 291
+ 296 0
= 133 297
imp 298 80
all 299
imp 300 80
imp 301 80
imp 295 302
imp 303 80
* 131 51
s 305
= 143 306
imp 307 80
all 308
imp 309 80
* 1 306
+ 311 51
= 133 312
imp 313 80
all 314
imp 315 80
imp 316 80
imp 310 317
imp 318 80
* 159 51
s 320
= 105 321
imp 322 80
all 323
imp 324 80
* 1 321
+ 326 17
= 133 327
imp 328 80
all 329
imp 330 80
imp 331 80
imp 325 332
imp 333 80
* 160 51
s 335
= 7 336
imp 337 80
all 338
imp 339 80
* 1 336
+ 341 5
= 133 342
imp 343 80
all 344
imp 345 80
imp 346 80
imp 340 347
imp 348 80
* 199 51
s 350
= 198 351
imp 352 80
all 353
imp 354 80
* 1 351
+ 356 18
= 133 357
imp 358 80
all 359
imp 360 80
imp 361 80
imp 355 362
imp 363 80
imp 349 364
imp 334 365
imp 165 366
all 367
all 368
all 369
imp 319 80
imp 370 371
imp 372 80
imp 373 80
imp 319 374
imp 375 80
imp 376 80
imp 304 377
imp 378 80
spec 230 51 288
+ 51 51
= 381 291
spec 293 51 288
= 1 291
= 291 1
= 1 381
= 381 1
+ 51 0
s 388
s 1
= 389 390
add0 51
law 392
refl 389
law 394
subst 391 388 51 393 395
addS 51 0
law 397
subst 387 389 131 396 398
refl 381
law 400
subst 386 381 131 399 401
= 291 390
spec 53 51 288
refl 291
law 405
subst 403 290 51 404 406
subst 385 131 381 402 407
subst 384 291 381 408 406
mp 382 383 409
intro 410
mp 295 288 411
* 131 291
+ 413 0
= 133 414
spec 299 131 288
= 133 1
+ 51 381
+ 51 418
= 1 414
= 414 1
+ 419 0
add0 419
law 423
+ 1 0
= 414 425
= 413 1
* 381 381
= 428 1
+ 381 381
+ 381 1
+ 51 119
= 431 432
+ 51 5
+ 434 1
+ 51 8
= 435 436
all 437
spec 23 51 288
spec 438 51 439
spec 433 381 440
* 51 381
+ 442 442
= 443 1
+ 381 442
= 445 431
= 442 1
+ 290 290
= 448 1
+ 51 290
= 450 119
refl 450
law 452
subst 451 290 51 404 453
+ 1 290
= 448 455
refl 448
law 457
subst 456 290 51 404 458
subst 449 450 381 454 459
* 51 119
+ 290 52
= 461 462
* 51 8
+ 125 52
= 464 465
all 466
spec 71 51 288
spec 467 51 468
spec 463 51 469
subst 447 448 381 460 470
refl 445
law 472
subst 446 442 381 471 473
+ 1 442
= 443 475
refl 443
law 477
subst 476 442 381 471 478
subst 444 445 430 474 479
* 381 1
+ 52 52
= 481 482
* 434 1
+ 52 56
= 484 485
all 486
spec 77 51 288
spec 487 51 488
spec 483 381 489
subst 429 443 430 480 490
subst 429 430 419 441 491
* 381 291
= 493 481
refl 493
law 495
subst 494 291 381 408 496
= 413 296
refl 413
law 499
subst 498 131 381 402 500
subst 427 493 428 497 501
subst 427 428 419 492 502
refl 414
law 504
subst 426 413 419 503 505
subst 421 422 419 424 506
subst 420 414 419 507 505
+ 418 51
= 509 1
+ 381 51
+ 51 511
= 512 119
spec 433 51 440
refl 512
law 515
subst 513 511 418 514 516
+ 418 1
+ 51 431
= 518 519
spec 438 381 439
spec 520 51 521
subst 510 512 419 517 522
s 418
= 1 509
+ 418 0
s 526
= 527 390
add0 418
law 529
refl 527
law 531
subst 528 526 418 530 532
addS 418 0
law 534
subst 510 527 524 533 535
refl 509
law 537
subst 525 509 524 536 538
= 133 390
= 132 1
s 381
= 1 511
= 511 1
+ 381 0
s 545
= 546 390
add0 381
law 548
refl 546
law 550
subst 547 545 381 549 551
addS 381 0
law 553
subst 544 546 542 552 554
refl 511
law 556
subst 543 511 542 555 557
= 132 390
refl 132
law 560
subst 559 131 381 402 561
subst 541 542 511 558 562
subst 541 511 418 514 563
refl 133
law 565
subst 540 132 418 564 566
subst 417 524 509 539 567
subst 417 509 419 523 568
subst 417 419 414 508 569
mp 415 416 570
intro 571
mp 301 412 572
intro 573
mp 304 288 574
+ 131 51
= 576 306
spec 308 51 288
= 576 1
= 1 306
= 306 1
= 306 390
= 305 1
* 381 51
= 584 1
spec 483 51 489
subst 585 448 381 460 586
* 1 51
= 305 588
refl 305
law 590
subst 589 131 381 402 591
subst 583 584 381 587 592
refl 306
law 594
subst 582 305 381 593 595
subst 581 542 511 558 596
subst 581 511 418 514 597
subst 580 306 418 598 595
+ 1 51
= 576 600
refl 576
law 602
subst 601 131 381 402 603
subst 579 511 418 514 604
subst 579 418 306 599 605
mp 577 578 606
intro 607
mp 310 288 608
* 51 306
+ 610 51
= 133 611
spec 314 51 288
= 1 611
= 611 1
= 611 600
= 610 1
* 51 418
= 618 1
+ 290 442
= 620 1
+ 51 442
= 622 119
refl 622
law 624
subst 623 442 381 471 625
= 620 475
refl 620
law 628
subst 627 290 51 404 629
subst 621 622 418 626 630
spec 463 381 469
subst 619 620 418 631 632
= 610 52
refl 610
law 635
subst 634 306 418 598 636
subst 617 618 418 633 637
refl 611
law 639
subst 616 610 418 638 640
subst 615 509 419 523 641
subst 614 611 419 642 640
subst 417 419 611 643 569
mp 612 613 644
intro 645
mp 316 609 646
intro 647
mp 319 288 648
= 161 159
imp 650 80
all 651
imp 652 80
spec 117 104 288
= 119 159
imp 655 80
all 656
imp 657 80
s 166
s 659
+ 660 1
= 661 51
imp 662 80
all 663
imp 664 80
= 119 5
imp 666 80
all 667
imp 668 80
= 661 5
imp 670 80
all 671
imp 672 80
imp 669 673
imp 665 674
s 247
s 676
+ 677 1
= 678 17
imp 679 80
all 680
imp 681 80
= 678 5
imp 683 80
all 684
imp 685 80
imp 94 686
imp 682 687
all 688
s 104
spec 102 690 288
spec 689 51 691
spec 675 104 692
mp 165 693 288
spec 123 17 288
mp 658 694 695
mp 653 654 696
intro 697
dne 698
intro 699
intro 700
intro 701
gen 702
gen 703
gen 704
mp 370 288 705
mp 319 706 648
intro 707
mp 373 649 708
intro 709
mp 376 575 710
intro 711
mp 379 380 712
intro 713
mp 232 289 714
intro 715
intro 716
imp 83 123
spec 111 0 288
spec 718 1 719
spec 83 1 288
mp 83 720 721
gen 722
mp 124 717 723
intro 724
= 390 0
nz 1
law 727
+ 5 390
+ 5 0
= 729 730
+ 1 6
= 732 425
= 6 0
imp 733 734
+ 1 104
= 736 13
= 104 5
imp 737 738
all 739
spec 46 390 288
spec 740 0 741
spec 735 5 742
+ 17 6
= 744 1
+ 104 5
= 746 1
+ 17 0
= 1 748
add0 5
law 750
refl 730
law 752
subst 749 730 5 751 753
subst 747 5 730 754 288
+ 51 13
= 1 746
+ 51 17
+ 758 5
= 759 1
+ 51 18
= 761 119
= 25 42
spec 15 5 288
spec 763 1 764
refl 436
law 766
subst 762 8 13 765 767
+ 758 1
+ 51 25
= 769 770
spec 438 5 439
spec 771 1 772
subst 760 436 756 768 773
= 746 13
= 104 1
+ 5 51
spec 763 51 764
+ 17 51
= 1 779
= 779 1
s 730
s 748
= 783 390
refl 782
law 785
subst 784 730 5 751 786
addS 5 0
law 788
subst 781 782 6 787 789
refl 777
law 791
subst 780 777 6 790 792
subst 776 777 434 778 793
refl 7
law 795
subst 775 6 434 794 796
subst 747 435 756 774 797
subst 757 7 756 798 796
+ 5 119
+ 17 434
= 801 1
+ 17 119
= 803 770
+ 85 8
+ 5 86
= 805 806
all 807
spec 34 5 288
spec 808 51 809
spec 804 1 810
subst 802 436 756 768 811
= 744 25
= 6 1
spec 15 1 288
spec 14 51 815
= 1 777
= 777 1
s 425
= 782 390
add0 1
law 821
refl 819
law 823
subst 820 425 1 822 824
addS 1 0
law 826
subst 818 819 390 825 827
refl 600
law 829
subst 817 600 390 828 830
subst 814 600 119 816 831
refl 729
law 833
subst 813 390 119 832 834
subst 745 800 756 812 835
subst 745 756 7 799 836
subst 745 7 730 755 837
mp 731 743 838
mp 726 728 839
mp 80 288 840
intro 841
gen 842
mp 115 288 843
intro 844
dne 845
intro 846
gen 847
mp 118 725 848
intro 849
+ 159 1
= 851 104
imp 852 80
all 853
imp 854 80
spec 853 1 288
+ 159 5
= 857 390
= 1 17
+ 85 5
= 1 860
refl 25
law 862
subst 861 25 5 288 863
refl 5
law 865
subst 859 5 25 864 866
= 857 1
+ 51 42
s 25
s 860
= 1 871
= 871 1
+ 42 51
+ 5 85
+ 875 51
= 876 1
+ 1 758
= 800 436
spec 34 1 288
spec 33 51 880
spec 879 17 881
+ 1 779
+ 85 51
+ 5 884
= 885 8
+ 1 85
= 86 887
spec 15 17 288
spec 888 51 889
refl 883
law 891
subst 886 779 758 890 892
+ 875 1
= 894 806
spec 23 1 288
spec 22 17 896
spec 895 51 897
subst 877 883 878 893 898
subst 877 878 869 882 899
s 42
= 1 876
+ 42 0
s 903
+ 875 0
s 905
= 906 390
add0 42
law 908
refl 904
law 910
subst 907 903 42 909 911
addS 42 0
law 913
subst 877 904 901 912 914
refl 874
law 916
subst 902 874 901 915 917
= 871 390
spec 888 1 889
refl 870
law 921
subst 919 25 42 920 922
subst 873 901 874 918 923
subst 873 874 869 900 924
subst 872 870 869 925 922
+ 51 85
+ 927 5
= 928 1
+ 51 860
= 930 119
refl 770
law 932
subst 931 25 42 920 933
+ 927 1
+ 51 86
= 935 936
spec 438 17 439
spec 937 1 938
subst 929 770 869 934 939
= 857 13
= 159 1
= 1 884
= 884 1
+ 85 0
s 945
= 946 390
add0 17
law 948
refl 783
law 950
subst 947 748 17 949 951
addS 17 0
law 953
subst 944 783 104 952 954
refl 779
law 956
subst 943 779 104 955 957
subst 942 779 758 890 958
refl 105
law 960
subst 941 104 758 959 961
subst 868 769 869 940 962
subst 868 869 870 926 963
subst 858 25 5 867 964
mp 106 856 965
intro 966
mp 855 288 967
intro 968
gen 969
mp 93 288 970
intro 971
dne 972
intro 973
gen 974
gen 975
mp 112 850 976
intro 977
+ 166 1
= 979 17
imp 980 80
all 981
imp 982 80
+ 247 1
= 984 85
imp 985 80
all 986
imp 987 80
+ 166 8
= 989 17
spec 986 8 288
+ 247 18
= 992 1
= 1 85
+ 166 5
= 1 995
refl 86
law 997
subst 996 86 17 288 998
refl 17
law 1000
subst 994 17 86 999 1001
= 992 13
= 1 166
+ 247 17
= 1 1005
refl 995
law 1007
subst 1006 995 85 288 1008
refl 85
law 1010
subst 1004 85 995 1009 1011
+ 5 166
+ 1 1013
+ 995 1
+ 1005 5
= 1 1016
= 1016 1
+ 1013 1
+ 17 247
+ 1020 5
= 1021 1
+ 1 166
+ 5 1023
spec 808 1 809
spec 32 166 1025
+ 5 979
+ 247 5
+ 17 1028
= 1029 25
+ 1 247
= 984 1031
spec 15 166 288
spec 1032 1 1033
refl 1027
law 1035
subst 1030 979 1023 1034 1036
+ 1020 1
+ 17 984
= 1038 1039
+ 860 1
= 1041 805
all 1042
spec 23 5 288
spec 1043 166 1044
spec 1040 1 1045
subst 1022 1027 1024 1037 1046
subst 1022 1024 1014 1026 1047
= 1016 13
spec 1032 5 1033
refl 1015
law 1051
subst 1049 995 1013 1050 1052
subst 1018 1019 1014 1048 1053
subst 1017 1015 1014 1054 1052
+ 166 13
+ 5 17
+ 247 1057
= 1058 1
+ 1 995
+ 5 1005
= 1061 8
refl 1060
law 1063
subst 1062 995 1013 1050 1064
+ 247 8
+ 5 984
= 1066 1067
v n6
+ 1069 8
+ 1069 1
+ 5 1071
= 1070 1072
all 1073
spec 34 166 288
spec 1074 1 1075
spec 1068 5 1076
subst 1059 1060 1014 1065 1077
= 992 984
refl 989
law 1080
subst 1079 8 13 765 1081
subst 993 1056 1014 1078 1082
subst 993 1014 1015 1055 1083
subst 1003 995 85 1012 1084
subst 993 86 17 1002 1085
mp 990 991 1086
intro 1087
mp 988 288 1088
intro 1089
gen 1090
mp 89 288 1091
intro 1092
dne 1093
mp 983 288 1094
intro 1095
gen 1096
mp 89 288 1097
intro 1098
dne 1099
intro 1100
intro 1101
gen 1102
gen 1103
gen 1104
mp 103 978 1105
intro 1106
spec 81 1 288
spec 3 1 288
mp 3 1108 1109
intro 1110
gen 1111
mp 84 1107 1112
intro 1113
+ 85 17
* 1115 5
= 1116 1
* 1 18
* 5 1115
= 1119 1
* 1 17
+ 1121 61
* 5 85
* 5 17
+ 1123 1124
= 1125 1
+ 67 61
* 85 5
+ 1128 1124
+ 1128 1
= 1129 1130
spec 63 1 288
spec 62 5 1132
refl 1127
law 1134
subst 1131 61 56 1133 1135
+ 1 1124
= 1125 1137
spec 62 17 1132
refl 1122
law 1140
subst 1138 1121 67 1139 1141
subst 1126 1127 74 1136 1142
* 5 86
+ 1123 56
= 1144 1145
spec 71 1 288
spec 70 17 1147
spec 1146 5 1148
subst 1120 1122 74 1143 1149
* 1115 1
* 1 1115
= 1151 1152
spec 63 18 288
spec 1153 1 1154
subst 1117 1118 74 1150 1155
gen 1156
gen 1157
gen 1158
mp 78 1114 1159
intro 1160
* 17 729
* 17 390
+ 66 1163
= 1162 1164
imp 69 1165
all 1166
* 5 425
* 5 0
+ 56 1169
= 1168 1170
ind 69
* 17 730
= 1173 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1177 1178
* 17 0
= 1 1180
mul0 5
law 1182
refl 1169
law 1184
subst 1181 1169 0 1183 1185
refl 1176
law 1187
subst 1179 0 1169 1186 1188
= 1 1177
add0 56
law 1191
subst 1190 1176 56 1192 1188
subst 1175 1176 1170 1189 1193
= 1173 67
refl 1168
law 1196
subst 1195 425 1 822 1197
subst 1174 56 1170 1194 1198
mp 1171 1172 1199
* 85 744
= 1201 1
* 17 9
* 85 197
= 1204 1
+ 65 17
* 85 18
+ 1207 85
= 1208 1
+ 68 17
* 85 17
+ 1211 1128
+ 1212 85
= 1213 1
+ 67 17
+ 66 1215
+ 1128 85
+ 1211 1217
+ 1211 1
= 1218 1219
* 85 6
= 1 1221
mulS 17 1
law 1223
refl 1163
law 1225
subst 1222 1163 1215 1224 1226
refl 1216
law 1228
subst 1220 1215 1163 1227 1229
+ 1212 1
+ 1211 1130
= 1231 1232
* 166 85
+ 1234 5
+ 1235 1
+ 1234 8
= 1236 1237
all 1238
spec 23 66 288
spec 1239 67 1240
spec 1233 17 1241
subst 1214 1216 1164 1230 1242
= 1208 887
refl 1206
law 1245
subst 1244 65 68 288 1246
subst 1209 1210 1164 1243 1247
mulS 17 8
law 1249
subst 1205 1206 1164 1248 1250
* 85 1
= 1201 1252
addS 5 1
law 1254
refl 1162
law 1256
subst 1253 729 9 1255 1257
subst 1202 1203 1164 1251 1258
intro 1259
gen 1260
mp 1167 1200 1261
gen 1262
gen 1263
mp 72 1161 1264
intro 1265
* 5 390
* 390 5
= 1267 1268
imp 62 1269
all 1270
* 1 0
= 1272 48
ind 62
= 1169 1
* 0 5
= 1 1276
spec 49 1 288
refl 48
law 1279
subst 1277 48 0 1278 1280
mul0 1
law 1282
subst 1275 0 48 1281 1283
mp 1273 1274 1284
* 17 6
= 1286 1
+ 56 5
+ 66 17
= 1289 1
+ 61 5
* 6 17
= 1 1292
spec 59 1 288
spec 58 5 1294
refl 1268
law 1296
subst 1293 1268 1291 1295 1297
= 1289 42
refl 1288
law 1300
subst 1299 56 61 288 1301
subst 1290 1291 1268 1298 1302
mulS 5 1
law 1304
subst 1287 1288 1268 1303 1305
intro 1306
gen 1307
mp 1271 1285 1308
gen 1309
mp 64 1266 1310
intro 1311
* 6 390
+ 1267 390
= 1313 1314
imp 58 1315
all 1316
* 390 0
+ 1272 0
= 1318 1319
ind 58
* 6 0
= 1322 1
= 0 1
+ 1169 0
= 1 1325
add0 1272
law 1327
refl 1319
law 1329
subst 1326 1319 1272 1328 1330
= 1 1169
refl 1272
law 1333
subst 1332 1272 0 1283 1334
subst 1324 1272 1319 1331 1335
mul0 390
law 1337
subst 1323 0 1319 1336 1338
mp 1320 1321 1339
* 104 6
= 1341 1
+ 55 6
* 104 5
+ 1344 104
= 1345 1
+ 57 6
+ 66 5
+ 1348 104
= 1349 1
+ 57 5
s 1351
+ 1348 17
s 1353
= 1354 1
+ 1288 1
s 1356
+ 1289 5
s 1358
= 1359 1
+ 1288 390
+ 1289 6
= 1362 732
= 1 1286
refl 1267
law 1365
subst 1364 1267 1288 1305 1366
refl 1361
law 1368
subst 1363 1288 1267 1367 1369
= 1 1362
addS 1288 1
law 1372
subst 1371 1361 1357 1373 1369
subst 1360 1361 1314 1370 1374
= 1354 390
+ 1348 1
+ 1178 5
= 1377 1378
+ 1211 5
+ 1380 1
+ 1219 5
= 1381 1382
all 1383
spec 29 56 288
spec 1384 1 1385
spec 1379 5 1386
refl 1352
law 1388
subst 1376 1351 1356 1387 1389
subst 1355 1357 1314 1375 1390
addS 57 5
law 1392
subst 1350 1352 1314 1391 1393
= 1345 736
refl 1343
law 1396
subst 1395 55 57 288 1397
subst 1346 1347 1314 1394 1398
mulS 6 1
law 1400
subst 1342 1343 1314 1399 1401
intro 1402
gen 1403
mp 1317 1340 1404
gen 1405
mp 60 1312 1406
intro 1407
* 51 390
= 1409 390
imp 53 1410
all 1411
* 51 0
= 1413 0
ind 53
mul0 51
law 1416
mp 1414 1415 1417
* 51 6
= 1419 1
+ 52 51
+ 125 51
= 1422 1
+ 52 0
s 1424
+ 125 0
s 1426
= 1427 1
s 52
= 126 390
refl 1429
law 1431
subst 1430 52 1 288 1432
= 1427 390
add0 52
law 1435
refl 1425
law 1437
subst 1434 1424 52 1436 1438
subst 1428 1429 390 1433 1439
addS 52 0
law 1441
subst 1423 1425 390 1440 1442
mulS 51 1
law 1444
subst 1420 1421 390 1443 1445
intro 1446
gen 1447
mp 1412 1418 1448
mp 54 1408 1449
intro 1450
* 0 390
= 1452 0
imp 49 1453
all 1454
* 0 0
= 1456 0
ind 49
mul0 0
law 1459
mp 1457 1458 1460
* 0 6
= 1462 1
+ 48 0
+ 1276 0
= 1465 1
add0 48
law 1467
subst 1466 48 0 288 1468
mulS 0 1
law 1470
subst 1463 1464 0 1469 1471
intro 1472
gen 1473
mp 1455 1461 1474
mp 50 1451 1475
intro 1476
= 86 25
= 85 17
imp 1478 1479
= 979 8
= 166 5
imp 1481 1482
all 1483
spec 40 17 288
spec 1484 5 1485
spec 1480 1 1486
= 860 1
= 875 1
spec 14 5 815
subst 1489 13 8 1490 288
subst 1488 42 8 1491 920
mp 36 1487 1492
intro 1493
gen 1494
gen 1495
gen 1496
mp 47 1477 1497
intro 1498
+ 17 390
= 1500 729
imp 1501 37
imp 38 1502
all 1503
= 730 425
= 5 1
imp 1505 1506
ind 38
= 17 1
= 748 1
subst 1510 425 1 822 288
subst 1509 730 1 1511 754
intro 1512
mp 1507 1508 1513
= 870 9
inj 25 8
law 1516
+ 85 6
= 1518 1
subst 1519 729 9 1255 288
= 1 1518
addS 17 1
law 1522
refl 1500
law 1524
subst 1521 1500 870 1523 1525
subst 873 1500 9 1520 1526
mp 1515 1517 1527
mp 36 288 1528
intro 1529
intro 1530
gen 1531
mp 1504 1514 1532
gen 1533
gen 1534
mp 41 1499 1535
intro 1536
+ 85 18
= 1538 1
+ 1115 5
= 1540 1
+ 1057 1
+ 17 85
+ 1543 1
+ 17 86
= 1544 1545
spec 1043 17 1044
spec 1546 1 1547
= 1540 13
spec 888 5 889
refl 19
law 1551
subst 1549 18 1057 1550 1552
subst 1541 1542 31 1548 1553
= 1 1540
+ 1115 1
+ 85 25
= 1556 1557
= 1015 989
all 1559
spec 23 17 288
spec 1560 5 1561
spec 1558 1 1562
subst 1555 19 20 1563 1552
subst 1539 19 31 1554 1564
gen 1565
gen 1566
gen 1567
mp 35 1537 1568
intro 1569
+ 17 13
+ 860 17
= 1 1572
spec 1560 1 1561
spec 1042 5 1574
refl 26
law 1576
subst 1573 26 1571 1575 1577
= 1538 86
refl 20
law 1580
subst 1579 8 13 765 1581
subst 1539 1571 26 1578 1582
subst 1541 20 26 1583 1563
gen 1584
gen 1585
gen 1586
mp 30 1570 1587
intro 1588
+ 18 390
+ 17 729
= 1590 1591
imp 21 1592
all 1593
+ 8 0
+ 5 425
= 1595 1596
ind 21
+ 18 0
= 1599 1
= 18 25
= 1 730
refl 425
law 1603
subst 1602 425 1 822 1604
refl 8
law 1606
subst 1601 1 425 1605 1607
add0 8
law 1609
subst 1600 8 1596 1608 1610
mp 1597 1598 1611
+ 1115 6
= 1613 1
s 19
s 1540
= 1616 1
s 20
s 1538
= 1619 1
+ 17 9
+ 85 197
= 1622 86
= 1 744
subst 1624 729 9 1255 834
refl 1621
law 1626
subst 1623 9 729 1625 1627
= 1 1622
addS 17 8
law 1630
subst 1629 1621 1618 1631 1627
subst 1620 1621 1591 1628 1632
= 1616 390
refl 1615
law 1635
subst 1634 19 20 288 1636
subst 1617 1618 1591 1633 1637
addS 18 1
law 1639
subst 1614 1615 1591 1638 1640
intro 1641
gen 1642
mp 1594 1612 1643
gen 1644
gen 1645
mp 24 1589 1646
intro 1647
+ 390 5
= 729 1649
imp 14 1650
all 1651
= 425 2
ind 14
= 730 1
+ 0 5
= 1 1656
refl 2
law 1658
subst 1657 2 1 1109 1659
subst 1655 1 2 1660 822
mp 1653 1654 1661
= 197 1
s 13
+ 6 17
= 1 1665
spec 11 1 288
spec 10 5 1667
refl 1649
law 1669
subst 1666 1649 1664 1668 1670
= 197 390
refl 9
law 1673
subst 1672 8 13 288 1674
subst 1663 1664 1649 1671 1675
subst 745 9 1649 1676 1255
intro 1677
gen 1678
mp 1652 1662 1679
gen 1680
mp 16 1648 1681
intro 1682
+ 6 390
s 729
= 1684 1685
imp 10 1686
all 1687
+ 390 0
= 1689 819
ind 10
+ 6 0
= 1692 1
= 6 390
refl 390
law 1695
subst 1694 1 425 1605 1696
add0 390
law 1698
subst 1693 390 819 1697 1699
mp 1690 1691 1700
+ 104 6
= 1702 1
s 7
s 746
= 1705 1
s 9
s 197
= 1708 390
refl 1707
law 1710
subst 1709 9 729 1625 1711
= 1705 390
refl 1704
law 1714
subst 1713 7 9 288 1715
subst 1706 1707 1685 1712 1716
addS 6 1
law 1718
subst 1703 1704 1685 1717 1719
intro 1720
gen 1721
mp 1688 1701 1722
gen 1723
mp 12 1683 1724
intro 1725
+ 0 390
= 1727 390
imp 3 1728
all 1729
+ 0 0
= 1731 0
ind 3
add0 0
law 1734
mp 1732 1733 1735
+ 0 6
= 1737 1
s 2
s 1656
= 1740 390
refl 1739
law 1742
subst 1741 2 1 288 1743
addS 0 1
law 1745
subst 1738 1739 390 1744 1746
intro 1747
gen 1748
mp 1730 1736 1749
mp 4 1726 1750"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    ((∀ n0 : Nat, (((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ n2)) + n5) = (Nat.succ 0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (n3 + n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1))) + (n3 + n4))) → False)) → False) → False)) → False))))))) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∃ n0 : Nat, (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) ∧ (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0))))) ∧ ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ n2)) + n5) = (Nat.succ 0))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ (n3 + n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1))) + (n3 + n4))))))))))) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0)))))))))) :=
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
