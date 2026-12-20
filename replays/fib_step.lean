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
s 142
= 42 183
imp 184 8
all 185
imp 186 8
imp 187 104
all 188
all 189
all 190
+ 50 39
s 192
+ 193 2
s 152
* 195 4
s 196
= 194 197
imp 198 8
all 199
imp 200 8
* 2 197
+ 202 192
= 12 203
imp 204 8
all 205
imp 206 8
imp 207 8
imp 201 208
imp 209 8
imp 210 8
imp 191 211
imp 212 8
imp 213 8
imp 38 214
imp 215 8
imp 216 8
imp 21 217
imp 218 8
imp 219 8
all 220
imp 221 8
imp 222 8
all 223
imp 224 8
imp 182 225
imp 141 226
all 227
all 228
all 229"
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
s 112
= 7 222
imp 223 89
all 224
imp 225 89
* 222 1
+ 227 5
= 228 17
imp 229 89
all 230
imp 231 89
imp 232 89
imp 226 233
imp 234 89
imp 235 89
all 236
imp 237 89
all 238
all 239
* 168 112
s 241
= 7 242
imp 243 89
all 244
imp 245 89
* 242 1
+ 247 5
= 248 127
imp 249 89
all 250
imp 251 89
imp 252 89
imp 246 253
imp 254 89
* 1 242
+ 256 5
= 127 257
imp 258 89
all 259
imp 260 89
imp 261 89
imp 246 262
imp 263 89
imp 255 264
all 265
all 266
all 267
all 268
imp 264 89
all 270
imp 271 89
all 272
all 273
all 274
= 216 17
imp 276 89
all 277
imp 278 89
= 216 5
imp 280 89
all 281
imp 282 89
= 216 69
imp 284 89
all 285
imp 286 89
imp 283 287
imp 279 288
all 289
all 290
* 112 1
= 292 17
imp 293 89
all 294
imp 295 89
= 292 69
imp 297 89
all 298
imp 299 89
imp 296 300
all 301
all 302
all 303
imp 173 108
all 305
all 306
= 25 69
imp 308 89
all 309
imp 310 89
imp 283 311
all 312
all 313
= 8 112
imp 315 89
all 316
imp 317 89
= 59 17
imp 319 89
all 320
imp 321 89
imp 318 322
imp 283 323
all 324
imp 121 89
imp 325 326
imp 327 89
imp 328 89
imp 283 329
imp 330 89
imp 331 89
all 332
imp 333 89
all 334
all 335
imp 283 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 283 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 283 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 222 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 283 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 222 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 279 440
all 441
all 442
s 227
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 222
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 318 497
imp 283 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 318 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 264 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 222
imp 583 89
all 584
imp 585 89
+ 227 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 228 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 226 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 264 255
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 325 658
imp 283 659
all 660
all 661
all 662
all 663
+ 222 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 264
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
* 168 690
s 717
= 7 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 5
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
imp 732 528
imp 511 733
all 734
all 735
= 169 112
imp 737 89
all 738
imp 739 89
= 364 643
imp 741 89
all 742
imp 743 89
imp 744 89
imp 641 745
imp 746 89
imp 747 528
imp 740 748
imp 736 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
* 51 5
s 758
= 216 759
imp 760 89
all 761
imp 762 89
* 1 759
+ 764 0
= 17 765
imp 766 89
all 767
imp 768 89
imp 769 89
imp 763 770
imp 771 89
s 51
+ 773 1
* 773 5
s 775
= 774 776
imp 777 89
all 778
imp 779 89
* 1 776
+ 781 51
= 17 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 780 787
imp 788 89
s 222
+ 790 1
s 519
= 791 792
imp 793 89
all 794
imp 795 89
* 790 127
s 797
= 7 798
imp 799 89
all 800
imp 801 89
* 1 798
+ 803 5
= 364 804
imp 805 89
all 806
imp 807 89
imp 808 89
imp 802 809
imp 810 89
s 18
+ 812 1
s 790
* 814 127
s 815
= 813 816
imp 817 89
all 818
imp 819 89
* 1 816
+ 821 18
= 364 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 820 827
imp 828 89
imp 811 829
imp 469 830
imp 796 831
all 832
all 833
all 834
s 561
* 836 5
s 837
= 665 838
imp 839 89
all 840
imp 841 89
* 1 838
+ 843 112
= 17 844
imp 845 89
all 846
imp 847 89
imp 848 89
imp 842 849
imp 850 89
imp 851 89
imp 835 852
imp 853 89
imp 854 89
imp 789 855
imp 856 89
imp 857 89
imp 772 858
imp 859 89
imp 860 89
all 861
imp 862 89
imp 863 89
all 864
imp 865 89
= 791 690
imp 867 89
all 868
imp 869 89
imp 870 831
all 871
all 872
all 873
* 563 5
s 875
= 665 876
imp 877 89
all 878
imp 879 89
* 1 876
+ 881 112
= 17 882
imp 883 89
all 884
imp 885 89
imp 886 89
imp 880 887
imp 888 89
imp 889 89
imp 874 890
imp 891 89
imp 892 89
imp 789 893
imp 894 89
imp 895 89
imp 772 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
s 690
s 905
= 791 906
imp 907 89
all 908
imp 909 89
imp 910 831
all 911
all 912
all 913
+ 112 127
s 915
+ 916 1
s 563
s 918
* 919 5
s 920
= 917 921
imp 922 89
all 923
imp 924 89
* 1 921
+ 926 915
= 17 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 925 932
imp 933 89
imp 934 89
imp 914 935
imp 936 89
imp 937 89
imp 789 938
imp 939 89
imp 940 89
imp 772 941
imp 942 89
imp 943 89
all 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 949 89
imp 904 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 866 955
all 956
all 957
= 791 0
imp 959 89
all 960
imp 961 89
imp 962 831
all 963
all 964
all 965
= 665 759
imp 967 89
all 968
imp 969 89
+ 764 112
= 17 971
imp 972 89
all 973
imp 974 89
imp 975 89
imp 970 976
imp 977 89
imp 978 89
imp 966 979
imp 980 89
imp 981 89
imp 789 982
imp 983 89
imp 984 89
imp 772 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 89
all 991
imp 992 89
imp 993 191
all 994
= 791 51
imp 996 89
all 997
imp 998 89
imp 999 831
all 1000
all 1001
all 1002
= 665 776
imp 1004 89
all 1005
imp 1006 89
+ 781 112
= 17 1008
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
imp 1007 1013
imp 1014 89
imp 1015 89
imp 1003 1016
imp 1017 89
imp 1018 89
imp 789 1019
imp 1020 89
imp 1021 89
imp 772 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
= 1 51
imp 1030 1031
all 1032
s 792
= 791 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 831
all 1039
all 1040
all 1041
s 836
* 1043 5
s 1044
= 665 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 112
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1049 1056
imp 1057 89
imp 1058 89
imp 1042 1059
imp 1060 89
imp 1061 89
imp 789 1062
imp 1063 89
imp 1064 89
imp 772 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
= 791 723
imp 1074 89
all 1075
imp 1076 89
imp 1077 831
all 1078
all 1079
all 1080
s 512
* 1082 5
s 1083
= 562 1084
imp 1085 89
all 1086
imp 1087 89
* 1 1084
+ 1089 127
= 17 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1088 1095
imp 1096 89
imp 1097 89
imp 1081 1098
imp 1099 89
imp 1100 89
imp 789 1101
imp 1102 89
imp 1103 89
imp 772 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
s 723
= 791 1113
imp 1114 89
all 1115
imp 1116 89
imp 1117 831
all 1118
all 1119
all 1120
s 1082
* 1122 5
s 1123
= 665 1124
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
imp 1137 89
imp 1121 1138
imp 1139 89
imp 1140 89
imp 789 1141
imp 1142 89
imp 1143 89
imp 772 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
= 17 8
imp 1153 89
imp 1152 1154
imp 1155 89
imp 1156 89
imp 1112 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1073 1165
all 1166
all 1167
= 562 876
imp 1169 89
all 1170
imp 1171 89
+ 881 127
= 17 1173
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
imp 1172 1178
imp 1179 89
imp 1180 89
imp 874 1181
imp 1182 89
imp 1183 89
imp 789 1184
imp 1185 89
imp 1186 89
imp 772 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 904 104
imp 1195 1196
all 1197
all 1198
= 791 905
imp 1200 89
all 1201
imp 1202 89
imp 1203 831
all 1204
all 1205
all 1206
* 918 5
s 1208
= 562 1209
imp 1210 89
all 1211
imp 1212 89
* 1 1209
+ 1214 127
= 17 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
imp 1213 1220
imp 1221 89
imp 1222 89
imp 1207 1223
imp 1224 89
imp 1225 89
imp 789 1226
imp 1227 89
imp 1228 89
imp 772 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
= 665 1209
imp 1238 89
all 1239
imp 1240 89
+ 1214 112
= 17 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1241 1247
imp 1248 89
imp 1249 89
imp 1207 1250
imp 1251 89
imp 1252 89
imp 789 1253
imp 1254 89
imp 1255 89
imp 772 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 104
imp 1237 1265
all 1266
all 1267
imp 1268 89
imp 1199 1269
imp 1270 89
all 1271
all 1199
= 665 1084
imp 1274 89
all 1275
imp 1276 89
+ 1089 112
= 17 1278
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 1277 1283
imp 1284 89
imp 1285 89
imp 1081 1286
imp 1287 89
imp 1288 89
imp 789 1289
imp 1290 89
imp 1291 89
imp 772 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
s 1113
= 791 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 831
all 1306
all 1307
all 1308
s 1122
* 1310 5
s 1311
= 917 1312
imp 1313 89
all 1314
imp 1315 89
* 1 1312
+ 1317 915
= 17 1318
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
imp 1316 1323
imp 1324 89
imp 1325 89
imp 1309 1326
imp 1327 89
imp 1328 89
imp 789 1329
imp 1330 89
imp 1331 89
imp 772 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 1300 1341
imp 1342 89
imp 1343 89
all 1344
v n10
= 791 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 831
all 1351
all 1352
all 1353
* 792 5
s 1355
= 665 1356
imp 1357 89
all 1358
imp 1359 89
* 1 1356
+ 1361 112
= 17 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1360 1367
imp 1368 89
imp 1369 89
imp 1354 1370
imp 1371 89
imp 1372 89
imp 789 1373
imp 1374 89
imp 1375 89
imp 772 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
s 1346
s 1385
= 791 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 831
all 1391
all 1392
all 1393
s 1034
* 1395 5
s 1396
= 917 1397
imp 1398 89
all 1399
imp 1400 89
* 1 1397
+ 1402 915
= 17 1403
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
imp 1401 1408
imp 1409 89
imp 1410 89
imp 1394 1411
imp 1412 89
imp 1413 89
imp 789 1414
imp 1415 89
imp 1416 89
imp 772 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 1384 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1152 1431
hyp
spec 957 17 1433
spec 1432 1 1434
mp 1264 1435 1433
+ 364 127
s 1437
+ 1438 1
= 1439 1312
imp 1440 89
all 1441
imp 1442 89
+ 1317 1437
= 17 1444
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
imp 1443 1449
imp 1450 89
imp 1451 89
imp 1309 1452
imp 1453 89
imp 1454 89
imp 789 1455
imp 1456 89
imp 1457 89
imp 772 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
+ 112 364
s 1467
+ 1468 1
= 1469 1397
imp 1470 89
all 1471
imp 1472 89
+ 1402 1467
= 17 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1473 1479
imp 1480 89
imp 1481 89
imp 1394 1482
imp 1483 89
imp 1484 89
imp 789 1485
imp 1486 89
imp 1487 89
imp 772 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
+ 563 1
= 1497 1084
imp 1498 89
all 1499
imp 1500 89
+ 1089 364
= 17 1502
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
imp 1501 1507
imp 1508 89
imp 1509 89
imp 1081 1510
imp 1511 89
imp 1512 89
imp 789 1513
imp 1514 89
imp 1515 89
imp 772 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
= 562 1356
imp 1525 89
all 1526
imp 1527 89
+ 1361 127
= 17 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1528 1534
imp 1535 89
imp 1536 89
imp 1354 1537
imp 1538 89
imp 1539 89
imp 789 1540
imp 1541 89
imp 1542 89
imp 772 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1384 104
imp 1551 1552
v n11
= 791 1554
imp 1555 89
all 1556
imp 1557 89
imp 1558 831
all 1559
all 1560
all 1561
* 905 5
s 1563
= 562 1564
imp 1565 89
all 1566
imp 1567 89
* 1 1564
+ 1569 127
= 17 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1568 1575
imp 1576 89
imp 1577 89
imp 1562 1578
imp 1579 89
imp 1580 89
imp 789 1581
imp 1582 89
imp 1583 89
imp 772 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
= 665 1564
imp 1593 89
all 1594
imp 1595 89
+ 1569 112
= 17 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1596 1602
imp 1603 89
imp 1604 89
imp 1562 1605
imp 1606 89
imp 1607 89
imp 789 1608
imp 1609 89
imp 1610 89
imp 772 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 104
imp 1592 1620
all 1621
spec 1199 112 1433
spec 1622 1 1623
spec 1553 17 1624
mp 1300 1433 1433
intro 1626
intro 1627
mp 1342 1433 1628
intro 1629
dne 1630
mp 1300 1625 1631
mp 1524 1632 1433
mp 1340 1433 1433
intro 1634
intro 1635
mp 1342 1433 1636
intro 1637
dne 1638
subst 1496 1 17 1633 1639
mp 1466 1433 1640
intro 1641
gen 1642
mp 1345 1436 1643
intro 1644
dne 1645
intro 1646
intro 1647
gen 1648
gen 1649
gen 1650
intro 1651
spec 1271 1 1433
mp 1199 1433 1433
intro 1654
intro 1655
mp 1270 1653 1656
intro 1657
dne 1658
gen 1659
mp 1273 1652 1660
intro 1661
= 562 921
imp 1663 89
all 1664
imp 1665 89
+ 926 127
= 17 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1666 1672
imp 1673 89
imp 1674 89
imp 914 1675
imp 1676 89
imp 1677 89
imp 789 1678
imp 1679 89
imp 1680 89
imp 772 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
= 665 921
imp 1690 89
all 1691
imp 1692 89
+ 926 112
= 17 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 1693 1699
imp 1700 89
imp 1701 89
imp 914 1702
imp 1703 89
imp 1704 89
imp 789 1705
imp 1706 89
imp 1707 89
imp 772 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 104
imp 1689 1717
all 1718
all 1719
imp 1720 89
imp 1268 1721
imp 1722 89
imp 1271 1723
all 1724
= 562 759
imp 1726 89
all 1727
imp 1728 89
+ 764 127
= 17 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1729 1735
imp 1736 89
imp 1737 89
imp 966 1738
imp 1739 89
imp 1740 89
imp 789 1741
imp 1742 89
imp 1743 89
imp 772 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 993 104
imp 1752 1753
all 1754
all 1755
= 562 776
imp 1757 89
all 1758
imp 1759 89
+ 781 127
= 17 1761
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
imp 1760 1766
imp 1767 89
imp 1768 89
imp 1003 1769
imp 1770 89
imp 1771 89
imp 789 1772
imp 1773 89
imp 1774 89
imp 772 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1030 104
imp 1783 1784
all 1785
all 1786
imp 1787 89
imp 1756 1788
imp 1789 89
ind 1271
= 17 1
= 1 5
spec 994 1 1433
mp 993 1794 1433
refl 1
law 1796
subst 1793 1 0 1795 1797
spec 994 5 1433
mp 1752 1799 1433
subst 1792 0 1 1798 1800
intro 1801
intro 1802
gen 1803
gen 1804
mp 1756 1433 1805
spec 1032 1 1433
mp 1030 1807 1433
subst 1793 1 51 1808 1797
spec 1032 5 1433
mp 1783 1810 1433
subst 1792 51 1 1809 1811
intro 1812
intro 1813
gen 1814
gen 1815
mp 1787 1806 1816
intro 1817
mp 1790 1791 1818
mp 1268 1433 1433
intro 1820
intro 1821
mp 1270 1433 1822
intro 1823
dne 1824
mp 1268 1433 1825
= 791 1385
imp 1827 89
all 1828
imp 1829 89
imp 1830 831
all 1831
all 1832
all 1833
* 1034 5
s 1835
= 665 1836
imp 1837 89
all 1838
imp 1839 89
* 1 1836
+ 1841 112
= 17 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1840 1847
imp 1848 89
imp 1849 89
imp 1834 1850
imp 1851 89
imp 1852 89
imp 789 1853
imp 1854 89
imp 1855 89
imp 772 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
= 112 8
imp 1865 89
imp 1864 1866
imp 1867 89
imp 1868 89
imp 1551 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
= 665 1312
imp 1877 89
all 1878
imp 1879 89
+ 1317 112
= 17 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1880 1886
imp 1887 89
imp 1888 89
imp 1309 1889
imp 1890 89
imp 1891 89
imp 789 1892
imp 1893 89
imp 1894 89
imp 772 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
s 1554
= 791 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 831
all 1909
all 1910
all 1911
* 906 5
s 1913
= 665 1914
imp 1915 89
all 1916
imp 1917 89
* 1 1914
+ 1919 112
= 17 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1918 1925
imp 1926 89
imp 1927 89
imp 1912 1928
imp 1929 89
imp 1930 89
imp 789 1931
imp 1932 89
imp 1933 89
imp 772 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 1154
imp 1943 89
imp 1944 89
imp 1592 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1903 1953
spec 1167 17 1433
spec 1954 5 1955
mp 1689 1956 1433
= 112 17
v n12
= 791 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 831
all 1964
all 1965
all 1966
* 1113 5
s 1968
= 562 1969
imp 1970 89
all 1971
imp 1972 89
* 1 1969
+ 1974 127
= 17 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1973 1980
imp 1981 89
imp 1982 89
imp 1967 1983
imp 1984 89
imp 1985 89
imp 789 1986
imp 1987 89
imp 1988 89
imp 772 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
s 1959
= 791 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 831
all 2003
all 2004
all 2005
* 1301 5
s 2007
= 665 2008
imp 2009 89
all 2010
imp 2011 89
* 1 2008
+ 2013 112
= 17 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2012 2019
imp 2020 89
imp 2021 89
imp 2006 2022
imp 2023 89
imp 2024 89
imp 789 2025
imp 2026 89
imp 2027 89
imp 772 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
= 127 8
imp 2037 89
imp 2036 2038
imp 2039 89
imp 2040 89
imp 1997 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
= 1497 1397
imp 2049 89
all 2050
imp 2051 89
+ 1402 364
= 17 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 2052 2058
imp 2059 89
imp 2060 89
imp 1394 2061
imp 2062 89
imp 2063 89
imp 789 2064
imp 2065 89
imp 2066 89
imp 772 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
s 1904
= 791 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 831
all 2081
all 2082
all 2083
s 906
* 2085 5
s 2086
= 665 2087
imp 2088 89
all 2089
imp 2090 89
* 1 2087
+ 2092 112
= 17 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2091 2098
imp 2099 89
imp 2100 89
imp 2084 2101
imp 2102 89
imp 2103 89
imp 789 2104
imp 2105 89
imp 2106 89
imp 772 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
v n13
= 791 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 831
all 2121
all 2122
all 2123
* 1385 5
s 2125
= 562 2126
imp 2127 89
all 2128
imp 2129 89
* 1 2126
+ 2131 127
= 17 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2130 2137
imp 2138 89
imp 2139 89
imp 2124 2140
imp 2141 89
imp 2142 89
imp 789 2143
imp 2144 89
imp 2145 89
imp 772 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
s 2116
= 791 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 831
all 2160
all 2161
all 2162
* 1386 5
s 2164
= 665 2165
imp 2166 89
all 2167
imp 2168 89
* 1 2165
+ 2170 112
= 17 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 2169 2176
imp 2177 89
imp 2178 89
imp 2163 2179
imp 2180 89
imp 2181 89
imp 789 2182
imp 2183 89
imp 2184 89
imp 772 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 1154
imp 2194 89
imp 2195 89
imp 2154 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2115 2204
spec 1167 127 1433
spec 2205 17 2206
mp 2075 2207 1433
= 127 112
= 364 127
= 512 1
+ 112 17
+ 127 112
= 2213 1
= 1 364
refl 127
law 2216
subst 2215 127 8 1433 2217
+ 1 112
= 2219 18
= 1 127
+ 1082 1
= 2222 1969
imp 2223 89
all 2224
imp 2225 89
+ 1974 512
= 17 2227
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
imp 2226 2232
imp 2233 89
imp 2234 89
imp 1967 2235
imp 2236 89
imp 2237 89
imp 789 2238
imp 2239 89
imp 2240 89
imp 772 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
+ 792 1
= 2250 2126
imp 2251 89
all 2252
imp 2253 89
+ 2131 519
= 17 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2254 2260
imp 2261 89
imp 2262 89
imp 2124 2263
imp 2264 89
imp 2265 89
imp 789 2266
imp 2267 89
imp 2268 89
imp 772 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
= 665 2126
imp 2278 89
all 2279
imp 2280 89
+ 2131 112
= 17 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 2281 2287
imp 2288 89
imp 2289 89
imp 2124 2290
imp 2291 89
imp 2292 89
imp 789 2293
imp 2294 89
imp 2295 89
imp 772 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
= 127 1
imp 2304 2305
imp 2277 2306
v n14
= 791 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 831
all 2313
all 2314
all 2315
* 1904 5
s 2317
= 562 2318
imp 2319 89
all 2320
imp 2321 89
* 1 2318
+ 2323 127
= 17 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2322 2329
imp 2330 89
imp 2331 89
imp 2316 2332
imp 2333 89
imp 2334 89
imp 789 2335
imp 2336 89
imp 2337 89
imp 772 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
= 665 2318
imp 2347 89
all 2348
imp 2349 89
+ 2323 112
= 17 2351
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 2350 2356
imp 2357 89
imp 2358 89
imp 2316 2359
imp 2360 89
imp 2361 89
imp 789 2362
imp 2363 89
imp 2364 89
imp 772 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 104
imp 2346 2374
all 2375
all 2376
s 2308
= 791 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 831
all 2383
all 2384
all 2385
* 2076 5
s 2387
= 562 2388
imp 2389 89
all 2390
imp 2391 89
* 1 2388
+ 2393 127
= 17 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2392 2399
imp 2400 89
imp 2401 89
imp 2386 2402
imp 2403 89
imp 2404 89
imp 789 2405
imp 2406 89
imp 2407 89
imp 772 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
= 665 2388
imp 2417 89
all 2418
imp 2419 89
+ 2393 112
= 17 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2420 2426
imp 2427 89
imp 2428 89
imp 2386 2429
imp 2430 89
imp 2431 89
imp 789 2432
imp 2433 89
imp 2434 89
imp 772 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 104
imp 2416 2444
all 2445
all 2446
imp 2447 89
imp 2377 2448
mp 2377 1433 1433
intro 2450
intro 2451
mp 2449 1433 2452
intro 2453
dne 2454
spec 2376 112 2455
spec 2307 5 2456
mp 2249 2457 1433
mp 1997 2458 1433
refl 112
law 2460
subst 2221 112 5 2459 2461
= 25 18
= 1 112
= 1497 2008
imp 2465 89
all 2466
imp 2467 89
+ 2013 364
= 17 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 2468 2474
imp 2475 89
imp 2476 89
imp 2006 2477
imp 2478 89
imp 2479 89
imp 789 2480
imp 2481 89
imp 2482 89
imp 772 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
= 2222 2165
imp 2492 89
all 2493
imp 2494 89
+ 2170 512
= 17 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2495 2501
imp 2502 89
imp 2503 89
imp 2163 2504
imp 2505 89
imp 2506 89
imp 789 2507
imp 2508 89
imp 2509 89
imp 772 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
= 112 1
imp 2193 2519
imp 2518 2520
mp 2447 1433 1433
intro 2522
intro 2523
mp 2449 1433 2524
intro 2525
dne 2526
spec 2446 17 2527
spec 2521 1 2528
mp 2491 2529 1433
mp 2036 2530 1433
refl 17
law 2532
subst 2464 17 1 2531 2533
refl 8
law 2535
subst 2463 1 17 2534 2536
subst 2220 5 112 2462 2537
subst 2214 8 127 2218 2538
subst 2211 2212 127 2539 1433
intro 2540
mp 2037 1433 1433
intro 2542
intro 2543
mp 2039 1433 2544
intro 2545
dne 2546
mp 2037 2541 2547
intro 2548
mp 2036 1433 1433
intro 2550
intro 2551
mp 2039 1433 2552
intro 2553
dne 2554
mp 2036 2549 2555
intro 2556
mp 2040 1433 1433
intro 2558
intro 2559
mp 2042 1433 2560
intro 2561
dne 2562
mp 2040 2557 2563
intro 2564
mp 1997 1433 1433
intro 2566
intro 2567
mp 2042 1433 2568
intro 2569
dne 2570
mp 1997 2565 2571
intro 2572
mp 2043 2573 1433
mp 2210 1433 2574
intro 2575
gen 2576
mp 2045 1433 2577
intro 2578
dne 2579
mp 2209 1433 2580
intro 2581
gen 2582
mp 2048 2208 2583
intro 2584
dne 2585
intro 2586
mp 1865 1433 1433
intro 2588
intro 2589
mp 1867 1433 2590
intro 2591
dne 2592
mp 1865 2587 2593
intro 2594
mp 1864 1433 1433
intro 2596
intro 2597
mp 1867 1433 2598
intro 2599
dne 2600
mp 1864 2595 2601
intro 2602
mp 1868 1433 1433
intro 2604
intro 2605
mp 1870 1433 2606
intro 2607
dne 2608
mp 1868 2603 2609
intro 2610
mp 1551 1433 1433
intro 2612
intro 2613
mp 1870 1433 2614
intro 2615
dne 2616
mp 1551 2611 2617
intro 2618
mp 1871 2619 1433
mp 1958 1433 2620
intro 2621
gen 2622
mp 1873 1433 2623
intro 2624
dne 2625
mp 37 1433 2626
intro 2627
gen 2628
mp 1876 1957 2629
intro 2630
dne 2631
intro 2632
intro 2633
gen 2634
gen 2635
mp 1720 1826 2636
intro 2637
intro 2638
gen 2639
mp 1725 1819 2640
mp 1272 1662 2641
intro 2642
imp 1876 89
imp 1942 2038
imp 2645 89
imp 2646 89
imp 1592 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
* 563 17
s 2656
= 7 2657
imp 2658 89
all 2659
imp 2660 89
* 1 2657
+ 2662 5
= 112 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 2661 2668
imp 2669 89
imp 2670 89
all 2671
= 364 257
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 246 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
all 2682
spec 274 5 1433
spec 2683 1 2684
spec 272 112 2685
= 364 8
imp 2687 89
imp 2036 2688
imp 2689 89
imp 2690 89
imp 1997 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
* 1122 112
s 2700
= 7 2701
imp 2702 89
all 2703
imp 2704 89
* 1 2701
+ 2706 5
= 127 2707
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
imp 2705 2712
imp 2713 89
imp 2714 89
all 2715
imp 747 89
all 2717
imp 2718 89
= 512 257
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 246 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
all 2729
spec 274 17 1433
spec 2730 5 2731
spec 2719 561 2732
= 512 8
imp 2734 89
imp 2193 2735
imp 2736 89
imp 2737 89
imp 2154 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
= 1497 1969
imp 2747 89
all 2748
imp 2749 89
+ 1974 364
= 17 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 2750 2756
imp 2757 89
imp 2758 89
imp 1967 2759
imp 2760 89
imp 2761 89
imp 789 2762
imp 2763 89
imp 2764 89
imp 772 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
= 364 25
imp 2774 89
imp 2036 2775
imp 2776 89
imp 2777 89
imp 2773 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
spec 2744 5 1433
spec 2781 1 1433
= 364 765
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 763 2790
imp 2791 89
= 364 782
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
imp 780 2797
imp 2798 89
= 690 462
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
imp 460 2804
imp 2805 89
= 690 804
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 802 2811
imp 2812 89
= 690 822
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 820 2818
imp 2819 89
imp 2813 2820
imp 2806 2821
imp 1350 2822
all 2823
all 2824
all 2825
= 364 1362
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 1360 2831
imp 2832 89
imp 2833 89
imp 2826 2834
imp 2835 89
imp 2836 89
imp 2799 2837
imp 2838 89
imp 2839 89
imp 2792 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
spec 1590 112 1433
* 51 112
s 2847
= 216 2848
imp 2849 89
all 2850
imp 2851 89
* 1 2848
+ 2853 0
= 127 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 2852 2859
imp 2860 89
* 773 112
s 2862
= 774 2863
imp 2864 89
all 2865
imp 2866 89
* 1 2863
+ 2868 51
= 127 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2867 2874
imp 2875 89
* 222 512
s 2877
= 169 2878
imp 2879 89
all 2880
imp 2881 89
* 1 2878
+ 2883 17
= 519 2884
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 2882 2889
imp 2890 89
* 790 512
s 2892
= 7 2893
imp 2894 89
all 2895
imp 2896 89
* 1 2893
+ 2898 5
= 519 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 2897 2904
imp 2905 89
* 814 512
s 2907
= 813 2908
imp 2909 89
all 2910
imp 2911 89
* 1 2908
+ 2913 18
= 519 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2912 2919
imp 2920 89
imp 2906 2921
imp 2891 2922
imp 1077 2923
all 2924
all 2925
all 2926
* 1082 112
s 2928
= 169 2929
imp 2930 89
all 2931
imp 2932 89
* 1 2929
+ 2934 17
= 127 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2933 2940
imp 2941 89
imp 2942 89
imp 2927 2943
imp 2944 89
imp 2945 89
imp 2876 2946
imp 2947 89
imp 2948 89
imp 2861 2949
imp 2950 89
spec 2843 17 1433
mp 2861 1433 1433
mp 2876 1433 1433
+ 836 1
= 2955 1386
imp 2956 89
all 2957
imp 2958 89
* 561 519
s 2960
= 665 2961
imp 2962 89
all 2963
imp 2964 89
* 1 2961
+ 2966 112
= 690 2967
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
imp 2965 2972
imp 2973 89
* 836 519
s 2975
= 7 2976
imp 2977 89
all 2978
imp 2979 89
* 1 2976
+ 2981 5
= 690 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2980 2987
imp 2988 89
s 135
+ 2990 1
* 1043 519
s 2992
= 2991 2993
imp 2994 89
all 2995
imp 2996 89
* 1 2993
+ 2998 135
= 690 2999
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
imp 2997 3004
imp 3005 89
imp 2989 3006
imp 2974 3007
imp 2959 3008
+ 918 1
= 3010 2076
imp 3011 89
all 3012
imp 3013 89
* 563 690
s 3015
= 169 3016
imp 3017 89
all 3018
imp 3019 89
* 1 3016
+ 3021 17
= 723 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 3020 3027
imp 3028 89
* 918 690
s 3030
= 7 3031
imp 3032 89
all 3033
imp 3034 89
* 1 3031
+ 3036 5
= 723 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3035 3042
imp 3043 89
* 919 690
s 3045
= 813 3046
imp 3047 89
all 3048
imp 3049 89
* 1 3046
+ 3051 18
= 723 3052
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
imp 3050 3057
imp 3058 89
imp 3044 3059
imp 3029 3060
imp 3014 3061
all 3062
s 1998
= 791 3064
imp 3065 89
all 3066
imp 3067 89
* 222 723
s 3069
= 169 3070
imp 3071 89
all 3072
imp 3073 89
* 1 3070
+ 3075 17
= 1346 3076
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
imp 3074 3081
imp 3082 89
* 790 723
s 3084
= 7 3085
imp 3086 89
all 3087
imp 3088 89
* 1 3085
+ 3090 5
= 1346 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3089 3096
imp 3097 89
* 814 723
s 3099
= 813 3100
imp 3101 89
all 3102
imp 3103 89
* 1 3100
+ 3105 18
= 1346 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 3104 3111
imp 3112 89
imp 3098 3113
imp 3083 3114
imp 3068 3115
all 3116
all 3117
spec 3118 17 1433
spec 3063 5 3119
spec 3009 1 3120
+ 723 1
= 3122 1301
imp 3123 89
all 3124
imp 3125 89
= 2955 1346
imp 3127 89
all 3128
imp 3129 89
+ 1346 1
= 3131 5
imp 3132 89
all 3133
imp 3134 89
= 2955 5
imp 3136 89
all 3137
imp 3138 89
imp 3135 3139
imp 3130 3140
= 3010 17
imp 3142 89
all 3143
imp 3144 89
= 3010 5
imp 3146 89
all 3147
imp 3148 89
imp 108 3149
imp 3145 3150
all 3151
s 168
spec 125 3153 1433
spec 3152 690 3154
spec 3141 906 3155
mp 1077 3156 1433
+ 1113 1
= 3158 1301
imp 3159 89
all 3160
imp 3161 89
= 3122 1113
imp 3163 89
all 3164
imp 3165 89
= 3131 1385
imp 3167 89
all 3168
imp 3169 89
+ 1385 1
= 3171 5
imp 3172 89
all 3173
imp 3174 89
imp 3175 3135
imp 3170 3176
+ 1554 1
= 3178 17
imp 3179 89
all 3180
imp 3181 89
= 3178 5
imp 3183 89
all 3184
imp 3185 89
imp 108 3186
imp 3182 3187
all 3188
spec 125 690 1433
spec 3189 905 3190
spec 3177 906 3191
spec 102 690 1433
mp 3166 3192 3193
= 3158 1113
imp 3195 89
all 3196
imp 3197 89
= 3171 1385
imp 3199 89
all 3200
imp 3201 89
imp 3175 3175
imp 3202 3203
+ 1904 1
= 3205 17
imp 3206 89
all 3207
imp 3208 89
= 3205 5
imp 3210 89
all 3211
imp 3212 89
imp 108 3213
imp 3209 3214
all 3215
spec 125 905 1433
spec 3216 905 3217
spec 3204 906 3218
spec 92 905 1433
mp 3198 3219 3220
spec 102 905 1433
mp 3162 3221 3222
mp 3162 3194 3223
mp 3126 3157 3224
mp 1305 3121 3225
mp 2891 3226 1433
mp 2906 3227 1433
intro 3228
intro 3229
intro 3230
gen 3231
gen 3232
gen 3233
mp 2927 1433 3234
mp 2942 3235 1433
intro 3236
mp 2945 2954 3237
intro 3238
mp 2948 2953 3239
intro 3240
mp 2951 2952 3241
intro 3242
mp 2845 2846 3243
intro 3244
mp 1592 1433 3245
imp 1830 2822
all 3247
all 3248
all 3249
= 169 1836
imp 3251 89
all 3252
imp 3253 89
+ 1841 17
= 364 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3254 3260
imp 3261 89
imp 3262 89
imp 3250 3263
imp 3264 89
imp 3265 89
imp 2799 3266
imp 3267 89
imp 3268 89
imp 2792 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
spec 1940 112 1433
imp 1117 2923
all 3276
all 3277
all 3278
imp 3279 2715
imp 3280 89
imp 3281 89
imp 2876 3282
imp 3283 89
imp 3284 89
imp 2861 3285
imp 3286 89
spec 3272 17 1433
= 2955 1385
imp 3289 89
all 3290
imp 3291 89
imp 3175 3139
imp 3292 3293
spec 3152 905 3154
spec 3294 906 3295
mp 1117 3296 1433
mp 3162 3297 3222
mp 1305 3121 3298
mp 2891 3299 1433
mp 2906 3300 1433
intro 3301
intro 3302
intro 3303
gen 3304
gen 3305
gen 3306
mp 3279 1433 3307
mp 2714 3308 1433
intro 3309
mp 3281 2954 3310
intro 3311
mp 3284 2953 3312
intro 3313
mp 3287 3288 3314
intro 3315
mp 3274 3275 3316
intro 3317
mp 1942 1433 3318
* 1310 112
s 3320
= 813 3321
imp 3322 89
all 3323
imp 3324 89
* 1 3321
+ 3326 18
= 127 3327
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 3325 3332
imp 3333 89
= 1497 3321
imp 3335 89
all 3336
imp 3337 89
+ 3326 364
= 127 3339
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 3338 3344
imp 3345 89
* 1395 127
s 3347
= 2222 3348
imp 3349 89
all 3350
imp 3351 89
* 1 3348
+ 3353 512
= 364 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 3352 3359
imp 3360 89
= 7 3348
imp 3362 89
all 3363
imp 3364 89
+ 3353 5
= 364 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3365 3371
imp 3372 89
= 364 1
imp 3373 3374
imp 3361 3375
* 2085 364
s 3377
= 169 3378
imp 3379 89
all 3380
imp 3381 89
* 1 3378
+ 3383 17
= 512 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 3382 3389
imp 3390 89
= 7 3378
imp 3392 89
all 3393
imp 3394 89
+ 3383 5
= 512 3396
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3395 3401
imp 3402 89
imp 3403 104
imp 3391 3404
all 3405
= 7 2878
imp 3407 89
all 3408
imp 3409 89
+ 2883 5
= 519 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3410 3416
imp 3417 89
imp 3418 104
imp 2891 3419
all 3420
all 3421
= 690 617
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 616 3427
imp 3428 89
imp 3429 104
imp 2806 3430
all 3431
all 3432
all 3433
spec 630 112 1433
spec 3434 17 3435
spec 3422 918 3436
spec 3406 127 3437
spec 3376 8 3438
mp 3346 3439 1433
+ 1122 1
= 3441 1122
imp 3442 89
all 3443
imp 3444 89
+ 1034 1
= 3446 1034
imp 3447 89
all 3448
imp 3449 89
* 792 127
s 3451
= 665 3452
imp 3453 89
all 3454
imp 3455 89
* 1 3452
+ 3457 112
= 364 3458
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
imp 3456 3463
imp 3464 89
* 1034 127
s 3466
= 7 3467
imp 3468 89
all 3469
imp 3470 89
* 1 3467
+ 3472 5
= 364 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 3471 3478
imp 3479 89
= 2991 3348
imp 3481 89
all 3482
imp 3483 89
+ 3353 135
= 364 3485
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 3484 3490
imp 3491 89
imp 3480 3492
imp 3465 3493
imp 3450 3494
+ 906 1
= 3496 906
imp 3497 89
all 3498
imp 3499 89
* 905 364
s 3501
= 169 3502
imp 3503 89
all 3504
imp 3505 89
* 1 3502
+ 3507 17
= 512 3508
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 3506 3513
imp 3514 89
* 906 364
s 3516
= 7 3517
imp 3518 89
all 3519
imp 3520 89
* 1 3517
+ 3522 5
= 512 3523
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 3521 3528
imp 3529 89
= 813 3378
imp 3531 89
all 3532
imp 3533 89
+ 3383 18
= 512 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 3534 3540
imp 3541 89
imp 3530 3542
imp 3515 3543
imp 3500 3544
all 3545
imp 1305 2923
all 3547
all 3548
spec 3549 364 1433
spec 3546 5 3550
spec 3495 1 3551
spec 92 918 1433
mp 3445 3552 3553
mp 2942 3554 1433
mp 2714 3555 1433
mp 3334 3440 3556
mp 2037 3319 3557
intro 3558
mp 2646 3246 3559
intro 3560
mp 2649 2785 3561
intro 3562
mp 2783 2784 3563
intro 3564
mp 2746 1433 3565
intro 3566
gen 3567
mp 2716 2733 3568
intro 3569
dne 3570
mp 2699 1433 3571
intro 3572
gen 3573
mp 2672 2686 3574
intro 3575
dne 3576
intro 3577
mp 1058 1433 1433
intro 3579
intro 3580
mp 1060 1433 3581
intro 3582
dne 3583
mp 1058 3578 3584
intro 3585
mp 1042 1433 1433
intro 3587
intro 3588
mp 1060 1433 3589
intro 3590
dne 3591
mp 1042 3586 3592
intro 3593
mp 1061 1433 1433
intro 3595
intro 3596
mp 1063 1433 3597
intro 3598
dne 3599
mp 1061 3594 3600
intro 3601
mp 789 1433 1433
intro 3603
intro 3604
mp 1063 1433 3605
intro 3606
dne 3607
mp 789 3602 3608
intro 3609
mp 1064 1433 1433
intro 3611
intro 3612
mp 1066 1433 3613
intro 3614
dne 3615
mp 1064 3610 3616
intro 3617
mp 772 1433 1433
intro 3619
intro 3620
mp 1066 1433 3621
intro 3622
dne 3623
mp 772 3618 3624
intro 3625
mp 1067 3626 1433
mp 2655 1433 3627
intro 3628
gen 3629
mp 1069 1433 3630
intro 3631
dne 3632
mp 2644 1433 3633
intro 3634
gen 3635
mp 1072 1433 3636
intro 3637
dne 3638
intro 3639
gen 3640
gen 3641
mp 1168 2643 3642
intro 3643
= 5 51
= 17 51
* 773 17
s 3647
= 562 3648
imp 3649 89
all 3650
imp 3651 89
* 1 3648
+ 3653 127
= 112 3654
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 3652 3659
imp 3660 89
= 7 3648
imp 3662 89
all 3663
imp 3664 89
+ 3653 5
= 112 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3665 3671
imp 3672 89
imp 3673 2519
imp 3661 3674
= 169 2863
imp 3676 89
all 3677
imp 3678 89
+ 2868 17
= 127 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 3679 3685
imp 3686 89
= 7 2863
imp 3688 89
all 3689
imp 3690 89
+ 2868 5
= 127 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3691 3697
imp 3698 89
imp 3699 104
imp 3687 3700
all 3701
= 512 462
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 460 3707
imp 3708 89
= 512 617
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 616 3714
imp 3715 89
imp 3716 104
imp 3709 3717
all 3718
all 3719
all 3720
spec 630 5 1433
spec 3721 1 3722
spec 628 51 3723
spec 3702 17 3724
spec 3675 51 3725
mp 1015 3726 1433
mp 789 3727 1433
intro 3728
mp 1015 1433 1433
intro 3730
intro 3731
mp 1017 1433 3732
intro 3733
dne 3734
mp 1015 3729 3735
intro 3736
mp 1003 1433 1433
intro 3738
intro 3739
mp 1017 1433 3740
intro 3741
dne 3742
mp 1003 3737 3743
intro 3744
mp 1018 1433 1433
intro 3746
intro 3747
mp 1020 1433 3748
intro 3749
dne 3750
mp 1018 3745 3751
intro 3752
mp 1020 1433 3605
intro 3754
dne 3755
mp 789 3753 3756
intro 3757
mp 1021 1433 1433
intro 3759
intro 3760
mp 1023 1433 3761
intro 3762
dne 3763
mp 1021 3758 3764
intro 3765
mp 1023 1433 3621
intro 3767
dne 3768
mp 772 3766 3769
intro 3770
mp 1024 3771 1433
mp 3646 1433 3772
intro 3773
gen 3774
mp 1026 1433 3775
intro 3776
dne 3777
mp 3645 1433 3778
intro 3779
gen 3780
mp 1029 1433 3781
intro 3782
dne 3783
intro 3784
gen 3785
mp 1033 3644 3786
intro 3787
= 5 0
= 17 0
* 51 17
s 3791
= 562 3792
imp 3793 89
all 3794
imp 3795 89
* 1 3792
+ 3797 127
= 112 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 3796 3803
imp 3804 89
= 7 3792
imp 3806 89
all 3807
imp 3808 89
+ 3797 5
= 112 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 3809 3815
imp 3816 89
imp 3817 2519
imp 3805 3818
= 169 2848
imp 3820 89
all 3821
imp 3822 89
+ 2853 17
= 127 3824
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
imp 3823 3829
imp 3830 89
= 7 2848
imp 3832 89
all 3833
imp 3834 89
+ 2853 5
= 127 3836
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
imp 3835 3841
imp 3842 89
imp 3843 104
imp 3831 3844
all 3845
spec 628 0 3723
spec 3846 17 3847
spec 3819 0 3848
mp 978 3849 1433
mp 772 3850 1433
intro 3851
mp 978 1433 1433
intro 3853
intro 3854
mp 980 1433 3855
intro 3856
dne 3857
mp 978 3852 3858
intro 3859
mp 966 1433 1433
intro 3861
intro 3862
mp 980 1433 3863
intro 3864
dne 3865
mp 966 3860 3866
intro 3867
mp 981 1433 1433
intro 3869
intro 3870
mp 983 1433 3871
intro 3872
dne 3873
mp 981 3868 3874
intro 3875
mp 983 1433 3605
intro 3877
dne 3878
mp 789 3876 3879
intro 3880
mp 984 1433 1433
intro 3882
intro 3883
mp 986 1433 3884
intro 3885
dne 3886
mp 984 3881 3887
intro 3888
mp 986 1433 3621
intro 3890
dne 3891
mp 772 3889 3892
intro 3893
mp 987 3894 1433
mp 3790 1433 3895
intro 3896
gen 3897
mp 989 1433 3898
intro 3899
dne 3900
mp 3789 1433 3901
intro 3902
gen 3903
mp 992 1433 3904
intro 3905
dne 3906
intro 3907
gen 3908
mp 995 3788 3909
intro 3910
= 1469 1312
imp 3912 89
all 3913
imp 3914 89
+ 1317 1467
= 17 3916
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
imp 3915 3921
imp 3922 89
imp 3923 89
imp 1309 3924
imp 3925 89
imp 3926 89
imp 789 3927
imp 3928 89
imp 3929 89
imp 772 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 1300 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
+ 112 512
s 3945
+ 3946 1
= 3947 1397
imp 3948 89
all 3949
imp 3950 89
+ 1402 3945
= 17 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3951 3957
imp 3958 89
imp 3959 89
imp 1394 3960
imp 3961 89
imp 3962 89
imp 789 3963
imp 3964 89
imp 3965 89
imp 772 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
imp 1384 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
+ 112 519
s 3981
+ 3982 1
= 3983 2087
imp 3984 89
all 3985
imp 3986 89
+ 2092 3981
= 17 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3987 3993
imp 3994 89
imp 3995 89
imp 2084 3996
imp 3997 89
imp 3998 89
imp 789 3999
imp 4000 89
imp 4001 89
imp 772 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
imp 1619 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
spec 4014 1 1433
= 127 765
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 763 4022
imp 4023 89
= 127 782
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 780 4029
imp 4030 89
= 519 462
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
imp 460 4036
imp 4037 89
= 519 804
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 802 4043
imp 4044 89
= 519 822
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 820 4050
imp 4051 89
imp 4045 4052
imp 4038 4053
imp 1077 4054
all 4055
all 4056
all 4057
= 169 1084
imp 4059 89
all 4060
imp 4061 89
+ 1089 17
= 127 4063
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 4062 4068
imp 4069 89
imp 4070 89
imp 4058 4071
imp 4072 89
imp 4073 89
imp 4031 4074
imp 4075 89
imp 4076 89
imp 4024 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
spec 1382 17 1433
= 216 3792
imp 4084 89
all 4085
imp 4086 89
+ 3797 0
= 112 4088
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
imp 4087 4093
imp 4094 89
= 774 3648
imp 4096 89
all 4097
imp 4098 89
+ 3653 51
= 112 4100
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
imp 4099 4105
imp 4106 89
= 169 384
imp 4108 89
all 4109
imp 4110 89
* 1 384
+ 4112 17
= 512 4113
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
imp 4111 4118
imp 4119 89
* 790 364
s 4121
= 7 4122
imp 4123 89
all 4124
imp 4125 89
* 1 4122
+ 4127 5
= 512 4128
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
imp 4126 4133
imp 4134 89
* 814 364
s 4136
= 813 4137
imp 4138 89
all 4139
imp 4140 89
* 1 4137
+ 4142 18
= 512 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4141 4148
imp 4149 89
imp 4135 4150
imp 4120 4151
imp 870 4152
all 4153
all 4154
all 4155
imp 4156 2671
imp 4157 89
imp 4158 89
imp 4107 4159
imp 4160 89
imp 4161 89
imp 4095 4162
imp 4163 89
spec 4080 5 1433
mp 4095 1433 1433
mp 4107 1433 1433
= 2955 1113
imp 4168 89
all 4169
imp 4170 89
* 561 512
s 4172
= 665 4173
imp 4174 89
all 4175
imp 4176 89
* 1 4173
+ 4178 112
= 519 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 4177 4184
imp 4185 89
* 836 512
s 4187
= 7 4188
imp 4189 89
all 4190
imp 4191 89
* 1 4188
+ 4193 5
= 519 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4192 4199
imp 4200 89
* 1043 512
s 4202
= 2991 4203
imp 4204 89
all 4205
imp 4206 89
* 1 4203
+ 4208 135
= 519 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 4207 4214
imp 4215 89
imp 4201 4216
imp 4186 4217
imp 4171 4218
= 3010 1385
imp 4220 89
all 4221
imp 4222 89
* 563 519
s 4224
= 169 4225
imp 4226 89
all 4227
imp 4228 89
* 1 4225
+ 4230 17
= 690 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 4229 4236
imp 4237 89
* 918 519
s 4239
= 7 4240
imp 4241 89
all 4242
imp 4243 89
* 1 4240
+ 4245 5
= 690 4246
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 4244 4251
imp 4252 89
* 919 519
s 4254
= 813 4255
imp 4256 89
all 4257
imp 4258 89
* 1 4255
+ 4260 18
= 690 4261
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
imp 4259 4266
imp 4267 89
imp 4253 4268
imp 4238 4269
imp 4223 4270
all 4271
* 222 690
s 4273
= 169 4274
imp 4275 89
all 4276
imp 4277 89
* 1 4274
+ 4279 17
= 723 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 4278 4285
imp 4286 89
* 790 690
s 4288
= 7 4289
imp 4290 89
all 4291
imp 4292 89
* 1 4289
+ 4294 5
= 723 4295
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
imp 4293 4300
imp 4301 89
* 814 690
s 4303
= 813 4304
imp 4305 89
all 4306
imp 4307 89
* 1 4304
+ 4309 18
= 723 4310
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 4308 4315
imp 4316 89
imp 4302 4317
imp 4287 4318
imp 1908 4319
all 4320
all 4321
spec 4322 17 1433
spec 4272 5 4323
spec 4219 1 4324
+ 690 1
= 4326 905
imp 4327 89
all 4328
imp 4329 89
= 2955 723
imp 4331 89
all 4332
imp 4333 89
= 3122 5
imp 4335 89
all 4336
imp 4337 89
imp 4338 3139
imp 4334 4339
spec 3152 519 3154
spec 4340 792 4341
mp 870 4342 1433
spec 102 519 1433
mp 4330 4343 4344
mp 1203 4325 4345
mp 4120 4346 1433
mp 4135 4347 1433
intro 4348
intro 4349
intro 4350
gen 4351
gen 4352
gen 4353
mp 4156 1433 4354
mp 2670 4355 1433
intro 4356
mp 4158 4167 4357
intro 4358
mp 4161 4166 4359
intro 4360
mp 4164 4165 4361
intro 4362
mp 4082 4083 4363
intro 4364
mp 1384 1433 4365
= 169 1301
imp 4367 89
all 4368
imp 4369 89
imp 528 264
imp 4370 4371
all 4372
all 4373
imp 4374 89
imp 3959 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
= 169 1386
imp 4383 89
all 4384
imp 4385 89
imp 4386 700
all 4387
all 4388
imp 4389 89
imp 2100 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 732 264
imp 683 4399
all 4400
all 4401
imp 4402 89
imp 679 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
all 4411
= 1346 692
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
imp 689 4417
imp 4418 89
imp 4419 264
imp 683 4420
all 4421
all 4422
imp 4423 89
imp 679 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
all 4432
all 4433
spec 715 17 1433
spec 4434 5 4435
spec 4412 836 4436
spec 4398 2219 4437
+ 127 519
s 4439
+ 4440 1
= 4441 2087
imp 4442 89
all 4443
imp 4444 89
+ 2092 4439
= 17 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4445 4451
imp 4452 89
imp 4453 89
imp 2084 4454
imp 4455 89
imp 4456 89
imp 789 4457
imp 4458 89
imp 4459 89
imp 772 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 3068 831
all 4469
all 4470
all 4471
+ 364 690
s 4473
+ 4474 1
s 1301
* 4476 5
s 4477
= 4475 4478
imp 4479 89
all 4480
imp 4481 89
* 1 4478
+ 4483 4473
= 17 4484
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
imp 4482 4489
imp 4490 89
imp 4491 89
imp 4472 4492
imp 4493 89
imp 4494 89
imp 789 4495
imp 4496 89
imp 4497 89
imp 772 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
= 112 765
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 763 4511
imp 4512 89
= 112 782
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 780 4518
imp 4519 89
= 512 804
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 802 4525
imp 4526 89
= 512 822
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
imp 820 4532
imp 4533 89
imp 4527 4534
imp 3709 4535
imp 2080 4536
all 4537
all 4538
all 4539
= 112 4446
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 4445 4545
imp 4546 89
imp 4547 89
imp 4540 4548
imp 4549 89
imp 4550 89
imp 4520 4551
imp 4552 89
imp 4553 89
imp 4513 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
spec 4504 5 1433
spec 4557 1 1433
* 51 127
s 4562
= 216 4563
imp 4564 89
all 4565
imp 4566 89
* 1 4563
+ 4568 0
= 364 4569
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 4567 4574
imp 4575 89
= 216 1034
imp 4577 89
all 4578
imp 4579 89
= 216 906
imp 4581 89
all 4582
imp 4583 89
* 51 364
s 4585
= 7 4586
imp 4587 89
all 4588
imp 4589 89
* 1 4586
+ 4591 5
= 512 4592
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 4590 4597
imp 4598 89
imp 4599 3817
imp 4584 4600
spec 4373 0 1433
spec 4601 0 4602
spec 220 1082 1433
mp 4580 4603 4604
mp 4576 4605 1433
mp 772 1433 4606
* 773 127
s 4608
= 774 4609
imp 4610 89
all 4611
imp 4612 89
* 1 4609
+ 4614 51
= 364 4615
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
imp 4613 4620
imp 4621 89
= 774 1034
imp 4623 89
all 4624
imp 4625 89
= 774 906
imp 4627 89
all 4628
imp 4629 89
* 773 364
s 4631
= 7 4632
imp 4633 89
all 4634
imp 4635 89
* 1 4632
+ 4637 5
= 512 4638
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
imp 4636 4643
imp 4644 89
imp 4645 3673
imp 4630 4646
spec 4373 51 1433
spec 4647 51 4648
= 216 792
imp 4650 89
all 4651
imp 4652 89
= 774 6
imp 4654 89
all 4655
imp 4656 89
imp 283 4657
spec 175 51 1433
spec 4658 1082 4659
spec 220 512 1433
mp 4653 4660 4661
mp 4626 4649 4662
mp 4622 4663 1433
mp 789 1433 4664
= 17 723
imp 4666 89
* 814 519
s 4668
= 813 4669
imp 4670 89
all 4671
imp 4672 89
* 1 4669
+ 4674 18
= 690 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4673 4680
imp 4681 89
+ 814 1
= 4683 1386
imp 4684 89
all 4685
imp 4686 89
+ 1043 1
= 4688 2076
imp 4689 89
all 4690
imp 4691 89
* 1043 690
s 4693
= 7 4694
imp 4695 89
all 4696
imp 4697 89
* 1 4694
+ 4699 5
= 723 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4698 4705
imp 4706 89
* 1043 364
s 4708
= 7 4709
imp 4710 89
all 4711
imp 4712 89
* 1 4709
+ 4714 5
= 512 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 4713 4720
imp 4721 89
imp 4707 4722
imp 4692 4723
= 169 3064
imp 4725 89
all 4726
imp 4727 89
* 168 723
s 4729
= 7 4730
imp 4731 89
all 4732
imp 4733 89
* 1 4730
+ 4735 5
= 1346 4736
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
imp 4734 4741
imp 4742 89
imp 4743 528
imp 4728 4744
all 4745
spec 4746 3153 1433
spec 4724 8 4747
= 4688 6
imp 4749 89
all 4750
imp 4751 89
imp 3139 4752
spec 175 3153 1433
spec 4753 1113 4754
mp 1830 4755 1433
mp 4687 4748 4756
* 790 519
s 4758
= 7 4759
imp 4760 89
all 4761
imp 4762 89
* 1 4759
+ 4764 5
= 690 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 4763 4770
imp 4771 89
* 222 519
s 4773
= 169 4774
imp 4775 89
all 4776
imp 4777 89
* 1 4774
+ 4779 17
= 690 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4778 4785
imp 4786 89
= 2955 1904
imp 4788 89
all 4789
imp 4790 89
* 561 690
s 4792
= 665 4793
imp 4794 89
all 4795
imp 4796 89
* 1 4793
+ 4798 112
= 723 4799
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
imp 4797 4804
imp 4805 89
* 836 690
s 4807
= 7 4808
imp 4809 89
all 4810
imp 4811 89
* 1 4808
+ 4813 5
= 723 4814
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
imp 4812 4819
imp 4820 89
= 2991 4694
imp 4822 89
all 4823
imp 4824 89
+ 4699 135
= 723 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 4825 4831
imp 4832 89
imp 4821 4833
imp 4806 4834
imp 4791 4835
= 3010 1998
imp 4837 89
all 4838
imp 4839 89
* 563 723
s 4841
= 169 4842
imp 4843 89
all 4844
imp 4845 89
* 1 4842
+ 4847 17
= 1346 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 4846 4853
imp 4854 89
* 918 723
s 4856
= 7 4857
imp 4858 89
all 4859
imp 4860 89
* 1 4857
+ 4862 5
= 1346 4863
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
imp 4861 4868
imp 4869 89
* 919 723
s 4871
= 813 4872
imp 4873 89
all 4874
imp 4875 89
* 1 4872
+ 4877 18
= 1346 4878
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
imp 4876 4883
imp 4884 89
imp 4870 4885
imp 4855 4886
imp 4840 4887
all 4888
* 222 1346
s 4890
= 169 4891
imp 4892 89
all 4893
imp 4894 89
* 1 4891
+ 4896 17
= 1554 4897
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4895 4902
imp 4903 89
* 790 1346
s 4905
= 7 4906
imp 4907 89
all 4908
imp 4909 89
* 1 4906
+ 4911 5
= 1554 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4910 4917
imp 4918 89
* 814 1346
s 4920
= 813 4921
imp 4922 89
all 4923
imp 4924 89
* 1 4921
+ 4926 18
= 1554 4927
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
imp 4925 4932
imp 4933 89
imp 4919 4934
imp 4904 4935
imp 2159 4936
all 4937
all 4938
spec 4939 17 1433
spec 4889 5 4940
spec 4836 1 4941
mp 1830 4942 1433
= 665 1386
imp 4944 89
all 4945
imp 4946 89
all 4746
s 2155
= 169 4949
imp 4950 89
all 4951
imp 4952 89
* 168 1346
s 4954
= 7 4955
imp 4956 89
all 4957
imp 4958 89
* 1 4955
+ 4960 5
= 1554 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4959 4966
imp 4967 89
imp 4968 699
imp 4953 4969
all 4970
all 4971
= 562 2076
imp 4973 89
all 4974
imp 4975 89
* 561 364
s 4977
= 7 4978
imp 4979 89
all 4980
imp 4981 89
* 1 4978
+ 4983 5
= 512 4984
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 4982 4989
imp 4990 89
= 7 4793
imp 4992 89
all 4993
imp 4994 89
+ 4798 5
= 723 4996
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
imp 4995 5001
imp 5002 89
imp 4991 5003
imp 4976 5004
imp 4972 5005
s 2378
= 169 5007
imp 5008 89
all 5009
imp 5010 89
* 168 1554
s 5012
= 7 5013
imp 5014 89
all 5015
imp 5016 89
* 1 5013
+ 5018 5
= 1959 5019
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 5017 5024
imp 5025 89
imp 5026 732
imp 5011 5027
all 5028
all 5029
imp 528 4743
imp 4728 5031
imp 5030 5032
all 5033
* 168 1959
s 5035
= 7 5036
imp 5037 89
all 5038
imp 5039 89
* 1 5036
+ 5041 5
= 2116 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5040 5047
imp 5048 89
imp 5049 4743
imp 511 5050
all 5051
all 5052
imp 699 4968
imp 740 5054
imp 5053 5055
all 5056
all 5057
* 168 2116
s 5059
= 7 5060
imp 5061 89
all 5062
imp 5063 89
* 1 5060
+ 5065 5
= 2308 5066
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
imp 5064 5071
imp 5072 89
= 1554 521
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 518 5078
imp 5079 89
imp 5073 5080
imp 511 5081
all 5082
all 5083
= 723 643
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
imp 641 5089
imp 5090 89
imp 5091 5026
imp 740 5092
imp 5084 5093
all 5094
all 5095
all 5096
* 168 2308
s 5098
= 7 5099
imp 5100 89
all 5101
imp 5102 89
v n15
* 1 5099
+ 5105 5
= 5104 5106
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
imp 5103 5111
imp 5112 89
imp 5113 528
imp 511 5114
all 5115
all 5116
imp 747 5049
imp 740 5118
imp 5117 5119
all 5120
all 5121
all 5122
all 5123
v n16
= 5125 725
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 722 5130
imp 5131 89
imp 5132 528
imp 511 5133
all 5134
all 5135
= 2308 521
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
imp 518 5141
imp 5142 89
imp 747 5143
imp 740 5144
imp 5136 5145
all 5146
all 5147
all 5148
all 5149
all 5150
spec 756 519 1433
spec 5151 512 5152
spec 5124 127 5153
spec 5097 112 5154
spec 5058 1301 5155
spec 5034 17 5156
spec 5006 5 5157
mp 4948 5158 1433
= 665 790
imp 5160 89
all 5161
imp 5162 89
= 562 836
imp 5164 89
all 5165
imp 5166 89
= 562 5
imp 5168 89
all 5169
imp 5170 89
imp 3139 5171
imp 5167 5172
= 1497 17
imp 5174 89
all 5175
imp 5176 89
= 1497 5
imp 5178 89
all 5179
imp 5180 89
imp 108 5181
imp 5177 5182
all 5183
spec 125 168 1433
spec 5184 3153 5185
spec 5173 1301 5186
spec 102 168 1433
mp 5163 5187 5188
mp 1390 5189 1433
mp 4947 5159 5190
mp 469 5191 1433
mp 4787 4943 5192
= 2955 2076
imp 5194 89
all 5195
imp 5196 89
* 836 364
s 5198
= 7 5199
imp 5200 89
all 5201
imp 5202 89
* 1 5199
+ 5204 5
= 512 5205
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
imp 5203 5210
imp 5211 89
imp 5212 4821
imp 5197 5213
imp 4972 5214
spec 5034 168 5156
spec 5215 1 5216
mp 4948 5217 1433
mp 1390 5218 1433
mp 811 5219 1433
mp 4772 5193 5220
mp 4682 4757 5221
intro 5222
= 665 1346
imp 5224 89
all 5225
imp 5226 89
= 2955 6
imp 5228 89
all 5229
imp 5230 89
imp 5171 5231
spec 175 168 1433
spec 5232 723 5233
= 113 1346
imp 5235 89
all 5236
imp 5237 89
imp 2519 89
imp 5239 5171
imp 635 5240
spec 210 17 1433
spec 5241 723 5242
= 665 1385
imp 5244 89
all 5245
imp 5246 89
= 562 6
imp 5248 89
all 5249
imp 5250 89
imp 5251 635
spec 306 17 1433
spec 5252 723 5253
imp 5231 5171
spec 306 168 1433
spec 5255 1113 5256
mp 1390 5257 1433
mp 5247 5254 5258
mp 5238 5243 5259
mp 4667 5260 1433
mp 5227 5234 5261
mp 1830 5223 5262
mp 829 1433 5263
intro 5264
s 2212
+ 5266 1
s 6
s 5268
* 5269 364
s 5270
= 5267 5271
imp 5272 89
all 5273
imp 5274 89
* 1 5271
+ 5276 2212
= 512 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5275 5282
imp 5283 89
subst 2464 17 723 1433 2533
+ 5 17
s 5286
+ 5287 1
s 2076
* 5289 364
s 5290
= 5288 5291
imp 5292 89
all 5293
imp 5294 89
* 1 5291
+ 5296 5286
= 512 5297
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 5295 5302
imp 5303 89
* 1385 127
s 5305
= 169 5306
imp 5307 89
all 5308
imp 5309 89
* 1 5306
+ 5311 17
= 364 5312
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 5310 5317
imp 5318 89
= 2222 5306
imp 5320 89
all 5321
imp 5322 89
+ 5311 512
= 364 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 5323 5329
imp 5330 89
* 1904 364
s 5332
= 2250 5333
imp 5334 89
all 5335
imp 5336 89
* 1 5333
+ 5338 519
= 512 5339
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
imp 5337 5344
imp 5345 89
= 7 5333
imp 5347 89
all 5348
imp 5349 89
+ 5338 5
= 512 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5350 5356
imp 5357 89
imp 5358 2211
imp 5346 5359
* 1998 512
s 5361
= 169 5362
imp 5363 89
all 5364
imp 5365 89
* 1 5362
+ 5367 17
= 519 5368
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
imp 5366 5373
imp 5374 89
= 7 5362
imp 5376 89
all 5377
imp 5378 89
+ 5367 5
= 519 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 5379 5385
imp 5386 89
imp 5387 104
imp 5375 5388
all 5389
= 7 4774
imp 5391 89
all 5392
imp 5393 89
+ 4779 5
= 690 5395
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
imp 5394 5400
imp 5401 89
imp 5402 104
imp 4787 5403
all 5404
all 5405
= 723 462
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 460 5411
imp 5412 89
= 723 617
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 616 5418
imp 5419 89
imp 5420 104
imp 5413 5421
all 5422
all 5423
all 5424
spec 630 127 1433
spec 5425 112 5426
spec 5406 723 5427
spec 5390 364 5428
spec 5360 5 5429
* 1385 519
s 5431
= 2222 5432
imp 5433 89
all 5434
imp 5435 89
* 1 5432
+ 5437 512
= 690 5438
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
imp 5436 5443
imp 5444 89
= 3171 1386
imp 5446 89
all 5447
imp 5448 89
= 3205 2076
imp 5450 89
all 5451
imp 5452 89
* 1904 690
s 5454
= 7 5455
imp 5456 89
all 5457
imp 5458 89
* 1 5455
+ 5460 5
= 723 5461
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
imp 5459 5466
imp 5467 89
imp 5468 5358
imp 5453 5469
spec 4746 723 1433
spec 5470 364 5471
= 3205 1904
imp 5473 89
all 5474
imp 5475 89
imp 3213 3213
imp 5476 5477
+ 1998 1
= 5479 17
imp 5480 89
all 5481
imp 5482 89
= 5479 5
imp 5484 89
all 5485
imp 5486 89
imp 108 5487
imp 5483 5488
all 5489
spec 125 1113 1433
spec 5490 1113 5491
spec 5478 1301 5492
spec 92 1113 1433
mp 3202 5493 5494
spec 102 1113 1433
mp 5449 5495 5496
mp 5449 5472 5497
mp 5445 5498 1433
mp 5331 5430 5499
* 6 364
s 5501
= 665 5502
imp 5503 89
all 5504
imp 5505 89
* 1 5502
+ 5507 112
= 512 5508
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
imp 5506 5513
imp 5514 89
subst 5515 17 723 1433 1433
mp 5319 5500 5516
+ 519 5
s 5518
+ 5519 1
= 5520 5291
imp 5521 89
all 5522
imp 5523 89
+ 5296 5518
= 512 5525
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 5524 5530
imp 5531 89
* 1386 127
s 5533
= 7 5534
imp 5535 89
all 5536
imp 5537 89
* 1 5534
+ 5539 5
= 364 5540
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 5538 5545
imp 5546 89
= 3158 5534
imp 5548 89
all 5549
imp 5550 89
+ 5539 723
= 364 5552
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
imp 5551 5557
imp 5558 89
* 2076 364
s 5560
= 3171 5561
imp 5562 89
all 5563
imp 5564 89
* 1 5561
+ 5566 1346
= 512 5567
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 5565 5572
imp 5573 89
= 7 5561
imp 5575 89
all 5576
imp 5577 89
+ 5566 5
= 512 5579
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
imp 5578 5584
imp 5585 89
= 723 1
imp 5586 5587
imp 5574 5588
* 3064 512
s 5590
= 169 5591
imp 5592 89
all 5593
imp 5594 89
* 1 5591
+ 5596 17
= 519 5597
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 5595 5602
imp 5603 89
= 7 5591
imp 5605 89
all 5606
imp 5607 89
+ 5596 5
= 519 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5608 5614
imp 5615 89
imp 5616 104
imp 5604 5617
all 5618
spec 5406 1113 5427
spec 5619 690 5620
spec 5589 1 5621
* 1386 519
s 5623
= 3158 5624
imp 5625 89
all 5626
imp 5627 89
* 1 5624
+ 5629 723
= 690 5630
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 5628 5635
imp 5636 89
+ 1386 1
= 5638 1386
imp 5639 89
all 5640
imp 5641 89
+ 2076 1
= 5643 2076
imp 5644 89
all 5645
imp 5646 89
* 2076 690
s 5648
= 7 5649
imp 5650 89
all 5651
imp 5652 89
* 1 5649
+ 5654 5
= 723 5655
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 5653 5660
imp 5661 89
imp 5662 5586
imp 5647 5663
spec 4746 1113 1433
spec 5664 690 5665
spec 92 1301 1433
mp 5642 5666 5667
mp 5637 5668 1433
mp 5559 5622 5669
* 5268 364
s 5671
= 169 5672
imp 5673 89
all 5674
imp 5675 89
* 1 5672
+ 5677 17
= 512 5678
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 5676 5683
imp 5684 89
subst 5685 17 723 1433 1433
mp 5547 5670 5686
subst 5532 690 1 5687 1433
subst 5304 364 5 5517 5688
subst 5284 723 17 5285 5689
mp 829 1433 5690
intro 5691
mp 4667 5265 5692
intro 5693
dne 5694
intro 5695
intro 5696
intro 5697
gen 5698
gen 5699
gen 5700
mp 1394 1433 5701
mp 3959 5702 1433
intro 5703
mp 3962 4665 5704
intro 5705
mp 3965 4607 5706
intro 5707
mp 3968 4561 5708
intro 5709
mp 4559 4560 5710
intro 5711
intro 5712
mp 4374 1433 1433
intro 5714
intro 5715
mp 4376 1433 5716
intro 5717
dne 5718
mp 4374 5713 5719
intro 5720
mp 3959 1433 1433
intro 5722
intro 5723
mp 4376 1433 5724
intro 5725
dne 5726
mp 3959 5721 5727
intro 5728
mp 4377 5729 1433
mp 4506 1433 5730
intro 5731
gen 5732
mp 4379 1433 5733
intro 5734
dne 5735
mp 4468 1433 5736
intro 5737
gen 5738
mp 4382 4438 5739
intro 5740
dne 5741
mp 3974 4366 5742
intro 5743
mp 3977 4017 5744
intro 5745
mp 4016 1433 5746
intro 5747
gen 5748
mp 2672 2686 5749
intro 5750
dne 5751
intro 5752
mp 851 1433 1433
intro 5754
intro 5755
mp 853 1433 5756
intro 5757
dne 5758
mp 851 5753 5759
intro 5760
mp 835 1433 1433
intro 5762
intro 5763
mp 853 1433 5764
intro 5765
dne 5766
mp 835 5761 5767
intro 5768
mp 854 1433 1433
intro 5770
intro 5771
mp 856 1433 5772
intro 5773
dne 5774
mp 854 5769 5775
intro 5776
mp 856 1433 3605
intro 5778
dne 5779
mp 789 5777 5780
intro 5781
mp 857 1433 1433
intro 5783
intro 5784
mp 859 1433 5785
intro 5786
dne 5787
mp 857 5782 5788
intro 5789
mp 859 1433 3621
intro 5791
dne 5792
mp 772 5790 5793
intro 5794
mp 860 5795 1433
mp 3980 1433 5796
intro 5797
gen 5798
mp 862 1433 5799
intro 5800
dne 5801
mp 3944 1433 5802
intro 5803
gen 5804
mp 865 1433 5805
intro 5806
dne 5807
intro 5808
gen 5809
gen 5810
mp 958 3911 5811
intro 5812
imp 5402 89
all 5814
imp 732 89
all 5816
imp 5817 89
= 1346 257
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 246 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
all 5828
spec 274 512 1433
spec 5829 364 5830
spec 5818 5 5831
= 7 384
imp 5833 89
all 5834
imp 5835 89
+ 4112 5
= 512 5837
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
imp 5836 5842
imp 5843 89
= 169 4173
imp 5845 89
all 5846
imp 5847 89
+ 4178 17
= 519 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 5848 5854
imp 5855 89
= 7 4173
imp 5857 89
all 5858
imp 5859 89
+ 4178 5
= 519 5861
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
imp 5860 5866
imp 5867 89
imp 5868 104
imp 5856 5869
= 7 4225
imp 5871 89
all 5872
imp 5873 89
+ 4230 5
= 690 5875
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
imp 5874 5880
imp 5881 89
imp 5882 104
imp 4238 5883
all 5884
= 7 4274
imp 5886 89
all 5887
imp 5888 89
+ 4279 5
= 723 5890
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
imp 5889 5895
imp 5896 89
imp 5897 104
imp 4287 5898
all 5899
all 5900
= 1346 462
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 460 5906
imp 5907 89
= 1346 617
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 616 5913
imp 5914 89
imp 5915 104
imp 5908 5916
all 5917
all 5918
all 5919
spec 630 364 1433
spec 5920 127 5921
spec 5901 17 5922
spec 5885 1 5923
spec 5870 5 5924
= 665 127
imp 5926 89
all 5927
imp 5928 89
= 562 364
imp 5930 89
all 5931
imp 5932 89
imp 5003 5868
imp 5933 5934
imp 4743 699
imp 683 5936
all 5937
spec 5938 17 1433
spec 5935 1 5939
mp 5929 5940 1433
mp 5402 5941 1433
mp 5844 5925 5942
mp 4120 5943 1433
subst 5003 1 5 5944 1433
mp 4787 1433 5945
intro 5946
gen 5947
mp 5815 5832 5948
intro 5949
dne 5950
intro 5951
intro 5952
intro 5953
gen 5954
gen 5955
gen 5956
gen 5957
gen 5958
gen 5959
gen 5960
mp 757 5813 5961
intro 5962
imp 363 322
imp 283 5964
all 5965
+ 364 17
+ 5967 1
= 5968 5
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
imp 5966 5973
imp 5974 89
imp 5975 89
imp 283 5976
imp 5977 89
imp 5978 89
all 5979
+ 512 112
+ 5981 1
= 5982 5
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 325 5987
imp 5988 89
imp 5989 89
imp 283 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
spec 335 113 1433
spec 5995 5 5996
= 169 519
imp 5998 89
all 5999
imp 6000 89
imp 6001 4399
all 6002
all 6003
imp 6004 89
imp 1180 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 699 650
imp 683 6014
all 6015
all 6016
imp 6017 89
all 6018
+ 364 1
= 6020 5
imp 6021 89
all 6022
imp 6023 89
= 8 364
imp 6025 89
all 6026
imp 6027 89
imp 6028 322
imp 283 6029
all 6030
+ 512 1
= 6032 5
imp 6033 89
all 6034
imp 6035 89
imp 732 650
imp 6001 6037
all 6038
all 6039
imp 6040 89
all 6041
imp 6042 89
imp 6036 6043
imp 6031 6044
imp 283 6045
+ 519 1
= 6047 5
imp 6048 89
all 6049
imp 6050 89
imp 4743 650
imp 511 6052
all 6053
all 6054
imp 6055 89
all 6056
imp 6057 89
imp 6051 6058
imp 325 6059
imp 283 6060
all 6061
= 4326 5
imp 6063 89
all 6064
imp 6065 89
imp 5080 650
imp 511 6067
all 6068
all 6069
imp 6070 89
all 6071
imp 6072 89
imp 6066 6073
imp 325 6074
imp 283 6075
all 6076
all 6077
spec 663 127 1433
spec 6078 112 6079
spec 6062 17 6080
spec 6046 1 6081
mp 283 6082 1433
mp 5966 6083 1433
= 6020 5967
imp 6085 89
all 6086
imp 6087 89
= 6032 5981
imp 6089 89
all 6090
imp 6091 89
imp 5986 6036
imp 6092 6093
= 6047 17
imp 6095 89
all 6096
imp 6097 89
imp 108 6051
imp 6098 6099
all 6100
+ 127 5
spec 125 127 1433
spec 6101 6102 6103
spec 6094 1 6104
= 6102 6102
spec 6086 5 1433
refl 6102
law 6108
mp 6106 6107 6109
intro 6110
mp 6088 6105 6111
mp 5972 6112 1433
mp 6024 6084 6113
= 169 690
imp 6115 89
all 6116
imp 6117 89
imp 4743 264
imp 6118 6119
all 6120
all 6121
imp 6122 89
imp 1509 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
* 563 112
s 6132
= 562 6133
imp 6134 89
all 6135
imp 6136 89
* 1 6133
+ 6138 127
= 5 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6137 6144
imp 6145 89
= 7 381
imp 6147 89
all 6148
imp 6149 89
* 1 381
+ 6151 5
= 127 6152
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
imp 6150 6157
imp 6158 89
= 112 6152
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
imp 6150 6164
imp 6165 89
imp 6159 6166
imp 6001 6167
all 6168
all 6169
imp 6170 89
imp 6146 6171
imp 6172 89
imp 6173 89
all 6174
imp 6028 416
imp 283 6176
all 6177
= 8 512
imp 6179 89
all 6180
imp 6181 89
imp 6182 497
imp 283 6183
all 6184
* 1082 127
s 6186
= 169 6187
imp 6188 89
all 6189
imp 6190 89
* 1 6187
+ 6192 17
= 5 6193
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
imp 6191 6198
imp 6199 89
= 364 521
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 518 6205
imp 6206 89
imp 6207 535
imp 6118 6208
all 6209
all 6210
imp 6211 89
imp 6200 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 318 6217
imp 6185 6218
imp 493 6219
imp 318 368
imp 283 6221
all 6222
= 5 4113
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 4111 6228
imp 6229 89
= 512 692
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 689 6235
imp 6236 89
= 112 692
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 689 6242
imp 6243 89
imp 6237 6244
imp 511 6245
all 6246
all 6247
imp 6248 89
imp 6230 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 363 6254
imp 6223 6255
imp 359 6256
all 6257
spec 551 1 1433
spec 550 5 6259
spec 6258 112 6260
spec 6220 17 6261
mp 279 6262 1433
mp 6178 6263 1433
= 5982 17
imp 6265 89
all 6266
imp 6267 89
= 113 5981
imp 6269 89
all 6270
imp 6271 89
+ 519 127
= 128 6273
imp 6274 89
all 6275
imp 6276 89
+ 6273 1
= 6278 5
imp 6279 89
all 6280
imp 6281 89
imp 6282 635
imp 6277 6283
= 6020 17
imp 6285 89
all 6286
imp 6287 89
imp 108 6024
imp 6288 6289
all 6290
spec 125 17 1433
spec 6291 5967 6292
spec 6284 5 6293
+ 17 364
= 6295 5967
spec 6270 364 1433
= 113 2219
spec 15 17 1433
spec 6298 364 6299
mp 6296 6297 6300
intro 6301
mp 6272 6294 6302
mp 6268 6303 1433
mp 117 6264 6304
= 2222 1356
imp 6306 89
all 6307
imp 6308 89
+ 1361 512
= 17 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 6309 6315
imp 6316 89
= 169 723
imp 6318 89
all 6319
imp 6320 89
imp 4968 264
imp 6321 6322
all 6323
all 6324
imp 6325 89
imp 6317 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
spec 6332 1 1433
imp 732 6166
imp 6001 6336
all 6337
all 6338
imp 6339 89
imp 6146 6340
imp 6341 89
spec 6126 17 1433
mp 6146 1433 1433
= 665 690
imp 6345 89
all 6346
imp 6347 89
= 364 3411
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
imp 3410 6353
imp 6354 89
= 127 3411
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
imp 3410 6360
imp 6361 89
imp 6355 6362
imp 6348 6363
= 364 692
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
imp 689 6369
imp 6370 89
imp 6237 6371
imp 6321 6372
all 6373
spec 6374 5 1433
spec 6364 1 6375
mp 6001 6376 1433
= 7 3070
imp 6378 89
all 6379
imp 6380 89
+ 3075 5
= 1346 6382
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 6381 6387
imp 6388 89
imp 6389 6355
imp 6348 6390
imp 4968 6237
imp 6321 6392
all 6393
spec 6394 5 1433
spec 6391 1 6395
mp 6001 6396 1433
mp 732 6397 1433
mp 6159 6377 6398
intro 6399
intro 6400
gen 6401
gen 6402
mp 6339 6344 6403
intro 6404
mp 6342 6343 6405
intro 6406
mp 6128 6335 6407
intro 6408
intro 6409
mp 6170 1433 1433
intro 6411
intro 6412
mp 6172 1433 6413
intro 6414
dne 6415
mp 6170 6410 6416
intro 6417
intro 6344
intro 6419
mp 6172 1433 6420
intro 6421
dne 6422
mp 6146 6418 6423
intro 6424
mp 6173 6425 1433
mp 6334 1433 6426
intro 6427
gen 6428
mp 6175 6305 6429
intro 6430
dne 6431
mp 6131 1433 6432
intro 6433
gen 6434
mp 6019 6114 6435
intro 6436
dne 6437
intro 6438
mp 5972 1433 1433
intro 6440
intro 6441
mp 5974 1433 6442
intro 6443
dne 6444
mp 5972 6439 6445
intro 6446
mp 5966 1433 1433
intro 6448
intro 6449
mp 5974 1433 6450
intro 6451
dne 6452
mp 5966 6447 6453
intro 6454
mp 5975 1433 1433
intro 6456
intro 6457
mp 5977 1433 6458
intro 6459
dne 6460
mp 5975 6455 6461
intro 6462
mp 283 1433 1433
intro 6464
intro 6465
mp 5977 1433 6466
intro 6467
dne 6468
mp 283 6463 6469
intro 6470
mp 5978 6471 1433
mp 6013 1433 6472
intro 6473
gen 6474
mp 5980 5997 6475
intro 6476
dne 6477
gen 6478
gen 6479
gen 6480
gen 6481
mp 716 5963 6482
intro 6483
= 169 127
imp 6485 89
all 6486
imp 6487 89
imp 699 6166
imp 6488 6489
all 6490
all 6491
imp 6492 89
all 6493
imp 6494 89
imp 318 6495
all 6496
= 25 17
imp 6498 89
all 6499
imp 6500 89
spec 6496 5 1433
spec 92 5 1433
mp 6501 6502 6503
intro 6504
= 169 561
imp 6506 89
all 6507
imp 6508 89
imp 6509 6489
all 6510
all 6511
imp 6512 89
all 6513
imp 6514 89
imp 423 6515
imp 6496 6516
all 6517
= 2 17
imp 6519 89
all 6520
imp 6521 89
= 169 0
imp 6523 89
all 6524
imp 6525 89
imp 6526 651
all 6527
all 6528
imp 6529 89
all 6530
imp 6531 89
imp 6522 6532
ind 6496
= 512 6152
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
imp 6150 6539
imp 6540 89
= 0 257
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 246 6546
imp 6547 89
imp 6541 6548
imp 6526 6549
all 6550
all 6551
spec 6530 0 1433
= 169 17
imp 6554 89
all 6555
imp 6556 89
spec 181 5 1433
= 665 0
imp 6559 89
all 6560
imp 6561 89
= 665 5
imp 6563 89
all 6564
imp 6565 89
imp 97 6566
imp 6562 6567
= 562 17
imp 6569 89
all 6570
imp 6571 89
imp 108 5171
imp 6572 6573
all 6574
spec 125 6 1433
spec 6575 0 6576
spec 6568 5 6577
mp 6526 6578 1433
spec 97 5 1433
mp 6522 6579 6580
mp 6557 6558 6581
intro 6582
dne 6583
intro 6584
intro 6585
gen 6586
gen 6587
mp 6552 6553 6588
intro 6589
intro 6590
mp 6533 6534 6591
mp 318 1433 1433
= 169 563
imp 6594 89
all 6595
imp 6596 89
imp 732 535
imp 6597 6598
all 6599
all 6600
imp 6601 89
all 6602
imp 6603 89
imp 3418 89
all 6605
imp 699 89
all 6607
imp 6608 89
= 723 257
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
imp 246 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
all 6619
spec 274 364 1433
spec 6620 127 6621
spec 6609 5 6622
= 169 1082
imp 6624 89
all 6625
imp 6626 89
imp 4743 6244
imp 6627 6628
all 6629
all 6630
imp 6631 89
all 6632
imp 6633 89
= 169 4978
imp 6635 89
all 6636
imp 6637 89
+ 4983 17
= 5 6639
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 6638 6644
imp 6645 89
imp 6371 6244
imp 683 6647
all 6648
all 6649
imp 6650 89
imp 6646 6651
imp 6652 89
imp 6653 89
all 6654
= 216 364
imp 6656 89
all 6657
imp 6658 89
= 59 512
imp 6660 89
all 6661
imp 6662 89
imp 6028 6663
imp 283 6664
all 6665
* 563 512
s 6667
= 169 6668
imp 6669 89
all 6670
imp 6671 89
* 1 6668
+ 6673 17
= 5 6674
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
imp 6672 6679
imp 6680 89
= 512 725
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
imp 722 6686
imp 6687 89
= 112 725
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 722 6693
imp 6694 89
imp 6688 6695
imp 6001 6696
all 6697
all 6698
imp 6699 89
imp 6681 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6028 6705
imp 6666 6706
imp 6659 6707
= 216 512
imp 6709 89
all 6710
imp 6711 89
= 59 519
imp 6713 89
all 6714
imp 6715 89
imp 318 6716
imp 283 6717
all 6718
= 5 4780
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 4778 6724
imp 6725 89
= 519 4736
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
imp 4734 6731
imp 6732 89
= 112 4736
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 4734 6738
imp 6739 89
imp 6733 6740
imp 511 6741
all 6742
all 6743
imp 6744 89
imp 6726 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6182 6750
imp 6719 6751
imp 6712 6752
all 6753
= 690 521
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
imp 518 6759
imp 6760 89
imp 6761 535
imp 511 6762
all 6763
all 6764
imp 6765 89
imp 507 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 318 6771
imp 500 6772
imp 493 6773
all 6774
all 6775
spec 551 5 1433
spec 6776 112 6777
spec 6754 17 6778
spec 6708 1 6779
mp 359 6780 1433
= 8 519
imp 6782 89
all 6783
imp 6784 89
imp 6785 6663
imp 283 6786
spec 6787 1 1433
mp 283 6788 1433
= 128 512
imp 6790 89
all 6791
imp 6792 89
= 25 364
imp 6794 89
all 6795
imp 6796 89
imp 6024 108
imp 6797 6798
spec 125 1 1433
spec 124 112 6800
spec 6799 364 6801
mp 363 6802 1433
mp 6793 6803 1433
mp 6182 6789 6804
intro 6805
intro 6806
gen 6807
mp 371 6781 6808
= 6047 127
imp 6810 89
all 6811
imp 6812 89
= 25 690
imp 6814 89
all 6815
imp 6816 89
imp 6066 108
imp 6817 6818
spec 124 512 6800
spec 6819 112 6820
= 7 2961
imp 6822 89
all 6823
imp 6824 89
+ 2966 5
= 690 6826
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
imp 6825 6831
imp 6832 89
= 8 690
imp 6834 89
all 6835
imp 6836 89
imp 6833 6837
= 8 723
imp 6839 89
all 6840
imp 6841 89
imp 732 6842
all 6843
= 8 1346
imp 6845 89
all 6846
imp 6847 89
imp 5825 6848
all 6849
all 6850
spec 556 512 1433
spec 6851 364 6852
spec 6844 17 6853
spec 6838 1 6854
mp 3418 6855 1433
mp 6785 6821 6856
mp 6813 6857 1433
mp 363 6809 6858
= 169 792
imp 6860 89
all 6861
imp 6862 89
imp 4968 6695
imp 6863 6864
all 6865
all 6866
imp 6867 89
all 6868
imp 6869 89
spec 6868 1 1433
= 5 364
imp 6872 89
= 665 519
imp 6874 89
all 6875
imp 6876 89
= 512 5890
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 5889 6882
imp 6883 89
= 127 5890
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 5889 6889
imp 6890 89
imp 6884 6891
imp 6877 6892
= 364 4736
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 4734 6898
imp 6899 89
imp 6733 6900
imp 6118 6901
all 6902
spec 6903 5 1433
spec 6893 1 6904
mp 683 6905 1433
= 7 4891
imp 6907 89
all 6908
imp 6909 89
+ 4896 5
= 1554 6911
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
imp 6910 6916
imp 6917 89
imp 6918 6884
imp 6877 6919
imp 5026 6733
imp 6118 6921
all 6922
spec 6923 5 1433
spec 6920 1 6924
mp 683 6925 1433
mp 4743 6926 1433
mp 6371 6906 6927
intro 6928
= 25 512
imp 6930 89
all 6931
imp 6932 89
imp 1792 89
imp 6934 6566
imp 121 6935
spec 210 5 1433
spec 6936 364 6937
= 665 6
imp 6939 89
all 6940
imp 6941 89
imp 6942 121
spec 306 5 1433
spec 6943 364 6944
mp 6627 6945 1433
mp 6933 6938 6946
mp 6873 6947 1433
mp 683 6929 6948
mp 6244 1433 6949
intro 6950
* 6 690
s 6952
= 169 6953
imp 6954 89
all 6955
imp 6956 89
* 1 6953
+ 6958 17
= 127 6959
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 6957 6964
imp 6965 89
= 1 17
refl 5
law 6968
subst 6967 5 364 1433 6969
* 1082 723
s 6971
= 7 6972
imp 6973 89
all 6974
imp 6975 89
* 1 6972
+ 6977 5
= 1346 6978
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
imp 6976 6983
imp 6984 89
* 792 690
s 6986
= 7 6987
imp 6988 89
all 6989
imp 6990 89
* 1 6987
+ 6992 5
= 127 6993
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
imp 6991 6998
imp 6999 89
= 562 6972
imp 7001 89
all 7002
imp 7003 89
+ 6977 127
= 1346 7005
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
imp 7004 7010
imp 7011 89
* 792 1346
s 7013
= 1497 7014
imp 7015 89
all 7016
imp 7017 89
* 1 7014
+ 7019 364
= 1554 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 7018 7025
imp 7026 89
= 7 7014
imp 7028 89
all 7029
imp 7030 89
+ 7019 5
= 1554 7032
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
imp 7031 7037
imp 7038 89
imp 7039 2305
imp 7027 7040
* 905 1554
s 7042
= 169 7043
imp 7044 89
all 7045
imp 7046 89
* 1 7043
+ 7048 17
= 1959 7049
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 7047 7054
imp 7055 89
= 7 7043
imp 7057 89
all 7058
imp 7059 89
+ 7048 5
= 1959 7061
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
imp 7060 7066
imp 7067 89
imp 7068 104
imp 7056 7069
all 7070
* 222 1959
s 7072
= 169 7073
imp 7074 89
all 7075
imp 7076 89
* 1 7073
+ 7078 17
= 2116 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7077 7084
imp 7085 89
= 7 7073
imp 7087 89
all 7088
imp 7089 89
+ 7078 5
= 2116 7091
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 7090 7096
imp 7097 89
imp 7098 104
imp 7086 7099
all 7100
all 7101
= 2308 462
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 460 7107
imp 7108 89
= 2308 617
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 616 7114
imp 7115 89
imp 7116 104
imp 7109 7117
all 7118
all 7119
all 7120
spec 630 723 1433
spec 7121 690 7122
spec 7102 364 7123
spec 7071 112 7124
spec 7041 1 7125
mp 7012 7126 1433
mp 6985 7127 1433
subst 7000 112 1 7128 1433
intro 7129
* 6 1346
s 7131
= 169 7132
imp 7133 89
all 7134
imp 7135 89
* 1 7132
+ 7137 17
= 1554 7138
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 7136 7143
imp 7144 89
= 1 512
refl 364
law 7147
subst 7146 364 5 6970 7148
subst 7145 5 364 7149 1433
mp 6985 7130 7150
subst 6966 364 5 6970 7151
mp 6244 1433 7152
intro 7153
mp 6873 6951 7154
intro 7155
dne 7156
intro 7157
intro 7158
gen 7159
gen 7160
mp 6631 6871 7161
intro 7162
intro 7163
mp 6650 1433 1433
intro 7165
intro 7166
mp 6652 1433 7167
intro 7168
dne 7169
mp 6650 7164 7170
intro 7171
mp 6646 1433 1433
intro 7173
intro 7174
mp 6652 1433 7175
intro 7176
dne 7177
mp 6646 7172 7178
intro 7179
mp 6653 7180 1433
mp 6870 1433 7181
intro 7182
gen 7183
mp 6655 6859 7184
intro 7185
dne 7186
mp 6634 1433 7187
intro 7188
gen 7189
mp 6606 6623 7190
intro 7191
dne 7192
mp 6604 1433 7193
intro 7194
gen 7195
mp 6494 6593 7196
intro 7197
dne 7198
intro 7199
= 25 168
imp 7201 89
all 7202
imp 7203 89
imp 186 108
imp 7204 7205
spec 124 193 6800
spec 7206 17 7207
spec 102 1 1433
mp 102 7208 7209
mp 423 7210 1433
mp 318 7200 7211
intro 7212
intro 7213
gen 7214
mp 6518 6592 7215
mp 6497 6505 7216
intro 7217
intro 7218
intro 7219
gen 7220
gen 7221
gen 7222
gen 7223
mp 664 6484 7224
intro 7225
+ 470 5
= 7227 364
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 616 7232
imp 7233 89
+ 470 17
= 7235 364
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
imp 460 7240
imp 7241 89
= 665 4978
imp 7243 89
all 7244
imp 7245 89
* 4978 1
+ 7247 112
= 7248 512
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
imp 7246 7253
imp 7254 89
+ 7247 5
= 7256 512
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 4982 7261
imp 7262 89
imp 7263 1792
imp 7255 7264
* 6668 1
+ 7266 17
= 7267 519
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 6672 7272
imp 7273 89
= 7 6668
imp 7275 89
all 7276
imp 7277 89
+ 7266 5
= 7279 519
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 7278 7284
imp 7285 89
imp 7286 104
imp 7274 7287
all 7288
= 587 690
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 586 7294
imp 7295 89
= 228 690
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
imp 226 7301
imp 7302 89
imp 7303 104
imp 7296 7304
all 7305
all 7306
spec 606 127 1433
spec 7307 241 7308
spec 7289 5 7309
spec 7265 1 7310
imp 4991 7263
* 514 1
+ 7313 5
= 7314 519
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 518 7319
imp 7320 89
imp 528 7321
all 7322
= 690 257
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 246 7328
imp 7329 89
= 248 690
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 246 7335
imp 7336 89
imp 7330 7337
all 7338
all 7339
spec 611 127 1433
spec 7340 112 7341
spec 7323 17 7342
spec 7312 5 7343
mp 469 7344 1433
mp 7242 7311 7345
spec 7312 1 7343
mp 624 7347 1433
mp 7234 7346 7348
intro 7349
intro 7350
gen 7351
gen 7352
gen 7353
gen 7354
gen 7355
mp 631 7226 7356
intro 7357
mp 246 1433 1433
intro 7359
intro 7360
mp 263 1433 7361
intro 7362
dne 7363
mp 246 1433 7364
mp 261 1433 1433
intro 7366
intro 7367
mp 263 1433 7368
intro 7369
dne 7370
spec 7237 1 1433
* 428 5
+ 7373 17
= 7374 1
subst 2215 127 257 1433 2217
= 7374 42
= 470 461
spec 66 242 1433
spec 7378 1 7379
refl 248
law 7381
subst 7377 247 256 7380 7382
subst 7375 257 127 7376 7383
mp 249 7372 7384
intro 7385
mp 7239 1433 7386
intro 7387
gen 7388
mp 260 7371 7389
intro 7390
dne 7391
mp 252 7365 7392
intro 7393
intro 7394
gen 7395
gen 7396
gen 7397
gen 7398
mp 612 7358 7399
intro 7400
imp 573 89
all 7402
+ 568 17
= 569 7404
+ 1 127
= 7406 2219
imp 7407 2209
+ 1 364
= 7409 13
= 364 5
imp 7410 7411
all 7412
spec 46 112 1433
spec 7413 17 7414
spec 7408 568 7415
+ 2656 127
= 7417 1
* 563 1
+ 7419 112
+ 2656 112
= 7420 7421
imp 318 1792
imp 121 7423
spec 214 5 1433
spec 7424 1 7425
= 665 563
imp 7427 89
all 7428
imp 7429 89
= 562 1082
imp 7431 89
all 7432
imp 7433 89
+ 875 112
= 7435 512
+ 7419 127
= 7437 512
imp 7438 204
imp 7436 7439
imp 7434 7440
= 1497 792
imp 7442 89
all 7443
imp 7444 89
+ 1083 127
= 7446 519
* 1082 1
+ 7448 364
= 7449 519
imp 7450 204
imp 7447 7451
imp 7445 7452
all 7453
= 2222 905
imp 7455 89
all 7456
imp 7457 89
+ 1355 364
= 7459 690
* 792 1
+ 7461 17
= 7462 690
imp 7463 204
imp 7460 7464
imp 7458 7465
all 7466
all 7467
= 562 1113
imp 7469 89
all 7470
imp 7471 89
+ 1563 112
= 7473 723
* 905 1
+ 7475 17
= 7476 723
imp 7477 204
imp 7474 7478
imp 7472 7479
all 7480
all 7481
all 7482
= 569 1346
= 572 1346
imp 7485 204
imp 7484 7486
imp 567 7487
all 7488
all 7489
all 7490
all 7491
spec 581 364 1433
spec 7492 127 7493
spec 7483 17 7494
spec 7468 112 7495
spec 7454 1 7496
spec 7441 5 7497
mp 7430 7498 1433
mp 573 7499 1433
mp 570 7500 1433
mp 108 7426 7501
= 1497 1082
imp 7503 89
all 7504
imp 7505 89
= 7417 512
= 7420 512
imp 7508 318
imp 7507 7509
imp 7506 7510
= 2222 792
imp 7512 89
all 7513
imp 7514 89
+ 1083 364
= 7516 519
+ 7448 127
= 7518 519
imp 7519 204
imp 7517 7520
imp 7515 7521
all 7522
= 2250 905
imp 7524 89
all 7525
imp 7526 89
+ 1355 512
= 7528 690
imp 7529 7464
imp 7527 7530
all 7531
all 7532
spec 7483 112 7494
spec 7533 17 7534
spec 7523 5 7535
spec 7511 1 7536
mp 567 7537 1433
mp 570 7538 1433
mp 573 7539 1433
mp 204 7502 7540
subst 6967 5 1 7541 6969
subst 1793 1 5 7542 1797
refl 7404
law 7544
subst 7422 5 1 7543 7545
= 1 7435
refl 572
law 7548
subst 7547 572 364 1433 7549
subst 2211 572 7404 7546 7550
subst 7418 364 7404 7551 1433
mp 7405 7416 7552
mp 1958 1433 7553
intro 7554
gen 7555
mp 7403 1433 7556
intro 7557
dne 7558
mp 37 1433 7559
intro 7560
gen 7561
mp 590 1433 7562
intro 7563
dne 7564
intro 7565
mp 598 1433 1433
intro 7567
intro 7568
mp 600 1433 7569
intro 7570
dne 7571
mp 598 7566 7572
intro 7573
mp 226 1433 1433
intro 7575
intro 7576
mp 600 1433 7577
intro 7578
dne 7579
mp 226 7574 7580
intro 7581
mp 601 7582 1433
intro 7583
mp 591 1433 1433
intro 7585
intro 7586
mp 593 1433 7587
intro 7588
dne 7589
mp 591 7584 7590
intro 7591
mp 586 1433 1433
intro 7593
intro 7594
mp 593 1433 7595
intro 7596
dne 7597
mp 586 7592 7598
intro 7599
mp 594 7600 1433
intro 7601
intro 7602
gen 7603
gen 7604
gen 7605
gen 7606
mp 607 7401 7607
intro 7608
s 7417
+ 7610 1
= 7611 7417
imp 7612 89
all 7613
imp 7614 89
spec 181 569 1433
+ 7435 1
= 7617 7417
imp 7618 89
all 7619
imp 7620 89
= 7611 7435
imp 7622 89
all 7623
imp 7624 89
+ 2928 364
s 7626
+ 7627 1
* 1082 17
+ 7629 127
= 7628 7630
imp 7631 89
all 7632
imp 7633 89
+ 7630 1
= 7635 5
imp 7636 89
all 7637
imp 7638 89
= 7628 5
imp 7640 89
all 7641
imp 7642 89
imp 7639 7643
imp 7634 7644
+ 3451 512
s 7646
+ 7647 1
= 7648 17
imp 7649 89
all 7650
imp 7651 89
= 7648 5
imp 7653 89
all 7654
imp 7655 89
imp 108 7656
imp 7652 7657
all 7658
s 569
spec 125 7660 1433
spec 7659 572 7661
spec 7645 569 7662
+ 2656 563
+ 7664 1
= 7665 7435
imp 7666 89
all 7667
imp 7668 89
= 7611 7664
imp 7670 89
all 7671
imp 7672 89
+ 2928 1082
= 7628 7674
imp 7675 89
all 7676
imp 7677 89
+ 7674 1
= 7679 5
imp 7680 89
all 7681
imp 7682 89
imp 7683 7643
imp 7678 7684
+ 568 561
spec 7659 7686 7661
spec 7685 572 7687
+ 2656 561
+ 7689 1
= 7690 7664
imp 7691 89
all 7692
imp 7693 89
= 7611 7689
imp 7695 89
all 7696
imp 7697 89
+ 2928 563
= 7628 7699
imp 7700 89
all 7701
imp 7702 89
+ 7699 1
= 7704 5
imp 7705 89
all 7706
imp 7707 89
imp 7708 7643
imp 7703 7709
+ 568 222
spec 7659 7711 7661
spec 7710 7686 7712
= 7660 7711
= 7610 1
imp 7715 7643
spec 110 7660 1433
spec 7716 7711 7717
= 1 7689
addS 568 112
law 7720
refl 7711
law 7722
subst 7719 7711 7660 7721 7723
mp 7714 7718 7724
mp 7698 7713 7725
+ 2656 1
= 7727 2656
imp 7728 89
all 7729
imp 7730 89
+ 2928 1
= 7732 2928
imp 7733 89
all 7734
imp 7735 89
+ 2928 5
= 7704 7737
imp 7738 89
all 7739
imp 7740 89
imp 5181 7741
imp 7736 7742
+ 3451 1
= 7744 3451
imp 7745 89
all 7746
imp 7747 89
+ 3451 17
+ 7749 1
+ 3451 5
= 7750 7751
imp 7752 89
all 7753
imp 7754 89
imp 108 7755
imp 7748 7756
all 7757
+ 3501 1
= 7759 112
imp 7760 89
all 7761
imp 7762 89
+ 3501 17
+ 7764 1
= 7765 135
imp 7766 89
all 7767
imp 7768 89
imp 108 7769
imp 7763 7770
all 7771
all 7772
spec 144 568 1433
spec 7773 568 7774
spec 7758 222 7775
spec 7743 561 7776
spec 92 568 1433
mp 7731 7777 7778
mp 567 7779 1433
mp 7694 7726 7780
mp 7673 7688 7781
+ 875 1
= 7783 7435
imp 7784 89
all 7785
imp 7786 89
= 7665 875
imp 7788 89
all 7789
imp 7790 89
= 7679 7629
imp 7792 89
all 7793
imp 7794 89
+ 7629 1
= 7796 5
imp 7797 89
all 7798
imp 7799 89
imp 7800 7683
imp 7795 7801
+ 3451 792
+ 7803 1
= 7804 17
imp 7805 89
all 7806
imp 7807 89
= 7804 5
imp 7809 89
all 7810
imp 7811 89
imp 108 7812
imp 7808 7813
all 7814
spec 125 7686 1433
spec 7815 571 7816
spec 7802 572 7817
* 563 168
+ 7819 1
= 7820 875
imp 7821 89
all 7822
imp 7823 89
= 7665 7819
imp 7825 89
all 7826
imp 7827 89
* 1082 222
= 7679 7829
imp 7830 89
all 7831
imp 7832 89
+ 7829 1
= 7834 5
imp 7835 89
all 7836
imp 7837 89
imp 7838 7683
imp 7833 7839
* 561 6
spec 7815 7841 7816
spec 7840 571 7842
= 7686 7841
= 7664 1
imp 7845 7683
spec 110 7686 1433
spec 7846 7841 7847
= 1 7819
mulS 561 5
law 7850
refl 7841
law 7852
subst 7849 7841 7686 7851 7853
mp 7844 7848 7854
mp 7828 7843 7855
= 1497 563
imp 7857 89
all 7858
imp 7859 89
= 2222 1082
imp 7861 89
all 7862
imp 7863 89
= 7834 1083
imp 7865 89
all 7866
imp 7867 89
imp 6566 7868
imp 7864 7869
= 2250 792
imp 7871 89
all 7872
imp 7873 89
* 792 17
+ 7875 1
= 7876 1355
imp 7877 89
all 7878
imp 7879 89
imp 108 7880
imp 7874 7881
all 7882
+ 905 1
= 7884 112
imp 7885 89
all 7886
imp 7887 89
* 905 17
+ 7889 1
= 7890 148
imp 7891 89
all 7892
imp 7893 89
imp 108 7894
imp 7888 7895
all 7896
all 7897
spec 157 561 1433
spec 7898 561 7899
spec 7883 6 7900
spec 7870 1 7901
spec 92 561 1433
mp 7860 7902 7903
mp 186 7904 1433
mp 7824 7856 7905
mp 7791 7818 7906
= 572 572
spec 7785 17 1433
mp 7908 7909 7549
intro 7910
mp 7787 7907 7911
mp 7669 7782 7912
mp 7625 7663 7913
= 572 569
= 7435 1
imp 7916 7639
spec 110 572 1433
spec 7917 569 7918
= 1 7417
refl 569
law 7921
subst 7920 569 364 1433 7922
subst 7916 364 569 7923 1433
mp 7915 7919 7924
mp 7621 7914 7925
mp 7615 7616 7926
intro 7927
imp 204 89
spec 559 1 1433
spec 558 5 7930
mp 7929 7931 1433
mp 186 7928 7932
intro 7933
dne 7934
intro 7935
intro 7936
intro 7937
gen 7938
gen 7939
gen 7940
gen 7941
gen 7942
gen 7943
mp 582 7609 7944
intro 7945
imp 1793 89
spec 210 1 1433
spec 209 5 7948
imp 326 318
spec 206 5 1433
spec 7950 1 7951
mp 200 7952 1433
mp 204 7949 7953
imp 1792 121
spec 110 5 1433
spec 7955 1 7956
subst 1793 1 5 1433 1797
mp 104 7957 7958
mp 108 1433 7959
intro 7960
mp 7947 7954 7961
intro 7962
gen 7963
gen 7964
mp 560 7946 7965
intro 7966
+ 5 256
= 7968 127
spec 6795 256 1433
* 5 428
+ 17 7971
= 7972 1
= 25 42
spec 15 5 1433
spec 7974 256 7975
subst 7973 257 127 7376 7976
mp 7969 7970 7977
intro 7978
mp 6797 1433 7979
intro 7980
gen 7981
mp 260 7371 7982
intro 7983
dne 7984
intro 7985
gen 7986
gen 7987
gen 7988
gen 7989
mp 557 7967 7990
intro 7991
= 7 127
imp 7993 89
all 7994
imp 7995 89
* 5502 1
* 4978 17
s 7998
= 7997 7999
imp 8000 89
all 8001
imp 8002 89
imp 7996 8003
all 8004
imp 8005 89
all 8006
imp 204 368
imp 283 8008
all 8009
* 6 512
s 8011
* 8012 1
* 2878 17
s 8014
= 8013 8015
imp 8016 89
all 8017
imp 8018 89
imp 423 8019
all 8020
imp 8021 89
all 8022
imp 8023 89
imp 8010 8024
imp 359 8025
spec 442 17 1433
spec 8026 5 8027
mp 493 8028 1433
mp 500 8029 1433
+ 4983 112
= 5 8031
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
imp 7246 8036
imp 8037 89
imp 699 6244
imp 683 8039
all 8040
all 8041
imp 8042 89
imp 8038 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
s 7373
* 427 364
+ 8050 17
* 8049 8051
+ 364 8052
= 8053 462
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
imp 460 8058
imp 8059 89
* 6668 112
s 8061
* 6667 519
+ 8063 127
* 8062 8064
+ 519 8065
= 8066 521
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
imp 518 8071
imp 8072 89
imp 528 8073
imp 511 8074
all 8075
all 8076
imp 8077 89
imp 8060 8078
imp 8079 89
s 247
* 241 127
+ 8082 5
* 8081 8083
+ 127 8084
spec 8046 8085 1433
= 25 427
imp 8087 89
all 8088
imp 8089 89
imp 121 6942
spec 175 5 1433
spec 8091 241 8092
= 128 427
imp 8094 89
all 8095
imp 8096 89
= 25 127
imp 8098 89
all 8099
imp 8100 89
= 113 364
imp 8102 89
all 8103
imp 8104 89
imp 6024 121
imp 8105 8106
= 128 17
imp 8108 89
all 8109
imp 8110 89
imp 108 635
imp 8111 8112
all 8113
spec 125 5 1433
spec 8114 112 8115
spec 8107 241 8116
mp 8101 8117 1433
+ 4562 1
= 8119 427
imp 8120 89
all 8121
imp 8122 89
= 128 4562
imp 8124 89
all 8125
imp 8126 89
= 6020 4585
imp 8128 89
all 8129
imp 8130 89
+ 4585 1
= 8132 5
imp 8133 89
all 8134
imp 8135 89
imp 8136 6024
imp 8131 8137
= 6032 17
imp 8139 89
all 8140
imp 8141 89
imp 108 6036
imp 8142 8143
all 8144
spec 125 112 1433
spec 8145 2847 8146
spec 8138 241 8147
= 112 2847
imp 2305 6024
spec 110 112 1433
spec 8150 2847 8151
= 1 4562
spec 56 112 1433
refl 2847
law 8155
subst 8153 2847 112 8154 8156
mp 8149 8152 8157
mp 8127 8148 8158
= 128 127
imp 8160 89
all 8161
imp 8162 89
= 216 222
imp 8164 89
all 8165
imp 8166 89
= 216 561
imp 8168 89
all 8169
imp 8170 89
= 8132 568
imp 8172 89
all 8173
imp 8174 89
imp 6024 8175
imp 8171 8176
= 216 563
imp 8178 89
all 8179
imp 8180 89
+ 3791 1
= 8182 875
imp 8183 89
all 8184
imp 8185 89
imp 108 8186
imp 8181 8187
all 8188
= 8182 148
imp 8190 89
all 8191
imp 8192 89
imp 108 8193
imp 493 8194
all 8195
all 8196
spec 157 51 1433
spec 8197 168 8198
spec 8189 112 8199
spec 8177 112 8200
spec 220 17 1433
mp 8167 8201 8202
spec 92 112 1433
mp 8163 8203 8204
mp 8123 8159 8205
mp 8097 8118 8206
mp 8090 8093 8207
mp 460 1433 8208
* 1 8083
+ 8210 127
* 8211 242
+ 8212 5
= 8085 8213
spec 8055 8211 1433
s 470
* 8216 8051
+ 364 8217
* 1 8051
+ 8219 364
* 8220 428
+ 8221 17
= 8218 8222
s 7247
* 4977 512
+ 8225 5
* 8224 8226
+ 512 8227
* 1 8226
+ 8229 512
* 8230 4978
+ 8231 5
= 8228 8232
all 8233
s 7266
* 6667 17
+ 8236 5
* 8235 8237
+ 17 8238
* 1 8237
+ 8240 17
* 8241 6668
+ 8242 5
= 8239 8243
all 8244
all 8245
spec 455 241 1433
spec 8246 127 8247
spec 8234 5 8248
spec 8223 1 8249
mp 8214 8215 8250
intro 8251
mp 8057 8209 8252
intro 8253
mp 8060 1433 8254
= 7313 8065
imp 8256 89
all 8257
imp 8258 89
* 4774 1
= 8260 5
imp 8261 89
all 8262
imp 8263 89
+ 690 5
= 8265 4780
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 4778 8270
imp 8271 89
imp 8264 8272
imp 4787 8273
+ 8225 112
* 7999 8275
= 169 4793
imp 8277 89
all 8278
imp 8279 89
+ 4798 17
= 723 8281
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
imp 8280 8286
imp 8287 89
* 4793 1
= 8289 5
imp 8290 89
all 8291
imp 8292 89
+ 723 5
= 8294 8281
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
imp 8280 8299
imp 8300 89
imp 8293 8301
imp 8288 8302
all 8303
* 3070 1
= 8305 5
imp 8306 89
all 8307
imp 8308 89
+ 1346 5
= 8310 3076
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
imp 3074 8315
imp 8316 89
imp 8309 8317
imp 3083 8318
all 8319
all 8320
= 1554 462
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
imp 460 8326
imp 8327 89
+ 1554 5
= 8329 462
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
imp 460 8334
imp 8335 89
imp 474 8336
imp 8328 8337
all 8338
all 8339
all 8340
spec 488 512 1433
spec 8341 364 8342
spec 8321 5 8343
spec 8304 1 8344
spec 8274 8276 8345
mp 528 8346 1433
= 7313 8062
imp 8348 89
all 8349
imp 8350 89
* 1082 519
s 8352
* 8353 127
s 8354
= 8260 8355
imp 8356 89
all 8357
imp 8358 89
* 8355 5
= 8260 8360
imp 8361 89
all 8362
imp 8363 89
imp 8359 8364
= 8289 17
imp 8366 89
all 8367
imp 8368 89
= 8289 69
imp 8370 89
all 8371
imp 8372 89
imp 8369 8373
all 8374
spec 303 5502 1433
spec 8375 7999 8376
spec 8365 8275 8377
= 7 512
imp 8379 89
all 8380
imp 8381 89
* 6 519
s 8383
* 8384 1
= 8385 8355
imp 8386 89
all 8387
imp 8388 89
imp 8382 8389
spec 8390 5 1433
mp 511 8391 1433
mp 8351 8378 8392
mp 8259 8347 8393
intro 8394
intro 8395
gen 8396
gen 8397
mp 8077 8255 8398
intro 8399
mp 8080 8086 8400
intro 8401
mp 8048 1433 8402
intro 8403
gen 8404
mp 8007 8030 8405
intro 8406
dne 8407
intro 8408
intro 8409
intro 8410
gen 8411
gen 8412
gen 8413
gen 8414
mp 552 7992 8415
intro 8416
mp 460 1433 1433
intro 8418
intro 8419
mp 468 1433 8420
intro 8421
dne 8422
mp 460 1433 8423
mp 466 1433 1433
intro 8425
intro 8426
mp 468 1433 8427
intro 8428
dne 8429
+ 512 17
= 8431 8031
imp 8432 89
all 8433
imp 8434 89
= 7247 17
imp 8436 89
all 8437
+ 519 112
+ 6673 127
= 8439 8440
imp 8441 89
all 8442
imp 8443 89
* 8 4978
+ 8445 112
= 8431 8446
spec 8442 8 1433
* 18 6668
+ 8449 127
= 2219 8450
* 5 4978
+ 8452 112
= 1 519
refl 512
law 8455
subst 8454 512 8453 1433 8456
* 17 6668
+ 8458 127
+ 8459 1
= 8460 8450
* 6668 5
= 1 8462
refl 7247
law 8464
subst 8463 7247 17 1433 8465
subst 2464 17 7247 8466 2533
+ 8459 8462
= 8468 1
* 127 364
* 1 8470
* 1 364
* 5 8470
* 5 364
+ 8474 112
+ 8473 8475
+ 5 8476
+ 8472 8477
+ 8471 8478
+ 1 8479
= 1 8450
= 8450 1
+ 8473 8474
+ 5 8483
+ 8472 8484
+ 8471 8485
+ 1 8486
+ 8487 112
* 364 512
* 5 8489
* 5 512
* 17 8489
* 17 512
+ 8492 8493
+ 17 8494
+ 8491 8495
+ 8490 8496
+ 5 8497
+ 8498 127
= 8499 1
+ 8486 112
+ 1 8501
+ 8497 127
+ 5 8503
= 8504 8
= 8503 1
+ 8485 112
+ 8471 8507
+ 8496 127
+ 8490 8509
+ 8490 1
= 8510 8511
= 8509 1
+ 8484 112
+ 8472 8514
+ 8495 127
+ 8491 8516
+ 8491 1
= 8517 8518
= 8516 1
+ 8483 112
+ 5 8521
+ 8494 127
+ 17 8523
= 8524 25
+ 8494 1
+ 8493 1
+ 8492 8527
= 8526 8528
* 512 519
* 112 8530
+ 8531 5
+ 8532 1
+ 8531 8
= 8533 8534
all 8535
spec 23 8473 1433
spec 8536 8474 8537
spec 8529 112 8538
refl 8522
law 8540
subst 8525 8521 8476 8539 8541
+ 8495 1
+ 17 8526
= 8543 8544
+ 112 8
= 159 8546
all 8547
spec 23 5 1433
spec 8548 8483 8549
spec 8545 112 8550
subst 8520 8522 8477 8542 8551
refl 8515
law 8553
subst 8519 8514 8477 8552 8554
+ 8496 1
+ 8491 8543
= 8556 8557
* 17 519
+ 8559 5
+ 8560 1
+ 8559 8
= 8561 8562
all 8563
spec 23 8472 1433
spec 8564 8484 8565
spec 8558 112 8566
subst 8513 8515 8478 8555 8567
refl 8508
law 8569
subst 8512 8507 8478 8568 8570
+ 8497 1
+ 8490 8556
= 8572 8573
* 17 8530
+ 8575 5
+ 8576 1
+ 8575 8
= 8577 8578
all 8579
spec 23 8471 1433
spec 8580 8485 8581
spec 8574 112 8582
subst 8506 8508 8479 8571 8583
refl 8502
law 8585
subst 8505 8501 8479 8584 8586
+ 8498 1
+ 5 8572
= 8588 8589
spec 23 1 1433
spec 22 8486 8591
spec 8590 112 8592
subst 8500 8502 8480 8587 8593
= 8450 7406
= 8449 1
+ 8470 364
+ 51 8597
* 13 8598
+ 8489 512
+ 51 8600
* 5286 8601
= 8602 1
+ 8471 8472
+ 1 8604
+ 8605 8484
+ 8490 8491
+ 5 8607
+ 8608 8495
= 8609 1
+ 8604 8484
+ 1 8611
+ 8607 8495
+ 5 8613
= 8614 8
+ 8607 1
+ 8490 8518
= 8616 8617
spec 8580 8472 8581
spec 8618 8484 8619
refl 8612
law 8621
subst 8615 8611 8486 8620 8622
+ 8608 1
+ 5 8616
= 8624 8625
spec 22 8604 8591
spec 8626 8484 8627
subst 8610 8612 8487 8623 8628
* 1 8598
* 5 8598
+ 8630 8631
* 5 8601
* 17 8601
+ 8633 8634
= 8635 1
+ 8605 8631
+ 8608 8634
= 8638 8624
= 8634 1
* 5 51
* 5 8597
+ 8641 8642
* 17 51
* 17 8600
+ 8644 8645
= 8646 1
+ 5 8642
+ 17 8645
= 8649 25
+ 8489 1
* 17 8651
+ 8492 70
= 8652 8653
* 112 8
+ 148 292
= 8655 8656
all 8657
spec 74 5 1433
spec 8658 8470 8659
spec 8654 364 8660
refl 8648
law 8662
subst 8650 8642 8483 8661 8663
+ 1 8645
= 8646 8665
spec 53 5 1433
refl 8643
law 8668
subst 8666 8641 5 8667 8669
subst 8647 8648 8484 8664 8670
* 17 216
+ 8644 70
= 8672 8673
spec 8658 51 8659
spec 8674 8597 8675
subst 8640 8643 8484 8671 8676
refl 8637
law 8678
subst 8639 8631 8484 8677 8679
+ 1 8634
= 8635 8681
= 8633 1
* 1 8597
+ 52 8684
* 5 8600
+ 8641 8686
= 8687 1
+ 1 8684
+ 5 8686
= 8690 8
* 5 8651
+ 8490 59
= 8692 8693
spec 74 1 1433
spec 73 8470 8695
spec 8694 364 8696
refl 8689
law 8698
subst 8691 8684 8604 8697 8699
+ 1 8686
= 8687 8701
spec 53 1 1433
refl 8685
law 8704
subst 8702 52 1 8703 8705
subst 8688 8689 8605 8700 8706
* 5 216
+ 8641 59
= 8708 8709
spec 73 51 8695
spec 8710 8597 8711
subst 8683 8685 8605 8707 8712
refl 8632
law 8714
subst 8682 8630 8605 8713 8715
subst 8636 8637 8606 8680 8716
* 5286 1
+ 59 70
= 8718 8719
spec 80 1 1433
spec 79 5 8721
spec 8720 8598 8722
subst 8603 8632 8606 8717 8723
subst 8603 8606 8487 8629 8724
* 13 4978
* 5286 6668
= 8727 8718
= 6668 1
+ 8597 51
+ 8600 51
= 8731 1
+ 51 364
+ 8470 8733
+ 8489 216
+ 51 8651
= 8735 8736
+ 8530 8
+ 8530 1
+ 5 8739
= 8738 8740
all 8741
spec 34 8470 1433
spec 8742 51 8743
spec 8737 364 8744
+ 364 51
+ 8470 8746
+ 512 51
+ 8489 8748
= 8749 8651
+ 1 512
= 6032 8751
spec 15 364 1433
spec 8752 51 8753
refl 8747
law 8755
subst 8750 8746 8733 8754 8756
+ 8600 1
+ 8489 6032
= 8758 8759
+ 8530 5
+ 8761 1
= 8762 8738
all 8763
spec 23 8470 1433
spec 8764 364 8765
spec 8760 51 8766
subst 8732 8747 8734 8757 8767
subst 8732 8734 8598 8745 8768
s 8597
= 1 8731
+ 8597 0
s 8772
+ 8600 0
s 8774
= 8775 193
add0 8597
law 8777
refl 8773
law 8779
subst 8776 8772 8597 8778 8780
addS 8597 0
law 8782
subst 8732 8773 8770 8781 8783
refl 8730
law 8785
subst 8771 8730 8770 8784 8786
= 6668 193
= 6667 1
+ 51 127
* 8790 364
* 8733 512
= 8792 1
+ 364 8470
spec 8752 8470 8753
+ 4585 8470
* 51 512
+ 8797 8489
+ 1 8489
= 8798 8799
spec 56 364 1433
refl 8796
law 8802
subst 8800 4585 364 8801 8803
* 8733 1
* 364 1
+ 55 8806
= 8805 8807
+ 51 5
* 8809 1
+ 55 59
= 8810 8811
all 8812
spec 80 51 1433
spec 8813 127 8814
spec 8808 364 8815
subst 8793 8796 8794 8804 8816
subst 8793 8794 8597 8795 8817
* 1 512
= 6667 8819
= 563 1
+ 127 51
= 6020 7409
spec 15 127 1433
spec 8823 51 8824
= 1 8746
= 8746 1
+ 127 0
s 8828
+ 364 0
s 8830
= 8831 193
add0 127
law 8833
refl 8829
law 8835
subst 8832 8828 127 8834 8836
addS 127 0
law 8838
subst 8827 8829 561 8837 8839
refl 8822
law 8841
subst 8826 8822 561 8840 8842
subst 8821 8822 8790 8825 8843
refl 4977
law 8845
subst 8820 561 8790 8844 8846
subst 8789 8791 8597 8818 8847
refl 4978
law 8849
subst 8788 4977 8597 8848 8850
subst 8729 8770 8730 8787 8851
subst 8729 8730 8598 8769 8852
refl 8726
law 8854
subst 8728 4978 8598 8853 8855
= 8449 6673
spec 7974 1 7975
refl 8445
law 8859
subst 8857 8 13 8858 8860
subst 8596 8726 8599 8856 8861
subst 8596 8599 8487 8725 8862
refl 8446
law 8864
subst 8595 8445 8487 8863 8865
subst 8482 8488 8480 8594 8866
subst 8481 8446 8480 8867 8865
+ 8477 8605
+ 8493 127
+ 8492 8870
+ 17 8871
+ 8872 8608
= 8873 1
+ 8472 8476
+ 8471 8875
+ 1 8876
+ 5 8877
+ 8491 8871
+ 8490 8879
+ 5 8880
+ 17 8881
= 8882 1
+ 5 8876
+ 1 8884
+ 17 8880
+ 5 8886
= 8887 8
= 8886 1
+ 5 8875
+ 8471 8890
+ 17 8879
+ 8490 8892
= 8893 8511
+ 17 8518
+ 8491 25
= 8895 8896
+ 5 113
= 8546 8898
all 8899
spec 34 5 1433
spec 8900 8472 8901
spec 8897 8476 8902
refl 8891
law 8904
subst 8894 8890 8478 8903 8905
+ 17 8511
+ 8490 25
= 8907 8908
spec 8900 8471 8901
spec 8909 8875 8910
subst 8889 8891 8479 8906 8911
refl 8885
law 8913
subst 8888 8884 8479 8912 8914
spec 8900 1 8901
spec 32 8876 8916
subst 8883 8885 8480 8915 8917
+ 8476 8605
+ 5 8919
+ 8871 8608
+ 17 8921
= 8922 25
= 8921 1
+ 8472 8475
+ 8471 8925
+ 1 8926
+ 8473 8927
+ 8491 8870
+ 8490 8929
+ 5 8930
+ 8492 8931
= 8932 1
+ 8473 8926
+ 1 8934
+ 8492 8930
+ 5 8936
= 8937 8
= 8936 1
+ 8473 8925
+ 8471 8940
+ 8492 8929
+ 8490 8942
= 8943 8511
+ 8492 8518
+ 8492 1
+ 8491 8946
= 8945 8947
+ 8531 1
+ 5 8949
= 8534 8950
all 8951
spec 34 8473 1433
spec 8952 8472 8953
spec 8948 8475 8954
refl 8941
law 8956
subst 8944 8940 8875 8955 8957
+ 8492 8511
+ 8490 8946
= 8959 8960
spec 8952 8471 8953
spec 8961 8925 8962
subst 8939 8941 8876 8958 8963
refl 8935
law 8965
subst 8938 8934 8876 8964 8966
+ 8492 8
+ 5 8946
= 8968 8969
spec 8952 1 8953
spec 8970 8926 8971
subst 8933 8935 8877 8967 8972
+ 8475 8605
+ 8473 8974
+ 8870 8608
+ 8492 8976
= 8977 8946
= 8976 1
+ 8472 112
+ 8471 8980
+ 1 8981
+ 8474 8982
+ 8491 127
+ 8490 8984
+ 5 8985
+ 8493 8986
= 8987 1
+ 8474 8981
+ 1 8989
+ 8493 8985
+ 5 8991
= 8992 8
= 8991 1
+ 8474 8980
+ 8471 8995
+ 8493 8984
+ 8490 8997
= 8998 8511
+ 8493 8518
+ 8491 8527
= 9000 9001
* 112 519
+ 9003 8
+ 9003 1
+ 5 9005
= 9004 9006
all 9007
spec 34 8474 1433
spec 9008 8472 9009
spec 9002 112 9010
refl 8996
law 9012
subst 8999 8995 8925 9011 9013
+ 8493 8511
+ 8490 8527
= 9015 9016
spec 9008 8471 9009
spec 9017 8980 9018
subst 8994 8996 8926 9014 9019
refl 8990
law 9021
subst 8993 8989 8926 9020 9022
+ 8493 8
+ 5 8527
= 9024 9025
spec 9008 1 9009
spec 9026 8981 9027
subst 8988 8990 8927 9023 9028
+ 112 8605
+ 8474 9030
+ 127 8608
+ 8493 9032
= 9033 8527
= 9032 1
+ 112 8604
+ 1 9036
+ 127 8607
+ 5 9038
= 9039 8
= 9038 1
+ 112 8472
+ 8471 9042
+ 127 8491
+ 8490 9044
= 9045 8511
= 128 7406
spec 15 112 1433
spec 9047 8472 9048
refl 9043
law 9050
subst 9046 9042 8980 9049 9051
+ 127 8511
+ 8490 128
= 9053 9054
+ 364 8
+ 5 6020
= 9056 9057
all 9058
spec 34 112 1433
spec 9059 8471 9060
spec 9055 8472 9061
subst 9041 9043 8981 9052 9062
refl 9037
law 9064
subst 9040 9036 8981 9063 9065
+ 127 8
+ 5 128
= 9067 9068
spec 9059 1 9060
spec 9069 8604 9070
subst 9035 9037 8982 9066 9071
refl 9031
law 9073
subst 9034 9030 8982 9072 9074
+ 8870 1
+ 8493 128
= 9076 9077
+ 9003 5
+ 9079 1
= 9080 9004
all 9081
spec 23 8474 1433
spec 9082 112 9083
spec 9078 8605 9084
subst 8979 9031 8983 9075 9085
subst 8979 8983 8927 9029 9086
refl 8975
law 9088
subst 8978 8974 8927 9087 9089
+ 8871 1
+ 8492 9076
= 9091 9092
spec 8536 8475 8537
spec 9093 8605 9094
subst 8924 8975 8928 9090 9095
subst 8924 8928 8877 8973 9096
refl 8920
law 9098
subst 8923 8919 8877 9097 9099
+ 8872 1
+ 17 9091
= 9101 9102
spec 8548 8476 8549
spec 9103 8605 9104
subst 8874 8920 8878 9100 9105
subst 8874 8878 8480 8918 9106
+ 8477 7247
+ 8872 8462
= 9109 9101
= 8462 1
* 8598 1
* 8601 5
= 9113 1
* 8597 1
+ 55 9115
* 8600 5
+ 758 9117
= 9118 1
+ 1 9115
+ 5 9117
= 9121 8
= 9117 1
* 8470 1
+ 9124 8806
* 8489 5
* 512 5
+ 9126 9127
= 9128 1
+ 8471 8806
+ 8490 9127
= 9131 8511
* 512 1
= 9133 8819
spec 66 364 1433
spec 9134 1 9135
refl 9130
law 9137
subst 9132 8806 8472 9136 9138
+ 1 9127
= 9128 9140
= 9126 1
* 127 8472
* 364 8491
= 9144 1
* 1 127
* 9146 364
* 8474 1
* 5 8806
= 9148 9149
spec 86 1 1433
spec 85 127 9151
spec 9150 364 9152
* 127 1
* 9154 364
* 364 5
* 9156 512
= 9157 8819
= 8806 8472
spec 66 127 1433
spec 9159 1 9160
refl 9155
law 9162
subst 9158 9154 9146 9161 9163
= 1 9157
* 9156 1
* 364 59
= 9166 9167
* 9127 1
* 512 59
= 9169 9170
all 9171
spec 86 127 1433
spec 9172 1 9173
spec 9168 364 9174
subst 9165 9155 9143 9175 9163
subst 9145 9155 9147 9164 9176
subst 9145 9147 8471 9153 9177
* 127 8806
* 364 9127
= 9180 8806
refl 9179
law 9182
subst 9181 8806 8472 9136 9183
* 8489 1
* 364 9133
= 9185 9186
spec 9172 364 9173
spec 9187 1 9188
subst 9142 9179 9143 9184 9189
subst 9142 9143 8471 9178 9190
refl 9125
law 9192
subst 9141 9124 8471 9191 9193
subst 9129 9130 8604 9139 9194
* 8600 1
+ 9185 9133
= 9196 9197
* 8761 1
* 8530 1
+ 9200 59
= 9199 9201
all 9202
spec 80 8470 1433
spec 9203 364 9204
spec 9198 1 9205
subst 9123 9125 8604 9195 9206
refl 9120
law 9208
subst 9122 9115 8604 9207 9209
+ 1 9117
= 9118 9211
spec 56 1 1433
refl 9116
law 9214
subst 9212 55 1 9213 9215
subst 9119 9120 8605 9210 9216
* 8601 1
+ 55 9196
= 9218 9219
spec 8813 8597 8814
spec 9220 1 9221
subst 9114 9116 8605 9217 9222
= 8462 64
subst 9224 4978 8598 8853 8465
subst 9111 9112 8605 9223 9225
refl 9108
law 9227
subst 9110 7247 8605 9226 9228
+ 1 8462
= 8468 9230
= 8459 1
= 8459 7406
= 8458 1
= 8458 70
refl 8452
law 9236
subst 9235 4978 8598 8853 9237
subst 9234 8631 8484 8677 9238
refl 8453
law 9240
subst 9233 8452 8484 9239 9241
subst 9232 8514 8477 8552 9242
+ 8453 7247
refl 9244
law 9245
subst 9231 8453 8477 9243 9246
subst 8469 9108 8869 9229 9247
subst 8469 8869 8480 9107 9248
subst 8469 8480 8446 8868 9249
subst 8461 7247 17 8467 9250
subst 8451 8453 512 8457 9251
mp 8447 8448 9252
intro 9253
mp 8444 1433 9254
intro 9255
gen 9256
mp 8438 1433 9257
intro 9258
dne 9259
mp 8435 1433 9260
intro 9261
gen 9262
mp 465 8430 9263
intro 9264
dne 9265
mp 479 8424 9266
intro 9267
intro 9268
intro 9269
gen 9270
gen 9271
gen 9272
gen 9273
gen 9274
mp 489 8417 9275
intro 9276
* 127 112
+ 9278 17
* 666 9279
+ 112 9280
= 9281 1
* 5 112
* 1 9283
* 17 112
* 1 9285
* 112 112
* 17 9287
* 1 9288
+ 17 9285
+ 5 9290
+ 9289 9291
+ 9286 9292
+ 9284 9293
+ 64 9294
* 5 9279
+ 9296 112
* 9297 561
+ 9298 17
= 1 9299
= 9299 1
+ 9289 9290
+ 9286 9302
+ 9284 9303
+ 64 9304
+ 9305 5
* 5 17
* 17 127
* 5 9308
* 112 127
* 5 9310
* 127 127
* 112 9312
* 5 9313
+ 112 9310
+ 9314 9315
+ 9311 9316
+ 9309 9317
+ 9307 9318
+ 9319 17
= 9320 1
+ 9304 5
+ 64 9322
+ 9318 17
+ 9307 9324
+ 9307 1
= 9325 9326
= 9324 1
+ 9303 5
+ 9284 9329
+ 9317 17
+ 9309 9331
+ 9309 1
= 9332 9333
= 9331 1
+ 9302 5
+ 9286 9336
+ 9316 17
+ 9311 9338
+ 9311 1
= 9339 9340
= 9338 1
+ 9290 5
+ 9289 9343
+ 9315 17
+ 9314 9345
+ 9314 1
= 9346 9347
= 9345 1
+ 5 9285
+ 17 9350
+ 112 25
+ 17 113
= 9352 9353
all 9069
spec 34 17 1433
spec 9355 5 9356
spec 9354 9285 9357
+ 9285 5
+ 17 9359
+ 9310 17
+ 112 9361
= 9362 113
+ 9310 1
+ 1 9310
= 9364 9365
spec 15 9285 1433
spec 9366 5 9367
refl 9360
law 9369
subst 9363 9359 9350 9368 9370
+ 9315 1
+ 112 9364
= 9372 9373
+ 6102 1
= 9375 9067
all 9376
spec 23 17 1433
spec 9377 9285 9378
spec 9374 5 9379
subst 9349 9360 9351 9371 9380
subst 9349 9351 9291 9358 9381
refl 9344
law 9383
subst 9348 9343 9291 9382 9384
+ 9316 1
+ 9314 9372
= 9386 9387
* 364 364
* 127 9389
* 17 9390
+ 9391 5
+ 9392 1
+ 9391 8
= 9393 9394
all 9395
spec 23 9289 1433
spec 9396 9290 9397
spec 9388 5 9398
subst 9342 9344 9292 9385 9399
refl 9337
law 9401
subst 9341 9336 9292 9400 9402
+ 9317 1
+ 9311 9386
= 9404 9405
* 17 8470
+ 9407 5
+ 9408 1
+ 9407 8
= 9409 9410
all 9411
spec 23 9286 1433
spec 9412 9302 9413
spec 9406 5 9414
subst 9335 9337 9293 9403 9415
refl 9330
law 9417
subst 9334 9329 9293 9416 9418
+ 9318 1
+ 9309 9404
= 9420 9421
* 112 364
* 17 9423
+ 9424 5
+ 9425 1
+ 9424 8
= 9426 9427
all 9428
spec 23 9284 1433
spec 9429 9303 9430
spec 9422 5 9431
subst 9328 9330 9294 9419 9432
refl 9323
law 9434
subst 9327 9322 9294 9433 9435
+ 9319 1
+ 9307 9420
= 9437 9438
+ 9359 1
+ 9285 8
= 9440 9441
all 9442
spec 23 64 1433
spec 9443 9304 9444
spec 9439 5 9445
subst 9321 9323 9295 9436 9446
= 9299 42
= 9298 1
+ 9286 17
+ 64 9450
+ 51 112
* 9451 9452
+ 9311 112
+ 9307 9454
* 9455 8790
= 9456 1
+ 64 9284
+ 9458 9303
+ 9307 9309
+ 9460 1
+ 9307 9333
= 9461 9462
spec 9443 9284 9444
spec 9463 9303 9464
* 64 9452
* 9450 9452
+ 9466 9467
* 9307 8790
* 9454 8790
+ 9469 9470
= 9471 1
+ 9458 9467
+ 9460 9470
= 9474 9461
= 9470 1
+ 9286 9289
+ 9477 9290
+ 9311 9314
+ 9479 1
+ 9311 9347
= 9480 9481
spec 9412 9289 9413
spec 9482 9290 9483
* 9286 9452
* 17 9452
+ 9485 9486
* 9311 8790
* 112 8790
+ 9488 9489
= 9490 1
+ 9477 9486
+ 9479 9489
= 9493 9480
= 9489 1
+ 8644 9285
* 112 51
+ 9497 9310
= 9498 9365
spec 53 17 1433
refl 9496
law 9501
subst 9499 8644 17 9500 9502
* 112 216
+ 9497 292
= 9504 9505
* 127 8
* 127 5
+ 9508 9154
= 9507 9509
all 9510
spec 74 17 1433
spec 9511 51 9512
spec 9506 112 9513
subst 9495 9496 9290 9503 9514
refl 9492
law 9516
subst 9494 9486 9290 9515 9517
+ 1 9489
= 9490 9519
= 9488 1
* 9286 51
* 9286 112
+ 9522 9523
* 9311 51
* 9311 127
+ 9525 9526
= 9527 1
+ 9286 9523
+ 9311 9526
= 9530 9340
= 9526 1
* 9285 112
* 1 9533
* 9310 127
* 5 9535
= 9536 59
* 9310 1
* 112 9154
= 9538 9539
* 9508 1
* 127 59
= 9541 9542
all 9543
spec 86 17 1433
spec 9544 112 9545
spec 9540 112 9546
refl 9534
law 9548
subst 9537 9533 9288 9547 9549
* 9311 1
* 5 9538
= 9551 9552
spec 85 9285 9151
spec 9553 112 9554
subst 9532 9534 9289 9550 9555
refl 9529
law 9557
subst 9531 9523 9289 9556 9558
+ 1 9526
= 9527 9560
spec 53 9286 1433
refl 9524
law 9563
subst 9561 9522 9286 9562 9564
subst 9528 9529 9477 9559 9565
* 9311 216
+ 9525 9551
= 9567 9568
* 9407 8
* 9407 5
* 9407 1
+ 9571 9572
= 9570 9573
all 9574
spec 74 9286 1433
spec 9575 51 9576
spec 9569 112 9577
subst 9521 9524 9477 9566 9578
refl 9487
law 9580
subst 9520 9485 9477 9579 9581
subst 9491 9492 9478 9518 9582
* 9454 1
+ 9551 292
= 9584 9585
* 9408 1
+ 9572 59
= 9587 9588
all 9589
spec 80 9286 1433
spec 9590 17 9591
spec 9586 9452 9592
subst 9476 9487 9478 9583 9593
subst 9476 9478 9303 9484 9594
refl 9473
law 9596
subst 9475 9467 9303 9595 9597
+ 1 9470
= 9471 9599
= 9469 1
* 64 51
* 64 112
+ 9602 9603
* 9307 51
* 9307 127
+ 9605 9606
= 9607 1
+ 64 9603
+ 9307 9606
= 9610 9326
* 9307 1
* 5 70
= 9612 9613
spec 85 5 9151
spec 9614 112 9615
refl 9609
law 9617
subst 9611 9603 9284 9616 9618
+ 1 9606
= 9607 9620
spec 53 64 1433
refl 9604
law 9623
subst 9621 9602 64 9622 9624
subst 9608 9609 9458 9619 9625
* 9307 216
+ 9605 9612
= 9627 9628
* 9285 8
* 9285 5
* 9285 1
+ 9631 9632
= 9630 9633
all 9634
spec 74 64 1433
spec 9635 51 9636
spec 9629 112 9637
subst 9601 9604 9458 9626 9638
refl 9468
law 9640
subst 9600 9466 9458 9639 9641
subst 9472 9473 9459 9598 9642
* 9455 1
+ 9612 9584
= 9644 9645
* 9359 1
+ 9632 59
= 9647 9648
all 9649
spec 80 64 1433
spec 9650 9450 9651
spec 9646 9452 9652
subst 9457 9468 9459 9643 9653
subst 9457 9459 9305 9465 9654
* 9451 222
* 9455 561
= 9657 9644
= 561 1
+ 112 51
spec 9047 51 9048
= 1 8822
= 8822 1
+ 112 0
s 9664
= 8829 193
add0 112
law 9667
refl 9665
law 9669
subst 9666 9664 112 9668 9670
addS 112 0
law 9672
subst 9663 9665 222 9671 9673
refl 9660
law 9675
subst 9662 9660 222 9674 9676
subst 9659 9660 9452 9661 9677
refl 9656
law 9679
subst 9658 222 9452 9678 9680
* 1 561
= 9298 9682
= 9297 1
+ 64 9286
+ 9685 17
+ 9307 9311
+ 9687 1
+ 9307 9340
= 9688 9689
spec 9443 9286 9444
spec 9690 17 9691
= 9297 2219
= 9296 1
* 1 9350
* 5 25
+ 9307 59
= 9696 9697
spec 73 5 8695
spec 9698 9285 9699
= 9296 59
= 9279 1
= 9279 42
= 9154 9146
spec 66 112 1433
spec 9704 17 9705
refl 445
law 9707
subst 9703 348 9285 9706 9708
subst 9702 9359 9350 9368 9709
refl 448
law 9711
subst 9701 445 9350 9710 9712
subst 9694 9695 9685 9700 9713
refl 449
law 9715
subst 9693 448 9685 9714 9716
subst 9684 9686 9451 9692 9717
refl 450
law 9719
subst 9683 449 9451 9718 9720
subst 9449 9656 9453 9681 9721
subst 9449 9453 9305 9655 9722
refl 451
law 9724
subst 9448 450 9305 9723 9725
subst 9301 9306 9295 9447 9726
subst 9300 451 9295 9727 9725
+ 9289 9350
+ 9286 9729
+ 9284 9730
+ 64 9731
+ 17 9732
+ 17 9310
+ 9314 9734
+ 9311 9735
+ 9309 9736
+ 9307 9737
+ 112 9738
= 9739 1
+ 17 9731
+ 64 9741
+ 112 9737
+ 9307 9743
= 9744 9326
= 9743 1
+ 17 9730
+ 9284 9747
+ 112 9736
+ 9309 9749
= 9750 9333
= 9749 1
+ 17 9729
+ 9286 9753
+ 112 9735
+ 9311 9755
= 9756 9340
= 9755 1
+ 9289 9351
+ 112 9734
+ 9314 9760
= 9761 9347
refl 9759
law 9763
subst 9762 9351 9291 9358 9764
+ 112 9347
+ 9314 113
= 9766 9767
spec 9355 9289 9356
spec 9768 9350 9769
subst 9758 9759 9292 9765 9770
refl 9754
law 9772
subst 9757 9753 9292 9771 9773
+ 112 9340
+ 9311 113
= 9775 9776
spec 9355 9286 9356
spec 9777 9729 9778
subst 9752 9754 9293 9774 9779
refl 9748
law 9781
subst 9751 9747 9293 9780 9782
+ 112 9333
+ 9309 113
= 9784 9785
spec 9355 9284 9356
spec 9786 9730 9787
subst 9746 9748 9294 9783 9788
refl 9742
law 9790
subst 9745 9741 9294 9789 9791
+ 112 9326
+ 9307 113
= 9793 9794
spec 9355 64 9356
spec 9795 9731 9796
subst 9740 9742 9295 9792 9797
= 9281 113
= 9280 1
* 1 112
+ 1 9801
+ 51 9802
* 9803 9350
* 5 127
+ 5 9805
+ 51 9806
* 9807 9734
= 9808 1
+ 9284 9477
+ 64 9810
+ 9350 9811
+ 9309 9479
+ 9307 9813
+ 9734 9814
= 9815 1
+ 9289 9285
+ 9286 9817
+ 9284 9818
+ 64 9819
+ 5 9820
+ 9314 9310
+ 9311 9822
+ 9309 9823
+ 9307 9824
+ 17 9825
= 9826 1
+ 5 9819
+ 64 9828
+ 17 9824
+ 9307 9830
= 9831 9326
= 9830 1
+ 5 9818
+ 9284 9834
+ 17 9823
+ 9309 9836
= 9837 9333
= 9836 1
+ 5 9817
+ 9286 9840
+ 17 9822
+ 9311 9842
= 9843 9340
+ 17 9347
+ 9314 25
= 9845 9846
spec 8900 9289 8901
spec 9847 9285 9848
refl 9841
law 9850
subst 9844 9840 9729 9849 9851
+ 17 9340
+ 9311 25
= 9853 9854
spec 8900 9286 8901
spec 9855 9817 9856
subst 9839 9841 9730 9852 9857
refl 9835
law 9859
subst 9838 9834 9730 9858 9860
+ 17 9333
+ 9309 25
= 9862 9863
spec 8900 9284 8901
spec 9864 9818 9865
subst 9833 9835 9731 9861 9866
refl 9829
law 9868
subst 9832 9828 9731 9867 9869
+ 17 9326
+ 9307 25
= 9871 9872
spec 8900 64 8901
spec 9873 9819 9874
subst 9827 9829 9732 9870 9875
+ 9285 9811
+ 5 9877
+ 9310 9814
+ 17 9879
= 9880 25
= 9879 1
+ 9285 9810
+ 64 9883
+ 9310 9813
+ 9307 9885
= 9886 9326
= 9885 1
+ 9285 9477
+ 9284 9889
+ 9310 9479
+ 9309 9891
= 9892 9333
= 9891 1
+ 9285 9289
+ 9286 9895
+ 9310 9314
+ 9311 9897
= 9898 9340
spec 9366 9289 9367
refl 9896
law 9901
subst 9899 9895 9817 9900 9902
+ 9310 9340
+ 9311 9364
= 9904 9905
+ 8470 8
+ 8470 1
+ 5 9908
= 9907 9909
all 9910
spec 34 9285 1433
spec 9911 9286 9912
spec 9906 9289 9913
subst 9894 9896 9818 9903 9914
refl 9890
law 9916
subst 9893 9889 9818 9915 9917
+ 9310 9333
+ 9309 9364
= 9919 9920
spec 9911 9284 9912
spec 9921 9477 9922
subst 9888 9890 9819 9918 9923
refl 9884
law 9925
subst 9887 9883 9819 9924 9926
+ 9310 9326
+ 9307 9364
= 9928 9929
spec 9911 64 9912
spec 9930 9810 9931
subst 9882 9884 9820 9927 9932
refl 9878
law 9934
subst 9881 9877 9820 9933 9935
+ 9734 1
+ 17 9364
= 9937 9938
spec 8548 9285 8549
spec 9939 9811 9940
subst 9816 9878 9821 9936 9941
subst 9816 9821 9732 9876 9942
* 51 9350
* 9802 9350
+ 9944 9945
* 51 9734
* 9806 9734
+ 9947 9948
= 9949 1
+ 9350 9945
+ 9734 9948
= 9952 9937
= 9948 1
+ 9284 9289
+ 9685 9955
+ 9309 9314
+ 9687 9957
= 9958 1
+ 9286 9955
+ 64 9960
+ 9311 9957
+ 9307 9962
= 9963 9326
+ 9311 9333
+ 9309 9340
= 9965 9966
+ 9407 1
+ 5 9968
= 9410 9969
all 9970
spec 34 9286 1433
spec 9971 9284 9972
spec 9967 9289 9973
refl 9961
law 9975
subst 9964 9960 9810 9974 9976
spec 9690 9955 9691
subst 9959 9961 9811 9977 9978
* 9801 9350
+ 9695 9980
* 5 9734
* 9805 9734
+ 9982 9983
= 9984 1
+ 9685 9980
+ 9687 9983
= 9987 9688
= 9983 1
* 9801 5
* 9801 9285
+ 9990 9991
* 9805 17
* 9805 9310
+ 9993 9994
= 9995 1
+ 9284 9991
+ 9309 9994
= 9998 9333
= 9994 1
* 112 9285
* 1 10001
* 127 9310
* 5 10003
= 10004 59
= 10003 1
* 348 112
* 9278 127
= 10008 9146
refl 10007
law 10010
subst 10009 348 9285 9706 10011
= 1 10008
* 9278 1
* 127 292
= 10014 10015
all 9168
spec 86 112 1433
spec 10017 17 10018
spec 10016 112 10019
subst 10013 10007 10001 10020 10011
subst 10006 10007 9533 10012 10021
subst 10006 9533 9288 9547 10022
refl 10002
law 10024
subst 10005 10001 9288 10023 10025
* 9805 1
* 5 9154
= 10027 10028
spec 85 112 9151
spec 10029 9285 10030
subst 10000 10002 9289 10026 10031
refl 9997
law 10033
subst 9999 9991 9289 10032 10034
+ 1 9994
= 9995 10036
= 9993 1
* 1 148
* 5 146
= 10040 59
spec 9704 5 9705
refl 10039
law 10043
subst 10041 148 9283 10042 10044
spec 10029 5 10030
subst 10038 10039 9284 10045 10046
refl 9992
law 10048
subst 10037 9990 9284 10047 10049
subst 9996 9997 9955 10035 10050
* 9805 25
+ 9993 10027
= 10052 10053
* 17 364
* 10055 8
* 10055 5
* 10055 1
+ 10057 10058
= 10056 10059
all 10060
spec 74 9801 1433
spec 10061 5 10062
spec 10054 9285 10063
subst 9989 9992 9955 10051 10064
refl 9986
law 10066
subst 9988 9980 9955 10065 10067
+ 1 9983
= 9984 10069
refl 9981
law 10071
subst 10070 9695 9685 9700 10072
subst 9985 9986 9956 10068 10073
* 9806 1
+ 59 10027
= 10075 10076
spec 79 9801 8721
spec 10077 9350 10078
subst 9954 9981 9956 10074 10079
subst 9954 9956 9811 9979 10080
refl 9951
law 10082
subst 9953 9945 9811 10081 10083
+ 1 9948
= 9949 10085
= 9947 1
* 51 9285
+ 758 10088
* 51 9310
+ 3791 10090
= 10091 1
+ 5 10088
+ 17 10090
= 10094 25
spec 56 9285 1433
refl 10093
law 10097
subst 10095 10088 9285 10096 10098
+ 1 10090
= 10091 10100
spec 56 5 1433
refl 10089
law 10103
subst 10101 758 5 10102 10104
subst 10092 10093 9350 10099 10105
* 51 25
+ 3791 55
= 10107 10108
* 51 8
+ 758 55
= 10110 10111
all 10112
spec 74 51 1433
spec 10113 5 10114
spec 10109 9285 10115
subst 10087 10089 9350 10106 10116
refl 9946
law 10118
subst 10086 9944 9350 10117 10119
subst 9950 9951 9812 10084 10120
* 9807 1
+ 55 10075
= 10122 10123
spec 8813 9802 8814
spec 10124 9350 10125
subst 9809 9946 9812 10121 10126
subst 9809 9812 9732 9943 10127
* 9803 445
* 9807 9279
= 10130 10122
refl 10129
law 10132
subst 10131 445 9350 9710 10133
* 1 9279
= 9280 10135
= 666 1
+ 9802 51
+ 9806 51
= 10139 1
+ 51 9801
+ 1 10141
+ 5 216
+ 51 8
= 10143 10144
spec 34 1 1433
spec 33 51 10146
spec 10145 9801 10147
+ 9801 51
+ 1 10149
+ 9805 51
+ 5 10151
= 10152 8
+ 9805 1
+ 1 9805
= 10154 10155
spec 15 9801 1433
spec 10156 51 10157
refl 10150
law 10159
subst 10153 10149 10141 10158 10160
+ 9806 1
+ 5 10154
= 10162 10163
spec 22 9801 8591
spec 10164 51 10165
subst 10140 10150 10142 10161 10166
subst 10140 10142 9803 10148 10167
s 9802
= 1 10139
+ 9802 0
s 10171
+ 9806 0
s 10173
= 10174 193
add0 9802
law 10176
refl 10172
law 10178
subst 10175 10171 9802 10177 10179
addS 9802 0
law 10181
subst 10140 10172 10169 10180 10182
refl 10138
law 10184
subst 10170 10138 10169 10183 10185
= 666 193
= 568 1
* 9452 1
* 8790 5
= 10190 1
+ 55 292
+ 758 9508
= 10193 1
+ 1 292
+ 5 9508
= 10196 8
spec 9704 1 9705
refl 10195
law 10199
subst 10197 292 9801 10198 10200
+ 1 9508
= 10193 10202
refl 10192
law 10204
subst 10203 55 1 9213 10205
subst 10194 10195 9802 10201 10206
* 8790 1
+ 55 9154
= 10208 10209
spec 8813 112 8814
spec 10210 1 10211
subst 10191 10192 9802 10207 10212
= 568 64
refl 227
law 10215
subst 10214 222 9452 9678 10216
subst 10188 10189 9802 10213 10217
refl 444
law 10219
subst 10187 227 9802 10218 10220
subst 10137 10169 10138 10186 10221
subst 10137 10138 9803 10168 10222
refl 446
law 10224
subst 10136 444 9803 10223 10225
subst 9800 10129 9804 10134 10226
subst 9800 9804 9732 10128 10227
refl 447
law 10229
subst 9799 446 9732 10228 10230
subst 9282 9733 9295 9798 10231
subst 9282 9295 451 9728 10232
gen 10233
gen 10234
gen 10235
gen 10236
mp 456 9277 10237
intro 10238
imp 423 8003
all 10240
imp 10241 89
all 10242
imp 10243 89
imp 204 10244
all 10245
spec 10245 1 1433
spec 92 1 1433
mp 92 10247 10248
intro 10249
imp 226 8003
all 10251
imp 10252 89
all 10253
imp 10254 89
imp 379 10255
imp 10245 10256
all 10257
= 7 0
imp 10259 89
all 10260
imp 10261 89
imp 10262 434
all 10263
imp 10264 89
all 10265
imp 10266 89
imp 97 10267
ind 10245
* 6 112
s 10270
* 10271 1
* 242 0
s 10273
= 10272 10274
imp 10275 89
all 10276
imp 10277 89
imp 10262 10278
all 10279
spec 10265 0 1433
spec 181 1 1433
imp 97 186
imp 6526 10283
= 665 17
imp 10285 89
all 10286
imp 10287 89
imp 108 6566
imp 10288 10289
all 10290
spec 125 193 1433
spec 10291 0 10292
spec 10284 1 10293
mp 10262 10294 1433
spec 97 1 1433
mp 97 10295 10296
mp 180 10282 10297
intro 10298
dne 10299
intro 10300
gen 10301
mp 10280 10281 10302
intro 10303
intro 10304
mp 10268 10269 10305
spec 7206 5 7207
mp 102 10307 7209
mp 379 10308 1433
mp 204 1433 10309
= 7 561
imp 10311 89
all 10312
imp 10313 89
* 6668 17
s 10315
= 8013 10316
imp 10317 89
all 10318
imp 10319 89
imp 10314 10320
all 10321
imp 10322 89
all 10323
imp 10324 89
* 384 5
= 10326 8224
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
all 10331
= 113 112
imp 10333 89
all 10334
imp 10335 89
* 514 5
= 10337 8235
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 7996 10344
imp 8163 10345
imp 6666 10346
imp 6659 10347
imp 6182 6716
imp 283 10349
all 10350
* 685 5
s 8260
= 10352 10353
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 379 10360
imp 6797 10361
imp 10351 10362
imp 6712 10363
all 10364
= 216 519
imp 10366 89
all 10367
imp 10368 89
= 59 690
imp 10370 89
all 10371
imp 10372 89
imp 363 10373
imp 283 10374
all 10375
* 718 5
* 4274 1
s 10378
= 10377 10379
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
imp 379 10386
imp 375 10387
imp 10376 10388
imp 10369 10389
all 10390
all 10391
spec 400 112 1433
spec 10392 17 10393
spec 10365 17 10394
spec 10348 5 10395
mp 359 10396 1433
mp 371 10397 1433
spec 92 17 1433
mp 10336 10398 10399
mp 740 10400 1433
= 7 563
imp 10402 89
all 10403
imp 10404 89
* 8353 17
s 10406
= 8385 10407
imp 10408 89
all 10409
imp 10410 89
imp 10405 10411
all 10412
imp 10413 89
all 10414
imp 10415 89
= 7 1082
imp 10417 89
all 10418
imp 10419 89
* 6953 1
* 6987 17
s 10422
= 10421 10423
imp 10424 89
all 10425
imp 10426 89
imp 10420 10427
all 10428
imp 10429 89
all 10430
imp 10431 89
* 127 10407
+ 10433 17
* 8353 10434
s 10435
= 8385 10436
imp 10437 89
all 10438
imp 10439 89
imp 10405 10440
all 10441
* 17 8224
+ 10443 1
spec 10430 10444 1433
* 718 1
= 10446 5
imp 10447 89
all 10448
imp 10449 89
s 8462
* 8062 10451
* 112 10451
+ 10453 5
* 6668 10454
s 10455
= 1 10436
* 8353 1
s 10458
* 127 10459
+ 10460 1
* 8353 10461
s 10462
* 8355 10459
= 10463 10464
* 6987 1
s 10466
* 5 10467
+ 10468 1
* 6987 10469
s 10470
* 6987 5
s 10472
* 10473 10467
= 10471 10474
all 10475
spec 411 6668 1433
spec 10476 112 10477
spec 10465 5 10478
refl 10456
law 10480
subst 10457 10456 10452 10479 10481
imp 2221 89
* 8355 10407
= 8385 10484
imp 10485 89
all 10486
imp 10487 89
* 6987 364
s 10489
= 10446 10490
imp 10491 89
all 10492
imp 10493 89
* 10490 5
= 10446 10495
imp 10496 89
all 10497
imp 10498 89
imp 10494 10499
= 8305 17
imp 10501 89
all 10502
imp 10503 89
= 8305 69
imp 10505 89
all 10506
imp 10507 89
imp 10504 10508
all 10509
* 193 512
s 10511
spec 303 10512 1433
spec 10510 8062 10513
spec 10500 10451 10514
= 7 364
imp 10516 89
all 10517
imp 10518 89
= 10421 10490
imp 10520 89
all 10521
imp 10522 89
imp 8382 10523
spec 10524 1 1433
spec 209 127 7948
spec 306 1 1433
spec 305 127 10527
mp 10405 10528 1433
mp 6028 10526 10529
mp 10483 10530 1433
mp 10519 10525 10531
mp 8389 10515 10532
mp 10488 1433 10533
intro 10534
* 6987 112
s 10536
* 10490 10537
= 10421 10538
imp 10539 89
all 10540
imp 10541 89
subst 1793 1 127 1433 1797
* 1082 690
s 10544
* 10545 1
= 10546 5
imp 10547 89
all 10548
imp 10549 89
* 10451 8062
= 1 10484
* 8355 1
* 1 8355
= 10553 10554
spec 66 8062 1433
spec 10555 10451 10556
refl 10452
law 10558
subst 10552 10452 10551 10557 10559
* 4225 1
= 10561 10407
imp 10562 89
all 10563
imp 10564 89
= 10546 10537
imp 10566 89
all 10567
imp 10568 89
* 10537 5
= 10546 10570
imp 10571 89
all 10572
imp 10573 89
imp 10569 10574
* 792 723
s 10576
* 10577 1
= 10578 17
imp 10579 89
all 10580
imp 10581 89
= 10578 69
imp 10583 89
all 10584
imp 10585 89
imp 10582 10586
all 10587
spec 303 4173 1433
spec 10588 10451 10589
spec 10575 8062 10590
* 4173 17
= 10592 10451
spec 10563 17 1433
mp 10593 10594 1433
intro 10595
mp 10565 10591 10596
subst 10550 10551 10452 10560 10597
subst 10542 127 1 10543 10598
mp 10488 1433 10599
intro 10600
mp 10483 10535 10601
intro 10602
dne 10603
subst 10450 10452 10456 10482 10604
intro 10605
gen 10606
mp 10442 10445 10607
intro 10608
mp 10432 1433 10609
intro 10610
gen 10611
mp 10329 1433 10612
intro 10613
dne 10614
mp 10416 1433 10615
intro 10616
gen 10617
mp 10332 10401 10618
intro 10619
dne 10620
mp 10325 1433 10621
intro 10622
gen 10623
mp 10243 10310 10624
intro 10625
dne 10626
intro 10627
intro 10628
gen 10629
mp 10258 10306 10630
mp 10246 10250 10631
intro 10632
intro 10633
gen 10634
gen 10635
mp 443 10239 10636
intro 10637
s 148
* 17 10639
+ 10640 5
* 112 10641
s 10642
= 10643 1
* 17 17
* 5 10645
* 1 10646
* 1 17
+ 10648 9307
+ 10647 10649
+ 51 10650
s 348
* 10652 10639
= 1 10653
= 10653 1
+ 51 9307
+ 51 10648
* 10656 10657
+ 51 9285
+ 51 9283
* 10659 10660
= 10661 1
+ 10647 9307
+ 10657 10663
* 5 9288
+ 10665 9285
+ 10660 10666
= 10667 1
+ 10648 10663
+ 51 10669
+ 9283 10666
+ 51 10671
= 10672 216
+ 10665 1
+ 9283 10674
+ 9283 1
+ 10665 10676
= 10675 10677
+ 9308 8
+ 9308 1
+ 5 10680
= 10679 10681
all 10682
spec 34 10648 1433
spec 10683 10647 10684
spec 10678 9307 10685
refl 10670
law 10687
subst 10673 10669 10650 10686 10688
+ 10660 1
+ 51 10676
= 10690 10691
+ 8809 1
= 10693 10144
all 10694
spec 23 51 1433
spec 10695 10648 10696
spec 10692 10663 10697
subst 10668 10670 10651 10689 10698
* 51 10657
* 9307 10657
+ 10700 10701
* 51 10660
* 9285 10660
+ 10703 10704
= 10705 1
+ 10657 10701
+ 10660 10704
= 10708 10690
= 10704 1
+ 9307 10647
+ 9285 1
+ 1 9285
= 10712 10713
spec 15 9307 1433
spec 10714 10647 10715
* 9307 10648
+ 9605 10717
* 9285 51
* 9285 9283
+ 10719 10720
= 10721 1
+ 9307 10717
+ 9285 10720
= 10724 10712
= 10720 1
* 1 10645
* 5 10727
* 5 9287
* 17 10729
= 10730 1
* 64 10645
spec 9614 10645 9615
* 59 10645
* 69 9287
* 1 9287
= 10735 10736
= 70 10648
spec 66 5 1433
spec 10738 1 10739
refl 10734
law 10741
subst 10737 59 64 10740 10742
= 1 10735
* 148 1
* 112 59
= 10745 10746
all 10747
spec 86 5 1433
spec 10748 1 10749
spec 84 10645 10750
subst 10744 10734 10728 10751 10742
subst 10731 10734 10732 10743 10752
subst 10731 10732 10647 10733 10753
* 17 10648
* 5 10755
* 112 9283
* 17 10757
= 10758 70
= 10757 1
* 10648 17
* 9283 1
* 5 292
= 10762 10763
spec 85 17 9151
spec 10764 17 10765
* 70 17
* 148 112
= 10768 9801
= 292 9801
spec 66 17 1433
spec 10770 1 10771
refl 10767
law 10773
subst 10769 70 10648 10772 10774
= 1 10768
spec 9544 1 9545
spec 10747 17 10777
subst 10776 10767 10755 10778 10774
subst 10760 10767 10761 10775 10779
subst 10760 10761 10727 10766 10780
refl 10756
law 10782
subst 10759 10755 10727 10781 10783
* 17 292
= 9632 10785
spec 10748 17 10749
spec 10786 10648 10787
subst 10726 10756 10728 10784 10788
subst 10726 10728 10647 10754 10789
refl 10723
law 10791
subst 10725 10717 10647 10790 10792
+ 1 10720
= 10721 10794
spec 53 9307 1433
refl 10718
law 10797
subst 10795 9605 9307 10796 10798
subst 10722 10723 10711 10793 10799
* 9285 216
+ 10719 9632
= 10801 10802
* 9310 8
* 9310 5
+ 10805 9538
= 10804 10806
all 10807
spec 74 9307 1433
spec 10808 51 10809
spec 10803 10648 10810
subst 10710 10718 10711 10800 10811
subst 10710 10711 10663 10716 10812
refl 10707
law 10814
subst 10709 10701 10663 10813 10815
+ 1 10704
= 10705 10817
= 10703 1
* 51 51
* 51 10648
+ 10820 10821
* 51 9283
+ 10820 10823
= 10824 1
+ 51 10821
+ 51 10823
= 10827 216
spec 56 10648 1433
refl 10826
law 10830
subst 10828 10821 10648 10829 10831
+ 1 10823
= 10824 10833
spec 56 51 1433
refl 10822
law 10836
subst 10834 10820 51 10835 10837
subst 10825 10826 10657 10832 10838
* 51 216
+ 10820 55
= 10840 10841
spec 10113 51 10114
spec 10842 10648 10843
subst 10819 10822 10657 10839 10844
refl 10702
law 10846
subst 10818 10700 10657 10845 10847
subst 10706 10707 10664 10816 10848
* 10659 1
+ 55 9632
= 10850 10851
spec 8813 9307 8814
spec 10852 10657 10853
subst 10662 10702 10664 10849 10854
subst 10662 10664 10651 10699 10855
* 10656 402
* 10659 10639
= 10858 10850
= 10639 1
+ 10648 51
+ 1 9283
= 10676 10862
spec 15 10648 1433
spec 10863 51 10864
s 10648
+ 9283 51
= 1 10867
= 10867 1
+ 10648 0
s 10870
+ 9283 0
s 10872
= 10873 193
add0 10648
law 10875
refl 10871
law 10877
subst 10874 10870 10648 10876 10878
addS 10648 0
law 10880
subst 10869 10871 10866 10879 10881
refl 10861
law 10883
subst 10868 10861 10866 10882 10884
= 10639 193
refl 402
law 10887
subst 10886 70 10648 10772 10888
subst 10860 10866 10861 10885 10889
subst 10860 10861 10657 10865 10890
refl 10857
law 10892
subst 10859 402 10657 10891 10893
* 1 10639
= 10653 10895
= 10652 1
+ 9307 51
spec 10714 51 10715
s 9307
+ 9285 51
= 1 10901
= 10901 1
+ 9307 0
s 10904
+ 9285 0
s 10906
= 10907 193
add0 9307
law 10909
refl 10905
law 10911
subst 10908 10904 9307 10910 10912
addS 9307 0
law 10914
subst 10903 10905 10900 10913 10915
refl 10898
law 10917
subst 10902 10898 10900 10916 10918
= 10652 193
spec 10770 5 10771
refl 407
law 10922
subst 10920 69 9307 10921 10923
subst 10897 10900 10898 10919 10924
subst 10897 10898 10656 10899 10925
refl 408
law 10927
subst 10896 407 10656 10926 10928
subst 10655 10857 10658 10894 10929
subst 10655 10658 10651 10856 10930
subst 10654 408 10651 10931 10928
+ 10650 51
+ 9283 9285
+ 10665 10934
+ 10935 51
= 10936 1
+ 51 10649
+ 10647 10938
+ 10665 216
+ 51 10674
= 10940 10941
* 17 9313
+ 10943 8
+ 10943 1
+ 5 10945
= 10944 10946
all 10947
spec 34 10647 1433
spec 10948 51 10949
spec 10942 10649 10950
+ 10649 51
+ 10647 10952
+ 10934 51
+ 10665 10954
= 10955 10674
= 10954 1
+ 10648 10656
+ 9283 216
= 10959 10691
spec 10683 51 10684
spec 10960 9307 10961
+ 10648 10898
+ 9283 10901
= 10964 10676
refl 10963
law 10966
subst 10965 10898 10656 10899 10967
+ 10934 1
+ 9283 10712
= 10969 10970
+ 9308 5
+ 10972 1
= 10973 10679
all 10974
spec 23 10648 1433
spec 10975 9307 10976
spec 10971 51 10977
subst 10957 10963 10958 10968 10978
subst 10957 10958 10938 10962 10979
refl 10953
law 10981
subst 10956 10952 10938 10980 10982
+ 10935 1
+ 10665 10969
= 10984 10985
+ 10943 5
+ 10987 1
= 10988 10944
all 10989
spec 23 10647 1433
spec 10990 10649 10991
spec 10986 51 10992
subst 10937 10953 10939 10983 10993
subst 10937 10939 10651 10951 10994
s 10650
= 1 10936
+ 10650 0
s 10998
+ 10935 0
s 11000
= 11001 193
add0 10650
law 11003
refl 10999
law 11005
subst 11002 10998 10650 11004 11006
addS 10650 0
law 11008
subst 10937 10999 10996 11007 11009
refl 10933
law 11011
subst 10997 10933 10996 11010 11012
= 10643 193
= 10642 1
* 1 9307
+ 11016 5
+ 1 11017
* 17 11018
* 5 9285
+ 11020 17
+ 5 11021
* 112 11022
= 11023 1
* 17 11017
+ 70 11025
* 112 11021
+ 148 11027
= 11028 1
+ 10648 11025
+ 9283 11027
= 11031 10676
= 11027 1
* 17 11016
+ 11034 69
* 112 11020
+ 11036 348
= 11037 1
+ 10647 69
+ 10665 348
= 11040 10674
refl 11039
law 11042
subst 11041 69 9307 10921 11043
+ 1 348
= 11037 11045
= 11036 1
* 17 9307
* 1 11048
* 5 10001
= 11050 59
= 10001 1
* 9307 17
spec 10786 17 10787
* 69 17
= 10007 9801
refl 11055
law 11057
subst 11056 69 9307 10921 11058
= 1 10007
* 348 1
* 112 70
= 11061 11062
spec 9544 5 9545
spec 11063 17 11064
subst 11060 11055 11048 11065 11058
subst 11052 11055 11053 11059 11066
subst 11052 11053 10646 11054 11067
refl 11049
law 11069
subst 11051 11048 10646 11068 11070
* 10648 9307
spec 10764 9307 10765
* 70 9307
* 148 9285
= 11075 9286
refl 11074
law 11077
subst 11076 70 10648 10772 11078
= 1 11075
spec 10747 9307 10777
subst 11080 11074 11034 11081 11078
subst 11047 11074 11072 11079 11082
subst 11047 11072 11049 11073 11083
subst 11047 11049 10647 11071 11084
refl 11035
law 11086
subst 11046 11034 10647 11085 11087
subst 11038 11039 10663 11044 11088
+ 11020 1
* 112 11090
+ 11036 292
= 11091 11092
spec 9511 11016 9512
spec 11093 5 11094
subst 11033 11035 10663 11089 11095
refl 11030
law 11097
subst 11032 11025 10663 11096 11098
+ 1 11027
= 11028 11100
refl 11026
law 11102
subst 11101 70 10648 10772 11103
subst 11029 11030 10669 11099 11104
spec 9511 1 9512
spec 8657 11017 11106
subst 11024 11026 10669 11105 11107
subst 11024 10669 10650 10686 11108
= 10642 292
= 10641 1
+ 11017 1
+ 11021 5
= 11113 1
+ 11016 13
+ 11020 8
+ 5 11090
= 11116 11117
* 17 9310
+ 11119 8
+ 11119 1
+ 5 11121
= 11120 11122
all 11123
spec 34 11016 1433
spec 11124 1 11125
spec 11118 5 11126
+ 11016 8
+ 11020 18
= 11129 11090
refl 11128
law 11131
subst 11130 8 13 8858 11132
+ 11021 1
+ 11020 25
= 11134 11135
+ 11119 5
+ 11137 1
= 11138 11120
all 11139
spec 23 11016 1433
spec 11140 5 11141
spec 11136 1 11142
subst 11114 11128 11115 11133 11143
subst 11114 11115 11018 11127 11144
= 10641 13
= 10640 1
* 5 10657
* 17 10660
= 11149 1
+ 5 11016
spec 7974 11016 7975
* 5 10648
+ 8641 11153
* 17 9283
+ 8644 11155
= 11156 1
+ 5 11153
+ 17 11155
= 11159 25
= 11155 1
* 64 17
spec 9614 17 9615
* 59 17
* 69 112
= 11165 9801
refl 11164
law 11167
subst 11166 59 64 10740 11168
= 1 11165
spec 84 17 10750
subst 11170 11164 11153 11171 11168
subst 11161 11164 11162 11169 11172
subst 11161 11162 11016 11163 11173
refl 11158
law 11175
subst 11160 11153 11016 11174 11176
+ 1 11155
= 11156 11178
refl 11154
law 11180
subst 11179 8641 5 8667 11181
subst 11157 11158 11151 11177 11182
spec 8674 10648 8675
subst 11150 11154 11151 11183 11184
subst 11150 11151 11017 11152 11185
= 10640 70
refl 403
law 11188
subst 11187 402 10657 10891 11189
subst 11147 11148 11017 11186 11190
refl 404
law 11192
subst 11146 403 11017 11191 11193
subst 11111 11112 11018 11145 11194
refl 405
law 11196
subst 11110 404 11018 11195 11197
subst 11015 11019 10650 11109 11198
refl 406
law 11200
subst 11014 405 10650 11199 11201
subst 10644 10996 10933 11013 11202
subst 10644 10933 10651 10995 11203
subst 10644 10651 408 10932 11204
gen 11205
gen 11206
gen 11207
mp 412 10638 11208
intro 11209
* 2878 5
* 4173 1
s 11212
= 11211 11213
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
= 58 364
imp 11221 89
all 11222
spec 6665 193 1433
spec 220 1 1433
mp 220 11224 11225
= 113 127
imp 11227 89
all 11228
imp 11229 89
imp 635 186
imp 6488 11231
spec 10291 17 10292
spec 11232 112 11233
+ 193 5
= 11235 17
spec 421 5 1433
+ 6 17
= 11238 1
+ 51 13
+ 168 5
= 1 11241
= 11241 1
+ 51 17
+ 11244 5
= 11245 1
+ 51 18
= 11247 216
refl 10144
law 11249
subst 11248 8 13 8858 11250
+ 11244 1
+ 51 25
= 11252 11253
spec 10695 5 10696
spec 11254 1 11255
subst 11246 10144 11240 11251 11256
= 11241 13
= 168 1
+ 5 51
spec 7974 51 7975
+ 17 51
= 1 11262
= 11262 1
+ 5 0
s 11265
+ 17 0
s 11267
= 11268 193
add0 5
law 11270
refl 11266
law 11272
subst 11269 11265 5 11271 11273
addS 5 0
law 11275
subst 11264 11266 6 11274 11276
refl 11260
law 11278
subst 11263 11260 6 11277 11279
subst 11259 11260 8809 11261 11280
refl 7
law 11282
subst 11258 6 8809 11281 11283
subst 11243 10693 11240 11257 11284
subst 11242 7 11240 11285 11283
+ 216 5
spec 10695 1 10696
spec 10694 5 11288
= 11238 42
= 6 1
+ 1 51
spec 15 1 1433
spec 14 51 11293
= 1 11260
= 11260 1
+ 1 0
s 11297
= 11266 193
add0 1
law 11300
refl 11298
law 11302
subst 11299 11297 1 11301 11303
addS 1 0
law 11305
subst 11296 11298 193 11304 11306
refl 11292
law 11308
subst 11295 11292 193 11307 11309
subst 11291 11292 216 11294 11310
refl 11235
law 11312
subst 11290 193 216 11311 11313
subst 11239 11287 11240 11289 11314
subst 11239 11240 7 11286 11315
subst 11239 7 17 1433 11316
mp 11236 11237 11317
intro 11318
mp 423 11234 11319
mp 11230 11320 1433
mp 7996 11226 11321
* 2961 5
s 10561
= 11323 11324
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
* 2878 1
* 2877 2877
* 2877 11333
s 11334
= 11332 11335
imp 11336 89
all 11337
= 216 2877
imp 11339 89
all 11340
imp 11341 89
spec 346 380 1433
= 216 568
imp 11344 89
all 11345
imp 11346 89
imp 283 11347
imp 8171 11348
spec 290 168 1433
spec 11349 364 11350
mp 8167 11351 8202
mp 6712 11352 1433
mp 11342 11343 11353
* 3016 5
s 10546
= 11355 11356
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
* 561 17
* 561 2960
* 11364 11365
+ 11366 5
* 2961 11367
= 11368 11324
imp 11369 89
all 11370
imp 11371 89
* 222 5
* 222 2877
* 11373 11374
+ 11375 1
spec 11361 11376 1433
* 2878 11376
* 4173 11375
s 11379
= 11378 11380
spec 11370 11375 1433
= 11368 1
* 2878 11375
+ 11384 11332
* 2961 11366
+ 11386 11323
= 11387 1
+ 11384 11335
* 2960 2960
* 2960 11390
s 11391
+ 11386 11392
= 11393 1
* 513 11375
s 11395
+ 11384 11396
* 4773 11366
s 11398
+ 11386 11399
= 11400 1
+ 2878 513
* 11402 11375
s 11403
+ 2961 4773
* 11405 11366
s 11406
* 1 11366
s 11408
= 11407 11409
= 1 4225
= 4225 1
+ 222 168
* 11413 512
s 11414
+ 561 222
* 11416 519
s 11417
= 11418 1
+ 2877 513
s 11420
= 1 11405
+ 2961 1
+ 2960 1
s 11424
= 11423 11425
spec 11 2877 1433
spec 11426 513 11427
refl 11402
law 11429
subst 11422 11402 11421 11428 11430
= 11418 193
* 11416 1
+ 571 227
= 11433 11434
+ 563 5
* 11436 1
+ 7419 59
= 11437 11438
all 11439
spec 80 222 1433
spec 11440 168 11441
spec 11435 512 11442
refl 11415
law 11444
subst 11432 11414 11420 11443 11445
subst 11419 11421 11402 11431 11446
* 1 519
s 11448
= 4225 11449
+ 222 17
s 11451
= 1 11416
addS 222 17
law 11454
refl 11413
law 11456
subst 11453 11413 11452 11455 11457
= 563 193
+ 561 112
= 1 11460
refl 11451
law 11462
subst 11461 11451 127 1433 11463
refl 561
law 11465
subst 11459 127 11451 11464 11466
subst 8821 11452 11413 11458 11467
refl 4173
law 11469
subst 11450 561 11413 11468 11470
subst 11412 11415 11402 11447 11471
subst 11411 4173 11402 11472 11470
refl 11404
law 11474
subst 11410 11402 4173 11473 11475
+ 11384 11395
s 11477
+ 11386 11398
s 11479
= 11480 193
= 1 11406
* 11405 1
* 2961 1
* 4773 1
+ 11484 11485
= 11483 11486
+ 3016 5
* 11488 1
* 3016 1
+ 11490 59
= 11489 11491
all 11492
spec 80 2878 1433
spec 11493 513 11494
spec 11487 11375 11495
refl 11403
law 11497
subst 11482 11403 11477 11496 11498
refl 11478
law 11500
subst 11481 11477 11403 11499 11501
addS 11384 11395
law 11503
subst 11401 11478 11404 11502 11504
subst 11401 11404 11380 11476 11505
+ 11386 193
= 11393 11507
= 1 11398
= 11398 1
* 168 11373
* 512 11374
* 11511 11512
* 519 11365
* 1 11514
= 11515 11391
* 222 11364
= 1 11517
= 11517 1
* 168 5
* 222 11520
* 222 17
* 561 11522
= 11523 571
refl 11521
law 11525
subst 11524 11520 512 1433 11526
+ 11020 9283
+ 9307 11528
+ 5 11529
= 1 11523
= 11523 1
+ 5 9307
* 9452 11533
* 8790 9290
= 11535 1
+ 11533 11528
+ 9290 1
+ 17 10712
= 11538 11539
spec 8548 9307 8549
spec 11540 11528 11541
* 51 11533
* 112 11533
+ 11543 11544
* 51 9290
* 127 9290
+ 11546 11547
= 11548 1
+ 11533 11544
+ 9290 11547
= 11551 11538
= 11547 1
+ 9283 11020
+ 1 9308
= 10680 11555
spec 15 9283 1433
spec 11556 11020 11557
* 112 9307
+ 148 11559
* 127 9285
+ 146 11561
= 11562 1
+ 9283 11559
+ 9308 11561
= 11565 10680
= 11561 1
* 5 348
* 17 9278
= 11569 70
refl 11568
law 11571
subst 11570 348 9285 9706 11572
* 9283 17
* 9308 1
* 17 9154
= 11575 11576
spec 10748 112 10749
spec 11577 17 11578
* 148 17
* 146 112
= 11581 9801
refl 11580
law 11583
subst 11582 148 9283 10042 11584
= 1 11581
* 146 1
* 127 70
= 11587 11588
spec 10017 5 10018
spec 11589 17 11590
subst 11586 11580 11559 11591 11584
subst 11567 11580 11574 11585 11592
subst 11567 11574 11568 11579 11593
subst 11567 11568 11020 11573 11594
refl 11564
law 11596
subst 11566 11559 11020 11595 11597
+ 1 11561
= 11562 11599
refl 11560
law 11601
subst 11600 148 9283 10042 11602
subst 11563 11564 11554 11598 11603
* 127 25
+ 146 9154
= 11605 11606
* 364 8
+ 9156 8806
= 11608 11609
all 11610
spec 74 112 1433
spec 11611 5 11612
spec 11607 9307 11613
subst 11553 11560 11554 11604 11614
subst 11553 11554 11528 11558 11615
refl 11550
law 11617
subst 11552 11544 11528 11616 11618
+ 1 11547
= 11548 11620
= 11546 1
* 51 9307
+ 758 11623
+ 3791 10088
= 11625 1
+ 5 11623
+ 17 10088
= 11628 25
spec 56 9307 1433
refl 11627
law 11631
subst 11629 11623 9307 11630 11632
+ 1 10088
= 11625 11634
refl 11624
law 11636
subst 11635 758 5 10102 11637
subst 11626 11627 11533 11633 11638
spec 10109 9307 10115
subst 11622 11624 11533 11639 11640
refl 11545
law 11642
subst 11621 11543 11533 11641 11643
subst 11549 11550 11537 11619 11644
spec 10210 11533 10211
subst 11536 11545 11537 11645 11646
subst 11536 11537 11530 11542 11647
* 9452 11520
* 8790 11522
= 11650 10208
= 11522 1
* 11244 5
* 9452 17
= 11654 1
+ 758 69
+ 3791 348
= 11657 1
+ 5 69
+ 17 348
= 11660 25
refl 11659
law 11662
subst 11661 69 9307 10921 11663
= 11657 11045
refl 11656
law 11666
subst 11665 758 5 10102 11667
subst 11658 11659 11533 11664 11668
= 10189 10192
spec 8813 17 8814
spec 11670 5 11671
subst 11655 11656 11533 11669 11672
= 11522 10648
= 222 1
spec 6298 51 6299
= 1 9660
= 9660 1
= 9665 193
add0 17
law 11680
refl 11268
law 11682
subst 11679 11267 17 11681 11683
addS 17 0
law 11685
subst 11678 11268 168 11684 11686
refl 11262
law 11688
subst 11677 11262 168 11687 11689
subst 11675 11262 11244 11676 11690
refl 11520
law 11692
subst 11674 168 11244 11691 11693
subst 11652 11653 11533 11673 11694
refl 11649
law 11696
subst 11651 11520 11533 11695 11697
* 1 11522
= 11523 11699
subst 11700 222 9452 9678 11526
subst 11532 11649 11534 11698 11701
subst 11532 11534 11530 11648 11702
subst 11531 11521 11530 11703 11526
+ 5 9283
* 11244 11705
+ 17 9308
* 9452 11707
= 11708 1
+ 9307 11020
+ 11705 11710
+ 9285 11119
+ 11707 11712
= 11713 1
+ 9283 11710
+ 5 11715
+ 9308 11712
+ 17 11717
= 11718 25
= 11717 1
+ 9307 11554
+ 9308 11119
+ 9285 11722
= 11723 10712
refl 11721
law 11725
subst 11724 11554 11528 11558 11726
+ 9308 10712
+ 9285 10680
= 11728 11729
+ 9423 8
+ 9423 1
+ 5 11732
= 11731 11733
all 11734
spec 34 9283 1433
spec 11735 9307 11736
spec 11730 11020 11737
subst 11720 11721 11529 11727 11738
refl 11716
law 11740
subst 11719 11715 11529 11739 11741
+ 11707 1
+ 17 10680
= 11743 11744
spec 8548 9283 8549
spec 11745 11710 11746
subst 11714 11716 11530 11742 11747
* 51 11705
* 17 11705
+ 11749 11750
* 51 11707
* 112 11707
+ 11752 11753
= 11754 1
+ 11705 11750
+ 11707 11753
= 11757 11743
= 11753 1
+ 69 11155
* 112 9308
+ 348 11761
= 11762 1
+ 9307 11155
+ 9285 11761
= 11765 10712
= 11761 1
* 9307 112
spec 10786 112 10787
* 348 127
= 11770 9146
refl 11165
law 11772
subst 11771 69 9307 10921 11773
= 1 11770
spec 11063 112 11064
subst 11775 11165 11155 11776 11773
subst 11767 11165 11768 11774 11777
subst 11767 11768 11020 11769 11778
refl 11764
law 11780
subst 11766 11155 11020 11779 11781
+ 1 11761
= 11762 11783
refl 11760
law 11785
subst 11784 69 9307 10921 11786
subst 11763 11764 11710 11782 11787
* 112 25
+ 348 292
= 11789 11790
spec 9511 5 9512
spec 11791 9283 11792
subst 11759 11760 11710 11788 11793
refl 11756
law 11795
subst 11758 11750 11710 11794 11796
+ 1 11753
= 11754 11798
= 11752 1
+ 758 10823
* 51 9308
+ 3791 11802
= 11803 1
+ 5 10823
+ 17 11802
= 11806 25
spec 56 9283 1433
refl 11805
law 11809
subst 11807 10823 9283 11808 11810
+ 1 11802
= 11803 11812
refl 11801
law 11814
subst 11813 758 5 10102 11815
subst 11804 11805 11705 11811 11816
spec 10109 9283 10115
subst 11800 11801 11705 11817 11818
refl 11751
law 11820
subst 11799 11749 11705 11819 11821
subst 11755 11756 11711 11797 11822
spec 11670 11705 11671
subst 11709 11751 11711 11823 11824
subst 11709 11711 11530 11748 11825
* 11244 11373
* 9452 11364
= 11828 10189
= 11364 1
* 9452 5
* 8790 17
= 11832 1
+ 758 148
+ 3791 146
= 11835 1
+ 5 148
+ 17 146
= 11838 25
refl 11837
law 11840
subst 11839 148 9283 10042 11841
+ 1 146
= 11835 11843
refl 11834
law 11845
subst 11844 758 5 10102 11846
subst 11836 11837 11705 11842 11847
spec 10210 5 10211
subst 11833 11834 11705 11848 11849
= 11364 10648
refl 11373
law 11852
subst 11851 222 9452 9678 11853
subst 11830 11831 11705 11850 11854
refl 11827
law 11856
subst 11829 11373 11705 11855 11857
* 1 11364
= 11517 11859
refl 11511
law 11861
subst 11860 168 11244 11691 11862
subst 11519 11827 11706 11858 11863
subst 11519 11706 11530 11826 11864
subst 11519 11530 11521 11704 11865
subst 11519 11521 2877 11527 11866
subst 11518 11511 2877 11867 11862
* 2960 1
= 11869 11391
= 1 11514
= 11514 1
* 512 222
* 11873 2877
* 519 561
* 11875 2960
* 1 2960
= 11876 11877
* 519 1
= 11879 11448
spec 66 512 1433
spec 11880 222 11881
refl 11874
law 11883
subst 11878 11873 2877 11882 11884
= 1 11876
* 11875 1
* 519 571
= 11887 11888
* 690 5
* 11890 1
* 690 59
= 11891 11892
all 11893
spec 86 512 1433
spec 11894 222 11895
spec 11889 2877 11896
subst 11886 11874 11512 11897 11884
subst 11872 11874 11333 11885 11898
refl 11512
law 11900
subst 11871 11512 11333 11899 11901
refl 11334
law 11903
subst 11870 11333 11512 11902 11904
subst 11516 2877 11511 11868 11905
* 11364 1
* 4773 11907
* 11517 11879
= 11908 11909
* 4792 59
* 690 1
* 568 11912
= 11911 11913
all 11914
* 2656 59
* 875 70
= 11916 11917
all 11918
all 11919
spec 354 168 1433
spec 11920 512 11921
spec 11915 11373 11922
spec 11910 11374 11923
subst 11510 11513 11334 11906 11924
refl 11395
law 11926
subst 11509 11395 11334 11925 11927
refl 11389
law 11929
subst 11508 11334 11395 11928 11930
subst 11394 11397 11380 11506 11931
+ 11386 1
= 11387 11933
refl 11385
law 11935
subst 11934 11332 11335 1433 11936
subst 11388 11389 11380 11932 11937
+ 11366 1
* 2961 11939
+ 11386 11484
= 11940 11941
* 3016 8
+ 11355 11490
= 11943 11944
all 11945
spec 74 2878 1433
spec 11946 11375 11947
spec 11942 1 11948
subst 11383 11385 11380 11938 11949
mp 11381 11382 11950
intro 11951
mp 11372 11377 11952
intro 11953
mp 11363 1433 11954
intro 11955
gen 11956
mp 11338 11354 11957
intro 11958
dne 11959
mp 11331 1433 11960
intro 11961
gen 11962
mp 11223 11322 11963
intro 11964
dne 11965
mp 11220 1433 11966
intro 11967
gen 11968
mp 378 1433 11969
intro 11970
dne 11971
intro 11972
intro 11973
intro 11974
intro 11975
gen 11976
gen 11977
gen 11978
gen 11979
mp 401 11210 11980
intro 11981
* 9278 69
= 11983 1
* 112 83
* 112 69
* 127 11986
= 11987 1
* 112 9613
* 146 148
= 1 11990
spec 11589 70 11590
refl 350
law 11993
subst 11991 350 11989 11992 11994
= 11987 9154
= 11986 1
* 17 148
= 1 11998
= 11998 1
= 11998 70
refl 9613
law 12002
subst 12001 70 10648 10772 12003
subst 12000 11153 11016 11174 12004
subst 11999 9613 11016 12005 12003
* 17 64
= 11559 1
* 1 69
= 11568 59
refl 12009
law 12011
subst 12010 69 9307 10921 12012
* 10648 5
spec 10764 5 10765
* 70 5
= 11580 10648
refl 12016
law 12018
subst 12017 70 10648 10772 12019
= 1 11580
spec 10747 5 10777
subst 12021 12016 12007 12022 12019
subst 12008 12016 12014 12020 12023
subst 12008 12014 12009 12015 12024
subst 12008 12009 11016 12013 12025
= 11986 292
refl 83
law 12028
subst 12027 59 64 10740 12029
subst 11997 12007 11016 12026 12030
subst 11997 11016 9613 12006 12031
refl 11985
law 12033
subst 11996 83 9613 12032 12034
subst 11988 11989 350 11995 12035
spec 10016 59 10019
subst 11984 11985 350 12036 12037
gen 12038
gen 12039
gen 12040
gen 12041
mp 355 11982 12042
intro 12043
spec 337 1 1433
mp 283 12045 1433
* 168 1
* 17 10645
s 12048
= 12047 12049
imp 12050 89
all 12051
imp 12052 89
s 59
* 6 12054
= 12055 341
spec 12051 12054 1433
s 64
* 193 12058
* 1 1
* 1 12060
s 12061
= 12059 12062
subst 6967 5 193 1433 6969
* 6 5
s 12065
* 5268 12066
= 12067 1
+ 12060 12061
+ 12060 12069
+ 12060 12070
+ 1 12071
+ 1 12072
+ 1 12073
+ 51 12074
+ 51 12075
* 193 193
* 193 12077
s 12078
* 6 6
* 6 12080
s 12081
= 1 12082
= 12082 1
+ 12075 51
+ 339 340
+ 339 12086
+ 339 12087
+ 5 12088
+ 5 12089
+ 5 12090
+ 51 12091
+ 12092 51
= 12093 1
+ 12074 51
+ 51 12095
+ 12091 51
+ 51 12097
= 12098 216
= 12097 1
+ 51 12073
+ 1 12101
spec 10145 12073 10147
+ 12073 51
+ 1 12104
+ 12090 51
+ 5 12106
= 12107 8
= 12106 1
+ 51 12072
+ 1 12110
spec 10145 12072 10147
+ 12072 51
+ 1 12113
+ 12089 51
+ 5 12115
= 12116 8
= 12115 1
+ 51 12071
+ 1 12119
spec 10145 12071 10147
+ 12071 51
+ 1 12122
+ 12088 51
+ 5 12124
= 12125 8
= 12124 1
+ 51 12070
+ 12060 12128
+ 339 216
+ 339 1
+ 51 12131
= 12130 12132
+ 10645 8
+ 10645 1
+ 5 12135
= 12134 12136
all 12137
spec 34 12060 1433
spec 12138 51 12139
spec 12133 12070 12140
+ 12070 51
+ 12060 12142
+ 12087 51
+ 339 12144
= 12145 12131
= 12144 1
+ 51 12069
+ 12060 12148
spec 12133 12069 12140
+ 12069 51
+ 12060 12151
+ 12086 51
+ 339 12153
= 12154 12131
= 12153 1
+ 51 12061
+ 12060 12157
spec 12133 12061 12140
+ 12061 51
+ 12060 12160
+ 340 51
+ 339 12162
= 12163 12131
+ 340 1
+ 1 340
= 12165 12166
spec 15 12061 1433
spec 12167 51 12168
refl 12161
law 12170
subst 12164 12160 12157 12169 12171
+ 12086 1
+ 339 12165
= 12173 12174
+ 10645 5
+ 12176 1
= 12177 12134
all 12178
spec 23 12060 1433
spec 12179 12061 12180
spec 12175 51 12181
subst 12156 12161 12158 12172 12182
subst 12156 12158 12148 12159 12183
refl 12152
law 12185
subst 12155 12151 12148 12184 12186
+ 12087 1
+ 339 12173
= 12188 12189
spec 12179 12069 12180
spec 12190 51 12191
subst 12147 12152 12149 12187 12192
subst 12147 12149 12128 12150 12193
refl 12143
law 12195
subst 12146 12142 12128 12194 12196
+ 12088 1
+ 339 12188
= 12198 12199
spec 12179 12070 12180
spec 12200 51 12201
subst 12127 12143 12129 12197 12202
subst 12127 12129 12119 12141 12203
refl 12123
law 12205
subst 12126 12122 12119 12204 12206
+ 12089 1
+ 5 12198
= 12208 12209
spec 22 12071 8591
spec 12210 51 12211
subst 12118 12123 12120 12207 12212
subst 12118 12120 12110 12121 12213
refl 12114
law 12215
subst 12117 12113 12110 12214 12216
+ 12090 1
+ 5 12208
= 12218 12219
spec 22 12072 8591
spec 12220 51 12221
subst 12109 12114 12111 12217 12222
subst 12109 12111 12101 12112 12223
refl 12105
law 12225
subst 12108 12104 12101 12224 12226
+ 12091 1
+ 5 12218
= 12228 12229
spec 22 12073 8591
spec 12230 51 12231
subst 12100 12105 12102 12227 12232
subst 12100 12102 12075 12103 12233
refl 12096
law 12235
subst 12099 12095 12075 12234 12236
+ 12092 1
+ 51 12228
= 12238 12239
spec 10695 12074 10696
spec 12240 51 12241
subst 12094 12096 12076 12237 12242
s 12075
= 1 12093
+ 12075 0
s 12246
+ 12092 0
s 12248
= 12249 193
add0 12075
law 12251
refl 12247
law 12253
subst 12250 12246 12075 12252 12254
addS 12075 0
law 12256
subst 12094 12247 12244 12255 12257
refl 12085
law 12259
subst 12245 12085 12244 12258 12260
= 12082 193
= 12081 1
+ 1 12060
+ 1 12264
+ 51 12265
* 216 12266
+ 5 339
+ 5 12268
+ 51 12269
* 8809 12270
= 12271 1
+ 1 12070
+ 12266 12273
+ 5 12087
+ 12270 12275
= 12276 1
+ 12265 12273
+ 51 12278
+ 12269 12275
+ 51 12280
= 12281 216
= 12280 1
+ 12264 12273
+ 1 12284
+ 12268 12275
+ 5 12286
= 12287 8
= 12286 1
+ 12060 12273
+ 1 12290
+ 339 12275
+ 5 12292
= 12293 8
+ 339 8
+ 5 12131
= 12295 12296
spec 12138 1 12139
spec 12297 12070 12298
refl 12291
law 12300
subst 12294 12290 12072 12299 12301
+ 12268 1
= 12303 12296
spec 22 12060 8591
spec 12304 12273 12305
subst 12289 12291 12073 12302 12306
refl 12285
law 12308
subst 12288 12284 12073 12307 12309
+ 12269 1
+ 5 12303
= 12311 12312
spec 22 12264 8591
spec 12313 12273 12314
subst 12283 12285 12074 12310 12315
refl 12279
law 12317
subst 12282 12278 12074 12316 12318
+ 12270 1
+ 51 12311
= 12320 12321
spec 10695 12265 10696
spec 12322 12273 12323
subst 12277 12279 12075 12319 12324
* 51 12266
* 1 12266
+ 12326 12327
* 51 12270
* 5 12270
+ 12329 12330
= 12331 1
+ 12266 12327
+ 12270 12330
= 12334 12320
= 12330 1
* 1 12265
+ 52 12337
* 5 12269
+ 8641 12339
= 12340 1
+ 1 12337
+ 5 12339
= 12343 8
= 12339 1
* 1 12264
+ 12060 12346
* 5 12268
+ 339 12348
= 12349 12131
* 5 8
+ 339 59
= 12351 12352
spec 73 1 8695
spec 12353 12060 12354
refl 12347
law 12356
subst 12350 12346 12069 12355 12357
spec 12353 12264 12354
subst 12345 12347 12070 12358 12359
refl 12342
law 12361
subst 12344 12337 12070 12360 12362
+ 1 12339
= 12340 12364
refl 12338
law 12366
subst 12365 52 1 8703 12367
subst 12341 12342 12273 12363 12368
spec 8710 12265 8711
subst 12336 12338 12273 12369 12370
refl 12333
law 12372
subst 12335 12327 12273 12371 12373
+ 1 12330
= 12331 12375
= 12329 1
* 51 12265
+ 10820 12378
* 51 12269
+ 10820 12380
= 12381 1
+ 51 12378
+ 51 12380
= 12384 216
= 12380 1
* 51 12264
+ 55 12387
* 51 12268
+ 758 12389
= 12390 1
+ 1 12387
+ 5 12389
= 12393 8
= 12389 1
* 51 12060
+ 55 12396
* 51 339
+ 758 12398
= 12399 1
+ 1 12396
+ 5 12398
= 12402 8
spec 56 12060 1433
refl 12401
law 12405
subst 12403 12396 12060 12404 12406
+ 1 12398
= 12399 12408
refl 12397
law 12410
subst 12409 55 1 9213 12411
subst 12400 12401 12264 12407 12412
spec 10113 1 10114
spec 10112 12060 12414
subst 12395 12397 12264 12413 12415
refl 12392
law 12417
subst 12394 12387 12264 12416 12418
+ 1 12389
= 12390 12420
refl 12388
law 12422
subst 12421 55 1 9213 12423
subst 12391 12392 12265 12419 12424
spec 10112 12264 12414
subst 12386 12388 12265 12425 12426
refl 12383
law 12428
subst 12385 12378 12265 12427 12429
+ 1 12380
= 12381 12431
refl 12379
law 12433
subst 12432 10820 51 10835 12434
subst 12382 12383 12266 12430 12435
spec 10842 12265 10843
subst 12377 12379 12266 12436 12437
refl 12328
law 12439
subst 12376 12326 12266 12438 12440
subst 12332 12333 12274 12374 12441
spec 8813 1 8814
spec 8812 12266 12443
subst 12272 12328 12274 12442 12444
subst 12272 12274 12075 12325 12445
* 216 12077
* 8809 12080
= 12448 8810
= 12080 1
* 216 216
* 8809 8809
= 12452 1
+ 216 12264
spec 10694 12264 11288
* 1 216
+ 10840 12456
* 51 8809
* 5 8809
+ 12458 12459
= 12460 1
+ 216 12456
+ 8809 12459
= 12463 10693
= 12459 1
+ 52 12060
+ 8641 339
+ 1 339
= 12467 12468
refl 12466
law 12470
subst 12469 52 1 8703 12471
spec 8710 1 8711
subst 12465 12466 12264 12472 12473
refl 12462
law 12475
subst 12464 12456 12264 12474 12476
+ 1 12459
= 12460 12478
= 12458 1
+ 10820 758
= 12481 1
+ 51 55
+ 51 758
= 12484 216
refl 12483
law 12486
subst 12485 55 1 9213 12487
+ 1 758
= 12481 12489
refl 10841
law 12491
subst 12490 10820 51 10835 12492
subst 12482 12483 216 12488 12493
spec 10842 1 10843
subst 12480 10841 216 12494 12495
refl 12457
law 12497
subst 12479 10840 216 12496 12498
subst 12461 12462 12454 12477 12499
spec 8812 216 12443
subst 12453 12457 12454 12500 12501
subst 12453 12454 12266 12455 12502
* 216 193
* 8809 6
= 12505 8810
refl 12504
law 12507
subst 12506 193 216 11311 12508
* 1 6
= 12080 12510
refl 12077
law 12512
subst 12511 193 216 11311 12513
subst 12450 12504 12451 12509 12514
subst 12450 12451 12266 12503 12515
refl 12447
law 12517
subst 12449 12077 12266 12516 12518
* 1 12080
= 12081 12520
refl 12078
law 12522
subst 12521 193 216 11311 12523
subst 12263 12447 12267 12519 12524
subst 12263 12267 12075 12446 12525
refl 12079
law 12527
subst 12262 12078 12075 12526 12528
subst 12084 12244 12085 12261 12529
subst 12084 12085 12076 12243 12530
subst 12083 12079 12076 12531 12528
+ 51 216
+ 51 12264
* 12533 12534
+ 51 8809
+ 51 12268
* 12536 12537
= 12538 1
+ 1 12273
+ 51 12540
+ 12534 12541
+ 5 12275
+ 51 12543
+ 12537 12544
= 12545 1
+ 12264 12541
+ 51 12547
+ 12268 12544
+ 51 12549
= 12550 216
= 12549 1
+ 12060 12541
+ 1 12553
+ 339 12544
+ 5 12555
= 12556 8
= 12555 1
+ 12060 12540
+ 51 12559
+ 339 12543
+ 51 12561
= 12562 216
= 12561 1
spec 12297 12273 12298
subst 12564 12291 12073 12302 12565
refl 12560
law 12567
subst 12563 12559 12073 12566 12568
spec 12133 12540 12140
subst 12558 12560 12101 12569 12570
refl 12554
law 12572
subst 12557 12553 12101 12571 12573
spec 12304 12541 12305
subst 12552 12554 12102 12574 12575
subst 12552 12102 12075 12103 12576
refl 12548
law 12578
subst 12551 12547 12075 12577 12579
+ 12537 1
+ 51 12303
= 12581 12582
spec 10695 12264 10696
spec 12583 12541 12584
subst 12546 12548 12076 12580 12585
* 51 12534
* 216 12534
+ 12587 12588
* 51 12537
* 8809 12537
+ 12590 12591
= 12592 1
+ 12534 12588
+ 12537 12591
= 12595 12581
= 12591 1
+ 1 12069
+ 12534 12598
+ 5 12086
+ 12537 12600
= 12601 1
+ 12264 12598
+ 51 12603
+ 12268 12600
+ 51 12605
= 12606 216
= 12605 1
+ 12060 12598
+ 1 12609
+ 339 12600
+ 5 12611
= 12612 8
spec 12297 12069 12298
refl 12610
law 12615
subst 12613 12609 12273 12614 12616
spec 12304 12598 12305
subst 12608 12610 12540 12617 12618
refl 12604
law 12620
subst 12607 12603 12540 12619 12621
spec 12583 12598 12584
subst 12602 12604 12541 12622 12623
* 1 12534
+ 12587 12625
* 5 12537
+ 12590 12627
= 12628 1
+ 12534 12625
+ 12537 12627
= 12631 12581
= 12627 1
+ 52 12346
+ 8641 12348
= 12635 1
+ 1 12346
+ 5 12348
= 12638 8
refl 12637
law 12640
subst 12639 12346 12069 12355 12641
+ 1 12348
= 12635 12643
refl 12634
law 12645
subst 12644 52 1 8703 12646
subst 12636 12637 12598 12642 12647
spec 8710 12264 8711
subst 12633 12634 12598 12648 12649
refl 12630
law 12651
subst 12632 12625 12598 12650 12652
+ 1 12627
= 12628 12654
= 12590 1
+ 10820 12387
+ 10820 12389
= 12658 1
+ 51 12387
+ 51 12389
= 12661 216
refl 12660
law 12663
subst 12662 12387 12264 12416 12664
= 12658 12420
refl 12657
law 12667
subst 12666 10820 51 10835 12668
subst 12659 12660 12534 12665 12669
spec 10842 12264 10843
subst 12656 12657 12534 12670 12671
refl 12626
law 12673
subst 12655 12587 12534 12672 12674
subst 12629 12630 12599 12653 12675
spec 8812 12534 12443
subst 12597 12626 12599 12676 12677
subst 12597 12599 12541 12624 12678
refl 12594
law 12680
subst 12596 12588 12541 12679 12681
+ 1 12591
= 12592 12683
refl 12589
law 12685
subst 12684 12587 12534 12672 12686
subst 12593 12594 12542 12682 12687
* 12536 1
+ 55 8810
= 12689 12690
spec 8813 216 8814
spec 12691 12534 12692
subst 12539 12589 12542 12688 12693
subst 12539 12542 12076 12586 12694
* 193 1
s 12696
* 12533 12697
* 12536 12066
= 12699 12689
= 12066 1
+ 12264 51
+ 12268 51
= 12703 1
+ 51 12060
+ 1 12705
spec 10145 12060 10147
+ 12060 51
+ 1 12708
+ 339 51
+ 5 12710
= 12711 8
= 12131 12468
spec 15 12060 1433
spec 12713 51 12714
refl 12709
law 12716
subst 12712 12708 12705 12715 12717
spec 12304 51 12305
subst 12704 12709 12706 12718 12719
subst 12704 12706 12534 12707 12720
s 12264
= 1 12703
+ 12264 0
s 12724
+ 12268 0
s 12726
= 12727 193
add0 12264
law 12729
refl 12725
law 12731
subst 12728 12724 12264 12730 12732
addS 12264 0
law 12734
subst 12704 12725 12722 12733 12735
refl 12702
law 12737
subst 12723 12702 12722 12736 12738
= 12066 193
= 12065 1
* 216 1
* 8809 5
= 12743 1
+ 55 12060
+ 758 339
= 12746 12468
refl 12745
law 12748
subst 12747 55 1 9213 12749
spec 8812 1 12443
subst 12744 12745 12264 12750 12751
= 12065 64
refl 12696
law 12754
subst 12753 193 216 11311 12755
subst 12741 12742 12264 12752 12756
refl 12697
law 12758
subst 12740 12696 12264 12757 12759
subst 12701 12722 12702 12739 12760
subst 12701 12702 12534 12721 12761
refl 12698
law 12763
subst 12700 12697 12534 12762 12764
* 1 12066
= 12067 12766
s 193
= 5268 1
+ 216 51
+ 8809 51
= 12771 1
+ 51 11292
+ 51 11260
= 12774 216
refl 12773
law 12776
subst 12775 11292 216 11294 12777
spec 10694 51 11288
subst 12772 12773 12533 12778 12779
s 216
= 1 12771
+ 216 0
s 12783
+ 8809 0
s 12785
= 12786 193
add0 216
law 12788
refl 12784
law 12790
subst 12787 12783 216 12789 12791
addS 216 0
law 12793
subst 12772 12784 12781 12792 12794
refl 12770
law 12796
subst 12782 12770 12781 12795 12797
= 5268 193
refl 12768
law 12800
subst 12799 193 216 11311 12801
subst 12769 12781 12770 12798 12802
subst 12769 12770 12533 12780 12803
* 12768 12697
refl 12805
law 12806
subst 12767 12768 12533 12804 12807
subst 12068 12698 12535 12765 12808
subst 12068 12535 12076 12695 12809
subst 12068 12076 12079 12532 12810
subst 12063 193 5 12064 12811
mp 12056 12057 12812
intro 12813
mp 12053 1433 12814
intro 12815
gen 12816
mp 196 12046 12817
intro 12818
dne 12819
intro 12820
gen 12821
mp 347 12044 12822
intro 12823
spec 198 1 1433
= 0 1
imp 12826 89
imp 283 12827
spec 189 0 1433
spec 12828 1 12829
mp 283 12830 1433
subst 1793 1 0 1433 1797
mp 12826 12831 12832
intro 12833
mp 192 12825 12834
intro 12835
gen 12836
mp 338 12824 12837
intro 12838
= 8 222
imp 12840 89
all 12841
imp 12842 89
imp 12843 322
imp 283 12844
all 12845
imp 12846 326
imp 12847 89
imp 12848 89
imp 283 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
imp 334 12854
all 12855
= 8 0
imp 12857 89
all 12858
imp 12859 89
imp 12860 322
imp 283 12861
all 12862
imp 12863 200
imp 12864 89
imp 12865 89
imp 283 12866
imp 12867 89
imp 12868 89
all 12869
imp 12870 89
ind 334
= 59 168
imp 12873 89
all 12874
imp 12875 89
imp 12860 12876
imp 283 12877
all 12878
imp 102 89
imp 12879 12880
imp 12881 89
imp 12882 89
imp 220 12883
imp 12884 89
spec 12869 193 1433
mp 220 1433 11225
= 216 0
imp 12888 89
all 12889
imp 12890 89
spec 181 0 1433
imp 108 283
imp 279 12893
all 12894
spec 125 51 1433
spec 12895 1 12896
spec 12894 0 12897
mp 283 12898 1433
mp 12860 12899 1433
mp 12891 12892 12900
intro 12901
dne 12902
intro 12903
intro 12904
gen 12905
mp 12879 1433 12906
mp 102 12907 7209
intro 12908
mp 12882 12887 12909
intro 12910
mp 12885 12886 12911
intro 12912
mp 12871 12872 12913
= 8 561
imp 12915 89
all 12916
imp 12917 89
imp 12918 322
imp 283 12919
all 12920
imp 635 89
imp 12921 12922
imp 12923 89
imp 12924 89
imp 283 12925
imp 12926 89
imp 12927 89
all 12928
imp 12929 89
* 5 168
= 216 12931
imp 12932 89
all 12933
imp 12934 89
* 17 222
= 59 12936
imp 12937 89
all 12938
imp 12939 89
imp 12843 12940
imp 283 12941
all 12942
= 113 12931
imp 12944 89
all 12945
imp 12946 89
imp 12947 89
imp 12943 12948
imp 12949 89
imp 12950 89
imp 12935 12951
imp 12952 89
spec 12928 12510 1433
= 216 168
imp 12955 89
all 12956
imp 12957 89
spec 290 1 1433
spec 289 6 12959
mp 283 12960 1433
spec 220 5 1433
mp 12958 12961 12962
mp 12935 1433 12963
= 1 168
imp 12965 89
= 70 112
imp 12967 89
all 12968
imp 12969 89
= 70 148
imp 12971 89
all 12972
imp 12973 89
imp 12970 12974
spec 303 1 1433
spec 302 5 12976
spec 12975 168 12977
imp 363 416
imp 283 12979
spec 12980 1 1433
mp 283 12981 1433
spec 305 17 10527
spec 209 168 7948
mp 12843 12984 1433
mp 12966 12985 1433
mp 226 12983 12986
mp 318 12982 12987
mp 322 12978 12988
mp 12940 1433 12989
intro 12990
= 64 12931
spec 12938 5 1433
= 10648 12936
subst 1793 1 168 1433 1797
* 1 222
= 227 12996
spec 66 168 1433
spec 12997 5 12998
subst 12994 168 1 12995 12999
mp 12992 12993 13000
intro 13001
mp 12940 1433 13002
intro 13003
mp 12966 12991 13004
intro 13005
dne 13006
intro 13007
intro 13008
gen 13009
mp 12943 1433 13010
= 8 12931
imp 13012 89
all 13013
imp 13014 89
spec 6291 1 6292
spec 8113 12510 13016
mp 121 13017 1433
spec 313 1 1433
spec 312 6 13019
mp 12958 13020 12962
mp 13015 13018 13021
mp 12947 13011 13022
intro 13023
mp 12950 12964 13024
intro 13025
mp 12953 12954 13026
intro 13027
intro 13028
mp 121 1433 1433
intro 13030
intro 13031
mp 327 1433 13032
intro 13033
dne 13034
mp 121 13029 13035
intro 13036
mp 325 1433 1433
intro 13038
intro 13039
mp 327 1433 13040
intro 13041
dne 13042
mp 325 13037 13043
intro 13044
mp 328 1433 1433
intro 13046
intro 13047
mp 330 1433 13048
intro 13049
dne 13050
mp 328 13045 13051
intro 13052
mp 330 1433 6466
intro 13054
dne 13055
mp 283 13053 13056
intro 13057
mp 331 13058 1433
mp 12930 1433 13059
intro 13060
gen 13061
mp 333 1433 13062
intro 13063
dne 13064
intro 13065
gen 13066
mp 12856 12914 13067
gen 13068
mp 336 12839 13069
intro 13070
+ 8644 1
= 13072 69
imp 13073 89
all 13074
imp 13075 89
= 25 8644
imp 13077 89
all 13078
imp 13079 89
= 113 9497
imp 13081 89
all 13082
imp 13083 89
+ 9497 1
= 13085 5
imp 13086 89
all 13087
imp 13088 89
imp 13089 121
imp 13084 13090
spec 8114 8641 8115
spec 13091 59 13092
= 5 8641
spec 7955 8641 7956
= 1 8644
refl 8641
law 13097
subst 13096 8641 5 8667 13098
mp 13094 13095 13099
mp 13080 13093 13100
= 13085 148
imp 13102 89
all 13103
imp 13104 89
imp 283 13105
imp 10336 13106
= 147 9508
imp 13108 89
all 13109
imp 13110 89
imp 108 13111
imp 8163 13112
all 13113
= 6020 112
imp 13115 89
all 13116
imp 13117 89
* 364 17
+ 13119 1
= 13120 148
imp 13121 89
all 13122
imp 13123 89
imp 108 13124
imp 13118 13125
all 13126
all 13127
spec 157 5 1433
spec 13128 5 13129
spec 13114 51 13130
spec 13107 1 13131
mp 6501 13132 6503
mp 283 13133 1433
mp 13076 13101 13134
intro 13135
gen 13136
gen 13137
mp 314 13071 13138
intro 13139
+ 11262 1
= 13141 11260
imp 13142 89
all 13143
imp 13144 89
= 9375 18
imp 13146 89
all 13147
imp 13148 89
imp 13149 8111
all 13150
spec 166 5 1433
spec 13151 1 13152
spec 164 51 13153
= 169 11260
imp 13155 89
all 13156
imp 13157 89
= 13141 168
imp 13159 89
all 13160
imp 13161 89
+ 9660 1
= 13163 222
imp 13164 89
all 13165
imp 13166 89
= 13163 5
imp 13168 89
all 13169
imp 13170 89
imp 6566 13171
imp 13167 13172
+ 8822 1
= 13174 17
imp 13175 89
all 13176
imp 13177 89
= 13174 5
imp 13179 89
all 13180
imp 13181 89
imp 108 13182
imp 13178 13183
all 13184
spec 125 11260 1433
spec 13185 6 13186
spec 13173 11292 13187
= 11260 6
imp 11264 13171
spec 110 11260 1433
spec 13190 6 13191
refl 6
law 13193
subst 12965 6 8809 11281 13194
subst 11264 8809 6 13195 11261
mp 13189 13192 13196
mp 13162 13188 13197
= 7 11260
imp 13199 89
all 13200
imp 13201 89
= 665 168
imp 13203 89
all 13204
imp 13205 89
imp 186 6566
imp 13206 13207
spec 6575 193 6576
spec 13208 11292 13209
mp 173 13210 1433
= 193 11292
imp 11291 186
spec 110 193 1433
spec 13213 11292 13214
subst 11295 11292 216 11294 11309
subst 11291 216 11292 13216 11311
mp 13212 13215 13217
mp 13202 13211 13218
mp 13158 13198 13219
mp 13145 13154 13220
intro 13221
gen 13222
gen 13223
mp 307 13140 13224
intro 13225
= 9154 348
imp 13227 89
all 13228
imp 13229 89
* 112 64
= 13231 69
spec 13228 64 1433
* 127 9307
= 13234 1
* 292 5
* 9508 17
= 13237 10648
refl 13236
law 13239
subst 13238 292 17 1433 13240
= 1 13237
spec 10017 1 10018
spec 9543 5 13243
subst 13242 13236 13231 13244 13240
subst 13235 13236 69 13241 13245
mp 13232 13233 13246
intro 13247
mp 13230 1433 13248
intro 13249
gen 13250
mp 295 1433 13251
intro 13252
dne 13253
intro 13254
gen 13255
gen 13256
gen 13257
mp 304 13226 13258
intro 13259
+ 10820 1
= 13261 69
imp 13262 89
all 13263
imp 13264 89
= 216 10820
imp 13266 89
all 13267
imp 13268 89
= 13261 5
imp 13270 89
all 13271
imp 13272 89
imp 13273 283
imp 13269 13274
spec 12895 10820 12896
spec 13275 59 13276
= 51 10820
= 51 1
imp 13279 283
spec 110 51 1433
spec 13280 10820 13281
= 1 10820
refl 10820
law 13284
subst 13283 10820 51 10835 13285
mp 13278 13282 13286
mp 13269 13277 13287
= 13261 148
imp 13289 89
all 13290
imp 13291 89
imp 283 13292
imp 493 13293
= 8182 9508
imp 13295 89
all 13296
imp 13297 89
imp 108 13298
imp 359 13299
all 13300
spec 8197 5 8198
spec 13301 51 13302
spec 13294 1 13303
mp 279 13304 1433
mp 283 13305 1433
mp 13265 13288 13306
intro 13307
intro 13308
gen 13309
gen 13310
mp 291 13260 13311
intro 13312
imp 255 89
all 13314
= 7227 17
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
imp 616 13320
imp 13321 89
imp 13322 89
all 13323
imp 13324 89
* 193 5
spec 239 13326 1433
spec 13325 17 13327
imp 624 89
all 13329
imp 13330 89
spec 13329 1 1433
imp 7234 624
* 381 1
+ 13334 5
= 13335 512
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
imp 6150 13340
imp 13341 89
imp 13342 6541
all 13343
= 248 519
imp 13345 89
all 13346
imp 13347 89
imp 13348 89
imp 246 13349
imp 13350 89
= 519 257
imp 13352 89
all 13353
imp 13354 89
imp 13355 89
imp 246 13356
imp 13357 89
imp 13351 13358
all 13359
all 13360
spec 268 112 1433
spec 13361 17 13362
spec 13344 5 13363
spec 13333 1 13364
mp 255 13365 1433
mp 264 13332 13366
intro 13367
mp 13331 1433 13368
intro 13369
gen 13370
mp 13315 13328 13371
intro 13372
dne 13373
gen 13374
gen 13375
gen 13376
mp 275 13313 13377
intro 13378
mp 254 1433 7361
intro 13380
dne 13381
mp 246 1433 13382
mp 252 1433 1433
intro 13384
intro 13385
mp 254 1433 13386
intro 13387
dne 13388
spec 464 1 1433
= 1 7374
subst 13391 248 127 1433 7382
subst 3374 248 257 7383 13392
mp 258 13390 13393
intro 13394
mp 466 1433 13395
intro 13396
gen 13397
mp 251 13389 13398
intro 13399
dne 13400
mp 261 13383 13401
intro 13402
intro 13403
gen 13404
gen 13405
gen 13406
gen 13407
mp 269 13379 13408
intro 13409
= 228 168
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
imp 226 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
imp 238 13420
all 13421
= 7 168
imp 13423 89
all 13424
imp 13425 89
+ 12047 5
= 13427 0
imp 13428 89
all 13429
imp 13430 89
imp 13431 89
imp 13426 13432
imp 13433 89
imp 13434 89
all 13435
imp 13436 89
ind 238
+ 58 0
= 13439 0
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
imp 220 13444
imp 13445 89
spec 13435 0 1433
* 193 0
+ 13448 0
= 13449 0
spec 13441 0 1433
* 6 0
+ 13452 0
= 13453 1
mul0 193
law 13455
add0 13448
law 13457
subst 13454 13448 0 13456 13458
mp 13450 13451 13459
intro 13460
mp 13443 12887 13461
intro 13462
mp 13446 13447 13463
intro 13464
mp 13437 13438 13465
+ 571 5
= 13467 222
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
imp 10314 13472
imp 13473 89
imp 13474 89
all 13475
imp 13476 89
mp 232 1433 1433
intro 13478
intro 13479
mp 234 1433 13480
intro 13481
dne 13482
+ 7419 5
= 13484 561
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
imp 10405 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
= 6 222
imp 13495 89
+ 3153 1
= 13497 561
imp 13498 89
all 13499
imp 13500 89
+ 571 168
= 13502 222
imp 13503 89
all 13504
imp 13505 89
imp 13506 89
imp 13501 13507
imp 13508 89
spec 13492 6 1433
imp 11259 89
= 791 5
imp 13512 89
all 13513
imp 13514 89
imp 13511 13515
imp 6566 13516
spec 210 6 1433
spec 13517 222 13518
mp 6509 13519 1433
mp 13496 13520 1433
mp 13501 1433 13521
+ 227 6
= 13523 168
spec 13504 1 1433
+ 568 168
= 13526 1
s 228
s 7404
= 13529 193
refl 13528
law 13531
subst 13530 228 17 1433 13532
addS 227 5
law 13534
subst 13527 13528 168 13533 13535
mp 13524 13525 13536
intro 13537
mp 13506 13522 13538
intro 13539
mp 13509 13510 13540
intro 13541
mp 13494 1433 13542
intro 13543
+ 571 0
= 13545 222
imp 13546 89
all 13547
imp 13548 89
imp 13549 89
imp 8171 13550
imp 13551 89
spec 13492 0 1433
spec 220 112 1433
mp 8171 1433 13554
* 222 193
+ 13556 0
= 13557 168
spec 13547 193 1433
+ 7841 0
= 13560 1
+ 227 222
= 7686 1
+ 64 1
+ 64 168
= 13564 13565
= 1 561
subst 12965 6 222 1433 13194
refl 222
law 13569
subst 13567 222 6 13568 13570
+ 58 6
refl 13572
law 13573
subst 13566 6 222 13571 13574
subst 13563 13523 168 13536 13575
mulS 222 1
law 13577
add0 13556
law 13579
subst 13561 13556 13562 13578 13580
subst 13561 13562 168 13576 13581
mp 13558 13559 13582
intro 13583
mp 13549 13555 13584
intro 13585
mp 13552 13553 13586
intro 13587
mp 13494 1433 13588
intro 13589
mp 13496 13544 13590
intro 13591
dne 13592
mp 13494 1433 13593
intro 13594
gen 13595
mp 231 13483 13596
intro 13597
dne 13598
intro 13599
mp 234 1433 7577
intro 13601
dne 13602
mp 226 13600 13603
mp 13477 1433 13604
intro 13605
gen 13606
mp 237 1433 13607
intro 13608
dne 13609
intro 13610
gen 13611
mp 13422 13466 13612
gen 13613
mp 240 13410 13614
intro 13615
imp 97 220
spec 175 0 1433
spec 13617 1 13618
mp 97 13619 10296
gen 13620
mp 221 13616 13621
intro 13622
spec 6575 1 6576
spec 10290 5 13624
spec 6936 1 6937
mp 108 13626 1433
mp 187 13627 1433
mp 186 13625 13628
mp 204 13629 1433
mp 6557 6558 13630
intro 13631
dne 13632
intro 13633
intro 13634
gen 13635
gen 13636
mp 215 13623 13637
intro 13638
mp 192 12825 1433
= 562 112
imp 13641 89
all 13642
imp 13643 89
spec 13642 1 1433
+ 561 5
= 13646 1
= 1 133
refl 135
law 13649
subst 13648 135 17 1433 13650
subst 2464 17 135 13651 2533
= 13646 128
+ 51 2219
+ 112 193
+ 127 6
= 1 13656
= 13656 1
+ 112 216
+ 127 8809
= 13660 1
+ 51 113
+ 51 6102
= 13663 216
spec 9047 1 9048
refl 13662
law 13666
subst 13664 113 2219 13665 13667
+ 127 216
+ 51 128
= 13669 13670
spec 9059 51 9060
spec 13671 1 13672
subst 13661 13662 13654 13668 13673
= 13656 128
refl 13655
law 13676
subst 13675 193 216 11311 13677
subst 13658 13659 13654 13674 13678
subst 13657 13655 13654 13679 13677
+ 9452 1
+ 8790 5
= 13682 1
+ 8790 1
= 13684 13670
spec 10695 112 10696
spec 13685 1 13686
subst 13683 13662 13654 13668 13687
= 13646 13
refl 665
law 13690
subst 13689 222 9452 9678 13691
subst 13647 13681 13654 13688 13692
subst 13647 13654 13655 13680 13693
subst 13653 193 5 12064 13694
subst 13647 135 17 13652 13695
mp 10285 13645 13696
intro 13697
mp 13644 1433 13698
intro 13699
gen 13700
mp 196 13640 13701
intro 13702
dne 13703
mp 10288 1433 13704
intro 13705
= 112 113
= 1 9664
refl 11267
law 13709
subst 13708 11267 17 11681 13710
subst 13707 0 1 12832 13711
subst 2519 25 5 1433 13712
mp 37 1433 13713
intro 13714
dne 13715
mp 10288 1433 13716
intro 13717
mp 192 13706 13718
intro 13719
dne 13720
mp 10288 1433 13721
intro 13722
gen 13723
mp 107 1433 13724
intro 13725
dne 13726
intro 13727
intro 13728
gen 13729
gen 13730
mp 211 13639 13731
intro 13732
imp 186 89
= 8 168
imp 13735 89
all 13736
imp 13737 89
imp 13734 13738
all 13739
imp 206 13740
all 13741
imp 97 89
imp 13743 12860
all 13744
ind 206
mp 97 1433 10296
intro 13747
dne 13748
intro 13749
gen 13750
mp 13745 13746 13751
= 25 222
imp 13753 89
all 13754
imp 13755 89
spec 175 1 1433
spec 174 17 13757
imp 12922 363
spec 13759 1 1433
imp 635 5251
spec 175 17 1433
spec 13761 1 13762
mp 121 13763 1433
subst 5171 193 5 12064 13764
mp 10288 1433 13765
intro 13766
mp 326 13760 13767
mp 318 13758 13768
subst 12918 193 5 12064 13769
mp 13756 1433 13770
intro 13771
gen 13772
mp 196 13640 13773
intro 13774
dne 13775
mp 13738 1433 13776
intro 13777
spec 97 6 1433
subst 12843 0 1 12832 13779
mp 13738 1433 13780
intro 13781
mp 192 13778 13782
intro 13783
dne 13784
intro 13785
gen 13786
intro 13787
gen 13788
mp 13742 13752 13789
mp 207 13733 13790
intro 13791
= 193 0
imp 13793 89
= 6 193
imp 13795 89
all 13796
imp 13797 89
imp 13794 13798
imp 198 13799
all 13800
= 0 0
imp 13802 89
= 0 193
imp 13804 89
all 13805
imp 13806 89
imp 13803 13807
ind 198
refl 0
law 13810
mp 13802 1433 13811
intro 13812
dne 13813
intro 13814
mp 13808 13809 13815
= 193 193
spec 13796 1 1433
refl 193
law 13819
mp 13817 13818 13820
intro 13821
intro 13822
intro 13823
gen 13824
mp 13801 13816 13825
mp 199 13792 13826
intro 13827
mp 186 13625 1433
spec 110 1 1433
spec 109 5 13830
subst 6967 5 1 1433 6969
mp 1793 13831 13832
mp 204 13829 13833
mp 6557 6558 13834
intro 13835
intro 13836
gen 13837
gen 13838
mp 190 13828 13839
intro 13840
nz 1
law 13842
+ 5 193
= 13844 11265
+ 1 6
= 13846 11297
= 6 0
imp 13847 13848
+ 1 168
= 13850 13
= 168 5
imp 13851 13852
all 13853
spec 46 193 1433
spec 13854 0 13855
spec 13849 5 13856
+ 17 6
= 13858 1
= 1 11267
refl 11265
law 13861
subst 13860 11265 5 11271 13862
subst 11243 5 11265 13863 1433
+ 17 8809
= 13865 1
+ 17 216
= 13867 11253
spec 8900 51 8901
spec 13868 1 13869
subst 13866 10144 11240 11251 13870
= 13858 25
refl 13844
law 13873
subst 13872 193 216 11311 13874
subst 13859 10143 11240 13871 13875
subst 13859 11240 7 11286 13876
subst 13859 7 11265 13864 13877
mp 13845 13857 13878
mp 13793 13843 13879
mp 89 1433 13880
intro 13881
gen 13882
mp 179 1433 13883
intro 13884
dne 13885
intro 13886
gen 13887
mp 182 13841 13888
intro 13889
spec 13204 1 1433
+ 222 5
= 13892 193
= 1 135
refl 25
law 13895
subst 13894 25 5 1433 13896
subst 6967 5 25 13897 6969
= 13892 1
+ 51 42
s 25
= 1 2990
= 2990 1
+ 42 51
+ 5 112
+ 13905 51
= 13906 1
+ 1 11244
spec 10145 17 10147
+ 1 11262
+ 5 9660
= 13911 8
refl 13910
law 13913
subst 13912 11262 11244 11676 13914
+ 13905 1
= 13916 8898
spec 22 17 8591
spec 13917 51 13918
subst 13907 13910 13908 13915 13919
subst 13907 13908 13900 13909 13920
s 42
= 1 13906
+ 42 0
s 13924
+ 13905 0
s 13926
= 13927 193
add0 42
law 13929
refl 13925
law 13931
subst 13928 13924 42 13930 13932
addS 42 0
law 13934
subst 13907 13925 13922 13933 13935
refl 13904
law 13937
subst 13923 13904 13922 13936 13938
= 2990 193
spec 6298 1 6299
refl 13901
law 13942
subst 13940 25 42 13941 13943
subst 13903 13922 13904 13939 13944
subst 13903 13904 13900 13921 13945
subst 13902 13901 13900 13946 13943
+ 9452 5
= 13948 1
+ 51 135
= 13950 216
refl 11253
law 13952
subst 13951 25 42 13941 13953
= 13681 13662
spec 10695 17 10696
spec 13955 1 13956
subst 13949 11253 13900 13954 13957
= 13892 13
refl 169
law 13960
subst 13959 168 11244 11691 13961
subst 13899 11252 13900 13958 13962
subst 13899 13900 13901 13947 13963
subst 13893 25 5 13898 13964
mp 170 13891 13965
intro 13966
mp 13206 1433 13967
intro 13968
gen 13969
mp 107 1433 13970
intro 13971
dne 13972
intro 13973
gen 13974
gen 13975
mp 176 13890 13976
intro 13977
spec 130 1 1433
+ 113 5
= 13980 18
= 9375 113
= 6102 112
imp 13982 13983
= 5968 8
= 5967 5
imp 13985 13986
all 13987
spec 40 113 1433
spec 13988 17 13989
spec 13984 5 13990
+ 6102 17
= 13992 1
+ 1 13905
+ 133 5
= 1 13995
= 13995 1
+ 17 127
+ 13998 5
= 13999 1
+ 5 2219
spec 32 112 8916
+ 17 6102
= 14003 25
refl 8898
law 14005
subst 14004 113 2219 13665 14006
+ 13998 1
+ 17 128
= 14008 14009
spec 8548 112 8549
spec 14010 1 14011
subst 14000 8898 14001 14007 14012
subst 14000 14001 13994 14002 14013
= 13995 13
spec 9047 5 9048
refl 159
law 14017
subst 14015 135 13905 14016 14018
subst 13997 13916 13994 14014 14019
subst 13996 159 13994 14020 14018
+ 2219 5
+ 5 127
+ 14023 17
= 14024 1
+ 1 135
+ 5 133
= 14027 8
refl 14026
law 14029
subst 14028 135 13905 14016 14030
+ 14023 1
= 14032 9068
spec 22 112 8591
spec 14033 5 14034
subst 14025 14026 13994 14031 14035
= 13992 42
refl 13980
law 14038
subst 14037 113 2219 13665 14039
subst 13993 14022 13994 14036 14040
subst 13993 13994 159 14021 14041
subst 13993 159 18 1433 14042
mp 13981 13991 14043
mp 114 13979 14044
intro 14045
mp 132 1433 14046
intro 14047
gen 14048
mp 162 1433 14049
intro 14050
dne 14051
intro 14052
gen 14053
gen 14054
gen 14055
mp 167 13978 14056
intro 14057
* 364 112
+ 14059 1
= 14060 146
imp 14061 89
all 14062
imp 14063 89
* 512 127
+ 14065 1
= 14066 14059
imp 14067 89
all 14068
imp 14069 89
+ 9283 9154
+ 14059 14071
= 14072 146
spec 14068 14071 1433
+ 9308 64
+ 14065 14075
= 14076 9801
= 1 8431
refl 475
law 14079
subst 14078 475 127 1433 14080
subst 2215 127 475 14081 2217
* 8431 5
+ 9308 14083
+ 14065 14084
* 8431 1
= 14085 14086
= 1 6102
refl 113
law 14089
subst 14088 113 17 1433 14090
subst 2464 17 113 14091 2533
= 14085 1
+ 9283 9423
+ 8472 14094
+ 64 14095
* 475 113
* 8431 6102
= 1 14098
= 14098 1
+ 5 364
* 14101 2219
+ 17 512
* 14103 14023
= 14104 1
+ 64 9283
+ 8472 9423
+ 14106 14107
+ 9307 9308
* 127 512
+ 8491 14110
+ 14109 14111
= 14112 1
+ 9283 14107
+ 64 14114
+ 9308 14111
+ 9307 14116
= 14117 9326
+ 9308 8518
+ 8491 10680
= 14119 14120
spec 11735 8472 11736
spec 14121 9423 14122
refl 14115
law 14124
subst 14118 14114 14095 14123 14125
+ 14109 1
+ 9307 10680
= 14127 14128
spec 9443 9283 9444
spec 14129 14107 14130
subst 14113 14115 14096 14126 14131
* 5 2219
* 364 2219
+ 14133 14134
* 17 14023
* 512 14023
+ 14136 14137
= 14138 1
+ 14106 14134
+ 14109 14137
= 14141 14127
= 14137 1
+ 8806 14059
+ 9127 14065
= 14145 1
+ 8472 14059
+ 8491 14065
= 14148 8518
spec 9134 112 9135
refl 14147
law 14151
subst 14149 14059 9423 14150 14152
+ 1 14065
= 14145 14154
refl 14144
law 14156
subst 14155 8806 8472 9136 14157
subst 14146 14147 14107 14153 14158
* 512 8
+ 9127 9133
= 14160 14161
* 519 8
* 519 5
+ 14164 11879
= 14163 14165
all 14166
spec 74 364 1433
spec 14167 1 14168
spec 14162 112 14169
subst 14143 14144 14107 14159 14170
refl 14140
law 14172
subst 14142 14134 14107 14171 14173
+ 1 14137
= 14138 14175
= 14136 1
+ 59 9283
+ 69 9308
= 14179 11555
refl 14178
law 14181
subst 14180 59 64 10740 14182
spec 8658 1 8659
spec 72 112 14184
subst 14177 14178 14106 14183 14185
refl 14135
law 14187
subst 14176 14133 14106 14186 14188
subst 14139 14140 14108 14174 14189
* 14103 1
+ 70 9133
= 14191 14192
* 135 1
+ 292 59
= 14194 14195
all 14196
spec 80 5 1433
spec 14197 364 14198
spec 14193 2219 14199
subst 14105 14135 14108 14190 14200
subst 14105 14108 14096 14132 14201
* 14101 113
* 14103 6102
= 14204 14191
refl 14203
law 14206
subst 14205 113 2219 13665 14207
* 1 6102
= 14098 14209
spec 8752 5 8753
refl 14097
law 14212
subst 14210 475 14101 14211 14213
subst 14100 14203 14102 14208 14214
subst 14100 14102 14096 14202 14215
subst 14099 14097 14096 14216 14213
+ 8472 9283
+ 64 14218
+ 9423 14219
+ 8491 9308
+ 9307 14221
+ 14110 14222
= 14223 1
+ 9423 14218
+ 64 14225
+ 14110 14221
+ 9307 14227
= 14228 9326
= 14227 1
+ 9423 9283
+ 8472 14231
+ 14110 9308
+ 8491 14233
= 14234 8518
+ 14110 1
+ 1 14110
= 14236 14237
spec 15 9423 1433
spec 14238 9283 14239
refl 14232
law 14241
subst 14235 14231 14094 14240 14242
+ 14110 8518
+ 8491 14236
= 14244 14245
* 364 519
+ 14247 8
+ 14247 1
+ 5 14249
= 14248 14250
all 14251
spec 34 9423 1433
spec 14252 8472 14253
spec 14246 9283 14254
subst 14230 14232 14095 14243 14255
refl 14226
law 14257
subst 14229 14225 14095 14256 14258
+ 14110 9326
+ 9307 14236
= 14260 14261
spec 14252 64 14253
spec 14262 14218 14263
subst 14224 14226 14096 14259 14264
* 475 1
+ 9283 14266
+ 9423 14267
+ 14110 14084
= 14269 14236
= 14084 1
+ 64 8472
+ 9283 14272
+ 9307 8491
+ 9308 14274
= 14275 1
+ 9283 8472
+ 64 14277
+ 9308 8491
+ 9307 14279
= 14280 9326
spec 11556 8472 11557
refl 14278
law 14283
subst 14281 14277 14218 14282 14284
+ 9308 9326
= 14286 14128
spec 11735 64 11736
spec 14287 8472 14288
subst 14276 14278 14219 14285 14289
= 14084 10680
= 14083 1
* 14101 1
* 14103 5
= 14294 1
+ 59 8806
+ 69 9127
= 14297 1
+ 64 8806
+ 9307 9127
= 14300 9326
refl 14299
law 14302
subst 14301 8806 8472 9136 14303
= 14297 9140
refl 14296
law 14306
subst 14305 59 64 10740 14307
subst 14298 14299 14272 14304 14308
spec 14193 1 14199
subst 14295 14296 14272 14309 14310
= 14083 64
refl 14266
law 14313
subst 14312 475 14101 14211 14314
subst 14292 14293 14272 14311 14315
refl 14267
law 14317
subst 14291 14266 14272 14316 14318
subst 14271 14273 14219 14290 14319
refl 14268
law 14321
subst 14270 14267 14219 14320 14322
+ 1 14084
= 14085 14324
+ 14059 14267
refl 14326
law 14327
subst 14325 14059 9423 14150 14328
subst 14093 14268 14220 14323 14329
subst 14093 14220 14096 14265 14330
subst 14093 14096 14097 14217 14331
subst 14087 113 17 14092 14332
subst 14077 475 127 14082 14333
mp 14073 14074 14334
intro 14335
mp 14070 1433 14336
intro 14337
gen 14338
mp 116 1433 14339
intro 14340
dne 14341
mp 14064 1433 14342
intro 14343
gen 14344
mp 131 1433 14345
intro 14346
dne 14347
intro 14348
intro 14349
gen 14350
gen 14351
gen 14352
gen 14353
mp 158 14058 14354
intro 14355
+ 364 112
+ 14357 1
= 14358 133
imp 14359 89
all 14360
imp 14361 89
+ 512 127
+ 14363 1
= 14364 14357
imp 14365 89
all 14366
imp 14367 89
+ 14357 8
= 14369 133
spec 14366 8 1433
+ 14363 18
= 14372 2219
+ 8431 1
= 14372 14374
= 14372 1
+ 5 1467
+ 1 14377
+ 475 113
+ 8431 6102
= 1 14380
= 14380 1
+ 14101 2219
+ 14103 14023
= 14384 1
+ 1 1467
+ 5 14386
spec 32 1467 8916
+ 364 2219
+ 5 14389
+ 512 14023
+ 17 14391
= 14392 25
= 14391 1
+ 1 14357
+ 5 14363
= 14396 8
spec 8752 112 8753
refl 14395
law 14399
subst 14397 14357 1467 14398 14400
+ 512 8
+ 5 6032
= 14402 14403
+ 519 8
+ 5 6047
= 14405 14406
all 14407
spec 34 364 1433
spec 14408 1 14409
spec 14404 112 14410
subst 14394 14395 14386 14401 14411
refl 14390
law 14413
subst 14393 14389 14386 14412 14414
+ 14103 1
+ 17 6032
= 14416 14417
spec 8548 364 8549
spec 14418 2219 14419
subst 14385 14390 14387 14415 14420
subst 14385 14387 14378 14388 14421
+ 14101 113
+ 14103 6102
= 14424 14416
refl 14423
law 14426
subst 14425 113 2219 13665 14427
+ 1 6102
= 14380 14429
refl 14379
law 14431
subst 14430 475 14101 14211 14432
subst 14382 14423 14383 14428 14433
subst 14382 14383 14378 14422 14434
subst 14381 14379 14378 14435 14432
+ 1467 13
+ 127 512
+ 14438 5286
= 14439 1
+ 1 14101
+ 112 14441
+ 5 14103
+ 127 14443
= 14444 1
+ 112 14101
+ 1 14446
+ 127 14103
+ 5 14448
= 14449 8
+ 127 25
= 14451 14009
spec 9059 5 9060
spec 14452 364 14453
refl 14447
law 14455
subst 14450 14446 14377 14454 14456
spec 9069 14101 9070
subst 14445 14447 14378 14457 14458
+ 364 13
+ 112 14460
+ 512 5286
+ 127 14462
= 14463 128
= 14462 1
+ 1 475
+ 5 8431
= 14467 8
refl 14466
law 14469
subst 14468 475 14101 14211 14470
spec 14404 5 14410
subst 14465 14466 14441 14471 14472
refl 14461
law 14474
subst 14464 14460 14441 14473 14475
+ 14438 1
+ 127 6032
= 14477 14478
+ 475 1
= 14480 9056
all 14481
spec 23 112 1433
spec 14482 364 14483
spec 14479 13 14484
subst 14440 14461 14442 14476 14485
subst 14440 14442 14378 14459 14486
+ 1467 8
+ 14438 18
= 14489 14477
refl 14488
law 14491
subst 14490 8 13 8858 14492
+ 1 18
= 14372 14494
refl 14369
law 14496
subst 14495 14357 1467 14398 14497
subst 14376 14488 14437 14493 14498
subst 14376 14437 14378 14487 14499
subst 14376 14378 14379 14436 14500
subst 14375 113 17 14092 14501
subst 14373 475 127 14082 14502
mp 14370 14371 14503
intro 14504
mp 14368 1433 14505
intro 14506
gen 14507
mp 116 1433 14508
intro 14509
dne 14510
mp 14362 1433 14511
intro 14512
gen 14513
mp 131 1433 14514
intro 14515
dne 14516
intro 14517
intro 14518
gen 14519
gen 14520
gen 14521
gen 14522
mp 145 14356 14523
intro 14524
= 9067 17
spec 13116 8 1433
+ 364 18
= 14528 1
= 14528 13
= 1 5967
subst 14531 6102 112 1433 6109
subst 2221 112 6102 14532 2461
+ 1 14023
+ 5967 5
= 1 14535
= 14535 1
+ 6295 5
= 14538 1
+ 5 7406
spec 32 127 8916
+ 17 475
= 14542 25
spec 8823 1 8824
refl 9068
law 14545
subst 14543 128 7406 14544 14546
+ 6295 1
+ 17 6020
= 14548 14549
spec 8548 127 8549
spec 14550 1 14551
subst 14539 9068 14540 14547 14552
subst 14539 14540 14534 14541 14553
= 14535 13
spec 8823 5 8824
refl 9375
law 14557
subst 14555 6102 14023 14556 14558
subst 14537 14032 14534 14554 14559
subst 14536 9375 14534 14560 14558
+ 127 13
+ 364 5286
= 14563 1
+ 5 5967
= 14565 8
refl 14429
law 14567
subst 14566 6102 14023 14556 14568
all 14404
spec 34 127 1433
spec 14570 1 14571
spec 9058 5 14572
subst 14564 14429 14534 14569 14573
= 14528 6020
refl 9067
law 14576
subst 14575 8 13 8858 14577
subst 14529 14562 14534 14574 14578
subst 14529 14534 9375 14561 14579
subst 14530 6102 112 14533 14580
subst 14529 113 17 14092 14581
mp 14526 14527 14582
intro 14583
mp 13118 1433 14584
intro 14585
gen 14586
mp 116 1433 14587
intro 14588
dne 14589
mp 8111 1433 14590
intro 14591
gen 14592
mp 116 1433 14593
intro 14594
dne 14595
intro 14596
intro 14597
gen 14598
gen 14599
gen 14600
mp 126 14525 14601
intro 14602
= 11265 1
spec 106 0 1433
= 11267 1
subst 14606 5 1 1433 11271
mp 14604 14605 14607
intro 14608
intro 14609
gen 14610
gen 14611
mp 111 14603 14612
intro 14613
= 11292 193
spec 100 51 1433
= 1 6
subst 14617 193 216 11311 13820
subst 11296 216 193 14618 11294
mp 14615 14616 14619
intro 14620
gen 14621
mp 103 14614 14622
intro 14623
spec 95 1 1433
spec 3 1 1433
mp 3 14625 14626
intro 14627
gen 14628
mp 98 14624 14629
intro 14630
= 11297 1
spec 90 0 1433
mp 14632 14633 11301
intro 14634
gen 14635
mp 93 14631 14636
intro 14637
* 69 193
* 5 193
* 17 14640
= 14639 14641
imp 84 14642
all 14643
* 59 0
* 1 0
* 5 14646
= 14645 14647
ind 84
* 69 0
= 14650 1
* 5 0
* 17 0
= 14653 70
= 1 14652
mul0 1
law 14656
refl 14646
law 14658
subst 14655 14646 0 14657 14659
refl 14652
law 14661
subst 14654 0 14646 14660 14662
= 1 14653
mul0 5
law 14665
subst 14664 14652 0 14666 14662
subst 12826 14652 14647 14663 14667
mul0 59
law 14669
subst 14651 0 14647 14668 14670
mp 14648 14649 14671
* 348 6
= 14673 1
+ 82 69
* 348 5
+ 14676 348
= 14677 1
+ 83 69
+ 11986 348
= 14680 1
+ 59 5
* 17 14682
+ 69 17
* 112 14684
= 14685 292
* 17 6
= 1 14687
mulS 5 1
law 14689
refl 14640
law 14691
subst 14688 14640 14682 14690 14692
refl 14683
law 14694
subst 14686 14682 14640 14693 14695
= 1 14685
+ 69 1
* 112 14698
+ 11986 292
= 14699 14700
spec 9511 59 9512
spec 14701 5 14702
subst 14697 14683 14679 14703 14695
subst 14681 14683 14641 14696 14704
= 14677 11045
refl 14675
law 14707
subst 14706 82 83 1433 14708
subst 14678 14679 14641 14705 14709
mulS 69 1
law 14711
subst 14674 14675 14641 14710 14712
intro 14713
gen 14714
mp 14644 14672 14715
gen 14716
gen 14717
mp 87 14638 14718
intro 14719
* 2212 5
= 14721 1
* 1 18
* 5 2212
= 14724 1
+ 10648 64
+ 9283 9307
= 14727 1
+ 70 64
+ 148 9307
+ 148 1
= 14730 14731
spec 66 1 1433
spec 65 5 14733
refl 14729
law 14735
subst 14732 64 59 14734 14736
+ 1 9307
= 14727 14738
spec 65 17 14733
refl 14726
law 14741
subst 14739 10648 70 14740 14742
subst 14728 14729 77 14737 14743
* 5 113
+ 9283 59
= 14745 14746
spec 73 17 8695
spec 14747 5 14748
subst 14725 14726 77 14744 14749
* 2212 1
* 1 2212
= 14751 14752
spec 66 18 1433
spec 14753 1 14754
subst 14722 14723 77 14750 14755
gen 14756
gen 14757
gen 14758
mp 81 14720 14759
intro 14760
* 17 13844
* 17 193
+ 69 14763
= 14762 14764
imp 72 14765
all 14766
* 5 11297
+ 59 14652
= 14768 14769
ind 72
* 17 11265
= 14772 1
= 69 1
+ 59 0
+ 69 0
= 14776 14698
refl 14775
law 14778
subst 14777 0 14652 14667 14779
= 1 14776
add0 59
law 14782
subst 14781 14775 59 14783 14779
subst 14774 14775 14769 14780 14784
= 14772 70
refl 14768
law 14787
subst 14786 11297 1 11301 14788
subst 14773 59 14769 14785 14789
mp 14770 14771 14790
* 112 13858
= 14792 1
* 17 9
* 112 812
= 14795 1
+ 68 17
* 112 18
+ 14798 112
= 14799 1
+ 71 17
+ 348 148
+ 14802 112
= 14803 1
+ 70 17
+ 69 14805
+ 148 112
+ 348 14807
+ 348 1
= 14808 14809
* 112 6
= 1 14811
mulS 17 1
law 14813
refl 14763
law 14815
subst 14812 14763 14805 14814 14816
refl 14806
law 14818
subst 14810 14805 14763 14817 14819
+ 14802 1
+ 348 14731
= 14821 14822
+ 9278 5
+ 14824 1
+ 9278 8
= 14825 14826
all 14827
spec 23 69 1433
spec 14828 70 14829
spec 14823 17 14830
subst 14804 14806 14764 14820 14831
= 14799 2219
refl 14797
law 14834
subst 14833 68 71 1433 14835
subst 14800 14801 14764 14832 14836
mulS 17 8
law 14838
subst 14796 14797 14764 14837 14839
= 14792 292
addS 5 1
law 14842
refl 14762
law 14844
subst 14841 13844 9 14843 14845
subst 14793 14794 14764 14840 14846
intro 14847
gen 14848
mp 14767 14791 14849
gen 14850
gen 14851
mp 75 14761 14852
intro 14853
= 14640 13326
imp 65 14855
all 14856
= 14646 48
ind 65
= 14652 1
* 0 5
= 1 14861
spec 49 1 1433
refl 48
law 14864
subst 14862 48 0 14863 14865
subst 14860 0 48 14866 14657
mp 14858 14859 14867
= 14687 1
= 14684 1
+ 64 5
* 6 17
= 1 14872
spec 62 1 1433
spec 61 5 14874
refl 13326
law 14876
subst 14873 13326 14871 14875 14877
= 14684 42
refl 14682
law 14880
subst 14879 59 64 1433 14881
subst 14870 14871 13326 14878 14882
subst 14869 14682 13326 14883 14690
intro 14884
gen 14885
mp 14857 14868 14886
gen 14887
mp 67 14854 14888
intro 14889
* 6 193
+ 14640 193
= 14891 14892
imp 61 14893
all 14894
+ 14646 0
= 13448 14896
ind 61
= 13452 1
+ 14652 0
= 1 14900
add0 14646
law 14902
refl 14896
law 14904
subst 14901 14896 14646 14903 14905
subst 12826 14646 14896 14906 14660
subst 14899 0 14896 14907 13456
mp 14897 14898 14908
* 168 6
= 14910 1
+ 11520 168
= 14912 1
+ 60 6
+ 69 5
+ 14915 168
= 14916 1
+ 60 5
s 14918
+ 14915 17
s 14920
= 14921 1
+ 14682 1
s 14923
+ 14684 5
s 14925
= 14926 1
+ 14682 193
+ 14684 6
= 14929 13846
refl 14928
law 14931
subst 14930 14682 14640 14693 14932
= 1 14929
addS 14682 1
law 14935
subst 14934 14928 14924 14936 14932
subst 14927 14928 14892 14933 14937
= 14921 193
+ 14915 1
+ 14698 5
= 14940 14941
+ 445 1
+ 14809 5
= 14943 14944
all 14945
spec 29 59 1433
spec 14946 1 14947
spec 14942 5 14948
refl 14919
law 14950
subst 14939 14918 14923 14949 14951
subst 14922 14924 14892 14938 14952
addS 60 5
law 14954
subst 14917 14919 14892 14953 14955
= 14912 13850
subst 14957 58 60 1433 13574
subst 14913 14914 14892 14956 14958
mulS 6 1
law 14960
subst 14911 13572 14892 14959 14961
intro 14962
gen 14963
mp 14895 14909 14964
gen 14965
mp 63 14890 14966
intro 14967
* 51 193
= 14969 193
imp 56 14970
all 14971
* 51 0
= 14973 0
ind 56
mul0 51
law 14976
mp 14974 14975 14977
* 51 6
= 14979 1
+ 55 51
+ 758 51
= 14982 1
+ 55 0
s 14984
+ 758 0
s 14986
= 14987 1
s 55
= 759 193
refl 14989
law 14991
subst 14990 55 1 1433 14992
= 14987 193
add0 55
law 14995
refl 14985
law 14997
subst 14994 14984 55 14996 14998
subst 14988 14989 193 14993 14999
addS 55 0
law 15001
subst 14983 14985 193 15000 15002
mulS 51 1
law 15004
subst 14980 14981 193 15003 15005
intro 15006
gen 15007
mp 14972 14978 15008
mp 57 14968 15009
intro 15010
= 8641 1
+ 14646 1
+ 14652 5
= 15014 1
= 15014 13
refl 15013
law 15017
subst 15016 14646 0 14657 15018
subst 15015 2 1 14626 15019
mulS 1 0
law 15021
subst 15012 15013 1 15020 15022
gen 15023
mp 54 15011 15024
intro 15025
* 0 193
= 15027 0
imp 49 15028
all 15029
* 0 0
= 15031 0
ind 49
mul0 0
law 15034
mp 15032 15033 15035
* 0 6
= 15037 1
+ 48 0
+ 14861 0
= 15040 1
add0 48
law 15042
subst 15041 48 0 1433 15043
mulS 0 1
law 15045
subst 15038 15039 0 15044 15046
intro 15047
gen 15048
mp 15030 15036 15049
mp 50 15026 15050
intro 15051
= 113 25
imp 15053 1958
= 128 8
= 127 5
imp 15055 15056
all 15057
spec 40 17 1433
spec 15058 5 15059
spec 15054 1 15060
= 135 1
= 13905 1
spec 14 5 11293
subst 15063 13 8 15064 1433
subst 15062 42 8 15065 13941
mp 36 15061 15066
intro 15067
gen 15068
gen 15069
gen 15070
mp 47 15052 15071
intro 15072
+ 17 193
= 15074 13844
imp 15075 37
imp 38 15076
all 15077
= 11265 11297
imp 15079 104
ind 38
subst 14606 11297 1 11301 1433
subst 1792 11265 1 15082 13863
intro 15083
mp 15080 15081 15084
= 13901 9
inj 25 8
law 15087
+ 112 6
= 15089 1
subst 15090 13844 9 14843 1433
= 1 15089
addS 17 1
law 15093
refl 15074
law 15095
subst 15092 15074 13901 15094 15096
subst 13903 15074 9 15091 15097
mp 15086 15088 15098
mp 36 1433 15099
intro 15100
intro 15101
gen 15102
mp 15078 15085 15103
gen 15104
gen 15105
mp 41 15073 15106
intro 15107
+ 112 18
= 15109 1
+ 2212 5
= 15111 1
+ 5286 1
+ 17 112
+ 15114 1
= 15115 9353
spec 8548 17 8549
spec 15116 1 15117
= 15111 13
spec 6298 5 6299
refl 19
law 15121
subst 15119 18 5286 15120 15122
subst 15112 15113 31 15118 15123
= 1 15111
+ 2212 1
= 15126 9352
spec 9377 5 9378
spec 15127 1 15128
subst 15125 19 20 15129 15122
subst 15110 19 31 15124 15130
gen 15131
gen 15132
gen 15133
mp 35 15108 15134
intro 15135
+ 17 13
+ 135 17
= 1 15138
spec 9377 1 9378
spec 8547 5 15140
refl 26
law 15142
subst 15139 26 15137 15141 15143
= 15109 113
refl 20
law 15146
subst 15145 8 13 8858 15147
subst 15110 15137 26 15144 15148
subst 15112 20 26 15149 15129
gen 15150
gen 15151
gen 15152
mp 30 15136 15153
intro 15154
+ 18 193
+ 17 13844
= 15156 15157
imp 21 15158
all 15159
+ 8 0
+ 5 11297
= 15161 15162
ind 21
+ 18 0
= 15165 1
= 18 25
= 1 11265
refl 11297
law 15169
subst 15168 11297 1 11301 15170
subst 15167 1 11297 15171 2536
add0 8
law 15173
subst 15166 8 15162 15172 15174
mp 15163 15164 15175
+ 2212 6
= 15177 1
s 19
s 15111
= 15180 1
s 20
s 15109
= 15183 1
+ 17 9
+ 112 812
= 15186 113
= 1 13858
subst 15188 13844 9 14843 13874
refl 15185
law 15190
subst 15187 9 13844 15189 15191
= 1 15186
addS 17 8
law 15194
subst 15193 15185 15182 15195 15191
subst 15184 15185 15157 15192 15196
= 15180 193
refl 15179
law 15199
subst 15198 19 20 1433 15200
subst 15181 15182 15157 15197 15201
addS 18 1
law 15203
subst 15178 15179 15157 15202 15204
intro 15205
gen 15206
mp 15160 15176 15207
gen 15208
gen 15209
mp 24 15155 15210
intro 15211
= 13844 11235
imp 14 15213
all 15214
= 11297 2
ind 14
+ 0 5
= 1 15218
refl 2
law 15220
subst 15219 2 1 14626 15221
subst 14604 1 2 15222 11301
mp 15216 15217 15223
= 812 1
s 13
= 1 11238
spec 11 1 1433
spec 10 5 15228
subst 15227 11235 15226 15229 11313
= 812 193
refl 9
law 15232
subst 15231 8 13 1433 15233
subst 15225 15226 11235 15230 15234
subst 13859 9 11235 15235 14843
intro 15236
gen 15237
mp 15215 15224 15238
gen 15239
mp 16 15212 15240
intro 15241
+ 6 193
s 13844
= 15243 15244
imp 10 15245
all 15246
+ 193 0
= 15248 11298
ind 10
+ 6 0
= 15251 1
subst 13795 1 11297 15171 13820
add0 193
law 15254
subst 15252 193 11298 15253 15255
mp 15249 15250 15256
+ 168 6
= 15258 1
s 7
s 11241
= 15261 1
s 9
s 812
= 15264 193
refl 15263
law 15266
subst 15265 9 13844 15189 15267
= 15261 193
refl 15260
law 15270
subst 15269 7 9 1433 15271
subst 15262 15263 15244 15268 15272
addS 6 1
law 15274
subst 15259 15260 15244 15273 15275
intro 15276
gen 15277
mp 15247 15257 15278
gen 15279
mp 12 15242 15280
intro 15281
+ 0 193
= 15283 193
imp 3 15284
all 15285
+ 0 0
= 15287 0
ind 3
add0 0
law 15290
mp 15288 15289 15291
+ 0 6
= 15293 1
s 2
s 15218
= 15296 193
refl 15295
law 15298
subst 15297 2 1 1433 15299
addS 0 1
law 15301
subst 15294 15295 193 15300 15302
intro 15303
gen 15304
mp 15286 15292 15305
mp 4 15282 15306"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 5
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 6
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 4 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 5 result5
    (link Peanis.Theory.pa target part5.rest 6 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 3 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ (n1 + n2)) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4))) + (n1 + n2))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n0))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2))))))))) → (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ (Nat.succ n0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ (n1 + n2)) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4))) + (n1 + n2))))))))))))))) :=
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
