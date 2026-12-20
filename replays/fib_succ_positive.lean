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
= 3 4
imp 143 8
all 144
imp 145 8
imp 142 146
all 147
all 148"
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
= 375 51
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
= 419 360
imp 420 89
all 421
imp 422 89
+ 365 112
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
= 1 51
imp 446 447
all 448
= 375 0
imp 450 89
all 451
imp 452 89
imp 453 414
all 454
all 455
all 456
imp 356 89
imp 457 458
imp 459 89
imp 460 89
imp 373 461
imp 462 89
imp 463 89
imp 356 464
imp 465 89
imp 466 89
all 467
imp 468 89
imp 469 89
all 470
imp 471 89
= 341 6
imp 473 89
all 474
imp 475 89
all 476
imp 373 89
imp 418 478
imp 479 89
imp 480 89
imp 373 481
imp 482 89
imp 483 89
imp 356 484
imp 485 89
imp 486 89
all 487
imp 488 89
imp 489 89
all 490
imp 491 89
= 264 17
imp 493 89
all 494
imp 495 89
imp 496 89
imp 263 497
imp 498 89
imp 499 89
all 500
imp 501 89
all 502
all 503
imp 301 292
all 505
all 506
all 507
all 508
imp 292 89
all 510
imp 511 89
all 512
all 513
all 514
= 341 17
imp 516 89
all 517
imp 518 89
= 341 5
imp 520 89
all 521
imp 522 89
= 341 69
imp 524 89
all 525
imp 526 89
imp 523 527
imp 519 528
all 529
all 530
* 112 1
= 532 17
imp 533 89
all 534
imp 535 89
= 532 69
imp 537 89
all 538
imp 539 89
imp 536 540
all 541
all 542
all 543
imp 173 108
all 545
all 546
= 25 69
imp 548 89
all 549
imp 550 89
imp 523 551
all 552
all 553
= 8 112
imp 555 89
all 556
imp 557 89
= 59 17
imp 559 89
all 560
imp 561 89
imp 558 562
imp 523 563
all 564
imp 121 89
imp 565 566
imp 567 89
imp 568 89
imp 523 569
imp 570 89
imp 571 89
all 572
imp 573 89
all 574
all 575
imp 523 197
all 577
* 5 5
* 5 579
s 580
= 58 581
imp 582 89
all 583
imp 584 89
imp 523 585
all 586
* 112 17
* 588 59
* 148 70
= 589 590
all 591
all 592
all 593
all 594
= 341 127
imp 596 89
all 597
imp 598 89
= 8 127
imp 600 89
all 601
imp 602 89
= 59 225
imp 604 89
all 605
imp 606 89
imp 603 607
imp 523 608
all 609
= 25 112
imp 611 89
all 612
imp 613 89
* 168 225
s 615
* 616 5
* 246 225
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
imp 219 628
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
imp 523 652
all 653
= 7 112
imp 655 89
all 656
imp 657 89
* 6 127
s 659
* 660 1
* 308 17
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
imp 519 673
all 674
all 675
s 251
+ 588 5
* 677 678
+ 17 679
* 1 678
+ 681 17
* 682 246
+ 683 5
= 680 684
all 685
all 686
all 687
all 688
* 308 1
= 690 5
imp 691 89
all 692
imp 693 89
+ 225 5
= 695 314
imp 696 89
all 697
imp 698 89
imp 699 89
imp 312 700
imp 701 89
imp 694 702
imp 321 703
all 704
all 705
all 706
all 707
all 708
= 341 112
imp 710 89
all 711
imp 712 89
= 59 127
imp 714 89
all 715
imp 716 89
imp 558 717
imp 523 718
all 719
= 5 314
imp 721 89
all 722
imp 723 89
imp 724 89
imp 312 725
imp 726 89
= 169 225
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
imp 558 765
imp 720 766
imp 713 767
all 768
all 769
all 770
all 771
imp 292 603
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
imp 565 804
imp 523 805
all 806
all 807
all 808
all 809
s 231
= 419 811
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
imp 844 292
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
= 225 789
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
= 375 903
imp 904 89
all 905
imp 906 89
imp 907 414
all 908
all 909
all 910
s 223
* 912 5
s 913
= 419 914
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
imp 373 931
imp 932 89
imp 933 89
imp 356 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 939 89
all 940
imp 941 89
= 375 835
imp 943 89
all 944
imp 945 89
imp 946 414
all 947
all 948
all 949
* 226 5
s 951
= 419 952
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
imp 373 969
imp 970 89
imp 971 89
imp 356 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 977 89
all 978
imp 979 89
s 835
s 981
= 375 982
imp 983 89
all 984
imp 985 89
imp 986 414
all 987
all 988
all 989
+ 112 127
s 991
+ 992 1
s 226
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
imp 373 1014
imp 1015 89
imp 1016 89
imp 356 1017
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
= 375 739
imp 1039 89
all 1040
imp 1041 89
imp 1042 414
all 1043
all 1044
all 1045
imp 824 89
imp 1046 1047
imp 1048 89
imp 1049 89
imp 373 1050
imp 1051 89
imp 1052 89
imp 356 1053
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
= 419 343
imp 1066 89
all 1067
imp 1068 89
+ 348 112
= 17 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1069 1075
imp 1076 89
imp 1077 89
imp 457 1078
imp 1079 89
imp 1080 89
imp 373 1081
imp 1082 89
imp 1083 89
imp 356 1084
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
= 375 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 414
all 1100
all 1101
all 1102
s 912
* 1104 5
s 1105
= 419 1106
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
imp 373 1123
imp 1124 89
imp 1125 89
imp 356 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
= 375 868
imp 1135 89
all 1136
imp 1137 89
imp 1138 414
all 1139
all 1140
all 1141
s 732
* 1143 5
s 1144
= 224 1145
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
imp 373 1162
imp 1163 89
imp 1164 89
imp 356 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
s 868
= 375 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 414
all 1179
all 1180
all 1181
s 1143
* 1183 5
s 1184
= 419 1185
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
imp 373 1202
imp 1203 89
imp 1204 89
imp 356 1205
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
= 224 952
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
imp 373 1245
imp 1246 89
imp 1247 89
imp 356 1248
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
= 375 981
imp 1261 89
all 1262
imp 1263 89
imp 1264 414
all 1265
all 1266
all 1267
* 994 5
s 1269
= 224 1270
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
imp 373 1287
imp 1288 89
imp 1289 89
imp 356 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
= 419 1270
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
imp 373 1314
imp 1315 89
imp 1316 89
imp 356 1317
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
imp 1325 1364
imp 1256 1365
all 1366
all 1367
all 1368
+ 226 1
= 1370 1145
imp 1371 89
all 1372
imp 1373 89
+ 1150 225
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
= 224 1185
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
s 1174
= 375 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 414
all 1430
all 1431
all 1432
s 1183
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
imp 1325 108
imp 1256 1473
all 1474
all 1475
all 1476
imp 942 523
all 1478
imp 1134 523
all 1480
imp 1479 1481
all 1482
imp 446 523
all 1484
ind 1479
= 1 5
hyp
spec 448 1 1488
mp 446 1489 1488
refl 1
law 1491
subst 1487 1 51 1490 1492
spec 92 51 1488
subst 523 51 1 1493 1494
intro 1495
gen 1496
mp 1485 1486 1497
imp 1325 89
all 1499
spec 1064 6 1488
imp 108 523
imp 519 1502
all 1503
spec 125 51 1488
spec 1504 1 1505
spec 1503 5 1506
imp 1213 523
spec 1508 1 1488
mp 1325 1509 1488
mp 523 1507 1510
= 224 997
imp 1512 89
all 1513
imp 1514 89
+ 1002 127
= 17 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
imp 1515 1521
imp 1522 89
imp 1523 89
imp 990 1524
imp 1525 89
imp 1526 89
imp 373 1527
imp 1528 89
imp 1529 89
imp 356 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1464 108
imp 1424 1539
v n10
s 1541
= 375 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 414
all 1547
all 1548
all 1549
* 1095 5
s 1551
= 224 1552
imp 1553 89
all 1554
imp 1555 89
* 1 1552
+ 1557 127
= 17 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 1556 1563
imp 1564 89
imp 1565 89
imp 1550 1566
imp 1567 89
imp 1568 89
imp 373 1569
imp 1570 89
imp 1571 89
imp 356 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
s 1542
= 375 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 414
all 1586
all 1587
all 1588
s 1095
* 1590 5
s 1591
= 419 1592
imp 1593 89
all 1594
imp 1595 89
* 1 1592
+ 1597 112
= 17 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1596 1603
imp 1604 89
imp 1605 89
imp 1589 1606
imp 1607 89
imp 1608 89
imp 373 1609
imp 1610 89
imp 1611 89
imp 356 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1620 108
imp 1580 1621
all 1622
spec 1476 168 1488
spec 1623 1 1624
spec 1540 5 1625
mp 1325 1626 1488
mp 1538 1627 1488
mp 204 1511 1628
mp 519 1488 1629
intro 1630
gen 1631
mp 1500 1501 1632
intro 1633
dne 1634
intro 1635
gen 1636
intro 1637
gen 1638
mp 1483 1498 1639
intro 1640
= 17 0
imp 1642 89
= 112 193
imp 1644 89
all 1645
spec 198 17 1488
mp 1643 1647 1488
spec 1064 1 1488
spec 130 1 1488
+ 127 5
= 1651 1
+ 1 112
= 1 112
= 1370 1106
imp 1655 89
all 1656
imp 1657 89
+ 1111 225
= 17 1659
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
imp 1658 1664
imp 1665 89
imp 1666 89
imp 1103 1667
imp 1668 89
imp 1669 89
imp 373 1670
imp 1671 89
imp 1672 89
imp 356 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
+ 1143 1
= 1682 914
imp 1683 89
all 1684
imp 1685 89
+ 919 732
= 17 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1686 1692
imp 1693 89
imp 1694 89
imp 911 1695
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
+ 903 1
= 1710 1270
imp 1711 89
all 1712
imp 1713 89
+ 1275 739
= 17 1715
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1714 1720
imp 1721 89
imp 1722 89
imp 1268 1723
imp 1724 89
imp 1725 89
imp 373 1726
imp 1727 89
imp 1728 89
imp 356 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
= 419 997
imp 1738 89
all 1739
imp 1740 89
+ 1002 112
= 17 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
imp 1741 1747
imp 1748 89
imp 1749 89
imp 990 1750
imp 1751 89
imp 1752 89
imp 373 1753
imp 1754 89
imp 1755 89
imp 356 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
+ 5 127
= 1 1765
imp 1764 1766
imp 1737 1767
imp 1256 1768
= 375 1541
imp 1770 89
all 1771
imp 1772 89
imp 1773 414
all 1774
all 1775
all 1776
* 903 5
s 1778
= 1370 1779
imp 1780 89
all 1781
imp 1782 89
* 1 1779
+ 1784 225
= 17 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1783 1790
imp 1791 89
imp 1792 89
imp 1777 1793
imp 1794 89
imp 1795 89
imp 373 1796
imp 1797 89
imp 1798 89
imp 356 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1620 1465
imp 1580 1808
imp 1807 1809
all 1810
all 1811
spec 1471 5 1488
spec 1812 1 1813
spec 1469 112 1814
spec 1769 17 1815
mp 1061 1816 1488
= 375 732
imp 1818 89
all 1819
imp 1820 89
imp 1821 414
all 1822
all 1823
all 1824
* 246 5
s 1826
= 1710 1827
imp 1828 89
all 1829
imp 1830 89
* 1 1827
+ 1832 739
= 17 1833
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
imp 1831 1838
imp 1839 89
imp 1840 89
imp 1825 1841
imp 1842 89
imp 1843 89
imp 373 1844
imp 1845 89
imp 1846 89
imp 356 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
subst 1855 127 6 1488 1488
mp 1709 1817 1856
= 1682 1827
imp 1858 89
all 1859
imp 1860 89
+ 1832 732
= 17 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1861 1867
imp 1868 89
imp 1869 89
imp 1825 1870
imp 1871 89
imp 1872 89
imp 373 1873
imp 1874 89
imp 1875 89
imp 356 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
s 6
= 226 193
refl 223
law 1887
subst 1886 127 6 1488 1888
subst 1884 223 1885 1889 1488
mp 1681 1857 1890
refl 17
law 1892
subst 1654 17 1653 1891 1893
+ 1 127
= 128 1895
spec 15 112 1488
spec 1896 1 1897
subst 1652 1653 17 1894 1898
mp 114 1650 1899
intro 1900
mp 132 1488 1901
intro 1902
gen 1903
mp 1063 1649 1904
intro 1905
dne 1906
mp 117 1488 1907
intro 1908
gen 1909
mp 1646 1648 1910
intro 1911
dne 1912
mp 108 1488 1913
intro 1914
= 1 17
= 224 343
imp 1917 89
all 1918
imp 1919 89
+ 348 127
= 17 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 1920 1926
imp 1927 89
imp 1928 89
imp 457 1929
imp 1930 89
imp 1931 89
imp 373 1932
imp 1933 89
imp 1934 89
imp 356 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
spec 1093 5 1488
= 1370 1827
imp 1945 89
all 1946
imp 1947 89
+ 1832 225
= 17 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1948 1954
imp 1955 89
imp 1956 89
imp 1825 1957
imp 1958 89
imp 1959 89
imp 373 1960
imp 1961 89
imp 1962 89
imp 356 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
subst 1971 17 0 1488 1488
mp 1943 1944 1972
refl 5
law 1974
subst 1916 5 0 1973 1975
spec 97 1 1488
subst 204 0 5 1976 1977
mp 108 1488 1978
intro 1979
mp 1643 1915 1980
intro 1981
dne 1982
intro 1983
intro 1984
gen 1985
gen 1986
gen 1987
mp 1477 1641 1988
intro 1989
+ 225 127
s 1991
+ 1992 1
= 1993 1436
imp 1994 89
all 1995
imp 1996 89
+ 1441 1991
= 17 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1997 2003
imp 2004 89
imp 2005 89
imp 1433 2006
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
= 224 1592
imp 2021 89
all 2022
imp 2023 89
+ 1597 127
= 17 2025
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 2024 2030
imp 2031 89
imp 2032 89
imp 1589 2033
imp 2034 89
imp 2035 89
imp 373 2036
imp 2037 89
imp 2038 89
imp 356 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 1620 104
imp 2047 2048
v n11
s 2050
s 2051
= 375 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 414
all 2057
all 2058
all 2059
s 982
* 2061 5
s 2062
= 224 2063
imp 2064 89
all 2065
imp 2066 89
* 1 2063
+ 2068 127
= 17 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2067 2074
imp 2075 89
imp 2076 89
imp 2060 2077
imp 2078 89
imp 2079 89
imp 373 2080
imp 2081 89
imp 2082 89
imp 356 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
= 419 2063
imp 2092 89
all 2093
imp 2094 89
+ 2068 112
= 17 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2095 2101
imp 2102 89
imp 2103 89
imp 2060 2104
imp 2105 89
imp 2106 89
imp 373 2107
imp 2108 89
imp 2109 89
imp 356 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 104
imp 2091 2119
all 2120
spec 1260 374 1488
spec 2121 1 2122
spec 2049 18 2123
mp 1464 2124 1488
= 1682 1779
imp 2126 89
all 2127
imp 2128 89
+ 1784 732
= 17 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2129 2135
imp 2136 89
imp 2137 89
imp 1777 2138
imp 2139 89
imp 2140 89
imp 373 2141
imp 2142 89
imp 2143 89
imp 356 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
= 419 1552
imp 2153 89
all 2154
imp 2155 89
+ 1557 112
= 17 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2156 2162
imp 2163 89
imp 2164 89
imp 1550 2165
imp 2166 89
imp 2167 89
imp 373 2168
imp 2169 89
imp 2170 89
imp 356 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
+ 732 112
s 2180
+ 2181 1
= 2182 1592
imp 2183 89
all 2184
imp 2185 89
+ 1597 2180
= 17 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2186 2192
imp 2193 89
imp 2194 89
imp 1589 2195
imp 2196 89
imp 2197 89
imp 373 2198
imp 2199 89
imp 2200 89
imp 356 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2179 2209
imp 2152 2210
= 375 2050
imp 2212 89
all 2213
imp 2214 89
imp 2215 414
all 2216
all 2217
all 2218
* 981 5
s 2220
= 224 2221
imp 2222 89
all 2223
imp 2224 89
* 1 2221
+ 2226 127
= 17 2227
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
imp 2225 2232
imp 2233 89
imp 2234 89
imp 2219 2235
imp 2236 89
imp 2237 89
imp 373 2238
imp 2239 89
imp 2240 89
imp 356 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
= 375 2051
imp 2250 89
all 2251
imp 2252 89
imp 2253 414
all 2254
all 2255
all 2256
* 982 5
s 2258
= 419 2259
imp 2260 89
all 2261
imp 2262 89
* 1 2259
+ 2264 112
= 17 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 2263 2270
imp 2271 89
imp 2272 89
imp 2257 2273
imp 2274 89
imp 2275 89
imp 373 2276
imp 2277 89
imp 2278 89
imp 356 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
= 1337 2063
imp 2288 89
all 2289
imp 2290 89
+ 2068 1335
= 17 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2291 2297
imp 2298 89
imp 2299 89
imp 2060 2300
imp 2301 89
imp 2302 89
imp 373 2303
imp 2304 89
imp 2305 89
imp 356 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2287 2314
imp 2249 2315
all 2316
spec 1368 112 1488
spec 2317 17 2318
spec 2211 5 2319
mp 1397 2320 1488
mp 1424 2321 1488
mp 2020 2125 2322
intro 2323
intro 2324
intro 2325
gen 2326
gen 2327
gen 2328
gen 2329
mp 1472 1990 2330
intro 2331
= 419 1145
imp 2333 89
all 2334
imp 2335 89
+ 1150 112
= 17 2337
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
imp 2336 2342
imp 2343 89
imp 2344 89
imp 1142 2345
imp 2346 89
imp 2347 89
imp 373 2348
imp 2349 89
imp 2350 89
imp 356 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
= 993 1436
imp 2360 89
all 2361
imp 2362 89
+ 1441 991
= 17 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2363 2369
imp 2370 89
imp 2371 89
imp 1433 2372
imp 2373 89
imp 2374 89
imp 373 2375
imp 2376 89
imp 2377 89
imp 356 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2359 2387
imp 2388 89
imp 2389 89
all 2390
= 419 1779
imp 2392 89
all 2393
imp 2394 89
+ 1784 112
= 17 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2395 2401
imp 2402 89
imp 2403 89
imp 1777 2404
imp 2405 89
imp 2406 89
imp 373 2407
imp 2408 89
imp 2409 89
imp 356 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
= 993 1592
imp 2419 89
all 2420
imp 2421 89
+ 1597 991
= 17 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2422 2428
imp 2429 89
imp 2430 89
imp 1589 2431
imp 2432 89
imp 2433 89
imp 373 2434
imp 2435 89
imp 2436 89
imp 356 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2418 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 1213 2451
spec 1033 17 1488
spec 2452 1 2453
mp 1325 2454 1488
+ 112 225
s 2456
+ 2457 1
= 2458 1592
imp 2459 89
all 2460
imp 2461 89
+ 1597 2456
= 17 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2462 2468
imp 2469 89
imp 2470 89
imp 1589 2471
imp 2472 89
imp 2473 89
imp 373 2474
imp 2475 89
imp 2476 89
imp 356 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
= 224 1779
imp 2486 89
all 2487
imp 2488 89
+ 1784 127
= 17 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 2489 2495
imp 2496 89
imp 2497 89
imp 1777 2498
imp 2499 89
imp 2500 89
imp 373 2501
imp 2502 89
imp 2503 89
imp 356 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2418 104
imp 2512 2513
= 419 2221
imp 2515 89
all 2516
imp 2517 89
+ 2226 112
= 17 2519
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
imp 2518 2524
imp 2525 89
imp 2526 89
imp 2219 2527
imp 2528 89
imp 2529 89
imp 373 2530
imp 2531 89
imp 2532 89
imp 356 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 104
imp 2249 2542
all 2543
spec 1260 112 1488
spec 2544 1 2545
spec 2514 17 2546
mp 2359 1488 1488
intro 2548
intro 2549
mp 2388 1488 2550
intro 2551
dne 2552
mp 2359 2547 2553
mp 1397 2554 1488
mp 2386 1488 1488
intro 2556
intro 2557
mp 2388 1488 2558
intro 2559
dne 2560
subst 2485 1 17 2555 2561
mp 2020 1488 2562
intro 2563
gen 2564
mp 2391 2455 2565
intro 2566
dne 2567
intro 2568
intro 2569
gen 2570
gen 2571
gen 2572
mp 1369 2332 2573
intro 2574
spec 1332 1 1488
mp 1260 1488 1488
intro 2577
intro 2578
mp 1331 2576 2579
intro 2580
dne 2581
gen 2582
mp 1334 2575 2583
intro 2584
imp 1764 104
imp 1538 2586
all 2587
all 2588
imp 2589 89
imp 1329 2590
imp 2591 89
imp 1332 2592
all 2593
imp 1092 104
imp 1943 2595
all 2596
all 2597
= 224 360
imp 2599 89
all 2600
imp 2601 89
+ 365 127
= 17 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2602 2608
imp 2609 89
imp 2610 89
imp 418 2611
imp 2612 89
imp 2613 89
imp 373 2614
imp 2615 89
imp 2616 89
imp 356 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 446 104
imp 2625 2626
all 2627
all 2628
imp 2629 89
imp 2598 2630
imp 2631 89
ind 1332
= 17 1
spec 1093 1 1488
mp 1092 2635 1488
subst 1487 1 0 2636 1492
mp 1943 1944 1488
subst 2634 0 1 2637 2638
intro 2639
intro 2640
gen 2641
gen 2642
mp 2598 1488 2643
spec 448 5 1488
mp 2625 2645 1488
subst 2634 51 1 1493 2646
intro 2647
intro 2648
gen 2649
gen 2650
mp 2629 2644 2651
intro 2652
mp 2632 2633 2653
mp 1329 1488 1488
intro 2655
intro 2656
mp 1331 1488 2657
intro 2658
dne 2659
mp 1329 1488 2660
= 112 8
imp 2662 89
imp 2179 2663
imp 2664 89
imp 2665 89
imp 2512 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2287 1215
imp 2674 89
imp 2675 89
imp 2249 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 1464 2684
spec 1228 17 1488
spec 2685 5 2686
mp 1538 2687 1488
= 112 17
v n12
= 375 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 414
all 2695
all 2696
all 2697
* 1174 5
s 2699
= 224 2700
imp 2701 89
all 2702
imp 2703 89
* 1 2700
+ 2705 127
= 17 2706
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2704 2711
imp 2712 89
imp 2713 89
imp 2698 2714
imp 2715 89
imp 2716 89
imp 373 2717
imp 2718 89
imp 2719 89
imp 356 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
s 2690
= 375 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 414
all 2734
all 2735
all 2736
* 1425 5
s 2738
= 419 2739
imp 2740 89
all 2741
imp 2742 89
* 1 2739
+ 2744 112
= 17 2745
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
imp 2743 2750
imp 2751 89
imp 2752 89
imp 2737 2753
imp 2754 89
imp 2755 89
imp 373 2756
imp 2757 89
imp 2758 89
imp 356 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
= 127 8
imp 2768 89
imp 2767 2769
imp 2770 89
imp 2771 89
imp 2728 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
= 1370 1592
imp 2780 89
all 2781
imp 2782 89
+ 1597 225
= 17 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2783 2789
imp 2790 89
imp 2791 89
imp 1589 2792
imp 2793 89
imp 2794 89
imp 373 2795
imp 2796 89
imp 2797 89
imp 356 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
v n13
= 375 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 414
all 2812
all 2813
all 2814
* 1542 5
s 2816
= 224 2817
imp 2818 89
all 2819
imp 2820 89
* 1 2817
+ 2822 127
= 17 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2821 2828
imp 2829 89
imp 2830 89
imp 2815 2831
imp 2832 89
imp 2833 89
imp 373 2834
imp 2835 89
imp 2836 89
imp 356 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
s 2807
= 375 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 414
all 2851
all 2852
all 2853
* 1581 5
s 2855
= 419 2856
imp 2857 89
all 2858
imp 2859 89
* 1 2856
+ 2861 112
= 17 2862
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 2860 2867
imp 2868 89
imp 2869 89
imp 2854 2870
imp 2871 89
imp 2872 89
imp 373 2873
imp 2874 89
imp 2875 89
imp 356 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 1215
imp 2885 89
imp 2886 89
imp 2845 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2118 2895
spec 1228 127 1488
spec 2896 17 2897
mp 2806 2898 1488
= 127 112
= 225 127
= 732 1
+ 112 17
= 1335 1
= 1 225
refl 127
law 2906
subst 2905 127 8 1488 2907
= 1653 18
= 1 127
= 1682 2700
imp 2911 89
all 2912
imp 2913 89
+ 2705 732
= 17 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 2914 2920
imp 2921 89
imp 2922 89
imp 2698 2923
imp 2924 89
imp 2925 89
imp 373 2926
imp 2927 89
imp 2928 89
imp 356 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
= 1710 2817
imp 2938 89
all 2939
imp 2940 89
+ 2822 739
= 17 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 2941 2947
imp 2948 89
imp 2949 89
imp 2815 2950
imp 2951 89
imp 2952 89
imp 373 2953
imp 2954 89
imp 2955 89
imp 356 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
= 419 2817
imp 2965 89
all 2966
imp 2967 89
+ 2822 112
= 17 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2968 2974
imp 2975 89
imp 2976 89
imp 2815 2977
imp 2978 89
imp 2979 89
imp 373 2980
imp 2981 89
imp 2982 89
imp 356 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
= 127 1
imp 2991 2992
imp 2964 2993
v n14
= 375 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 414
all 3000
all 3001
all 3002
* 2051 5
s 3004
= 224 3005
imp 3006 89
all 3007
imp 3008 89
* 1 3005
+ 3010 127
= 17 3011
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 3009 3016
imp 3017 89
imp 3018 89
imp 3003 3019
imp 3020 89
imp 3021 89
imp 373 3022
imp 3023 89
imp 3024 89
imp 356 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
= 419 3005
imp 3034 89
all 3035
imp 3036 89
+ 3010 112
= 17 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 3037 3043
imp 3044 89
imp 3045 89
imp 3003 3046
imp 3047 89
imp 3048 89
imp 373 3049
imp 3050 89
imp 3051 89
imp 356 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 104
imp 3033 3061
all 3062
all 3063
s 2995
= 375 3065
imp 3066 89
all 3067
imp 3068 89
imp 3069 414
all 3070
all 3071
all 3072
* 2052 5
s 3074
= 224 3075
imp 3076 89
all 3077
imp 3078 89
* 1 3075
+ 3080 127
= 17 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3079 3086
imp 3087 89
imp 3088 89
imp 3073 3089
imp 3090 89
imp 3091 89
imp 373 3092
imp 3093 89
imp 3094 89
imp 356 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
= 419 3075
imp 3104 89
all 3105
imp 3106 89
+ 3080 112
= 17 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3107 3113
imp 3114 89
imp 3115 89
imp 3073 3116
imp 3117 89
imp 3118 89
imp 373 3119
imp 3120 89
imp 3121 89
imp 356 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 104
imp 3103 3131
all 3132
all 3133
imp 3134 89
imp 3064 3135
mp 3064 1488 1488
intro 3137
intro 3138
mp 3136 1488 3139
intro 3140
dne 3141
spec 3063 112 3142
spec 2994 5 3143
mp 2937 3144 1488
mp 2728 3145 1488
refl 112
law 3147
subst 2910 112 5 3146 3148
= 25 18
= 1370 2739
imp 3151 89
all 3152
imp 3153 89
+ 2744 225
= 17 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3154 3160
imp 3161 89
imp 3162 89
imp 2737 3163
imp 3164 89
imp 3165 89
imp 373 3166
imp 3167 89
imp 3168 89
imp 356 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
= 1682 2856
imp 3178 89
all 3179
imp 3180 89
+ 2861 732
= 17 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3181 3187
imp 3188 89
imp 3189 89
imp 2854 3190
imp 3191 89
imp 3192 89
imp 373 3193
imp 3194 89
imp 3195 89
imp 356 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
= 112 1
imp 2884 3205
imp 3204 3206
mp 3134 1488 1488
intro 3208
intro 3209
mp 3136 1488 3210
intro 3211
dne 3212
spec 3133 17 3213
spec 3207 1 3214
mp 3177 3215 1488
mp 2767 3216 1488
subst 1654 17 1 3217 1893
refl 8
law 3219
subst 3150 1 17 3218 3220
subst 2909 5 112 3149 3221
subst 2904 8 127 2908 3222
subst 2902 2903 127 3223 1488
intro 3224
mp 2768 1488 1488
intro 3226
intro 3227
mp 2770 1488 3228
intro 3229
dne 3230
mp 2768 3225 3231
intro 3232
mp 2767 1488 1488
intro 3234
intro 3235
mp 2770 1488 3236
intro 3237
dne 3238
mp 2767 3233 3239
intro 3240
mp 2771 1488 1488
intro 3242
intro 3243
mp 2773 1488 3244
intro 3245
dne 3246
mp 2771 3241 3247
intro 3248
mp 2728 1488 1488
intro 3250
intro 3251
mp 2773 1488 3252
intro 3253
dne 3254
mp 2728 3249 3255
intro 3256
mp 2774 3257 1488
mp 2901 1488 3258
intro 3259
gen 3260
mp 2776 1488 3261
intro 3262
dne 3263
mp 2900 1488 3264
intro 3265
gen 3266
mp 2779 2899 3267
intro 3268
dne 3269
intro 3270
mp 2662 1488 1488
intro 3272
intro 3273
mp 2664 1488 3274
intro 3275
dne 3276
mp 2662 3271 3277
intro 3278
mp 2179 1488 1488
intro 3280
intro 3281
mp 2664 1488 3282
intro 3283
dne 3284
mp 2179 3279 3285
intro 3286
mp 2665 1488 1488
intro 3288
intro 3289
mp 2667 1488 3290
intro 3291
dne 3292
mp 2665 3287 3293
intro 3294
mp 2512 1488 1488
intro 3296
intro 3297
mp 2667 1488 3298
intro 3299
dne 3300
mp 2512 3295 3301
intro 3302
mp 2668 3303 1488
mp 2689 1488 3304
intro 3305
gen 3306
mp 2670 1488 3307
intro 3308
dne 3309
mp 37 1488 3310
intro 3311
gen 3312
mp 2673 2688 3313
intro 3314
dne 3315
intro 3316
intro 3317
gen 3318
gen 3319
mp 2589 2661 3320
intro 3321
intro 3322
gen 3323
mp 2594 2654 3324
mp 1333 2585 3325
intro 3326
imp 2673 89
imp 2287 2769
imp 3329 89
imp 3330 89
imp 2249 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
* 226 17
s 3340
= 7 3341
imp 3342 89
all 3343
imp 3344 89
* 1 3341
+ 3346 5
= 112 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3345 3352
imp 3353 89
imp 3354 89
all 3355
= 225 285
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 283 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
all 3366
spec 514 5 1488
spec 3367 1 3368
spec 512 112 3369
= 225 8
imp 3371 89
imp 2767 3372
imp 3373 89
imp 3374 89
imp 2728 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
* 1183 112
s 3384
= 7 3385
imp 3386 89
all 3387
imp 3388 89
* 1 3385
+ 3390 5
= 127 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 3389 3396
imp 3397 89
imp 3398 89
all 3399
imp 892 89
all 3401
imp 3402 89
= 732 285
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 283 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
all 3413
spec 514 17 1488
spec 3414 5 3415
spec 3403 223 3416
= 732 8
imp 3418 89
imp 2884 3419
imp 3420 89
imp 3421 89
imp 2845 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
= 1370 2700
imp 3431 89
all 3432
imp 3433 89
+ 2705 225
= 17 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 3434 3440
imp 3441 89
imp 3442 89
imp 2698 3443
imp 3444 89
imp 3445 89
imp 373 3446
imp 3447 89
imp 3448 89
imp 356 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
= 225 25
imp 3458 89
imp 2767 3459
imp 3460 89
imp 3461 89
imp 3457 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
spec 3428 5 1488
spec 3465 1 1488
= 225 349
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 347 3474
imp 3475 89
= 225 366
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 364 3481
imp 3482 89
= 835 314
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 312 3488
imp 3489 89
= 835 387
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
imp 385 3495
imp 3496 89
= 835 405
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 403 3502
imp 3503 89
imp 3497 3504
imp 3490 3505
imp 1773 3506
all 3507
all 3508
all 3509
= 225 2396
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 2395 3515
imp 3516 89
imp 3517 89
imp 3510 3518
imp 3519 89
imp 3520 89
imp 3483 3521
imp 3522 89
imp 3523 89
imp 3476 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
spec 2247 112 1488
* 51 112
s 3531
= 341 3532
imp 3533 89
all 3534
imp 3535 89
* 1 3532
+ 3537 0
= 127 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3536 3543
imp 3544 89
* 357 112
s 3546
= 358 3547
imp 3548 89
all 3549
imp 3550 89
* 1 3547
+ 3552 51
= 127 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3551 3558
imp 3559 89
* 246 732
s 3561
= 169 3562
imp 3563 89
all 3564
imp 3565 89
* 1 3562
+ 3567 17
= 739 3568
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3566 3573
imp 3574 89
* 374 732
s 3576
= 7 3577
imp 3578 89
all 3579
imp 3580 89
* 1 3577
+ 3582 5
= 739 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3581 3588
imp 3589 89
* 397 732
s 3591
= 396 3592
imp 3593 89
all 3594
imp 3595 89
* 1 3592
+ 3597 18
= 739 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3596 3603
imp 3604 89
imp 3590 3605
imp 3575 3606
imp 1138 3607
all 3608
all 3609
all 3610
* 1143 112
s 3612
= 169 3613
imp 3614 89
all 3615
imp 3616 89
* 1 3613
+ 3618 17
= 127 3619
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 3617 3624
imp 3625 89
imp 3626 89
imp 3611 3627
imp 3628 89
imp 3629 89
imp 3560 3630
imp 3631 89
imp 3632 89
imp 3545 3633
imp 3634 89
spec 3527 17 1488
mp 3545 1488 1488
mp 3560 1488 1488
+ 912 1
= 3639 1581
imp 3640 89
all 3641
imp 3642 89
* 223 739
s 3644
= 419 3645
imp 3646 89
all 3647
imp 3648 89
* 1 3645
+ 3650 112
= 835 3651
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 3649 3656
imp 3657 89
* 912 739
s 3659
= 7 3660
imp 3661 89
all 3662
imp 3663 89
* 1 3660
+ 3665 5
= 835 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3664 3671
imp 3672 89
s 135
+ 3674 1
* 1104 739
s 3676
= 3675 3677
imp 3678 89
all 3679
imp 3680 89
* 1 3677
+ 3682 135
= 835 3683
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 3681 3688
imp 3689 89
imp 3673 3690
imp 3658 3691
imp 3643 3692
+ 994 1
= 3694 2052
imp 3695 89
all 3696
imp 3697 89
* 226 835
s 3699
= 169 3700
imp 3701 89
all 3702
imp 3703 89
* 1 3700
+ 3705 17
= 868 3706
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
imp 3704 3711
imp 3712 89
* 994 835
s 3714
= 7 3715
imp 3716 89
all 3717
imp 3718 89
* 1 3715
+ 3720 5
= 868 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3719 3726
imp 3727 89
* 995 835
s 3729
= 396 3730
imp 3731 89
all 3732
imp 3733 89
* 1 3730
+ 3735 18
= 868 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3734 3741
imp 3742 89
imp 3728 3743
imp 3713 3744
imp 3698 3745
all 3746
s 2729
= 375 3748
imp 3749 89
all 3750
imp 3751 89
* 246 868
s 3753
= 169 3754
imp 3755 89
all 3756
imp 3757 89
* 1 3754
+ 3759 17
= 1541 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 3758 3765
imp 3766 89
* 374 868
s 3768
= 7 3769
imp 3770 89
all 3771
imp 3772 89
* 1 3769
+ 3774 5
= 1541 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3773 3780
imp 3781 89
* 397 868
s 3783
= 396 3784
imp 3785 89
all 3786
imp 3787 89
* 1 3784
+ 3789 18
= 1541 3790
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
imp 3788 3795
imp 3796 89
imp 3782 3797
imp 3767 3798
imp 3752 3799
all 3800
all 3801
spec 3802 17 1488
spec 3747 5 3803
spec 3693 1 3804
+ 868 1
= 3806 1425
imp 3807 89
all 3808
imp 3809 89
= 3639 1541
imp 3811 89
all 3812
imp 3813 89
+ 1541 1
= 3815 5
imp 3816 89
all 3817
imp 3818 89
= 3639 5
imp 3820 89
all 3821
imp 3822 89
imp 3819 3823
imp 3814 3824
= 3694 17
imp 3826 89
all 3827
imp 3828 89
= 3694 5
imp 3830 89
all 3831
imp 3832 89
imp 108 3833
imp 3829 3834
all 3835
s 168
spec 125 3837 1488
spec 3836 835 3838
spec 3825 982 3839
mp 1138 3840 1488
+ 1174 1
= 3842 1425
imp 3843 89
all 3844
imp 3845 89
= 3806 1174
imp 3847 89
all 3848
imp 3849 89
= 3815 1542
imp 3851 89
all 3852
imp 3853 89
+ 1542 1
= 3855 5
imp 3856 89
all 3857
imp 3858 89
imp 3859 3819
imp 3854 3860
+ 2050 1
= 3862 17
imp 3863 89
all 3864
imp 3865 89
= 3862 5
imp 3867 89
all 3868
imp 3869 89
imp 108 3870
imp 3866 3871
all 3872
spec 125 835 1488
spec 3873 981 3874
spec 3861 982 3875
spec 102 835 1488
mp 3850 3876 3877
= 3842 1174
imp 3879 89
all 3880
imp 3881 89
= 3855 1542
imp 3883 89
all 3884
imp 3885 89
imp 3859 3859
imp 3886 3887
+ 2051 1
= 3889 17
imp 3890 89
all 3891
imp 3892 89
= 3889 5
imp 3894 89
all 3895
imp 3896 89
imp 108 3897
imp 3893 3898
all 3899
spec 125 981 1488
spec 3900 981 3901
spec 3888 982 3902
spec 92 981 1488
mp 3882 3903 3904
spec 102 981 1488
mp 3846 3905 3906
mp 3846 3878 3907
mp 3810 3841 3908
mp 1429 3805 3909
mp 3575 3910 1488
mp 3590 3911 1488
intro 3912
intro 3913
intro 3914
gen 3915
gen 3916
gen 3917
mp 3611 1488 3918
mp 3626 3919 1488
intro 3920
mp 3629 3638 3921
intro 3922
mp 3632 3637 3923
intro 3924
mp 3635 3636 3925
intro 3926
mp 3529 3530 3927
intro 3928
mp 2249 1488 3929
imp 1546 3506
all 3931
all 3932
all 3933
= 169 1552
imp 3935 89
all 3936
imp 3937 89
+ 1557 17
= 225 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3938 3944
imp 3945 89
imp 3946 89
imp 3934 3947
imp 3948 89
imp 3949 89
imp 3483 3950
imp 3951 89
imp 3952 89
imp 3476 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
spec 2285 112 1488
imp 1178 3607
all 3960
all 3961
all 3962
imp 3963 3399
imp 3964 89
imp 3965 89
imp 3560 3966
imp 3967 89
imp 3968 89
imp 3545 3969
imp 3970 89
spec 3956 17 1488
= 3639 1542
imp 3973 89
all 3974
imp 3975 89
imp 3859 3823
imp 3976 3977
spec 3836 981 3838
spec 3978 982 3979
mp 1178 3980 1488
mp 3846 3981 3906
mp 1429 3805 3982
mp 3575 3983 1488
mp 3590 3984 1488
intro 3985
intro 3986
intro 3987
gen 3988
gen 3989
gen 3990
mp 3963 1488 3991
mp 3398 3992 1488
intro 3993
mp 3965 3638 3994
intro 3995
mp 3968 3637 3996
intro 3997
mp 3971 3972 3998
intro 3999
mp 3958 3959 4000
intro 4001
mp 2287 1488 4002
* 1434 112
s 4004
= 396 4005
imp 4006 89
all 4007
imp 4008 89
* 1 4005
+ 4010 18
= 127 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 4009 4016
imp 4017 89
= 1370 4005
imp 4019 89
all 4020
imp 4021 89
+ 4010 225
= 127 4023
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
imp 4022 4028
imp 4029 89
* 1590 127
s 4031
= 1682 4032
imp 4033 89
all 4034
imp 4035 89
* 1 4032
+ 4037 732
= 225 4038
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 4036 4043
imp 4044 89
= 7 4032
imp 4046 89
all 4047
imp 4048 89
+ 4037 5
= 225 4050
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 4049 4055
imp 4056 89
= 225 1
imp 4057 4058
imp 4045 4059
* 2061 225
s 4061
= 169 4062
imp 4063 89
all 4064
imp 4065 89
* 1 4062
+ 4067 17
= 732 4068
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
imp 4066 4073
imp 4074 89
= 7 4062
imp 4076 89
all 4077
imp 4078 89
+ 4067 5
= 732 4080
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
imp 4079 4085
imp 4086 89
imp 4087 104
imp 4075 4088
all 4089
= 7 3562
imp 4091 89
all 4092
imp 4093 89
+ 3567 5
= 739 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 4094 4100
imp 4101 89
imp 4102 104
imp 3575 4103
all 4104
all 4105
= 835 326
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 325 4111
imp 4112 89
imp 4113 104
imp 3490 4114
all 4115
all 4116
all 4117
spec 339 112 1488
spec 4118 17 4119
spec 4106 994 4120
spec 4090 127 4121
spec 4060 8 4122
mp 4030 4123 1488
+ 1183 1
= 4125 1183
imp 4126 89
all 4127
imp 4128 89
+ 1095 1
= 4130 1095
imp 4131 89
all 4132
imp 4133 89
* 903 127
s 4135
= 419 4136
imp 4137 89
all 4138
imp 4139 89
* 1 4136
+ 4141 112
= 225 4142
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
imp 4140 4147
imp 4148 89
* 1095 127
s 4150
= 7 4151
imp 4152 89
all 4153
imp 4154 89
* 1 4151
+ 4156 5
= 225 4157
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 4155 4162
imp 4163 89
= 3675 4032
imp 4165 89
all 4166
imp 4167 89
+ 4037 135
= 225 4169
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 4168 4174
imp 4175 89
imp 4164 4176
imp 4149 4177
imp 4134 4178
+ 982 1
= 4180 982
imp 4181 89
all 4182
imp 4183 89
* 981 225
s 4185
= 169 4186
imp 4187 89
all 4188
imp 4189 89
* 1 4186
+ 4191 17
= 732 4192
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 4190 4197
imp 4198 89
* 982 225
s 4200
= 7 4201
imp 4202 89
all 4203
imp 4204 89
* 1 4201
+ 4206 5
= 732 4207
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
imp 4205 4212
imp 4213 89
= 396 4062
imp 4215 89
all 4216
imp 4217 89
+ 4067 18
= 732 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4218 4224
imp 4225 89
imp 4214 4226
imp 4199 4227
imp 4184 4228
all 4229
imp 1429 3607
all 4231
all 4232
spec 4233 225 1488
spec 4230 5 4234
spec 4179 1 4235
spec 92 994 1488
mp 4129 4236 4237
mp 3626 4238 1488
mp 3398 4239 1488
mp 4018 4124 4240
mp 2768 4003 4241
intro 4242
mp 3330 3930 4243
intro 4244
mp 3333 3469 4245
intro 4246
mp 3467 3468 4247
intro 4248
mp 3430 1488 4249
intro 4250
gen 4251
mp 3400 3417 4252
intro 4253
dne 4254
mp 3383 1488 4255
intro 4256
gen 4257
mp 3356 3370 4258
intro 4259
dne 4260
intro 4261
mp 1119 1488 1488
intro 4263
intro 4264
mp 1121 1488 4265
intro 4266
dne 4267
mp 1119 4262 4268
intro 4269
mp 1103 1488 1488
intro 4271
intro 4272
mp 1121 1488 4273
intro 4274
dne 4275
mp 1103 4270 4276
intro 4277
mp 1122 1488 1488
intro 4279
intro 4280
mp 1124 1488 4281
intro 4282
dne 4283
mp 1122 4278 4284
intro 4285
mp 373 1488 1488
intro 4287
intro 4288
mp 1124 1488 4289
intro 4290
dne 4291
mp 373 4286 4292
intro 4293
mp 1125 1488 1488
intro 4295
intro 4296
mp 1127 1488 4297
intro 4298
dne 4299
mp 1125 4294 4300
intro 4301
mp 356 1488 1488
intro 4303
intro 4304
mp 1127 1488 4305
intro 4306
dne 4307
mp 356 4302 4308
intro 4309
mp 1128 4310 1488
mp 3339 1488 4311
intro 4312
gen 4313
mp 1130 1488 4314
intro 4315
dne 4316
mp 3328 1488 4317
intro 4318
gen 4319
mp 1133 1488 4320
intro 4321
dne 4322
intro 4323
gen 4324
gen 4325
mp 1229 3327 4326
intro 4327
= 5 0
* 51 17
s 4330
= 224 4331
imp 4332 89
all 4333
imp 4334 89
* 1 4331
+ 4336 127
= 112 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 4335 4342
imp 4343 89
= 7 4331
imp 4345 89
all 4346
imp 4347 89
+ 4336 5
= 112 4349
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 4348 4354
imp 4355 89
imp 4356 3205
imp 4344 4357
= 169 3532
imp 4359 89
all 4360
imp 4361 89
+ 3537 17
= 127 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 4362 4368
imp 4369 89
= 7 3532
imp 4371 89
all 4372
imp 4373 89
+ 3537 5
= 127 4375
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
imp 4374 4380
imp 4381 89
imp 4382 104
imp 4370 4383
all 4384
= 732 314
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 312 4390
imp 4391 89
= 732 326
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
imp 325 4397
imp 4398 89
imp 4399 104
imp 4392 4400
all 4401
all 4402
all 4403
spec 339 5 1488
spec 4404 1 4405
spec 337 0 4406
spec 4385 17 4407
spec 4358 0 4408
mp 1077 4409 1488
mp 356 4410 1488
intro 4411
mp 1077 1488 1488
intro 4413
intro 4414
mp 1079 1488 4415
intro 4416
dne 4417
mp 1077 4412 4418
intro 4419
mp 457 1488 1488
intro 4421
intro 4422
mp 1079 1488 4423
intro 4424
dne 4425
mp 457 4420 4426
intro 4427
mp 1080 1488 1488
intro 4429
intro 4430
mp 1082 1488 4431
intro 4432
dne 4433
mp 1080 4428 4434
intro 4435
mp 1082 1488 4289
intro 4437
dne 4438
mp 373 4436 4439
intro 4440
mp 1083 1488 1488
intro 4442
intro 4443
mp 1085 1488 4444
intro 4445
dne 4446
mp 1083 4441 4447
intro 4448
mp 1085 1488 4305
intro 4450
dne 4451
mp 356 4449 4452
intro 4453
mp 1086 4454 1488
mp 1642 1488 4455
intro 4456
gen 4457
mp 1088 1488 4458
intro 4459
dne 4460
mp 4329 1488 4461
intro 4462
gen 4463
mp 1091 1488 4464
intro 4465
dne 4466
intro 4467
gen 4468
mp 1094 4328 4469
intro 4470
imp 1064 1037
all 4472
imp 1092 89
all 4474
imp 4475 89
ind 1064
spec 4474 0 1488
mp 472 4478 1488
intro 4479
mp 4476 4477 4480
spec 1037 1 1488
intro 4482
gen 4483
mp 4473 4481 4484
mp 1065 4471 4485
intro 4486
imp 1134 89
all 4488
imp 4489 89
imp 1037 4490
all 4491
imp 446 89
all 4493
imp 4494 89
ind 1037
spec 4493 51 1488
mp 492 4497 1488
intro 4498
mp 4495 4496 4499
imp 1764 89
all 4501
imp 4502 89
imp 2391 89
imp 1325 4504
spec 1033 5 1488
spec 4505 1 4506
mp 942 4507 1488
imp 1464 89
all 4509
imp 4510 89
spec 4509 13 1488
mp 1025 1488 1488
intro 4513
intro 4514
mp 1027 1488 4515
intro 4516
dne 4517
mp 1025 4512 4518
intro 4519
mp 4511 1488 4520
intro 4521
gen 4522
mp 1030 4508 4523
intro 4524
dne 4525
mp 4503 1488 4526
intro 4527
gen 4528
mp 1036 1488 4529
intro 4530
dne 4531
intro 4532
gen 4533
mp 4492 4500 4534
mp 1038 4487 4535
intro 4536
= 2458 1436
imp 4538 89
all 4539
imp 4540 89
+ 1441 2456
= 17 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4541 4547
imp 4548 89
imp 4549 89
imp 1433 4550
imp 4551 89
imp 4552 89
imp 373 4553
imp 4554 89
imp 4555 89
imp 356 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
imp 2359 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
+ 112 732
s 4571
+ 4572 1
= 4573 1592
imp 4574 89
all 4575
imp 4576 89
+ 1597 4571
= 17 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4577 4583
imp 4584 89
imp 4585 89
imp 1589 4586
imp 4587 89
imp 4588 89
imp 373 4589
imp 4590 89
imp 4591 89
imp 356 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
imp 2418 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
+ 112 739
s 4607
+ 4608 1
= 4609 2063
imp 4610 89
all 4611
imp 4612 89
+ 2068 4607
= 17 4614
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 4613 4619
imp 4620 89
imp 4621 89
imp 2060 4622
imp 4623 89
imp 4624 89
imp 373 4625
imp 4626 89
imp 4627 89
imp 356 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 2541 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
spec 4640 1 1488
= 127 349
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 347 4648
imp 4649 89
= 127 366
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 364 4655
imp 4656 89
= 739 314
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 312 4662
imp 4663 89
= 739 387
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 385 4669
imp 4670 89
= 739 405
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 403 4676
imp 4677 89
imp 4671 4678
imp 4664 4679
imp 1138 4680
all 4681
all 4682
all 4683
= 169 1145
imp 4685 89
all 4686
imp 4687 89
+ 1150 17
= 127 4689
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 4688 4694
imp 4695 89
imp 4696 89
imp 4684 4697
imp 4698 89
imp 4699 89
imp 4657 4700
imp 4701 89
imp 4702 89
imp 4650 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
spec 2416 17 1488
= 341 4331
imp 4710 89
all 4711
imp 4712 89
+ 4336 0
= 112 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 4713 4719
imp 4720 89
* 357 17
s 4722
= 358 4723
imp 4724 89
all 4725
imp 4726 89
* 1 4723
+ 4728 51
= 112 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 4727 4734
imp 4735 89
= 169 619
imp 4737 89
all 4738
imp 4739 89
* 1 619
+ 4741 17
= 732 4742
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
imp 4740 4747
imp 4748 89
* 374 225
s 4750
= 7 4751
imp 4752 89
all 4753
imp 4754 89
* 1 4751
+ 4756 5
= 732 4757
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 4755 4762
imp 4763 89
* 397 225
s 4765
= 396 4766
imp 4767 89
all 4768
imp 4769 89
* 1 4766
+ 4771 18
= 732 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 4770 4777
imp 4778 89
imp 4764 4779
imp 4749 4780
imp 946 4781
all 4782
all 4783
all 4784
imp 4785 3355
imp 4786 89
imp 4787 89
imp 4736 4788
imp 4789 89
imp 4790 89
imp 4721 4791
imp 4792 89
spec 4706 5 1488
mp 4721 1488 1488
mp 4736 1488 1488
= 3639 1174
imp 4797 89
all 4798
imp 4799 89
* 223 732
s 4801
= 419 4802
imp 4803 89
all 4804
imp 4805 89
* 1 4802
+ 4807 112
= 739 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4806 4813
imp 4814 89
* 912 732
s 4816
= 7 4817
imp 4818 89
all 4819
imp 4820 89
* 1 4817
+ 4822 5
= 739 4823
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
imp 4821 4828
imp 4829 89
* 1104 732
s 4831
= 3675 4832
imp 4833 89
all 4834
imp 4835 89
* 1 4832
+ 4837 135
= 739 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4836 4843
imp 4844 89
imp 4830 4845
imp 4815 4846
imp 4800 4847
= 3694 1542
imp 4849 89
all 4850
imp 4851 89
* 226 739
s 4853
= 169 4854
imp 4855 89
all 4856
imp 4857 89
* 1 4854
+ 4859 17
= 835 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4858 4865
imp 4866 89
* 994 739
s 4868
= 7 4869
imp 4870 89
all 4871
imp 4872 89
* 1 4869
+ 4874 5
= 835 4875
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
imp 4873 4880
imp 4881 89
* 995 739
s 4883
= 396 4884
imp 4885 89
all 4886
imp 4887 89
* 1 4884
+ 4889 18
= 835 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4888 4895
imp 4896 89
imp 4882 4897
imp 4867 4898
imp 4852 4899
all 4900
* 246 835
s 4902
= 169 4903
imp 4904 89
all 4905
imp 4906 89
* 1 4903
+ 4908 17
= 868 4909
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 4907 4914
imp 4915 89
* 374 835
s 4917
= 7 4918
imp 4919 89
all 4920
imp 4921 89
* 1 4918
+ 4923 5
= 868 4924
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 4922 4929
imp 4930 89
* 397 835
s 4932
= 396 4933
imp 4934 89
all 4935
imp 4936 89
* 1 4933
+ 4938 18
= 868 4939
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
imp 4937 4944
imp 4945 89
imp 4931 4946
imp 4916 4947
imp 2253 4948
all 4949
all 4950
spec 4951 17 1488
spec 4901 5 4952
spec 4848 1 4953
+ 835 1
= 4955 981
imp 4956 89
all 4957
imp 4958 89
= 3639 868
imp 4960 89
all 4961
imp 4962 89
= 3806 5
imp 4964 89
all 4965
imp 4966 89
imp 4967 3823
imp 4963 4968
spec 3836 739 3838
spec 4969 903 4970
mp 946 4971 1488
spec 102 739 1488
mp 4959 4972 4973
mp 1264 4954 4974
mp 4749 4975 1488
mp 4764 4976 1488
intro 4977
intro 4978
intro 4979
gen 4980
gen 4981
gen 4982
mp 4785 1488 4983
mp 3354 4984 1488
intro 4985
mp 4787 4796 4986
intro 4987
mp 4790 4795 4988
intro 4989
mp 4793 4794 4990
intro 4991
mp 4708 4709 4992
intro 4993
mp 2418 1488 4994
= 169 1425
imp 4996 89
all 4997
imp 4998 89
imp 748 292
imp 4999 5000
all 5001
all 5002
imp 5003 89
imp 4585 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
= 169 1581
imp 5012 89
all 5013
imp 5014 89
imp 5015 845
all 5016
all 5017
imp 5018 89
imp 2103 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 877 292
imp 828 5028
all 5029
all 5030
imp 5031 89
imp 824 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
all 5040
= 1541 837
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
imp 834 5046
imp 5047 89
imp 5048 292
imp 828 5049
all 5050
all 5051
imp 5052 89
imp 824 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
all 5061
all 5062
spec 860 17 1488
spec 5063 5 5064
spec 5041 912 5065
spec 5027 1653 5066
+ 127 739
s 5068
+ 5069 1
= 5070 2063
imp 5071 89
all 5072
imp 5073 89
+ 2068 5068
= 17 5075
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 5074 5080
imp 5081 89
imp 5082 89
imp 2060 5083
imp 5084 89
imp 5085 89
imp 373 5086
imp 5087 89
imp 5088 89
imp 356 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 3752 414
all 5098
all 5099
all 5100
+ 225 835
s 5102
+ 5103 1
s 1425
* 5105 5
s 5106
= 5104 5107
imp 5108 89
all 5109
imp 5110 89
* 1 5107
+ 5112 5102
= 17 5113
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
imp 5111 5118
imp 5119 89
imp 5120 89
imp 5101 5121
imp 5122 89
imp 5123 89
imp 373 5124
imp 5125 89
imp 5126 89
imp 356 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
= 112 349
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 347 5140
imp 5141 89
= 112 366
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
imp 364 5147
imp 5148 89
= 732 387
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
imp 385 5154
imp 5155 89
= 732 405
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 403 5161
imp 5162 89
imp 5156 5163
imp 4392 5164
imp 2056 5165
all 5166
all 5167
all 5168
= 112 5075
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 5074 5174
imp 5175 89
imp 5176 89
imp 5169 5177
imp 5178 89
imp 5179 89
imp 5149 5180
imp 5181 89
imp 5182 89
imp 5142 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
spec 5133 5 1488
spec 5186 1 1488
* 51 127
s 5191
= 341 5192
imp 5193 89
all 5194
imp 5195 89
* 1 5192
+ 5197 0
= 225 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5196 5203
imp 5204 89
= 341 1095
imp 5206 89
all 5207
imp 5208 89
= 341 982
imp 5210 89
all 5211
imp 5212 89
* 51 225
s 5214
= 7 5215
imp 5216 89
all 5217
imp 5218 89
* 1 5215
+ 5220 5
= 732 5221
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 5219 5226
imp 5227 89
imp 5228 4356
imp 5213 5229
spec 5002 0 1488
spec 5230 0 5231
spec 476 1143 1488
mp 5209 5232 5233
mp 5205 5234 1488
mp 356 1488 5235
* 357 127
s 5237
= 358 5238
imp 5239 89
all 5240
imp 5241 89
* 1 5238
+ 5243 51
= 225 5244
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
imp 5242 5249
imp 5250 89
= 358 1095
imp 5252 89
all 5253
imp 5254 89
= 358 982
imp 5256 89
all 5257
imp 5258 89
* 357 225
s 5260
= 7 5261
imp 5262 89
all 5263
imp 5264 89
* 1 5261
+ 5266 5
= 732 5267
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 5265 5272
imp 5273 89
= 7 4723
imp 5275 89
all 5276
imp 5277 89
+ 4728 5
= 112 5279
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
imp 5278 5284
imp 5285 89
imp 5274 5286
imp 5259 5287
spec 5002 51 1488
spec 5288 51 5289
= 341 903
imp 5291 89
all 5292
imp 5293 89
= 358 6
imp 5295 89
all 5296
imp 5297 89
imp 523 5298
spec 175 51 1488
spec 5299 1143 5300
spec 476 732 1488
mp 5294 5301 5302
mp 5255 5290 5303
mp 5251 5304 1488
mp 373 1488 5305
= 17 868
imp 5307 89
* 397 739
s 5309
= 396 5310
imp 5311 89
all 5312
imp 5313 89
* 1 5310
+ 5315 18
= 835 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 5314 5321
imp 5322 89
+ 397 1
= 5324 1581
imp 5325 89
all 5326
imp 5327 89
+ 1104 1
= 5329 2052
imp 5330 89
all 5331
imp 5332 89
* 1104 835
s 5334
= 7 5335
imp 5336 89
all 5337
imp 5338 89
* 1 5335
+ 5340 5
= 868 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5339 5346
imp 5347 89
* 1104 225
s 5349
= 7 5350
imp 5351 89
all 5352
imp 5353 89
* 1 5350
+ 5355 5
= 732 5356
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
imp 5354 5361
imp 5362 89
imp 5348 5363
imp 5333 5364
= 169 3748
imp 5366 89
all 5367
imp 5368 89
* 168 868
s 5370
= 7 5371
imp 5372 89
all 5373
imp 5374 89
* 1 5371
+ 5376 5
= 1541 5377
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
imp 5375 5382
imp 5383 89
imp 5384 748
imp 5369 5385
all 5386
spec 5387 3837 1488
spec 5365 8 5388
= 5329 6
imp 5390 89
all 5391
imp 5392 89
imp 3823 5393
spec 175 3837 1488
spec 5394 1174 5395
mp 1546 5396 1488
mp 5328 5389 5397
* 374 739
s 5399
= 7 5400
imp 5401 89
all 5402
imp 5403 89
* 1 5400
+ 5405 5
= 835 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 5404 5411
imp 5412 89
* 246 739
s 5414
= 169 5415
imp 5416 89
all 5417
imp 5418 89
* 1 5415
+ 5420 17
= 835 5421
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
imp 5419 5426
imp 5427 89
= 3639 2051
imp 5429 89
all 5430
imp 5431 89
* 223 835
s 5433
= 419 5434
imp 5435 89
all 5436
imp 5437 89
* 1 5434
+ 5439 112
= 868 5440
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5438 5445
imp 5446 89
* 912 835
s 5448
= 7 5449
imp 5450 89
all 5451
imp 5452 89
* 1 5449
+ 5454 5
= 868 5455
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 5453 5460
imp 5461 89
= 3675 5335
imp 5463 89
all 5464
imp 5465 89
+ 5340 135
= 868 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 5466 5472
imp 5473 89
imp 5462 5474
imp 5447 5475
imp 5432 5476
= 3694 2729
imp 5478 89
all 5479
imp 5480 89
* 226 868
s 5482
= 169 5483
imp 5484 89
all 5485
imp 5486 89
* 1 5483
+ 5488 17
= 1541 5489
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 5487 5494
imp 5495 89
* 994 868
s 5497
= 7 5498
imp 5499 89
all 5500
imp 5501 89
* 1 5498
+ 5503 5
= 1541 5504
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 5502 5509
imp 5510 89
* 995 868
s 5512
= 396 5513
imp 5514 89
all 5515
imp 5516 89
* 1 5513
+ 5518 18
= 1541 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 5517 5524
imp 5525 89
imp 5511 5526
imp 5496 5527
imp 5481 5528
all 5529
* 246 1541
s 5531
= 169 5532
imp 5533 89
all 5534
imp 5535 89
* 1 5532
+ 5537 17
= 2050 5538
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
imp 5536 5543
imp 5544 89
* 374 1541
s 5546
= 7 5547
imp 5548 89
all 5549
imp 5550 89
* 1 5547
+ 5552 5
= 2050 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5551 5558
imp 5559 89
* 397 1541
s 5561
= 396 5562
imp 5563 89
all 5564
imp 5565 89
* 1 5562
+ 5567 18
= 2050 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5566 5573
imp 5574 89
imp 5560 5575
imp 5545 5576
imp 2850 5577
all 5578
all 5579
spec 5580 17 1488
spec 5530 5 5581
spec 5477 1 5582
mp 1546 5583 1488
= 419 1581
imp 5585 89
all 5586
imp 5587 89
all 5387
s 2846
= 169 5590
imp 5591 89
all 5592
imp 5593 89
* 168 1541
s 5595
= 7 5596
imp 5597 89
all 5598
imp 5599 89
* 1 5596
+ 5601 5
= 2050 5602
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 5600 5607
imp 5608 89
imp 5609 844
imp 5594 5610
all 5611
all 5612
= 224 2052
imp 5614 89
all 5615
imp 5616 89
* 223 225
s 5618
= 7 5619
imp 5620 89
all 5621
imp 5622 89
* 1 5619
+ 5624 5
= 732 5625
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 5623 5630
imp 5631 89
= 7 5434
imp 5633 89
all 5634
imp 5635 89
+ 5439 5
= 868 5637
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
imp 5636 5642
imp 5643 89
imp 5632 5644
imp 5617 5645
imp 5613 5646
s 3065
= 169 5648
imp 5649 89
all 5650
imp 5651 89
* 168 2050
s 5653
= 7 5654
imp 5655 89
all 5656
imp 5657 89
* 1 5654
+ 5659 5
= 2690 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 5658 5665
imp 5666 89
imp 5667 877
imp 5652 5668
all 5669
all 5670
imp 748 5384
imp 5369 5672
imp 5671 5673
all 5674
* 168 2690
s 5676
= 7 5677
imp 5678 89
all 5679
imp 5680 89
* 1 5677
+ 5682 5
= 2807 5683
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 5681 5688
imp 5689 89
imp 5690 5384
imp 731 5691
all 5692
all 5693
imp 844 5609
imp 885 5695
imp 5694 5696
all 5697
all 5698
* 168 2807
s 5700
= 7 5701
imp 5702 89
all 5703
imp 5704 89
* 1 5701
+ 5706 5
= 2995 5707
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 5705 5712
imp 5713 89
= 2050 741
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 738 5719
imp 5720 89
imp 5714 5721
imp 731 5722
all 5723
all 5724
= 868 789
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
imp 787 5730
imp 5731 89
imp 5732 5667
imp 885 5733
imp 5725 5734
all 5735
all 5736
all 5737
* 168 2995
s 5739
= 7 5740
imp 5741 89
all 5742
imp 5743 89
v n15
* 1 5740
+ 5746 5
= 5745 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5744 5752
imp 5753 89
imp 5754 748
imp 731 5755
all 5756
all 5757
imp 892 5690
imp 885 5759
imp 5758 5760
all 5761
all 5762
all 5763
all 5764
v n16
= 5766 870
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 867 5771
imp 5772 89
imp 5773 748
imp 731 5774
all 5775
all 5776
= 2995 741
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
imp 738 5782
imp 5783 89
imp 892 5784
imp 885 5785
imp 5777 5786
all 5787
all 5788
all 5789
all 5790
all 5791
spec 901 739 1488
spec 5792 732 5793
spec 5765 127 5794
spec 5738 112 5795
spec 5699 1425 5796
spec 5675 17 5797
spec 5647 5 5798
mp 5589 5799 1488
= 419 374
imp 5801 89
all 5802
imp 5803 89
= 224 912
imp 5805 89
all 5806
imp 5807 89
= 224 5
imp 5809 89
all 5810
imp 5811 89
imp 3823 5812
imp 5808 5813
= 1370 17
imp 5815 89
all 5816
imp 5817 89
= 1370 5
imp 5819 89
all 5820
imp 5821 89
imp 108 5822
imp 5818 5823
all 5824
spec 125 168 1488
spec 5825 3837 5826
spec 5814 1425 5827
spec 102 168 1488
mp 5804 5828 5829
mp 1585 5830 1488
mp 5588 5800 5831
mp 321 5832 1488
mp 5428 5584 5833
= 3639 2052
imp 5835 89
all 5836
imp 5837 89
* 912 225
s 5839
= 7 5840
imp 5841 89
all 5842
imp 5843 89
* 1 5840
+ 5845 5
= 732 5846
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 5844 5851
imp 5852 89
imp 5853 5462
imp 5838 5854
imp 5613 5855
spec 5675 168 5797
spec 5856 1 5857
mp 5589 5858 1488
mp 1585 5859 1488
mp 394 5860 1488
mp 5413 5834 5861
mp 5323 5398 5862
intro 5863
= 419 1541
imp 5865 89
all 5866
imp 5867 89
= 3639 6
imp 5869 89
all 5870
imp 5871 89
imp 5812 5872
spec 175 168 1488
spec 5873 868 5874
= 113 1541
imp 5876 89
all 5877
imp 5878 89
imp 3205 89
imp 5880 5812
imp 781 5881
spec 210 17 1488
spec 5882 868 5883
= 419 1542
imp 5885 89
all 5886
imp 5887 89
= 224 6
imp 5889 89
all 5890
imp 5891 89
imp 5892 781
spec 546 17 1488
spec 5893 868 5894
imp 5872 5812
spec 546 168 1488
spec 5896 1174 5897
mp 1585 5898 1488
mp 5888 5895 5899
mp 5879 5884 5900
mp 5308 5901 1488
mp 5868 5875 5902
mp 1546 5864 5903
mp 412 1488 5904
intro 5905
s 2903
+ 5907 1
s 1885
* 5909 225
s 5910
= 5908 5911
imp 5912 89
all 5913
imp 5914 89
* 1 5911
+ 5916 2903
= 732 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 5915 5922
imp 5923 89
subst 1654 17 868 1488 1893
+ 5 17
s 5926
+ 5927 1
s 2052
* 5929 225
s 5930
= 5928 5931
imp 5932 89
all 5933
imp 5934 89
* 1 5931
+ 5936 5926
= 732 5937
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
imp 5935 5942
imp 5943 89
* 1542 127
s 5945
= 169 5946
imp 5947 89
all 5948
imp 5949 89
* 1 5946
+ 5951 17
= 225 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 5950 5957
imp 5958 89
= 1682 5946
imp 5960 89
all 5961
imp 5962 89
+ 5951 732
= 225 5964
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
imp 5963 5969
imp 5970 89
* 2051 225
s 5972
= 1710 5973
imp 5974 89
all 5975
imp 5976 89
* 1 5973
+ 5978 739
= 732 5979
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
imp 5977 5984
imp 5985 89
= 7 5973
imp 5987 89
all 5988
imp 5989 89
+ 5978 5
= 732 5991
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
imp 5990 5996
imp 5997 89
imp 5998 2902
imp 5986 5999
* 2729 732
s 6001
= 169 6002
imp 6003 89
all 6004
imp 6005 89
* 1 6002
+ 6007 17
= 739 6008
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 6006 6013
imp 6014 89
= 7 6002
imp 6016 89
all 6017
imp 6018 89
+ 6007 5
= 739 6020
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
imp 6019 6025
imp 6026 89
imp 6027 104
imp 6015 6028
all 6029
= 7 5415
imp 6031 89
all 6032
imp 6033 89
+ 5420 5
= 835 6035
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
imp 6034 6040
imp 6041 89
imp 6042 104
imp 5428 6043
all 6044
all 6045
= 868 314
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
imp 312 6051
imp 6052 89
= 868 326
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 325 6058
imp 6059 89
imp 6060 104
imp 6053 6061
all 6062
all 6063
all 6064
spec 339 127 1488
spec 6065 112 6066
spec 6046 868 6067
spec 6030 225 6068
spec 6000 5 6069
* 1542 739
s 6071
= 1682 6072
imp 6073 89
all 6074
imp 6075 89
* 1 6072
+ 6077 732
= 835 6078
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 6076 6083
imp 6084 89
= 3855 1581
imp 6086 89
all 6087
imp 6088 89
= 3889 2052
imp 6090 89
all 6091
imp 6092 89
* 2051 835
s 6094
= 7 6095
imp 6096 89
all 6097
imp 6098 89
* 1 6095
+ 6100 5
= 868 6101
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
imp 6099 6106
imp 6107 89
imp 6108 5998
imp 6093 6109
spec 5387 868 1488
spec 6110 225 6111
= 3889 2051
imp 6113 89
all 6114
imp 6115 89
imp 3897 3897
imp 6116 6117
+ 2729 1
= 6119 17
imp 6120 89
all 6121
imp 6122 89
= 6119 5
imp 6124 89
all 6125
imp 6126 89
imp 108 6127
imp 6123 6128
all 6129
spec 125 1174 1488
spec 6130 1174 6131
spec 6118 1425 6132
spec 92 1174 1488
mp 3886 6133 6134
spec 102 1174 1488
mp 6089 6135 6136
mp 6089 6112 6137
mp 6085 6138 1488
mp 5971 6070 6139
* 6 225
s 6141
= 419 6142
imp 6143 89
all 6144
imp 6145 89
* 1 6142
+ 6147 112
= 732 6148
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 6146 6153
imp 6154 89
subst 6155 17 868 1488 1488
mp 5959 6140 6156
+ 739 5
s 6158
+ 6159 1
= 6160 5931
imp 6161 89
all 6162
imp 6163 89
+ 5936 6158
= 732 6165
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
imp 6164 6170
imp 6171 89
* 1581 127
s 6173
= 7 6174
imp 6175 89
all 6176
imp 6177 89
* 1 6174
+ 6179 5
= 225 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6178 6185
imp 6186 89
= 3842 6174
imp 6188 89
all 6189
imp 6190 89
+ 6179 868
= 225 6192
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
imp 6191 6197
imp 6198 89
* 2052 225
s 6200
= 3855 6201
imp 6202 89
all 6203
imp 6204 89
* 1 6201
+ 6206 1541
= 732 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 6205 6212
imp 6213 89
= 7 6201
imp 6215 89
all 6216
imp 6217 89
+ 6206 5
= 732 6219
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 6218 6224
imp 6225 89
= 868 1
imp 6226 6227
imp 6214 6228
* 3748 732
s 6230
= 169 6231
imp 6232 89
all 6233
imp 6234 89
* 1 6231
+ 6236 17
= 739 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 6235 6242
imp 6243 89
= 7 6231
imp 6245 89
all 6246
imp 6247 89
+ 6236 5
= 739 6249
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 6248 6254
imp 6255 89
imp 6256 104
imp 6244 6257
all 6258
spec 6046 1174 6067
spec 6259 835 6260
spec 6229 1 6261
* 1581 739
s 6263
= 3842 6264
imp 6265 89
all 6266
imp 6267 89
* 1 6264
+ 6269 868
= 835 6270
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
imp 6268 6275
imp 6276 89
+ 1581 1
= 6278 1581
imp 6279 89
all 6280
imp 6281 89
+ 2052 1
= 6283 2052
imp 6284 89
all 6285
imp 6286 89
* 2052 835
s 6288
= 7 6289
imp 6290 89
all 6291
imp 6292 89
* 1 6289
+ 6294 5
= 868 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 6293 6300
imp 6301 89
imp 6302 6226
imp 6287 6303
spec 5387 1174 1488
spec 6304 835 6305
spec 92 1425 1488
mp 6282 6306 6307
mp 6277 6308 1488
mp 6199 6262 6309
* 1885 225
s 6311
= 169 6312
imp 6313 89
all 6314
imp 6315 89
* 1 6312
+ 6317 17
= 732 6318
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
imp 6316 6323
imp 6324 89
subst 6325 17 868 1488 1488
mp 6187 6310 6326
subst 6172 835 1 6327 1488
subst 5944 225 5 6157 6328
subst 5924 868 17 5925 6329
mp 412 1488 6330
intro 6331
mp 5308 5906 6332
intro 6333
dne 6334
intro 6335
intro 6336
intro 6337
gen 6338
gen 6339
gen 6340
mp 1589 1488 6341
mp 4585 6342 1488
intro 6343
mp 4588 5306 6344
intro 6345
mp 4591 5236 6346
intro 6347
mp 4594 5190 6348
intro 6349
mp 5188 5189 6350
intro 6351
intro 6352
mp 5003 1488 1488
intro 6354
intro 6355
mp 5005 1488 6356
intro 6357
dne 6358
mp 5003 6353 6359
intro 6360
mp 4585 1488 1488
intro 6362
intro 6363
mp 5005 1488 6364
intro 6365
dne 6366
mp 4585 6361 6367
intro 6368
mp 5006 6369 1488
mp 5135 1488 6370
intro 6371
gen 6372
mp 5008 1488 6373
intro 6374
dne 6375
mp 5097 1488 6376
intro 6377
gen 6378
mp 5011 5067 6379
intro 6380
dne 6381
mp 4600 4995 6382
intro 6383
mp 4603 4643 6384
intro 6385
mp 4642 1488 6386
intro 6387
gen 6388
mp 3356 3370 6389
intro 6390
dne 6391
intro 6392
mp 927 1488 1488
intro 6394
intro 6395
mp 929 1488 6396
intro 6397
dne 6398
mp 927 6393 6399
intro 6400
mp 911 1488 1488
intro 6402
intro 6403
mp 929 1488 6404
intro 6405
dne 6406
mp 911 6401 6407
intro 6408
mp 930 1488 1488
intro 6410
intro 6411
mp 932 1488 6412
intro 6413
dne 6414
mp 930 6409 6415
intro 6416
mp 932 1488 4289
intro 6418
dne 6419
mp 373 6417 6420
intro 6421
mp 933 1488 1488
intro 6423
intro 6424
mp 935 1488 6425
intro 6426
dne 6427
mp 933 6422 6428
intro 6429
mp 935 1488 4305
intro 6431
dne 6432
mp 356 6430 6433
intro 6434
mp 936 6435 1488
mp 4606 1488 6436
intro 6437
gen 6438
mp 938 1488 6439
intro 6440
dne 6441
mp 4570 1488 6442
intro 6443
gen 6444
mp 941 1488 6445
intro 6446
dne 6447
intro 6448
gen 6449
gen 6450
mp 1034 4537 6451
intro 6452
imp 6042 89
all 6454
imp 877 89
all 6456
imp 6457 89
= 1541 285
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
imp 283 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
all 6468
spec 514 732 1488
spec 6469 225 6470
spec 6458 5 6471
= 7 619
imp 6473 89
all 6474
imp 6475 89
+ 4741 5
= 732 6477
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 6476 6482
imp 6483 89
= 169 4802
imp 6485 89
all 6486
imp 6487 89
+ 4807 17
= 739 6489
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 6488 6494
imp 6495 89
= 7 4802
imp 6497 89
all 6498
imp 6499 89
+ 4807 5
= 739 6501
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
imp 6500 6506
imp 6507 89
imp 6508 104
imp 6496 6509
= 7 4854
imp 6511 89
all 6512
imp 6513 89
+ 4859 5
= 835 6515
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
imp 6514 6520
imp 6521 89
imp 6522 104
imp 4867 6523
all 6524
= 7 4903
imp 6526 89
all 6527
imp 6528 89
+ 4908 5
= 868 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 6529 6535
imp 6536 89
imp 6537 104
imp 4916 6538
all 6539
all 6540
= 1541 314
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 312 6546
imp 6547 89
= 1541 326
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
imp 325 6553
imp 6554 89
imp 6555 104
imp 6548 6556
all 6557
all 6558
all 6559
spec 339 225 1488
spec 6560 127 6561
spec 6541 17 6562
spec 6525 1 6563
spec 6510 5 6564
= 419 127
imp 6566 89
all 6567
imp 6568 89
= 224 225
imp 6570 89
all 6571
imp 6572 89
imp 5644 6508
imp 6573 6574
imp 5384 844
imp 828 6576
all 6577
spec 6578 17 1488
spec 6575 1 6579
mp 6569 6580 1488
mp 6042 6581 1488
mp 6484 6565 6582
mp 4749 6583 1488
subst 5644 1 5 6584 1488
mp 5428 1488 6585
intro 6586
gen 6587
mp 6455 6472 6588
intro 6589
dne 6590
intro 6591
intro 6592
intro 6593
gen 6594
gen 6595
gen 6596
gen 6597
gen 6598
gen 6599
gen 6600
mp 902 6453 6601
intro 6602
imp 603 562
imp 523 6604
all 6605
+ 225 17
+ 6607 1
= 6608 5
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 6606 6613
imp 6614 89
imp 6615 89
imp 523 6616
imp 6617 89
imp 6618 89
all 6619
+ 2180 1
= 6621 5
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
imp 565 6626
imp 6627 89
imp 6628 89
imp 523 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
spec 575 113 1488
spec 6634 5 6635
= 169 739
imp 6637 89
all 6638
imp 6639 89
imp 6640 5028
all 6641
all 6642
imp 6643 89
imp 1241 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 844 796
imp 828 6653
all 6654
all 6655
imp 6656 89
all 6657
+ 225 1
= 6659 5
imp 6660 89
all 6661
imp 6662 89
= 8 225
imp 6664 89
all 6665
imp 6666 89
imp 6667 562
imp 523 6668
all 6669
+ 732 1
= 6671 5
imp 6672 89
all 6673
imp 6674 89
imp 877 796
imp 6640 6676
all 6677
all 6678
imp 6679 89
all 6680
imp 6681 89
imp 6675 6682
imp 6670 6683
imp 523 6684
+ 739 1
= 6686 5
imp 6687 89
all 6688
imp 6689 89
imp 5384 796
imp 731 6691
all 6692
all 6693
imp 6694 89
all 6695
imp 6696 89
imp 6690 6697
imp 565 6698
imp 523 6699
all 6700
= 4955 5
imp 6702 89
all 6703
imp 6704 89
imp 5721 796
imp 731 6706
all 6707
all 6708
imp 6709 89
all 6710
imp 6711 89
imp 6705 6712
imp 565 6713
imp 523 6714
all 6715
all 6716
spec 809 127 1488
spec 6717 112 6718
spec 6701 17 6719
spec 6685 1 6720
mp 523 6721 1488
mp 6606 6722 1488
= 6659 6607
imp 6724 89
all 6725
imp 6726 89
= 6671 2180
imp 6728 89
all 6729
imp 6730 89
imp 6625 6675
imp 6731 6732
= 6686 17
imp 6734 89
all 6735
imp 6736 89
imp 108 6690
imp 6737 6738
all 6739
spec 125 127 1488
spec 6740 1651 6741
spec 6733 1 6742
= 1651 1651
spec 6725 5 1488
refl 1651
law 6746
mp 6744 6745 6747
intro 6748
mp 6727 6743 6749
mp 6612 6750 1488
mp 6663 6723 6751
= 169 835
imp 6753 89
all 6754
imp 6755 89
imp 5384 292
imp 6756 6757
all 6758
all 6759
imp 6760 89
imp 1382 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
* 226 112
s 6770
= 224 6771
imp 6772 89
all 6773
imp 6774 89
* 1 6771
+ 6776 127
= 5 6777
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
imp 6775 6782
imp 6783 89
= 7 616
imp 6785 89
all 6786
imp 6787 89
* 1 616
+ 6789 5
= 127 6790
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 6788 6795
imp 6796 89
= 112 6790
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
imp 6788 6802
imp 6803 89
imp 6797 6804
imp 6640 6805
all 6806
all 6807
imp 6808 89
imp 6784 6809
imp 6810 89
imp 6811 89
all 6812
imp 6667 651
imp 523 6814
all 6815
= 8 732
imp 6817 89
all 6818
imp 6819 89
imp 6820 717
imp 523 6821
all 6822
* 1143 127
s 6824
= 169 6825
imp 6826 89
all 6827
imp 6828 89
* 1 6825
+ 6830 17
= 5 6831
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
imp 6829 6836
imp 6837 89
= 225 741
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
imp 738 6843
imp 6844 89
imp 6845 755
imp 6756 6846
all 6847
all 6848
imp 6849 89
imp 6838 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 558 6855
imp 6823 6856
imp 713 6857
imp 558 607
imp 523 6859
all 6860
= 5 4742
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 4740 6866
imp 6867 89
= 732 837
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 834 6873
imp 6874 89
= 112 837
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 834 6880
imp 6881 89
imp 6875 6882
imp 731 6883
all 6884
all 6885
imp 6886 89
imp 6868 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 603 6892
imp 6861 6893
imp 599 6894
all 6895
spec 771 1 1488
spec 770 5 6897
spec 6896 112 6898
spec 6858 17 6899
mp 519 6900 1488
mp 6816 6901 1488
= 6621 17
imp 6903 89
all 6904
imp 6905 89
= 113 2180
imp 6907 89
all 6908
imp 6909 89
+ 739 127
= 128 6911
imp 6912 89
all 6913
imp 6914 89
+ 6911 1
= 6916 5
imp 6917 89
all 6918
imp 6919 89
imp 6920 781
imp 6915 6921
= 6659 17
imp 6923 89
all 6924
imp 6925 89
imp 108 6663
imp 6926 6927
all 6928
spec 125 17 1488
spec 6929 6607 6930
spec 6922 5 6931
+ 17 225
= 6933 6607
spec 6908 225 1488
= 113 1653
spec 15 17 1488
spec 6936 225 6937
mp 6934 6935 6938
intro 6939
mp 6910 6932 6940
mp 6906 6941 1488
mp 117 6902 6942
= 169 868
imp 6944 89
all 6945
imp 6946 89
imp 5609 292
imp 6947 6948
all 6949
all 6950
imp 6951 89
imp 2137 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
spec 6958 1 1488
imp 877 6804
imp 6640 6962
all 6963
all 6964
imp 6965 89
imp 6784 6966
imp 6967 89
spec 6764 17 1488
mp 6784 1488 1488
= 419 835
imp 6971 89
all 6972
imp 6973 89
= 225 4095
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 4094 6979
imp 6980 89
= 127 4095
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 4094 6986
imp 6987 89
imp 6981 6988
imp 6974 6989
= 225 837
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
imp 834 6995
imp 6996 89
imp 6875 6997
imp 6947 6998
all 6999
spec 7000 5 1488
spec 6990 1 7001
mp 6640 7002 1488
= 7 3754
imp 7004 89
all 7005
imp 7006 89
+ 3759 5
= 1541 7008
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 7007 7013
imp 7014 89
imp 7015 6981
imp 6974 7016
imp 5609 6875
imp 6947 7018
all 7019
spec 7020 5 1488
spec 7017 1 7021
mp 6640 7022 1488
mp 877 7023 1488
mp 6797 7003 7024
intro 7025
intro 7026
gen 7027
gen 7028
mp 6965 6970 7029
intro 7030
mp 6968 6969 7031
intro 7032
mp 6766 6961 7033
intro 7034
intro 7035
mp 6808 1488 1488
intro 7037
intro 7038
mp 6810 1488 7039
intro 7040
dne 7041
mp 6808 7036 7042
intro 7043
intro 6970
intro 7045
mp 6810 1488 7046
intro 7047
dne 7048
mp 6784 7044 7049
intro 7050
mp 6811 7051 1488
mp 6960 1488 7052
intro 7053
gen 7054
mp 6813 6943 7055
intro 7056
dne 7057
mp 6769 1488 7058
intro 7059
gen 7060
mp 6658 6752 7061
intro 7062
dne 7063
intro 7064
mp 6612 1488 1488
intro 7066
intro 7067
mp 6614 1488 7068
intro 7069
dne 7070
mp 6612 7065 7071
intro 7072
mp 6606 1488 1488
intro 7074
intro 7075
mp 6614 1488 7076
intro 7077
dne 7078
mp 6606 7073 7079
intro 7080
mp 6615 1488 1488
intro 7082
intro 7083
mp 6617 1488 7084
intro 7085
dne 7086
mp 6615 7081 7087
intro 7088
mp 523 1488 1488
intro 7090
intro 7091
mp 6617 1488 7092
intro 7093
dne 7094
mp 523 7089 7095
intro 7096
mp 6618 7097 1488
mp 6652 1488 7098
intro 7099
gen 7100
mp 6620 6636 7101
intro 7102
dne 7103
gen 7104
gen 7105
gen 7106
gen 7107
mp 861 6603 7108
intro 7109
= 169 127
imp 7111 89
all 7112
imp 7113 89
imp 844 6804
imp 7114 7115
all 7116
all 7117
imp 7118 89
all 7119
imp 7120 89
imp 558 7121
all 7122
= 25 17
imp 7124 89
all 7125
imp 7126 89
spec 7122 5 1488
spec 92 5 1488
mp 7127 7128 7129
intro 7130
= 169 223
imp 7132 89
all 7133
imp 7134 89
imp 7135 7115
all 7136
all 7137
imp 7138 89
all 7139
imp 7140 89
imp 658 7141
imp 7122 7142
all 7143
= 2 17
imp 7145 89
all 7146
imp 7147 89
= 169 0
imp 7149 89
all 7150
imp 7151 89
imp 7152 797
all 7153
all 7154
imp 7155 89
all 7156
imp 7157 89
imp 7148 7158
ind 7122
= 732 6790
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 6788 7165
imp 7166 89
= 0 285
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
imp 283 7172
imp 7173 89
imp 7167 7174
imp 7152 7175
all 7176
all 7177
spec 7156 0 1488
= 169 17
imp 7180 89
all 7181
imp 7182 89
spec 181 5 1488
= 419 0
imp 7185 89
all 7186
imp 7187 89
= 419 5
imp 7189 89
all 7190
imp 7191 89
imp 97 7192
imp 7188 7193
= 224 17
imp 7195 89
all 7196
imp 7197 89
imp 108 5812
imp 7198 7199
all 7200
spec 125 6 1488
spec 7201 0 7202
spec 7194 5 7203
mp 7152 7204 1488
spec 97 5 1488
mp 7148 7205 7206
mp 7183 7184 7207
intro 7208
dne 7209
intro 7210
intro 7211
gen 7212
gen 7213
mp 7178 7179 7214
intro 7215
intro 7216
mp 7159 7160 7217
mp 558 1488 1488
= 169 226
imp 7220 89
all 7221
imp 7222 89
imp 877 755
imp 7223 7224
all 7225
all 7226
imp 7227 89
all 7228
imp 7229 89
imp 4102 89
all 7231
imp 844 89
all 7233
imp 7234 89
= 868 285
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
imp 283 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
all 7245
spec 514 225 1488
spec 7246 127 7247
spec 7235 5 7248
= 169 1143
imp 7250 89
all 7251
imp 7252 89
imp 5384 6882
imp 7253 7254
all 7255
all 7256
imp 7257 89
all 7258
imp 7259 89
= 169 5619
imp 7261 89
all 7262
imp 7263 89
+ 5624 17
= 5 7265
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
imp 7264 7270
imp 7271 89
imp 6997 6882
imp 828 7273
all 7274
all 7275
imp 7276 89
imp 7272 7277
imp 7278 89
imp 7279 89
all 7280
= 341 225
imp 7282 89
all 7283
imp 7284 89
= 59 732
imp 7286 89
all 7287
imp 7288 89
imp 6667 7289
imp 523 7290
all 7291
* 226 732
s 7293
= 169 7294
imp 7295 89
all 7296
imp 7297 89
* 1 7294
+ 7299 17
= 5 7300
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 7298 7305
imp 7306 89
= 732 870
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
imp 867 7312
imp 7313 89
= 112 870
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 867 7319
imp 7320 89
imp 7314 7321
imp 6640 7322
all 7323
all 7324
imp 7325 89
imp 7307 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 6667 7331
imp 7292 7332
imp 7285 7333
= 341 732
imp 7335 89
all 7336
imp 7337 89
= 59 739
imp 7339 89
all 7340
imp 7341 89
imp 558 7342
imp 523 7343
all 7344
= 5 5421
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
imp 5419 7350
imp 7351 89
= 739 5377
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 5375 7357
imp 7358 89
= 112 5377
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
imp 5375 7364
imp 7365 89
imp 7359 7366
imp 731 7367
all 7368
all 7369
imp 7370 89
imp 7352 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
imp 6820 7376
imp 7345 7377
imp 7338 7378
all 7379
= 835 741
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
imp 738 7385
imp 7386 89
imp 7387 755
imp 731 7388
all 7389
all 7390
imp 7391 89
imp 727 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 558 7397
imp 720 7398
imp 713 7399
all 7400
all 7401
spec 771 5 1488
spec 7402 112 7403
spec 7380 17 7404
spec 7334 1 7405
mp 599 7406 1488
= 8 739
imp 7408 89
all 7409
imp 7410 89
imp 7411 7289
imp 523 7412
spec 7413 1 1488
mp 523 7414 1488
= 128 732
imp 7416 89
all 7417
imp 7418 89
= 25 225
imp 7420 89
all 7421
imp 7422 89
imp 6663 108
imp 7423 7424
spec 125 1 1488
spec 124 112 7426
spec 7425 225 7427
mp 603 7428 1488
mp 7419 7429 1488
mp 6820 7415 7430
intro 7431
intro 7432
gen 7433
mp 610 7407 7434
= 6686 127
imp 7436 89
all 7437
imp 7438 89
= 25 835
imp 7440 89
all 7441
imp 7442 89
imp 6705 108
imp 7443 7444
spec 124 732 7426
spec 7445 112 7446
= 7 3645
imp 7448 89
all 7449
imp 7450 89
+ 3650 5
= 835 7452
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 7451 7457
imp 7458 89
= 8 835
imp 7460 89
all 7461
imp 7462 89
imp 7459 7463
= 8 868
imp 7465 89
all 7466
imp 7467 89
imp 877 7468
all 7469
= 8 1541
imp 7471 89
all 7472
imp 7473 89
imp 6465 7474
all 7475
all 7476
spec 776 732 1488
spec 7477 225 7478
spec 7470 17 7479
spec 7464 1 7480
mp 4102 7481 1488
mp 7411 7447 7482
mp 7439 7483 1488
mp 603 7435 7484
= 169 903
imp 7486 89
all 7487
imp 7488 89
imp 5609 7321
imp 7489 7490
all 7491
all 7492
imp 7493 89
all 7494
imp 7495 89
spec 7494 1 1488
= 5 225
imp 7498 89
= 419 739
imp 7500 89
all 7501
imp 7502 89
= 732 6530
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 6529 7508
imp 7509 89
= 127 6530
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
imp 6529 7515
imp 7516 89
imp 7510 7517
imp 7503 7518
= 225 5377
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
imp 5375 7524
imp 7525 89
imp 7359 7526
imp 6756 7527
all 7528
spec 7529 5 1488
spec 7519 1 7530
mp 828 7531 1488
= 7 5532
imp 7533 89
all 7534
imp 7535 89
+ 5537 5
= 2050 7537
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 7536 7542
imp 7543 89
imp 7544 7510
imp 7503 7545
imp 5667 7359
imp 6756 7547
all 7548
spec 7549 5 1488
spec 7546 1 7550
mp 828 7551 1488
mp 5384 7552 1488
mp 6997 7532 7553
intro 7554
= 25 732
imp 7556 89
all 7557
imp 7558 89
imp 2634 89
imp 7560 7192
imp 121 7561
spec 210 5 1488
spec 7562 225 7563
= 419 6
imp 7565 89
all 7566
imp 7567 89
imp 7568 121
spec 546 5 1488
spec 7569 225 7570
mp 7253 7571 1488
mp 7559 7564 7572
mp 7499 7573 1488
mp 828 7555 7574
mp 6882 1488 7575
intro 7576
* 6 835
s 7578
= 169 7579
imp 7580 89
all 7581
imp 7582 89
* 1 7579
+ 7584 17
= 127 7585
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
imp 7583 7590
imp 7591 89
subst 1916 5 225 1488 1975
* 1143 868
s 7594
= 7 7595
imp 7596 89
all 7597
imp 7598 89
* 1 7595
+ 7600 5
= 1541 7601
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
imp 7599 7606
imp 7607 89
* 903 835
s 7609
= 7 7610
imp 7611 89
all 7612
imp 7613 89
* 1 7610
+ 7615 5
= 127 7616
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
imp 7614 7621
imp 7622 89
= 224 7595
imp 7624 89
all 7625
imp 7626 89
+ 7600 127
= 1541 7628
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
imp 7627 7633
imp 7634 89
* 903 1541
s 7636
= 1370 7637
imp 7638 89
all 7639
imp 7640 89
* 1 7637
+ 7642 225
= 2050 7643
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 7641 7648
imp 7649 89
= 7 7637
imp 7651 89
all 7652
imp 7653 89
+ 7642 5
= 2050 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7654 7660
imp 7661 89
imp 7662 2992
imp 7650 7663
* 981 2050
s 7665
= 169 7666
imp 7667 89
all 7668
imp 7669 89
* 1 7666
+ 7671 17
= 2690 7672
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
imp 7670 7677
imp 7678 89
= 7 7666
imp 7680 89
all 7681
imp 7682 89
+ 7671 5
= 2690 7684
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
imp 7683 7689
imp 7690 89
imp 7691 104
imp 7679 7692
all 7693
* 246 2690
s 7695
= 169 7696
imp 7697 89
all 7698
imp 7699 89
* 1 7696
+ 7701 17
= 2807 7702
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 7700 7707
imp 7708 89
= 7 7696
imp 7710 89
all 7711
imp 7712 89
+ 7701 5
= 2807 7714
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
imp 7713 7719
imp 7720 89
imp 7721 104
imp 7709 7722
all 7723
all 7724
= 2995 314
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 312 7730
imp 7731 89
= 2995 326
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 325 7737
imp 7738 89
imp 7739 104
imp 7732 7740
all 7741
all 7742
all 7743
spec 339 868 1488
spec 7744 835 7745
spec 7725 225 7746
spec 7694 112 7747
spec 7664 1 7748
mp 7635 7749 1488
mp 7608 7750 1488
subst 7623 112 1 7751 1488
intro 7752
* 6 1541
s 7754
= 169 7755
imp 7756 89
all 7757
imp 7758 89
* 1 7755
+ 7760 17
= 2050 7761
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 7759 7766
imp 7767 89
= 1 732
refl 225
law 7770
subst 7769 225 5 7593 7771
subst 7768 5 225 7772 1488
mp 7608 7753 7773
subst 7592 225 5 7593 7774
mp 6882 1488 7775
intro 7776
mp 7499 7577 7777
intro 7778
dne 7779
intro 7780
intro 7781
gen 7782
gen 7783
mp 7257 7497 7784
intro 7785
intro 7786
mp 7276 1488 1488
intro 7788
intro 7789
mp 7278 1488 7790
intro 7791
dne 7792
mp 7276 7787 7793
intro 7794
mp 7272 1488 1488
intro 7796
intro 7797
mp 7278 1488 7798
intro 7799
dne 7800
mp 7272 7795 7801
intro 7802
mp 7279 7803 1488
mp 7496 1488 7804
intro 7805
gen 7806
mp 7281 7485 7807
intro 7808
dne 7809
mp 7260 1488 7810
intro 7811
gen 7812
mp 7232 7249 7813
intro 7814
dne 7815
mp 7230 1488 7816
intro 7817
gen 7818
mp 7120 7219 7819
intro 7820
dne 7821
intro 7822
= 25 168
imp 7824 89
all 7825
imp 7826 89
imp 186 108
imp 7827 7828
spec 124 193 7426
spec 7829 17 7830
spec 102 1 1488
mp 102 7831 7832
mp 658 7833 1488
mp 558 7823 7834
intro 7835
intro 7836
gen 7837
mp 7144 7218 7838
mp 7123 7131 7839
intro 7840
intro 7841
intro 7842
gen 7843
gen 7844
gen 7845
gen 7846
mp 810 7110 7847
intro 7848
mp 289 1488 1488
intro 7850
intro 7851
mp 291 1488 7852
intro 7853
dne 7854
+ 5 284
= 7856 127
spec 7421 284 1488
* 5 308
+ 17 7859
= 7860 1
subst 2905 127 285 1488 2907
= 25 42
spec 15 5 1488
spec 7863 284 7864
subst 7861 285 127 7862 7865
mp 7857 7858 7866
intro 7867
mp 7423 1488 7868
intro 7869
gen 7870
mp 288 7855 7871
intro 7872
dne 7873
intro 7874
gen 7875
gen 7876
gen 7877
gen 7878
mp 777 7849 7879
intro 7880
= 7 127
imp 7882 89
all 7883
imp 7884 89
* 6142 1
* 5619 17
s 7887
= 7886 7888
imp 7889 89
all 7890
imp 7891 89
imp 7885 7892
all 7893
imp 7894 89
all 7895
imp 204 607
imp 523 7897
all 7898
* 6 732
s 7900
* 7901 1
* 3562 17
s 7903
= 7902 7904
imp 7905 89
all 7906
imp 7907 89
imp 658 7908
all 7909
imp 7910 89
all 7911
imp 7912 89
imp 7899 7913
imp 599 7914
spec 675 17 1488
spec 7915 5 7916
mp 713 7917 1488
mp 720 7918 1488
= 419 5619
imp 7920 89
all 7921
imp 7922 89
+ 5624 112
= 5 7924
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 7923 7929
imp 7930 89
imp 844 6882
imp 828 7932
all 7933
all 7934
imp 7935 89
imp 7931 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
* 308 5
s 7942
* 307 225
+ 7944 17
* 7943 7945
+ 225 7946
= 7947 314
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 312 7952
imp 7953 89
* 7294 112
s 7955
* 7293 739
+ 7957 127
* 7956 7958
+ 739 7959
= 7960 741
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
imp 738 7965
imp 7966 89
imp 748 7967
imp 731 7968
all 7969
all 7970
imp 7971 89
imp 7954 7972
imp 7973 89
s 293
* 278 127
+ 7976 5
* 7975 7977
+ 127 7978
spec 7939 7979 1488
= 25 307
imp 7981 89
all 7982
imp 7983 89
imp 121 7568
spec 175 5 1488
spec 7985 278 7986
= 128 307
imp 7988 89
all 7989
imp 7990 89
= 25 127
imp 7992 89
all 7993
imp 7994 89
= 113 225
imp 7996 89
all 7997
imp 7998 89
imp 6663 121
imp 7999 8000
= 128 17
imp 8002 89
all 8003
imp 8004 89
imp 108 781
imp 8005 8006
all 8007
spec 125 5 1488
spec 8008 112 8009
spec 8001 278 8010
mp 7995 8011 1488
+ 5191 1
= 8013 307
imp 8014 89
all 8015
imp 8016 89
= 128 5191
imp 8018 89
all 8019
imp 8020 89
= 6659 5214
imp 8022 89
all 8023
imp 8024 89
+ 5214 1
= 8026 5
imp 8027 89
all 8028
imp 8029 89
imp 8030 6663
imp 8025 8031
= 6671 17
imp 8033 89
all 8034
imp 8035 89
imp 108 6675
imp 8036 8037
all 8038
spec 125 112 1488
spec 8039 3531 8040
spec 8032 278 8041
= 112 3531
imp 2992 6663
spec 110 112 1488
spec 8044 3531 8045
= 1 5191
spec 56 112 1488
refl 3531
law 8049
subst 8047 3531 112 8048 8050
mp 8043 8046 8051
mp 8021 8042 8052
= 128 127
imp 8054 89
all 8055
imp 8056 89
= 341 246
imp 8058 89
all 8059
imp 8060 89
= 341 223
imp 8062 89
all 8063
imp 8064 89
= 8026 231
imp 8066 89
all 8067
imp 8068 89
imp 6663 8069
imp 8065 8070
= 341 226
imp 8072 89
all 8073
imp 8074 89
+ 4330 1
= 8076 951
imp 8077 89
all 8078
imp 8079 89
imp 108 8080
imp 8075 8081
all 8082
= 8076 148
imp 8084 89
all 8085
imp 8086 89
imp 108 8087
imp 713 8088
all 8089
all 8090
spec 157 51 1488
spec 8091 168 8092
spec 8083 112 8093
spec 8071 112 8094
spec 476 17 1488
mp 8061 8095 8096
spec 92 112 1488
mp 8057 8097 8098
mp 8017 8053 8099
mp 7991 8012 8100
mp 7984 7987 8101
mp 312 1488 8102
* 1 7977
+ 8104 127
* 8105 279
+ 8106 5
= 7979 8107
spec 7949 8105 1488
s 690
* 8110 7945
+ 225 8111
* 1 7945
+ 8113 225
* 8114 308
+ 8115 17
= 8112 8116
* 5619 1
s 8118
* 5618 732
+ 8120 5
* 8119 8121
+ 732 8122
* 1 8121
+ 8124 732
* 8125 5619
+ 8126 5
= 8123 8127
all 8128
* 7294 1
s 8130
* 7293 17
+ 8132 5
* 8131 8133
+ 17 8134
* 1 8133
+ 8136 17
* 8137 7294
+ 8138 5
= 8135 8139
all 8140
all 8141
spec 688 278 1488
spec 8142 127 8143
spec 8129 5 8144
spec 8117 1 8145
mp 8108 8109 8146
intro 8147
mp 7951 8103 8148
intro 8149
mp 7954 1488 8150
* 734 1
= 8152 7959
imp 8153 89
all 8154
imp 8155 89
* 5415 1
= 8157 5
imp 8158 89
all 8159
imp 8160 89
+ 835 5
= 8162 5421
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
imp 5419 8167
imp 8168 89
imp 8161 8169
imp 5428 8170
+ 8120 112
* 7888 8172
= 169 5434
imp 8174 89
all 8175
imp 8176 89
+ 5439 17
= 868 8178
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 8177 8183
imp 8184 89
* 5434 1
= 8186 5
imp 8187 89
all 8188
imp 8189 89
+ 868 5
= 8191 8178
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 8177 8196
imp 8197 89
imp 8190 8198
imp 8185 8199
all 8200
* 3754 1
= 8202 5
imp 8203 89
all 8204
imp 8205 89
+ 1541 5
= 8207 3760
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 3758 8212
imp 8213 89
imp 8206 8214
imp 3767 8215
all 8216
all 8217
= 2050 314
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
imp 312 8223
imp 8224 89
+ 2050 5
= 8226 314
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
imp 312 8231
imp 8232 89
imp 694 8233
imp 8225 8234
all 8235
all 8236
all 8237
spec 708 732 1488
spec 8238 225 8239
spec 8218 5 8240
spec 8201 1 8241
spec 8171 8173 8242
mp 748 8243 1488
= 8152 7956
imp 8245 89
all 8246
imp 8247 89
* 1143 739
s 8249
* 8250 127
s 8251
= 8157 8252
imp 8253 89
all 8254
imp 8255 89
* 8252 5
= 8157 8257
imp 8258 89
all 8259
imp 8260 89
imp 8256 8261
= 8186 17
imp 8263 89
all 8264
imp 8265 89
= 8186 69
imp 8267 89
all 8268
imp 8269 89
imp 8266 8270
all 8271
spec 543 6142 1488
spec 8272 7888 8273
spec 8262 8172 8274
= 7 732
imp 8276 89
all 8277
imp 8278 89
* 6 739
s 8280
* 8281 1
= 8282 8252
imp 8283 89
all 8284
imp 8285 89
imp 8279 8286
spec 8287 5 1488
mp 731 8288 1488
mp 8248 8275 8289
mp 8156 8244 8290
intro 8291
intro 8292
gen 8293
gen 8294
mp 7971 8151 8295
intro 8296
mp 7974 7980 8297
intro 8298
mp 7941 1488 8299
intro 8300
gen 8301
mp 7896 7919 8302
intro 8303
dne 8304
intro 8305
intro 8306
intro 8307
gen 8308
gen 8309
gen 8310
gen 8311
mp 772 7881 8312
intro 8313
mp 312 1488 1488
intro 8315
intro 8316
mp 320 1488 8317
intro 8318
dne 8319
mp 312 1488 8320
mp 318 1488 1488
intro 8322
intro 8323
mp 320 1488 8324
intro 8325
dne 8326
+ 732 17
= 8328 7924
imp 8329 89
all 8330
imp 8331 89
= 8118 17
imp 8333 89
all 8334
+ 739 112
+ 7299 127
= 8336 8337
imp 8338 89
all 8339
imp 8340 89
* 8 5619
+ 8342 112
= 8328 8343
spec 8339 8 1488
* 18 7294
+ 8346 127
= 1653 8347
* 5 5619
+ 8349 112
= 1 739
refl 732
law 8352
subst 8351 732 8350 1488 8353
* 17 7294
+ 8355 127
+ 8356 1
= 8357 8347
* 7294 5
= 1 8359
refl 8118
law 8361
subst 8360 8118 17 1488 8362
subst 1654 17 8118 8363 1893
+ 8356 8359
= 8365 1
* 127 225
* 1 8367
* 1 225
* 5 8367
* 5 225
+ 8371 112
+ 8370 8372
+ 5 8373
+ 8369 8374
+ 8368 8375
+ 1 8376
= 1 8347
= 8347 1
+ 8370 8371
+ 5 8380
+ 8369 8381
+ 8368 8382
+ 1 8383
+ 8384 112
* 225 732
* 5 8386
* 5 732
* 17 8386
* 17 732
+ 8389 8390
+ 17 8391
+ 8388 8392
+ 8387 8393
+ 5 8394
+ 8395 127
= 8396 1
+ 8383 112
+ 1 8398
+ 8394 127
+ 5 8400
= 8401 8
= 8400 1
+ 8382 112
+ 8368 8404
+ 8393 127
+ 8387 8406
+ 8387 1
= 8407 8408
= 8406 1
+ 8381 112
+ 8369 8411
+ 8392 127
+ 8388 8413
+ 8388 1
= 8414 8415
= 8413 1
+ 8380 112
+ 5 8418
+ 8391 127
+ 17 8420
= 8421 25
+ 8391 1
+ 8390 1
+ 8389 8424
= 8423 8425
* 732 739
* 112 8427
+ 8428 5
+ 8429 1
+ 8428 8
= 8430 8431
all 8432
spec 23 8370 1488
spec 8433 8371 8434
spec 8426 112 8435
refl 8419
law 8437
subst 8422 8418 8373 8436 8438
+ 8392 1
+ 17 8423
= 8440 8441
+ 112 8
= 159 8443
all 8444
spec 23 5 1488
spec 8445 8380 8446
spec 8442 112 8447
subst 8417 8419 8374 8439 8448
refl 8412
law 8450
subst 8416 8411 8374 8449 8451
+ 8393 1
+ 8388 8440
= 8453 8454
* 17 739
+ 8456 5
+ 8457 1
+ 8456 8
= 8458 8459
all 8460
spec 23 8369 1488
spec 8461 8381 8462
spec 8455 112 8463
subst 8410 8412 8375 8452 8464
refl 8405
law 8466
subst 8409 8404 8375 8465 8467
+ 8394 1
+ 8387 8453
= 8469 8470
* 17 8427
+ 8472 5
+ 8473 1
+ 8472 8
= 8474 8475
all 8476
spec 23 8368 1488
spec 8477 8382 8478
spec 8471 112 8479
subst 8403 8405 8376 8468 8480
refl 8399
law 8482
subst 8402 8398 8376 8481 8483
+ 8395 1
+ 5 8469
= 8485 8486
spec 23 1 1488
spec 22 8383 8488
spec 8487 112 8489
subst 8397 8399 8377 8484 8490
= 8347 1895
= 8346 1
+ 8367 225
+ 51 8494
* 13 8495
+ 8386 732
+ 51 8497
* 5926 8498
= 8499 1
+ 8368 8369
+ 1 8501
+ 8502 8381
+ 8387 8388
+ 5 8504
+ 8505 8392
= 8506 1
+ 8501 8381
+ 1 8508
+ 8504 8392
+ 5 8510
= 8511 8
+ 8504 1
+ 8387 8415
= 8513 8514
spec 8477 8369 8478
spec 8515 8381 8516
refl 8509
law 8518
subst 8512 8508 8383 8517 8519
+ 8505 1
+ 5 8513
= 8521 8522
spec 22 8501 8488
spec 8523 8381 8524
subst 8507 8509 8384 8520 8525
* 1 8495
* 5 8495
+ 8527 8528
* 5 8498
* 17 8498
+ 8530 8531
= 8532 1
+ 8502 8528
+ 8505 8531
= 8535 8521
= 8531 1
* 5 51
* 5 8494
+ 8538 8539
* 17 51
* 17 8497
+ 8541 8542
= 8543 1
+ 5 8539
+ 17 8542
= 8546 25
+ 8386 1
* 17 8548
+ 8389 70
= 8549 8550
* 112 8
+ 148 532
= 8552 8553
all 8554
spec 74 5 1488
spec 8555 8367 8556
spec 8551 225 8557
refl 8545
law 8559
subst 8547 8539 8380 8558 8560
+ 1 8542
= 8543 8562
spec 53 5 1488
refl 8540
law 8565
subst 8563 8538 5 8564 8566
subst 8544 8545 8381 8561 8567
* 17 341
+ 8541 70
= 8569 8570
spec 8555 51 8556
spec 8571 8494 8572
subst 8537 8540 8381 8568 8573
refl 8534
law 8575
subst 8536 8528 8381 8574 8576
+ 1 8531
= 8532 8578
= 8530 1
* 1 8494
+ 52 8581
* 5 8497
+ 8538 8583
= 8584 1
+ 1 8581
+ 5 8583
= 8587 8
* 5 8548
+ 8387 59
= 8589 8590
spec 74 1 1488
spec 73 8367 8592
spec 8591 225 8593
refl 8586
law 8595
subst 8588 8581 8501 8594 8596
+ 1 8583
= 8584 8598
spec 53 1 1488
refl 8582
law 8601
subst 8599 52 1 8600 8602
subst 8585 8586 8502 8597 8603
* 5 341
+ 8538 59
= 8605 8606
spec 73 51 8592
spec 8607 8494 8608
subst 8580 8582 8502 8604 8609
refl 8529
law 8611
subst 8579 8527 8502 8610 8612
subst 8533 8534 8503 8577 8613
* 5926 1
+ 59 70
= 8615 8616
spec 80 1 1488
spec 79 5 8618
spec 8617 8495 8619
subst 8500 8529 8503 8614 8620
subst 8500 8503 8384 8526 8621
* 13 5619
* 5926 7294
= 8624 8615
= 7294 1
+ 8494 51
+ 8497 51
= 8628 1
+ 51 225
+ 8367 8630
+ 8386 341
+ 51 8548
= 8632 8633
+ 8427 8
+ 8427 1
+ 5 8636
= 8635 8637
all 8638
spec 34 8367 1488
spec 8639 51 8640
spec 8634 225 8641
+ 225 51
+ 8367 8643
+ 732 51
+ 8386 8645
= 8646 8548
+ 1 732
= 6671 8648
spec 15 225 1488
spec 8649 51 8650
refl 8644
law 8652
subst 8647 8643 8630 8651 8653
+ 8497 1
+ 8386 6671
= 8655 8656
+ 8427 5
+ 8658 1
= 8659 8635
all 8660
spec 23 8367 1488
spec 8661 225 8662
spec 8657 51 8663
subst 8629 8644 8631 8654 8664
subst 8629 8631 8495 8642 8665
s 8494
= 1 8628
+ 8494 0
s 8669
+ 8497 0
s 8671
= 8672 193
add0 8494
law 8674
refl 8670
law 8676
subst 8673 8669 8494 8675 8677
addS 8494 0
law 8679
subst 8629 8670 8667 8678 8680
refl 8627
law 8682
subst 8668 8627 8667 8681 8683
= 7294 193
= 7293 1
+ 51 127
* 8687 225
* 8630 732
= 8689 1
+ 225 8367
spec 8649 8367 8650
+ 5214 8367
* 51 732
+ 8694 8386
+ 1 8386
= 8695 8696
spec 56 225 1488
refl 8693
law 8699
subst 8697 5214 225 8698 8700
* 8630 1
* 225 1
+ 55 8703
= 8702 8704
+ 51 5
* 8706 1
+ 55 59
= 8707 8708
all 8709
spec 80 51 1488
spec 8710 127 8711
spec 8705 225 8712
subst 8690 8693 8691 8701 8713
subst 8690 8691 8494 8692 8714
* 1 732
= 7293 8716
= 226 1
+ 127 51
+ 1 225
= 6659 8720
spec 15 127 1488
spec 8721 51 8722
= 1 8643
= 8643 1
+ 127 0
s 8726
+ 225 0
s 8728
= 8729 193
add0 127
law 8731
refl 8727
law 8733
subst 8730 8726 127 8732 8734
addS 127 0
law 8736
subst 8725 8727 223 8735 8737
refl 8719
law 8739
subst 8724 8719 223 8738 8740
subst 8718 8719 8687 8723 8741
refl 5618
law 8743
subst 8717 223 8687 8742 8744
subst 8686 8688 8494 8715 8745
refl 5619
law 8747
subst 8685 5618 8494 8746 8748
subst 8626 8667 8627 8684 8749
subst 8626 8627 8495 8666 8750
refl 8623
law 8752
subst 8625 5619 8495 8751 8753
= 8346 7299
spec 7863 1 7864
refl 8342
law 8757
subst 8755 8 13 8756 8758
subst 8493 8623 8496 8754 8759
subst 8493 8496 8384 8622 8760
refl 8343
law 8762
subst 8492 8342 8384 8761 8763
subst 8379 8385 8377 8491 8764
subst 8378 8343 8377 8765 8763
+ 8374 8502
+ 8390 127
+ 8389 8768
+ 17 8769
+ 8770 8505
= 8771 1
+ 8369 8373
+ 8368 8773
+ 1 8774
+ 5 8775
+ 8388 8769
+ 8387 8777
+ 5 8778
+ 17 8779
= 8780 1
+ 5 8774
+ 1 8782
+ 17 8778
+ 5 8784
= 8785 8
= 8784 1
+ 5 8773
+ 8368 8788
+ 17 8777
+ 8387 8790
= 8791 8408
+ 17 8415
+ 8388 25
= 8793 8794
+ 5 113
= 8443 8796
all 8797
spec 34 5 1488
spec 8798 8369 8799
spec 8795 8373 8800
refl 8789
law 8802
subst 8792 8788 8375 8801 8803
+ 17 8408
+ 8387 25
= 8805 8806
spec 8798 8368 8799
spec 8807 8773 8808
subst 8787 8789 8376 8804 8809
refl 8783
law 8811
subst 8786 8782 8376 8810 8812
spec 8798 1 8799
spec 32 8774 8814
subst 8781 8783 8377 8813 8815
+ 8373 8502
+ 5 8817
+ 8769 8505
+ 17 8819
= 8820 25
= 8819 1
+ 8369 8372
+ 8368 8823
+ 1 8824
+ 8370 8825
+ 8388 8768
+ 8387 8827
+ 5 8828
+ 8389 8829
= 8830 1
+ 8370 8824
+ 1 8832
+ 8389 8828
+ 5 8834
= 8835 8
= 8834 1
+ 8370 8823
+ 8368 8838
+ 8389 8827
+ 8387 8840
= 8841 8408
+ 8389 8415
+ 8389 1
+ 8388 8844
= 8843 8845
+ 8428 1
+ 5 8847
= 8431 8848
all 8849
spec 34 8370 1488
spec 8850 8369 8851
spec 8846 8372 8852
refl 8839
law 8854
subst 8842 8838 8773 8853 8855
+ 8389 8408
+ 8387 8844
= 8857 8858
spec 8850 8368 8851
spec 8859 8823 8860
subst 8837 8839 8774 8856 8861
refl 8833
law 8863
subst 8836 8832 8774 8862 8864
+ 8389 8
+ 5 8844
= 8866 8867
spec 8850 1 8851
spec 8868 8824 8869
subst 8831 8833 8775 8865 8870
+ 8372 8502
+ 8370 8872
+ 8768 8505
+ 8389 8874
= 8875 8844
= 8874 1
+ 8369 112
+ 8368 8878
+ 1 8879
+ 8371 8880
+ 8388 127
+ 8387 8882
+ 5 8883
+ 8390 8884
= 8885 1
+ 8371 8879
+ 1 8887
+ 8390 8883
+ 5 8889
= 8890 8
= 8889 1
+ 8371 8878
+ 8368 8893
+ 8390 8882
+ 8387 8895
= 8896 8408
+ 8390 8415
+ 8388 8424
= 8898 8899
* 112 739
+ 8901 8
+ 8901 1
+ 5 8903
= 8902 8904
all 8905
spec 34 8371 1488
spec 8906 8369 8907
spec 8900 112 8908
refl 8894
law 8910
subst 8897 8893 8823 8909 8911
+ 8390 8408
+ 8387 8424
= 8913 8914
spec 8906 8368 8907
spec 8915 8878 8916
subst 8892 8894 8824 8912 8917
refl 8888
law 8919
subst 8891 8887 8824 8918 8920
+ 8390 8
+ 5 8424
= 8922 8923
spec 8906 1 8907
spec 8924 8879 8925
subst 8886 8888 8825 8921 8926
+ 112 8502
+ 8371 8928
+ 127 8505
+ 8390 8930
= 8931 8424
= 8930 1
+ 112 8501
+ 1 8934
+ 127 8504
+ 5 8936
= 8937 8
= 8936 1
+ 112 8369
+ 8368 8940
+ 127 8388
+ 8387 8942
= 8943 8408
spec 1896 8369 1897
refl 8941
law 8946
subst 8944 8940 8878 8945 8947
+ 127 8408
+ 8387 128
= 8949 8950
+ 225 8
+ 5 6659
= 8952 8953
all 8954
spec 34 112 1488
spec 8955 8368 8956
spec 8951 8369 8957
subst 8939 8941 8879 8948 8958
refl 8935
law 8960
subst 8938 8934 8879 8959 8961
+ 127 8
+ 5 128
= 8963 8964
spec 8955 1 8956
spec 8965 8501 8966
subst 8933 8935 8880 8962 8967
refl 8929
law 8969
subst 8932 8928 8880 8968 8970
+ 8768 1
+ 8390 128
= 8972 8973
+ 8901 5
+ 8975 1
= 8976 8902
all 8977
spec 23 8371 1488
spec 8978 112 8979
spec 8974 8502 8980
subst 8877 8929 8881 8971 8981
subst 8877 8881 8825 8927 8982
refl 8873
law 8984
subst 8876 8872 8825 8983 8985
+ 8769 1
+ 8389 8972
= 8987 8988
spec 8433 8372 8434
spec 8989 8502 8990
subst 8822 8873 8826 8986 8991
subst 8822 8826 8775 8871 8992
refl 8818
law 8994
subst 8821 8817 8775 8993 8995
+ 8770 1
+ 17 8987
= 8997 8998
spec 8445 8373 8446
spec 8999 8502 9000
subst 8772 8818 8776 8996 9001
subst 8772 8776 8377 8816 9002
+ 8374 8118
+ 8770 8359
= 9005 8997
= 8359 1
* 8495 1
* 8498 5
= 9009 1
* 8494 1
+ 55 9011
* 8497 5
+ 342 9013
= 9014 1
+ 1 9011
+ 5 9013
= 9017 8
= 9013 1
* 8367 1
+ 9020 8703
* 8386 5
* 732 5
+ 9022 9023
= 9024 1
+ 8368 8703
+ 8387 9023
= 9027 8408
* 732 1
= 9029 8716
spec 66 225 1488
spec 9030 1 9031
refl 9026
law 9033
subst 9028 8703 8369 9032 9034
+ 1 9023
= 9024 9036
= 9022 1
* 127 8369
* 225 8388
= 9040 1
* 1 127
* 9042 225
* 8371 1
* 5 8703
= 9044 9045
spec 86 1 1488
spec 85 127 9047
spec 9046 225 9048
* 127 1
* 9050 225
* 225 5
* 9052 732
= 9053 8716
= 8703 8369
spec 66 127 1488
spec 9055 1 9056
refl 9051
law 9058
subst 9054 9050 9042 9057 9059
= 1 9053
* 9052 1
* 225 59
= 9062 9063
* 9023 1
* 732 59
= 9065 9066
all 9067
spec 86 127 1488
spec 9068 1 9069
spec 9064 225 9070
subst 9061 9051 9039 9071 9059
subst 9041 9051 9043 9060 9072
subst 9041 9043 8368 9049 9073
* 127 8703
* 225 9023
= 9076 8703
refl 9075
law 9078
subst 9077 8703 8369 9032 9079
* 8386 1
* 225 9029
= 9081 9082
spec 9068 225 9069
spec 9083 1 9084
subst 9038 9075 9039 9080 9085
subst 9038 9039 8368 9074 9086
refl 9021
law 9088
subst 9037 9020 8368 9087 9089
subst 9025 9026 8501 9035 9090
* 8497 1
+ 9081 9029
= 9092 9093
* 8658 1
* 8427 1
+ 9096 59
= 9095 9097
all 9098
spec 80 8367 1488
spec 9099 225 9100
spec 9094 1 9101
subst 9019 9021 8501 9091 9102
refl 9016
law 9104
subst 9018 9011 8501 9103 9105
+ 1 9013
= 9014 9107
spec 56 1 1488
refl 9012
law 9110
subst 9108 55 1 9109 9111
subst 9015 9016 8502 9106 9112
* 8498 1
+ 55 9092
= 9114 9115
spec 8710 8494 8711
spec 9116 1 9117
subst 9010 9012 8502 9113 9118
= 8359 64
subst 9120 5619 8495 8751 8362
subst 9007 9008 8502 9119 9121
refl 9004
law 9123
subst 9006 8118 8502 9122 9124
+ 1 8359
= 8365 9126
= 8356 1
= 8356 1895
= 8355 1
= 8355 70
refl 8349
law 9132
subst 9131 5619 8495 8751 9133
subst 9130 8528 8381 8574 9134
refl 8350
law 9136
subst 9129 8349 8381 9135 9137
subst 9128 8411 8374 8449 9138
+ 8350 8118
refl 9140
law 9141
subst 9127 8350 8374 9139 9142
subst 8366 9004 8767 9125 9143
subst 8366 8767 8377 9003 9144
subst 8366 8377 8343 8766 9145
subst 8358 8118 17 8364 9146
subst 8348 8350 732 8354 9147
mp 8344 8345 9148
intro 9149
mp 8341 1488 9150
intro 9151
gen 9152
mp 8335 1488 9153
intro 9154
dne 9155
mp 8332 1488 9156
intro 9157
gen 9158
mp 317 8327 9159
intro 9160
dne 9161
mp 699 8321 9162
intro 9163
intro 9164
intro 9165
gen 9166
gen 9167
gen 9168
gen 9169
gen 9170
mp 709 8314 9171
intro 9172
* 127 112
+ 9174 17
* 811 9175
+ 112 9176
= 9177 1
* 5 112
* 1 9179
* 17 112
* 1 9181
* 112 112
* 17 9183
* 1 9184
+ 17 9181
+ 5 9186
+ 9185 9187
+ 9182 9188
+ 9180 9189
+ 64 9190
* 5 9175
+ 9192 112
* 9193 223
+ 9194 17
= 1 9195
= 9195 1
+ 9185 9186
+ 9182 9198
+ 9180 9199
+ 64 9200
+ 9201 5
* 5 17
* 17 127
* 5 9204
* 112 127
* 5 9206
* 127 127
* 112 9208
* 5 9209
+ 112 9206
+ 9210 9211
+ 9207 9212
+ 9205 9213
+ 9203 9214
+ 9215 17
= 9216 1
+ 9200 5
+ 64 9218
+ 9214 17
+ 9203 9220
+ 9203 1
= 9221 9222
= 9220 1
+ 9199 5
+ 9180 9225
+ 9213 17
+ 9205 9227
+ 9205 1
= 9228 9229
= 9227 1
+ 9198 5
+ 9182 9232
+ 9212 17
+ 9207 9234
+ 9207 1
= 9235 9236
= 9234 1
+ 9186 5
+ 9185 9239
+ 9211 17
+ 9210 9241
+ 9210 1
= 9242 9243
= 9241 1
+ 5 9181
+ 17 9246
+ 112 25
+ 17 113
= 9248 9249
all 8965
spec 34 17 1488
spec 9251 5 9252
spec 9250 9181 9253
+ 9181 5
+ 17 9255
+ 9206 17
+ 112 9257
= 9258 113
+ 9206 1
+ 1 9206
= 9260 9261
spec 15 9181 1488
spec 9262 5 9263
refl 9256
law 9265
subst 9259 9255 9246 9264 9266
+ 9211 1
+ 112 9260
= 9268 9269
+ 1651 1
= 9271 8963
all 9272
spec 23 17 1488
spec 9273 9181 9274
spec 9270 5 9275
subst 9245 9256 9247 9267 9276
subst 9245 9247 9187 9254 9277
refl 9240
law 9279
subst 9244 9239 9187 9278 9280
+ 9212 1
+ 9210 9268
= 9282 9283
* 225 225
* 127 9285
* 17 9286
+ 9287 5
+ 9288 1
+ 9287 8
= 9289 9290
all 9291
spec 23 9185 1488
spec 9292 9186 9293
spec 9284 5 9294
subst 9238 9240 9188 9281 9295
refl 9233
law 9297
subst 9237 9232 9188 9296 9298
+ 9213 1
+ 9207 9282
= 9300 9301
* 17 8367
+ 9303 5
+ 9304 1
+ 9303 8
= 9305 9306
all 9307
spec 23 9182 1488
spec 9308 9198 9309
spec 9302 5 9310
subst 9231 9233 9189 9299 9311
refl 9226
law 9313
subst 9230 9225 9189 9312 9314
+ 9214 1
+ 9205 9300
= 9316 9317
* 112 225
* 17 9319
+ 9320 5
+ 9321 1
+ 9320 8
= 9322 9323
all 9324
spec 23 9180 1488
spec 9325 9199 9326
spec 9318 5 9327
subst 9224 9226 9190 9315 9328
refl 9219
law 9330
subst 9223 9218 9190 9329 9331
+ 9215 1
+ 9203 9316
= 9333 9334
+ 9255 1
+ 9181 8
= 9336 9337
all 9338
spec 23 64 1488
spec 9339 9200 9340
spec 9335 5 9341
subst 9217 9219 9191 9332 9342
= 9195 42
= 9194 1
+ 9182 17
+ 64 9346
+ 51 112
* 9347 9348
+ 9207 112
+ 9203 9350
* 9351 8687
= 9352 1
+ 64 9180
+ 9354 9199
+ 9203 9205
+ 9356 1
+ 9203 9229
= 9357 9358
spec 9339 9180 9340
spec 9359 9199 9360
* 64 9348
* 9346 9348
+ 9362 9363
* 9203 8687
* 9350 8687
+ 9365 9366
= 9367 1
+ 9354 9363
+ 9356 9366
= 9370 9357
= 9366 1
+ 9182 9185
+ 9373 9186
+ 9207 9210
+ 9375 1
+ 9207 9243
= 9376 9377
spec 9308 9185 9309
spec 9378 9186 9379
* 9182 9348
* 17 9348
+ 9381 9382
* 9207 8687
* 112 8687
+ 9384 9385
= 9386 1
+ 9373 9382
+ 9375 9385
= 9389 9376
= 9385 1
+ 8541 9181
* 112 51
+ 9393 9206
= 9394 9261
spec 53 17 1488
refl 9392
law 9397
subst 9395 8541 17 9396 9398
* 112 341
+ 9393 532
= 9400 9401
* 127 8
* 127 5
+ 9404 9050
= 9403 9405
all 9406
spec 74 17 1488
spec 9407 51 9408
spec 9402 112 9409
subst 9391 9392 9186 9399 9410
refl 9388
law 9412
subst 9390 9382 9186 9411 9413
+ 1 9385
= 9386 9415
= 9384 1
* 9182 51
* 9182 112
+ 9418 9419
* 9207 51
* 9207 127
+ 9421 9422
= 9423 1
+ 9182 9419
+ 9207 9422
= 9426 9236
= 9422 1
* 9181 112
* 1 9429
* 9206 127
* 5 9431
= 9432 59
* 9206 1
* 112 9050
= 9434 9435
* 9404 1
* 127 59
= 9437 9438
all 9439
spec 86 17 1488
spec 9440 112 9441
spec 9436 112 9442
refl 9430
law 9444
subst 9433 9429 9184 9443 9445
* 9207 1
* 5 9434
= 9447 9448
spec 85 9181 9047
spec 9449 112 9450
subst 9428 9430 9185 9446 9451
refl 9425
law 9453
subst 9427 9419 9185 9452 9454
+ 1 9422
= 9423 9456
spec 53 9182 1488
refl 9420
law 9459
subst 9457 9418 9182 9458 9460
subst 9424 9425 9373 9455 9461
* 9207 341
+ 9421 9447
= 9463 9464
* 9303 8
* 9303 5
* 9303 1
+ 9467 9468
= 9466 9469
all 9470
spec 74 9182 1488
spec 9471 51 9472
spec 9465 112 9473
subst 9417 9420 9373 9462 9474
refl 9383
law 9476
subst 9416 9381 9373 9475 9477
subst 9387 9388 9374 9414 9478
* 9350 1
+ 9447 532
= 9480 9481
* 9304 1
+ 9468 59
= 9483 9484
all 9485
spec 80 9182 1488
spec 9486 17 9487
spec 9482 9348 9488
subst 9372 9383 9374 9479 9489
subst 9372 9374 9199 9380 9490
refl 9369
law 9492
subst 9371 9363 9199 9491 9493
+ 1 9366
= 9367 9495
= 9365 1
* 64 51
* 64 112
+ 9498 9499
* 9203 51
* 9203 127
+ 9501 9502
= 9503 1
+ 64 9499
+ 9203 9502
= 9506 9222
* 9203 1
* 5 70
= 9508 9509
spec 85 5 9047
spec 9510 112 9511
refl 9505
law 9513
subst 9507 9499 9180 9512 9514
+ 1 9502
= 9503 9516
spec 53 64 1488
refl 9500
law 9519
subst 9517 9498 64 9518 9520
subst 9504 9505 9354 9515 9521
* 9203 341
+ 9501 9508
= 9523 9524
* 9181 8
* 9181 5
* 9181 1
+ 9527 9528
= 9526 9529
all 9530
spec 74 64 1488
spec 9531 51 9532
spec 9525 112 9533
subst 9497 9500 9354 9522 9534
refl 9364
law 9536
subst 9496 9362 9354 9535 9537
subst 9368 9369 9355 9494 9538
* 9351 1
+ 9508 9480
= 9540 9541
* 9255 1
+ 9528 59
= 9543 9544
all 9545
spec 80 64 1488
spec 9546 9346 9547
spec 9542 9348 9548
subst 9353 9364 9355 9539 9549
subst 9353 9355 9201 9361 9550
* 9347 246
* 9351 223
= 9553 9540
= 223 1
+ 112 51
spec 1896 51 1897
= 1 8719
= 8719 1
+ 112 0
s 9560
= 8727 193
add0 112
law 9563
refl 9561
law 9565
subst 9562 9560 112 9564 9566
addS 112 0
law 9568
subst 9559 9561 246 9567 9569
refl 9556
law 9571
subst 9558 9556 246 9570 9572
subst 9555 9556 9348 9557 9573
refl 9552
law 9575
subst 9554 246 9348 9574 9576
* 1 223
= 9194 9578
= 9193 1
+ 64 9182
+ 9581 17
+ 9203 9207
+ 9583 1
+ 9203 9236
= 9584 9585
spec 9339 9182 9340
spec 9586 17 9587
= 9193 1653
= 9192 1
* 1 9246
* 5 25
+ 9203 59
= 9592 9593
spec 73 5 8592
spec 9594 9181 9595
= 9192 59
= 9175 1
= 9175 42
= 9050 9042
spec 66 112 1488
spec 9600 17 9601
refl 678
law 9603
subst 9599 588 9181 9602 9604
subst 9598 9255 9246 9264 9605
refl 681
law 9607
subst 9597 678 9246 9606 9608
subst 9590 9591 9581 9596 9609
refl 682
law 9611
subst 9589 681 9581 9610 9612
subst 9580 9582 9347 9588 9613
refl 683
law 9615
subst 9579 682 9347 9614 9616
subst 9345 9552 9349 9577 9617
subst 9345 9349 9201 9551 9618
refl 684
law 9620
subst 9344 683 9201 9619 9621
subst 9197 9202 9191 9343 9622
subst 9196 684 9191 9623 9621
+ 9185 9246
+ 9182 9625
+ 9180 9626
+ 64 9627
+ 17 9628
+ 17 9206
+ 9210 9630
+ 9207 9631
+ 9205 9632
+ 9203 9633
+ 112 9634
= 9635 1
+ 17 9627
+ 64 9637
+ 112 9633
+ 9203 9639
= 9640 9222
= 9639 1
+ 17 9626
+ 9180 9643
+ 112 9632
+ 9205 9645
= 9646 9229
= 9645 1
+ 17 9625
+ 9182 9649
+ 112 9631
+ 9207 9651
= 9652 9236
= 9651 1
+ 9185 9247
+ 112 9630
+ 9210 9656
= 9657 9243
refl 9655
law 9659
subst 9658 9247 9187 9254 9660
+ 112 9243
+ 9210 113
= 9662 9663
spec 9251 9185 9252
spec 9664 9246 9665
subst 9654 9655 9188 9661 9666
refl 9650
law 9668
subst 9653 9649 9188 9667 9669
+ 112 9236
+ 9207 113
= 9671 9672
spec 9251 9182 9252
spec 9673 9625 9674
subst 9648 9650 9189 9670 9675
refl 9644
law 9677
subst 9647 9643 9189 9676 9678
+ 112 9229
+ 9205 113
= 9680 9681
spec 9251 9180 9252
spec 9682 9626 9683
subst 9642 9644 9190 9679 9684
refl 9638
law 9686
subst 9641 9637 9190 9685 9687
+ 112 9222
+ 9203 113
= 9689 9690
spec 9251 64 9252
spec 9691 9627 9692
subst 9636 9638 9191 9688 9693
= 9177 113
= 9176 1
* 1 112
+ 1 9697
+ 51 9698
* 9699 9246
* 5 127
+ 5 9701
+ 51 9702
* 9703 9630
= 9704 1
+ 9180 9373
+ 64 9706
+ 9246 9707
+ 9205 9375
+ 9203 9709
+ 9630 9710
= 9711 1
+ 9185 9181
+ 9182 9713
+ 9180 9714
+ 64 9715
+ 5 9716
+ 9210 9206
+ 9207 9718
+ 9205 9719
+ 9203 9720
+ 17 9721
= 9722 1
+ 5 9715
+ 64 9724
+ 17 9720
+ 9203 9726
= 9727 9222
= 9726 1
+ 5 9714
+ 9180 9730
+ 17 9719
+ 9205 9732
= 9733 9229
= 9732 1
+ 5 9713
+ 9182 9736
+ 17 9718
+ 9207 9738
= 9739 9236
+ 17 9243
+ 9210 25
= 9741 9742
spec 8798 9185 8799
spec 9743 9181 9744
refl 9737
law 9746
subst 9740 9736 9625 9745 9747
+ 17 9236
+ 9207 25
= 9749 9750
spec 8798 9182 8799
spec 9751 9713 9752
subst 9735 9737 9626 9748 9753
refl 9731
law 9755
subst 9734 9730 9626 9754 9756
+ 17 9229
+ 9205 25
= 9758 9759
spec 8798 9180 8799
spec 9760 9714 9761
subst 9729 9731 9627 9757 9762
refl 9725
law 9764
subst 9728 9724 9627 9763 9765
+ 17 9222
+ 9203 25
= 9767 9768
spec 8798 64 8799
spec 9769 9715 9770
subst 9723 9725 9628 9766 9771
+ 9181 9707
+ 5 9773
+ 9206 9710
+ 17 9775
= 9776 25
= 9775 1
+ 9181 9706
+ 64 9779
+ 9206 9709
+ 9203 9781
= 9782 9222
= 9781 1
+ 9181 9373
+ 9180 9785
+ 9206 9375
+ 9205 9787
= 9788 9229
= 9787 1
+ 9181 9185
+ 9182 9791
+ 9206 9210
+ 9207 9793
= 9794 9236
spec 9262 9185 9263
refl 9792
law 9797
subst 9795 9791 9713 9796 9798
+ 9206 9236
+ 9207 9260
= 9800 9801
+ 8367 8
+ 8367 1
+ 5 9804
= 9803 9805
all 9806
spec 34 9181 1488
spec 9807 9182 9808
spec 9802 9185 9809
subst 9790 9792 9714 9799 9810
refl 9786
law 9812
subst 9789 9785 9714 9811 9813
+ 9206 9229
+ 9205 9260
= 9815 9816
spec 9807 9180 9808
spec 9817 9373 9818
subst 9784 9786 9715 9814 9819
refl 9780
law 9821
subst 9783 9779 9715 9820 9822
+ 9206 9222
+ 9203 9260
= 9824 9825
spec 9807 64 9808
spec 9826 9706 9827
subst 9778 9780 9716 9823 9828
refl 9774
law 9830
subst 9777 9773 9716 9829 9831
+ 9630 1
+ 17 9260
= 9833 9834
spec 8445 9181 8446
spec 9835 9707 9836
subst 9712 9774 9717 9832 9837
subst 9712 9717 9628 9772 9838
* 51 9246
* 9698 9246
+ 9840 9841
* 51 9630
* 9702 9630
+ 9843 9844
= 9845 1
+ 9246 9841
+ 9630 9844
= 9848 9833
= 9844 1
+ 9180 9185
+ 9581 9851
+ 9205 9210
+ 9583 9853
= 9854 1
+ 9182 9851
+ 64 9856
+ 9207 9853
+ 9203 9858
= 9859 9222
+ 9207 9229
+ 9205 9236
= 9861 9862
+ 9303 1
+ 5 9864
= 9306 9865
all 9866
spec 34 9182 1488
spec 9867 9180 9868
spec 9863 9185 9869
refl 9857
law 9871
subst 9860 9856 9706 9870 9872
spec 9586 9851 9587
subst 9855 9857 9707 9873 9874
* 9697 9246
+ 9591 9876
* 5 9630
* 9701 9630
+ 9878 9879
= 9880 1
+ 9581 9876
+ 9583 9879
= 9883 9584
= 9879 1
* 9697 5
* 9697 9181
+ 9886 9887
* 9701 17
* 9701 9206
+ 9889 9890
= 9891 1
+ 9180 9887
+ 9205 9890
= 9894 9229
= 9890 1
* 112 9181
* 1 9897
* 127 9206
* 5 9899
= 9900 59
= 9899 1
* 588 112
* 9174 127
= 9904 9042
refl 9903
law 9906
subst 9905 588 9181 9602 9907
= 1 9904
* 9174 1
* 127 532
= 9910 9911
all 9064
spec 86 112 1488
spec 9913 17 9914
spec 9912 112 9915
subst 9909 9903 9897 9916 9907
subst 9902 9903 9429 9908 9917
subst 9902 9429 9184 9443 9918
refl 9898
law 9920
subst 9901 9897 9184 9919 9921
* 9701 1
* 5 9050
= 9923 9924
spec 85 112 9047
spec 9925 9181 9926
subst 9896 9898 9185 9922 9927
refl 9893
law 9929
subst 9895 9887 9185 9928 9930
+ 1 9890
= 9891 9932
= 9889 1
* 1 148
* 5 146
= 9936 59
spec 9600 5 9601
refl 9935
law 9939
subst 9937 148 9179 9938 9940
spec 9925 5 9926
subst 9934 9935 9180 9941 9942
refl 9888
law 9944
subst 9933 9886 9180 9943 9945
subst 9892 9893 9851 9931 9946
* 9701 25
+ 9889 9923
= 9948 9949
* 17 225
* 9951 8
* 9951 5
* 9951 1
+ 9953 9954
= 9952 9955
all 9956
spec 74 9697 1488
spec 9957 5 9958
spec 9950 9181 9959
subst 9885 9888 9851 9947 9960
refl 9882
law 9962
subst 9884 9876 9851 9961 9963
+ 1 9879
= 9880 9965
refl 9877
law 9967
subst 9966 9591 9581 9596 9968
subst 9881 9882 9852 9964 9969
* 9702 1
+ 59 9923
= 9971 9972
spec 79 9697 8618
spec 9973 9246 9974
subst 9850 9877 9852 9970 9975
subst 9850 9852 9707 9875 9976
refl 9847
law 9978
subst 9849 9841 9707 9977 9979
+ 1 9844
= 9845 9981
= 9843 1
* 51 9181
+ 342 9984
* 51 9206
+ 4330 9986
= 9987 1
+ 5 9984
+ 17 9986
= 9990 25
spec 56 9181 1488
refl 9989
law 9993
subst 9991 9984 9181 9992 9994
+ 1 9986
= 9987 9996
spec 56 5 1488
refl 9985
law 9999
subst 9997 342 5 9998 10000
subst 9988 9989 9246 9995 10001
* 51 25
+ 4330 55
= 10003 10004
* 51 8
+ 342 55
= 10006 10007
all 10008
spec 74 51 1488
spec 10009 5 10010
spec 10005 9181 10011
subst 9983 9985 9246 10002 10012
refl 9842
law 10014
subst 9982 9840 9246 10013 10015
subst 9846 9847 9708 9980 10016
* 9703 1
+ 55 9971
= 10018 10019
spec 8710 9698 8711
spec 10020 9246 10021
subst 9705 9842 9708 10017 10022
subst 9705 9708 9628 9839 10023
* 9699 678
* 9703 9175
= 10026 10018
refl 10025
law 10028
subst 10027 678 9246 9606 10029
* 1 9175
= 9176 10031
= 811 1
+ 9698 51
+ 9702 51
= 10035 1
+ 51 9697
+ 1 10037
+ 5 341
+ 51 8
= 10039 10040
spec 34 1 1488
spec 33 51 10042
spec 10041 9697 10043
+ 9697 51
+ 1 10045
+ 9701 51
+ 5 10047
= 10048 8
+ 9701 1
+ 1 9701
= 10050 10051
spec 15 9697 1488
spec 10052 51 10053
refl 10046
law 10055
subst 10049 10045 10037 10054 10056
+ 9702 1
+ 5 10050
= 10058 10059
spec 22 9697 8488
spec 10060 51 10061
subst 10036 10046 10038 10057 10062
subst 10036 10038 9699 10044 10063
s 9698
= 1 10035
+ 9698 0
s 10067
+ 9702 0
s 10069
= 10070 193
add0 9698
law 10072
refl 10068
law 10074
subst 10071 10067 9698 10073 10075
addS 9698 0
law 10077
subst 10036 10068 10065 10076 10078
refl 10034
law 10080
subst 10066 10034 10065 10079 10081
= 811 193
= 231 1
* 9348 1
* 8687 5
= 10086 1
+ 55 532
+ 342 9404
= 10089 1
+ 1 532
+ 5 9404
= 10092 8
spec 9600 1 9601
refl 10091
law 10095
subst 10093 532 9697 10094 10096
+ 1 9404
= 10089 10098
refl 10088
law 10100
subst 10099 55 1 9109 10101
subst 10090 10091 9698 10097 10102
* 8687 1
+ 55 9050
= 10104 10105
spec 8710 112 8711
spec 10106 1 10107
subst 10087 10088 9698 10103 10108
= 231 64
refl 251
law 10111
subst 10110 246 9348 9574 10112
subst 10084 10085 9698 10109 10113
refl 677
law 10115
subst 10083 251 9698 10114 10116
subst 10033 10065 10034 10082 10117
subst 10033 10034 9699 10064 10118
refl 679
law 10120
subst 10032 677 9699 10119 10121
subst 9696 10025 9700 10030 10122
subst 9696 9700 9628 10024 10123
refl 680
law 10125
subst 9695 679 9628 10124 10126
subst 9178 9629 9191 9694 10127
subst 9178 9191 684 9624 10128
gen 10129
gen 10130
gen 10131
gen 10132
mp 689 9173 10133
intro 10134
imp 658 7892
all 10136
imp 10137 89
all 10138
imp 10139 89
imp 204 10140
all 10141
spec 10141 1 1488
spec 92 1 1488
mp 92 10143 10144
intro 10145
imp 263 7892
all 10147
imp 10148 89
all 10149
imp 10150 89
imp 219 10151
imp 10141 10152
all 10153
= 7 0
imp 10155 89
all 10156
imp 10157 89
imp 10158 667
all 10159
imp 10160 89
all 10161
imp 10162 89
imp 97 10163
ind 10141
* 6 112
s 10166
* 10167 1
* 279 0
s 10169
= 10168 10170
imp 10171 89
all 10172
imp 10173 89
imp 10158 10174
all 10175
spec 10161 0 1488
spec 181 1 1488
imp 97 186
imp 7152 10179
= 419 17
imp 10181 89
all 10182
imp 10183 89
imp 108 7192
imp 10184 10185
all 10186
spec 125 193 1488
spec 10187 0 10188
spec 10180 1 10189
mp 10158 10190 1488
mp 97 10191 1977
mp 180 10178 10192
intro 10193
dne 10194
intro 10195
gen 10196
mp 10176 10177 10197
intro 10198
intro 10199
mp 10164 10165 10200
spec 7829 5 7830
mp 102 10202 7832
mp 219 10203 1488
mp 204 1488 10204
= 7 223
imp 10206 89
all 10207
imp 10208 89
* 7294 17
s 10210
= 7902 10211
imp 10212 89
all 10213
imp 10214 89
imp 10209 10215
all 10216
imp 10217 89
all 10218
imp 10219 89
* 619 5
= 10221 8119
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
all 10226
= 113 112
imp 10228 89
all 10229
imp 10230 89
* 734 5
= 10232 8131
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
imp 7885 10239
imp 8057 10240
imp 7292 10241
imp 7285 10242
imp 6820 7342
imp 523 10244
all 10245
* 830 5
s 8157
= 10247 10248
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 219 10255
imp 7423 10256
imp 10246 10257
imp 7338 10258
all 10259
= 341 739
imp 10261 89
all 10262
imp 10263 89
= 59 835
imp 10265 89
all 10266
imp 10267 89
imp 603 10268
imp 523 10269
all 10270
* 863 5
* 4903 1
s 10273
= 10272 10274
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 219 10281
imp 614 10282
imp 10271 10283
imp 10264 10284
all 10285
all 10286
spec 635 112 1488
spec 10287 17 10288
spec 10260 17 10289
spec 10243 5 10290
mp 599 10291 1488
mp 610 10292 1488
spec 92 17 1488
mp 10231 10293 10294
mp 885 10295 1488
= 7 226
imp 10297 89
all 10298
imp 10299 89
* 8250 17
s 10301
= 8282 10302
imp 10303 89
all 10304
imp 10305 89
imp 10300 10306
all 10307
imp 10308 89
all 10309
imp 10310 89
= 7 1143
imp 10312 89
all 10313
imp 10314 89
* 7579 1
* 7610 17
s 10317
= 10316 10318
imp 10319 89
all 10320
imp 10321 89
imp 10315 10322
all 10323
imp 10324 89
all 10325
imp 10326 89
* 127 10302
+ 10328 17
* 8250 10329
s 10330
= 8282 10331
imp 10332 89
all 10333
imp 10334 89
imp 10300 10335
all 10336
* 17 8119
+ 10338 1
spec 10325 10339 1488
* 863 1
= 10341 5
imp 10342 89
all 10343
imp 10344 89
s 8359
* 7956 10346
* 112 10346
+ 10348 5
* 7294 10349
s 10350
= 1 10331
* 8250 1
s 10353
* 127 10354
+ 10355 1
* 8250 10356
s 10357
* 8252 10354
= 10358 10359
* 7610 1
s 10361
* 5 10362
+ 10363 1
* 7610 10364
s 10365
* 7610 5
s 10367
* 10368 10362
= 10366 10369
all 10370
spec 646 7294 1488
spec 10371 112 10372
spec 10360 5 10373
refl 10351
law 10375
subst 10352 10351 10347 10374 10376
imp 2910 89
* 8252 10302
= 8282 10379
imp 10380 89
all 10381
imp 10382 89
* 7610 225
s 10384
= 10341 10385
imp 10386 89
all 10387
imp 10388 89
* 10385 5
= 10341 10390
imp 10391 89
all 10392
imp 10393 89
imp 10389 10394
= 8202 17
imp 10396 89
all 10397
imp 10398 89
= 8202 69
imp 10400 89
all 10401
imp 10402 89
imp 10399 10403
all 10404
* 193 732
s 10406
spec 543 10407 1488
spec 10405 7956 10408
spec 10395 10346 10409
= 7 225
imp 10411 89
all 10412
imp 10413 89
= 10316 10385
imp 10415 89
all 10416
imp 10417 89
imp 8279 10418
spec 10419 1 1488
spec 210 1 1488
spec 209 127 10421
spec 546 1 1488
spec 545 127 10423
mp 10300 10424 1488
mp 6667 10422 10425
mp 10378 10426 1488
mp 10414 10420 10427
mp 8286 10410 10428
mp 10383 1488 10429
intro 10430
* 7610 112
s 10432
* 10385 10433
= 10316 10434
imp 10435 89
all 10436
imp 10437 89
subst 1487 1 127 1488 1492
* 1143 835
s 10440
* 10441 1
= 10442 5
imp 10443 89
all 10444
imp 10445 89
* 10346 7956
= 1 10379
* 8252 1
* 1 8252
= 10449 10450
spec 66 7956 1488
spec 10451 10346 10452
refl 10347
law 10454
subst 10448 10347 10447 10453 10455
* 4854 1
= 10457 10302
imp 10458 89
all 10459
imp 10460 89
= 10442 10433
imp 10462 89
all 10463
imp 10464 89
* 10433 5
= 10442 10466
imp 10467 89
all 10468
imp 10469 89
imp 10465 10470
* 903 868
s 10472
* 10473 1
= 10474 17
imp 10475 89
all 10476
imp 10477 89
= 10474 69
imp 10479 89
all 10480
imp 10481 89
imp 10478 10482
all 10483
spec 543 4802 1488
spec 10484 10346 10485
spec 10471 7956 10486
* 4802 17
= 10488 10346
spec 10459 17 1488
mp 10489 10490 1488
intro 10491
mp 10461 10487 10492
subst 10446 10447 10347 10456 10493
subst 10438 127 1 10439 10494
mp 10383 1488 10495
intro 10496
mp 10378 10431 10497
intro 10498
dne 10499
subst 10345 10347 10351 10377 10500
intro 10501
gen 10502
mp 10337 10340 10503
intro 10504
mp 10327 1488 10505
intro 10506
gen 10507
mp 10224 1488 10508
intro 10509
dne 10510
mp 10311 1488 10511
intro 10512
gen 10513
mp 10227 10296 10514
intro 10515
dne 10516
mp 10220 1488 10517
intro 10518
gen 10519
mp 10139 10205 10520
intro 10521
dne 10522
intro 10523
intro 10524
gen 10525
mp 10154 10201 10526
mp 10142 10146 10527
intro 10528
intro 10529
gen 10530
gen 10531
mp 676 10135 10532
intro 10533
s 148
* 17 10535
+ 10536 5
* 112 10537
s 10538
= 10539 1
* 17 17
* 5 10541
* 1 10542
* 1 17
+ 10544 9203
+ 10543 10545
+ 51 10546
s 588
* 10548 10535
= 1 10549
= 10549 1
+ 51 9203
+ 51 10544
* 10552 10553
+ 51 9181
+ 51 9179
* 10555 10556
= 10557 1
+ 10543 9203
+ 10553 10559
* 5 9184
+ 10561 9181
+ 10556 10562
= 10563 1
+ 10544 10559
+ 51 10565
+ 9179 10562
+ 51 10567
= 10568 341
+ 10561 1
+ 9179 10570
+ 9179 1
+ 10561 10572
= 10571 10573
+ 9204 8
+ 9204 1
+ 5 10576
= 10575 10577
all 10578
spec 34 10544 1488
spec 10579 10543 10580
spec 10574 9203 10581
refl 10566
law 10583
subst 10569 10565 10546 10582 10584
+ 10556 1
+ 51 10572
= 10586 10587
+ 8706 1
= 10589 10040
all 10590
spec 23 51 1488
spec 10591 10544 10592
spec 10588 10559 10593
subst 10564 10566 10547 10585 10594
* 51 10553
* 9203 10553
+ 10596 10597
* 51 10556
* 9181 10556
+ 10599 10600
= 10601 1
+ 10553 10597
+ 10556 10600
= 10604 10586
= 10600 1
+ 9203 10543
+ 9181 1
+ 1 9181
= 10608 10609
spec 15 9203 1488
spec 10610 10543 10611
* 9203 10544
+ 9501 10613
* 9181 51
* 9181 9179
+ 10615 10616
= 10617 1
+ 9203 10613
+ 9181 10616
= 10620 10608
= 10616 1
* 1 10541
* 5 10623
* 5 9183
* 17 10625
= 10626 1
* 64 10541
spec 9510 10541 9511
* 59 10541
* 69 9183
* 1 9183
= 10631 10632
= 70 10544
spec 66 5 1488
spec 10634 1 10635
refl 10630
law 10637
subst 10633 59 64 10636 10638
= 1 10631
* 148 1
* 112 59
= 10641 10642
all 10643
spec 86 5 1488
spec 10644 1 10645
spec 84 10541 10646
subst 10640 10630 10624 10647 10638
subst 10627 10630 10628 10639 10648
subst 10627 10628 10543 10629 10649
* 17 10544
* 5 10651
* 112 9179
* 17 10653
= 10654 70
= 10653 1
* 10544 17
* 9179 1
* 5 532
= 10658 10659
spec 85 17 9047
spec 10660 17 10661
* 70 17
* 148 112
= 10664 9697
= 532 9697
spec 66 17 1488
spec 10666 1 10667
refl 10663
law 10669
subst 10665 70 10544 10668 10670
= 1 10664
spec 9440 1 9441
spec 10643 17 10673
subst 10672 10663 10651 10674 10670
subst 10656 10663 10657 10671 10675
subst 10656 10657 10623 10662 10676
refl 10652
law 10678
subst 10655 10651 10623 10677 10679
* 17 532
= 9528 10681
spec 10644 17 10645
spec 10682 10544 10683
subst 10622 10652 10624 10680 10684
subst 10622 10624 10543 10650 10685
refl 10619
law 10687
subst 10621 10613 10543 10686 10688
+ 1 10616
= 10617 10690
spec 53 9203 1488
refl 10614
law 10693
subst 10691 9501 9203 10692 10694
subst 10618 10619 10607 10689 10695
* 9181 341
+ 10615 9528
= 10697 10698
* 9206 8
* 9206 5
+ 10701 9434
= 10700 10702
all 10703
spec 74 9203 1488
spec 10704 51 10705
spec 10699 10544 10706
subst 10606 10614 10607 10696 10707
subst 10606 10607 10559 10612 10708
refl 10603
law 10710
subst 10605 10597 10559 10709 10711
+ 1 10600
= 10601 10713
= 10599 1
* 51 51
* 51 10544
+ 10716 10717
* 51 9179
+ 10716 10719
= 10720 1
+ 51 10717
+ 51 10719
= 10723 341
spec 56 10544 1488
refl 10722
law 10726
subst 10724 10717 10544 10725 10727
+ 1 10719
= 10720 10729
spec 56 51 1488
refl 10718
law 10732
subst 10730 10716 51 10731 10733
subst 10721 10722 10553 10728 10734
* 51 341
+ 10716 55
= 10736 10737
spec 10009 51 10010
spec 10738 10544 10739
subst 10715 10718 10553 10735 10740
refl 10598
law 10742
subst 10714 10596 10553 10741 10743
subst 10602 10603 10560 10712 10744
* 10555 1
+ 55 9528
= 10746 10747
spec 8710 9203 8711
spec 10748 10553 10749
subst 10558 10598 10560 10745 10750
subst 10558 10560 10547 10595 10751
* 10552 637
* 10555 10535
= 10754 10746
= 10535 1
+ 10544 51
+ 1 9179
= 10572 10758
spec 15 10544 1488
spec 10759 51 10760
s 10544
+ 9179 51
= 1 10763
= 10763 1
+ 10544 0
s 10766
+ 9179 0
s 10768
= 10769 193
add0 10544
law 10771
refl 10767
law 10773
subst 10770 10766 10544 10772 10774
addS 10544 0
law 10776
subst 10765 10767 10762 10775 10777
refl 10757
law 10779
subst 10764 10757 10762 10778 10780
= 10535 193
refl 637
law 10783
subst 10782 70 10544 10668 10784
subst 10756 10762 10757 10781 10785
subst 10756 10757 10553 10761 10786
refl 10753
law 10788
subst 10755 637 10553 10787 10789
* 1 10535
= 10549 10791
= 10548 1
+ 9203 51
spec 10610 51 10611
s 9203
+ 9181 51
= 1 10797
= 10797 1
+ 9203 0
s 10800
+ 9181 0
s 10802
= 10803 193
add0 9203
law 10805
refl 10801
law 10807
subst 10804 10800 9203 10806 10808
addS 9203 0
law 10810
subst 10799 10801 10796 10809 10811
refl 10794
law 10813
subst 10798 10794 10796 10812 10814
= 10548 193
spec 10666 5 10667
refl 642
law 10818
subst 10816 69 9203 10817 10819
subst 10793 10796 10794 10815 10820
subst 10793 10794 10552 10795 10821
refl 643
law 10823
subst 10792 642 10552 10822 10824
subst 10551 10753 10554 10790 10825
subst 10551 10554 10547 10752 10826
subst 10550 643 10547 10827 10824
+ 10546 51
+ 9179 9181
+ 10561 10830
+ 10831 51
= 10832 1
+ 51 10545
+ 10543 10834
+ 10561 341
+ 51 10570
= 10836 10837
* 17 9209
+ 10839 8
+ 10839 1
+ 5 10841
= 10840 10842
all 10843
spec 34 10543 1488
spec 10844 51 10845
spec 10838 10545 10846
+ 10545 51
+ 10543 10848
+ 10830 51
+ 10561 10850
= 10851 10570
= 10850 1
+ 10544 10552
+ 9179 341
= 10855 10587
spec 10579 51 10580
spec 10856 9203 10857
+ 10544 10794
+ 9179 10797
= 10860 10572
refl 10859
law 10862
subst 10861 10794 10552 10795 10863
+ 10830 1
+ 9179 10608
= 10865 10866
+ 9204 5
+ 10868 1
= 10869 10575
all 10870
spec 23 10544 1488
spec 10871 9203 10872
spec 10867 51 10873
subst 10853 10859 10854 10864 10874
subst 10853 10854 10834 10858 10875
refl 10849
law 10877
subst 10852 10848 10834 10876 10878
+ 10831 1
+ 10561 10865
= 10880 10881
+ 10839 5
+ 10883 1
= 10884 10840
all 10885
spec 23 10543 1488
spec 10886 10545 10887
spec 10882 51 10888
subst 10833 10849 10835 10879 10889
subst 10833 10835 10547 10847 10890
s 10546
= 1 10832
+ 10546 0
s 10894
+ 10831 0
s 10896
= 10897 193
add0 10546
law 10899
refl 10895
law 10901
subst 10898 10894 10546 10900 10902
addS 10546 0
law 10904
subst 10833 10895 10892 10903 10905
refl 10829
law 10907
subst 10893 10829 10892 10906 10908
= 10539 193
= 10538 1
* 1 9203
+ 10912 5
+ 1 10913
* 17 10914
* 5 9181
+ 10916 17
+ 5 10917
* 112 10918
= 10919 1
* 17 10913
+ 70 10921
* 112 10917
+ 148 10923
= 10924 1
+ 10544 10921
+ 9179 10923
= 10927 10572
= 10923 1
* 17 10912
+ 10930 69
* 112 10916
+ 10932 588
= 10933 1
+ 10543 69
+ 10561 588
= 10936 10570
refl 10935
law 10938
subst 10937 69 9203 10817 10939
+ 1 588
= 10933 10941
= 10932 1
* 17 9203
* 1 10944
* 5 9897
= 10946 59
= 9897 1
* 9203 17
spec 10682 17 10683
* 69 17
= 9903 9697
refl 10951
law 10953
subst 10952 69 9203 10817 10954
= 1 9903
* 588 1
* 112 70
= 10957 10958
spec 9440 5 9441
spec 10959 17 10960
subst 10956 10951 10944 10961 10954
subst 10948 10951 10949 10955 10962
subst 10948 10949 10542 10950 10963
refl 10945
law 10965
subst 10947 10944 10542 10964 10966
* 10544 9203
spec 10660 9203 10661
* 70 9203
* 148 9181
= 10971 9182
refl 10970
law 10973
subst 10972 70 10544 10668 10974
= 1 10971
spec 10643 9203 10673
subst 10976 10970 10930 10977 10974
subst 10943 10970 10968 10975 10978
subst 10943 10968 10945 10969 10979
subst 10943 10945 10543 10967 10980
refl 10931
law 10982
subst 10942 10930 10543 10981 10983
subst 10934 10935 10559 10940 10984
+ 10916 1
* 112 10986
+ 10932 532
= 10987 10988
spec 9407 10912 9408
spec 10989 5 10990
subst 10929 10931 10559 10985 10991
refl 10926
law 10993
subst 10928 10921 10559 10992 10994
+ 1 10923
= 10924 10996
refl 10922
law 10998
subst 10997 70 10544 10668 10999
subst 10925 10926 10565 10995 11000
spec 9407 1 9408
spec 8554 10913 11002
subst 10920 10922 10565 11001 11003
subst 10920 10565 10546 10582 11004
= 10538 532
= 10537 1
+ 10913 1
+ 10917 5
= 11009 1
+ 10912 13
+ 10916 8
+ 5 10986
= 11012 11013
* 17 9206
+ 11015 8
+ 11015 1
+ 5 11017
= 11016 11018
all 11019
spec 34 10912 1488
spec 11020 1 11021
spec 11014 5 11022
+ 10912 8
+ 10916 18
= 11025 10986
refl 11024
law 11027
subst 11026 8 13 8756 11028
+ 10917 1
+ 10916 25
= 11030 11031
+ 11015 5
+ 11033 1
= 11034 11016
all 11035
spec 23 10912 1488
spec 11036 5 11037
spec 11032 1 11038
subst 11010 11024 11011 11029 11039
subst 11010 11011 10914 11023 11040
= 10537 13
= 10536 1
* 5 10553
* 17 10556
= 11045 1
+ 5 10912
spec 7863 10912 7864
* 5 10544
+ 8538 11049
* 17 9179
+ 8541 11051
= 11052 1
+ 5 11049
+ 17 11051
= 11055 25
= 11051 1
* 64 17
spec 9510 17 9511
* 59 17
* 69 112
= 11061 9697
refl 11060
law 11063
subst 11062 59 64 10636 11064
= 1 11061
spec 84 17 10646
subst 11066 11060 11049 11067 11064
subst 11057 11060 11058 11065 11068
subst 11057 11058 10912 11059 11069
refl 11054
law 11071
subst 11056 11049 10912 11070 11072
+ 1 11051
= 11052 11074
refl 11050
law 11076
subst 11075 8538 5 8564 11077
subst 11053 11054 11047 11073 11078
spec 8571 10544 8572
subst 11046 11050 11047 11079 11080
subst 11046 11047 10913 11048 11081
= 10536 70
refl 638
law 11084
subst 11083 637 10553 10787 11085
subst 11043 11044 10913 11082 11086
refl 639
law 11088
subst 11042 638 10913 11087 11089
subst 11007 11008 10914 11041 11090
refl 640
law 11092
subst 11006 639 10914 11091 11093
subst 10911 10915 10546 11005 11094
refl 641
law 11096
subst 10910 640 10546 11095 11097
subst 10540 10892 10829 10909 11098
subst 10540 10829 10547 10891 11099
subst 10540 10547 643 10828 11100
gen 11101
gen 11102
gen 11103
mp 647 10534 11104
intro 11105
* 3562 5
* 4802 1
s 11108
= 11107 11109
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
= 58 225
imp 11117 89
all 11118
spec 7291 193 1488
spec 476 1 1488
mp 476 11120 11121
= 113 127
imp 11123 89
all 11124
imp 11125 89
imp 781 186
imp 7114 11127
spec 10187 17 10188
spec 11128 112 11129
+ 193 5
= 11131 17
spec 656 5 1488
+ 6 17
= 11134 1
+ 51 13
+ 168 5
= 1 11137
= 11137 1
+ 51 17
+ 11140 5
= 11141 1
+ 51 18
= 11143 341
refl 10040
law 11145
subst 11144 8 13 8756 11146
+ 11140 1
+ 51 25
= 11148 11149
spec 10591 5 10592
spec 11150 1 11151
subst 11142 10040 11136 11147 11152
= 11137 13
= 168 1
+ 5 51
spec 7863 51 7864
+ 17 51
= 1 11158
= 11158 1
+ 5 0
s 11161
+ 17 0
s 11163
= 11164 193
add0 5
law 11166
refl 11162
law 11168
subst 11165 11161 5 11167 11169
addS 5 0
law 11171
subst 11160 11162 6 11170 11172
refl 11156
law 11174
subst 11159 11156 6 11173 11175
subst 11155 11156 8706 11157 11176
refl 7
law 11178
subst 11154 6 8706 11177 11179
subst 11139 10589 11136 11153 11180
subst 11138 7 11136 11181 11179
+ 341 5
spec 10591 1 10592
spec 10590 5 11184
= 11134 42
= 6 1
+ 1 51
spec 15 1 1488
spec 14 51 11189
= 1 11156
= 11156 1
+ 1 0
s 11193
= 11162 193
add0 1
law 11196
refl 11194
law 11198
subst 11195 11193 1 11197 11199
addS 1 0
law 11201
subst 11192 11194 193 11200 11202
refl 11188
law 11204
subst 11191 11188 193 11203 11205
subst 11187 11188 341 11190 11206
refl 11131
law 11208
subst 11186 193 341 11207 11209
subst 11135 11183 11136 11185 11210
subst 11135 11136 7 11182 11211
subst 11135 7 17 1488 11212
mp 11132 11133 11213
intro 11214
mp 658 11130 11215
mp 11126 11216 1488
mp 7885 11122 11217
* 3645 5
s 10457
= 11219 11220
imp 11221 89
all 11222
imp 11223 89
imp 11224 89
all 11225
imp 11226 89
* 3562 1
* 3561 3561
* 3561 11229
s 11230
= 11228 11231
imp 11232 89
all 11233
= 341 3561
imp 11235 89
all 11236
imp 11237 89
spec 586 615 1488
= 341 231
imp 11240 89
all 11241
imp 11242 89
imp 523 11243
imp 8065 11244
spec 530 168 1488
spec 11245 225 11246
mp 8061 11247 8096
mp 7338 11248 1488
mp 11238 11239 11249
* 3700 5
s 10442
= 11251 11252
imp 11253 89
all 11254
imp 11255 89
imp 11256 89
all 11257
imp 11258 89
* 223 17
* 223 3644
* 11260 11261
+ 11262 5
* 3645 11263
= 11264 11220
imp 11265 89
all 11266
imp 11267 89
* 246 3561
* 1826 11269
+ 11270 1
spec 11257 11271 1488
* 3562 11271
* 4802 11270
s 11274
= 11273 11275
spec 11266 11270 1488
= 11264 1
* 3562 11270
+ 11279 11228
* 3645 11262
+ 11281 11219
= 11282 1
+ 11279 11231
* 3644 3644
* 3644 11285
s 11286
+ 11281 11287
= 11288 1
* 733 11270
s 11290
+ 11279 11291
* 5414 11262
s 11293
+ 11281 11294
= 11295 1
+ 3562 733
* 11297 11270
s 11298
+ 3645 5414
* 11300 11262
s 11301
* 1 11262
s 11303
= 11302 11304
= 1 4854
= 4854 1
+ 246 168
* 11308 732
s 11309
+ 223 246
* 11311 739
s 11312
= 11313 1
+ 3561 733
s 11315
= 1 11300
+ 3645 1
+ 3644 1
s 11319
= 11318 11320
spec 11 3561 1488
spec 11321 733 11322
refl 11297
law 11324
subst 11317 11297 11316 11323 11325
= 11313 193
* 11311 1
+ 234 251
= 11328 11329
+ 226 5
* 11331 1
* 226 1
+ 11333 59
= 11332 11334
all 11335
spec 80 246 1488
spec 11336 168 11337
spec 11330 732 11338
refl 11310
law 11340
subst 11327 11309 11315 11339 11341
subst 11314 11316 11297 11326 11342
* 1 739
s 11344
= 4854 11345
+ 246 17
s 11347
= 1 11311
addS 246 17
law 11350
refl 11308
law 11352
subst 11349 11308 11348 11351 11353
+ 223 112
= 1 11355
refl 11347
law 11357
subst 11356 11347 127 1488 11358
subst 1886 127 11347 11359 1888
subst 8718 11348 11308 11354 11360
refl 4802
law 11362
subst 11346 223 11308 11361 11363
subst 11307 11310 11297 11343 11364
subst 11306 4802 11297 11365 11363
refl 11299
law 11367
subst 11305 11297 4802 11366 11368
+ 11279 11290
s 11370
+ 11281 11293
s 11372
= 11373 193
= 1 11301
* 11300 1
* 3645 1
* 5414 1
+ 11377 11378
= 11376 11379
+ 3700 5
* 11381 1
* 3700 1
+ 11383 59
= 11382 11384
all 11385
spec 80 3562 1488
spec 11386 733 11387
spec 11380 11270 11388
refl 11298
law 11390
subst 11375 11298 11370 11389 11391
refl 11371
law 11393
subst 11374 11370 11298 11392 11394
addS 11279 11290
law 11396
subst 11296 11371 11299 11395 11397
subst 11296 11299 11275 11369 11398
+ 11281 193
= 11288 11400
= 1 11293
= 11293 1
* 168 1826
* 732 11269
* 11404 11405
* 739 11261
* 1 11407
= 11408 11286
* 246 11260
= 1 11410
= 11410 1
* 168 5
* 246 11413
* 246 17
* 223 11415
= 11416 234
refl 11414
law 11418
subst 11417 11413 732 1488 11419
+ 10916 9179
+ 9203 11421
+ 5 11422
= 1 11416
= 11416 1
+ 5 9203
* 9348 11426
* 8687 9186
= 11428 1
+ 11426 11421
+ 9186 1
+ 17 10608
= 11431 11432
spec 8445 9203 8446
spec 11433 11421 11434
* 51 11426
* 112 11426
+ 11436 11437
* 51 9186
* 127 9186
+ 11439 11440
= 11441 1
+ 11426 11437
+ 9186 11440
= 11444 11431
= 11440 1
+ 9179 10916
+ 1 9204
= 10576 11448
spec 15 9179 1488
spec 11449 10916 11450
* 112 9203
+ 148 11452
* 127 9181
+ 146 11454
= 11455 1
+ 9179 11452
+ 9204 11454
= 11458 10576
= 11454 1
* 5 588
* 17 9174
= 11462 70
refl 11461
law 11464
subst 11463 588 9181 9602 11465
* 9179 17
* 9204 1
* 17 9050
= 11468 11469
spec 10644 112 10645
spec 11470 17 11471
* 148 17
* 146 112
= 11474 9697
refl 11473
law 11476
subst 11475 148 9179 9938 11477
= 1 11474
* 146 1
* 127 70
= 11480 11481
spec 9913 5 9914
spec 11482 17 11483
subst 11479 11473 11452 11484 11477
subst 11460 11473 11467 11478 11485
subst 11460 11467 11461 11472 11486
subst 11460 11461 10916 11466 11487
refl 11457
law 11489
subst 11459 11452 10916 11488 11490
+ 1 11454
= 11455 11492
refl 11453
law 11494
subst 11493 148 9179 9938 11495
subst 11456 11457 11447 11491 11496
* 127 25
+ 146 9050
= 11498 11499
* 225 8
+ 9052 8703
= 11501 11502
all 11503
spec 74 112 1488
spec 11504 5 11505
spec 11500 9203 11506
subst 11446 11453 11447 11497 11507
subst 11446 11447 11421 11451 11508
refl 11443
law 11510
subst 11445 11437 11421 11509 11511
+ 1 11440
= 11441 11513
= 11439 1
* 51 9203
+ 342 11516
+ 4330 9984
= 11518 1
+ 5 11516
+ 17 9984
= 11521 25
spec 56 9203 1488
refl 11520
law 11524
subst 11522 11516 9203 11523 11525
+ 1 9984
= 11518 11527
refl 11517
law 11529
subst 11528 342 5 9998 11530
subst 11519 11520 11426 11526 11531
spec 10005 9203 10011
subst 11515 11517 11426 11532 11533
refl 11438
law 11535
subst 11514 11436 11426 11534 11536
subst 11442 11443 11430 11512 11537
spec 10106 11426 10107
subst 11429 11438 11430 11538 11539
subst 11429 11430 11423 11435 11540
* 9348 11413
* 8687 11415
= 11543 10104
= 11415 1
* 11140 5
* 9348 17
= 11547 1
+ 342 69
+ 4330 588
= 11550 1
+ 5 69
+ 17 588
= 11553 25
refl 11552
law 11555
subst 11554 69 9203 10817 11556
= 11550 10941
refl 11549
law 11559
subst 11558 342 5 9998 11560
subst 11551 11552 11426 11557 11561
= 10085 10088
spec 8710 17 8711
spec 11563 5 11564
subst 11548 11549 11426 11562 11565
= 11415 10544
= 246 1
spec 6936 51 6937
= 1 9556
= 9556 1
= 9561 193
add0 17
law 11573
refl 11164
law 11575
subst 11572 11163 17 11574 11576
addS 17 0
law 11578
subst 11571 11164 168 11577 11579
refl 11158
law 11581
subst 11570 11158 168 11580 11582
subst 11568 11158 11140 11569 11583
refl 11413
law 11585
subst 11567 168 11140 11584 11586
subst 11545 11546 11426 11566 11587
refl 11542
law 11589
subst 11544 11413 11426 11588 11590
* 1 11415
= 11416 11592
subst 11593 246 9348 9574 11419
subst 11425 11542 11427 11591 11594
subst 11425 11427 11423 11541 11595
subst 11424 11414 11423 11596 11419
+ 5 9179
* 11140 11598
+ 17 9204
* 9348 11600
= 11601 1
+ 9203 10916
+ 11598 11603
+ 9181 11015
+ 11600 11605
= 11606 1
+ 9179 11603
+ 5 11608
+ 9204 11605
+ 17 11610
= 11611 25
= 11610 1
+ 9203 11447
+ 9204 11015
+ 9181 11615
= 11616 10608
refl 11614
law 11618
subst 11617 11447 11421 11451 11619
+ 9204 10608
+ 9181 10576
= 11621 11622
+ 9319 8
+ 9319 1
+ 5 11625
= 11624 11626
all 11627
spec 34 9179 1488
spec 11628 9203 11629
spec 11623 10916 11630
subst 11613 11614 11422 11620 11631
refl 11609
law 11633
subst 11612 11608 11422 11632 11634
+ 11600 1
+ 17 10576
= 11636 11637
spec 8445 9179 8446
spec 11638 11603 11639
subst 11607 11609 11423 11635 11640
* 51 11598
* 17 11598
+ 11642 11643
* 51 11600
* 112 11600
+ 11645 11646
= 11647 1
+ 11598 11643
+ 11600 11646
= 11650 11636
= 11646 1
+ 69 11051
* 112 9204
+ 588 11654
= 11655 1
+ 9203 11051
+ 9181 11654
= 11658 10608
= 11654 1
* 9203 112
spec 10682 112 10683
* 588 127
= 11663 9042
refl 11061
law 11665
subst 11664 69 9203 10817 11666
= 1 11663
spec 10959 112 10960
subst 11668 11061 11051 11669 11666
subst 11660 11061 11661 11667 11670
subst 11660 11661 10916 11662 11671
refl 11657
law 11673
subst 11659 11051 10916 11672 11674
+ 1 11654
= 11655 11676
refl 11653
law 11678
subst 11677 69 9203 10817 11679
subst 11656 11657 11603 11675 11680
* 112 25
+ 588 532
= 11682 11683
spec 9407 5 9408
spec 11684 9179 11685
subst 11652 11653 11603 11681 11686
refl 11649
law 11688
subst 11651 11643 11603 11687 11689
+ 1 11646
= 11647 11691
= 11645 1
+ 342 10719
* 51 9204
+ 4330 11695
= 11696 1
+ 5 10719
+ 17 11695
= 11699 25
spec 56 9179 1488
refl 11698
law 11702
subst 11700 10719 9179 11701 11703
+ 1 11695
= 11696 11705
refl 11694
law 11707
subst 11706 342 5 9998 11708
subst 11697 11698 11598 11704 11709
spec 10005 9179 10011
subst 11693 11694 11598 11710 11711
refl 11644
law 11713
subst 11692 11642 11598 11712 11714
subst 11648 11649 11604 11690 11715
spec 11563 11598 11564
subst 11602 11644 11604 11716 11717
subst 11602 11604 11423 11641 11718
* 11140 1826
* 9348 11260
= 11721 10085
= 11260 1
* 9348 5
* 8687 17
= 11725 1
+ 342 148
+ 4330 146
= 11728 1
+ 5 148
+ 17 146
= 11731 25
refl 11730
law 11733
subst 11732 148 9179 9938 11734
+ 1 146
= 11728 11736
refl 11727
law 11738
subst 11737 342 5 9998 11739
subst 11729 11730 11598 11735 11740
spec 10106 5 10107
subst 11726 11727 11598 11741 11742
= 11260 10544
refl 1826
law 11745
subst 11744 246 9348 9574 11746
subst 11723 11724 11598 11743 11747
refl 11720
law 11749
subst 11722 1826 11598 11748 11750
* 1 11260
= 11410 11752
refl 11404
law 11754
subst 11753 168 11140 11584 11755
subst 11412 11720 11599 11751 11756
subst 11412 11599 11423 11719 11757
subst 11412 11423 11414 11597 11758
subst 11412 11414 3561 11420 11759
subst 11411 11404 3561 11760 11755
* 3644 1
= 11762 11286
= 1 11407
= 11407 1
* 732 246
* 11766 3561
* 739 223
* 11768 3644
* 1 3644
= 11769 11770
* 739 1
= 11772 11344
spec 66 732 1488
spec 11773 246 11774
refl 11767
law 11776
subst 11771 11766 3561 11775 11777
= 1 11769
* 11768 1
* 739 234
= 11780 11781
* 835 5
* 11783 1
* 835 59
= 11784 11785
all 11786
spec 86 732 1488
spec 11787 246 11788
spec 11782 3561 11789
subst 11779 11767 11405 11790 11777
subst 11765 11767 11229 11778 11791
refl 11405
law 11793
subst 11764 11405 11229 11792 11794
refl 11230
law 11796
subst 11763 11229 11405 11795 11797
subst 11409 3561 11404 11761 11798
* 11260 1
* 5414 11800
* 11410 11772
= 11801 11802
* 5433 59
* 835 1
* 231 11805
= 11804 11806
all 11807
* 3340 59
* 951 70
= 11809 11810
all 11811
all 11812
spec 594 168 1488
spec 11813 732 11814
spec 11808 1826 11815
spec 11803 11269 11816
subst 11403 11406 11230 11799 11817
refl 11290
law 11819
subst 11402 11290 11230 11818 11820
refl 11284
law 11822
subst 11401 11230 11290 11821 11823
subst 11289 11292 11275 11399 11824
+ 11281 1
= 11282 11826
refl 11280
law 11828
subst 11827 11228 11231 1488 11829
subst 11283 11284 11275 11825 11830
+ 11262 1
* 3645 11832
+ 11281 11377
= 11833 11834
* 3700 8
+ 11251 11383
= 11836 11837
all 11838
spec 74 3562 1488
spec 11839 11270 11840
spec 11835 1 11841
subst 11278 11280 11275 11831 11842
mp 11276 11277 11843
intro 11844
mp 11268 11272 11845
intro 11846
mp 11259 1488 11847
intro 11848
gen 11849
mp 11234 11250 11850
intro 11851
dne 11852
mp 11227 1488 11853
intro 11854
gen 11855
mp 11119 11218 11856
intro 11857
dne 11858
mp 11116 1488 11859
intro 11860
gen 11861
mp 218 1488 11862
intro 11863
dne 11864
intro 11865
intro 11866
intro 11867
intro 11868
gen 11869
gen 11870
gen 11871
gen 11872
mp 636 11106 11873
intro 11874
* 9174 69
= 11876 1
* 112 83
* 112 69
* 127 11879
= 11880 1
* 112 9509
* 146 148
= 1 11883
spec 11482 70 11483
refl 590
law 11886
subst 11884 590 11882 11885 11887
= 11880 9050
= 11879 1
* 17 148
= 1 11891
= 11891 1
= 11891 70
refl 9509
law 11895
subst 11894 70 10544 10668 11896
subst 11893 11049 10912 11070 11897
subst 11892 9509 10912 11898 11896
* 17 64
= 11452 1
* 1 69
= 11461 59
refl 11902
law 11904
subst 11903 69 9203 10817 11905
* 10544 5
spec 10660 5 10661
* 70 5
= 11473 10544
refl 11909
law 11911
subst 11910 70 10544 10668 11912
= 1 11473
spec 10643 5 10673
subst 11914 11909 11900 11915 11912
subst 11901 11909 11907 11913 11916
subst 11901 11907 11902 11908 11917
subst 11901 11902 10912 11906 11918
= 11879 532
refl 83
law 11921
subst 11920 59 64 10636 11922
subst 11890 11900 10912 11919 11923
subst 11890 10912 9509 11899 11924
refl 11878
law 11926
subst 11889 83 9509 11925 11927
subst 11881 11882 590 11888 11928
spec 9912 59 9915
subst 11877 11878 590 11929 11930
gen 11931
gen 11932
gen 11933
gen 11934
mp 595 11875 11935
intro 11936
spec 577 1 1488
mp 523 11938 1488
* 168 1
* 17 10541
s 11941
= 11940 11942
imp 11943 89
all 11944
imp 11945 89
s 59
* 6 11947
= 11948 581
spec 11944 11947 1488
s 64
* 193 11951
* 1 1
* 1 11953
s 11954
= 11952 11955
subst 1916 5 193 1488 1975
* 6 5
s 11958
* 1885 11959
= 11960 1
+ 11953 11954
+ 11953 11962
+ 11953 11963
+ 1 11964
+ 1 11965
+ 1 11966
+ 51 11967
+ 51 11968
* 193 193
* 193 11970
s 11971
* 6 6
* 6 11973
s 11974
= 1 11975
= 11975 1
+ 11968 51
+ 579 580
+ 579 11979
+ 579 11980
+ 5 11981
+ 5 11982
+ 5 11983
+ 51 11984
+ 11985 51
= 11986 1
+ 11967 51
+ 51 11988
+ 11984 51
+ 51 11990
= 11991 341
= 11990 1
+ 51 11966
+ 1 11994
spec 10041 11966 10043
+ 11966 51
+ 1 11997
+ 11983 51
+ 5 11999
= 12000 8
= 11999 1
+ 51 11965
+ 1 12003
spec 10041 11965 10043
+ 11965 51
+ 1 12006
+ 11982 51
+ 5 12008
= 12009 8
= 12008 1
+ 51 11964
+ 1 12012
spec 10041 11964 10043
+ 11964 51
+ 1 12015
+ 11981 51
+ 5 12017
= 12018 8
= 12017 1
+ 51 11963
+ 11953 12021
+ 579 341
+ 579 1
+ 51 12024
= 12023 12025
+ 10541 8
+ 10541 1
+ 5 12028
= 12027 12029
all 12030
spec 34 11953 1488
spec 12031 51 12032
spec 12026 11963 12033
+ 11963 51
+ 11953 12035
+ 11980 51
+ 579 12037
= 12038 12024
= 12037 1
+ 51 11962
+ 11953 12041
spec 12026 11962 12033
+ 11962 51
+ 11953 12044
+ 11979 51
+ 579 12046
= 12047 12024
= 12046 1
+ 51 11954
+ 11953 12050
spec 12026 11954 12033
+ 11954 51
+ 11953 12053
+ 580 51
+ 579 12055
= 12056 12024
+ 580 1
+ 1 580
= 12058 12059
spec 15 11954 1488
spec 12060 51 12061
refl 12054
law 12063
subst 12057 12053 12050 12062 12064
+ 11979 1
+ 579 12058
= 12066 12067
+ 10541 5
+ 12069 1
= 12070 12027
all 12071
spec 23 11953 1488
spec 12072 11954 12073
spec 12068 51 12074
subst 12049 12054 12051 12065 12075
subst 12049 12051 12041 12052 12076
refl 12045
law 12078
subst 12048 12044 12041 12077 12079
+ 11980 1
+ 579 12066
= 12081 12082
spec 12072 11962 12073
spec 12083 51 12084
subst 12040 12045 12042 12080 12085
subst 12040 12042 12021 12043 12086
refl 12036
law 12088
subst 12039 12035 12021 12087 12089
+ 11981 1
+ 579 12081
= 12091 12092
spec 12072 11963 12073
spec 12093 51 12094
subst 12020 12036 12022 12090 12095
subst 12020 12022 12012 12034 12096
refl 12016
law 12098
subst 12019 12015 12012 12097 12099
+ 11982 1
+ 5 12091
= 12101 12102
spec 22 11964 8488
spec 12103 51 12104
subst 12011 12016 12013 12100 12105
subst 12011 12013 12003 12014 12106
refl 12007
law 12108
subst 12010 12006 12003 12107 12109
+ 11983 1
+ 5 12101
= 12111 12112
spec 22 11965 8488
spec 12113 51 12114
subst 12002 12007 12004 12110 12115
subst 12002 12004 11994 12005 12116
refl 11998
law 12118
subst 12001 11997 11994 12117 12119
+ 11984 1
+ 5 12111
= 12121 12122
spec 22 11966 8488
spec 12123 51 12124
subst 11993 11998 11995 12120 12125
subst 11993 11995 11968 11996 12126
refl 11989
law 12128
subst 11992 11988 11968 12127 12129
+ 11985 1
+ 51 12121
= 12131 12132
spec 10591 11967 10592
spec 12133 51 12134
subst 11987 11989 11969 12130 12135
s 11968
= 1 11986
+ 11968 0
s 12139
+ 11985 0
s 12141
= 12142 193
add0 11968
law 12144
refl 12140
law 12146
subst 12143 12139 11968 12145 12147
addS 11968 0
law 12149
subst 11987 12140 12137 12148 12150
refl 11978
law 12152
subst 12138 11978 12137 12151 12153
= 11975 193
= 11974 1
+ 1 11953
+ 1 12157
+ 51 12158
* 341 12159
+ 5 579
+ 5 12161
+ 51 12162
* 8706 12163
= 12164 1
+ 1 11963
+ 12159 12166
+ 5 11980
+ 12163 12168
= 12169 1
+ 12158 12166
+ 51 12171
+ 12162 12168
+ 51 12173
= 12174 341
= 12173 1
+ 12157 12166
+ 1 12177
+ 12161 12168
+ 5 12179
= 12180 8
= 12179 1
+ 11953 12166
+ 1 12183
+ 579 12168
+ 5 12185
= 12186 8
+ 579 8
+ 5 12024
= 12188 12189
spec 12031 1 12032
spec 12190 11963 12191
refl 12184
law 12193
subst 12187 12183 11965 12192 12194
+ 12161 1
= 12196 12189
spec 22 11953 8488
spec 12197 12166 12198
subst 12182 12184 11966 12195 12199
refl 12178
law 12201
subst 12181 12177 11966 12200 12202
+ 12162 1
+ 5 12196
= 12204 12205
spec 22 12157 8488
spec 12206 12166 12207
subst 12176 12178 11967 12203 12208
refl 12172
law 12210
subst 12175 12171 11967 12209 12211
+ 12163 1
+ 51 12204
= 12213 12214
spec 10591 12158 10592
spec 12215 12166 12216
subst 12170 12172 11968 12212 12217
* 51 12159
* 1 12159
+ 12219 12220
* 51 12163
* 5 12163
+ 12222 12223
= 12224 1
+ 12159 12220
+ 12163 12223
= 12227 12213
= 12223 1
* 1 12158
+ 52 12230
* 5 12162
+ 8538 12232
= 12233 1
+ 1 12230
+ 5 12232
= 12236 8
= 12232 1
* 1 12157
+ 11953 12239
* 5 12161
+ 579 12241
= 12242 12024
* 5 8
+ 579 59
= 12244 12245
spec 73 1 8592
spec 12246 11953 12247
refl 12240
law 12249
subst 12243 12239 11962 12248 12250
spec 12246 12157 12247
subst 12238 12240 11963 12251 12252
refl 12235
law 12254
subst 12237 12230 11963 12253 12255
+ 1 12232
= 12233 12257
refl 12231
law 12259
subst 12258 52 1 8600 12260
subst 12234 12235 12166 12256 12261
spec 8607 12158 8608
subst 12229 12231 12166 12262 12263
refl 12226
law 12265
subst 12228 12220 12166 12264 12266
+ 1 12223
= 12224 12268
= 12222 1
* 51 12158
+ 10716 12271
* 51 12162
+ 10716 12273
= 12274 1
+ 51 12271
+ 51 12273
= 12277 341
= 12273 1
* 51 12157
+ 55 12280
* 51 12161
+ 342 12282
= 12283 1
+ 1 12280
+ 5 12282
= 12286 8
= 12282 1
* 51 11953
+ 55 12289
* 51 579
+ 342 12291
= 12292 1
+ 1 12289
+ 5 12291
= 12295 8
spec 56 11953 1488
refl 12294
law 12298
subst 12296 12289 11953 12297 12299
+ 1 12291
= 12292 12301
refl 12290
law 12303
subst 12302 55 1 9109 12304
subst 12293 12294 12157 12300 12305
spec 10009 1 10010
spec 10008 11953 12307
subst 12288 12290 12157 12306 12308
refl 12285
law 12310
subst 12287 12280 12157 12309 12311
+ 1 12282
= 12283 12313
refl 12281
law 12315
subst 12314 55 1 9109 12316
subst 12284 12285 12158 12312 12317
spec 10008 12157 12307
subst 12279 12281 12158 12318 12319
refl 12276
law 12321
subst 12278 12271 12158 12320 12322
+ 1 12273
= 12274 12324
refl 12272
law 12326
subst 12325 10716 51 10731 12327
subst 12275 12276 12159 12323 12328
spec 10738 12158 10739
subst 12270 12272 12159 12329 12330
refl 12221
law 12332
subst 12269 12219 12159 12331 12333
subst 12225 12226 12167 12267 12334
spec 8710 1 8711
spec 8709 12159 12336
subst 12165 12221 12167 12335 12337
subst 12165 12167 11968 12218 12338
* 341 11970
* 8706 11973
= 12341 8707
= 11973 1
* 341 341
* 8706 8706
= 12345 1
+ 341 12157
spec 10590 12157 11184
* 1 341
+ 10736 12349
* 51 8706
* 5 8706
+ 12351 12352
= 12353 1
+ 341 12349
+ 8706 12352
= 12356 10589
= 12352 1
+ 52 11953
+ 8538 579
+ 1 579
= 12360 12361
refl 12359
law 12363
subst 12362 52 1 8600 12364
spec 8607 1 8608
subst 12358 12359 12157 12365 12366
refl 12355
law 12368
subst 12357 12349 12157 12367 12369
+ 1 12352
= 12353 12371
= 12351 1
+ 10716 342
= 12374 1
+ 51 55
+ 51 342
= 12377 341
refl 12376
law 12379
subst 12378 55 1 9109 12380
+ 1 342
= 12374 12382
refl 10737
law 12384
subst 12383 10716 51 10731 12385
subst 12375 12376 341 12381 12386
spec 10738 1 10739
subst 12373 10737 341 12387 12388
refl 12350
law 12390
subst 12372 10736 341 12389 12391
subst 12354 12355 12347 12370 12392
spec 8709 341 12336
subst 12346 12350 12347 12393 12394
subst 12346 12347 12159 12348 12395
* 341 193
* 8706 6
= 12398 8707
refl 12397
law 12400
subst 12399 193 341 11207 12401
* 1 6
= 11973 12403
refl 11970
law 12405
subst 12404 193 341 11207 12406
subst 12343 12397 12344 12402 12407
subst 12343 12344 12159 12396 12408
refl 12340
law 12410
subst 12342 11970 12159 12409 12411
* 1 11973
= 11974 12413
refl 11971
law 12415
subst 12414 193 341 11207 12416
subst 12156 12340 12160 12412 12417
subst 12156 12160 11968 12339 12418
refl 11972
law 12420
subst 12155 11971 11968 12419 12421
subst 11977 12137 11978 12154 12422
subst 11977 11978 11969 12136 12423
subst 11976 11972 11969 12424 12421
+ 51 341
+ 51 12157
* 12426 12427
+ 51 8706
+ 51 12161
* 12429 12430
= 12431 1
+ 1 12166
+ 51 12433
+ 12427 12434
+ 5 12168
+ 51 12436
+ 12430 12437
= 12438 1
+ 12157 12434
+ 51 12440
+ 12161 12437
+ 51 12442
= 12443 341
= 12442 1
+ 11953 12434
+ 1 12446
+ 579 12437
+ 5 12448
= 12449 8
= 12448 1
+ 11953 12433
+ 51 12452
+ 579 12436
+ 51 12454
= 12455 341
= 12454 1
spec 12190 12166 12191
subst 12457 12184 11966 12195 12458
refl 12453
law 12460
subst 12456 12452 11966 12459 12461
spec 12026 12433 12033
subst 12451 12453 11994 12462 12463
refl 12447
law 12465
subst 12450 12446 11994 12464 12466
spec 12197 12434 12198
subst 12445 12447 11995 12467 12468
subst 12445 11995 11968 11996 12469
refl 12441
law 12471
subst 12444 12440 11968 12470 12472
+ 12430 1
+ 51 12196
= 12474 12475
spec 10591 12157 10592
spec 12476 12434 12477
subst 12439 12441 11969 12473 12478
* 51 12427
* 341 12427
+ 12480 12481
* 51 12430
* 8706 12430
+ 12483 12484
= 12485 1
+ 12427 12481
+ 12430 12484
= 12488 12474
= 12484 1
+ 1 11962
+ 12427 12491
+ 5 11979
+ 12430 12493
= 12494 1
+ 12157 12491
+ 51 12496
+ 12161 12493
+ 51 12498
= 12499 341
= 12498 1
+ 11953 12491
+ 1 12502
+ 579 12493
+ 5 12504
= 12505 8
spec 12190 11962 12191
refl 12503
law 12508
subst 12506 12502 12166 12507 12509
spec 12197 12491 12198
subst 12501 12503 12433 12510 12511
refl 12497
law 12513
subst 12500 12496 12433 12512 12514
spec 12476 12491 12477
subst 12495 12497 12434 12515 12516
* 1 12427
+ 12480 12518
* 5 12430
+ 12483 12520
= 12521 1
+ 12427 12518
+ 12430 12520
= 12524 12474
= 12520 1
+ 52 12239
+ 8538 12241
= 12528 1
+ 1 12239
+ 5 12241
= 12531 8
refl 12530
law 12533
subst 12532 12239 11962 12248 12534
+ 1 12241
= 12528 12536
refl 12527
law 12538
subst 12537 52 1 8600 12539
subst 12529 12530 12491 12535 12540
spec 8607 12157 8608
subst 12526 12527 12491 12541 12542
refl 12523
law 12544
subst 12525 12518 12491 12543 12545
+ 1 12520
= 12521 12547
= 12483 1
+ 10716 12280
+ 10716 12282
= 12551 1
+ 51 12280
+ 51 12282
= 12554 341
refl 12553
law 12556
subst 12555 12280 12157 12309 12557
= 12551 12313
refl 12550
law 12560
subst 12559 10716 51 10731 12561
subst 12552 12553 12427 12558 12562
spec 10738 12157 10739
subst 12549 12550 12427 12563 12564
refl 12519
law 12566
subst 12548 12480 12427 12565 12567
subst 12522 12523 12492 12546 12568
spec 8709 12427 12336
subst 12490 12519 12492 12569 12570
subst 12490 12492 12434 12517 12571
refl 12487
law 12573
subst 12489 12481 12434 12572 12574
+ 1 12484
= 12485 12576
refl 12482
law 12578
subst 12577 12480 12427 12565 12579
subst 12486 12487 12435 12575 12580
* 12429 1
+ 55 8707
= 12582 12583
spec 8710 341 8711
spec 12584 12427 12585
subst 12432 12482 12435 12581 12586
subst 12432 12435 11969 12479 12587
* 193 1
s 12589
* 12426 12590
* 12429 11959
= 12592 12582
= 11959 1
+ 12157 51
+ 12161 51
= 12596 1
+ 51 11953
+ 1 12598
spec 10041 11953 10043
+ 11953 51
+ 1 12601
+ 579 51
+ 5 12603
= 12604 8
= 12024 12361
spec 15 11953 1488
spec 12606 51 12607
refl 12602
law 12609
subst 12605 12601 12598 12608 12610
spec 12197 51 12198
subst 12597 12602 12599 12611 12612
subst 12597 12599 12427 12600 12613
s 12157
= 1 12596
+ 12157 0
s 12617
+ 12161 0
s 12619
= 12620 193
add0 12157
law 12622
refl 12618
law 12624
subst 12621 12617 12157 12623 12625
addS 12157 0
law 12627
subst 12597 12618 12615 12626 12628
refl 12595
law 12630
subst 12616 12595 12615 12629 12631
= 11959 193
= 11958 1
* 341 1
* 8706 5
= 12636 1
+ 55 11953
+ 342 579
= 12639 12361
refl 12638
law 12641
subst 12640 55 1 9109 12642
spec 8709 1 12336
subst 12637 12638 12157 12643 12644
= 11958 64
refl 12589
law 12647
subst 12646 193 341 11207 12648
subst 12634 12635 12157 12645 12649
refl 12590
law 12651
subst 12633 12589 12157 12650 12652
subst 12594 12615 12595 12632 12653
subst 12594 12595 12427 12614 12654
refl 12591
law 12656
subst 12593 12590 12427 12655 12657
* 1 11959
= 11960 12659
s 193
= 1885 1
+ 341 51
+ 8706 51
= 12664 1
+ 51 11188
+ 51 11156
= 12667 341
refl 12666
law 12669
subst 12668 11188 341 11190 12670
spec 10590 51 11184
subst 12665 12666 12426 12671 12672
s 341
= 1 12664
+ 341 0
s 12676
+ 8706 0
s 12678
= 12679 193
add0 341
law 12681
refl 12677
law 12683
subst 12680 12676 341 12682 12684
addS 341 0
law 12686
subst 12665 12677 12674 12685 12687
refl 12663
law 12689
subst 12675 12663 12674 12688 12690
= 1885 193
refl 12661
law 12693
subst 12692 193 341 11207 12694
subst 12662 12674 12663 12691 12695
subst 12662 12663 12426 12673 12696
* 12661 12590
refl 12698
law 12699
subst 12660 12661 12426 12697 12700
subst 11961 12591 12428 12658 12701
subst 11961 12428 11969 12588 12702
subst 11961 11969 11972 12425 12703
subst 11956 193 5 11957 12704
mp 11949 11950 12705
intro 12706
mp 11946 1488 12707
intro 12708
gen 12709
mp 196 11939 12710
intro 12711
dne 12712
intro 12713
gen 12714
mp 587 11937 12715
intro 12716
spec 198 1 1488
= 0 1
imp 12719 89
imp 523 12720
spec 189 0 1488
spec 12721 1 12722
mp 523 12723 1488
subst 1487 1 0 1488 1492
mp 12719 12724 12725
intro 12726
mp 192 12718 12727
intro 12728
gen 12729
mp 578 12717 12730
intro 12731
= 8 246
imp 12733 89
all 12734
imp 12735 89
imp 12736 562
imp 523 12737
all 12738
imp 12739 566
imp 12740 89
imp 12741 89
imp 523 12742
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
imp 574 12747
all 12748
= 8 0
imp 12750 89
all 12751
imp 12752 89
imp 12753 562
imp 523 12754
all 12755
imp 12756 200
imp 12757 89
imp 12758 89
imp 523 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
ind 574
= 59 168
imp 12766 89
all 12767
imp 12768 89
imp 12753 12769
imp 523 12770
all 12771
imp 102 89
imp 12772 12773
imp 12774 89
imp 12775 89
imp 476 12776
imp 12777 89
spec 12762 193 1488
mp 476 1488 11121
= 341 0
imp 12781 89
all 12782
imp 12783 89
spec 181 0 1488
spec 1503 0 1506
mp 523 12786 1488
mp 12753 12787 1488
mp 12784 12785 12788
intro 12789
dne 12790
intro 12791
intro 12792
gen 12793
mp 12772 1488 12794
mp 102 12795 7832
intro 12796
mp 12775 12780 12797
intro 12798
mp 12778 12779 12799
intro 12800
mp 12764 12765 12801
= 8 223
imp 12803 89
all 12804
imp 12805 89
imp 12806 562
imp 523 12807
all 12808
imp 781 89
imp 12809 12810
imp 12811 89
imp 12812 89
imp 523 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
* 5 168
= 341 12819
imp 12820 89
all 12821
imp 12822 89
* 17 246
= 59 12824
imp 12825 89
all 12826
imp 12827 89
imp 12736 12828
imp 523 12829
all 12830
= 113 12819
imp 12832 89
all 12833
imp 12834 89
imp 12835 89
imp 12831 12836
imp 12837 89
imp 12838 89
imp 12823 12839
imp 12840 89
spec 12816 12403 1488
= 341 168
imp 12843 89
all 12844
imp 12845 89
spec 530 1 1488
spec 529 6 12847
mp 523 12848 1488
spec 476 5 1488
mp 12846 12849 12850
mp 12823 1488 12851
= 1 168
imp 12853 89
= 70 112
imp 12855 89
all 12856
imp 12857 89
= 70 148
imp 12859 89
all 12860
imp 12861 89
imp 12858 12862
spec 543 1 1488
spec 542 5 12864
spec 12863 168 12865
imp 603 651
imp 523 12867
spec 12868 1 1488
mp 523 12869 1488
spec 545 17 10423
spec 209 168 10421
mp 12736 12872 1488
mp 12854 12873 1488
mp 263 12871 12874
mp 558 12870 12875
mp 562 12866 12876
mp 12828 1488 12877
intro 12878
= 64 12819
spec 12826 5 1488
= 10544 12824
subst 1487 1 168 1488 1492
* 1 246
= 251 12884
spec 66 168 1488
spec 12885 5 12886
subst 12882 168 1 12883 12887
mp 12880 12881 12888
intro 12889
mp 12828 1488 12890
intro 12891
mp 12854 12879 12892
intro 12893
dne 12894
intro 12895
intro 12896
gen 12897
mp 12831 1488 12898
= 8 12819
imp 12900 89
all 12901
imp 12902 89
spec 6929 1 6930
spec 8007 12403 12904
mp 121 12905 1488
spec 553 1 1488
spec 552 6 12907
mp 12846 12908 12850
mp 12903 12906 12909
mp 12835 12899 12910
intro 12911
mp 12838 12852 12912
intro 12913
mp 12841 12842 12914
intro 12915
intro 12916
mp 121 1488 1488
intro 12918
intro 12919
mp 567 1488 12920
intro 12921
dne 12922
mp 121 12917 12923
intro 12924
mp 565 1488 1488
intro 12926
intro 12927
mp 567 1488 12928
intro 12929
dne 12930
mp 565 12925 12931
intro 12932
mp 568 1488 1488
intro 12934
intro 12935
mp 570 1488 12936
intro 12937
dne 12938
mp 568 12933 12939
intro 12940
mp 570 1488 7092
intro 12942
dne 12943
mp 523 12941 12944
intro 12945
mp 571 12946 1488
mp 12818 1488 12947
intro 12948
gen 12949
mp 573 1488 12950
intro 12951
dne 12952
intro 12953
gen 12954
mp 12749 12802 12955
gen 12956
mp 576 12732 12957
intro 12958
+ 8541 1
= 12960 69
imp 12961 89
all 12962
imp 12963 89
= 25 8541
imp 12965 89
all 12966
imp 12967 89
= 113 9393
imp 12969 89
all 12970
imp 12971 89
+ 9393 1
= 12973 5
imp 12974 89
all 12975
imp 12976 89
imp 12977 121
imp 12972 12978
spec 8008 8538 8009
spec 12979 59 12980
= 5 8538
imp 2634 121
spec 110 5 1488
spec 12983 8538 12984
= 1 8541
refl 8538
law 12987
subst 12986 8538 5 8564 12988
mp 12982 12985 12989
mp 12968 12981 12990
= 12973 148
imp 12992 89
all 12993
imp 12994 89
imp 523 12995
imp 10231 12996
= 147 9404
imp 12998 89
all 12999
imp 13000 89
imp 108 13001
imp 8057 13002
all 13003
= 6659 112
imp 13005 89
all 13006
imp 13007 89
* 225 17
+ 13009 1
= 13010 148
imp 13011 89
all 13012
imp 13013 89
imp 108 13014
imp 13008 13015
all 13016
all 13017
spec 157 5 1488
spec 13018 5 13019
spec 13004 51 13020
spec 12997 1 13021
mp 7127 13022 7129
mp 523 13023 1488
mp 12964 12991 13024
intro 13025
gen 13026
gen 13027
mp 554 12959 13028
intro 13029
+ 11158 1
= 13031 11156
imp 13032 89
all 13033
imp 13034 89
= 9271 18
imp 13036 89
all 13037
imp 13038 89
imp 13039 8005
all 13040
spec 166 5 1488
spec 13041 1 13042
spec 164 51 13043
= 169 11156
imp 13045 89
all 13046
imp 13047 89
= 13031 168
imp 13049 89
all 13050
imp 13051 89
+ 9556 1
= 13053 246
imp 13054 89
all 13055
imp 13056 89
= 13053 5
imp 13058 89
all 13059
imp 13060 89
imp 7192 13061
imp 13057 13062
+ 8719 1
= 13064 17
imp 13065 89
all 13066
imp 13067 89
= 13064 5
imp 13069 89
all 13070
imp 13071 89
imp 108 13072
imp 13068 13073
all 13074
spec 125 11156 1488
spec 13075 6 13076
spec 13063 11188 13077
= 11156 6
imp 11160 13061
spec 110 11156 1488
spec 13080 6 13081
refl 6
law 13083
subst 12853 6 8706 11177 13084
subst 11160 8706 6 13085 11157
mp 13079 13082 13086
mp 13052 13078 13087
= 7 11156
imp 13089 89
all 13090
imp 13091 89
= 419 168
imp 13093 89
all 13094
imp 13095 89
imp 186 7192
imp 13096 13097
spec 7201 193 7202
spec 13098 11188 13099
mp 173 13100 1488
= 193 11188
imp 11187 186
spec 110 193 1488
spec 13103 11188 13104
subst 11191 11188 341 11190 11205
subst 11187 341 11188 13106 11207
mp 13102 13105 13107
mp 13092 13101 13108
mp 13048 13088 13109
mp 13035 13044 13110
intro 13111
gen 13112
gen 13113
mp 547 13030 13114
intro 13115
= 9050 588
imp 13117 89
all 13118
imp 13119 89
* 112 64
= 13121 69
spec 13118 64 1488
* 127 9203
= 13124 1
* 532 5
* 9404 17
= 13127 10544
refl 13126
law 13129
subst 13128 532 17 1488 13130
= 1 13127
spec 9913 1 9914
spec 9439 5 13133
subst 13132 13126 13121 13134 13130
subst 13125 13126 69 13131 13135
mp 13122 13123 13136
intro 13137
mp 13120 1488 13138
intro 13139
gen 13140
mp 535 1488 13141
intro 13142
dne 13143
intro 13144
gen 13145
gen 13146
gen 13147
mp 544 13116 13148
intro 13149
+ 10716 1
= 13151 69
imp 13152 89
all 13153
imp 13154 89
= 341 10716
imp 13156 89
all 13157
imp 13158 89
= 13151 5
imp 13160 89
all 13161
imp 13162 89
imp 13163 523
imp 13159 13164
spec 1504 10716 1505
spec 13165 59 13166
= 51 10716
= 51 1
imp 13169 523
spec 110 51 1488
spec 13170 10716 13171
= 1 10716
refl 10716
law 13174
subst 13173 10716 51 10731 13175
mp 13168 13172 13176
mp 13159 13167 13177
= 13151 148
imp 13179 89
all 13180
imp 13181 89
imp 523 13182
imp 713 13183
= 8076 9404
imp 13185 89
all 13186
imp 13187 89
imp 108 13188
imp 599 13189
all 13190
spec 8091 5 8092
spec 13191 51 13192
spec 13184 1 13193
mp 519 13194 1488
mp 523 13195 1488
mp 13155 13178 13196
intro 13197
intro 13198
gen 13199
gen 13200
mp 531 13150 13201
intro 13202
imp 301 89
all 13204
+ 690 5
= 13206 17
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
imp 325 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
* 193 5
spec 503 13217 1488
spec 13216 17 13218
imp 333 89
all 13220
imp 13221 89
spec 13220 1 1488
= 13206 225
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
imp 325 13228
imp 13229 89
imp 13230 333
* 616 1
+ 13232 5
= 13233 732
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
imp 6788 13238
imp 13239 89
imp 13240 7167
all 13241
= 294 739
imp 13243 89
all 13244
imp 13245 89
imp 13246 89
imp 283 13247
imp 13248 89
= 739 285
imp 13250 89
all 13251
imp 13252 89
imp 13253 89
imp 283 13254
imp 13255 89
imp 13249 13256
all 13257
all 13258
spec 508 112 1488
spec 13259 17 13260
spec 13242 5 13261
spec 13231 1 13262
mp 301 13263 1488
mp 292 13223 13264
intro 13265
mp 13222 1488 13266
intro 13267
gen 13268
mp 13205 13219 13269
intro 13270
dne 13271
gen 13272
gen 13273
gen 13274
mp 515 13203 13275
intro 13276
mp 283 1488 1488
intro 13278
intro 13279
mp 300 1488 13280
intro 13281
dne 13282
mp 283 1488 13283
mp 298 1488 1488
intro 13285
intro 13286
mp 300 1488 13287
intro 13288
dne 13289
spec 316 1 1488
+ 7942 17
= 13292 42
= 690 313
spec 66 279 1488
spec 13294 1 13295
refl 294
law 13297
subst 13293 293 284 13296 13298
= 1 13292
subst 13300 294 127 1488 13298
subst 4058 294 285 13299 13301
mp 286 13291 13302
intro 13303
mp 318 1488 13304
intro 13305
gen 13306
mp 297 13290 13307
intro 13308
dne 13309
mp 289 13284 13310
intro 13311
intro 13312
gen 13313
gen 13314
gen 13315
gen 13316
mp 509 13277 13317
intro 13318
= 264 168
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
imp 263 13324
imp 13325 89
imp 13326 89
all 13327
imp 13328 89
imp 502 13329
all 13330
= 7 168
imp 13332 89
all 13333
imp 13334 89
+ 11940 5
= 13336 0
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
imp 13335 13341
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
ind 502
+ 58 0
= 13348 0
imp 13349 89
all 13350
imp 13351 89
imp 13352 89
imp 476 13353
imp 13354 89
spec 13344 0 1488
* 193 0
+ 13357 0
= 13358 0
spec 13350 0 1488
* 6 0
+ 13361 0
= 13362 1
mul0 193
law 13364
add0 13357
law 13366
subst 13363 13357 0 13365 13367
mp 13359 13360 13368
intro 13369
mp 13352 12780 13370
intro 13371
mp 13355 13356 13372
intro 13373
mp 13346 13347 13374
+ 234 5
= 13376 246
imp 13377 89
all 13378
imp 13379 89
imp 13380 89
imp 10209 13381
imp 13382 89
imp 13383 89
all 13384
imp 13385 89
mp 496 1488 1488
intro 13387
intro 13388
mp 498 1488 13389
intro 13390
dne 13391
+ 11333 5
= 13393 223
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
imp 10300 13398
imp 13399 89
imp 13400 89
all 13401
imp 13402 89
= 6 246
imp 13404 89
+ 3837 1
= 13406 223
imp 13407 89
all 13408
imp 13409 89
+ 234 168
= 13411 246
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
imp 13410 13416
imp 13417 89
spec 13401 6 1488
imp 11155 89
= 375 5
imp 13421 89
all 13422
imp 13423 89
imp 13420 13424
imp 7192 13425
spec 210 6 1488
spec 13426 246 13427
mp 7135 13428 1488
mp 13405 13429 1488
mp 13410 1488 13430
+ 251 6
= 13432 168
spec 13413 1 1488
+ 231 168
= 13435 1
s 264
+ 231 17
s 13438
= 13439 193
refl 13437
law 13441
subst 13440 264 17 1488 13442
addS 251 5
law 13444
subst 13436 13437 168 13443 13445
mp 13433 13434 13446
intro 13447
mp 13415 13431 13448
intro 13449
mp 13418 13419 13450
intro 13451
mp 13403 1488 13452
intro 13453
+ 234 0
= 13455 246
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
imp 8065 13460
imp 13461 89
spec 13401 0 1488
spec 476 112 1488
mp 8065 1488 13464
* 246 193
+ 13466 0
= 13467 168
spec 13457 193 1488
* 223 6
+ 13470 0
= 13471 1
+ 251 246
+ 231 223
= 13474 1
+ 64 1
+ 64 168
= 13476 13477
= 1 223
subst 12853 6 246 1488 13084
refl 246
law 13481
subst 13479 246 6 13480 13482
+ 58 6
refl 13484
law 13485
subst 13478 6 246 13483 13486
subst 13475 13432 168 13446 13487
mulS 246 1
law 13489
add0 13466
law 13491
subst 13472 13466 13473 13490 13492
subst 13472 13473 168 13488 13493
mp 13468 13469 13494
intro 13495
mp 13459 13465 13496
intro 13497
mp 13462 13463 13498
intro 13499
mp 13403 1488 13500
intro 13501
mp 13405 13454 13502
intro 13503
dne 13504
mp 13403 1488 13505
intro 13506
gen 13507
mp 495 13392 13508
intro 13509
dne 13510
intro 13511
mp 263 1488 1488
intro 13513
intro 13514
mp 498 1488 13515
intro 13516
dne 13517
mp 263 13512 13518
mp 13386 1488 13519
intro 13520
gen 13521
mp 501 1488 13522
intro 13523
dne 13524
intro 13525
gen 13526
mp 13331 13375 13527
gen 13528
mp 504 13319 13529
intro 13530
s 357
s 13532
= 13533 349
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
imp 347 13538
imp 13539 89
= 13533 366
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
imp 364 13545
imp 13546 89
= 13533 314
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
imp 312 13552
imp 13553 89
= 13533 387
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
imp 385 13559
imp 13560 89
= 13533 405
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
imp 403 13566
imp 13567 89
imp 13561 13568
imp 13554 13569
imp 379 13570
all 13571
all 13572
all 13573
imp 13547 89
imp 13574 13575
imp 13576 89
imp 13577 89
imp 13547 13578
imp 13579 89
imp 13580 89
imp 13540 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
spec 490 13533 1488
s 10716
= 341 13588
imp 13589 89
all 13590
imp 13591 89
* 1 13588
+ 13593 0
= 13533 13594
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
imp 13592 13599
imp 13600 89
* 357 51
s 13602
= 358 13603
imp 13604 89
all 13605
imp 13606 89
* 1 13603
+ 13608 51
= 13533 13609
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
imp 13607 13614
imp 13615 89
* 246 51
s 13617
= 169 13618
imp 13619 89
all 13620
imp 13621 89
* 1 13618
+ 13623 17
= 13533 13624
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
imp 13622 13629
imp 13630 89
* 374 51
s 13632
= 7 13633
imp 13634 89
all 13635
imp 13636 89
* 1 13633
+ 13638 5
= 13533 13639
imp 13640 89
all 13641
imp 13642 89
imp 13643 89
imp 13637 13644
imp 13645 89
* 397 51
s 13647
= 396 13648
imp 13649 89
all 13650
imp 13651 89
* 1 13648
+ 13653 18
= 13533 13654
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
imp 13652 13659
imp 13660 89
imp 13646 13661
imp 13631 13662
imp 379 13663
all 13664
all 13665
all 13666
imp 13616 89
imp 13667 13668
imp 13669 89
imp 13670 89
imp 13616 13671
imp 13672 89
imp 13673 89
imp 13601 13674
imp 13675 89
spec 13584 51 1488
+ 51 51
= 13678 13588
spec 13590 51 1488
= 1 13588
= 13588 1
= 1 13678
= 13678 1
+ 51 0
s 13685
= 13686 193
add0 51
law 13688
refl 13686
law 13690
subst 13687 13685 51 13689 13691
addS 51 0
law 13693
subst 13684 13686 357 13692 13694
refl 13678
law 13696
subst 13683 13678 357 13695 13697
= 13588 193
refl 13588
law 13700
subst 13699 10716 51 10731 13701
subst 13682 357 13678 13698 13702
subst 13681 13588 13678 13703 13701
mp 13679 13680 13704
intro 13705
mp 13592 1488 13706
* 357 13588
+ 13708 0
= 13533 13709
spec 13596 357 1488
= 13533 1
+ 51 13678
+ 51 13713
= 1 13709
= 13709 1
+ 13714 0
add0 13714
law 13718
= 13709 11193
= 13708 1
* 13678 13678
= 13722 1
+ 13678 13678
+ 13678 1
= 13725 12426
spec 10591 51 10592
spec 13726 13678 13727
* 51 13678
+ 13729 13729
= 13730 1
+ 13678 13729
= 13732 13725
= 13729 1
+ 10716 10716
= 13735 1
+ 51 10716
= 13737 341
refl 13737
law 13739
subst 13738 10716 51 10731 13740
+ 1 10716
= 13735 13742
refl 13735
law 13744
subst 13743 10716 51 10731 13745
subst 13736 13737 13678 13741 13746
spec 10738 51 10739
subst 13734 13735 13678 13747 13748
refl 13732
law 13750
subst 13733 13729 13678 13749 13751
+ 1 13729
= 13730 13753
refl 13730
law 13755
subst 13754 13729 13678 13749 13756
subst 13731 13732 13724 13752 13757
* 13678 1
+ 55 55
= 13759 13760
spec 8710 51 8711
spec 13761 13678 13762
subst 13723 13730 13724 13758 13763
subst 13723 13724 13714 13728 13764
* 13678 13588
= 13766 13759
refl 13766
law 13768
subst 13767 13588 13678 13703 13769
= 13708 13593
refl 13708
law 13772
subst 13771 357 13678 13698 13773
subst 13721 13766 13722 13770 13774
subst 13721 13722 13714 13765 13775
refl 13709
law 13777
subst 13720 13708 13714 13776 13778
subst 13716 13717 13714 13719 13779
subst 13715 13709 13714 13780 13778
+ 13713 51
= 13782 1
+ 13678 51
+ 51 13784
= 13785 341
spec 13726 51 13727
refl 13785
law 13788
subst 13786 13784 13713 13787 13789
+ 13713 1
+ 51 13725
= 13791 13792
spec 10591 13678 10592
spec 13793 51 13794
subst 13783 13785 13714 13790 13795
s 13713
= 1 13782
+ 13713 0
s 13799
= 13800 193
add0 13713
law 13802
refl 13800
law 13804
subst 13801 13799 13713 13803 13805
addS 13713 0
law 13807
subst 13783 13800 13797 13806 13808
refl 13782
law 13810
subst 13798 13782 13797 13809 13811
= 13533 193
= 13532 1
s 13678
= 1 13784
= 13784 1
+ 13678 0
s 13818
= 13819 193
add0 13678
law 13821
refl 13819
law 13823
subst 13820 13818 13678 13822 13824
addS 13678 0
law 13826
subst 13817 13819 13815 13825 13827
refl 13784
law 13829
subst 13816 13784 13815 13828 13830
= 13532 193
refl 13532
law 13833
subst 13832 357 13678 13698 13834
subst 13814 13815 13784 13831 13835
subst 13814 13784 13713 13787 13836
refl 13533
law 13838
subst 13813 13532 13713 13837 13839
subst 13712 13797 13782 13812 13840
subst 13712 13782 13714 13796 13841
subst 13712 13714 13709 13781 13842
mp 13710 13711 13843
intro 13844
mp 13598 13707 13845
intro 13846
mp 13601 1488 13847
+ 357 51
= 13849 13603
spec 13605 51 1488
= 13849 1
= 1 13603
= 13603 1
= 13603 193
= 13602 1
* 13678 51
= 13857 1
spec 13761 51 13762
subst 13858 13735 13678 13747 13859
= 13602 52
refl 13602
law 13862
subst 13861 357 13678 13698 13863
subst 13856 13857 13678 13860 13864
refl 13603
law 13866
subst 13855 13602 13678 13865 13867
subst 13854 13815 13784 13831 13868
subst 13854 13784 13713 13787 13869
subst 13853 13603 13713 13870 13867
= 13849 11188
refl 13849
law 13873
subst 13872 357 13678 13698 13874
subst 13852 13784 13713 13787 13875
subst 13852 13713 13603 13871 13876
mp 13850 13851 13877
intro 13878
mp 13607 1488 13879
* 51 13603
+ 13881 51
= 13533 13882
spec 13611 51 1488
= 1 13882
= 13882 1
= 13882 11188
= 13881 1
* 51 13713
= 13889 1
+ 10716 13729
= 13891 1
+ 51 13729
= 13893 341
refl 13893
law 13895
subst 13894 13729 13678 13749 13896
= 13891 13753
refl 13891
law 13899
subst 13898 10716 51 10731 13900
subst 13892 13893 13713 13897 13901
spec 10738 13678 10739
subst 13890 13891 13713 13902 13903
= 13881 55
refl 13881
law 13906
subst 13905 13603 13713 13870 13907
subst 13888 13889 13713 13904 13908
refl 13882
law 13910
subst 13887 13881 13713 13909 13911
subst 13886 13782 13714 13796 13912
subst 13885 13882 13714 13913 13911
subst 13712 13714 13882 13914 13842
mp 13883 13884 13915
intro 13916
mp 13613 13880 13917
intro 13918
mp 13616 1488 13919
= 375 246
imp 13921 89
all 13922
imp 13923 89
spec 181 168 1488
= 3639 51
imp 13926 89
all 13927
imp 13928 89
imp 523 3823
imp 13929 13930
spec 3836 51 3838
spec 13931 168 13932
mp 379 13933 1488
mp 8061 13934 8096
mp 13924 13925 13935
intro 13936
dne 13937
intro 13938
intro 13939
intro 13940
gen 13941
gen 13942
gen 13943
mp 13667 1488 13944
mp 13616 13945 13919
intro 13946
mp 13670 13920 13947
intro 13948
mp 13673 13848 13949
intro 13950
mp 13676 13677 13951
intro 13952
mp 13586 13587 13953
intro 13954
mp 492 13531 13955
intro 13956
imp 97 476
spec 175 0 1488
spec 13958 1 13959
mp 97 13960 1977
gen 13961
mp 477 13957 13962
intro 13963
imp 453 13570
all 13965
all 13966
all 13967
imp 13540 89
imp 13968 13969
imp 13970 89
imp 13971 89
imp 13547 13972
imp 13973 89
imp 13974 89
imp 13540 13975
imp 13976 89
imp 13977 89
all 13978
imp 13979 89
spec 470 13533 1488
imp 453 13663
all 13982
all 13983
all 13984
imp 13601 89
imp 13985 13986
imp 13987 89
imp 13988 89
imp 13616 13989
imp 13990 89
imp 13991 89
imp 13601 13992
imp 13993 89
spec 13978 51 1488
= 2 246
imp 13996 89
all 13997
imp 13998 89
= 3639 0
imp 14000 89
all 14001
imp 14002 89
imp 97 3823
imp 14003 14004
spec 3836 0 3838
spec 14005 168 14006
mp 453 14007 1488
spec 97 168 1488
mp 13999 14008 14009
mp 13924 13925 14010
intro 14011
dne 14012
intro 14013
intro 14014
intro 14015
gen 14016
gen 14017
gen 14018
mp 13985 1488 14019
mp 13601 14020 13847
intro 14021
mp 13988 13920 14022
intro 14023
mp 13991 13848 14024
intro 14025
mp 13994 13995 14026
intro 14027
mp 13980 13981 14028
intro 14029
mp 472 13964 14030
intro 14031
= 5 51
= 17 51
= 224 4723
imp 14035 89
all 14036
imp 14037 89
+ 4728 127
= 112 14039
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
imp 14038 14044
imp 14045 89
imp 5286 3205
imp 14046 14047
= 169 3547
imp 14049 89
all 14050
imp 14051 89
+ 3552 17
= 127 14053
imp 14054 89
all 14055
imp 14056 89
imp 14057 89
imp 14052 14058
imp 14059 89
= 7 3547
imp 14061 89
all 14062
imp 14063 89
+ 3552 5
= 127 14065
imp 14066 89
all 14067
imp 14068 89
imp 14069 89
imp 14064 14070
imp 14071 89
imp 14072 104
imp 14060 14073
all 14074
spec 337 51 4406
spec 14075 17 14076
spec 14048 51 14077
mp 431 14078 1488
mp 373 14079 1488
intro 14080
mp 431 1488 1488
intro 14082
intro 14083
mp 433 1488 14084
intro 14085
dne 14086
mp 431 14081 14087
intro 14088
mp 418 1488 1488
intro 14090
intro 14091
mp 433 1488 14092
intro 14093
dne 14094
mp 418 14089 14095
intro 14096
mp 434 1488 1488
intro 14098
intro 14099
mp 436 1488 14100
intro 14101
dne 14102
mp 434 14097 14103
intro 14104
mp 436 1488 4289
intro 14106
dne 14107
mp 373 14105 14108
intro 14109
mp 437 1488 1488
intro 14111
intro 14112
mp 439 1488 14113
intro 14114
dne 14115
mp 437 14110 14116
intro 14117
mp 439 1488 4305
intro 14119
dne 14120
mp 356 14118 14121
intro 14122
mp 440 14123 1488
mp 14034 1488 14124
intro 14125
gen 14126
mp 442 1488 14127
intro 14128
dne 14129
mp 14033 1488 14130
intro 14131
gen 14132
mp 445 1488 14133
intro 14134
dne 14135
intro 14136
gen 14137
mp 449 14032 14138
intro 14139
+ 690 17
= 14141 225
imp 14142 89
all 14143
imp 14144 89
imp 14145 89
imp 312 14146
imp 14147 89
+ 8118 112
= 14149 732
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
imp 7923 14154
imp 14155 89
+ 8118 5
= 14157 732
imp 14158 89
all 14159
imp 14160 89
imp 14161 89
imp 5623 14162
imp 14163 89
imp 14164 2634
imp 14156 14165
+ 8130 17
= 14167 739
imp 14168 89
all 14169
imp 14170 89
imp 14171 89
imp 7298 14172
imp 14173 89
= 7 7294
imp 14175 89
all 14176
imp 14177 89
+ 8130 5
= 14179 739
imp 14180 89
all 14181
imp 14182 89
imp 14183 89
imp 14178 14184
imp 14185 89
imp 14186 104
imp 14174 14187
all 14188
= 252 835
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
imp 250 14194
imp 14195 89
= 264 835
imp 14197 89
all 14198
imp 14199 89
imp 14200 89
imp 263 14201
imp 14202 89
imp 14203 104
imp 14196 14204
all 14205
all 14206
spec 276 127 1488
spec 14207 278 14208
spec 14189 5 14209
spec 14166 1 14210
imp 5632 14164
+ 8152 5
= 14213 739
imp 14214 89
all 14215
imp 14216 89
imp 14217 89
imp 738 14218
imp 14219 89
imp 748 14220
all 14221
= 835 285
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
imp 283 14227
imp 14228 89
= 294 835
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
imp 283 14234
imp 14235 89
imp 14229 14236
all 14237
all 14238
spec 305 127 1488
spec 14239 112 14240
spec 14222 17 14241
spec 14212 5 14242
mp 321 14243 1488
mp 14148 14211 14244
spec 14212 1 14242
mp 333 14246 1488
mp 13230 14245 14247
intro 14248
intro 14249
gen 14250
gen 14251
gen 14252
gen 14253
gen 14254
mp 340 14140 14255
intro 14256
mp 291 1488 13280
intro 14258
dne 14259
mp 283 1488 14260
spec 14143 1 1488
= 13292 1
subst 14263 285 127 7862 13299
mp 295 14262 14264
intro 14265
mp 14145 1488 14266
intro 14267
gen 14268
mp 288 7855 14269
intro 14270
dne 14271
mp 298 14261 14272
intro 14273
intro 14274
gen 14275
gen 14276
gen 14277
gen 14278
mp 306 14257 14279
intro 14280
imp 236 89
all 14282
= 232 13438
= 1895 1653
imp 14285 2900
= 8720 13
= 225 5
imp 14287 14288
all 14289
spec 46 112 1488
spec 14290 17 14291
spec 14286 231 14292
+ 3340 127
= 14294 1
+ 11333 112
+ 3340 112
= 14296 14297
imp 558 2634
imp 121 14299
spec 214 5 1488
spec 14300 1 14301
= 419 226
imp 14303 89
all 14304
imp 14305 89
= 224 1143
imp 14307 89
all 14308
imp 14309 89
+ 951 112
= 14311 732
+ 11333 127
= 14313 732
imp 14314 204
imp 14312 14315
imp 14310 14316
= 1370 903
imp 14318 89
all 14319
imp 14320 89
+ 1144 127
= 14322 739
* 1143 1
+ 14324 225
= 14325 739
imp 14326 204
imp 14323 14327
imp 14321 14328
all 14329
= 1682 981
imp 14331 89
all 14332
imp 14333 89
+ 1778 225
= 14335 835
* 903 1
+ 14337 17
= 14338 835
imp 14339 204
imp 14336 14340
imp 14334 14341
all 14342
all 14343
= 224 1174
imp 14345 89
all 14346
imp 14347 89
+ 2220 112
= 14349 868
* 981 1
+ 14351 17
= 14352 868
imp 14353 204
imp 14350 14354
imp 14348 14355
all 14356
all 14357
all 14358
= 232 1541
= 235 1541
imp 14361 204
imp 14360 14362
imp 230 14363
all 14364
all 14365
all 14366
all 14367
spec 244 225 1488
spec 14368 127 14369
spec 14359 17 14370
spec 14344 112 14371
spec 14330 1 14372
spec 14317 5 14373
mp 14306 14374 1488
mp 236 14375 1488
mp 233 14376 1488
mp 108 14302 14377
= 1370 1143
imp 14379 89
all 14380
imp 14381 89
= 14294 732
= 14296 732
imp 14384 558
imp 14383 14385
imp 14382 14386
= 1682 903
imp 14388 89
all 14389
imp 14390 89
+ 1144 225
= 14392 739
+ 14324 127
= 14394 739
imp 14395 204
imp 14393 14396
imp 14391 14397
all 14398
= 1710 981
imp 14400 89
all 14401
imp 14402 89
+ 1778 732
= 14404 835
imp 14405 14340
imp 14403 14406
all 14407
all 14408
spec 14359 112 14370
spec 14409 17 14410
spec 14399 5 14411
spec 14387 1 14412
mp 230 14413 1488
mp 233 14414 1488
mp 236 14415 1488
mp 204 14378 14416
subst 1916 5 1 14417 1975
subst 1487 1 5 14418 1492
refl 13438
law 14420
subst 14298 5 1 14419 14421
= 1 14311
refl 235
law 14424
subst 14423 235 225 1488 14425
subst 2902 235 13438 14422 14426
subst 14295 225 13438 14427 1488
mp 14284 14293 14428
mp 2689 1488 14429
intro 14430
gen 14431
mp 14283 1488 14432
intro 14433
dne 14434
mp 37 1488 14435
intro 14436
gen 14437
mp 255 1488 14438
intro 14439
dne 14440
intro 14441
mp 268 1488 1488
intro 14443
intro 14444
mp 270 1488 14445
intro 14446
dne 14447
mp 268 14442 14448
intro 14449
mp 270 1488 13515
intro 14451
dne 14452
mp 263 14450 14453
intro 14454
mp 271 14455 1488
intro 14456
mp 256 1488 1488
intro 14458
intro 14459
mp 258 1488 14460
intro 14461
dne 14462
mp 256 14457 14463
intro 14464
mp 250 1488 1488
intro 14466
intro 14467
mp 258 1488 14468
intro 14469
dne 14470
mp 250 14465 14471
intro 14472
mp 259 14473 1488
intro 14474
intro 14475
gen 14476
gen 14477
gen 14478
gen 14479
mp 277 14281 14480
intro 14481
s 14294
+ 14483 1
= 14484 14294
imp 14485 89
all 14486
imp 14487 89
spec 181 232 1488
+ 14311 1
= 14490 14294
imp 14491 89
all 14492
imp 14493 89
= 14484 14311
imp 14495 89
all 14496
imp 14497 89
+ 3612 225
s 14499
+ 14500 1
* 1143 17
+ 14502 127
= 14501 14503
imp 14504 89
all 14505
imp 14506 89
+ 14503 1
= 14508 5
imp 14509 89
all 14510
imp 14511 89
= 14501 5
imp 14513 89
all 14514
imp 14515 89
imp 14512 14516
imp 14507 14517
+ 4135 732
s 14519
+ 14520 1
= 14521 17
imp 14522 89
all 14523
imp 14524 89
= 14521 5
imp 14526 89
all 14527
imp 14528 89
imp 108 14529
imp 14525 14530
all 14531
s 232
spec 125 14533 1488
spec 14532 235 14534
spec 14518 232 14535
+ 3340 226
+ 14537 1
= 14538 14311
imp 14539 89
all 14540
imp 14541 89
= 14484 14537
imp 14543 89
all 14544
imp 14545 89
+ 3612 1143
= 14501 14547
imp 14548 89
all 14549
imp 14550 89
+ 14547 1
= 14552 5
imp 14553 89
all 14554
imp 14555 89
imp 14556 14516
imp 14551 14557
spec 14532 13474 14534
spec 14558 235 14559
+ 3340 223
+ 14561 1
= 14562 14537
imp 14563 89
all 14564
imp 14565 89
= 14484 14561
imp 14567 89
all 14568
imp 14569 89
+ 3612 226
= 14501 14571
imp 14572 89
all 14573
imp 14574 89
+ 14571 1
= 14576 5
imp 14577 89
all 14578
imp 14579 89
imp 14580 14516
imp 14575 14581
+ 231 246
spec 14532 14583 14534
spec 14582 13474 14584
= 14533 14583
= 14483 1
imp 14587 14516
spec 110 14533 1488
spec 14588 14583 14589
= 1 14561
addS 231 112
law 14592
refl 14583
law 14594
subst 14591 14583 14533 14593 14595
mp 14586 14590 14596
mp 14570 14585 14597
+ 3340 1
= 14599 3340
imp 14600 89
all 14601
imp 14602 89
+ 3612 1
= 14604 3612
imp 14605 89
all 14606
imp 14607 89
+ 3612 5
= 14576 14609
imp 14610 89
all 14611
imp 14612 89
imp 5822 14613
imp 14608 14614
+ 4135 1
= 14616 4135
imp 14617 89
all 14618
imp 14619 89
+ 4135 17
+ 14621 1
+ 4135 5
= 14622 14623
imp 14624 89
all 14625
imp 14626 89
imp 108 14627
imp 14620 14628
all 14629
+ 4185 1
= 14631 112
imp 14632 89
all 14633
imp 14634 89
+ 4185 17
+ 14636 1
= 14637 135
imp 14638 89
all 14639
imp 14640 89
imp 108 14641
imp 14635 14642
all 14643
all 14644
spec 144 231 1488
spec 14645 231 14646
spec 14630 246 14647
spec 14615 223 14648
spec 92 231 1488
mp 14603 14649 14650
mp 230 14651 1488
mp 14566 14598 14652
mp 14546 14560 14653
+ 951 1
= 14655 14311
imp 14656 89
all 14657
imp 14658 89
= 14538 951
imp 14660 89
all 14661
imp 14662 89
= 14552 14502
imp 14664 89
all 14665
imp 14666 89
+ 14502 1
= 14668 5
imp 14669 89
all 14670
imp 14671 89
imp 14672 14556
imp 14667 14673
+ 4135 903
+ 14675 1
= 14676 17
imp 14677 89
all 14678
imp 14679 89
= 14676 5
imp 14681 89
all 14682
imp 14683 89
imp 108 14684
imp 14680 14685
all 14686
spec 125 13474 1488
spec 14687 234 14688
spec 14674 235 14689
* 226 168
+ 14691 1
= 14692 951
imp 14693 89
all 14694
imp 14695 89
= 14538 14691
imp 14697 89
all 14698
imp 14699 89
* 1143 246
= 14552 14701
imp 14702 89
all 14703
imp 14704 89
+ 14701 1
= 14706 5
imp 14707 89
all 14708
imp 14709 89
imp 14710 14556
imp 14705 14711
spec 14687 13470 14688
spec 14712 234 14713
= 13474 13470
= 14537 1
imp 14716 14556
spec 110 13474 1488
spec 14717 13470 14718
= 1 14691
mulS 223 5
law 14721
refl 13470
law 14723
subst 14720 13470 13474 14722 14724
mp 14715 14719 14725
mp 14700 14714 14726
= 1370 226
imp 14728 89
all 14729
imp 14730 89
= 1682 1143
imp 14732 89
all 14733
imp 14734 89
= 14706 1144
imp 14736 89
all 14737
imp 14738 89
imp 7192 14739
imp 14735 14740
= 1710 903
imp 14742 89
all 14743
imp 14744 89
* 903 17
+ 14746 1
= 14747 1778
imp 14748 89
all 14749
imp 14750 89
imp 108 14751
imp 14745 14752
all 14753
+ 981 1
= 14755 112
imp 14756 89
all 14757
imp 14758 89
* 981 17
+ 14760 1
= 14761 148
imp 14762 89
all 14763
imp 14764 89
imp 108 14765
imp 14759 14766
all 14767
all 14768
spec 157 223 1488
spec 14769 223 14770
spec 14754 6 14771
spec 14741 1 14772
spec 92 223 1488
mp 14731 14773 14774
mp 186 14775 1488
mp 14696 14727 14776
mp 14663 14690 14777
= 235 235
spec 14657 17 1488
mp 14779 14780 14425
intro 14781
mp 14659 14778 14782
mp 14542 14654 14783
mp 14498 14536 14784
= 235 232
= 14311 1
imp 14787 14512
spec 110 235 1488
spec 14788 232 14789
= 1 14294
refl 232
law 14792
subst 14791 232 225 1488 14793
subst 14787 225 232 14794 1488
mp 14786 14790 14795
mp 14494 14785 14796
mp 14488 14489 14797
intro 14798
imp 204 89
spec 221 1 1488
spec 220 5 14801
mp 14800 14802 1488
mp 186 14799 14803
intro 14804
dne 14805
intro 14806
intro 14807
intro 14808
gen 14809
gen 14810
gen 14811
gen 14812
gen 14813
gen 14814
mp 245 14482 14815
intro 14816
imp 1487 89
spec 209 5 10421
imp 566 558
spec 206 5 1488
spec 14820 1 14821
mp 200 14822 1488
mp 204 14819 14823
spec 12983 1 12984
subst 1487 1 5 1488 1492
mp 104 14825 14826
mp 108 1488 14827
intro 14828
mp 14818 14824 14829
intro 14830
gen 14831
gen 14832
mp 222 14817 14833
intro 14834
spec 7201 1 7202
spec 10186 5 14836
spec 7562 1 7563
mp 108 14838 1488
mp 187 14839 1488
mp 186 14837 14840
mp 204 14841 1488
mp 7183 7184 14842
intro 14843
dne 14844
intro 14845
intro 14846
gen 14847
gen 14848
mp 215 14835 14849
intro 14850
mp 192 12718 1488
= 224 112
imp 14853 89
all 14854
imp 14855 89
spec 14854 1 1488
+ 223 5
= 14858 1
= 1 133
refl 135
law 14861
subst 14860 135 17 1488 14862
subst 1654 17 135 14863 1893
= 14858 128
+ 51 1653
+ 112 193
+ 127 6
= 1 14868
= 14868 1
+ 112 341
+ 127 8706
= 14872 1
+ 51 113
+ 51 1651
= 14875 341
refl 14874
law 14877
subst 14876 113 1653 1898 14878
+ 127 341
+ 51 128
= 14880 14881
spec 8955 51 8956
spec 14882 1 14883
subst 14873 14874 14866 14879 14884
= 14868 128
refl 14867
law 14887
subst 14886 193 341 11207 14888
subst 14870 14871 14866 14885 14889
subst 14869 14867 14866 14890 14888
+ 9348 1
+ 8687 5
= 14893 1
+ 8687 1
= 14895 14881
spec 10591 112 10592
spec 14896 1 14897
subst 14894 14874 14866 14879 14898
= 14858 13
refl 419
law 14901
subst 14900 246 9348 9574 14902
subst 14859 14892 14866 14899 14903
subst 14859 14866 14867 14891 14904
subst 14865 193 5 11957 14905
subst 14859 135 17 14864 14906
mp 10181 14857 14907
intro 14908
mp 14856 1488 14909
intro 14910
gen 14911
mp 196 14852 14912
intro 14913
dne 14914
mp 10184 1488 14915
intro 14916
= 112 113
= 1 9560
refl 11163
law 14920
subst 14919 11163 17 11574 14921
subst 14918 0 1 12725 14922
subst 3205 25 5 1488 14923
mp 37 1488 14924
intro 14925
dne 14926
mp 10184 1488 14927
intro 14928
mp 192 14917 14929
intro 14930
dne 14931
mp 10184 1488 14932
intro 14933
gen 14934
mp 107 1488 14935
intro 14936
dne 14937
intro 14938
intro 14939
gen 14940
gen 14941
mp 211 14851 14942
intro 14943
imp 186 89
= 8 168
imp 14946 89
all 14947
imp 14948 89
imp 14945 14949
all 14950
imp 206 14951
all 14952
imp 97 89
imp 14954 12753
all 14955
ind 206
mp 97 1488 1977
intro 14958
dne 14959
intro 14960
gen 14961
mp 14956 14957 14962
= 25 246
imp 14964 89
all 14965
imp 14966 89
spec 175 1 1488
spec 174 17 14968
imp 12810 603
spec 14970 1 1488
imp 781 5892
spec 175 17 1488
spec 14972 1 14973
mp 121 14974 1488
subst 5812 193 5 11957 14975
mp 10184 1488 14976
intro 14977
mp 566 14971 14978
mp 558 14969 14979
subst 12806 193 5 11957 14980
mp 14967 1488 14981
intro 14982
gen 14983
mp 196 14852 14984
intro 14985
dne 14986
mp 14949 1488 14987
intro 14988
spec 97 6 1488
subst 12736 0 1 12725 14990
mp 14949 1488 14991
intro 14992
mp 192 14989 14993
intro 14994
dne 14995
intro 14996
gen 14997
intro 14998
gen 14999
mp 14953 14963 15000
mp 207 14944 15001
intro 15002
= 193 0
imp 15004 89
= 6 193
imp 15006 89
all 15007
imp 15008 89
imp 15005 15009
imp 198 15010
all 15011
= 0 0
imp 15013 89
= 0 193
imp 15015 89
all 15016
imp 15017 89
imp 15014 15018
ind 198
refl 0
law 15021
mp 15013 1488 15022
intro 15023
dne 15024
intro 15025
mp 15019 15020 15026
= 193 193
spec 15007 1 1488
refl 193
law 15030
mp 15028 15029 15031
intro 15032
intro 15033
intro 15034
gen 15035
mp 15012 15027 15036
mp 199 15003 15037
intro 15038
mp 186 14837 1488
spec 110 1 1488
spec 109 5 15041
subst 1916 5 1 1488 1975
mp 1487 15042 15043
mp 204 15040 15044
mp 7183 7184 15045
intro 15046
intro 15047
gen 15048
gen 15049
mp 190 15039 15050
intro 15051
nz 1
law 15053
+ 5 193
= 15055 11161
+ 1 6
= 15057 11193
= 6 0
imp 15058 15059
+ 1 168
= 15061 13
= 168 5
imp 15062 15063
all 15064
spec 46 193 1488
spec 15065 0 15066
spec 15060 5 15067
+ 17 6
= 15069 1
= 1 11163
refl 11161
law 15072
subst 15071 11161 5 11167 15073
subst 11139 5 11161 15074 1488
+ 17 8706
= 15076 1
+ 17 341
= 15078 11149
spec 8798 51 8799
spec 15079 1 15080
subst 15077 10040 11136 11147 15081
= 15069 25
refl 15055
law 15084
subst 15083 193 341 11207 15085
subst 15070 10039 11136 15082 15086
subst 15070 11136 7 11182 15087
subst 15070 7 11161 15075 15088
mp 15056 15068 15089
mp 15004 15054 15090
mp 89 1488 15091
intro 15092
gen 15093
mp 179 1488 15094
intro 15095
dne 15096
intro 15097
gen 15098
mp 182 15052 15099
intro 15100
spec 13094 1 1488
+ 246 5
= 15103 193
= 1 135
refl 25
law 15106
subst 15105 25 5 1488 15107
subst 1916 5 25 15108 1975
= 15103 1
+ 51 42
s 25
= 1 3674
= 3674 1
+ 42 51
+ 5 112
+ 15116 51
= 15117 1
+ 1 11140
spec 10041 17 10043
+ 1 11158
+ 5 9556
= 15122 8
refl 15121
law 15124
subst 15123 11158 11140 11569 15125
+ 15116 1
= 15127 8796
spec 22 17 8488
spec 15128 51 15129
subst 15118 15121 15119 15126 15130
subst 15118 15119 15111 15120 15131
s 42
= 1 15117
+ 42 0
s 15135
+ 15116 0
s 15137
= 15138 193
add0 42
law 15140
refl 15136
law 15142
subst 15139 15135 42 15141 15143
addS 42 0
law 15145
subst 15118 15136 15133 15144 15146
refl 15115
law 15148
subst 15134 15115 15133 15147 15149
= 3674 193
spec 6936 1 6937
refl 15112
law 15153
subst 15151 25 42 15152 15154
subst 15114 15133 15115 15150 15155
subst 15114 15115 15111 15132 15156
subst 15113 15112 15111 15157 15154
+ 9348 5
= 15159 1
+ 51 135
= 15161 341
refl 11149
law 15163
subst 15162 25 42 15152 15164
= 14892 14874
spec 10591 17 10592
spec 15166 1 15167
subst 15160 11149 15111 15165 15168
= 15103 13
refl 169
law 15171
subst 15170 168 11140 11584 15172
subst 15110 11148 15111 15169 15173
subst 15110 15111 15112 15158 15174
subst 15104 25 5 15109 15175
mp 170 15102 15176
intro 15177
mp 13096 1488 15178
intro 15179
gen 15180
mp 107 1488 15181
intro 15182
dne 15183
intro 15184
gen 15185
gen 15186
mp 176 15101 15187
intro 15188
+ 113 5
= 15190 18
= 9271 113
= 1651 112
imp 15192 15193
= 6608 8
= 6607 5
imp 15195 15196
all 15197
spec 40 113 1488
spec 15198 17 15199
spec 15194 5 15200
+ 1651 17
= 15202 1
+ 1 15116
+ 133 5
= 1 15205
= 15205 1
+ 17 127
+ 15208 5
= 15209 1
+ 5 1653
spec 32 112 8814
+ 17 1651
= 15213 25
refl 8796
law 15215
subst 15214 113 1653 1898 15216
+ 15208 1
+ 17 128
= 15218 15219
spec 8445 112 8446
spec 15220 1 15221
subst 15210 8796 15211 15217 15222
subst 15210 15211 15204 15212 15223
= 15205 13
spec 1896 5 1897
refl 159
law 15227
subst 15225 135 15116 15226 15228
subst 15207 15127 15204 15224 15229
subst 15206 159 15204 15230 15228
+ 1653 5
+ 1765 17
= 15233 1
+ 1 135
+ 5 133
= 15236 8
refl 15235
law 15238
subst 15237 135 15116 15226 15239
+ 1765 1
= 15241 8964
spec 22 112 8488
spec 15242 5 15243
subst 15234 15235 15204 15240 15244
= 15202 42
refl 15190
law 15247
subst 15246 113 1653 1898 15248
subst 15203 15232 15204 15245 15249
subst 15203 15204 159 15231 15250
subst 15203 159 18 1488 15251
mp 15191 15201 15252
mp 114 1650 15253
intro 15254
mp 132 1488 15255
intro 15256
gen 15257
mp 162 1488 15258
intro 15259
dne 15260
intro 15261
gen 15262
gen 15263
gen 15264
mp 167 15189 15265
intro 15266
* 225 112
+ 15268 1
= 15269 146
imp 15270 89
all 15271
imp 15272 89
* 732 127
+ 15274 1
= 15275 15268
imp 15276 89
all 15277
imp 15278 89
+ 9179 9050
+ 15268 15280
= 15281 146
spec 15277 15280 1488
+ 9204 64
+ 15274 15284
= 15285 9697
= 1 8328
refl 695
law 15288
subst 15287 695 127 1488 15289
subst 2905 127 695 15290 2907
* 8328 5
+ 9204 15292
+ 15274 15293
* 8328 1
= 15294 15295
= 1 1651
refl 113
law 15298
subst 15297 113 17 1488 15299
subst 1654 17 113 15300 1893
= 15294 1
+ 9179 9319
+ 8369 15303
+ 64 15304
* 695 113
* 8328 1651
= 1 15307
= 15307 1
+ 5 225
* 15310 1653
+ 17 732
* 15312 1765
= 15313 1
+ 64 9179
+ 8369 9319
+ 15315 15316
+ 9203 9204
* 127 732
+ 8388 15319
+ 15318 15320
= 15321 1
+ 9179 15316
+ 64 15323
+ 9204 15320
+ 9203 15325
= 15326 9222
+ 9204 8415
+ 8388 10576
= 15328 15329
spec 11628 8369 11629
spec 15330 9319 15331
refl 15324
law 15333
subst 15327 15323 15304 15332 15334
+ 15318 1
+ 9203 10576
= 15336 15337
spec 9339 9179 9340
spec 15338 15316 15339
subst 15322 15324 15305 15335 15340
* 5 1653
* 225 1653
+ 15342 15343
* 17 1765
* 732 1765
+ 15345 15346
= 15347 1
+ 15315 15343
+ 15318 15346
= 15350 15336
= 15346 1
+ 8703 15268
+ 9023 15274
= 15354 1
+ 8369 15268
+ 8388 15274
= 15357 8415
spec 9030 112 9031
refl 15356
law 15360
subst 15358 15268 9319 15359 15361
+ 1 15274
= 15354 15363
refl 15353
law 15365
subst 15364 8703 8369 9032 15366
subst 15355 15356 15316 15362 15367
* 732 8
+ 9023 9029
= 15369 15370
* 739 8
* 739 5
+ 15373 11772
= 15372 15374
all 15375
spec 74 225 1488
spec 15376 1 15377
spec 15371 112 15378
subst 15352 15353 15316 15368 15379
refl 15349
law 15381
subst 15351 15343 15316 15380 15382
+ 1 15346
= 15347 15384
= 15345 1
+ 59 9179
+ 69 9204
= 15388 11448
refl 15387
law 15390
subst 15389 59 64 10636 15391
spec 8555 1 8556
spec 72 112 15393
subst 15386 15387 15315 15392 15394
refl 15344
law 15396
subst 15385 15342 15315 15395 15397
subst 15348 15349 15317 15383 15398
* 15312 1
+ 70 9029
= 15400 15401
* 135 1
+ 532 59
= 15403 15404
all 15405
spec 80 5 1488
spec 15406 225 15407
spec 15402 1653 15408
subst 15314 15344 15317 15399 15409
subst 15314 15317 15305 15341 15410
* 15310 113
* 15312 1651
= 15413 15400
refl 15412
law 15415
subst 15414 113 1653 1898 15416
* 1 1651
= 15307 15418
spec 8649 5 8650
refl 15306
law 15421
subst 15419 695 15310 15420 15422
subst 15309 15412 15311 15417 15423
subst 15309 15311 15305 15411 15424
subst 15308 15306 15305 15425 15422
+ 8369 9179
+ 64 15427
+ 9319 15428
+ 8388 9204
+ 9203 15430
+ 15319 15431
= 15432 1
+ 9319 15427
+ 64 15434
+ 15319 15430
+ 9203 15436
= 15437 9222
= 15436 1
+ 9319 9179
+ 8369 15440
+ 15319 9204
+ 8388 15442
= 15443 8415
+ 15319 1
+ 1 15319
= 15445 15446
spec 15 9319 1488
spec 15447 9179 15448
refl 15441
law 15450
subst 15444 15440 15303 15449 15451
+ 15319 8415
+ 8388 15445
= 15453 15454
* 225 739
+ 15456 8
+ 15456 1
+ 5 15458
= 15457 15459
all 15460
spec 34 9319 1488
spec 15461 8369 15462
spec 15455 9179 15463
subst 15439 15441 15304 15452 15464
refl 15435
law 15466
subst 15438 15434 15304 15465 15467
+ 15319 9222
+ 9203 15445
= 15469 15470
spec 15461 64 15462
spec 15471 15427 15472
subst 15433 15435 15305 15468 15473
* 695 1
+ 9179 15475
+ 9319 15476
+ 15319 15293
= 15478 15445
= 15293 1
+ 64 8369
+ 9179 15481
+ 9203 8388
+ 9204 15483
= 15484 1
+ 9179 8369
+ 64 15486
+ 9204 8388
+ 9203 15488
= 15489 9222
spec 11449 8369 11450
refl 15487
law 15492
subst 15490 15486 15427 15491 15493
+ 9204 9222
= 15495 15337
spec 11628 64 11629
spec 15496 8369 15497
subst 15485 15487 15428 15494 15498
= 15293 10576
= 15292 1
* 15310 1
* 15312 5
= 15503 1
+ 59 8703
+ 69 9023
= 15506 1
+ 64 8703
+ 9203 9023
= 15509 9222
refl 15508
law 15511
subst 15510 8703 8369 9032 15512
= 15506 9036
refl 15505
law 15515
subst 15514 59 64 10636 15516
subst 15507 15508 15481 15513 15517
spec 15402 1 15408
subst 15504 15505 15481 15518 15519
= 15292 64
refl 15475
law 15522
subst 15521 695 15310 15420 15523
subst 15501 15502 15481 15520 15524
refl 15476
law 15526
subst 15500 15475 15481 15525 15527
subst 15480 15482 15428 15499 15528
refl 15477
law 15530
subst 15479 15476 15428 15529 15531
+ 1 15293
= 15294 15533
+ 15268 15476
refl 15535
law 15536
subst 15534 15268 9319 15359 15537
subst 15302 15477 15429 15532 15538
subst 15302 15429 15305 15474 15539
subst 15302 15305 15306 15426 15540
subst 15296 113 17 15301 15541
subst 15286 695 127 15291 15542
mp 15282 15283 15543
intro 15544
mp 15279 1488 15545
intro 15546
gen 15547
mp 116 1488 15548
intro 15549
dne 15550
mp 15273 1488 15551
intro 15552
gen 15553
mp 131 1488 15554
intro 15555
dne 15556
intro 15557
intro 15558
gen 15559
gen 15560
gen 15561
gen 15562
mp 158 15267 15563
intro 15564
+ 225 112
+ 15566 1
= 15567 133
imp 15568 89
all 15569
imp 15570 89
+ 732 127
+ 15572 1
= 15573 15566
imp 15574 89
all 15575
imp 15576 89
+ 15566 8
= 15578 133
spec 15575 8 1488
+ 15572 18
= 15581 1653
+ 8328 1
= 15581 15583
= 15581 1
+ 5 2456
+ 1 15586
+ 695 113
+ 8328 1651
= 1 15589
= 15589 1
+ 15310 1653
+ 15312 1765
= 15593 1
+ 1 2456
+ 5 15595
spec 32 2456 8814
+ 225 1653
+ 5 15598
+ 732 1765
+ 17 15600
= 15601 25
= 15600 1
+ 1 15566
+ 5 15572
= 15605 8
spec 8649 112 8650
refl 15604
law 15608
subst 15606 15566 2456 15607 15609
+ 732 8
+ 5 6671
= 15611 15612
+ 739 8
+ 5 6686
= 15614 15615
all 15616
spec 34 225 1488
spec 15617 1 15618
spec 15613 112 15619
subst 15603 15604 15595 15610 15620
refl 15599
law 15622
subst 15602 15598 15595 15621 15623
+ 15312 1
+ 17 6671
= 15625 15626
spec 8445 225 8446
spec 15627 1653 15628
subst 15594 15599 15596 15624 15629
subst 15594 15596 15587 15597 15630
+ 15310 113
+ 15312 1651
= 15633 15625
refl 15632
law 15635
subst 15634 113 1653 1898 15636
+ 1 1651
= 15589 15638
refl 15588
law 15640
subst 15639 695 15310 15420 15641
subst 15591 15632 15592 15637 15642
subst 15591 15592 15587 15631 15643
subst 15590 15588 15587 15644 15641
+ 2456 13
+ 127 732
+ 15647 5926
= 15648 1
+ 1 15310
+ 112 15650
+ 5 15312
+ 127 15652
= 15653 1
+ 112 15310
+ 1 15655
+ 127 15312
+ 5 15657
= 15658 8
+ 127 25
= 15660 15219
spec 8955 5 8956
spec 15661 225 15662
refl 15656
law 15664
subst 15659 15655 15586 15663 15665
spec 8965 15310 8966
subst 15654 15656 15587 15666 15667
+ 225 13
+ 112 15669
+ 732 5926
+ 127 15671
= 15672 128
= 15671 1
+ 1 695
+ 5 8328
= 15676 8
refl 15675
law 15678
subst 15677 695 15310 15420 15679
spec 15613 5 15619
subst 15674 15675 15650 15680 15681
refl 15670
law 15683
subst 15673 15669 15650 15682 15684
+ 15647 1
+ 127 6671
= 15686 15687
+ 695 1
= 15689 8952
all 15690
spec 23 112 1488
spec 15691 225 15692
spec 15688 13 15693
subst 15649 15670 15651 15685 15694
subst 15649 15651 15587 15668 15695
+ 2456 8
+ 15647 18
= 15698 15686
refl 15697
law 15700
subst 15699 8 13 8756 15701
+ 1 18
= 15581 15703
refl 15578
law 15705
subst 15704 15566 2456 15607 15706
subst 15585 15697 15646 15702 15707
subst 15585 15646 15587 15696 15708
subst 15585 15587 15588 15645 15709
subst 15584 113 17 15301 15710
subst 15582 695 127 15291 15711
mp 15579 15580 15712
intro 15713
mp 15577 1488 15714
intro 15715
gen 15716
mp 116 1488 15717
intro 15718
dne 15719
mp 15571 1488 15720
intro 15721
gen 15722
mp 131 1488 15723
intro 15724
dne 15725
intro 15726
intro 15727
gen 15728
gen 15729
gen 15730
gen 15731
mp 145 15565 15732
intro 15733
= 8963 17
spec 13006 8 1488
+ 225 18
= 15737 1
= 15737 13
= 1 6607
subst 15740 1651 112 1488 6747
subst 2910 112 1651 15741 3148
+ 1 1765
+ 6607 5
= 1 15744
= 15744 1
+ 6933 5
= 15747 1
+ 5 1895
spec 32 127 8814
+ 17 695
= 15751 25
spec 8721 1 8722
refl 8964
law 15754
subst 15752 128 1895 15753 15755
+ 6933 1
+ 17 6659
= 15757 15758
spec 8445 127 8446
spec 15759 1 15760
subst 15748 8964 15749 15756 15761
subst 15748 15749 15743 15750 15762
= 15744 13
spec 8721 5 8722
refl 9271
law 15766
subst 15764 1651 1765 15765 15767
subst 15746 15241 15743 15763 15768
subst 15745 9271 15743 15769 15767
+ 127 13
+ 225 5926
= 15772 1
+ 5 6607
= 15774 8
refl 15638
law 15776
subst 15775 1651 1765 15765 15777
all 15613
spec 34 127 1488
spec 15779 1 15780
spec 8954 5 15781
subst 15773 15638 15743 15778 15782
= 15737 6659
refl 8963
law 15785
subst 15784 8 13 8756 15786
subst 15738 15771 15743 15783 15787
subst 15738 15743 9271 15770 15788
subst 15739 1651 112 15742 15789
subst 15738 113 17 15301 15790
mp 15735 15736 15791
intro 15792
mp 13008 1488 15793
intro 15794
gen 15795
mp 116 1488 15796
intro 15797
dne 15798
mp 8005 1488 15799
intro 15800
gen 15801
mp 116 1488 15802
intro 15803
dne 15804
intro 15805
intro 15806
gen 15807
gen 15808
gen 15809
mp 126 15734 15810
intro 15811
= 11161 1
spec 106 0 1488
= 11163 1
subst 15815 5 1 1488 11167
mp 15813 15814 15816
intro 15817
intro 15818
gen 15819
gen 15820
mp 111 15812 15821
intro 15822
= 11188 193
spec 100 51 1488
= 1 6
subst 15826 193 341 11207 15031
subst 11192 341 193 15827 11190
mp 15824 15825 15828
intro 15829
gen 15830
mp 103 15823 15831
intro 15832
spec 95 1 1488
spec 3 1 1488
mp 3 15834 15835
intro 15836
gen 15837
mp 98 15833 15838
intro 15839
= 11193 1
spec 90 0 1488
mp 15841 15842 11197
intro 15843
gen 15844
mp 93 15840 15845
intro 15846
* 69 193
* 5 193
* 17 15849
= 15848 15850
imp 84 15851
all 15852
* 59 0
* 1 0
* 5 15855
= 15854 15856
ind 84
* 69 0
= 15859 1
* 5 0
* 17 0
= 15862 70
= 1 15861
mul0 1
law 15865
refl 15855
law 15867
subst 15864 15855 0 15866 15868
refl 15861
law 15870
subst 15863 0 15855 15869 15871
= 1 15862
mul0 5
law 15874
subst 15873 15861 0 15875 15871
subst 12719 15861 15856 15872 15876
mul0 59
law 15878
subst 15860 0 15856 15877 15879
mp 15857 15858 15880
* 588 6
= 15882 1
+ 82 69
* 588 5
+ 15885 588
= 15886 1
+ 83 69
+ 11879 588
= 15889 1
+ 59 5
* 17 15891
+ 69 17
* 112 15893
= 15894 532
* 17 6
= 1 15896
mulS 5 1
law 15898
refl 15849
law 15900
subst 15897 15849 15891 15899 15901
refl 15892
law 15903
subst 15895 15891 15849 15902 15904
= 1 15894
+ 69 1
* 112 15907
+ 11879 532
= 15908 15909
spec 9407 59 9408
spec 15910 5 15911
subst 15906 15892 15888 15912 15904
subst 15890 15892 15850 15905 15913
= 15886 10941
refl 15884
law 15916
subst 15915 82 83 1488 15917
subst 15887 15888 15850 15914 15918
mulS 69 1
law 15920
subst 15883 15884 15850 15919 15921
intro 15922
gen 15923
mp 15853 15881 15924
gen 15925
gen 15926
mp 87 15847 15927
intro 15928
* 2903 5
= 15930 1
* 1 18
* 5 2903
= 15933 1
+ 10544 64
+ 9179 9203
= 15936 1
+ 70 64
+ 148 9203
+ 148 1
= 15939 15940
spec 66 1 1488
spec 65 5 15942
refl 15938
law 15944
subst 15941 64 59 15943 15945
+ 1 9203
= 15936 15947
spec 65 17 15942
refl 15935
law 15950
subst 15948 10544 70 15949 15951
subst 15937 15938 77 15946 15952
* 5 113
+ 9179 59
= 15954 15955
spec 73 17 8592
spec 15956 5 15957
subst 15934 15935 77 15953 15958
* 2903 1
* 1 2903
= 15960 15961
spec 66 18 1488
spec 15962 1 15963
subst 15931 15932 77 15959 15964
gen 15965
gen 15966
gen 15967
mp 81 15929 15968
intro 15969
* 17 15055
* 17 193
+ 69 15972
= 15971 15973
imp 72 15974
all 15975
* 5 11193
+ 59 15861
= 15977 15978
ind 72
* 17 11161
= 15981 1
= 69 1
+ 59 0
+ 69 0
= 15985 15907
refl 15984
law 15987
subst 15986 0 15861 15876 15988
= 1 15985
add0 59
law 15991
subst 15990 15984 59 15992 15988
subst 15983 15984 15978 15989 15993
= 15981 70
refl 15977
law 15996
subst 15995 11193 1 11197 15997
subst 15982 59 15978 15994 15998
mp 15979 15980 15999
* 112 15069
= 16001 1
* 17 9
* 112 395
= 16004 1
+ 68 17
* 112 18
+ 16007 112
= 16008 1
+ 71 17
+ 588 148
+ 16011 112
= 16012 1
+ 70 17
+ 69 16014
+ 148 112
+ 588 16016
+ 588 1
= 16017 16018
* 112 6
= 1 16020
mulS 17 1
law 16022
refl 15972
law 16024
subst 16021 15972 16014 16023 16025
refl 16015
law 16027
subst 16019 16014 15972 16026 16028
+ 16011 1
+ 588 15940
= 16030 16031
+ 9174 5
+ 16033 1
+ 9174 8
= 16034 16035
all 16036
spec 23 69 1488
spec 16037 70 16038
spec 16032 17 16039
subst 16013 16015 15973 16029 16040
= 16008 1653
refl 16006
law 16043
subst 16042 68 71 1488 16044
subst 16009 16010 15973 16041 16045
mulS 17 8
law 16047
subst 16005 16006 15973 16046 16048
= 16001 532
addS 5 1
law 16051
refl 15971
law 16053
subst 16050 15055 9 16052 16054
subst 16002 16003 15973 16049 16055
intro 16056
gen 16057
mp 15976 16000 16058
gen 16059
gen 16060
mp 75 15970 16061
intro 16062
= 15849 13217
imp 65 16064
all 16065
= 15855 48
ind 65
= 15861 1
* 0 5
= 1 16070
spec 49 1 1488
refl 48
law 16073
subst 16071 48 0 16072 16074
subst 16069 0 48 16075 15866
mp 16067 16068 16076
= 15896 1
= 15893 1
+ 64 5
* 6 17
= 1 16081
spec 62 1 1488
spec 61 5 16083
refl 13217
law 16085
subst 16082 13217 16080 16084 16086
= 15893 42
refl 15891
law 16089
subst 16088 59 64 1488 16090
subst 16079 16080 13217 16087 16091
subst 16078 15891 13217 16092 15899
intro 16093
gen 16094
mp 16066 16077 16095
gen 16096
mp 67 16063 16097
intro 16098
* 6 193
+ 15849 193
= 16100 16101
imp 61 16102
all 16103
+ 15855 0
= 13357 16105
ind 61
= 13361 1
+ 15861 0
= 1 16109
add0 15855
law 16111
refl 16105
law 16113
subst 16110 16105 15855 16112 16114
subst 12719 15855 16105 16115 15869
subst 16108 0 16105 16116 13365
mp 16106 16107 16117
* 168 6
= 16119 1
+ 11413 168
= 16121 1
+ 60 6
+ 69 5
+ 16124 168
= 16125 1
+ 60 5
s 16127
+ 16124 17
s 16129
= 16130 1
+ 15891 1
s 16132
+ 15893 5
s 16134
= 16135 1
+ 15891 193
+ 15893 6
= 16138 15057
refl 16137
law 16140
subst 16139 15891 15849 15902 16141
= 1 16138
addS 15891 1
law 16144
subst 16143 16137 16133 16145 16141
subst 16136 16137 16101 16142 16146
= 16130 193
+ 16124 1
+ 15907 5
= 16149 16150
+ 678 1
+ 16018 5
= 16152 16153
all 16154
spec 29 59 1488
spec 16155 1 16156
spec 16151 5 16157
refl 16128
law 16159
subst 16148 16127 16132 16158 16160
subst 16131 16133 16101 16147 16161
addS 60 5
law 16163
subst 16126 16128 16101 16162 16164
= 16121 15061
subst 16166 58 60 1488 13486
subst 16122 16123 16101 16165 16167
mulS 6 1
law 16169
subst 16120 13484 16101 16168 16170
intro 16171
gen 16172
mp 16104 16118 16173
gen 16174
mp 63 16099 16175
intro 16176
* 51 193
= 16178 193
imp 56 16179
all 16180
* 51 0
= 16182 0
ind 56
mul0 51
law 16185
mp 16183 16184 16186
* 51 6
= 16188 1
+ 55 51
+ 342 51
= 16191 1
+ 55 0
s 16193
+ 342 0
s 16195
= 16196 1
s 55
= 343 193
refl 16198
law 16200
subst 16199 55 1 1488 16201
= 16196 193
add0 55
law 16204
refl 16194
law 16206
subst 16203 16193 55 16205 16207
subst 16197 16198 193 16202 16208
addS 55 0
law 16210
subst 16192 16194 193 16209 16211
mulS 51 1
law 16213
subst 16189 16190 193 16212 16214
intro 16215
gen 16216
mp 16181 16187 16217
mp 57 16177 16218
intro 16219
= 8538 1
+ 15855 1
+ 15861 5
= 16223 1
= 16223 13
refl 16222
law 16226
subst 16225 15855 0 15866 16227
subst 16224 2 1 15835 16228
mulS 1 0
law 16230
subst 16221 16222 1 16229 16231
gen 16232
mp 54 16220 16233
intro 16234
* 0 193
= 16236 0
imp 49 16237
all 16238
* 0 0
= 16240 0
ind 49
mul0 0
law 16243
mp 16241 16242 16244
* 0 6
= 16246 1
+ 48 0
+ 16070 0
= 16249 1
add0 48
law 16251
subst 16250 48 0 1488 16252
mulS 0 1
law 16254
subst 16247 16248 0 16253 16255
intro 16256
gen 16257
mp 16239 16245 16258
mp 50 16235 16259
intro 16260
= 113 25
imp 16262 2689
= 128 8
= 127 5
imp 16264 16265
all 16266
spec 40 17 1488
spec 16267 5 16268
spec 16263 1 16269
= 135 1
= 15116 1
spec 14 5 11189
subst 16272 13 8 16273 1488
subst 16271 42 8 16274 15152
mp 36 16270 16275
intro 16276
gen 16277
gen 16278
gen 16279
mp 47 16261 16280
intro 16281
+ 17 193
= 16283 15055
imp 16284 37
imp 38 16285
all 16286
= 11161 11193
imp 16288 104
ind 38
subst 15815 11193 1 11197 1488
subst 2634 11161 1 16291 15074
intro 16292
mp 16289 16290 16293
= 15112 9
inj 25 8
law 16296
+ 112 6
= 16298 1
subst 16299 15055 9 16052 1488
= 1 16298
addS 17 1
law 16302
refl 16283
law 16304
subst 16301 16283 15112 16303 16305
subst 15114 16283 9 16300 16306
mp 16295 16297 16307
mp 36 1488 16308
intro 16309
intro 16310
gen 16311
mp 16287 16294 16312
gen 16313
gen 16314
mp 41 16282 16315
intro 16316
+ 112 18
= 16318 1
+ 2903 5
= 16320 1
+ 5926 1
+ 17 112
+ 16323 1
= 16324 9249
spec 8445 17 8446
spec 16325 1 16326
= 16320 13
spec 6936 5 6937
refl 19
law 16330
subst 16328 18 5926 16329 16331
subst 16321 16322 31 16327 16332
= 1 16320
+ 2903 1
= 16335 9248
spec 9273 5 9274
spec 16336 1 16337
subst 16334 19 20 16338 16331
subst 16319 19 31 16333 16339
gen 16340
gen 16341
gen 16342
mp 35 16317 16343
intro 16344
+ 17 13
+ 135 17
= 1 16347
spec 9273 1 9274
spec 8444 5 16349
refl 26
law 16351
subst 16348 26 16346 16350 16352
= 16318 113
refl 20
law 16355
subst 16354 8 13 8756 16356
subst 16319 16346 26 16353 16357
subst 16321 20 26 16358 16338
gen 16359
gen 16360
gen 16361
mp 30 16345 16362
intro 16363
+ 18 193
+ 17 15055
= 16365 16366
imp 21 16367
all 16368
+ 8 0
+ 5 11193
= 16370 16371
ind 21
+ 18 0
= 16374 1
= 18 25
= 1 11161
refl 11193
law 16378
subst 16377 11193 1 11197 16379
subst 16376 1 11193 16380 3220
add0 8
law 16382
subst 16375 8 16371 16381 16383
mp 16372 16373 16384
+ 2903 6
= 16386 1
s 19
s 16320
= 16389 1
s 20
s 16318
= 16392 1
+ 17 9
+ 112 395
= 16395 113
= 1 15069
subst 16397 15055 9 16052 15085
refl 16394
law 16399
subst 16396 9 15055 16398 16400
= 1 16395
addS 17 8
law 16403
subst 16402 16394 16391 16404 16400
subst 16393 16394 16366 16401 16405
= 16389 193
refl 16388
law 16408
subst 16407 19 20 1488 16409
subst 16390 16391 16366 16406 16410
addS 18 1
law 16412
subst 16387 16388 16366 16411 16413
intro 16414
gen 16415
mp 16369 16385 16416
gen 16417
gen 16418
mp 24 16364 16419
intro 16420
= 15055 11131
imp 14 16422
all 16423
= 11193 2
ind 14
+ 0 5
= 1 16427
refl 2
law 16429
subst 16428 2 1 15835 16430
subst 15813 1 2 16431 11197
mp 16425 16426 16432
= 395 1
s 13
= 1 11134
spec 11 1 1488
spec 10 5 16437
subst 16436 11131 16435 16438 11209
= 395 193
refl 9
law 16441
subst 16440 8 13 1488 16442
subst 16434 16435 11131 16439 16443
subst 15070 9 11131 16444 16052
intro 16445
gen 16446
mp 16424 16433 16447
gen 16448
mp 16 16421 16449
intro 16450
+ 6 193
s 15055
= 16452 16453
imp 10 16454
all 16455
+ 193 0
= 16457 11194
ind 10
+ 6 0
= 16460 1
subst 15006 1 11193 16380 15031
add0 193
law 16463
subst 16461 193 11194 16462 16464
mp 16458 16459 16465
+ 168 6
= 16467 1
s 7
s 11137
= 16470 1
s 9
s 395
= 16473 193
refl 16472
law 16475
subst 16474 9 15055 16398 16476
= 16470 193
refl 16469
law 16479
subst 16478 7 9 1488 16480
subst 16471 16472 16453 16477 16481
addS 6 1
law 16483
subst 16468 16469 16453 16482 16484
intro 16485
gen 16486
mp 16456 16466 16487
gen 16488
mp 12 16451 16489
intro 16490
+ 0 193
= 16492 193
imp 3 16493
all 16494
+ 0 0
= 16496 0
ind 3
add0 0
law 16499
mp 16497 16498 16500
+ 0 6
= 16502 1
s 2
s 16427
= 16505 193
refl 16504
law 16507
subst 16506 2 1 1488 16508
addS 0 1
law 16510
subst 16503 16504 193 16509 16511
intro 16512
gen 16513
mp 16495 16501 16514
mp 4 16491 16515"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 3 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 5 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = (Nat.succ n0)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = (Nat.succ n0))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1))))))))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1))))) :=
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
