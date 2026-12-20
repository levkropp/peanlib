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
+ 40 2
= 142 113
imp 143 8
all 144
imp 145 8
+ 118 39
= 12 147
imp 148 8
all 149
imp 150 8
imp 151 8
imp 146 152
imp 153 8
imp 154 8
imp 108 155
imp 156 8
imp 157 8
imp 38 158
imp 159 8
imp 160 8
imp 21 161
imp 162 8
imp 163 8
all 164
imp 165 8
imp 166 8
all 167
imp 168 8
= 4 2
imp 169 170
imp 141 171
all 172
all 173
all 174"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 8 6
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
+ 114 17
+ 120 1
+ 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
* 114 17
+ 133 1
* 99 5
= 134 135
imp 136 76
all 137
imp 138 76
imp 95 139
imp 119 140
all 141
all 142
all 143
all 144
s 17
+ 146 1
= 147 6
imp 148 76
all 149
imp 150 76
imp 95 151
all 152
all 153
= 7 5
imp 155 76
all 156
imp 157 76
imp 158 76
all 159
= 1 0
imp 161 76
s 1
= 5 163
imp 164 76
all 165
imp 166 76
imp 162 167
all 168
imp 95 76
= 8 17
imp 171 76
all 172
imp 173 76
imp 170 174
all 175
all 176
imp 91 76
= 147 5
imp 179 76
all 180
imp 181 76
imp 178 182
imp 95 183
all 184
all 185
imp 174 91
imp 95 187
all 188
all 189
= 7 17
imp 191 76
all 192
imp 193 76
imp 170 194
all 195
all 196
s 114
+ 198 1
v n5
s 200
= 199 201
imp 202 76
all 203
imp 204 76
* 198 5
+ 206 99
= 207 200
* 198 1
+ 209 17
= 210 200
imp 211 174
imp 208 212
imp 205 213
all 214
all 215
all 216
all 217
all 218
all 219
s 99
= 147 221
imp 222 76
all 223
imp 224 76
* 221 1
+ 226 17
= 227 114
imp 228 76
all 229
imp 230 76
imp 231 76
imp 225 232
imp 233 76
= 7 221
imp 235 76
all 236
imp 237 76
+ 226 5
= 239 114
imp 240 76
all 241
imp 242 76
imp 243 76
imp 238 244
imp 245 76
imp 246 91
imp 234 247
all 248
all 249
all 250
all 251
* 146 99
s 253
= 7 254
imp 255 76
all 256
imp 257 76
* 1 254
+ 259 5
= 114 260
imp 261 76
all 262
imp 263 76
imp 264 76
imp 258 265
imp 266 76
* 254 1
+ 268 5
= 269 114
imp 270 76
all 271
imp 272 76
imp 273 76
imp 258 274
imp 275 76
imp 267 276
all 277
all 278
all 279
all 280
* 221 114
s 282
= 147 283
imp 284 76
all 285
imp 286 76
* 1 283
+ 288 17
= 200 289
imp 290 76
all 291
imp 292 76
imp 293 76
imp 287 294
imp 295 76
= 7 283
imp 297 76
all 298
imp 299 76
+ 288 5
= 200 301
imp 302 76
all 303
imp 304 76
imp 305 76
imp 300 306
imp 307 76
imp 308 91
imp 296 309
all 310
all 311
all 312
all 313
all 314
s 0
+ 316 1
* 316 5
s 318
= 317 319
imp 320 76
all 321
imp 322 76
* 1 319
+ 324 0
= 17 325
imp 326 76
all 327
imp 328 76
imp 329 76
imp 323 330
imp 331 76
s 316
+ 333 1
* 333 5
s 335
= 334 336
imp 337 76
all 338
imp 339 76
* 1 336
+ 341 316
= 17 342
imp 343 76
all 344
imp 345 76
imp 346 76
imp 340 347
imp 348 76
s 221
+ 350 1
= 351 0
imp 352 76
all 353
imp 354 76
* 350 114
s 356
= 7 357
imp 358 76
all 359
imp 360 76
* 1 357
+ 362 5
= 200 363
imp 364 76
all 365
imp 366 76
imp 367 76
imp 361 368
imp 369 76
s 18
+ 371 1
s 350
* 373 114
s 374
= 372 375
imp 376 76
all 377
imp 378 76
* 1 375
+ 380 18
= 200 381
imp 382 76
all 383
imp 384 76
imp 385 76
imp 379 386
imp 387 76
imp 370 388
imp 296 389
imp 355 390
all 391
all 392
all 393
+ 221 1
= 395 319
imp 396 76
all 397
imp 398 76
+ 324 99
= 17 400
imp 401 76
all 402
imp 403 76
imp 404 76
imp 399 405
imp 406 76
imp 407 76
imp 394 408
imp 409 76
imp 410 76
imp 349 411
imp 412 76
imp 413 76
imp 332 414
imp 415 76
imp 416 76
all 417
imp 418 76
imp 419 76
all 420
imp 421 76
imp 422 161
all 423
= 351 316
imp 425 76
all 426
imp 427 76
imp 428 390
all 429
all 430
all 431
= 395 336
imp 433 76
all 434
imp 435 76
+ 341 99
= 17 437
imp 438 76
all 439
imp 440 76
imp 441 76
imp 436 442
imp 443 76
imp 444 76
imp 432 445
imp 446 76
imp 447 76
imp 349 448
imp 449 76
imp 450 76
imp 332 451
imp 452 76
imp 453 76
all 454
imp 455 76
imp 456 76
all 457
imp 458 76
= 1 316
imp 459 460
all 461
= 317 6
imp 463 76
all 464
imp 465 76
all 466
= 239 17
imp 468 76
all 469
imp 470 76
imp 471 76
imp 238 472
imp 473 76
imp 474 76
all 475
imp 476 76
all 477
all 478
imp 276 267
all 480
all 481
all 482
all 483
imp 267 76
all 485
imp 486 76
all 487
all 488
all 489
v n7
s 491
s 492
= 351 493
imp 494 76
all 495
imp 496 76
imp 497 390
all 498
all 499
all 500
s 198
s 502
* 503 5
s 504
= 395 505
imp 506 76
all 507
imp 508 76
* 1 505
+ 510 99
= 17 511
imp 512 76
all 513
imp 514 76
imp 515 76
imp 509 516
imp 517 76
imp 518 76
imp 501 519
imp 520 76
imp 521 76
imp 349 522
imp 523 76
imp 524 76
imp 332 525
imp 526 76
imp 527 76
all 528
imp 529 76
imp 530 76
all 531
imp 532 76
v n9
= 351 534
imp 535 76
all 536
imp 537 76
imp 538 390
all 539
all 540
all 541
v n6
s 543
* 544 5
s 545
= 199 546
imp 547 76
all 548
imp 549 76
* 1 546
+ 551 114
= 17 552
imp 553 76
all 554
imp 555 76
imp 556 76
imp 550 557
imp 558 76
imp 559 76
imp 542 560
imp 561 76
imp 562 76
imp 349 563
imp 564 76
imp 565 76
imp 332 566
imp 567 76
imp 568 76
all 569
imp 570 76
imp 571 76
all 572
imp 573 76
s 534
= 351 575
imp 576 76
all 577
imp 578 76
imp 579 390
all 580
all 581
all 582
s 544
* 584 5
s 585
= 395 586
imp 587 76
all 588
imp 589 76
* 1 586
+ 591 99
= 17 592
imp 593 76
all 594
imp 595 76
imp 596 76
imp 590 597
imp 598 76
imp 599 76
imp 583 600
imp 601 76
imp 602 76
imp 349 603
imp 604 76
imp 605 76
imp 332 606
imp 607 76
imp 608 76
all 609
imp 610 76
imp 611 76
all 612
imp 613 76
= 17 8
imp 615 76
imp 614 616
imp 617 76
imp 618 76
imp 574 619
imp 620 76
imp 621 76
all 622
imp 623 76
imp 624 76
all 625
imp 626 76
imp 533 627
all 628
all 629
v n8
= 351 631
imp 632 76
all 633
imp 634 76
imp 635 390
all 636
all 637
all 638
* 201 5
s 640
= 199 641
imp 642 76
all 643
imp 644 76
* 1 641
+ 646 114
= 17 647
imp 648 76
all 649
imp 650 76
imp 651 76
imp 645 652
imp 653 76
imp 654 76
imp 639 655
imp 656 76
imp 657 76
imp 349 658
imp 659 76
imp 660 76
imp 332 661
imp 662 76
imp 663 76
all 664
imp 665 76
imp 666 76
all 667
imp 668 76
= 395 641
imp 670 76
all 671
imp 672 76
+ 646 99
= 17 674
imp 675 76
all 676
imp 677 76
imp 678 76
imp 673 679
imp 680 76
imp 681 76
imp 639 682
imp 683 76
imp 684 76
imp 349 685
imp 686 76
imp 687 76
imp 332 688
imp 689 76
imp 690 76
all 691
imp 692 76
imp 693 76
all 694
imp 695 76
imp 696 91
imp 669 697
all 698
all 699
s 631
= 351 701
imp 702 76
all 703
imp 704 76
imp 705 390
all 706
all 707
all 708
s 201
* 710 5
s 711
= 199 712
imp 713 76
all 714
imp 715 76
* 1 712
+ 717 114
= 17 718
imp 719 76
all 720
imp 721 76
imp 722 76
imp 716 723
imp 724 76
imp 725 76
imp 709 726
imp 727 76
imp 728 76
imp 349 729
imp 730 76
imp 731 76
imp 332 732
imp 733 76
imp 734 76
all 735
imp 736 76
imp 737 76
all 738
imp 739 76
= 395 712
imp 741 76
all 742
imp 743 76
+ 717 99
= 17 745
imp 746 76
all 747
imp 748 76
imp 749 76
imp 744 750
imp 751 76
imp 752 76
imp 709 753
imp 754 76
imp 755 76
imp 349 756
imp 757 76
imp 758 76
imp 332 759
imp 760 76
imp 761 76
all 762
imp 763 76
imp 764 76
all 765
imp 766 76
imp 767 91
imp 740 768
all 769
all 770
imp 771 76
imp 700 772
imp 773 76
all 774
hyp
spec 774 1 776
mp 700 776 776
intro 778
intro 779
mp 773 777 780
intro 781
dne 782
gen 783
intro 784
s 701
= 351 786
imp 787 76
all 788
imp 789 76
imp 790 390
all 791
all 792
all 793
s 710
* 795 5
s 796
= 199 797
imp 798 76
all 799
imp 800 76
* 1 797
+ 802 114
= 17 803
imp 804 76
all 805
imp 806 76
imp 807 76
imp 801 808
imp 809 76
imp 810 76
imp 794 811
imp 812 76
imp 813 76
imp 349 814
imp 815 76
imp 816 76
imp 332 817
imp 818 76
imp 819 76
all 820
imp 821 76
imp 822 76
all 823
imp 824 76
= 395 797
imp 826 76
all 827
imp 828 76
+ 802 99
= 17 830
imp 831 76
all 832
imp 833 76
imp 834 76
imp 829 835
imp 836 76
imp 837 76
imp 794 838
imp 839 76
imp 840 76
imp 349 841
imp 842 76
imp 843 76
imp 332 844
imp 845 76
imp 846 76
all 847
imp 848 76
imp 849 76
all 850
imp 851 76
imp 852 91
imp 825 853
all 854
all 855
imp 856 76
imp 771 857
imp 858 76
imp 774 859
all 860
= 199 319
imp 862 76
all 863
imp 864 76
+ 324 114
= 17 866
imp 867 76
all 868
imp 869 76
imp 870 76
imp 865 871
imp 872 76
imp 873 76
imp 394 874
imp 875 76
imp 876 76
imp 349 877
imp 878 76
imp 879 76
imp 332 880
imp 881 76
imp 882 76
all 883
imp 884 76
imp 885 76
all 886
imp 887 76
imp 422 91
imp 888 889
all 890
all 891
= 199 336
imp 893 76
all 894
imp 895 76
+ 341 114
= 17 897
imp 898 76
all 899
imp 900 76
imp 901 76
imp 896 902
imp 903 76
imp 904 76
imp 432 905
imp 906 76
imp 907 76
imp 349 908
imp 909 76
imp 910 76
imp 332 911
imp 912 76
imp 913 76
all 914
imp 915 76
imp 916 76
all 917
imp 918 76
imp 459 91
imp 919 920
all 921
all 922
imp 923 76
imp 892 924
imp 925 76
ind 774
= 17 1
= 1 5
spec 423 1 776
mp 422 930 776
refl 1
law 932
subst 929 1 0 931 933
spec 423 5 776
mp 888 935 776
subst 928 0 1 934 936
intro 937
intro 938
gen 939
gen 940
mp 892 776 941
spec 461 1 776
mp 459 943 776
subst 929 1 316 944 933
spec 461 5 776
mp 919 946 776
subst 928 316 1 945 947
intro 948
intro 949
gen 950
gen 951
mp 923 942 952
intro 953
mp 926 927 954
mp 771 776 776
intro 956
intro 957
mp 773 776 958
intro 959
dne 960
mp 771 776 961
v n10
= 351 963
imp 964 76
all 965
imp 966 76
imp 967 390
all 968
all 969
all 970
* 492 5
s 972
= 199 973
imp 974 76
all 975
imp 976 76
* 1 973
+ 978 114
= 17 979
imp 980 76
all 981
imp 982 76
imp 983 76
imp 977 984
imp 985 76
imp 986 76
imp 971 987
imp 988 76
imp 989 76
imp 349 990
imp 991 76
imp 992 76
imp 332 993
imp 994 76
imp 995 76
all 996
imp 997 76
imp 998 76
all 999
imp 1000 76
s 963
= 351 1002
imp 1003 76
all 1004
imp 1005 76
imp 1006 390
all 1007
all 1008
all 1009
* 493 5
s 1011
= 395 1012
imp 1013 76
all 1014
imp 1015 76
* 1 1012
+ 1017 99
= 17 1018
imp 1019 76
all 1020
imp 1021 76
imp 1022 76
imp 1016 1023
imp 1024 76
imp 1025 76
imp 1010 1026
imp 1027 76
imp 1028 76
imp 349 1029
imp 1030 76
imp 1031 76
imp 332 1032
imp 1033 76
imp 1034 76
all 1035
imp 1036 76
imp 1037 76
all 1038
imp 1039 76
= 99 8
imp 1041 76
imp 1040 1042
imp 1043 76
imp 1044 76
imp 1001 1045
imp 1046 76
imp 1047 76
all 1048
imp 1049 76
imp 1050 76
all 1051
s 575
= 351 1053
imp 1054 76
all 1055
imp 1056 76
imp 1057 390
all 1058
all 1059
all 1060
s 584
* 1062 5
s 1063
= 395 1064
imp 1065 76
all 1066
imp 1067 76
* 1 1064
+ 1069 99
= 17 1070
imp 1071 76
all 1072
imp 1073 76
imp 1074 76
imp 1068 1075
imp 1076 76
imp 1077 76
imp 1061 1078
imp 1079 76
imp 1080 76
imp 349 1081
imp 1082 76
imp 1083 76
imp 332 1084
imp 1085 76
imp 1086 76
all 1087
imp 1088 76
imp 1089 76
all 1090
imp 1091 76
v n11
= 351 1093
imp 1094 76
all 1095
imp 1096 76
imp 1097 390
all 1098
all 1099
all 1100
* 701 5
s 1102
= 199 1103
imp 1104 76
all 1105
imp 1106 76
* 1 1103
+ 1108 114
= 17 1109
imp 1110 76
all 1111
imp 1112 76
imp 1113 76
imp 1107 1114
imp 1115 76
imp 1116 76
imp 1101 1117
imp 1118 76
imp 1119 76
imp 349 1120
imp 1121 76
imp 1122 76
imp 332 1123
imp 1124 76
imp 1125 76
all 1126
imp 1127 76
imp 1128 76
all 1129
imp 1130 76
s 1093
= 351 1132
imp 1133 76
all 1134
imp 1135 76
imp 1136 390
all 1137
all 1138
all 1139
* 786 5
s 1141
= 395 1142
imp 1143 76
all 1144
imp 1145 76
* 1 1142
+ 1147 99
= 17 1148
imp 1149 76
all 1150
imp 1151 76
imp 1152 76
imp 1146 1153
imp 1154 76
imp 1155 76
imp 1140 1156
imp 1157 76
imp 1158 76
imp 349 1159
imp 1160 76
imp 1161 76
imp 332 1162
imp 1163 76
imp 1164 76
all 1165
imp 1166 76
imp 1167 76
all 1168
imp 1169 76
imp 1170 616
imp 1171 76
imp 1172 76
imp 1131 1173
imp 1174 76
imp 1175 76
all 1176
imp 1177 76
imp 1178 76
all 1179
imp 1180 76
imp 1092 1181
spec 629 17 776
spec 1182 5 1183
mp 825 1184 776
= 99 17
v n12
= 351 1187
imp 1188 76
all 1189
imp 1190 76
imp 1191 390
all 1192
all 1193
all 1194
* 575 5
s 1196
= 199 1197
imp 1198 76
all 1199
imp 1200 76
* 1 1197
+ 1202 114
= 17 1203
imp 1204 76
all 1205
imp 1206 76
imp 1207 76
imp 1201 1208
imp 1209 76
imp 1210 76
imp 1195 1211
imp 1212 76
imp 1213 76
imp 349 1214
imp 1215 76
imp 1216 76
imp 332 1217
imp 1218 76
imp 1219 76
all 1220
imp 1221 76
imp 1222 76
all 1223
imp 1224 76
s 1187
= 351 1226
imp 1227 76
all 1228
imp 1229 76
imp 1230 390
all 1231
all 1232
all 1233
* 1053 5
s 1235
= 395 1236
imp 1237 76
all 1238
imp 1239 76
* 1 1236
+ 1241 99
= 17 1242
imp 1243 76
all 1244
imp 1245 76
imp 1246 76
imp 1240 1247
imp 1248 76
imp 1249 76
imp 1234 1250
imp 1251 76
imp 1252 76
imp 349 1253
imp 1254 76
imp 1255 76
imp 332 1256
imp 1257 76
imp 1258 76
all 1259
imp 1260 76
imp 1261 76
all 1262
imp 1263 76
= 114 8
imp 1265 76
imp 1264 1266
imp 1267 76
imp 1268 76
imp 1225 1269
imp 1270 76
imp 1271 76
all 1272
imp 1273 76
imp 1274 76
all 1275
s 1002
= 351 1277
imp 1278 76
all 1279
imp 1280 76
imp 1281 390
all 1282
all 1283
all 1284
+ 201 1
s 493
* 1287 5
s 1288
= 1286 1289
imp 1290 76
all 1291
imp 1292 76
* 1 1289
+ 1294 200
= 17 1295
imp 1296 76
all 1297
imp 1298 76
imp 1299 76
imp 1293 1300
imp 1301 76
imp 1302 76
imp 1285 1303
imp 1304 76
imp 1305 76
imp 349 1306
imp 1307 76
imp 1308 76
imp 332 1309
imp 1310 76
imp 1311 76
all 1312
imp 1313 76
imp 1314 76
all 1315
imp 1316 76
s 1132
= 351 1318
imp 1319 76
all 1320
imp 1321 76
imp 1322 390
all 1323
all 1324
all 1325
s 786
* 1327 5
s 1328
= 395 1329
imp 1330 76
all 1331
imp 1332 76
* 1 1329
+ 1334 99
= 17 1335
imp 1336 76
all 1337
imp 1338 76
imp 1339 76
imp 1333 1340
imp 1341 76
imp 1342 76
imp 1326 1343
imp 1344 76
imp 1345 76
imp 349 1346
imp 1347 76
imp 1348 76
imp 332 1349
imp 1350 76
imp 1351 76
all 1352
imp 1353 76
imp 1354 76
all 1355
imp 1356 76
v n13
= 351 1358
imp 1359 76
all 1360
imp 1361 76
imp 1362 390
all 1363
all 1364
all 1365
* 1002 5
s 1367
= 199 1368
imp 1369 76
all 1370
imp 1371 76
* 1 1368
+ 1373 114
= 17 1374
imp 1375 76
all 1376
imp 1377 76
imp 1378 76
imp 1372 1379
imp 1380 76
imp 1381 76
imp 1366 1382
imp 1383 76
imp 1384 76
imp 349 1385
imp 1386 76
imp 1387 76
imp 332 1388
imp 1389 76
imp 1390 76
all 1391
imp 1392 76
imp 1393 76
all 1394
imp 1395 76
s 1358
= 351 1397
imp 1398 76
all 1399
imp 1400 76
imp 1401 390
all 1402
all 1403
all 1404
* 1277 5
s 1406
= 395 1407
imp 1408 76
all 1409
imp 1410 76
* 1 1407
+ 1412 99
= 17 1413
imp 1414 76
all 1415
imp 1416 76
imp 1417 76
imp 1411 1418
imp 1419 76
imp 1420 76
imp 1405 1421
imp 1422 76
imp 1423 76
imp 349 1424
imp 1425 76
imp 1426 76
imp 332 1427
imp 1428 76
imp 1429 76
all 1430
imp 1431 76
imp 1432 76
all 1433
imp 1434 76
imp 1435 616
imp 1436 76
imp 1437 76
imp 1396 1438
imp 1439 76
imp 1440 76
all 1441
imp 1442 76
imp 1443 76
all 1444
imp 1445 76
imp 1357 1446
spec 629 114 776
spec 1447 17 1448
mp 1317 1449 776
= 114 99
= 200 114
= 543 1
+ 99 17
+ 114 99
= 1455 1
= 1 200
refl 114
law 1458
subst 1457 114 8 776 1459
+ 1 99
= 1461 18
= 1 114
+ 544 1
= 1464 1197
imp 1465 76
all 1466
imp 1467 76
+ 1202 543
= 17 1469
imp 1470 76
all 1471
imp 1472 76
imp 1473 76
imp 1468 1474
imp 1475 76
imp 1476 76
imp 1195 1477
imp 1478 76
imp 1479 76
imp 349 1480
imp 1481 76
imp 1482 76
imp 332 1483
imp 1484 76
imp 1485 76
all 1486
imp 1487 76
imp 1488 76
all 1489
imp 1490 76
+ 492 1
= 1492 1368
imp 1493 76
all 1494
imp 1495 76
+ 1373 491
= 17 1497
imp 1498 76
all 1499
imp 1500 76
imp 1501 76
imp 1496 1502
imp 1503 76
imp 1504 76
imp 1366 1505
imp 1506 76
imp 1507 76
imp 349 1508
imp 1509 76
imp 1510 76
imp 332 1511
imp 1512 76
imp 1513 76
all 1514
imp 1515 76
imp 1516 76
all 1517
imp 1518 76
= 395 1368
imp 1520 76
all 1521
imp 1522 76
+ 1373 99
= 17 1524
imp 1525 76
all 1526
imp 1527 76
imp 1528 76
imp 1523 1529
imp 1530 76
imp 1531 76
imp 1366 1532
imp 1533 76
imp 1534 76
imp 349 1535
imp 1536 76
imp 1537 76
imp 332 1538
imp 1539 76
imp 1540 76
all 1541
imp 1542 76
imp 1543 76
all 1544
imp 1545 76
= 114 1
imp 1546 1547
imp 1519 1548
v n14
= 351 1550
imp 1551 76
all 1552
imp 1553 76
imp 1554 390
all 1555
all 1556
all 1557
* 1132 5
s 1559
= 199 1560
imp 1561 76
all 1562
imp 1563 76
* 1 1560
+ 1565 114
= 17 1566
imp 1567 76
all 1568
imp 1569 76
imp 1570 76
imp 1564 1571
imp 1572 76
imp 1573 76
imp 1558 1574
imp 1575 76
imp 1576 76
imp 349 1577
imp 1578 76
imp 1579 76
imp 332 1580
imp 1581 76
imp 1582 76
all 1583
imp 1584 76
imp 1585 76
all 1586
imp 1587 76
= 395 1560
imp 1589 76
all 1590
imp 1591 76
+ 1565 99
= 17 1593
imp 1594 76
all 1595
imp 1596 76
imp 1597 76
imp 1592 1598
imp 1599 76
imp 1600 76
imp 1558 1601
imp 1602 76
imp 1603 76
imp 349 1604
imp 1605 76
imp 1606 76
imp 332 1607
imp 1608 76
imp 1609 76
all 1610
imp 1611 76
imp 1612 76
all 1613
imp 1614 76
imp 1615 91
imp 1588 1616
all 1617
all 1618
s 1550
= 351 1620
imp 1621 76
all 1622
imp 1623 76
imp 1624 390
all 1625
all 1626
all 1627
* 1318 5
s 1629
= 199 1630
imp 1631 76
all 1632
imp 1633 76
* 1 1630
+ 1635 114
= 17 1636
imp 1637 76
all 1638
imp 1639 76
imp 1640 76
imp 1634 1641
imp 1642 76
imp 1643 76
imp 1628 1644
imp 1645 76
imp 1646 76
imp 349 1647
imp 1648 76
imp 1649 76
imp 332 1650
imp 1651 76
imp 1652 76
all 1653
imp 1654 76
imp 1655 76
all 1656
imp 1657 76
= 395 1630
imp 1659 76
all 1660
imp 1661 76
+ 1635 99
= 17 1663
imp 1664 76
all 1665
imp 1666 76
imp 1667 76
imp 1662 1668
imp 1669 76
imp 1670 76
imp 1628 1671
imp 1672 76
imp 1673 76
imp 349 1674
imp 1675 76
imp 1676 76
imp 332 1677
imp 1678 76
imp 1679 76
all 1680
imp 1681 76
imp 1682 76
all 1683
imp 1684 76
imp 1685 91
imp 1658 1686
all 1687
all 1688
imp 1689 76
imp 1619 1690
mp 1619 776 776
intro 1692
intro 1693
mp 1691 776 1694
intro 1695
dne 1696
spec 1618 99 1697
spec 1549 5 1698
mp 1491 1699 776
mp 1225 1700 776
refl 99
law 1702
subst 1463 99 5 1701 1703
= 25 18
= 1 99
= 1286 1236
imp 1707 76
all 1708
imp 1709 76
+ 1241 200
= 17 1711
imp 1712 76
all 1713
imp 1714 76
imp 1715 76
imp 1710 1716
imp 1717 76
imp 1718 76
imp 1234 1719
imp 1720 76
imp 1721 76
imp 349 1722
imp 1723 76
imp 1724 76
imp 332 1725
imp 1726 76
imp 1727 76
all 1728
imp 1729 76
imp 1730 76
all 1731
imp 1732 76
= 1464 1407
imp 1734 76
all 1735
imp 1736 76
+ 1412 543
= 17 1738
imp 1739 76
all 1740
imp 1741 76
imp 1742 76
imp 1737 1743
imp 1744 76
imp 1745 76
imp 1405 1746
imp 1747 76
imp 1748 76
imp 349 1749
imp 1750 76
imp 1751 76
imp 332 1752
imp 1753 76
imp 1754 76
all 1755
imp 1756 76
imp 1757 76
all 1758
imp 1759 76
= 99 1
imp 1435 1761
imp 1760 1762
mp 1689 776 776
intro 1764
intro 1765
mp 1691 776 1766
intro 1767
dne 1768
spec 1688 17 1769
spec 1763 1 1770
mp 1733 1771 776
mp 1264 1772 776
refl 17
law 1774
subst 1706 17 1 1773 1775
refl 8
law 1777
subst 1705 1 17 1776 1778
subst 1462 5 99 1704 1779
subst 1456 8 114 1460 1780
subst 1453 1454 114 1781 776
intro 1782
mp 1265 776 776
intro 1784
intro 1785
mp 1267 776 1786
intro 1787
dne 1788
mp 1265 1783 1789
intro 1790
mp 1264 776 776
intro 1792
intro 1793
mp 1267 776 1794
intro 1795
dne 1796
mp 1264 1791 1797
intro 1798
mp 1268 776 776
intro 1800
intro 1801
mp 1270 776 1802
intro 1803
dne 1804
mp 1268 1799 1805
intro 1806
mp 1225 776 776
intro 1808
intro 1809
mp 1270 776 1810
intro 1811
dne 1812
mp 1225 1807 1813
intro 1814
mp 1271 1815 776
mp 1452 776 1816
intro 1817
gen 1818
mp 1273 776 1819
intro 1820
dne 1821
mp 1451 776 1822
intro 1823
gen 1824
mp 1276 1450 1825
intro 1826
dne 1827
intro 1828
mp 1041 776 776
intro 1830
intro 1831
mp 1043 776 1832
intro 1833
dne 1834
mp 1041 1829 1835
intro 1836
mp 1040 776 776
intro 1838
intro 1839
mp 1043 776 1840
intro 1841
dne 1842
mp 1040 1837 1843
intro 1844
mp 1044 776 776
intro 1846
intro 1847
mp 1046 776 1848
intro 1849
dne 1850
mp 1044 1845 1851
intro 1852
mp 1001 776 776
intro 1854
intro 1855
mp 1046 776 1856
intro 1857
dne 1858
mp 1001 1853 1859
intro 1860
mp 1047 1861 776
mp 1186 776 1862
intro 1863
gen 1864
mp 1049 776 1865
intro 1866
dne 1867
mp 37 776 1868
intro 1869
gen 1870
mp 1052 1185 1871
intro 1872
dne 1873
intro 1874
intro 1875
gen 1876
gen 1877
mp 856 962 1878
intro 1879
intro 1880
gen 1881
mp 861 955 1882
mp 775 785 1883
intro 1884
imp 1052 76
imp 1170 1266
imp 1887 76
imp 1888 76
imp 1131 1889
imp 1890 76
imp 1891 76
all 1892
imp 1893 76
imp 1894 76
all 1895
imp 1896 76
* 201 17
s 1898
= 7 1899
imp 1900 76
all 1901
imp 1902 76
* 1 1899
+ 1904 5
= 99 1905
imp 1906 76
all 1907
imp 1908 76
imp 1909 76
imp 1903 1910
imp 1911 76
imp 1912 76
all 1913
= 200 260
imp 1915 76
all 1916
imp 1917 76
imp 1918 76
imp 258 1919
imp 1920 76
imp 1921 76
all 1922
imp 1923 76
all 1924
spec 489 5 776
spec 1925 1 1926
spec 487 99 1927
= 200 8
imp 1929 76
imp 1264 1930
imp 1931 76
imp 1932 76
imp 1225 1933
imp 1934 76
imp 1935 76
all 1936
imp 1937 76
imp 1938 76
all 1939
imp 1940 76
* 584 99
s 1942
= 7 1943
imp 1944 76
all 1945
imp 1946 76
* 1 1943
+ 1948 5
= 114 1949
imp 1950 76
all 1951
imp 1952 76
imp 1953 76
imp 1947 1954
imp 1955 76
imp 1956 76
all 1957
* 146 114
s 1959
= 7 1960
imp 1961 76
all 1962
imp 1963 76
* 1 1960
+ 1965 5
= 200 1966
imp 1967 76
all 1968
imp 1969 76
imp 1970 76
imp 1964 1971
imp 1972 76
imp 1973 76
all 1974
imp 1975 76
= 543 260
imp 1977 76
all 1978
imp 1979 76
imp 1980 76
imp 258 1981
imp 1982 76
imp 1983 76
all 1984
imp 1985 76
all 1986
spec 489 17 776
spec 1987 5 1988
spec 1976 198 1989
= 543 8
imp 1991 76
imp 1435 1992
imp 1993 76
imp 1994 76
imp 1396 1995
imp 1996 76
imp 1997 76
all 1998
imp 1999 76
imp 2000 76
all 2001
imp 2002 76
= 1286 1197
imp 2004 76
all 2005
imp 2006 76
+ 1202 200
= 17 2008
imp 2009 76
all 2010
imp 2011 76
imp 2012 76
imp 2007 2013
imp 2014 76
imp 2015 76
imp 1195 2016
imp 2017 76
imp 2018 76
imp 349 2019
imp 2020 76
imp 2021 76
imp 332 2022
imp 2023 76
imp 2024 76
all 2025
imp 2026 76
imp 2027 76
all 2028
imp 2029 76
= 200 25
imp 2031 76
imp 1264 2032
imp 2033 76
imp 2034 76
imp 2030 2035
imp 2036 76
imp 2037 76
all 2038
imp 2039 76
spec 2001 5 776
spec 2038 1 776
= 200 325
imp 2043 76
all 2044
imp 2045 76
imp 2046 76
imp 323 2047
imp 2048 76
= 200 342
imp 2050 76
all 2051
imp 2052 76
imp 2053 76
imp 340 2054
imp 2055 76
= 631 289
imp 2057 76
all 2058
imp 2059 76
imp 2060 76
imp 287 2061
imp 2062 76
= 631 363
imp 2064 76
all 2065
imp 2066 76
imp 2067 76
imp 361 2068
imp 2069 76
= 631 381
imp 2071 76
all 2072
imp 2073 76
imp 2074 76
imp 379 2075
imp 2076 76
imp 2070 2077
imp 2063 2078
imp 967 2079
all 2080
all 2081
all 2082
= 395 973
imp 2084 76
all 2085
imp 2086 76
+ 978 99
= 200 2088
imp 2089 76
all 2090
imp 2091 76
imp 2092 76
imp 2087 2093
imp 2094 76
imp 2095 76
imp 2083 2096
imp 2097 76
imp 2098 76
imp 2056 2099
imp 2100 76
imp 2101 76
imp 2049 2102
imp 2103 76
imp 2104 76
all 2105
imp 2106 76
spec 1129 99 776
* 316 99
s 2109
= 317 2110
imp 2111 76
all 2112
imp 2113 76
* 1 2110
+ 2115 0
= 114 2116
imp 2117 76
all 2118
imp 2119 76
imp 2120 76
imp 2114 2121
imp 2122 76
* 333 99
s 2124
= 334 2125
imp 2126 76
all 2127
imp 2128 76
* 1 2125
+ 2130 316
= 114 2131
imp 2132 76
all 2133
imp 2134 76
imp 2135 76
imp 2129 2136
imp 2137 76
* 221 543
s 2139
= 147 2140
imp 2141 76
all 2142
imp 2143 76
* 1 2140
+ 2145 17
= 491 2146
imp 2147 76
all 2148
imp 2149 76
imp 2150 76
imp 2144 2151
imp 2152 76
* 350 543
s 2154
= 7 2155
imp 2156 76
all 2157
imp 2158 76
* 1 2155
+ 2160 5
= 491 2161
imp 2162 76
all 2163
imp 2164 76
imp 2165 76
imp 2159 2166
imp 2167 76
* 373 543
s 2169
= 372 2170
imp 2171 76
all 2172
imp 2173 76
* 1 2170
+ 2175 18
= 491 2176
imp 2177 76
all 2178
imp 2179 76
imp 2180 76
imp 2174 2181
imp 2182 76
imp 2168 2183
imp 2153 2184
imp 538 2185
all 2186
all 2187
all 2188
* 544 99
s 2190
= 147 2191
imp 2192 76
all 2193
imp 2194 76
* 1 2191
+ 2196 17
= 114 2197
imp 2198 76
all 2199
imp 2200 76
imp 2201 76
imp 2195 2202
imp 2203 76
imp 2204 76
imp 2189 2205
imp 2206 76
imp 2207 76
imp 2138 2208
imp 2209 76
imp 2210 76
imp 2123 2211
imp 2212 76
spec 2105 17 776
mp 2123 776 776
mp 2138 776 776
+ 502 1
= 2217 1277
imp 2218 76
all 2219
imp 2220 76
* 198 491
s 2222
= 395 2223
imp 2224 76
all 2225
imp 2226 76
* 1 2223
+ 2228 99
= 631 2229
imp 2230 76
all 2231
imp 2232 76
imp 2233 76
imp 2227 2234
imp 2235 76
* 502 491
s 2237
= 7 2238
imp 2239 76
all 2240
imp 2241 76
* 1 2238
+ 2243 5
= 631 2244
imp 2245 76
all 2246
imp 2247 76
imp 2248 76
imp 2242 2249
imp 2250 76
s 122
+ 2252 1
* 503 491
s 2254
= 2253 2255
imp 2256 76
all 2257
imp 2258 76
* 1 2255
+ 2260 122
= 631 2261
imp 2262 76
all 2263
imp 2264 76
imp 2265 76
imp 2259 2266
imp 2267 76
imp 2251 2268
imp 2236 2269
imp 2221 2270
+ 710 1
= 2272 1318
imp 2273 76
all 2274
imp 2275 76
* 201 631
s 2277
= 147 2278
imp 2279 76
all 2280
imp 2281 76
* 1 2278
+ 2283 17
= 534 2284
imp 2285 76
all 2286
imp 2287 76
imp 2288 76
imp 2282 2289
imp 2290 76
* 710 631
s 2292
= 7 2293
imp 2294 76
all 2295
imp 2296 76
* 1 2293
+ 2298 5
= 534 2299
imp 2300 76
all 2301
imp 2302 76
imp 2303 76
imp 2297 2304
imp 2305 76
* 795 631
s 2307
= 372 2308
imp 2309 76
all 2310
imp 2311 76
* 1 2308
+ 2313 18
= 534 2314
imp 2315 76
all 2316
imp 2317 76
imp 2318 76
imp 2312 2319
imp 2320 76
imp 2306 2321
imp 2291 2322
imp 2276 2323
all 2324
s 1226
= 351 2326
imp 2327 76
all 2328
imp 2329 76
* 221 534
s 2331
= 147 2332
imp 2333 76
all 2334
imp 2335 76
* 1 2332
+ 2337 17
= 963 2338
imp 2339 76
all 2340
imp 2341 76
imp 2342 76
imp 2336 2343
imp 2344 76
* 350 534
s 2346
= 7 2347
imp 2348 76
all 2349
imp 2350 76
* 1 2347
+ 2352 5
= 963 2353
imp 2354 76
all 2355
imp 2356 76
imp 2357 76
imp 2351 2358
imp 2359 76
* 373 534
s 2361
= 372 2362
imp 2363 76
all 2364
imp 2365 76
* 1 2362
+ 2367 18
= 963 2368
imp 2369 76
all 2370
imp 2371 76
imp 2372 76
imp 2366 2373
imp 2374 76
imp 2360 2375
imp 2345 2376
imp 2330 2377
all 2378
all 2379
spec 2380 17 776
spec 2325 5 2381
spec 2271 1 2382
+ 534 1
= 2384 1053
imp 2385 76
all 2386
imp 2387 76
= 2217 963
imp 2389 76
all 2390
imp 2391 76
+ 963 1
= 2393 5
imp 2394 76
all 2395
imp 2396 76
= 2217 5
imp 2398 76
all 2399
imp 2400 76
imp 2397 2401
imp 2392 2402
= 2272 17
imp 2404 76
all 2405
imp 2406 76
= 2272 5
imp 2408 76
all 2409
imp 2410 76
imp 95 2411
imp 2407 2412
all 2413
s 146
spec 112 2415 776
spec 2414 631 2416
spec 2403 786 2417
mp 538 2418 776
+ 575 1
= 2420 1053
imp 2421 76
all 2422
imp 2423 76
= 2384 575
imp 2425 76
all 2426
imp 2427 76
= 2393 1002
imp 2429 76
all 2430
imp 2431 76
+ 1002 1
= 2433 5
imp 2434 76
all 2435
imp 2436 76
imp 2437 2397
imp 2432 2438
+ 1093 1
= 2440 17
imp 2441 76
all 2442
imp 2443 76
= 2440 5
imp 2445 76
all 2446
imp 2447 76
imp 95 2448
imp 2444 2449
all 2450
spec 112 631 776
spec 2451 701 2452
spec 2439 786 2453
spec 89 631 776
mp 2428 2454 2455
= 2420 575
imp 2457 76
all 2458
imp 2459 76
= 2433 1002
imp 2461 76
all 2462
imp 2463 76
imp 2437 2437
imp 2464 2465
+ 1132 1
= 2467 17
imp 2468 76
all 2469
imp 2470 76
= 2467 5
imp 2472 76
all 2473
imp 2474 76
imp 95 2475
imp 2471 2476
all 2477
spec 112 701 776
spec 2478 701 2479
spec 2466 786 2480
spec 79 701 776
mp 2460 2481 2482
spec 89 701 776
mp 2424 2483 2484
mp 2424 2456 2485
mp 2388 2419 2486
mp 1057 2383 2487
mp 2153 2488 776
mp 2168 2489 776
intro 2490
intro 2491
intro 2492
gen 2493
gen 2494
gen 2495
mp 2189 776 2496
mp 2204 2497 776
intro 2498
mp 2207 2216 2499
intro 2500
mp 2210 2215 2501
intro 2502
mp 2213 2214 2503
intro 2504
mp 2107 2108 2505
intro 2506
mp 1131 776 2507
imp 1006 2079
all 2509
all 2510
all 2511
= 147 1012
imp 2513 76
all 2514
imp 2515 76
+ 1017 17
= 200 2517
imp 2518 76
all 2519
imp 2520 76
imp 2521 76
imp 2516 2522
imp 2523 76
imp 2524 76
imp 2512 2525
imp 2526 76
imp 2527 76
imp 2056 2528
imp 2529 76
imp 2530 76
imp 2049 2531
imp 2532 76
imp 2533 76
all 2534
imp 2535 76
spec 1168 99 776
imp 579 2185
all 2538
all 2539
all 2540
imp 2541 1957
imp 2542 76
imp 2543 76
imp 2138 2544
imp 2545 76
imp 2546 76
imp 2123 2547
imp 2548 76
spec 2534 17 776
= 2217 1002
imp 2551 76
all 2552
imp 2553 76
imp 2437 2401
imp 2554 2555
spec 2414 701 2416
spec 2556 786 2557
mp 579 2558 776
mp 2424 2559 2484
mp 1057 2383 2560
mp 2153 2561 776
mp 2168 2562 776
intro 2563
intro 2564
intro 2565
gen 2566
gen 2567
gen 2568
mp 2541 776 2569
mp 1956 2570 776
intro 2571
mp 2543 2216 2572
intro 2573
mp 2546 2215 2574
intro 2575
mp 2549 2550 2576
intro 2577
mp 2536 2537 2578
intro 2579
mp 1170 776 2580
* 1062 99
s 2582
= 372 2583
imp 2584 76
all 2585
imp 2586 76
* 1 2583
+ 2588 18
= 114 2589
imp 2590 76
all 2591
imp 2592 76
imp 2593 76
imp 2587 2594
imp 2595 76
= 1286 2583
imp 2597 76
all 2598
imp 2599 76
+ 2588 200
= 114 2601
imp 2602 76
all 2603
imp 2604 76
imp 2605 76
imp 2600 2606
imp 2607 76
* 1287 114
s 2609
= 1464 2610
imp 2611 76
all 2612
imp 2613 76
* 1 2610
+ 2615 543
= 200 2616
imp 2617 76
all 2618
imp 2619 76
imp 2620 76
imp 2614 2621
imp 2622 76
= 7 2610
imp 2624 76
all 2625
imp 2626 76
+ 2615 5
= 200 2628
imp 2629 76
all 2630
imp 2631 76
imp 2632 76
imp 2627 2633
imp 2634 76
= 200 1
imp 2635 2636
imp 2623 2637
* 1327 200
s 2639
= 147 2640
imp 2641 76
all 2642
imp 2643 76
* 1 2640
+ 2645 17
= 543 2646
imp 2647 76
all 2648
imp 2649 76
imp 2650 76
imp 2644 2651
imp 2652 76
= 7 2640
imp 2654 76
all 2655
imp 2656 76
+ 2645 5
= 543 2658
imp 2659 76
all 2660
imp 2661 76
imp 2662 76
imp 2657 2663
imp 2664 76
imp 2665 91
imp 2653 2666
all 2667
= 7 2140
imp 2669 76
all 2670
imp 2671 76
+ 2145 5
= 491 2673
imp 2674 76
all 2675
imp 2676 76
imp 2677 76
imp 2672 2678
imp 2679 76
imp 2680 91
imp 2153 2681
all 2682
all 2683
= 631 301
imp 2685 76
all 2686
imp 2687 76
imp 2688 76
imp 300 2689
imp 2690 76
imp 2691 91
imp 2063 2692
all 2693
all 2694
all 2695
spec 314 99 776
spec 2696 17 2697
spec 2684 710 2698
spec 2668 114 2699
spec 2638 8 2700
mp 2608 2701 776
+ 584 1
= 2703 584
imp 2704 76
all 2705
imp 2706 76
+ 493 1
= 2708 493
imp 2709 76
all 2710
imp 2711 76
* 492 114
s 2713
= 395 2714
imp 2715 76
all 2716
imp 2717 76
* 1 2714
+ 2719 99
= 200 2720
imp 2721 76
all 2722
imp 2723 76
imp 2724 76
imp 2718 2725
imp 2726 76
* 493 114
s 2728
= 7 2729
imp 2730 76
all 2731
imp 2732 76
* 1 2729
+ 2734 5
= 200 2735
imp 2736 76
all 2737
imp 2738 76
imp 2739 76
imp 2733 2740
imp 2741 76
= 2253 2610
imp 2743 76
all 2744
imp 2745 76
+ 2615 122
= 200 2747
imp 2748 76
all 2749
imp 2750 76
imp 2751 76
imp 2746 2752
imp 2753 76
imp 2742 2754
imp 2727 2755
imp 2712 2756
+ 786 1
= 2758 786
imp 2759 76
all 2760
imp 2761 76
* 701 200
s 2763
= 147 2764
imp 2765 76
all 2766
imp 2767 76
* 1 2764
+ 2769 17
= 543 2770
imp 2771 76
all 2772
imp 2773 76
imp 2774 76
imp 2768 2775
imp 2776 76
* 786 200
s 2778
= 7 2779
imp 2780 76
all 2781
imp 2782 76
* 1 2779
+ 2784 5
= 543 2785
imp 2786 76
all 2787
imp 2788 76
imp 2789 76
imp 2783 2790
imp 2791 76
= 372 2640
imp 2793 76
all 2794
imp 2795 76
+ 2645 18
= 543 2797
imp 2798 76
all 2799
imp 2800 76
imp 2801 76
imp 2796 2802
imp 2803 76
imp 2792 2804
imp 2777 2805
imp 2762 2806
all 2807
imp 1057 2185
all 2809
all 2810
spec 2811 200 776
spec 2808 5 2812
spec 2757 1 2813
spec 79 710 776
mp 2707 2814 2815
mp 2204 2816 776
mp 1956 2817 776
mp 2596 2702 2818
mp 1265 2581 2819
intro 2820
mp 1888 2508 2821
intro 2822
mp 1891 2042 2823
intro 2824
mp 2040 2041 2825
intro 2826
mp 2003 776 2827
intro 2828
gen 2829
mp 1958 1990 2830
intro 2831
dne 2832
mp 1941 776 2833
intro 2834
gen 2835
mp 1914 1928 2836
intro 2837
dne 2838
intro 2839
mp 518 776 776
intro 2841
intro 2842
mp 520 776 2843
intro 2844
dne 2845
mp 518 2840 2846
intro 2847
mp 501 776 776
intro 2849
intro 2850
mp 520 776 2851
intro 2852
dne 2853
mp 501 2848 2854
intro 2855
mp 521 776 776
intro 2857
intro 2858
mp 523 776 2859
intro 2860
dne 2861
mp 521 2856 2862
intro 2863
mp 349 776 776
intro 2865
intro 2866
mp 523 776 2867
intro 2868
dne 2869
mp 349 2864 2870
intro 2871
mp 524 776 776
intro 2873
intro 2874
mp 526 776 2875
intro 2876
dne 2877
mp 524 2872 2878
intro 2879
mp 332 776 776
intro 2881
intro 2882
mp 526 776 2883
intro 2884
dne 2885
mp 332 2880 2886
intro 2887
mp 527 2888 776
mp 1897 776 2889
intro 2890
gen 2891
mp 529 776 2892
intro 2893
dne 2894
mp 1886 776 2895
intro 2896
gen 2897
mp 532 776 2898
intro 2899
dne 2900
intro 2901
gen 2902
gen 2903
mp 630 1885 2904
intro 2905
imp 276 76
all 2907
* 283 1
+ 2909 5
= 2910 17
imp 2911 76
all 2912
imp 2913 76
imp 2914 76
imp 300 2915
imp 2916 76
imp 2917 76
all 2918
imp 2919 76
* 163 5
spec 478 2921 776
spec 2920 17 2922
imp 308 76
all 2924
imp 2925 76
spec 2924 1 776
= 2910 200
imp 2928 76
all 2929
imp 2930 76
imp 2931 76
imp 300 2932
imp 2933 76
imp 2934 308
* 146 200
s 2936
= 7 2937
imp 2938 76
all 2939
imp 2940 76
* 2937 1
+ 2942 5
= 2943 543
imp 2944 76
all 2945
imp 2946 76
imp 2947 76
imp 2941 2948
imp 2949 76
* 1 2937
+ 2951 5
= 543 2952
imp 2953 76
all 2954
imp 2955 76
imp 2956 76
imp 2941 2957
imp 2958 76
imp 2950 2959
all 2960
= 269 491
imp 2962 76
all 2963
imp 2964 76
imp 2965 76
imp 258 2966
imp 2967 76
= 491 260
imp 2969 76
all 2970
imp 2971 76
imp 2972 76
imp 258 2973
imp 2974 76
imp 2968 2975
all 2976
all 2977
spec 483 99 776
spec 2978 17 2979
spec 2961 5 2980
spec 2935 1 2981
mp 276 2982 776
mp 267 2927 2983
intro 2984
mp 2926 776 2985
intro 2986
gen 2987
mp 2908 2923 2988
intro 2989
dne 2990
gen 2991
gen 2992
gen 2993
mp 490 2906 2994
intro 2995
mp 258 776 776
intro 2997
intro 2998
mp 275 776 2999
intro 3000
dne 3001
mp 258 776 3002
mp 273 776 776
intro 3004
intro 3005
mp 275 776 3006
intro 3007
dne 3008
spec 291 1 776
* 283 5
+ 3011 17
= 3012 42
= 2909 288
spec 59 254 776
spec 3014 1 3015
refl 269
law 3017
subst 3013 268 259 3016 3018
= 1 3012
subst 3020 269 114 776 3018
subst 2636 269 260 3019 3021
mp 261 3010 3022
intro 3023
mp 293 776 3024
intro 3025
gen 3026
mp 272 3009 3027
intro 3028
dne 3029
mp 264 3003 3030
intro 3031
intro 3032
gen 3033
gen 3034
gen 3035
gen 3036
mp 484 2996 3037
intro 3038
= 239 146
imp 3040 76
all 3041
imp 3042 76
imp 3043 76
imp 238 3044
imp 3045 76
imp 3046 76
all 3047
imp 3048 76
imp 477 3049
all 3050
= 7 146
imp 3052 76
all 3053
imp 3054 76
* 146 1
+ 3056 5
= 3057 0
imp 3058 76
all 3059
imp 3060 76
imp 3061 76
imp 3055 3062
imp 3063 76
imp 3064 76
all 3065
imp 3066 76
ind 477
+ 51 0
= 3069 0
imp 3070 76
all 3071
imp 3072 76
imp 3073 76
imp 466 3074
imp 3075 76
spec 3065 0 776
spec 466 1 776
mp 466 776 3078
* 163 0
+ 3080 0
= 3081 0
spec 3071 0 776
* 6 0
+ 3084 0
= 3085 1
mul0 163
law 3087
add0 3080
law 3089
subst 3086 3080 0 3088 3090
mp 3082 3083 3091
intro 3092
mp 3073 3079 3093
intro 3094
mp 3076 3077 3095
intro 3096
mp 3067 3068 3097
= 7 198
imp 3099 76
all 3100
imp 3101 76
+ 209 5
= 3103 221
imp 3104 76
all 3105
imp 3106 76
imp 3107 76
imp 3102 3108
imp 3109 76
imp 3110 76
all 3111
imp 3112 76
mp 471 776 776
intro 3114
intro 3115
mp 473 776 3116
intro 3117
dne 3118
= 7 201
imp 3120 76
all 3121
imp 3122 76
* 201 1
+ 3124 5
= 3125 198
imp 3126 76
all 3127
imp 3128 76
imp 3129 76
imp 3123 3130
imp 3131 76
imp 3132 76
all 3133
imp 3134 76
= 6 221
imp 3136 76
+ 2415 1
= 3138 198
imp 3139 76
all 3140
imp 3141 76
+ 209 146
= 3143 221
imp 3144 76
all 3145
imp 3146 76
imp 3147 76
imp 3142 3148
imp 3149 76
spec 3133 6 776
= 147 198
imp 3152 76
all 3153
imp 3154 76
= 395 5
imp 3156 76
all 3157
imp 3158 76
= 146 1
imp 3160 76
= 351 5
imp 3162 76
all 3163
imp 3164 76
imp 3161 3165
imp 3159 3166
spec 185 6 776
spec 3167 221 3168
mp 3155 3169 776
mp 3137 3170 776
mp 3142 776 3171
+ 226 6
= 3173 146
spec 3145 1 776
+ 206 146
= 3176 1
s 239
+ 206 17
s 3179
= 3180 163
refl 3178
law 3182
subst 3181 239 17 776 3183
addS 226 5
law 3185
subst 3177 3178 146 3184 3186
mp 3174 3175 3187
intro 3188
mp 3147 3172 3189
intro 3190
mp 3150 3151 3191
intro 3192
mp 3135 776 3193
intro 3194
= 317 198
imp 3196 76
all 3197
imp 3198 76
+ 209 0
= 3200 221
imp 3201 76
all 3202
imp 3203 76
imp 3204 76
imp 3199 3205
imp 3206 76
spec 3133 0 776
spec 466 99 776
mp 3199 776 3209
* 221 163
+ 3211 0
= 3212 146
spec 3202 163 776
* 198 6
+ 3215 0
= 3216 1
+ 226 221
+ 206 198
= 3219 1
+ 57 1
+ 57 146
= 3221 3222
= 1 198
= 1 146
refl 6
law 3226
subst 3225 6 221 776 3227
refl 221
law 3229
subst 3224 221 6 3228 3230
+ 51 6
refl 3232
law 3233
subst 3223 6 221 3231 3234
subst 3220 3173 146 3187 3235
mulS 221 1
law 3237
add0 3211
law 3239
subst 3217 3211 3218 3238 3240
subst 3217 3218 146 3236 3241
mp 3213 3214 3242
intro 3243
mp 3204 3210 3244
intro 3245
mp 3207 3208 3246
intro 3247
mp 3135 776 3248
intro 3249
mp 3137 3195 3250
intro 3251
dne 3252
mp 3135 776 3253
intro 3254
gen 3255
mp 470 3119 3256
intro 3257
dne 3258
intro 3259
mp 238 776 776
intro 3261
intro 3262
mp 473 776 3263
intro 3264
dne 3265
mp 238 3260 3266
mp 3113 776 3267
intro 3268
gen 3269
mp 476 776 3270
intro 3271
dne 3272
intro 3273
gen 3274
mp 3051 3098 3275
gen 3276
mp 479 3039 3277
intro 3278
imp 84 466
spec 153 0 776
spec 3280 1 3281
spec 84 1 776
mp 84 3282 3283
gen 3284
mp 467 3279 3285
intro 3286
= 5 316
= 17 316
* 333 17
s 3290
= 199 3291
imp 3292 76
all 3293
imp 3294 76
* 1 3291
+ 3296 114
= 99 3297
imp 3298 76
all 3299
imp 3300 76
imp 3301 76
imp 3295 3302
imp 3303 76
= 7 3291
imp 3305 76
all 3306
imp 3307 76
+ 3296 5
= 99 3309
imp 3310 76
all 3311
imp 3312 76
imp 3313 76
imp 3308 3314
imp 3315 76
imp 3316 1761
imp 3304 3317
= 147 2125
imp 3319 76
all 3320
imp 3321 76
+ 2130 17
= 114 3323
imp 3324 76
all 3325
imp 3326 76
imp 3327 76
imp 3322 3328
imp 3329 76
= 7 2125
imp 3331 76
all 3332
imp 3333 76
+ 2130 5
= 114 3335
imp 3336 76
all 3337
imp 3338 76
imp 3339 76
imp 3334 3340
imp 3341 76
imp 3342 91
imp 3330 3343
all 3344
= 543 289
imp 3346 76
all 3347
imp 3348 76
imp 3349 76
imp 287 3350
imp 3351 76
= 543 301
imp 3353 76
all 3354
imp 3355 76
imp 3356 76
imp 300 3357
imp 3358 76
imp 3359 91
imp 3352 3360
all 3361
all 3362
all 3363
spec 314 5 776
spec 3364 1 3365
spec 312 316 3366
spec 3345 17 3367
spec 3318 316 3368
mp 444 3369 776
mp 349 3370 776
intro 3371
mp 444 776 776
intro 3373
intro 3374
mp 446 776 3375
intro 3376
dne 3377
mp 444 3372 3378
intro 3379
mp 432 776 776
intro 3381
intro 3382
mp 446 776 3383
intro 3384
dne 3385
mp 432 3380 3386
intro 3387
mp 447 776 776
intro 3389
intro 3390
mp 449 776 3391
intro 3392
dne 3393
mp 447 3388 3394
intro 3395
mp 449 776 2867
intro 3397
dne 3398
mp 349 3396 3399
intro 3400
mp 450 776 776
intro 3402
intro 3403
mp 452 776 3404
intro 3405
dne 3406
mp 450 3401 3407
intro 3408
mp 452 776 2883
intro 3410
dne 3411
mp 332 3409 3412
intro 3413
mp 453 3414 776
mp 3289 776 3415
intro 3416
gen 3417
mp 455 776 3418
intro 3419
dne 3420
mp 3288 776 3421
intro 3422
gen 3423
mp 458 776 3424
intro 3425
dne 3426
intro 3427
gen 3428
mp 462 3287 3429
intro 3430
= 5 0
= 17 0
* 316 17
s 3434
= 199 3435
imp 3436 76
all 3437
imp 3438 76
* 1 3435
+ 3440 114
= 99 3441
imp 3442 76
all 3443
imp 3444 76
imp 3445 76
imp 3439 3446
imp 3447 76
= 7 3435
imp 3449 76
all 3450
imp 3451 76
+ 3440 5
= 99 3453
imp 3454 76
all 3455
imp 3456 76
imp 3457 76
imp 3452 3458
imp 3459 76
imp 3460 1761
imp 3448 3461
= 147 2110
imp 3463 76
all 3464
imp 3465 76
+ 2115 17
= 114 3467
imp 3468 76
all 3469
imp 3470 76
imp 3471 76
imp 3466 3472
imp 3473 76
= 7 2110
imp 3475 76
all 3476
imp 3477 76
+ 2115 5
= 114 3479
imp 3480 76
all 3481
imp 3482 76
imp 3483 76
imp 3478 3484
imp 3485 76
imp 3486 91
imp 3474 3487
all 3488
spec 312 0 3366
spec 3489 17 3490
spec 3462 0 3491
mp 407 3492 776
mp 332 3493 776
intro 3494
mp 407 776 776
intro 3496
intro 3497
mp 409 776 3498
intro 3499
dne 3500
mp 407 3495 3501
intro 3502
mp 394 776 776
intro 3504
intro 3505
mp 409 776 3506
intro 3507
dne 3508
mp 394 3503 3509
intro 3510
mp 410 776 776
intro 3512
intro 3513
mp 412 776 3514
intro 3515
dne 3516
mp 410 3511 3517
intro 3518
mp 412 776 2867
intro 3520
dne 3521
mp 349 3519 3522
intro 3523
mp 413 776 776
intro 3525
intro 3526
mp 415 776 3527
intro 3528
dne 3529
mp 413 3524 3530
intro 3531
mp 415 776 2883
intro 3533
dne 3534
mp 332 3532 3535
intro 3536
mp 416 3537 776
mp 3433 776 3538
intro 3539
gen 3540
mp 418 776 3541
intro 3542
dne 3543
mp 3432 776 3544
intro 3545
gen 3546
mp 421 776 3547
intro 3548
dne 3549
intro 3550
gen 3551
mp 424 3431 3552
intro 3553
+ 2909 17
= 3555 200
imp 3556 76
all 3557
imp 3558 76
imp 3559 76
imp 287 3560
imp 3561 76
* 198 200
s 3563
= 395 3564
imp 3565 76
all 3566
imp 3567 76
* 3564 1
+ 3569 99
= 3570 543
imp 3571 76
all 3572
imp 3573 76
imp 3574 76
imp 3568 3575
imp 3576 76
= 7 3564
imp 3578 76
all 3579
imp 3580 76
+ 3569 5
= 3582 543
imp 3583 76
all 3584
imp 3585 76
imp 3586 76
imp 3581 3587
imp 3588 76
imp 3589 928
imp 3577 3590
* 201 543
s 3592
= 147 3593
imp 3594 76
all 3595
imp 3596 76
* 3593 1
+ 3598 17
= 3599 491
imp 3600 76
all 3601
imp 3602 76
imp 3603 76
imp 3597 3604
imp 3605 76
= 7 3593
imp 3607 76
all 3608
imp 3609 76
+ 3598 5
= 3611 491
imp 3612 76
all 3613
imp 3614 76
imp 3615 76
imp 3610 3616
imp 3617 76
imp 3618 91
imp 3606 3619
all 3620
= 227 631
imp 3622 76
all 3623
imp 3624 76
imp 3625 76
imp 225 3626
imp 3627 76
= 239 631
imp 3629 76
all 3630
imp 3631 76
imp 3632 76
imp 238 3633
imp 3634 76
imp 3635 91
imp 3628 3636
all 3637
all 3638
spec 251 114 776
spec 3639 253 3640
spec 3621 5 3641
spec 3591 1 3642
* 1 3564
+ 3644 5
= 543 3645
imp 3646 76
all 3647
imp 3648 76
imp 3649 76
imp 3581 3650
imp 3651 76
imp 3652 3589
* 146 543
s 3654
= 7 3655
imp 3656 76
all 3657
imp 3658 76
* 1 3655
+ 3660 5
= 491 3661
imp 3662 76
all 3663
imp 3664 76
imp 3665 76
imp 3659 3666
imp 3667 76
* 3655 1
+ 3669 5
= 3670 491
imp 3671 76
all 3672
imp 3673 76
imp 3674 76
imp 3659 3675
imp 3676 76
imp 3668 3677
all 3678
= 631 260
imp 3680 76
all 3681
imp 3682 76
imp 3683 76
imp 258 3684
imp 3685 76
= 269 631
imp 3687 76
all 3688
imp 3689 76
imp 3690 76
imp 258 3691
imp 3692 76
imp 3686 3693
all 3694
all 3695
spec 280 114 776
spec 3696 99 3697
spec 3679 17 3698
spec 3653 5 3699
mp 296 3700 776
mp 3562 3643 3701
spec 3653 1 3699
mp 308 3703 776
mp 2934 3702 3704
intro 3705
intro 3706
gen 3707
gen 3708
gen 3709
gen 3710
gen 3711
mp 315 3554 3712
intro 3713
mp 266 776 2999
intro 3715
dne 3716
mp 258 776 3717
mp 264 776 776
intro 3719
intro 3720
mp 266 776 3721
intro 3722
dne 3723
spec 3557 1 776
= 3012 1
subst 1457 114 260 776 1459
subst 3726 260 114 3727 3019
mp 270 3725 3728
intro 3729
mp 3559 776 3730
intro 3731
gen 3732
mp 263 3724 3733
intro 3734
dne 3735
mp 273 3718 3736
intro 3737
intro 3738
gen 3739
gen 3740
gen 3741
gen 3742
mp 281 3714 3743
intro 3744
imp 211 76
all 3746
= 207 3179
+ 1 114
= 3749 1461
imp 3750 1451
+ 1 200
= 3752 13
= 200 5
imp 3753 3754
all 3755
spec 46 99 776
spec 3756 17 3757
spec 3751 206 3758
+ 1898 114
= 3760 1
+ 3124 99
+ 1898 99
= 3762 3763
= 1 17
= 8 99
imp 3766 76
all 3767
imp 3768 76
imp 3769 928
imp 108 3770
spec 189 5 776
spec 3771 1 3772
= 395 201
imp 3774 76
all 3775
imp 3776 76
= 199 544
imp 3778 76
all 3779
imp 3780 76
+ 640 99
= 3782 543
+ 3124 114
= 3784 543
imp 3785 174
imp 3783 3786
imp 3781 3787
= 1286 492
imp 3789 76
all 3790
imp 3791 76
+ 545 114
= 3793 491
* 544 1
+ 3795 200
= 3796 491
imp 3797 174
imp 3794 3798
imp 3792 3799
all 3800
= 1464 701
imp 3802 76
all 3803
imp 3804 76
+ 972 200
= 3806 631
* 492 1
+ 3808 17
= 3809 631
imp 3810 174
imp 3807 3811
imp 3805 3812
all 3813
all 3814
= 199 575
imp 3816 76
all 3817
imp 3818 76
+ 1102 99
= 3820 534
* 701 1
+ 3822 17
= 3823 534
imp 3824 174
imp 3821 3825
imp 3819 3826
all 3827
all 3828
all 3829
= 207 963
= 210 963
imp 3832 174
imp 3831 3833
imp 205 3834
all 3835
all 3836
all 3837
all 3838
spec 219 200 776
spec 3839 114 3840
spec 3830 17 3841
spec 3815 99 3842
spec 3801 1 3843
spec 3788 5 3844
mp 3777 3845 776
mp 211 3846 776
mp 208 3847 776
mp 95 3773 3848
= 1286 544
imp 3850 76
all 3851
imp 3852 76
= 3760 543
= 3762 543
imp 3855 3769
imp 3854 3856
imp 3853 3857
= 1464 492
imp 3859 76
all 3860
imp 3861 76
+ 545 200
= 3863 491
+ 3795 114
= 3865 491
imp 3866 174
imp 3864 3867
imp 3862 3868
all 3869
= 1492 701
imp 3871 76
all 3872
imp 3873 76
+ 972 543
= 3875 631
imp 3876 3811
imp 3874 3877
all 3878
all 3879
spec 3830 99 3841
spec 3880 17 3881
spec 3870 5 3882
spec 3858 1 3883
mp 205 3884 776
mp 208 3885 776
mp 211 3886 776
mp 174 3849 3887
refl 5
law 3889
subst 3765 5 1 3888 3890
subst 929 1 5 3891 933
refl 3179
law 3893
subst 3764 5 1 3892 3894
= 1 3782
refl 210
law 3897
subst 3896 210 200 776 3898
subst 1453 210 3179 3895 3899
subst 3761 200 3179 3900 776
mp 3748 3759 3901
mp 1186 776 3902
intro 3903
gen 3904
mp 3747 776 3905
intro 3906
dne 3907
mp 37 776 3908
intro 3909
gen 3910
mp 230 776 3911
intro 3912
dne 3913
intro 3914
mp 243 776 776
intro 3916
intro 3917
mp 245 776 3918
intro 3919
dne 3920
mp 243 3915 3921
intro 3922
mp 245 776 3263
intro 3924
dne 3925
mp 238 3923 3926
intro 3927
mp 246 3928 776
intro 3929
mp 231 776 776
intro 3931
intro 3932
mp 233 776 3933
intro 3934
dne 3935
mp 231 3930 3936
intro 3937
mp 225 776 776
intro 3939
intro 3940
mp 233 776 3941
intro 3942
dne 3943
mp 225 3938 3944
intro 3945
mp 234 3946 776
intro 3947
intro 3948
gen 3949
gen 3950
gen 3951
gen 3952
mp 252 3745 3953
intro 3954
s 3760
+ 3956 1
= 3957 3760
imp 3958 76
all 3959
imp 3960 76
spec 159 207 776
+ 3782 1
= 3963 3760
imp 3964 76
all 3965
imp 3966 76
= 3957 3782
imp 3968 76
all 3969
imp 3970 76
+ 2190 200
s 3972
+ 3973 1
* 544 17
+ 3975 114
= 3974 3976
imp 3977 76
all 3978
imp 3979 76
+ 3976 1
= 3981 5
imp 3982 76
all 3983
imp 3984 76
= 3974 5
imp 3986 76
all 3987
imp 3988 76
imp 3985 3989
imp 3980 3990
+ 2713 543
s 3992
+ 3993 1
= 3994 17
imp 3995 76
all 3996
imp 3997 76
= 3994 5
imp 3999 76
all 4000
imp 4001 76
imp 95 4002
imp 3998 4003
all 4004
s 207
spec 112 4006 776
spec 4005 210 4007
spec 3991 207 4008
+ 1898 201
+ 4010 1
= 4011 3782
imp 4012 76
all 4013
imp 4014 76
= 3957 4010
imp 4016 76
all 4017
imp 4018 76
+ 2190 544
= 3974 4020
imp 4021 76
all 4022
imp 4023 76
+ 4020 1
= 4025 5
imp 4026 76
all 4027
imp 4028 76
imp 4029 3989
imp 4024 4030
spec 4005 3219 4007
spec 4031 210 4032
+ 1898 198
+ 4034 1
= 4035 4010
imp 4036 76
all 4037
imp 4038 76
= 3957 4034
imp 4040 76
all 4041
imp 4042 76
+ 2190 201
= 3974 4044
imp 4045 76
all 4046
imp 4047 76
+ 4044 1
= 4049 5
imp 4050 76
all 4051
imp 4052 76
imp 4053 3989
imp 4048 4054
+ 206 221
spec 4005 4056 4007
spec 4055 3219 4057
= 4006 4056
= 3956 1
imp 4060 3989
spec 97 4006 776
spec 4061 4056 4062
= 1 4034
addS 206 99
law 4065
refl 4056
law 4067
subst 4064 4056 4006 4066 4068
mp 4059 4063 4069
mp 4043 4058 4070
+ 1898 1
= 4072 1898
imp 4073 76
all 4074
imp 4075 76
+ 2190 1
= 4077 2190
imp 4078 76
all 4079
imp 4080 76
= 1286 5
imp 4082 76
all 4083
imp 4084 76
+ 2190 5
= 4049 4086
imp 4087 76
all 4088
imp 4089 76
imp 4085 4090
imp 4081 4091
+ 2713 1
= 4093 2713
imp 4094 76
all 4095
imp 4096 76
+ 2713 17
+ 4098 1
+ 2713 5
= 4099 4100
imp 4101 76
all 4102
imp 4103 76
imp 95 4104
imp 4097 4105
all 4106
+ 2763 1
= 4108 99
imp 4109 76
all 4110
imp 4111 76
+ 2763 17
+ 4113 1
= 4114 122
imp 4115 76
all 4116
imp 4117 76
imp 95 4118
imp 4112 4119
all 4120
all 4121
spec 131 206 776
spec 4122 206 4123
spec 4107 221 4124
spec 4092 198 4125
spec 79 206 776
mp 4076 4126 4127
mp 205 4128 776
mp 4039 4071 4129
mp 4019 4033 4130
+ 640 1
= 4132 3782
imp 4133 76
all 4134
imp 4135 76
= 4011 640
imp 4137 76
all 4138
imp 4139 76
= 4025 3975
imp 4141 76
all 4142
imp 4143 76
+ 3975 1
= 4145 5
imp 4146 76
all 4147
imp 4148 76
imp 4149 4029
imp 4144 4150
+ 2713 492
+ 4152 1
= 4153 17
imp 4154 76
all 4155
imp 4156 76
= 4153 5
imp 4158 76
all 4159
imp 4160 76
imp 95 4161
imp 4157 4162
all 4163
spec 112 3219 776
spec 4164 209 4165
spec 4151 210 4166
* 201 146
+ 4168 1
= 4169 640
imp 4170 76
all 4171
imp 4172 76
= 4011 4168
imp 4174 76
all 4175
imp 4176 76
* 544 221
= 4025 4178
imp 4179 76
all 4180
imp 4181 76
+ 4178 1
= 4183 5
imp 4184 76
all 4185
imp 4186 76
imp 4187 4029
imp 4182 4188
spec 4164 3215 4165
spec 4189 209 4190
= 3219 3215
= 4010 1
imp 4193 4029
spec 97 3219 776
spec 4194 3215 4195
= 1 4168
mulS 198 5
law 4198
refl 3215
law 4200
subst 4197 3215 3219 4199 4201
mp 4192 4196 4202
mp 4177 4191 4203
= 1286 201
imp 4205 76
all 4206
imp 4207 76
= 1464 544
imp 4209 76
all 4210
imp 4211 76
= 4183 545
imp 4213 76
all 4214
imp 4215 76
imp 3159 4216
imp 4212 4217
= 1492 492
imp 4219 76
all 4220
imp 4221 76
* 492 17
+ 4223 1
= 4224 972
imp 4225 76
all 4226
imp 4227 76
imp 95 4228
imp 4222 4229
all 4230
+ 701 1
= 4232 99
imp 4233 76
all 4234
imp 4235 76
* 701 17
+ 4237 1
= 4238 135
imp 4239 76
all 4240
imp 4241 76
imp 95 4242
imp 4236 4243
all 4244
all 4245
spec 144 198 776
spec 4246 198 4247
spec 4231 6 4248
spec 4218 1 4249
spec 79 198 776
mp 4208 4250 4251
mp 182 4252 776
mp 4173 4204 4253
mp 4140 4167 4254
= 210 210
spec 4134 17 776
mp 4256 4257 3898
intro 4258
mp 4136 4255 4259
mp 4015 4131 4260
mp 3971 4009 4261
= 210 207
= 3782 1
imp 4264 3985
spec 97 210 776
spec 4265 207 4266
= 1 3760
refl 207
law 4269
subst 4268 207 200 776 4270
subst 4264 200 207 4271 776
mp 4263 4267 4272
mp 3967 4262 4273
mp 3961 3962 4274
intro 4275
imp 174 76
spec 196 1 776
spec 195 5 4278
mp 4277 4279 776
mp 182 4276 4280
intro 4281
dne 4282
intro 4283
intro 4284
intro 4285
gen 4286
gen 4287
gen 4288
gen 4289
gen 4290
gen 4291
mp 220 3955 4292
intro 4293
imp 929 76
spec 185 1 776
spec 184 5 4296
imp 108 76
imp 4298 3769
spec 176 5 776
spec 4299 1 4300
mp 170 4301 776
mp 174 4297 4302
imp 928 108
spec 97 5 776
spec 4304 1 4305
subst 929 1 5 776 933
mp 91 4306 4307
mp 95 776 4308
intro 4309
mp 4295 4303 4310
intro 4311
gen 4312
gen 4313
mp 197 4294 4314
intro 4315
= 147 17
imp 4317 76
all 4318
imp 4319 76
spec 159 5 776
= 395 17
imp 4322 76
all 4323
imp 4324 76
imp 95 3159
imp 4325 4326
= 199 17
imp 4328 76
all 4329
imp 4330 76
= 199 5
imp 4332 76
all 4333
imp 4334 76
imp 95 4335
imp 4331 4336
all 4337
spec 112 6 776
spec 4338 1 4339
spec 4327 5 4340
imp 928 76
imp 4342 3159
imp 108 4343
spec 185 5 776
spec 4344 1 4345
mp 95 4346 776
mp 178 4347 776
mp 182 4341 4348
mp 174 4349 776
mp 4320 4321 4350
intro 4351
dne 4352
intro 4353
intro 4354
gen 4355
gen 4356
mp 190 4316 4357
intro 4358
spec 168 1 776
mp 162 4360 776
= 199 99
imp 4362 76
all 4363
imp 4364 76
spec 4363 1 776
+ 198 5
= 4367 1
= 1 120
refl 122
law 4370
subst 4369 122 17 776 4371
subst 1706 17 122 4372 1775
= 4367 115
subst 3765 5 163 776 3890
+ 316 1461
+ 99 163
+ 114 6
= 1 4378
= 4378 1
+ 99 317
+ 316 5
+ 114 4382
= 4383 1
+ 316 100
+ 114 5
+ 316 4386
= 4387 317
= 115 3749
spec 15 99 776
spec 4389 1 4390
refl 4385
law 4392
subst 4388 100 1461 4391 4393
+ 114 317
+ 316 115
= 4395 4396
+ 200 8
+ 200 1
+ 5 4399
= 4398 4400
all 4401
spec 34 99 776
spec 4402 316 4403
spec 4397 1 4404
subst 4384 4385 4376 4394 4405
= 4378 115
= 6 1
+ 1 316
spec 15 1 776
spec 14 316 4410
+ 5 316
= 1 4412
= 4412 1
+ 1 0
s 4415
+ 5 0
s 4417
= 4418 163
add0 1
law 4420
refl 4416
law 4422
subst 4419 4415 1 4421 4423
addS 1 0
law 4425
subst 4414 4416 163 4424 4426
refl 4409
law 4428
subst 4413 4409 163 4427 4429
subst 4408 4409 317 4411 4430
refl 4377
law 4432
subst 4407 163 317 4431 4433
subst 4380 4381 4376 4406 4434
subst 4379 4377 4376 4435 4433
+ 316 99
+ 4437 1
+ 316 114
+ 4439 5
= 4440 1
+ 4439 1
= 4442 4396
+ 4382 1
+ 316 8
= 4444 4445
all 4446
spec 23 316 776
spec 4447 99 4448
spec 4443 1 4449
subst 4441 4385 4376 4394 4450
= 4367 13
= 198 1
+ 99 316
spec 4389 316 4390
+ 114 316
= 1 4456
= 4456 1
+ 99 0
s 4459
+ 114 0
s 4461
= 4462 163
add0 99
law 4464
refl 4460
law 4466
subst 4463 4459 99 4465 4467
addS 99 0
law 4469
subst 4458 4460 221 4468 4470
refl 4454
law 4472
subst 4457 4454 221 4471 4473
subst 4453 4454 4437 4455 4474
refl 395
law 4476
subst 4452 221 4437 4475 4477
subst 4368 4438 4376 4451 4478
subst 4368 4376 4377 4436 4479
subst 4374 163 5 4375 4480
subst 4368 122 17 4373 4481
mp 4322 4366 4482
intro 4483
mp 4365 776 4484
intro 4485
gen 4486
mp 166 4361 4487
intro 4488
dne 4489
mp 4325 776 4490
intro 4491
= 99 100
subst 929 1 0 776 933
= 1 4459
+ 17 0
add0 17
law 4497
refl 4496
law 4499
subst 4495 4496 17 4498 4500
subst 4493 0 1 4494 4501
subst 1761 25 5 776 4502
mp 37 776 4503
intro 4504
dne 4505
mp 4325 776 4506
intro 4507
mp 162 4492 4508
intro 4509
dne 4510
mp 4325 776 4511
intro 4512
gen 4513
mp 94 776 4514
intro 4515
dne 4516
intro 4517
intro 4518
gen 4519
gen 4520
mp 186 4359 4521
intro 4522
imp 182 76
= 8 146
imp 4525 76
all 4526
imp 4527 76
imp 4524 4528
all 4529
imp 176 4530
all 4531
imp 84 76
= 8 0
imp 4534 76
all 4535
imp 4536 76
imp 4533 4537
all 4538
ind 176
mp 84 776 3283
intro 4541
dne 4542
intro 4543
gen 4544
mp 4539 4540 4545
= 25 221
imp 4547 76
all 4548
imp 4549 76
= 8 198
imp 4551 76
all 4552
imp 4553 76
spec 153 1 776
spec 152 17 4555
= 115 5
imp 4557 76
all 4558
imp 4559 76
imp 4560 76
= 8 114
imp 4562 76
all 4563
imp 4564 76
imp 4561 4565
spec 4566 1 776
= 199 6
imp 4568 76
all 4569
imp 4570 76
imp 4560 4571
spec 153 17 776
spec 4572 1 4573
mp 108 4574 776
subst 4335 163 5 4375 4575
mp 4325 776 4576
intro 4577
mp 4298 4567 4578
mp 3769 4556 4579
subst 4554 163 5 4375 4580
mp 4550 776 4581
intro 4582
gen 4583
mp 166 4361 4584
intro 4585
dne 4586
mp 4528 776 4587
intro 4588
= 8 221
imp 4590 76
all 4591
imp 4592 76
spec 84 6 776
subst 4593 0 1 4494 4594
mp 4528 776 4595
intro 4596
mp 162 4589 4597
intro 4598
dne 4599
intro 4600
gen 4601
intro 4602
gen 4603
mp 4532 4546 4604
mp 177 4523 4605
intro 4606
= 163 0
imp 4608 76
= 6 163
imp 4610 76
all 4611
imp 4612 76
imp 4609 4613
imp 168 4614
all 4615
= 0 0
imp 4617 76
= 0 163
imp 4619 76
all 4620
imp 4621 76
imp 4618 4622
ind 168
refl 0
law 4625
mp 4617 776 4626
intro 4627
dne 4628
intro 4629
mp 4623 4624 4630
= 163 163
spec 4611 1 776
refl 163
law 4634
mp 4632 4633 4635
intro 4636
intro 4637
intro 4638
gen 4639
mp 4616 4631 4640
mp 169 4607 4641
intro 4642
nz 1
law 4644
+ 5 163
= 4646 4417
+ 1 6
= 4648 4415
= 6 0
imp 4649 4650
+ 1 146
= 4652 13
= 146 5
imp 4653 4654
all 4655
spec 46 163 776
spec 4656 0 4657
spec 4651 5 4658
+ 17 6
= 4660 1
+ 146 5
= 4662 1
= 1 4496
add0 5
law 4665
refl 4417
law 4667
subst 4664 4417 5 4666 4668
subst 4663 5 4417 4669 776
+ 316 13
= 1 4662
+ 316 17
+ 4673 5
= 4674 1
+ 316 18
= 4676 317
= 25 42
spec 15 5 776
spec 4678 1 4679
refl 4445
law 4681
subst 4677 8 13 4680 4682
+ 4673 1
+ 316 25
= 4684 4685
spec 4447 5 4448
spec 4686 1 4687
subst 4675 4445 4671 4683 4688
= 4662 13
spec 4678 316 4679
+ 17 316
= 1 4692
= 4692 1
s 4496
= 4695 163
refl 4418
law 4697
subst 4696 4417 5 4666 4698
addS 5 0
law 4700
subst 4694 4418 6 4699 4701
refl 4412
law 4703
subst 4693 4412 6 4702 4704
subst 3160 4412 4382 4691 4705
refl 7
law 4707
subst 4690 6 4382 4706 4708
subst 4663 4444 4671 4689 4709
subst 4672 7 4671 4710 4708
+ 5 317
+ 17 4382
= 4713 1
+ 17 317
= 4715 4685
+ 99 8
+ 5 100
= 4717 4718
all 4719
spec 34 5 776
spec 4720 316 4721
spec 4716 1 4722
subst 4714 4445 4671 4683 4723
= 4660 25
refl 4646
law 4726
subst 4725 163 317 4431 4727
subst 4661 4712 4671 4724 4728
subst 4661 4671 7 4711 4729
subst 4661 7 4417 4670 4730
mp 4647 4659 4731
mp 4608 4645 4732
mp 76 776 4733
intro 4734
gen 4735
mp 157 776 4736
intro 4737
dne 4738
intro 4739
gen 4740
mp 160 4643 4741
intro 4742
= 395 146
imp 4744 76
all 4745
imp 4746 76
spec 4745 1 776
+ 221 5
= 4749 163
= 1 122
refl 25
law 4752
subst 4751 25 5 776 4753
subst 3765 5 25 4754 3890
= 4749 1
+ 316 42
s 25
= 1 2252
= 2252 1
+ 42 316
+ 5 99
+ 4762 316
= 4763 1
+ 1 4673
= 4712 4445
spec 34 1 776
spec 33 316 4767
spec 4766 17 4768
+ 1 4692
+ 5 4454
= 4771 8
= 100 1461
spec 15 17 776
spec 4773 316 4774
refl 4770
law 4776
subst 4772 4692 4673 4775 4777
+ 4762 1
= 4779 4718
spec 23 1 776
spec 22 17 4781
spec 4780 316 4782
subst 4764 4770 4765 4778 4783
subst 4764 4765 4757 4769 4784
s 42
= 1 4763
+ 42 0
s 4788
+ 4762 0
s 4790
= 4791 163
add0 42
law 4793
refl 4789
law 4795
subst 4792 4788 42 4794 4796
addS 42 0
law 4798
subst 4764 4789 4786 4797 4799
refl 4761
law 4801
subst 4787 4761 4786 4800 4802
= 2252 163
spec 4773 1 4774
refl 4758
law 4806
subst 4804 25 42 4805 4807
subst 4760 4786 4761 4803 4808
subst 4760 4761 4757 4785 4809
subst 4759 4758 4757 4810 4807
+ 4437 5
= 4812 1
+ 316 122
= 4814 317
refl 4685
law 4816
subst 4815 25 42 4805 4817
= 4438 4385
spec 4447 17 4448
spec 4819 1 4820
subst 4813 4685 4757 4818 4821
= 4749 13
= 221 1
= 1 4454
= 4454 1
= 4460 163
refl 4695
law 4828
subst 4827 4496 17 4498 4829
addS 17 0
law 4831
subst 4826 4695 146 4830 4832
refl 4692
law 4834
subst 4825 4692 146 4833 4835
subst 4824 4692 4673 4775 4836
refl 147
law 4838
subst 4823 146 4673 4837 4839
subst 4756 4684 4757 4822 4840
subst 4756 4757 4758 4811 4841
subst 4750 25 5 4755 4842
mp 148 4748 4843
intro 4844
mp 4747 776 4845
intro 4846
gen 4847
mp 94 776 4848
intro 4849
dne 4850
intro 4851
gen 4852
gen 4853
mp 154 4743 4854
intro 4855
* 200 99
+ 4857 1
= 4858 133
imp 4859 76
all 4860
imp 4861 76
* 543 114
+ 4863 1
= 4864 4857
imp 4865 76
all 4866
imp 4867 76
* 5 99
* 114 1
+ 4869 4870
+ 4857 4871
= 4872 133
spec 4866 4871 776
* 17 114
+ 4875 57
+ 4863 4876
* 1 99
= 4877 4878
+ 200 5
+ 543 17
= 1 4881
refl 4880
law 4883
subst 4882 4880 114 776 4884
subst 1457 114 4880 4885 1459
* 4881 5
+ 4875 4887
+ 4863 4888
* 4881 1
= 4889 4890
= 1 4386
refl 100
law 4893
subst 4892 100 17 776 4894
subst 1706 17 100 4895 1775
= 4889 1
* 1 200
* 99 200
+ 4869 4899
+ 4898 4900
+ 57 4901
* 4880 100
* 4881 4386
= 1 4904
= 4904 1
+ 5 200
* 4907 1461
+ 17 543
+ 5 114
* 4909 4910
= 4911 1
+ 57 4869
+ 4898 4899
+ 4913 4914
* 5 17
+ 4916 4875
* 5 543
* 114 543
+ 4918 4919
+ 4917 4920
= 4921 1
+ 4869 4914
+ 57 4923
+ 4875 4920
+ 4916 4925
+ 4916 1
= 4926 4927
+ 4918 1
+ 4875 4929
+ 4875 1
+ 4918 4931
= 4930 4932
+ 4899 8
+ 4899 1
+ 5 4935
= 4934 4936
all 4937
spec 34 4869 776
spec 4938 4898 4939
spec 4933 4899 4940
refl 4924
law 4942
subst 4928 4923 4901 4941 4943
+ 4917 1
+ 4916 4931
= 4945 4946
* 17 99
+ 4948 5
+ 4949 1
+ 4948 8
= 4950 4951
all 4952
spec 23 57 776
spec 4953 4869 4954
spec 4947 4914 4955
subst 4922 4924 4902 4944 4956
* 5 1461
* 200 1461
+ 4958 4959
* 17 4910
* 543 4910
+ 4961 4962
= 4963 1
+ 4913 4959
+ 4917 4962
= 4966 4945
= 4962 1
* 200 1
+ 4969 4857
* 543 5
+ 4971 4863
= 4972 1
+ 4898 4857
+ 4918 4863
= 4975 4929
* 543 1
* 1 543
= 4977 4978
spec 59 200 776
spec 4979 99 4980
refl 4974
law 4982
subst 4976 4857 4899 4981 4983
+ 1 4863
= 4972 4985
spec 4979 1 4980
refl 4970
law 4988
subst 4986 4969 4898 4987 4989
subst 4973 4974 4914 4984 4990
* 543 8
+ 4971 4977
= 4992 4993
* 491 8
* 491 5
* 491 1
+ 4996 4997
= 4995 4998
all 4999
spec 67 200 776
spec 5000 1 5001
spec 4994 99 5002
subst 4968 4970 4914 4991 5003
refl 4965
law 5005
subst 4967 4959 4914 5004 5006
+ 1 4962
= 4963 5008
= 4961 1
+ 52 4869
+ 62 4875
+ 1 4875
= 5012 5013
* 1 17
= 63 5015
spec 59 5 776
spec 5016 1 5017
refl 5011
law 5019
subst 5014 52 57 5018 5020
* 99 8
* 99 1
+ 135 5023
= 5022 5024
all 5025
spec 67 5 776
spec 5026 1 5027
spec 65 99 5028
subst 5010 5011 4913 5021 5029
refl 4960
law 5031
subst 5009 4958 4913 5030 5032
subst 4964 4965 4915 5007 5033
* 4909 1
+ 63 4977
= 5035 5036
* 122 1
+ 5023 52
= 5038 5039
all 5040
spec 73 5 776
spec 5041 200 5042
spec 5037 1461 5043
subst 4912 4960 4915 5034 5044
subst 4912 4915 4902 4957 5045
* 4907 100
* 4909 4386
= 5048 5035
refl 5047
law 5050
subst 5049 100 1461 4391 5051
* 1 4386
= 4904 5053
+ 543 1
+ 1 543
= 5055 5056
spec 15 200 776
spec 5057 5 5058
refl 4903
law 5060
subst 5054 4880 4907 5059 5061
subst 4906 5047 4908 5052 5062
subst 4906 4908 4902 5046 5063
subst 4905 4903 4902 5064 5061
+ 4898 4869
+ 57 5066
+ 4899 5067
+ 4918 4875
+ 4916 5069
+ 4919 5070
= 5071 1
+ 4899 5066
+ 57 5073
+ 4919 5069
+ 4916 5075
= 5076 4927
= 5075 1
+ 4899 4869
+ 4898 5079
+ 4919 4875
+ 4918 5081
= 5082 4929
+ 4919 1
+ 1 4919
= 5084 5085
spec 15 4899 776
spec 5086 4869 5087
refl 5080
law 5089
subst 5083 5079 4900 5088 5090
+ 4919 4929
+ 4918 5084
= 5092 5093
* 200 491
+ 5095 8
+ 5095 1
+ 5 5097
= 5096 5098
all 5099
spec 34 4899 776
spec 5100 4898 5101
spec 5094 4869 5102
subst 5078 5080 4901 5091 5103
refl 5074
law 5105
subst 5077 5073 4901 5104 5106
+ 4919 4927
+ 4916 5084
= 5108 5109
spec 5100 57 5101
spec 5110 5066 5111
subst 5072 5074 4902 5107 5112
* 4880 1
+ 4869 5114
+ 4899 5115
+ 4919 4888
= 5117 5084
= 4888 1
+ 57 4898
+ 4869 5120
+ 4916 4918
+ 4875 5122
= 5123 1
+ 4869 4898
+ 57 5125
+ 4875 4918
+ 4916 5127
= 5128 4927
= 4931 5013
spec 15 4869 776
spec 5130 4898 5131
refl 5126
law 5133
subst 5129 5125 5066 5132 5134
+ 4875 4927
= 5136 4946
spec 4938 57 4939
spec 5137 4898 5138
subst 5124 5126 5067 5135 5139
= 4888 4931
= 4887 1
* 4907 1
* 4909 5
= 5144 1
+ 52 4969
+ 62 4971
= 5147 1
+ 57 4969
+ 4916 4971
= 5150 4927
refl 5149
law 5152
subst 5151 4969 4898 4987 5153
+ 1 4971
= 5147 5155
refl 5146
law 5157
subst 5156 52 57 5018 5158
subst 5148 5149 5120 5154 5159
spec 5037 1 5043
subst 5145 5146 5120 5160 5161
= 4887 57
refl 5114
law 5164
subst 5163 4880 4907 5059 5165
subst 5142 5143 5120 5162 5166
refl 5115
law 5168
subst 5141 5114 5120 5167 5169
subst 5119 5121 5067 5140 5170
refl 5116
law 5172
subst 5118 5115 5067 5171 5173
+ 1 4888
= 4889 5175
+ 4857 5115
refl 5177
law 5178
subst 5176 4857 4899 4981 5179
subst 4897 5116 5068 5174 5180
subst 4897 5068 4902 5113 5181
subst 4897 4902 4903 5065 5182
subst 4891 100 17 4896 5183
subst 4879 4880 114 4886 5184
mp 4873 4874 5185
intro 5186
mp 4868 776 5187
intro 5188
gen 5189
mp 103 776 5190
intro 5191
dne 5192
mp 4862 776 5193
intro 5194
gen 5195
mp 118 776 5196
intro 5197
dne 5198
intro 5199
intro 5200
gen 5201
gen 5202
gen 5203
gen 5204
mp 145 4856 5205
intro 5206
+ 200 99
+ 5208 1
= 5209 120
imp 5210 76
all 5211
imp 5212 76
+ 543 114
+ 5214 1
= 5215 5208
imp 5216 76
all 5217
imp 5218 76
+ 5208 8
= 5220 120
spec 5217 8 776
+ 5214 18
= 5223 1461
+ 4881 1
= 5223 5225
= 5223 1
+ 99 200
+ 5 5228
+ 1 5229
+ 4880 100
+ 4881 4386
= 1 5232
= 5232 1
+ 4907 1461
+ 4909 4910
= 5236 1
+ 1 5228
+ 5 5238
spec 4720 1 4721
spec 32 5228 5240
+ 200 1461
+ 5 5242
+ 543 4910
+ 17 5244
= 5245 25
= 5244 1
+ 1 5208
+ 5 5214
= 5249 8
spec 5057 99 5058
refl 5248
law 5252
subst 5250 5208 5228 5251 5253
+ 543 8
+ 5 5055
= 5255 5256
+ 491 8
+ 491 1
+ 5 5259
= 5258 5260
all 5261
spec 34 200 776
spec 5262 1 5263
spec 5257 99 5264
subst 5247 5248 5238 5254 5265
refl 5243
law 5267
subst 5246 5242 5238 5266 5268
+ 4909 1
+ 17 5055
= 5270 5271
+ 122 1
= 5273 4717
all 5274
spec 23 5 776
spec 5275 200 5276
spec 5272 1461 5277
subst 5237 5243 5239 5269 5278
subst 5237 5239 5230 5241 5279
+ 4907 100
+ 4909 4386
= 5282 5270
refl 5281
law 5284
subst 5283 100 1461 4391 5285
+ 1 4386
= 5232 5287
refl 5231
law 5289
subst 5288 4880 4907 5059 5290
subst 5234 5281 5235 5286 5291
subst 5234 5235 5230 5280 5292
subst 5233 5231 5230 5293 5290
+ 5228 13
+ 114 543
+ 5 17
+ 5296 5297
= 5298 1
+ 1 4907
+ 99 5300
+ 5 4909
+ 114 5302
= 5303 1
+ 99 4907
+ 1 5305
+ 114 4909
+ 5 5307
= 5308 8
+ 114 25
+ 17 115
= 5310 5311
spec 4402 5 4403
spec 5312 200 5313
refl 5306
law 5315
subst 5309 5305 5229 5314 5316
+ 114 8
+ 5 115
= 5318 5319
spec 4402 1 4403
spec 5320 4907 5321
subst 5304 5306 5230 5317 5322
+ 200 13
+ 99 5324
+ 543 5297
+ 114 5326
= 5327 115
= 5326 1
+ 1 4880
+ 5 4881
= 5331 8
refl 5330
law 5333
subst 5332 4880 4907 5059 5334
spec 5257 5 5264
subst 5329 5330 5300 5335 5336
refl 5325
law 5338
subst 5328 5324 5300 5337 5339
+ 5296 1
+ 114 5055
= 5341 5342
+ 4880 1
= 5344 4398
all 5345
spec 23 99 776
spec 5346 200 5347
spec 5343 13 5348
subst 5299 5325 5301 5340 5349
subst 5299 5301 5230 5323 5350
+ 5228 8
+ 5296 18
= 5353 5341
refl 5352
law 5355
subst 5354 8 13 4680 5356
+ 1 18
= 5223 5358
refl 5220
law 5360
subst 5359 5208 5228 5251 5361
subst 5227 5352 5295 5357 5362
subst 5227 5295 5230 5351 5363
subst 5227 5230 5231 5294 5364
subst 5226 100 17 4896 5365
subst 5224 4880 114 4886 5366
mp 5221 5222 5367
intro 5368
mp 5219 776 5369
intro 5370
gen 5371
mp 103 776 5372
intro 5373
dne 5374
mp 5213 776 5375
intro 5376
gen 5377
mp 118 776 5378
intro 5379
dne 5380
intro 5381
intro 5382
gen 5383
gen 5384
gen 5385
gen 5386
mp 132 5207 5387
intro 5388
= 115 17
imp 5390 76
all 5391
imp 5392 76
= 4399 99
imp 5394 76
all 5395
imp 5396 76
= 5318 17
spec 5395 8 776
+ 200 18
= 5400 1
= 5400 13
+ 200 17
= 1 5403
refl 4386
law 5405
subst 5404 4386 99 776 5406
subst 1463 99 4386 5407 1703
+ 1 4910
+ 4386 1
+ 5403 5
= 1 5411
= 5411 1
+ 4910 1
+ 17 200
+ 5415 5
= 5416 1
+ 5 3749
spec 32 114 5240
+ 17 4880
= 5420 25
= 4399 3752
spec 15 114 776
spec 5422 1 5423
refl 5319
law 5425
subst 5421 115 3749 5424 5426
+ 5415 1
+ 17 4399
= 5428 5429
spec 5275 114 5276
spec 5430 1 5431
subst 5417 5319 5418 5427 5432
subst 5417 5418 5409 5419 5433
= 5411 13
spec 5422 5 5423
refl 5410
law 5437
subst 5435 4386 4910 5436 5438
subst 5413 5414 5409 5434 5439
subst 5412 5410 5409 5440 5438
+ 114 13
+ 200 5297
= 5443 1
+ 5 5403
= 5445 8
refl 5287
law 5447
subst 5446 4386 4910 5436 5448
all 5257
spec 34 114 776
spec 5450 1 5451
spec 4401 5 5452
subst 5444 5287 5409 5449 5453
= 5400 4399
refl 5318
law 5456
subst 5455 8 13 4680 5457
subst 5401 5442 5409 5454 5458
subst 5401 5409 5410 5441 5459
subst 5402 4386 99 5408 5460
subst 5401 100 17 4896 5461
mp 5398 5399 5462
intro 5463
mp 5397 776 5464
intro 5465
gen 5466
mp 103 776 5467
intro 5468
dne 5469
mp 5393 776 5470
intro 5471
gen 5472
mp 103 776 5473
intro 5474
dne 5475
intro 5476
intro 5477
gen 5478
gen 5479
gen 5480
mp 113 5389 5481
intro 5482
= 4417 1
spec 93 0 776
= 4496 1
subst 5486 5 1 776 4666
mp 5484 5485 5487
intro 5488
intro 5489
gen 5490
gen 5491
mp 98 5483 5492
intro 5493
= 4409 163
spec 87 316 776
= 1 6
subst 5497 163 317 4431 4635
subst 4414 317 163 5498 4411
mp 5495 5496 5499
intro 5500
gen 5501
mp 90 5494 5502
intro 5503
spec 82 1 776
spec 3 1 776
mp 3 5505 5506
intro 5507
gen 5508
mp 85 5504 5509
intro 5510
= 4415 1
spec 77 0 776
mp 5512 5513 4421
intro 5514
gen 5515
mp 80 5511 5516
intro 5517
* 1454 5
= 5519 1
* 1 18
* 5 1454
= 5522 1
+ 5015 57
+ 4869 4916
= 5525 1
+ 63 57
+ 135 4916
+ 135 1
= 5528 5529
spec 59 1 776
spec 58 5 5531
refl 5527
law 5533
subst 5530 57 52 5532 5534
+ 1 4916
= 5525 5536
spec 58 17 5531
refl 5524
law 5539
subst 5537 5015 63 5538 5540
subst 5526 5527 70 5535 5541
* 5 100
+ 4869 52
= 5543 5544
spec 67 1 776
spec 66 17 5546
spec 5545 5 5547
subst 5523 5524 70 5542 5548
* 1454 1
* 1 1454
= 5550 5551
spec 59 18 776
spec 5552 1 5553
subst 5520 5521 70 5549 5554
gen 5555
gen 5556
gen 5557
mp 74 5518 5558
intro 5559
* 17 4646
* 17 163
+ 62 5562
= 5561 5563
imp 65 5564
all 5565
* 5 4415
* 5 0
+ 52 5568
= 5567 5569
ind 65
* 17 4417
= 5572 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 5576 5577
* 17 0
= 1 5579
mul0 5
law 5581
refl 5568
law 5583
subst 5580 5568 0 5582 5584
refl 5575
law 5586
subst 5578 0 5568 5585 5587
= 1 5576
add0 52
law 5590
subst 5589 5575 52 5591 5587
subst 5574 5575 5569 5588 5592
= 5572 63
refl 5567
law 5595
subst 5594 4415 1 4421 5596
subst 5573 52 5569 5593 5597
mp 5570 5571 5598
* 99 4660
= 5600 1
* 17 9
* 99 371
= 5603 1
+ 61 17
* 99 18
+ 5606 99
= 5607 1
+ 64 17
* 99 17
+ 5610 135
+ 5611 99
= 5612 1
+ 63 17
+ 62 5614
+ 135 99
+ 5610 5616
+ 5610 1
= 5617 5618
* 99 6
= 1 5620
mulS 17 1
law 5622
refl 5562
law 5624
subst 5621 5562 5614 5623 5625
refl 5615
law 5627
subst 5619 5614 5562 5626 5628
+ 5611 1
+ 5610 5529
= 5630 5631
* 114 99
+ 5633 5
+ 5634 1
+ 5633 8
= 5635 5636
all 5637
spec 23 62 776
spec 5638 63 5639
spec 5632 17 5640
subst 5613 5615 5563 5629 5641
= 5607 1461
refl 5605
law 5644
subst 5643 61 64 776 5645
subst 5608 5609 5563 5642 5646
mulS 17 8
law 5648
subst 5604 5605 5563 5647 5649
= 5600 5023
addS 5 1
law 5652
refl 5561
law 5654
subst 5651 4646 9 5653 5655
subst 5601 5602 5563 5650 5656
intro 5657
gen 5658
mp 5566 5599 5659
gen 5660
gen 5661
mp 68 5560 5662
intro 5663
* 5 163
= 5665 2921
imp 58 5666
all 5667
* 1 0
= 5669 48
ind 58
= 5568 1
* 0 5
= 1 5673
spec 49 1 776
refl 48
law 5676
subst 5674 48 0 5675 5677
mul0 1
law 5679
subst 5672 0 48 5678 5680
mp 5670 5671 5681
* 17 6
= 5683 1
+ 52 5
+ 62 17
= 5686 1
+ 57 5
* 6 17
= 1 5689
spec 55 1 776
spec 54 5 5691
refl 2921
law 5693
subst 5690 2921 5688 5692 5694
= 5686 42
refl 5685
law 5697
subst 5696 52 57 776 5698
subst 5687 5688 2921 5695 5699
mulS 5 1
law 5701
subst 5684 5685 2921 5700 5702
intro 5703
gen 5704
mp 5668 5682 5705
gen 5706
mp 60 5664 5707
intro 5708
* 6 163
+ 5665 163
= 5710 5711
imp 54 5712
all 5713
+ 5669 0
= 3080 5715
ind 54
= 3084 1
= 0 1
+ 5568 0
= 1 5720
add0 5669
law 5722
refl 5715
law 5724
subst 5721 5715 5669 5723 5725
= 1 5568
refl 5669
law 5728
subst 5727 5669 0 5680 5729
subst 5719 5669 5715 5726 5730
subst 5718 0 5715 5731 3088
mp 5716 5717 5732
* 146 6
= 5734 1
* 146 5
+ 5736 146
= 5737 1
+ 53 6
+ 62 5
+ 5740 146
= 5741 1
+ 53 5
s 5743
+ 5740 17
s 5745
= 5746 1
+ 5685 1
s 5748
+ 5686 5
s 5750
= 5751 1
+ 5685 163
+ 5686 6
= 5754 4648
= 1 5683
refl 5665
law 5757
subst 5756 5665 5685 5702 5758
refl 5753
law 5760
subst 5755 5685 5665 5759 5761
= 1 5754
addS 5685 1
law 5764
subst 5763 5753 5749 5765 5761
subst 5752 5753 5711 5762 5766
= 5746 163
+ 5740 1
+ 5577 5
= 5769 5770
+ 5610 5
+ 5772 1
+ 5618 5
= 5773 5774
all 5775
spec 29 52 776
spec 5776 1 5777
spec 5771 5 5778
refl 5744
law 5780
subst 5768 5743 5748 5779 5781
subst 5747 5749 5711 5767 5782
addS 53 5
law 5784
subst 5742 5744 5711 5783 5785
= 5737 4652
subst 5787 51 53 776 3234
subst 5738 5739 5711 5786 5788
mulS 6 1
law 5790
subst 5735 3232 5711 5789 5791
intro 5792
gen 5793
mp 5714 5733 5794
gen 5795
mp 56 5709 5796
intro 5797
* 0 163
= 5799 0
imp 49 5800
all 5801
* 0 0
= 5803 0
ind 49
mul0 0
law 5806
mp 5804 5805 5807
* 0 6
= 5809 1
+ 48 0
+ 5673 0
= 5812 1
add0 48
law 5814
subst 5813 48 0 776 5815
mulS 0 1
law 5817
subst 5810 5811 0 5816 5818
intro 5819
gen 5820
mp 5802 5808 5821
mp 50 5798 5822
intro 5823
= 100 25
imp 5825 1186
= 115 8
= 114 5
imp 5827 5828
all 5829
spec 40 17 776
spec 5830 5 5831
spec 5826 1 5832
= 122 1
= 4762 1
spec 14 5 4410
subst 5835 13 8 5836 776
subst 5834 42 8 5837 4805
mp 36 5833 5838
intro 5839
gen 5840
gen 5841
gen 5842
mp 47 5824 5843
intro 5844
+ 17 163
= 5846 4646
imp 5847 37
imp 38 5848
all 5849
= 4417 4415
imp 5851 91
ind 38
subst 5486 4415 1 4421 776
subst 928 4417 1 5854 4669
intro 5855
mp 5852 5853 5856
= 4758 9
inj 25 8
law 5859
+ 99 6
= 5861 1
subst 5862 4646 9 5653 776
= 1 5861
addS 17 1
law 5865
refl 5846
law 5867
subst 5864 5846 4758 5866 5868
subst 4760 5846 9 5863 5869
mp 5858 5860 5870
mp 36 776 5871
intro 5872
intro 5873
gen 5874
mp 5850 5857 5875
gen 5876
gen 5877
mp 41 5845 5878
intro 5879
+ 99 18
= 5881 1
+ 1454 5
= 5883 1
+ 5297 1
+ 17 99
+ 5886 1
+ 17 100
= 5887 5888
spec 5275 17 5276
spec 5889 1 5890
= 5883 13
spec 4773 5 4774
refl 19
law 5894
subst 5892 18 5297 5893 5895
subst 5884 5885 31 5891 5896
= 1 5883
+ 1454 1
+ 99 25
= 5899 5900
= 5410 5318
all 5902
spec 23 17 776
spec 5903 5 5904
spec 5901 1 5905
subst 5898 19 20 5906 5895
subst 5882 19 31 5897 5907
gen 5908
gen 5909
gen 5910
mp 35 5880 5911
intro 5912
+ 17 13
+ 122 17
= 1 5915
spec 5903 1 5904
spec 5274 5 5917
refl 26
law 5919
subst 5916 26 5914 5918 5920
= 5881 100
refl 20
law 5923
subst 5922 8 13 4680 5924
subst 5882 5914 26 5921 5925
subst 5884 20 26 5926 5906
gen 5927
gen 5928
gen 5929
mp 30 5913 5930
intro 5931
+ 18 163
+ 17 4646
= 5933 5934
imp 21 5935
all 5936
+ 8 0
+ 5 4415
= 5938 5939
ind 21
+ 18 0
= 5942 1
= 18 25
= 1 4417
refl 4415
law 5946
subst 5945 4415 1 4421 5947
subst 5944 1 4415 5948 1778
add0 8
law 5950
subst 5943 8 5939 5949 5951
mp 5940 5941 5952
+ 1454 6
= 5954 1
s 19
s 5883
= 5957 1
s 20
s 5881
= 5960 1
+ 17 9
+ 99 371
= 5963 100
= 1 4660
subst 5965 4646 9 5653 4727
refl 5962
law 5967
subst 5964 9 4646 5966 5968
= 1 5963
addS 17 8
law 5971
subst 5970 5962 5959 5972 5968
subst 5961 5962 5934 5969 5973
= 5957 163
refl 5956
law 5976
subst 5975 19 20 776 5977
subst 5958 5959 5934 5974 5978
addS 18 1
law 5980
subst 5955 5956 5934 5979 5981
intro 5982
gen 5983
mp 5937 5953 5984
gen 5985
gen 5986
mp 24 5932 5987
intro 5988
+ 163 5
= 4646 5990
imp 14 5991
all 5992
= 4415 2
ind 14
+ 0 5
= 1 5996
refl 2
law 5998
subst 5997 2 1 5506 5999
subst 5484 1 2 6000 4421
mp 5994 5995 6001
= 371 1
s 13
+ 6 17
= 1 6005
spec 11 1 776
spec 10 5 6007
refl 5990
law 6009
subst 6006 5990 6004 6008 6010
= 371 163
refl 9
law 6013
subst 6012 8 13 776 6014
subst 6003 6004 5990 6011 6015
subst 4661 9 5990 6016 5653
intro 6017
gen 6018
mp 5993 6002 6019
gen 6020
mp 16 5989 6021
intro 6022
+ 6 163
s 4646
= 6024 6025
imp 10 6026
all 6027
+ 163 0
= 6029 4416
ind 10
+ 6 0
= 6032 1
subst 4610 1 4415 5948 4635
add0 163
law 6035
subst 6033 163 4416 6034 6036
mp 6030 6031 6037
+ 146 6
= 6039 1
s 7
s 4662
= 6042 1
s 9
s 371
= 6045 163
refl 6044
law 6047
subst 6046 9 4646 5966 6048
= 6042 163
refl 6041
law 6051
subst 6050 7 9 776 6052
subst 6043 6044 6025 6049 6053
addS 6 1
law 6055
subst 6040 6041 6025 6054 6056
intro 6057
gen 6058
mp 6028 6038 6059
gen 6060
mp 12 6023 6061
intro 6062
+ 0 163
= 6064 163
imp 3 6065
all 6066
+ 0 0
= 6068 0
ind 3
add0 0
law 6071
mp 6069 6070 6072
+ 0 6
= 6074 1
s 2
s 5996
= 6077 163
refl 6076
law 6079
subst 6078 2 1 776 6080
addS 0 1
law 6082
subst 6075 6076 163 6081 6083
intro 6084
gen 6085
mp 6067 6073 6086
mp 4 6063 6087"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 6 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2))))))))) → (n1 = n2)))))) :=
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
